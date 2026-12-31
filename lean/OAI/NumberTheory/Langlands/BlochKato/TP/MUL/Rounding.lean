module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Scalar

/-!
# Transferring rounded samples across cell incidence

An array of integer samples on teeth must be extended to cells. We will
apply with a focus so fine that each cell sees at most one tooth;
off-focus cells still need values, which can just be chosen by rounding
directly. Bounds and roundings here allow arbitrarily many cells.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL

open Scale Filter

variable {I J : ℕ → Type} {d : HZ}

structure Crosswalk (I J : ℕ → Type) where
  sees : ∀ n, J n → I n → Prop
  unique : ∀ᶠ n in uf.f, ∀ j i k, sees n j i → sees n j k → i=k

namespace Crosswalk
variable (p : Crosswalk I J)

def Extends (z : Zrows I) (w : Zrows J) : Prop :=
  ∀ᶠ n in uf.f, ∀ j i, p.sees n j i → w n j = z n i

private theorem exists_extends (z : Zrows I) (b : Zrows J) :
    ∃ w, p.Extends z w ∧ ∀ n j, (¬ ∃ i, p.sees n j i) → w n j = b n j := by
  classical
  refine ⟨fun n j => if h : ∃ i, p.sees n j i then z n h.choose else b n j,
          p.unique.mono fun n u j i h => ?_, fun _ _ h => dite_eq_right h⟩
  have s : ∃ k, p.sees n j k := ⟨i,h⟩
  simp only [dite_eq_left s, u j _ i s.choose_spec h]

def Matched (a : Selector J) (b : Selector I) : Prop :=
  ∀ᶠ n in uf.f, ∀ hn hn', p.sees n (a.pick n hn) (b.pick n hn')

theorem split (a : Selector J) :
    (∃ b, p.Matched a b) ∨ (∀ᶠ n in uf.f, ∀ hn, ¬∃ i, p.sees n (a.pick n hn) i) := by
  let s := {n | ∃ hn, ∃ i, p.sees n (a.pick n hn) i}
  by_cases e : ∀ᶠ n in uf.f, n ∈ s
  · left
    have g (n) (hn : n ∈ s) : ∃ i, ∀ h, p.sees n (a.pick n h) i := by
      obtain ⟨_,i,hi⟩ := hn; exact ⟨i,fun _ => hi⟩
    choose pick hp using g
    exact ⟨⟨s,e,pick⟩, Eventually.of_forall fun n hn hn' => hp n hn' hn⟩
  · right
    ultra [e] with n h
    exact fun hn hh => h ⟨hn,hh⟩

theorem eval {z : Zrows I} {w : Zrows J} (e : p.Extends z w)
    {a b} (h : p.Matched a b) : a.eval w = b.eval z := by
  unfold Matched at h
  unfold Extends at e
  ultra [a.large, b.large, a.eval_eq w, b.eval_eq z, h, e] with n an bn hw hz hs he
  rw [hw an,hz bn]
  exact he _ _ (hs an bn)

theorem small {z : Zrows I} (t : HR)
    (h : ∀ b : Selector I, QP ((b.eval z).intReal * t)) :
    ∃ w, p.Extends z w ∧ ∀ a : Selector J, QP ((a.eval w).intReal * t) := by
  obtain ⟨w,e,k⟩ := p.exists_extends z (fun _ _ => 0)
  refine ⟨w,e,fun a => ?_⟩
  rcases p.split a with ⟨b,m⟩|m
  · rw [p.eval e m]; exact h b
  have zero : a.eval w = 0 := by
    ultra [a.large,a.eval_eq w,m] with n an hw hno
    rw [hw an]; exact k n _ (hno an)
  rw [zero, intReal_zero, zero_mul]
  exact qp_zero

private theorem error_floor {a : Selector J} (hd : Q.intReal ≤ d.intReal) (y : Aqp J)
    (w : Zrows J)
    (hw : ∀ᶠ n in uf.f, ∀ hn, w n (a.pick n hn) = ⌊(d.rep n:ℝ) * y.val n (a.pick n hn)⌋) :
    QP (Q.intReal * ((a.eval w).intReal / d.intReal - a.eval y.val)) := by
  have hp : 0 < Q.intReal := one_pos.trans_le den_Q.one_le
  apply qp_one.of_abs_le
  rw [abs_mul, abs_of_pos hp]
  calc
    _ ≤ d.intReal * |(a.eval w).intReal / d.intReal - a.eval y.val| :=
      mul_le_mul_of_nonneg_right hd (abs_nonneg _)
    _ = |(a.eval w).intReal - d.intReal * a.eval y.val| := by
      conv_lhs => lhs; rw [← abs_of_pos (hp.trans_le hd)]
      rw [← abs_mul,mul_sub,mul_div_cancel₀ _ (hp.trans_le hd).ne']
    _ ≤ _ := by
      ultra [a.large,a.eval_eq w,a.eval_eq y.val,hw] with n hn hw hy e
      rw [hw hn,hy hn,e hn]
      exact abs_sub_le_iff.mpr ⟨(sub_nonpos.mpr (Int.floor_le _)).trans zero_le_one,
        (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)).le⟩

theorem fills' (hd : Q.intReal ≤ d.intReal)
    {z : Zrows I} {x : Aqp I} {y : Aqp J} (g : Round d z x)
    (near : ∀ a b, p.Matched a b → QP (Q.intReal * (b.eval x.val - a.eval y.val))) :
    ∃ w, p.Extends z w ∧ Round d w y := by
  obtain ⟨w,e,k⟩ := p.exists_extends z (fun n j => ⌊(d.rep n:ℝ) * y.val n j⌋)
  refine ⟨w,e,g.den,fun a => ?_⟩
  rcases p.split a with ⟨b,m⟩|m
  · rw [p.eval e m, ← sub_add_sub_cancel _ (b.eval x.val), mul_add]
    exact (g.error b).add (near _ _ m)
  exact error_floor hd y w (m.mono fun n h hn => k n _ (h hn))

theorem fills (hd : Q.intReal ≤ d.intReal)
    {z : Zrows I} {x : Aqp I} {y : Aqp J} (g : Round d z x)
    (near : ∀ᶠ n in uf.f, ∀ j i, p.sees n j i →
      q n * |y.val n j - x.val n i| ≤ 1) :
    ∃ w, p.Extends z w ∧ Round d w y := by
  refine p.fills' hd g fun a b m => qp_one.of_abs_le ?_
  unfold Matched at m
  unfold Q
  ultra [a.large,b.large,a.eval_eq y.val,b.eval_eq x.val,m,near] with n ha hb hy hx hm hn
  rw [abs_mul,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _),hx hb,hy ha,abs_sub_comm]
  exact hn _ _ (hm ha hb)

end Crosswalk

theorem round_by_pointwise (h : Den d)
    {z : Zrows I} {x : Aqp I}
    (t : ∀ᶠ n in uf.f, ∀ i, q n * |(z n i:ℝ) / (d.rep n:ℝ) - x.val n i| ≤ 1) :
    Round d z x := by
  refine ⟨h,fun a => qp_one.of_abs_le ?_⟩
  unfold Q
  ultra [a.large,a.eval_eq z,a.eval_eq x.val,t] with n hn hz hx ht
  rw [abs_mul,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _),hz hn,hx hn]
  exact ht _

/-! Reindexing. The source has observations for rows `I`; plugging in a
function from `J` to `I` gives observations for rows `J`. -/

def plugSel (f : ∀ n, J n → I n) (a : Selector J) : Selector I where
  s := a.s
  large := a.large
  pick n h := f n (a.pick n h)

theorem eval_plugSel {R : Type} [Ring R] (f : ∀ n, J n → I n)
    (a : Selector J) (x : ∀ n, I n → R) :
    (plugSel f a).eval x = a.eval (fun n i => x n (f n i)) := by
  rfl

def plug (f : ∀ n, J n → I n) : Aqp I →+* Aqp J where
  toFun x := ⟨fun n i => x.val n (f n i), mem_Aqp.mpr fun a => by
    rw [← eval_plugSel]
    exact mem_Aqp.mp x.property _⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem plug_val (f : ∀ n, J n → I n) (x : Aqp I) n i :
    (plug f x).val n i = x.val n (f n i) := rfl

theorem round_plug (f : ∀ n, J n → I n)
    {z : Zrows I} {x : Aqp I} (h : Round d z x) :
    Round d (fun n i => z n (f n i)) (plug f x) :=
  ⟨h.den, fun a => h.error (plugSel f a)⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.MUL
