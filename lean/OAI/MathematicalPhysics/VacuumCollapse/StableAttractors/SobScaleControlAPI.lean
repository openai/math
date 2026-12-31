module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobScaleControl
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleCut
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleInterp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Uniform estimates for Hilbert scales

The radii in `Gauge.Control` and `Gauge.Op` are treated in absolute
value, as in `Gauge.Dom`. Norms themselves nonnegative.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open scoped FastAdditive
set_option autoImplicit false

@[expose] public section
noncomputable section

section
namespace HScale

variable {E F : Type}
  [AddCommGroup E] [Module ℂ E]
  [AddCommGroup F] [Module ℂ F]

/-! ## More operator algebra -/

variable {S : HScale E} {T : HScale F} {s t C D : ℝ} {f g : E → F}

lemma op_zero (S : HScale E) (s : ℝ) (T : HScale F) (t : ℝ) :
    S.Op s T t 0 0 where
  add _ _ := (add_zero 0).symm
  smul _ _ _ := (smul_zero _).symm
  bd _ := by rw [zero_mul]; exact T.bd_zero t

lemma Op.add_op (hf : S.Op s T t f C) (hg : S.Op s T t g D) :
    S.Op s T t (f + g) (C + D) where
  add hx hy := by simp only [Pi.add_apply, hf.add hx hy, hg.add hx hy]; abel
  smul z _ hx := by simp only [Pi.add_apply, hf.smul z hx, hg.smul z hx, smul_add]
  bd hx := by rw [add_mul]; exact (hf.bd hx).add (hg.bd hx)

lemma Op.neg_op (hf : S.Op s T t f C) : S.Op s T t (-f) C where
  add hx hy := by simp only [Pi.neg_apply, hf.add hx hy]; abel
  smul z _ hx := by simp only [Pi.neg_apply, hf.smul z hx, smul_neg]
  bd hx := (hf.bd hx).neg

lemma Op.smul_op (hf : S.Op s T t f C) (z : ℂ) :
    S.Op s T t (z • f) (‖z‖ * C) where
  add hx hy := by simp only [Pi.smul_apply, hf.add hx hy, smul_add]
  smul a _ hx := by simp only [Pi.smul_apply, hf.smul a hx, smul_comm z a]
  bd hx := by rw [mul_assoc]; exact (hf.bd hx).smul z

end HScale
end

variable {E F H : ℋ (Type)}
  [∀ [Cur], AddCommGroup E] [∀ [Cur], Module ℂ E]
  [∀ [Cur], AddCommGroup F] [∀ [Cur], Module ℂ F]
  [∀ [Cur], AddCommGroup H] [∀ [Cur], Module ℂ H]
  {S : ℋ (HScale E)} {T : ℋ (HScale F)} {U : ℋ (HScale H)}
  {s t w s' t' a b : ℝ} {r q M : ℋ ℝ}
  {x y : ℋ E} {z : ℋ ℂ} {f g : ℋ (E → F)}
  {G : Gauge} {K : Scale}

/-! ## Gauge bounds on data and operators

Includes uniformization (`Op.of_control` and `Op.uniform`) and
asymptotic Schur estimate (`Op.schur`).
-/

namespace Gauge

namespace Control

lemma bd (hx : G.Control S s x r) : Ev (S.Bd s x (S.norm s x)) :=
  hx.has.mono fun h => h.bd

lemma of_bd (h : Ev (S.Bd s x M)) (hm : G.Dom M r) : G.Control S s x r :=
  ⟨h.mono (fun h => h.has), hm.mono_left <| h.mono fun h => by
    simp only [Real.norm_eq_abs, abs_of_nonneg (S.norm_nonneg _ _), abs_of_nonneg h.nonneg]
    exact h.norm_le⟩

lemma mono (hx : G.Control S s x r) (h : G.Dom r q) :
    G.Control S s x q := ⟨hx.has, hx.dom.trans h⟩

lemma lower (hx : G.Control S s x r) (h : t ≤ s) :
    G.Control S t x r := of_bd (hx.bd.mono fun hx => hx.lower h) hx.dom

lemma of_ordinary (hx : ordinary.Control S s x r) :
    G.Control S s x r := ⟨hx.has, .of_ordinary hx.dom⟩

lemma congr (hx : G.Control S s x r) (h : Ev (x = y)) : G.Control S s y r := by
  refine of_bd ?_ hx.dom
  evt [hx.bd, h] with hx h
  rwa [← h]

lemma zero : G.Control S s 0 r := of_bd (Ev.all (S.bd_zero s)) .zero

lemma neg (hx : G.Control S s x r) : G.Control S s (-x) r :=
  of_bd (hx.bd.mono fun h => h.neg) hx.dom

lemma add (hx : G.Control S s x r) (hy : G.Control S s y r) :
    G.Control S s (x+y) r :=
  of_bd ((hx.bd.and hy.bd).mono fun h => h.1.add h.2) (hx.dom.add hy.dom)

lemma sub (hx : G.Control S s x r) (hy : G.Control S s y r) :
    G.Control S s (x-y) r :=
  (hx.add hy.neg).congr (Ev.all (sub_eq_add_neg _ _).symm)

lemma smul (hx : G.Control S s x r) (hz : G.Dom z q) :
    G.Control S s (z • x) (q * r) :=
  of_bd (hx.bd.mono fun h => h.smul z) (hz.norm.mul hx.dom)

end Control

namespace Op

lemma of_ev (hf : Ev (S.Op s T t f M)) (hm : G.Dom M r) : G.Op S s T t f r :=
  ⟨M, hm, hf⟩

lemma mono (hf : G.Op S s T t f r) (h : G.Dom r q) : G.Op S s T t f q :=
  let ⟨_, hd, hm⟩ := hf
  ⟨_, hd.trans h, hm⟩

lemma of_ordinary (hf : ordinary.Op S s T t f r) : G.Op S s T t f r :=
  let ⟨_, hd, hm⟩ := hf
  ⟨_, .of_ordinary hd, hm⟩

lemma congr (hf : G.Op S s T t f r) (h : Ev (∀ x, S.Has s x → f x = g x)) :
    G.Op S s T t g r :=
  let ⟨_, hd, hm⟩ := hf
  ⟨_, hd, (hm.and h).mono fun h => h.1.congr (fun x => h.2 x)⟩

lemma has (hf : G.Op S s T t f r) (hx : Ev (S.Has s x)) : Ev (T.Has t (f x)) :=
  let ⟨_, _, hm⟩ := hf
  (hm.and hx).mono fun h => h.1.has h.2

lemma control (hf : G.Op S s T t f r) (hx : G.Control S s x q) :
    G.Control T t (f x) (r*q) :=
  let ⟨_, hd, hm⟩ := hf
  .of_bd ((hm.and hx.bd).mono fun h => h.1.bd h.2) (hd.mul hx.dom)

lemma norm (hf : G.Op S s T t f r) (hx : Ev (S.Has s x)) :
    G.Dom (T.norm t (f x)) (r * S.norm s x) :=
  (hf.control ⟨hx, .refl⟩).dom

lemma id (h : t ≤ s) : G.Op S s S t id 1 :=
  .of_ev (Ev.all (S.op_lower h)) .refl

lemma zero : G.Op S s T t 0 r := .of_ev (Ev.all (S.op_zero s T t)) .zero

lemma neg (hf : G.Op S s T t f r) : G.Op S s T t (-f) r :=
  let ⟨_, hd, hm⟩ := hf
  ⟨_, hd, hm.mono fun h => h.neg_op⟩

lemma add (hf : G.Op S s T t f r) (hg : G.Op S s T t g r) :
    G.Op S s T t (f + g) r :=
  let ⟨_, hd, hm⟩ := hf
  let ⟨_, he, hn⟩ := hg
  ⟨_, hd.add he, (hm.and hn).mono fun h => h.1.add_op h.2⟩

lemma sub (hf : G.Op S s T t f r) (hg : G.Op S s T t g r) :
    G.Op S s T t (f - g) r :=
  (hf.add hg.neg).congr (Ev.all fun _ _ => (sub_eq_add_neg _ _).symm)

lemma smul (hf : G.Op S s T t f r) (hz : G.Dom z q) :
    G.Op S s T t (z • f) (q*r) :=
  let ⟨_, hd, hm⟩ := hf
  ⟨_, hz.norm.mul hd, hm.mono fun h => h.smul_op z⟩

lemma comp {g : ℋ (F → H)} (hg : G.Op T t U w g q) (hf : G.Op S s T t f r) :
    G.Op S s U w (g ∘ f) (q*r) :=
  let ⟨_, hd, hm⟩ := hf
  let ⟨_, he, hn⟩ := hg
  ⟨_, he.mul hd, (hm.and hn).mono fun h => h.2.comp h.1⟩

lemma lower (hf : G.Op S s T t f r) (hs : s ≤ s') (ht : t' ≤ t) :
    G.Op S s' T t' f r :=
  ((id ht).comp (hf.comp (id hs))).mono (.of_le (Ev.all (by simp)))

/-- Testing all sequences suffices. -/
lemma of_control
    (ha : Ev (∀ x y, S.Has s x → S.Has s y → f (x+y) = f x + f y))
    (hs : Ev (∀ (z : ℂ) x, S.Has s x → f (z • x) = z • f x))
    (hc : ∀ x : ℋ E, Ev (S.Has s x) → G.Control T t (f x) (r * S.norm s x)) :
    G.Op S s T t f r := by
  have hh : Ev (∀ x, S.Has s x → T.Has t (f x)) := by
    rw [Ev.forall_dep]
    intro x
    rw [Ev.imp_iff]
    exact fun hx => (hc x hx).has
  obtain ⟨m, hd, hb⟩ := Dom.uniform (p := fun x => S.Has s x)
    (x := fun x => T.norm t (f x)) (a := fun x => r * S.norm s x)
    (fun x hx => (hc x hx).dom)
  refine ⟨m * |r|, ?_, ?_⟩
  · exact (hd.mul_right |r|).mono (Ev.all (by simp))
  evt [ha, hs, hh, hb]
  refine ⟨fun {_ _} => ha _ _, fun z x => hs z x, ?_⟩
  intro x q hx
  apply (hh x hx.has).bd.mono
  have h := hb.2 x hx.has
  rw [Real.norm_eq_abs, abs_of_nonneg (T.norm_nonneg _ _), abs_mul,
      abs_of_nonneg (S.norm_nonneg _ _), ← mul_assoc] at h
  exact h.trans (mul_le_mul_of_nonneg_left hx.norm_le
    (mul_nonneg (zero_le_one.trans hb.1) (abs_nonneg _)))

lemma pi (hf : G.Op S s T t f r) (ι : ℋ (Type)) [∀ [Cur], Countable ι] :
    G.Op (S.pi ι) s (T.pi ι) t (fun x i => f (x i)) r :=
  let ⟨_, hd, hm⟩ := hf
  ⟨_, hd, hm.mono fun h => h.pi ι⟩

lemma uniform {I : ℋ (Type*)} [∀ [Cur], Nonempty I]
    {f : ℋ (I → E → F)} {b : ℋ (I → ℝ)}
    (h : ∀ i : ℋ I, G.Op S s T t (f i) (b i)) :
    ∃ M : ℋ ℝ, G.Dom M 1 ∧
      Ev (1 ≤ M ∧ ∀ i, S.Op s T t (f i) (M * |b i|)) := by
  apply Dom.underspill (p := fun M => ∀ i, S.Op s T t (f i) (M * |b i|))
  intro M hM hM'
  rw [Ev.forall_dep]
  intro i
  obtain ⟨b', hd, hb⟩ := h i
  evt [hM', hd.factor_big hM, hb] with hM' hd hb
  rw [Real.norm_eq_abs, abs_of_nonneg hb.nonneg, abs_of_nonneg (zero_le_one.trans hM')] at hd
  exact hb.mono hd

variable {I J : ℋ (Type)}
  [∀ [Cur], Fintype I] [∀ [Cur], Fintype J]
  [∀ [Cur], Nonempty I] [∀ [Cur], Nonempty J]

/-- Schur estimate with varying index sets and entrywise hypotheses. -/
lemma schur {f : ℋ (J → I → E → F)} {b : ℋ (J → I → ℝ)}
    (h : ∀ (j : ℋ J) (i : ℋ I), G.Op S s T t (f j i) (b j i))
    (hr : ∀ j : ℋ J, G.Dom (∑ i, |b j i|) r)
    (hc : ∀ i : ℋ I, G.Dom (∑ j, |b j i|) r) :
    G.Op (S.pi I) s (T.pi J) t (fun x j => ∑ i, f j i (x i)) r := by
  obtain ⟨m, hm, hem⟩ := uniform (I := J × I) (f := fun ji => f ji.1 ji.2)
    (b := fun ji => b ji.1 ji.2) (fun ji => h ji.1 ji.2)
  obtain ⟨u, hu, heu⟩ := Dom.uniform (p := fun _ => True)
    (x := fun j => ∑ i, |b j i|) (a := fun _ => r) (fun j _ => hr j)
  obtain ⟨v, hv, hev⟩ := Dom.uniform (p := fun _ => True)
    (x := fun i => ∑ j, |b j i|) (a := fun _ => r) (fun i _ => hc i)
  refine ⟨m * ((u ⊔ v) * |r|), ?_, ?_⟩
  · exact (hm.mul ((hu.max hv).mul_right |r|)).mono (Ev.all (by simp))
  evt [hem, heu, hev]
  let C := m * ((u ⊔ v) * |r|)
  have hm0 := zero_le_one.trans hem.1
  have hC : 0 ≤ C := mul_nonneg hm0 <| mul_nonneg
    ((zero_le_one.trans heu.1).trans le_sup_left) (abs_nonneg _)
  change (S.pi I).Op _ _ _ _ C
  rw [← Real.sqrt_mul_self hC]
  refine HScale.op_pi_sum (b := fun j i => m * |b j i|) hC hC
    (fun j i => hem.2 (j, i)) ?_ ?_
  · intro j
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hm0
    exact le_trans (le_trans (le_abs_self _) (heu.2 j trivial))
      (mul_le_mul_of_nonneg_right le_sup_left (abs_nonneg _))
  · intro i
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hm0
    exact le_trans (le_trans (le_abs_self _) (hev.2 i trivial))
      (mul_le_mul_of_nonneg_right le_sup_right (abs_nonneg _))

end Op

end Gauge

/-! ## Power costs and negligibility -/

lemma Gauge.Op.control_pow (hf : K.g.Op S s T t f (K.val ^ a))
    (hx : K.BdH S s b x) : K.BdH T t (a+b) (f x) :=
  (hf.control hx).mono (.of_le (Ev.all (by
    intro; simp only [Real.rpow_add K.pos, Real.norm_eq_abs, le_refl])))

lemma Gauge.Op.comp_pow {g : ℋ (F → H)}
    (hg : K.g.Op T t U w g (K.val ^ a))
    (hf : K.g.Op S s T t f (K.val ^ b)) :
    K.g.Op S s U w (g ∘ f) (K.val ^ (a+b)) :=
  (hg.comp hf).mono (.of_le (Ev.all (by
    intro; simp only [Real.rpow_add K.pos, Real.norm_eq_abs, le_refl])))

private lemma dom_pow (K : Scale) (h : a ≤ b) : K.g.Dom (K.val ^ a) (K.val ^ b) :=
  ((K.pow_mag a).bd.mono h).dom

lemma Gauge.Op.mono_pow (hf : K.g.Op S s T t f (K.val ^ a)) (h : a ≤ b) :
    K.g.Op S s T t f (K.val ^ b) :=
  hf.mono (dom_pow K h)

namespace Scale

lemma BdH.control (hx : K.BdH S s a x) : K.g.Control S s x (K.val ^ a) := hx

lemma BdH.has (hx : K.BdH S s a x) : Ev (S.Has s x) := hx.control.has

lemma BdH.norm (hx : K.BdH S s a x) : K.Bd a (S.norm s x) := .of_dom hx.control.dom

lemma BdH.of_bd (h : Ev (S.Bd s x M)) (hm : K.Bd a M) : K.BdH S s a x :=
  Gauge.Control.of_bd h hm.dom

lemma BdH.mono (hx : K.BdH S s a x) (h : a ≤ b) : K.BdH S s b x :=
  hx.control.mono (dom_pow K h)

lemma BdH.lower (hx : K.BdH S s a x) (h : t ≤ s) : K.BdH S t a x :=
  hx.control.lower h

lemma BdH.zero : K.BdH S s a 0 := Gauge.Control.zero

lemma BdH.neg (hx : K.BdH S s a x) : K.BdH S s a (-x) := hx.control.neg

lemma BdH.add (hx : K.BdH S s a x) (hy : K.BdH S s a y) :
    K.BdH S s a (x+y) := hx.control.add hy

lemma BdH.sub (hx : K.BdH S s a x) (hy : K.BdH S s a y) :
    K.BdH S s a (x-y) := hx.control.sub hy

lemma BdH.close (h : ∀ b, a < b → K.BdH S s b x) : K.BdH S s a x :=
  ⟨(h _ (lt_add_one a)).has, (Bd.close (fun b hb => (h b hb).norm)).dom⟩

lemma BdH.ev (hx : K.BdH S s a x) (h : a < b) :
    Ev (S.Bd s x (K.val ^ b)) := by
  evt [hx.has, hx.norm b h] with hx hn
  exact hx.bd.mono ((le_abs_self _).trans hn)

lemma BdH.interp (ha : K.BdH S s a x) (hb : K.BdH S t b x)
    {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1) :
    K.BdH S ((1-θ)*s+θ*t) ((1-θ)*a+θ*b) x := by
  apply BdH.close
  intro c hc
  refine BdH.of_bd ?_ (K.pow_mag c).bd
  let e := c - ((1-θ)*a+θ*b)
  have he : 0 < e := sub_pos.mpr hc
  evt [ha.ev (lt_add_of_pos_right a he), hb.ev (lt_add_of_pos_right b he)] with ha hb
  have dv : c = (a+e)*(1-θ) + (b+e)*θ := by unfold e; ring
  rw [dv, Real.rpow_add K.pos, Real.rpow_mul K.pos.le, Real.rpow_mul K.pos.le]
  exact ha.interp hb hθ

lemma BdH.modt (hx : K.BdH S s a x) : K.ModtH S s x := ⟨_, hx⟩

lemma NeglH.modt (hx : K.NeglH S s x) : K.ModtH S s x := (hx 0).modt

lemma ModtH.lower (hx : K.ModtH S s x) (h : t ≤ s) : K.ModtH S t x :=
  let ⟨_, hx⟩ := hx; (hx.lower h).modt

lemma NeglH.lower (hx : K.NeglH S s x) (h : t ≤ s) : K.NeglH S t x :=
  fun b => (hx b).lower h

lemma ModtH.zero : K.ModtH S s 0 := ⟨0, .zero⟩

lemma ModtH.neg (hx : K.ModtH S s x) : K.ModtH S s (-x) :=
  let ⟨_, hx⟩ := hx; hx.neg.modt

lemma ModtH.add (hx : K.ModtH S s x) (hy : K.ModtH S s y) :
    K.ModtH S s (x+y) :=
  let ⟨_, hx⟩ := hx
  let ⟨_, hy⟩ := hy
  ((hx.mono (le_max_left _ _)).add (hy.mono (le_max_right _ _))).modt

lemma ModtH.sub (hx : K.ModtH S s x) (hy : K.ModtH S s y) :
    K.ModtH S s (x-y) :=
  let ⟨_, hx⟩ := hx
  let ⟨_, hy⟩ := hy
  ((hx.mono (le_max_left _ _)).sub (hy.mono (le_max_right _ _))).modt

lemma NeglH.zero : K.NeglH S s 0 := fun _ => .zero

lemma NeglH.neg (hx : K.NeglH S s x) : K.NeglH S s (-x) :=
  fun i => (hx i).neg

lemma NeglH.add (hx : K.NeglH S s x) (hy : K.NeglH S s y) :
    K.NeglH S s (x+y) :=
  fun i => (hx i).add (hy i)

lemma NeglH.sub (hx : K.NeglH S s x) (hy : K.NeglH S s y) :
    K.NeglH S s (x-y) :=
  fun i => (hx i).sub (hy i)

lemma NeglOp.add (hf : K.NeglOp S s T t f) (hg : K.NeglOp S s T t g) :
    K.NeglOp S s T t (f+g) :=
  fun b => (hf b).add (hg b)

lemma NeglOp.sub (hf : K.NeglOp S s T t f) (hg : K.NeglOp S s T t g) :
    K.NeglOp S s T t (f-g) :=
  fun b => (hf b).sub (hg b)

lemma NeglOp.comp {g : ℋ (F → H)}
    (hg : K.NeglOp T t U w g) (hf : K.g.Op S s T t f (K.val ^ a)) :
    K.NeglOp S s U w (g ∘ f) := by
  intro b
  simpa only [sub_add_cancel] using (hg (b-a)).comp_pow hf

lemma NeglOp.postcomp {g : ℋ (F → H)}
    (hf : K.NeglOp S s T t f) (hg : K.g.Op T t U w g (K.val ^ a)) :
    K.NeglOp S s U w (g ∘ f) := by
  intro b
  simpa only [add_sub_cancel] using hg.comp_pow (hf (b-a))

lemma NeglOp.apply (hf : K.NeglOp S s T t f) (hx : K.ModtH S s x) :
    K.NeglH T t (f x) := by
  obtain ⟨a, hx⟩ := hx
  intro b
  simpa only [sub_add_cancel] using (hf (b-a)).control_pow hx

lemma NeglH.map (hx : K.NeglH S s x) (hf : K.g.Op S s T t f (K.val ^ a)) :
    K.NeglH T t (f x) := by
  intro b
  simpa only [add_sub_cancel] using hf.control_pow (hx (b-a))

end Scale

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
