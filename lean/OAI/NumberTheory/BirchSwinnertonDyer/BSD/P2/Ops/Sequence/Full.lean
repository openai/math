module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Sequence.Signed
import Mathlib.Algebra.Order.Monoid.Prod

/-!
# All contexts; countable limits
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Sequence

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter BSD.SharedCat
open scoped Topology

set_option backward.isDefEq.respectTransparency false

variable {I K : Type} {z : Ribbon}

section Approx

variable {k : SlotKind}

def Near (p : ℕ → Extent z k) (a : Extent z k) : Prop :=
  Tendsto (fun n => |a - p n|.width) atTop (𝓝 0)


variable {p q : ℕ → Extent z k} {a b : Extent z k}

lemma near_self (a : Extent z k) : Near (fun _ => a) a := by simp [Near]

lemma near_of {e : ℕ → ℝ} (h : Tendsto e atTop (𝓝 0))
    (h' : ∀ n, |a - p n|.width ≤ e n) : Near p a :=
  squeeze_zero (fun _ => by simpa using Extent.width_mono (abs_nonneg _)) h' h

lemma Near.combine (hp : Near p a) (hq : Near q b)
    {r : ℕ → Extent z k} {c : Extent z k}
    (h : ∀ n, |c - r n| ≤ |a - p n| + |b - q n|) : Near r c := by
  have ht := Tendsto.add hp hq
  rw [add_zero] at ht
  exact near_of ht fun n => (Extent.width_mono (h n)).trans_eq (Extent.width_add ..)


lemma Near.add (hp : Near p a) (hq : Near q b) : Near (fun n => p n + q n) (a + b) :=
  hp.combine hq fun n => by rw [add_sub_add_comm]; exact abs_add_le _ _

private lemma max_le_sum (x y : ℝ) : max |x| |y| ≤ |x| + |y| :=
  max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))

lemma Near.inf (hp : Near p a) (hq : Near q b) : Near (fun n => p n ⊓ q n) (a ⊓ b) :=
  hp.combine hq fun n x =>
    (abs_min_sub_min_le_max (a x) (b x) (p n x) (q n x)).trans (max_le_sum ..)

lemma Near.sup (hp : Near p a) (hq : Near q b) : Near (fun n => p n ⊔ q n) (a ⊔ b) :=
  hp.combine hq fun n x =>
    (abs_max_sub_max_le_max (a x) (b x) (p n x) (q n x)).trans (max_le_sum ..)

lemma Near.width (hp : Near p a) : Tendsto (fun n => (p n).width) atTop (𝓝 a.width) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun n => norm_nonneg _) ?_ hp)
  intro n
  rw [Real.norm_eq_abs, abs_sub_comm, ← Extent.width_sub]
  exact max_le (Extent.width_mono (le_abs_self _))
    ((Extent.width_neg _).symm.le.trans (Extent.width_mono (neg_le_abs _)))


lemma ε_pos' (n) : 0 < (ε n : ℝ) := by exact_mod_cast ε_pos n

def lower (n : ℕ) (x : ℝ) : ℚ := ⌊x / ε n⌋ * ε n

lemma lower_le (n) (x) : (lower n x : ℝ) ≤ x := by
  simp only [lower, Rat.cast_mul, Rat.cast_intCast]
  exact (le_div_iff₀ (ε_pos' n)).mp (Int.floor_le _)

lemma lower_error (n) (x) : x - lower n x < ε n := by
  simp only [lower, Rat.cast_mul, Rat.cast_intCast]
  exact Int.sub_floor_div_mul_lt _ (ε_pos' _)

/-- Outward rounding on a rational grid. -/
lemma near_round (w : XSpan z) :
    Near (fun n => Extent.bar (lower n w.lo) ((-lower n (-w.hi) : ℚ) : ℝ)) w := by
  have h := ε_zero.add ε_zero
  rw [add_zero] at h
  refine near_of h fun n => ?_
  rw [Rat.cast_neg]
  have hw : w ≤ Extent.bar (lower n w.lo) (-(lower n (-w.hi) : ℝ)) :=
    (Extent.le_bar ..).mpr ⟨lower_le _ _,le_neg.mpr (lower_le ..)⟩
  rw [abs_of_nonpos (sub_nonpos.mpr hw), neg_sub, Extent.width_sub, Extent.width_bar]
  have : w.width = w.hi - w.lo := by
    conv_lhs => rw [← Extent.bar_lo_hi w, Extent.width_bar]
  rw [this]
  linarith [lower_error n w.lo, lower_error n (-w.hi)]

end Approx


/-- Approximation with convergence in absolute mass in every slot. -/
def Approx (r : ℕ → I → Bar K) (a : Ctx z I K) : Prop :=
  ∀ j, Near (fun n => Ctx.bars (r n) j) (a j)

/-- Outward rounding and patch truncation. -/
def cut (a : Ctx z I K) (n : ℕ) (i : I) : Bar K :=
  (((a (i,none)).truncate n, fun k => -lower n (-(a (i,some k)).hi)),
   OrderDual.toDual (fun k => lower n (a (i,some k)).lo))

lemma approx_cut (a : Ctx z I K) : Approx (cut a) a := by
  rintro ⟨i,_|k⟩
  · exact Extent.tendsto_error_truncate (a (i,none))
  · exact near_round (a (i,some k))

lemma approx_const (r : I → Bar K) : Approx (z := z) (fun _ => r) (Ctx.bars r) :=
  fun _ => near_self _

lemma bars_neg (r : I → Bar K) :
    Ctx.bars (z := z) (-r) = -Ctx.bars r :=
  eq_neg_of_add_eq_zero_left (by rw [← Ctx.bars_add, neg_add_cancel, Ctx.bars_zero])

lemma bars_sup (r s : I → Bar K) :
    Ctx.bars (z := z) (r ⊔ s) = Ctx.bars r ⊔ Ctx.bars s := by
  rw [show r ⊔ s = -(-r ⊓ -s) by rw [neg_inf,neg_neg,neg_neg], bars_neg,
    Ctx.bars_inf,bars_neg,bars_neg,neg_inf,neg_neg,neg_neg]


section

variable {r s : ℕ → I → Bar K} {a b : Ctx z I K}

lemma Approx.add (h : Approx r a) (g : Approx s b) : Approx (fun n => r n + s n) (a+b) := by
  intro j
  simp_rw [Ctx.bars_add]
  exact (h j).add (g j)

lemma Approx.inf (h : Approx r a) (g : Approx s b) : Approx (fun n => r n ⊓ s n) (a⊓b) := by
  intro j
  simp_rw [Ctx.bars_inf]
  exact (h j).inf (g j)

lemma Approx.sup (h : Approx r a) (g : Approx s b) : Approx (fun n => r n ⊔ s n) (a⊔b) := by
  intro j
  simp_rw [bars_sup]
  exact (h j).sup (g j)

lemma Approx.vol [Fintype I] [Fintype K] (h : Approx r a) :
    Tendsto (fun n => wideVol (r n)) atTop (𝓝 a.vol) := by
  simp_rw [wideVol, ← Ctx.vol_bars (z := z)]
  exact tendsto_finsetProd _ fun j _ => (h j).width.max tendsto_const_nhds

end

variable [Fintype I] [Fintype K] {P : K → Pencil}
variable {C : Type} [SmallCategory C] [Abelian C] [LengthInf C] {X : C} {p : Palette X}

section Full

variable {b : (I → Bar K) → (I → Twist P) → Subobject X}
variable (s : Scene wideVol id b always)
include s


lemma limit_size {r} {a : Ctx z I K} (h : Approx r a) (t) :
    esize (ctrl X (fun n => b (r n) t)) = ENNReal.ofReal a.vol :=
  ctrl_size _ h.vol (fun _ => s.vol trivial t)

lemma limit_mono {r r'} {a c : Ctx z I K}
    (h : Approx r a) (g : Approx r' c) (le : a ≤ c) (t) :
    ctrl X (fun n => b (r n) t) ≤ ctrl X (fun n => b (r' n) t) := by
  have hull := h.sup g
  rw [sup_eq_right.mpr le] at hull
  rw [finite_unique (ctrl_mono fun _ => s.mono trivial trivial le_sup_right t)
    (limit_size s g t) (limit_size s hull t)]
  exact ctrl_mono fun _ => s.mono trivial trivial le_sup_left t

lemma limit_same {r r'} {a : Ctx z I K} (h : Approx r a) (g : Approx r' a) (t) :
    ctrl X (fun n => b (r n) t) = ctrl X (fun n => b (r' n) t) :=
  (limit_mono s h g le_rfl t).antisymm (limit_mono s g h le_rfl t)

/-- Extend to all contexts, retaining laws and finite witnesses. -/
public theorem Scene.full (hb : p.Plays b always) (z : Ribbon) :
    ∃ d, Scene (fun a : Ctx z I K => a.vol) Ctx.bars d always ∧
      p.next.Plays d always ∧ ∀ r t, d (Ctx.bars r) t = ctrl X (fun _ => b r t) := by
  refine ⟨fun a t => ctrl X (fun n => b (cut a n) t), ?_, ?_,
    fun _ => limit_same s (approx_cut _) (approx_const _)⟩

  · constructor
    · exact fun _ => limit_size s (approx_cut _)
    · exact fun _ _ => limit_mono s (approx_cut _) (approx_cut _)
    · intro a c _ _
      refine (limit_same s (approx_cut _) ((approx_cut a).inf (approx_cut c)) _).trans ?_
      rw [← ctrl_inf]
      simp only [s.meet trivial trivial]
    · intro x m y h i a _ t
      refine le_trans (ctrl_mono fun n => s.cue h i trivial t) ?_
      rw [ctrl_sup]
      exact Finset.sup_mono_fun fun _ _ =>
        (limit_same s ((approx_cut a).add (approx_const _)) (approx_cut _) _).le
  · intro J e k u hk a t _ h
    refine (hb.step hk _ _ (fun _ _ _ => trivial) h).weaken ?_
    intro j _ f hf c _ d
    exact (hf (cut c) (fun _ => trivial) d).trans_eq
      (limit_same s ((approx_cut (a j)).add (approx_cut c)) (approx_cut _) _)

end Full


lemma tendsto_vol_radius (a : Ctx z I K) :
    Tendsto (fun n => (a + .box (.ball (ε n))).vol) atTop (𝓝 a.vol) := by
  refine tendsto_finsetProd _ fun j _ => Tendsto.max ?_ tendsto_const_nhds
  simp [Box.ball]

  simpa using (tendsto_const_nhds (x := (a j).width)).add
    ((ε_zero.add ε_zero).max (tendsto_const_nhds (x := 0)))

@[expose] public def Palette.Final (p : Palette X)
    (b : Ctx z I K → (I → Twist P) → Subobject X) : Prop :=
  ∀ {J : Type} [Countable J] (a : J → Ctx z I K) (t : J → I → Twist P)
    (e : Eqs J) (k : J),
    Possible (fun δ j (x : FM.El X) => x ∈ b (a j + .box (.ball δ)) (t j)) e k →
    ∃ f : J → End X, Satisfies e f ∧ IsUnit (f k) ∧
      ∀ j, f j ∈ p.ops ∧ ∀ c d, (b c d).push (f j) ≤ b (a j + c) (t j + d)

/-- In one last diagonal rank limit, solve all countable requests
and remove padding. -/
public theorem Scene.final {b : Ctx z I K → (I → Twist P) → Subobject X}
    (s : Scene (fun a => a.vol) Ctx.bars b always)
    (hb : p.Plays b always) :
    p.next.Final (fun a t => ctrl X (fun _ => b a t)) := by
  intro J _ a t e k h
  let pad (n : ℕ) : Ctx z I K := .box (.ball (ε n))
  obtain ⟨f,he,hk,hf⟩ := hb.countable e k (fun j n => a j + pad n) t
    (fun _ _ => trivial) (fun u hu n => h u hu _ (ε_pos' n))
  refine ⟨f,he,hk,fun j => ⟨(hf j trivial).1,fun c d => ?_⟩⟩
  refine ((hf j trivial).2 (fun _ => c) (fun _ => trivial) d).trans_eq ?_

  simp only [add_right_comm _ _ c]
  refine s.unpad trivial _ (fun _ => trivial) (fun n => le_add_of_nonneg_right ?_)
    (tendsto_vol_radius _) _
  rw [← Ctx.box_zero]
  exact Ctx.box_le_box _ _ |>.mpr (Box.ball_nonneg (ε_pos' _).le)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Sequence
