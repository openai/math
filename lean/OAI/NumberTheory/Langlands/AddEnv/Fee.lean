module

public import OAI.NumberTheory.Langlands.Win.Stage.WinGlue
public import OAI.NumberTheory.Langlands.AR.Stationary
public import OAI.NumberTheory.Langlands.AR.Basic

/-! # Modification lattices and local contribution

A local modification is a lattice point `p : Pad S v X` in a bounded
window. For each cut U we charge a fee (additive correction) computed
from its specialized image. Concretely, if p is between scalar shifts
a and b, we have a basic fee a times generic rank; then we add length of
intersection of specialization with p in the window lattice (`fee_send`).
For the whole cut this gives exactly lattice rank of p (`fee_top`).
Fees transform correctly on moving the clock (`fee_shift`). They are
monotone in p; as functions of U they are continuous with an upper
bound. Crucially they are supermodular up to the defect already
priced into the original arithmetic at this window (`fee_super`).
Speaks of fees **before** multiplying by the local weight.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AddEnv

open scoped Ac

set_option autoImplicit false

open Win Win.Stage

variable {I : Type} {n : I → ℝ} {R : AR n}

def stage (S : R.Stationary) (v : I) (X : R.C) : Win.Stage (R.win v X) :=
  ⟨_, R.win_law v X, S.clock v X⟩

abbrev Pad (S : R.Stationary) (v : I) (X : R.C) :=
  (stage S v X).Ground

namespace Pad

variable {S : R.Stationary} {v : I} {X : R.C}
variable {a b d e : ℝ}
variable (U : Sb (R.gen X))

def tally (Z : Sb (R.win v X a b)) := a * rk U + rk (Z ⊓ R.sp v U a b)

lemma slice {C : Ac} [Abel C] [Measured C] {X Y : C} (f : Mor X Y)
    (Z : Sb X) (V : Sb Y) :
    rk (f.pull V ⊓ Z) =
      rk (V ⊓ f.push Z) + rk Z - rk (f.push Z) := by
  rw [inf_comm, inf_comm V]
  have μ := (len C).sb_push_add f (Z ⊓ f.pull V)
  rw [Mor.push_inf_pull, inf_assoc,
    inf_eq_right.mpr (Mor.ker_le_pull f V)] at μ
  simp only [Sb.rk_eq]
  linarith [(len C).sb_push_add f Z]

lemma tally_left (h : d ≤ a) (k : a ≤ b) (Z : Sb (R.win v X a b)) :
    tally U (((R.win v X).ch d b a b).pull Z) = tally U Z := by
  rw [tally, slice, (R.sp_strict v U).push h k, tally]
  simp only [Sb.rk_eq, (R.sp_strict v U).len (h.trans k), (R.sp_strict v U).len k]
  ring

lemma tally_right (h : b ≤ e) (Z : Sb (R.win v X a b)) :
    tally U (((R.win v X).ch a b a e).push Z) = tally U Z := by
  rw [tally, tally, ← Mor.push_inf_pull]
  simp only [Sb.rk_eq]
  rw [Length.sb_push_monic _ ((R.win_law v X).monic _ h)]
  rcases le_total a b with k | k
  · rw [(R.sp_strict v U).pull k h]
  · have z : Z = ⊥ := by
      rw [← Z.range_incl, ((R.win_law v X).isZero k).eq_to Z.incl, Mor.range_zero]
    rw [z, bot_inf_eq, bot_inf_eq]

/-- Degree contribution in local units. -/
def fee : Pad S v X → ℝ :=
  DirectLimit.lift (stage S v X).widen (fun _ => tally U)
    fun i j h Z => by
      change tally U Z = tally U (((R.win v X).ch j.a j.b i.a j.b).pull _)
      rcases le_max_iff.mp ((le_max_left ..).trans h.2.2) with k | k
      · rw [le_antisymm h.1 k]
        simpa using (tally_right U h.2.1 Z).symm
      · rw [tally_left U h.1 k, tally_right U h.2.1]

lemma fee_send (Z : Sb (R.win v X a b)) :
    fee U ((stage S v X).send Z) = a * rk U + rk (Z ⊓ R.sp v U a b) :=
  rfl

lemma fee_scalar (c : ℝ) :
    fee U ((stage S v X).scalar c) = c * rk U := by
  rw [scalar, fee_send]
  simp

@[simp] lemma fee_zero : fee U (0 : Pad S v X) = 0 :=
  (fee_scalar U 0).trans (zero_mul _)

lemma fee_bot (p : Pad S v X) : fee ⊥ p = 0 :=
  (stage S v X).ind (P := fun p => fee ⊥ p = 0)
    (fun _ => by simp [fee_send, R.sp_bot]) p

lemma fee_top (p : Pad S v X) : fee ⊤ p = rk p := by
  induction p using (stage S v X).ind with
  | _ Z =>
    rw [fee_send, R.sp_top, inf_top_eq, rk_send, mul_comm]
    simp [Sb.rk_eq, stage]

lemma fee_shift (p : Pad S v X) (c : ℝ) :
    fee U (BT.shift p c) = fee U p + c * rk U := by
  induction p using (stage S v X).ind with
  | @h a b Z =>
    have inf : (stage S v X).send
        ((stage S v X).clock.move c Z ⊓ R.sp v U (a + c) (b + c)) =
        BT.shift ((stage S v X).send (Z ⊓ R.sp v U a b)) c := by
      rw [← Stage.inf_send, ← Stage.inf_send, shift_inf, shift_send, shift_send,
        ← S.move_sp]
      rfl
    have m := congrArg rk inf
    rw [rk_send, rk_shift, rk_send] at m
    rw [shift_send, fee_send, fee_send]
    rw [show BT.mass _ = (stage S v X).rate from rfl] at m
    linarith

lemma fee_mono : Monotone (fee U : Pad S v X → _) :=
  fun p q => (stage S v X).ind₂ (P := fun p q => p ≤ q → fee U p ≤ fee U q) (fun _ _ => by
    rw [fee_send, fee_send, Stage.send_le]
    exact fun h => add_le_add le_rfl
      (rk_strictMono.monotone (inf_le_inf h le_rfl))) p q

lemma continuous_fee (p : Pad S v X) : Continuous fun U => fee U p := by
  induction p using (stage S v X).ind with
  | @h a b Z =>
    have sp : LipschitzWith ⟨max (b - a) 0, le_max_right ..⟩
        (fun U : Sb (R.gen X) => R.sp v U a b) :=
      LipschitzWith.of_dist_le_mul fun U V => R.dist_sp v U V a b
    simp only [fee_send]
    let := RankMetric.topologicalLattice (Sb (R.win v X a b))
    exact (continuous_const.mul continuous_rk).add (continuous_rk.comp
      (continuous_const.inf sp.continuous))

lemma fee_bdd (p : Pad S v X) : ∃ c, ∀ U, fee U p ≤ c := by
  induction p using (stage S v X).ind with
  | @h a b Z =>
    let t := max 0 (max a b)
    use t * rk (⊤ : Sb (R.gen X))
    intro U
    have high : (stage S v X).send Z ≤ (stage S v X).scalar t :=
      (send_le _ |>.mpr le_top).trans (by
        rw [send_top]
        exact scalar_mono _ (le_max_right ..))
    exact (fee_mono U high).trans ((fee_scalar U t).le.trans
      (mul_le_mul_of_nonneg_left (rk_strictMono.monotone le_top) (le_max_left ..)))

private lemma meet_rank {α : Type*} [Lattice α] [Ranked α]
    (Z x y l h : α) (lo : l ≤ x ⊓ y) (up : x ⊔ y ≤ h) :
    rk (Z ⊓ x) + rk (Z ⊓ y) ≤
      rk (Z ⊓ h) + rk (Z ⊓ l) + (rk (x ⊓ y) - rk l) := by
  rw [← rk_sup_add_rk_inf, show Z ⊓ x ⊓ (Z ⊓ y) = Z ⊓ (x ⊓ y) by
    rw [inf_inf_inf_comm, inf_idem], add_assoc]
  refine add_le_add (rk_strictMono.monotone (sup_le
    (inf_le_inf le_rfl <| le_sup_left.trans up)
    (inf_le_inf le_rfl <| le_sup_right.trans up))) ?_
  linarith [rk_sup_add_rk_inf Z l, rk_sup_add_rk_inf Z (x ⊓ y),
    rk_strictMono.monotone (sup_le_sup (le_refl Z) lo)]

lemma fee_super (V : Sb (R.gen X)) (p : Pad S v X) :
    ∃ a b, fee U p + fee V p ≤
      fee (U ⊔ V) p + fee (U ⊓ V) p + R.defect v U V a b := by
  induction p using (stage S v X).ind with
  | @h a b Z =>
    refine ⟨a, b, ?_⟩
    simp only [fee_send]
    rw [add_add_add_comm, add_add_add_comm (a * _) _ (a * _) (rk (Z ⊓ R.sp v (U ⊓ V) a b)),
      ← mul_add, ← mul_add, rk_sup_add_rk_inf, add_assoc (_ * _) _ (R.defect ..)]
    refine add_le_add le_rfl ?_
    exact meet_rank _ _ _ _ _ (R.sp_inf_le ..)
      (sup_le (R.sp_mono v le_sup_left _ _) (R.sp_mono v le_sup_right _ _))

end Pad
end OAI.NumberTheory.Langlands.AddEnv
