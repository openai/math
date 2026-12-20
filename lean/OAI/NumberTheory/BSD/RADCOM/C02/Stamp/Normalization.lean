module
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Banner
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Single

/-!
# Normalization at origin
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open Filter
open OAI.NumberTheory.HeckeWeil.T
open scoped Classical
open OAI.NumberTheory.BSD.RADCOM.Layout

namespace OAI.NumberTheory.HeckeWeil.T.Gen

variable {K : Type} [Field K] {C : Tariff K}
  {R A : Type}

lemma exposed_wire [ScoreAPI] [WidthAPI] (na : ¬ C.arch) (P : Price Site C)
    {dir : Plane} (unit : ‖dir‖ = 1) {J : ℝ} (hJ : 0 ≤ J)
    (R : Type) [Finite R] [Nonempty R] :
    exposed P dir J (wire K R 0) = ↑(J * Real.log (Nat.card R) : ℝ) := by
  let : C.Full := ⟨fun h => (na h).elim⟩
  let p := -(J • dir)
  have w : width (insert 0 ({p} : Finset Plane)) = J := by
    rw [width_pair, dist_zero_left, norm_neg, norm_smul, unit, mul_one,
      Real.norm_eq_abs, abs_of_nonneg hJ]
  rw [exposed_eq]
  refine Eq.trans ?_ ((ask_banner na P R {p}).trans (by rw [w]))
  refine ask_congr P (fun r => (r,r)) id ?_ ?_ (fun i _ => ⟨i,rfl⟩) (fun _ => rfl) ?_
  · intro q r s
    change ((q = 0 → r = s) ∧
      (∀ t : Plane, t - J • dir = q → t = 0 → r = s)) ↔
      (q ∈ insert 0 ({p} : Finset Plane) → r = s)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h,k⟩ (e|e)
      · exact h e
      · exact k 0 ((zero_sub _).trans e.symm) rfl
    · intro h
      refine ⟨fun e => h (.inl e), ?_⟩
      rintro t e rfl
      exact h (.inr (e.symm.trans (zero_sub _)))
  · rintro ⟨r,s⟩ h
    change R at s
    change (wire K R 0).T r s ≠ 0 at h
    simp [wire_apply] at h
    subst s
    exact ⟨r,rfl⟩
  · intro i
    change (wire K R 0).T i i = 1
    simp [wire_apply]

end OAI.NumberTheory.HeckeWeil.T.Gen

namespace OAI.NumberTheory.BSD.RADCOM.Stamp

variable {K : Type} [Field K] [CharZero K] {I : Type 1} {S : Setup K I}
  {τ : Type} {D : Decor τ} {L : Layout τ} {s : Spec S}

variable [ScoreAPI] [WidthAPI] {J : ℝ}

lemma Spec.ask_peel_origin (s : Spec S) (D : Decor τ) (hJ : 0 ≤ J)
    (R : I → Type) [∀ i, Finite (R i)] [∀ i, Nonempty (R i)] :
    s.ask (fun i => Gen.peel D.dir J (origin K R i)) = ↑(s.rowPrice J R) :=
  Money.bill_of_coe (Eventually.of_forall fun _ => Gen.exposed_wire (S.na _) _ D.unit hJ _)

lemma Hand.q_origin (F : Hand s D) (L) (hJ : 0 ≤ J)
    (R : I → Type) [∀ i, Fintype (R i)] [∀ i, Nonempty (R i)] :
    F.q J (origin K R) (origin K (fun i => R i × D.Let L)) = 0 := by
  rw [q, m, F.val_origin_right L caged_origin, s.ask_peel_origin D hJ]
  simp only [← WithBot.coe_add, add_neg_cancel_right, add_neg_cancel, WithBot.coe_zero]

end OAI.NumberTheory.BSD.RADCOM.Stamp
