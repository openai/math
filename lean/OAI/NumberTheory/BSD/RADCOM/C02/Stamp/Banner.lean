module
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Raw
public import OAI.NumberTheory.HeckeWeil.T.WidthAPI
import OAI.NumberTheory.HeckeWeil.T.Basic.Norm

/-!
# Spectator diagonal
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

/-- Diagonal on the sites `insert 0 s`. -/
@[instance_reducible] def banner (K : Type) [Field K] (R : Type) [Finite R]
    (s : Finset Plane) : Gen K Unit where
  X := R
  view := View.copies (insert 0 s) id
  sep := fun _ _ h => h 0 (Finset.mem_insert_self ..)
  s := 0
  hs := .zero
  T := Matrix.of fun _ _ => 1

lemma ask_banner [ScoreAPI] [WidthAPI] (na : ¬ C.arch)
    (P : Price Site C) (R : Type) [Finite R] [Nonempty R] (s : Finset Plane) :
    ask P (banner K R s) =
      ↑(width (insert 0 s) * Real.log (Nat.card R) : ℝ) := by
  let := Fintype.ofFinite R
  let := C.full_of_nonarch na
  change P.score ((View.copies (insert 0 s) (id : R → R)).map (cloud 1)) 0 (fun _ => 1) = _
  rw [View.map_copies, P.score_ghz ((Finset.insert_nonempty _ _).image _), width_cloud]
  simp [C.c_nonarch na, OAI.NumberTheory.ExtendedRiemannHypothesis.soft_const, Nat.card_eq_fintype_card]

end OAI.NumberTheory.HeckeWeil.T.Gen

namespace OAI.NumberTheory.BSD.RADCOM.Stamp

variable {K : Type} [Field K] [CharZero K] {I : Type 1} {S : Setup K I}
  {τ : Type} {D : Decor τ} {L : Layout τ} {s : Spec S}

variable {R : I → Type} [∀ i, Finite (R i)]

omit [CharZero K] in
lemma caged_banner {u : Ultrafilter I} {t : I → Finset Plane} {b : ℝ}
    (hb : ∀ᶠ i in u, ∀ p ∈ t i, ‖p‖ ≤ b) :
    Caged u (fun i => Gen.banner K (R i) (t i)) := by
  refine ⟨max b 0, hb.mono fun i hi p hp => ?_⟩
  rcases Finset.mem_insert.mp (View.supp_copies (insert 0 (t i)) id hp) with rfl|h
  · simp
  · exact le_max_of_le_left (hi p h)

lemma Spec.ask_banner [ScoreAPI] [WidthAPI] [∀ i, Nonempty (R i)]
    (s : Spec S) (t : I → Finset Plane) :
    s.ask (fun i => Gen.banner K (R i) (t i)) =
      ↑(s.mkMoney fun i => width (insert 0 (t i)) * Real.log (Nat.card (R i))) :=
  Money.bill_of_coe (Eventually.of_forall fun _ => Gen.ask_banner (S.na _) ..)

end OAI.NumberTheory.BSD.RADCOM.Stamp
