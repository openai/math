module

public import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.ExternalCurve
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.LocalEstimates
public import OAI.AlgebraicGeometry.ZilberPink.Period.TensorConnection
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Rank

/-!
# Playing a family of derivations
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates

open Period OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open Nonstandard ReturnEstimates
open scoped Matrix.Norms.Elementwise

open FormalFlags Module

abbrev Compat (X : SystemData) (C : Matrix X.X.n X.X.n ℤ) : Prop :=
  ∀ y z, X.X.ω.atVec y z * C.map Int.cast = C.map Int.cast * X.X.ω.atVec y z

abbrev played (X : SystemData) {i : FI} (π : X.i → i) (s : X.X.n → i)
    (θ : Root i) (C) (x : i → ℂ) :=
  let K := curve X.X π s x
  (θ.tan x ⊓ ((act C).comp K).ker).map K.toLinearMap

lemma play_on : ∀ᵂ M, ∀ {X : InternalSystem} [Finite X.rank.E] {y A}, BaseConnection (RingHom.id _) X y A →
    ∀ {i} (π : Selector X.index i) (s : Selector X.rank i) {x : Space i}, ☆(y = x ∘ π) →
    ∀ {u} (D : Derivation (tinyField u) (★ ℂ) (★ ℂ)) {d : Space i},
      (∀ j, D (atIdx x j) = atIdx d j) →
    ∀ {C : Switch X}, Poly u (mnorm C) → ☆(Compat X C) →
      covK A (D.restrictScalars ℚ) (see s x) = curveValues X π s x d ∧
      covK A (D.restrictScalars ℚ) (lift C *ᵥ see s x) = lift C *ᵥ curveValues X π s x d := by
  eventually M =>
  intro X _ y A b i π s x eq u D d hd C poly compat

  have t : DirectionData (RingHom.id _) X (D.restrictScalars ℚ) y ✧(d ∘ π) := by
    intro a
    refine ⟨☆(y a),?_,?_⟩
    · rw [RingHom.id_apply]
    symm
    rw [RingHom.id_apply]
    apply ‡atIdx_match hd
    transfer [eq]; exact ⟨π a,congrFun eq a,rfl⟩
  have k : A (D.restrictScalars ℚ) = form X (read π x) (read π d) := by
    refine (b _ _ t).trans ?_
    unfold form
    lin_transfer [eq]
    rintro rfl; rfl
  unfold covK
  rw [k]

  have sEq : D.restrictScalars ℚ ∘ see s x = see s d := funext (‡via_read s hd)
  rw [cov_mulVec (A := form X _ _) ?_, cov_apply, sEq, ‡expand_keysOut X]
  · exact ⟨rfl,rfl⟩
  · have gv : (lift C).map (D.restrictScalars ℚ) = 0 :=
      Matrix.ext fun i j => D.map_algebraMap ⟨_, ‡tiny_mat poly i j⟩
    rw [gv,add_zero]
    unfold lift form
    lin_transfer [compat]
    exact fun h => h _ _

lemma play_many (l : Bridges) : ∀ᵂ M,
    ∀ {X : InternalSystem} [Finite X.rank.E] {y A}, BaseConnection (RingHom.id _) X y A →
    ∀ {i : Ix}, StdArity i → ∀ {u}, Huge u →
    ∀ {x : Space i} {θ}, Captures (.tiny u) θ x →
    ∀ (π : Selector X.index i) (s : Selector X.rank i), ☆(y = x ∘ π) →
    ∀ {C : Switch X}, Poly u (mnorm C) → ☆(Compat X C) →
    ∀ {h} (L : Fin h → Derivation (tinyField u) (★ ℂ) (★ ℂ)),
      (∀ j, covK A ((L j).restrictScalars ℚ) (lift C *ᵥ see s x) = 0) →
      LinearIndependent (★ ℂ) (fun j => covK A ((L j).restrictScalars ℚ) (see s x)) →
      (h : ★ ℕ) ≤ ☆(finrank ℂ (played X π s θ C x)) := by
  eventually M =>
  intro X _ y A b i hi u hu x θ cap π s eq C poly compat h L hz ind
  have := ‡indexWorld
  have := Ix.finite hi
  let S : iSub ℂ X.rank.E := ☆(played X π s θ C x)
  have m (j) : covK A ((L j).restrictScalars ℚ) (see s x) ∈ asSub ℂ _ S := by
    obtain ⟨d,hd⟩ := ‡(asVec_surjective ℂ) i.E (L j ∘ atIdx x)
    have t := (‡(l.tangent) hi hu cap d).mpr ⟨L j, congrFun hd.symm⟩
    obtain ⟨p,q⟩ := ‡play_on b π s eq (L j) (d := d) (congrFun hd.symm) poly compat
    have z := q.symm.trans (hz j)
    rw [p]
    unfold lift curveValues at z
    unfold curveValues S
    lin_transfer [z,t]
    exact fun z t => ⟨_,⟨t,z⟩,rfl⟩
  have a : h ≤ finrank (★ ℂ) (asSub ℂ _ S) := by
    rw [← Fintype.card_fin h, ← finrank_span_eq_card ind]
    exact Submodule.finrank_mono (Submodule.span_le.mpr (Set.range_subset_iff.mpr m))
  refine (Nat.cast_le (α := ★ ℕ)).mpr a |>.trans_eq ?_
  unfold S
  lin_transfer
  rfl

end OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates
