module

public import OAI.AlgebraicGeometry.ZilberPink.Jet.ReturnData
import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.TranslateAction

/-!
# Mark the packet columns

Orbit marking using MumfordTate quills and wheels on
the (not necessarily saturated) orbit-basis coordinates.
As *Arithmetic estimates*: cf. especially Tune Parcels, Badge.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jet

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Grid
open Nonstandard Period Matrix
open scoped Matrix.Norms.Elementwise

namespace Orbit
open MumfordTate
local notation "O" => ℤ_[2]
variable {H : Hall} {I : Type} [Fintype I] [DecidableEq I]
  {ρ : H.Anchor →* GL I O} {v : I → O}
  {q : ℕ} {A : Matrix I (Fin q) O}

omit [Fintype I] [DecidableEq I] in
lemma injective {D : ℝ} (s : MinorBound A D) : Function.Injective A.mulVec := by
  obtain ⟨e,h⟩ := s
  have d : (A.submatrix e id).det ≠ 0 := by intro z; norm_num [z] at h
  exact fun _ _ b =>
    mulVec_injective_iff.mpr (linearIndependent_cols_of_det_ne_zero d) (congrArg (· ∘ e) b)

lemma action (b : TranslateColumns ρ v A) (inj : Function.Injective A.mulVec) (c : Continuous ρ) :
    ∃ φ : H.Anchor →* GL (Fin q) O,
      (∀ a, A * (φ a).val = (ρ a).val * A) ∧ Continuous φ := by
  have i : Function.Injective (fun m : Matrix (Fin q) (Fin q) O => A * m) := by
    intro m n h
    ext j k
    have e : m.col k = n.col k := inj (congrArg (fun r => r.col k) h)
    exact congrFun e j
  have lifts a : ∃ m : Matrix (Fin q) (Fin q) O, A * m = (ρ a).val * A := by
    choose g hg using b.hit
    choose x hx using fun j => b.spans (a * g j)
    refine ⟨of fun i j => x j i, Matrix.ext fun i j => ?_⟩
    specialize hx j
    rw [map_mul,Units.val_mul, ← mulVec_mulVec,hg] at hx
    exact congrFun hx i
  choose m hm using lifts
  let φ : H.Anchor →* Matrix (Fin q) (Fin q) O := {
    toFun := m
    map_one' := i (by simp [hm])
    map_mul' a b := i (by dsimp; rw [hm,map_mul,Units.val_mul,
      ← Matrix.mul_assoc A,hm,Matrix.mul_assoc,Matrix.mul_assoc,hm])
  }

  have : CompactSpace (Matrix (Fin q) (Fin q) O) :=
    inferInstanceAs (CompactSpace (Fin q → Fin q → O))
  have emb := (continuous_const.matrix_mul continuous_id).isClosedEmbedding i
  have e : Continuous m := emb.isInducing.continuous_iff.mpr <| by
    simp only [Function.comp_def,id_eq,hm]
    exact (Units.continuous_val.comp c).matrix_mul continuous_const
  exact ⟨φ.toHomUnits,hm,Units.continuous_iff.mpr ⟨e,e.comp continuous_inv⟩⟩

omit [Fintype I] [DecidableEq I] in
lemma spaced_times {D : ℝ} (s : MinorBound A D) (g : GL (Fin q) O) :
    MinorBound (A * g.val) D := by
  obtain ⟨e,h⟩ := s
  have u : ‖g.val.det‖ = 1 := PadicInt.norm_units (GeneralLinearGroup.det g)
  refine ⟨e,?_⟩
  change 1 ≤ D * ‖(A.submatrix e id * g.val).det‖
  rwa [det_mul,norm_mul,u,mul_one]

lemma beacon {D : ℝ} (b : TranslateColumns ρ v A) (s : MinorBound A D) (c : Continuous ρ) (m : ℕ) :
    ∃ o : Request H (Option (Fin q)), Nat.card o.dart.I ≤ 2^(m * q^2) ∧
      (∀ a, MinorBound ((ρ a).val * A) D) ∧
      ∀ a j, o.dart.act a (o.tag o.home) = o.tag (some j) →
        ∃ t, ((ρ a).val * A) *ᵥ t = v ∧
          ∀ i, PadicInt.toZModPow m (t i) =
               PadicInt.toZModPow m (if i = j then 1 else 0) := by
  have inj := injective s
  obtain ⟨φ,e,cont⟩ := action b inj c
  obtain ⟨dart,tag,card,colors⟩ := quill cont (wheel m) (wheel_lc m) (wheel_stable m)
  rw [wheel_card, Fintype.card_prod, Fintype.card_fin, ← sq] at card
  choose g hg using b.hit
  refine ⟨⟨dart,fun i => Option.elim i (tag 1) (fun j => tag (φ.rangeRestrict (g j)⁻¹)),none⟩,
    card,fun a => by rw [← e]; exact spaced_times s _, ?_⟩

  intro a j h
  have k := colors (φ.rangeRestrict (g j)⁻¹) a h
  change (φ a)⁻¹.val.map _ = (φ (g j)⁻¹)⁻¹.val.map _ at k
  rw [map_inv,inv_inv] at k
  obtain ⟨r,hr⟩ := b.spans 1
  simp only [map_one, Units.val_one, one_mulVec] at hr
  have u : (φ (g j)).val *ᵥ r = Pi.single j 1 := inj <| by
    rw [mulVec_mulVec,e, ← mulVec_mulVec,hr,hg,mulVec_single_one]
  refine ⟨(φ a)⁻¹.val *ᵥ r, ?_, fun i => ?_⟩
  · rw [← e,mulVec_mulVec,Matrix.mul_assoc,Units.mul_inv, Matrix.mul_one, hr]
  · rw [RingHom.map_mulVec,k, ← RingHom.map_mulVec,u,Pi.single_apply]

end Orbit
end OAI.AlgebraicGeometry.ZilberPink.Jet
