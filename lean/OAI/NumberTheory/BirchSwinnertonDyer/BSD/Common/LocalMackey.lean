module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GalRam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SPlace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Completion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GalMackey
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tensor

/-!
# Local-global Mackey for extensions of number fields

For fixed localization references and a place extension, choose a
prolongation from the closure downstairs (completion) to the closure
upstairs. This gives a canonical-once-chosen translator `t` in the global
Galois group downstairs. The translators are double coset representatives.

We allow an arbitrary enumeration `Above v w` of the places over `v`,
so that no reindexing will be required, for instance when considering
finite places only.

We include a tensor decomposition stated as a ring pushout, for use
with Weil restriction.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open Function

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    [Places K] [Places L] [Algebra K L]

section Enumerate

variable {I : Type}

structure Above (v : Place K) (w : I → Place L) : Prop where
  below : ∀ i, (w i).below K = v
  inj : Injective w
  cover : ∀ {z : Place L}, z.below K = v → z ∈ Set.range w

namespace Above
variable {v : Place K} {w : I → Place L}

def equiv (h : Above v w) : I ≃ {z : Place L // z.below K = v} :=
  .ofBijective (fun i => ⟨w i, h.below i⟩) ⟨
    (fun _ _ e => h.inj (congrArg Subtype.val e)),
    fun z => (h.cover z.prop).imp fun _ hz => Subtype.ext hz⟩

theorem finite (h : Above v w) : Finite I :=
  .of_equiv _ h.equiv.symm

variable (L)

theorem fiber (v : Place K) :
    Above v (fun z : {z : Place L // z.below K = v} => z.val) where
  below z := z.prop
  inj := Subtype.val_injective
  cover h := ⟨⟨_, h⟩, rfl⟩

theorem fiberF (v : FPlace K) :
    Above (.finite v) (fun z : {z : FPlace L // z.below K = v} => .finite z.val) where
  below z := congrArg Place.finite z.prop
  inj _ _ e := Subtype.ext (Place.finite.inj e)
  cover {z} e := by
    cases z with
    | infinite => cases e
    | finite z => exact ⟨⟨z, Place.finite.inj e⟩, rfl⟩

theorem fiberI (v : IPlace K) :
    Above (.infinite v) (fun z : {z : IPlace L // z.below K = v} => .infinite z.val) where
  below z := congrArg Place.infinite z.prop
  inj _ _ e := Subtype.ext (Place.infinite.inj e)
  cover {z} e := by
    cases z with
    | finite => cases e
    | infinite z => exact ⟨⟨z, Place.infinite.inj e⟩, rfl⟩

theorem fiberS {S : Finset Nat.Primes} (v : SPlace K S) :
    Above v.val (fun z : {z : SPlace L S // SPlace.below K z = v} => z.val.val) where
  below z := congrArg Subtype.val z.prop
  inj _ _ e := Subtype.ext (Subtype.ext e)
  cover {z} e := ⟨⟨⟨z, (SPlace.below_mem K z).mp (e.symm ▸ v.prop)⟩, Subtype.ext e⟩, rfl⟩

end Above

theorem Above.pushout {v : Place K} {w : I → Place L} (h : Above v w)
    [∀ i, NormedAlgebra v.Completion (w i).Completion]
    (tower : ∀ i, v.IsCompletionTower (w i)) :
    RingPushout (algebraMap K L) (algebraMap K v.Completion)
      (.pi fun i => algebraMap L (w i).Completion)
      (.pi fun i => algebraMap v.Completion (w i).Completion) := by
  refine (RingPushout.tensorProduct K v.Completion L).flip.ofEquiv
    (Place.tensorEquiv w tower h.inj (fun _ => h.cover)).toRingEquiv ?_ ?_
  · refine RingHom.ext fun y => funext fun i => ?_
    exact (Place.tensorEquiv_tmul w tower h.inj (fun _ => h.cover) 1 y i).trans
      (by rw [map_one, one_mul]; rfl)
  · exact RingHom.ext fun x => (Place.tensorEquiv w tower h.inj (fun _ => h.cover)).commutes x

end Enumerate

section Translator
variable {v : Place K} {w : Place L} (hw : w.below K = v)

/-- Local prolongation for an extension. -/
def localLift : letI := w.completionAlg hw
    AlgebraicClosure v.Completion →ₐ[v.Completion] AlgebraicClosure w.Completion :=
  letI := w.completionAlg hw
  GalAbs.lift _ _

/-- Local restriction for an extension. -/
def localRestrict (hw : w.below K = v) : GalAbs w.Completion →ₜ* GalAbs v.Completion :=
  letI := w.completionAlg hw
  GalAbs.restrict (localLift hw)

theorem localRestrict_isOpenEmbedding : Topology.IsOpenEmbedding (localRestrict hw) :=
  letI := w.completionAlg hw
  have := (w.isCompletionTower hw).finiteDimensional
  GalAbs.restrict_isOpenEmbedding (localLift hw)

theorem localRestrict_eq [A : NormedAlgebra v.Completion w.Completion]
    (h : v.IsCompletionTower w) :
    localRestrict h.below = GalAbs.restrict (GalAbs.lift v.Completion w.Completion) := by
  have hb := h.below
  obtain rfl : A = w.completionAlg hb := h.eq_completionAlg
  rfl

namespace Ref

variable (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
    (r : Ref K) (s : Ref L)

/-- Canonical translator. -/
def translator (hw : w.below K = v) : GalAbs K :=
  letI := w.completionAlg hw
  (exists_translator i (r v) (s w) (localLift hw)
    (RingHom.ext fun x => ((w.isCompletionTower hw).comm x).symm)).choose

theorem isTranslator (hw : w.below K = v) :
    letI := w.completionAlg hw
    IsTranslator i (r v) (s w) (localLift hw) (translator i r s hw) :=
  letI := w.completionAlg hw
  (exists_translator i (r v) (s w) (localLift hw)
    (RingHom.ext fun x => ((w.isCompletionTower hw).comm x).symm)).choose_spec

theorem translator_comm (hw : w.below K = v) (σ) :
    GalAbs.restrict i (s.loc w σ) * translator i r s hw =
      translator i r s hw * r.loc v (localRestrict hw σ) :=
  letI := w.completionAlg hw
  (isTranslator i r s hw).comm σ

theorem isTranslator_ofTower [A : NormedAlgebra v.Completion w.Completion]
    (h : v.IsCompletionTower w) :
    IsTranslator i (r v) (s w) (GalAbs.lift _ _) (translator i r s h.below) := by
  have hb := h.below
  obtain rfl : A = w.completionAlg hb := h.eq_completionAlg
  exact isTranslator i r s hb

theorem translator_transport (hw : w.below K = v) (r' : Ref K) (s' : Ref L) :
    translator i r' s' hw * transport r r' v =
      GalAbs.restrict i (transport s s' w) * translator i r s hw := by
  let := w.completionAlg hw
  apply AlgEquiv.ext
  intro x
  apply embedding_injective i
  apply embedding_injective (s' w)
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, isTranslator i r' s' hw, transport_apply,
    GalAbs.restrict_apply, transport_apply, isTranslator i r s hw]

theorem translator_change (hw : w.below K = v)
    (j : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
    (g : GalAbs K) (hg : ∀ x, j (g x) = i x) :
    translator j r s hw = g * translator i r s hw := by
  let := w.completionAlg hw
  exact (isTranslator j r s hw).unique (fun x => by
    rw [AlgEquiv.mul_apply, hg, isTranslator i r s hw])

end Ref
end Translator

open Ref
variable (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
    (r : Ref K) (s : Ref L)
    {v : Place K} {I : Type} {w : I → Place L} (h : Above v w)

/-- Mackey with arbitrary local prolongations. -/
theorem Above.mackey_ofTower
    [∀ a, NormedAlgebra v.Completion (w a).Completion]
    (tower : ∀ a, v.IsCompletionTower (w a))
    (j : ∀ a, AlgebraicClosure v.Completion →ₐ[v.Completion] AlgebraicClosure (w a).Completion)
    (t : I → GalAbs K) (ht : ∀ a, IsTranslator i (r v) (s (w a)) (j a) (t a))
    (h : Above v w) :
    IsCMackey (GalAbs.restrict i) (r.loc v) (fun a => s.loc (w a))
      (fun a => GalAbs.restrict (j a)) t := by
  have := h.finite
  have fd (a) := (tower a).finiteDimensional
  exact galMackey i (r v) (h.pushout tower) _ j ht

/-- Local-global double coset decomposition. -/
theorem Above.mackey :
    IsCMackey (GalAbs.restrict i) (r.loc v) (fun a => s.loc (w a))
      (fun a => localRestrict (h.below a)) (fun a => translator i r s (h.below a)) := by
  let := fun a => (w a).completionAlg (h.below a)
  exact h.mackey_ofTower i r s (fun a => (w a).isCompletionTower (h.below a))
    (fun a => localLift (h.below a)) _ (fun a => isTranslator i r s (h.below a))


namespace Ref
variable {z : Place L}

open GalAbs
open scoped PlaceNorm

/-- The place of L selected by a double coset. Geometrically, translate
the chosen place on Kbar by g and pull back along L ↪ Kbar. -/
def placeOver (v : Place K) (g : GalAbs K) : Place L :=
  v.over (g⁻¹.toAlgHom.comp (embedding i))

theorem placeOver_abs (v : Place K) (g) (x) :
    (placeOver i v g).abs x = v.absClosure (g⁻¹ (embedding i x)) :=
  v.abs_over _ _

theorem placeOver_below (v : Place K) (g) :
    (placeOver i v g).below K = v :=
  v.below_over _

theorem placeOver_left (v : Place K) (a g) :
    placeOver i v (restrict i a * g) = placeOver i v g := by
  apply Place.ext_abs
  intro x
  rw [placeOver_abs, placeOver_abs, mul_inv_rev, ← map_inv, AlgEquiv.mul_apply,
    restrict_embedding]

theorem placeOver_right (v : Place K) (g d) :
    placeOver i v (g * v.loc d) = placeOver i v g := by
  apply Place.ext_abs
  intro x
  rw [placeOver_abs, placeOver_abs, mul_inv_rev, ← map_inv, AlgEquiv.mul_apply,
    v.absClosure_loc]

theorem placeOver_translator (hz : z.below K = v) :
    placeOver i v (translator i (canon K) s hz) = z := by
  let := z.completionAlg hz
  have := (z.isCompletionTower hz).finiteDimensional
  apply Place.ext_abs
  intro x
  rw [placeOver_abs]
  change ‖canon K v _‖ = _
  rw [(isTranslator i (canon K) s hz).embedding]
  exact norm_algHom _ _

theorem placeOver_eq_iff (hz : z.below K = v) (g) :
    placeOver i v g = z ↔
      ∃ a d, g = restrict i a * translator i (canon K) s hz * v.loc d := by
  constructor
  · intro hg
    obtain ⟨a, ⟨z', hz'⟩, d, he⟩ := ((Above.fiber L v).mackey i (canon K) s).cover g
    change g = restrict i a * translator i (canon K) s hz' * v.loc d at he
    rw [he, placeOver_right, placeOver_left, placeOver_translator] at hg
    subst z'
    exact ⟨a, d, he⟩
  · rintro ⟨a, d, rfl⟩
    rw [placeOver_right, placeOver_left, placeOver_translator]

end Ref
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
