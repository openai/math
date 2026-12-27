module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Donation.JetDonation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Model
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothLift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BddLift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Jet.Integral

/-!
# Division bound from an integral model

For good models over ℤp, one can lift p-power torsion points
over the integral first-order jets, proving integrality of
the geometric divided period there.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Donation
open Common Hodge

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct BSD.LocalIntAlgebra

variable {p : Nat.Primes}
local notation "R" => LocalInt ℚ_[p]

private def ring (p : Nat.Primes) : Subring (Jet p 2) :=
  (algebraMap (AInf p) (Jet p 2)).range

private lemma mem_ring (x : Jet p 2) :
    x ∈ ring p ↔ ‖x‖ ≤ 1 :=
  (Jet.unitBall _).symm

local instance : Algebra R (ring p) :=
  ((algebraMap ℚ_[p] (Jet p 2) |>.comp (algebraMap R ℚ_[p])).codRestrict (ring p)
    (fun x => (mem_ring _).mpr (by
      rw [RingHom.comp_apply,norm_algebraMap']
      exact x.property))).toAlgebra

private def red (p : Nat.Primes) :
    ring p →ₐ[LocalInt ℚ_[p]] CpInt p :=
  { (Jet.θ.toRingHom.comp (ring p).subtype).codRestrict (localSubring (Cp p))
      (fun x => (Jet.norm_θ_le x.val).trans ((mem_ring _).mp x.property))
    with commutes' := fun x => Subtype.ext ((Jet.θ.restrictScalars ℚ_[p]).commutes x.val) }

private lemma red_surjective : Function.Surjective (red p) := by
  intro x
  obtain ⟨y,hy,e⟩ := Jet.lift_small x.val x.prop
  exact ⟨⟨y,(mem_ring _).mpr hy⟩,Subtype.ext e⟩

private lemma ker_le :
    RingHom.ker (red p) ≤ (Jet.tangentIdeal p).comap (ring p).subtype :=
  fun _ h => congrArg Subtype.val (show red p _ = 0 from h)

private lemma square : RingHom.ker (red p) ^ 2 = ⊥ := by
  have h := Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr (ker_le (p := p))) 2
  rw [← Ideal.map_pow,Jet.tangentIdeal_sq,Ideal.map_le_iff_le_comap] at h
  exact le_bot_iff.mp (fun _ hx => Ideal.mem_bot.mpr (Subtype.ext (h hx)))

variable {Y : GS ℚ_[p]} (M : GroupModel (LocalInt ℚ_[p]) Y)

private def jPoint : M.scheme.pts (ring p) →+ Y.pts (Jet p 2) :=
  (M.generic.app _).comp (M.scheme.map (ring p).subtype rfl)

/-- Specialization on the generic fiber. -/
@[expose] public def cPoint : M.scheme.pts (CpInt p) →+ Y.pts (Cp p) :=
  (M.generic.app _).comp (M.scheme.map (algebraMap _ _) rfl)

local instance : IsLocalRing (ring p) := by
  let f := algebraMap (AInf p) (Jet p 2)
  have : IsLocalHom f.rangeRestrict := .of_surjective _ f.rangeRestrict_surjective
  change IsLocalRing f.range
  exact .of_surjective f.rangeRestrict f.rangeRestrict_surjective

private lemma theta_point (x) :
    Y.thetaPt (base p) (jPoint M x) = cPoint M (M.scheme.mapPts (red p) x) := by
  refine (M.generic.naturality _ (Jet.θ.restrictScalars ℚ_[p]).comp_algebraMap _).symm.trans ?_
  refine congrArg (M.generic.app _) ?_
  refine (M.scheme.map_map ..).trans ?_
  symm; exact M.scheme.map_map ..

private lemma bdd_point [QuasiCompact M.scheme.scheme.hom]
    (x : ℕ → M.scheme.pts (ring p)) :
    (fun i => jPoint M (x i)) ∈ Y.bddFamiliesOver _ _ :=
  M.generic.app_mem_bddFamilies (M.scheme.map_local_bddFamilies (ring p).subtype
    (f := (algebraMap ℚ_[p] _).comp (algebraMap R ℚ_[p])) rfl
    ⟨1,fun z => (mem_ring _).mp z.property⟩ x)

private lemma cPoint_injective [M.scheme.Separated] [IsIso M.generic] :
    Function.Injective (cPoint M) :=
  ((GS.isIso_iff_app _).mp inferInstance _).1.comp
    (M.scheme.map_injective_sep (IsFractionRing.injective _ _) rfl)

public lemma cPoint_surjective [IsProper M.scheme.scheme.hom] [IsIso M.generic] :
    Function.Surjective (cPoint M) :=
  ((GS.isIso_iff_app _).mp inferInstance _).2.comp
    (M.scheme.map_bijective_valuation rfl).2

variable [Y.IsSplitSemiAV] [M.scheme.IsSmooth] [M.scheme.Separated] [IsIso M.generic]
  (l : Module.Dual ℚ_[p] Y.Lie)

private lemma reading (h : ∀ w, ‖l (M.lie w)‖ ≤ 1) (x : M.scheme.pts (ring p))
    (hx : Y.thetaPt (base p) (jPoint M x) = 0) :
    ‖Y.jetDelta (base p) l (jPoint M x)‖ ≤ 1 := by
  rw [Y.jetDelta_eq (base p) l hx]
  have hr : M.scheme.mapPts (red p) x = 0 :=
    cPoint_injective M (by rw [← theta_point,hx,map_zero])
  have hk := M.scheme.mem_reductionKernel_of_map_eq_zero (red p).toRingHom
    red_surjective _ hr
  let l' := (l.restrictScalars R).comp M.lie
  let f : Module.Dual R M.scheme.Lie :=
    { toFun := fun w => ⟨l' w,h w⟩
      map_add' := fun _ _ => Subtype.ext (map_add l' ..)
      map_smul' := fun _ _ => Subtype.ext (map_smul l' ..) }
  have t := M.scheme.sqCoord_bc (algebraMap R ℚ_[p]) (ring p).subtype rfl square
    (Jet.tangentIdeal_sq p) ker_le f (l.comp M.generic.lie) (fun _ => rfl) ⟨x,hk⟩
  rw [← GS.sqLogCoord_naturality] at t
  exact (congrArg norm t).trans_le ((mem_ring _).mp (Subtype.property _))

public theorem small [QuasiCompact M.scheme.scheme.hom]
    (lift : ∀ x : Y.pts (Cp p), ∀ n : ℕ, p.val ^ n • x = 0 → x ∈ Set.range (cPoint M))
    (h : ∀ w, ‖l (M.lie w)‖ ≤ 1) :
    Small Y l := by
  intro v
  refine (congrArg norm (Y.qTate_one (base p) l v)).trans_le ?_
  let t := Y.tpCp (base p) v
  have lifts (n : ℕ) : ∃ x, Y.thetaPt (base p) (jPoint M x) = t n := by
    obtain ⟨z,hz⟩ := lift (t n) n (t.pow_smul n)
    obtain ⟨x,rfl⟩ := M.scheme.surjective_map_nilpotent _
      (red p).comp_algebraMap red_surjective ⟨2,square⟩ z
    exact ⟨x,(theta_point M x).trans hz⟩
  choose x hx using lifts
  have lim := (Y.jetReading (base p) l).tendsto_division p
    (Y.jet_hasLifts (base p) l) t (bdd_point M x) hx
  refine le_of_tendsto' lim.norm (fun n => ?_)
  rw [← map_nsmul, ← map_neg]
  exact reading M l h _ (by rw [map_neg,map_nsmul,map_neg,map_nsmul,hx,t.pow_smul,neg_zero])

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Donation
