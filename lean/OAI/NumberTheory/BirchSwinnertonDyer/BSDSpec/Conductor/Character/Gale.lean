module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Wheel.Step.Sundermark
public import OAI.NumberTheory.BirchSwinnertonDyer.Scene
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Wheel.Bight
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Gyre
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gust
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor.Character.Local
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Completion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalResidue

/-!
# Relaxed classes at the conductor
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD Common P8

namespace BSDSpec.Conductor.Character
open CRep

private theorem drop {F E : Type}
    [NontriviallyNormedField F] [LocalFld F] [NontriviallyNormedField E] [LocalFld E]
    [NormedAlgebra F E] (A : AV F) (h : A.Good)
    {p : Nat.Primes} (hp : (p.val : LocalRes F) ≠ 0)
    (ψ : GalAbs F →ₜ* Multiplicative (ZMod p.val))
    (hn : ∃ g ∈ localInertia F, ψ g ≠ 1)
    (j : AlgebraicClosure F →ₐ[F] AlgebraicClosure E)
    (hj : ∀ σ, ψ (GalAbs.restrict j σ) = 1)
    (x : A.S1 (.lev p.val)) :
    (A.bc (algebraMap F E)).coast _ (A.bcSlice _ (algebraMap F E) x) = 0 := by
  obtain ⟨z,rfl⟩ := H1.mk_surjective x
  apply (h.far_iff hp j z).mpr
  intro σ hs
  let f : localInertia F →* Multiplicative (A.torsGal p.val) :=
    { toFun := fun g => Multiplicative.ofAdd (z g)
      map_one' := z.one
      map_mul' := fun g g' => by
        change z (g.val*g'.val) = z g.val + z g'.val
        erw [z.mul, h.inertia_tors hp g.property] }
  obtain ⟨g,hg,hg'⟩ := hn
  exact inertia_mod_factor hp f (z.continuous.comp continuous_subtype_val)
    (fun x => Subtype.ext (z x).property)
    (ψ.toMonoidHom.comp (localInertia F).subtype)
    (ψ.continuous.comp continuous_subtype_val) ⟨⟨g,hg⟩,hg'⟩
    ⟨_,(restrict_mem_localInertia j σ).mpr hs⟩ (hj σ)

variable {p q : Nat.Primes} {n : ℕ}

attribute [local instance_reducible] Nat.Primes

private theorem quiet_over (χ : Character q n) (v : FPlace ℚ)
    (D : Type) [NontriviallyNormedField D] [LocalFld D]
    [Algebra (K q n) D] [NormedAlgebra v.Completion D]
    (j : AlgebraicClosure v.Completion →ₐ[v.Completion] AlgebraicClosure D)
    (σ : GalAbs D) :
    χ.abs (v.loc (GalAbs.restrict j σ)) = 1 := by
  let i : K q n →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  rw [← χ.κ_quotient i]
  refine (congrArg χ.κ (show GalAbs.quotient i (v.loc (GalAbs.restrict j σ)) = 1 from ?_)).trans
    (map_one _)
  refine AlgEquiv.ext (fun x => ?_)
  change GalAbs.quotient i _ x = x
  apply i.injective
  apply v.prolong.injective
  apply j.injective
  change j (v.prolong (i _)) = j (v.prolong (i x))
  rw [GalAbs.quotient_apply,v.loc_apply,GalAbs.restrict_apply]
  let f := (j.toRingHom.toRatAlgHom.comp v.prolong).comp i
  have hx : j (v.prolong (i x)) =
      algebraMap (K q n) _ (f.restrictNormal _ x) := (f.restrictNormal_commutes (K q n) x).symm
  rw [hx,IsScalarTower.algebraMap_apply _ D _, σ.commutes]

private theorem wet_q [Places (K q n)]
    (χ : Character q n) (E : AV ℚ) (hg : E.GoodAt (ratPlace q)) (hp : p.val ∣ n)
    (w : FPlace (K q n)) (hw : w.below ℚ = ratPlace q)
    (x : E.S1 (.lev p.val)) :
    (E.toGS.bc (algebraMap ℚ (K q n))).Wet (.finite w) (E.bcSlice _ _ x) := by
  let v := ratPlace q
  let := w.completionAlg hw
  rw [E.wet_tower (.finite v) _ _ (w.completionMap_algebraMap hw)]
  have := charP_localRes v.Completion q.val
  have hn : (p.val : LocalRes v.Completion) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff _ q.val]
    exact Nat.not_dvd_of_pos_of_lt p.property.pos ((χ.lower hp).lt)
  let c := χ.lower hp
  let f : GalAbs ℚ →ₜ* Multiplicative (ZMod p.val) :=
    ⟨c.abs,c.abs_lc.continuous⟩
  apply drop (E.locAV v) hg hn (f.comp v.loc) _ (GalAbs.lift v.Completion w.Completion)
  · intro σ
    let r := ZMod.castHom hp (ZMod p.val)
    exact show r (χ.abs (v.loc _)).toAdd = 0 from by
      rw [χ.quiet_over]
      exact map_zero _
  · obtain ⟨_,⟨g,hg',rfl⟩,he⟩ := c.abs_inertia_onto (Multiplicative.ofAdd 1)
    exact ⟨g,hg',show c.abs (v.loc g) ≠ _ from he ▸ (one_ne_zero (α := ZMod p.val))⟩

public theorem funnel {p q : Nat.Primes} {n : ℕ} [NeZero n]
    (χ : Character q n) (E : AV ℚ)
    (hg : E.GoodAt (ratPlace q)) (hp : p.val ∣ n) :
    Wheel.Step.Ashore.Funnel (χ.wheel E).absolute (.finite (ratPlace q)) p := by
  let := Places.canonical (K q n)
  intro x hx
  apply (Wheel.diag_s1_sel E χ.κ (Wheel.basisEmb _) _ x).mpr
  apply (GS.sel_wet (E.toGS.bc _) _).mpr
  intro w
  by_cases hw : w.below ℚ = .finite (ratPlace q)
  · cases w with
    | finite w => exact χ.wet_q E hg hp w (Place.finite.inj hw) x
    | infinite => cases hw
  · apply E.wet_over
    exact (E.wet_iff _ x).mpr ((E.mem_slack _ _ x).mp hx _ hw)

end BSDSpec.Conductor.Character

end OAI.NumberTheory.BirchSwinnertonDyer
