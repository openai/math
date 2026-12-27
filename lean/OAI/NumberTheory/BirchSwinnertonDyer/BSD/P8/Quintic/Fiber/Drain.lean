module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Current
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Stationary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Ceiling
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Chart
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.PassKeel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PadicLog
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GalDescent

/-!
# Draining the nontrivial isotypic components

Take the critical classes from `Current` with nonzero twisted L-values
and apply `Helix`: each class gives a Fourier vanishing condition on
logs of points. Use them jointly (all nontrivial characters) to show
the Gal-action is trivial on logs, then on points since there's no torsion.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber
open scoped LocalNorm
open Common Filter

variable (E : EC ℚ)

section

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [Algebra H K]

private noncomputable def enter : E.pts H →+ E.boundedOver K :=
  (E.extend H K).codRestrict _ fun _ => by
    rw [GS.boundedOver,GS.bounded_eq_top_of_isAV]; trivial

private noncomputable def read (x : E.pts H) : K :=
  E.readingOver K (E.padicLogOver K (enter E K x))


private theorem read_injective [IsAddTorsionFree (E.pts H)] :
    Function.Injective (read E K) := by
  intro x y h
  unfold read at h
  erw [← sub_eq_zero, ← map_sub, E.readingOver_zero_iff, ← map_sub, ← map_sub,
    GS.padicLogOver, GS.padicLog_eq_zero,isOfFinAddOrder_iff_nsmul_eq_zero] at h
  obtain ⟨n,hn,e⟩ := h
  erw [← map_nsmul (enter E K)] at e
  rw [← sub_eq_zero, ← smul_eq_zero_iff_right hn.ne']
  exact (map_eq_zero_iff _ (E.toGS.extend_injective H K)).mp (congrArg Subtype.val e)

omit [Algebra H K] in
private theorem log_map (i : K →+* K) (hi : Continuous i)
    {f g : ℚ →+* K} (e : i.comp f = g)
    (x : (E.toGS.bc f).bounded) (y : (E.toGS.bc g).bounded)
    (h : E.map i e x.val = y.val) :
    (E.toGS.bc g).padicLog y = E.lieMap i e ((E.toGS.bc f).padicLog x) := by
  subst g
  have e : y = (E.toGS.bc f).boundedBaseChange i hi x := Subtype.ext h.symm
  subst y
  exact (E.toGS.bc f).padicLog_boundedBaseChange i hi x


private theorem read_map (g : K →ₐ[ℚ] K) (hg : Continuous g)
    (s : Gal(H/ℚ)) (hs : ∀ a, algebraMap H K (s a) = g (algebraMap H K a))
    (x : E.pts H) : read E K (s • x) = g (read E K x) := by
  have act : E.mapPts g (E.extend H K x) = E.extend H K (s • x) := by
    rw [GS.smul_pts,GS.extend, GS.mapPts_mapPts,GS.mapPts_mapPts]
    rw [show (IsScalarTower.toAlgHom ℚ H K).comp s.toAlgHom = _ from
      AlgHom.ext (show ∀ a, _ = g.comp (IsScalarTower.toAlgHom ℚ H K) a from hs)]
  unfold read GS.padicLogOver
  erw [log_map E K _ hg g.comp_algebraMap (enter E K x) (enter E K (s • x)) act]
  exact E.toGS.lieBasisOver_repr_lieMapOver E.readingBasis g _ 0

end

private theorem contains : ∀ᶠ K : Port coil in atTop, Nonempty (Algebra H K) := by
  let i : H →ₐ[ℚ] AlgebraicClosure ℚ_[coil] := IsAlgClosed.lift
  let b := Module.finBasis ℚ H
  have h : ∀ᶠ K : Port coil in atTop, ∀ j, i (b j) ∈ K.toIntermediateField := by
    rw [eventually_all]
    intro j
    filter_upwards [eventually_ge_atTop
      (FiniteGaloisIntermediateField.adjoin ℚ_[coil] {i (b j)})]
      with K h using FiniteGaloisIntermediateField.adjoin_simple_le_iff.mp h
  filter_upwards [h] with K hk
  refine ⟨(i.toRingHom.codRestrict K.toIntermediateField ?_).toAlgebra⟩
  intro x
  rw [← b.sum_repr x,map_sum]
  refine sum_mem fun j _ => ?_
  rw [Algebra.smul_def,map_mul,eq_ratCast (algebraMap ℚ H), map_ratCast]
  exact mul_mem (SubfieldClass.ratCast_mem ..) (hk j)

private noncomputable def shift (K : Port coil) (g : Gal(K/ℚ_[coil])) : Five :=
  turn ((ratPlace coil).loc (K.up g))

private theorem intertwine (K : Port coil) [Algebra H K] (g : Gal(K/ℚ_[coil]))
    (x : H) : algebraMap H K (rot (shift K g) x) = g (algebraMap H K x) := by
  apply Subtype.ext
  rw [← K.up_apply]
  exact turn_local (K := ℚ_[coil]) (ratPlace coil).prolong.toRingHom
    ((algebraMap K _).comp (algebraMap H K)) (K.up g) x

private theorem read_gal (K : Port coil) [Algebra H K] (g : Gal(K/ℚ_[coil]))
    (x : E.pts H) : read E K (rot (shift K g) • x) = g (read E K x) :=
  read_map E K g.toRingEquiv.toRingHom.toRatAlgHom
    g.toLinearMap.continuous_of_finiteDimensional _ (intertwine K g) x

open P6.Patch in
private theorem zero_cf (χ : Γ →* ℤ_[coil]) (hχ : ∀ g, turn g = 0 → χ g = 1)
    (t : Γ → E.cofShape → ℤ_[coil]) (ht : Continuous t)
    (law : Law (E.gear coil χ) t)
    (w : Warp coil) (K : Type) [NontriviallyNormedField K] [LocalFld K] [Algebra H K]
    (i : AlgebraicClosure ℚ →+* AlgebraicClosure K) (x : E.pts H) :
    E.keelCF w i (enter E K x).val (fun g j => w.base (t (GalAbs.ratRest i g) j)) = 0 := by
  obtain ⟨a,ha,e⟩ := vanishing E χ hχ t ht law i
  simp_rw [← ha]
  rw [E.keelCF_Z,show (enter E K x).val = E.extend H K x by rfl,e]
  simp

private theorem trace_zero (src : Source E) (hne : Twisted E) (w : Warp coil) :
    ∀ᶠ K : Port coil in atTop, ∀ (j : Five), j ≠ 0 → ∀ [Algebra H K] (x : E.pts H),
      E.readingTrace w (fun g => z (j * turn g)) K (enter E K x) = 0 := by
  refine eventually_all.mpr fun j => eventually_all.mpr fun hj => ?_
  obtain ⟨χ,y,t,v,hχ,ht,law,vne,pass⟩ := pulse E w src hne j hj
  filter_upwards [EC.pass_iff.mp pass] with K k inst x
  refine (mul_eq_zero.mp ?_).resolve_left vne
  refine (k (enter E K x)).symm.trans ?_
  exact mul_eq_zero_of_right _ (@zero_cf E χ hχ t ht law w K
    (inferInstance : NontriviallyNormedField K) (inferInstance : LocalFld K) inst K.emb x)

private theorem trace_read (K : Port coil) [Algebra H K]
    (j : Five) (w : Warp coil) (x : E.pts H) :
    (∑ g, (z (j * shift K g))⁻¹ * w.iso (g (read E K x))) =
      E.readingTrace w (fun g => z (j * turn g)) K (enter E K x) := by
  rfl

public theorem drain (src : Source E) (hne : Twisted E) (hc : Counts E.toAV) :
    Calm E.toAV := by
  have := torsion_free _ hc
  obtain ⟨w⟩ := (inferInstance : Nonempty (Warp coil))
  obtain ⟨K,⟨inst⟩,hz⟩ := (contains.and (trace_zero E src hne w)).exists
  refine ⟨this,E.toGS.extend_injective ..,fun x => E.toGS.gal_descend x (fun g => ?_)⟩
  obtain ⟨i,rfl⟩ := rot.surjective g
  have f := fourier_cancel (shift K) (fun r => w.iso (read E K (rot r • x))) (fun j hj r => by
    refine Eq.trans ?_ (hz j hj (rot r • x))
    refine Eq.trans ?_ (trace_read E K _ _ _)
    refine Finset.sum_congr rfl fun σ _ => ?_
    dsimp only
    rw [show rot (shift K σ+r) = rot (shift K σ) * rot r from (orbit.mul ..).symm, mul_smul]
    exact congrArg (fun a : K => (z (j * shift K σ))⁻¹ * w.iso a)
      (read_gal E K σ (rot r • x))) i
  rw [rot_zero,one_smul] at f
  exact read_injective E K (Subtype.ext (w.iso.injective f))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber
