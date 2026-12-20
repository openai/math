module
public import OAI.NumberTheory.EllipticRank.Apex.Wind.Width
public import OAI.NumberTheory.RankCircuits.DeskTheory.Crown

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Wind

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.DeskTheory OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Config Spectrum Aperture Filter MeasureTheory
open scoped RealInnerProductSpace NumberField

variable {S : Scene} {ι : Type} [Fintype ι]
  {F : Type} [Field F] [NumberField F]

section Width
theorem weight_eq_mass (a : Chart S ι) (K : Sector ι) :
    chamberWeight (frame a) K.normals = K.mass := by
  have m := margin (frame a) K.normals K.zero_notMem_normals
  have hU := Finset.singleton_nonempty (0 : Face ι)
  have w := width_limit K hU (Finset.subset_insert (coord none) _)
  simp only [camp, Finset.image_insert, Finset.image_singleton, dual_void, map_zero,
    Finset.union_insert, Finset.union_singleton,
    faceTop_sup hU, faceTop_sup (Finset.insert_nonempty _ _),
    Finset.sup'_insert hU, Finset.sup'_singleton, zero_apply,
    coord_apply, dir_none, sup_of_le_left zero_le_one, sub_zero, setIntegral_const, smul_eq_mul,
    mul_one] at w
  refine tendsto_nhds_unique m (w.congr fun t => ?_)
  unfold rays
  rw [show (fun x y : (frame a).E => Classical.propDecidable (x = y)) =
      (inferInstance : DecidableEq (EuclideanSpace ℝ ι)) from Subsingleton.elim ..]
  rfl
end Width

section Fresh
variable (C : Costs S F) (a : Chart S ι) (K : Sector ι)
  (α : Type) [Finite α] [Nonempty α]

def sectorReel : Reel C α α :=
  (reel α (frame a) C K.normals).promote

lemma sectorReady : (sectorReel C a K α).Ready :=
  (stock α (frame a) C _ K.zero_notMem_normals).promote

/-- Fresh sector station, alphabet `α`. -/
abbrev sectorStation : Station C α := (sectorReady C a K α).box

variable {C} [WAPI] {k : Kit C}

lemma sectorChamber (E : Estate k) :
    Chamber (k.desk (sectorReady C a K α)) (frame a) K.normals := by
  let N : Finset (frame a).M := K.normals
  have n0 : 0 ∉ N := K.zero_notMem_normals
  have hx := stock α _ C N n0
  change Chamber (k.desk hx.promote) (frame a) N
  constructor
  · rw [k.desk_ht,height _ _ _ _ n0]
  · rw [k.desk_e,hx.promote_e]
    exact Aperture.entropy _ _ _ _ n0
  · exact fun _ hn => hx.promote_ray (Aperture.free _ _ _ _ n0 hn)
  · intro n hn v U i pos clip g
    apply (E.promote hx v).zero _ U i pos.hBd g
    exact (hx.watches _).proj_zero (f := id) i (Aperture.wall _ _ _ _ v hn pos clip) g

open Clock in
lemma sectorWall (E : Estate k) (n : (frame a).M) (hn : n ∈ K.normals) :
    (k.desk (sectorReady C a K α)).Wall (frame a) n id := by
  let N : Finset (frame a).M := K.normals
  have n0 : 0 ∉ N := K.zero_notMem_normals
  have hx := stock α _ C N n0
  change (k.desk hx.promote).Wall (frame a) n id
  rintro v U i bd ⟨b,hb,e⟩ g
  apply (E.promote hx v).zero _ U i bd g
  refine (hx.watches _).proj_zero (f := id) i ?_ g
  intro B
  filter_upwards [rest_tendsto.eventually (Clock.eventually_now 0),
    rest_tendsto.eventually (Clock.eventually_now (B/b))] with s s0 sb
  refine ⟨s.rest.now • n, ?_, ?_⟩
  · rw [Scene.shift_zero]
    exact crown_low _ _ _ _ _ _ hn
  · intro q hq
    rw [real_inner_smul_left]
    exact ((div_le_iff₀ hb).mp sb).trans (mul_le_mul_of_nonneg_left (e _ hq) s0)
end Fresh
end OAI.NumberTheory.EllipticRank.Wind
