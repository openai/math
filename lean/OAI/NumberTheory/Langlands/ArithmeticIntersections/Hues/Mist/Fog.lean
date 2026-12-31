module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.Mist.Clearing

/-!
# The valued extension at d
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.Mist

open Filter Topology BLine Study

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [IsAlgClosed K]
variable (d : Disk K)

def altitude (f : clearing d) : ℝ := (clearing_limit d f).choose

lemma altitude_spec (f : clearing d) :
    Tendsto (fun z => ‖f.val z‖) d.fronds (𝓝 (altitude d f)) :=
  (clearing_limit d f).choose_spec

lemma altitude_nonneg (f : clearing d) : 0 ≤ altitude d f :=
  ge_of_tendsto' (altitude_spec d f) fun _ => norm_nonneg _

lemma altitude_zero : altitude d 0 = 0 :=
  tendsto_nhds_unique (altitude_spec d 0)
    (by change Tendsto (fun _ => ‖(0 : K)‖) _ _; rw [norm_zero]; exact tendsto_const_nhds)

lemma altitude_congr {f g : clearing d} (h : f.val =ᶠ[d.fronds] g.val) :
    altitude d f = altitude d g :=
  tendsto_nhds_unique (altitude_spec d f)
    ((altitude_spec d g).congr' (h.mono fun _ e => congrArg _ e.symm))

lemma altitude_mul (f g : clearing d) :
    altitude d (f*g) = altitude d f * altitude d g :=
  tendsto_nhds_unique (altitude_spec d (f*g))
    (((altitude_spec d f).mul (altitude_spec d g)).congr fun _ => (norm_mul ..).symm)

lemma altitude_add (f g : clearing d) :
    altitude d (f+g) ≤ max (altitude d f) (altitude d g) :=
  le_of_tendsto_of_tendsto' (altitude_spec d (f+g))
    ((altitude_spec d f).max (altitude_spec d g))
    (fun _ => IsUltrametricDist.norm_add_le_max ..)

/-- The kernel of the Gauss seminorm on clearing. -/
def mist : Ideal (clearing d) where
  carrier := {f | altitude d f = 0}
  zero_mem' := altitude_zero d
  add_mem' {_ _} h k := le_antisymm
    ((altitude_add d ..).trans (max_le (le_of_eq h) (le_of_eq k))) (altitude_nonneg d _)
  smul_mem' _ _ h :=
    (altitude_mul d ..).trans (mul_eq_zero_of_right _ h)

/-- A Gauss field at d, formed by killing functions with vanishing seminorm.
A type tag to distinguish the valued topology. -/
def Fog := (clearing d) ⧸ mist d

instance : CommRing (Fog d) := inferInstanceAs (CommRing ((clearing d) ⧸ mist d))
instance : Algebra K (Fog d) := inferInstanceAs (Algebra K ((clearing d) ⧸ mist d))

def see : clearing d →ₐ[K] Fog d := Ideal.Quotient.mkₐ _ _

lemma see_surj : Function.Surjective (see d) := Ideal.Quotient.mk_surjective

lemma see_zero (f : clearing d) : see d f = 0 ↔ altitude d f = 0 :=
  Ideal.Quotient.eq_zero_iff_mem

lemma see_eq {f g : clearing d} : see d f = see d g ↔ altitude d (f-g) = 0 :=
  Ideal.Quotient.eq

lemma see_congr {f g : clearing d} (h : f.val =ᶠ[d.fronds] g.val) :
    see d f = see d g :=
  (see_eq d).mpr ((altitude_congr d (g:=0) (h.mono fun _ e => sub_eq_zero.mpr e)).trans
    (altitude_zero d))

lemma altitude_const (a : K) : altitude d (algebraMap K _ a) = ‖a‖ :=
  tendsto_nhds_unique (altitude_spec d _) tendsto_const_nhds

lemma fog_field : IsField (Fog d) where
  exists_pair_ne := by
    refine ⟨see d (algebraMap K _ 1),0, fun h => ?_⟩
    rw [see_zero, altitude_const, norm_one] at h
    exact one_ne_zero h
  mul_comm := mul_comm
  mul_inv_cancel := by
    intro x hx
    obtain ⟨f,rfl⟩ := see_surj d x
    have hp : 0 < altitude d f :=
      lt_of_le_of_ne' (altitude_nonneg d _) ((see_zero d f).not.mp hx)
    let g : clearing d := ⟨_, clearing_inv d f (altitude_spec d f) hp⟩
    refine ⟨see d g, ?_⟩
    rw [← map_mul, ← map_one (see d)]
    refine see_congr d ((clearing_exact d f (altitude_spec d f) hp).mono fun z e => ?_)
    exact mul_inv_cancel₀ (norm_pos_iff.mp (e.symm ▸ hp))

def magn (x : Fog d) : ℝ :=
  altitude d (see_surj d x).choose

lemma magn_see (f : clearing d) : magn d (see d f) = altitude d f := by
  have key (f g) (h : see d f = see d g) : altitude d f ≤ altitude d g := by
    simpa only [sub_add_cancel, (see_eq d).mp h, max_eq_right (altitude_nonneg d g)]
      using altitude_add d (f-g) g
  exact le_antisymm (key _ _ (see_surj d _).choose_spec)
    (key _ _ (see_surj d _).choose_spec.symm)

def magnitude : AbsoluteValue (Fog d) ℝ where
  toFun := magn d
  map_mul' x y := by
    obtain ⟨f,rfl⟩ := see_surj d x
    obtain ⟨g,rfl⟩ := see_surj d y
    rw [← map_mul, magn_see, magn_see, magn_see, altitude_mul]
  nonneg' _ := altitude_nonneg ..
  eq_zero' x := by
    obtain ⟨f,rfl⟩ := see_surj d x
    rw [see_zero, magn_see]
  add_le' x y := by
    obtain ⟨f,rfl⟩ := see_surj d x
    obtain ⟨g,rfl⟩ := see_surj d y
    rw [← map_add, magn_see, magn_see, magn_see]
    exact (altitude_add d ..).trans
      (max_le (le_add_of_nonneg_right (altitude_nonneg ..))
        (le_add_of_nonneg_left (altitude_nonneg ..)))

instance : NormedField (Fog d) :=
  letI := (fog_field d).toField
  (magnitude d).toNormedField

lemma norm_see (f : clearing d) : ‖see d f‖ = altitude d f := magn_see ..

instance : IsUltrametricDist (Fog d) where
  dist_triangle_max x y z := by
    rw [dist_eq_norm_sub, dist_eq_norm_sub, dist_eq_norm_sub,
      ← sub_add_sub_cancel x y z]
    obtain ⟨f,hf⟩ := see_surj d (x-y)
    obtain ⟨g,hg⟩ := see_surj d (y-z)
    rw [← hf, ← hg, ← map_add, norm_see, norm_see, norm_see]
    exact altitude_add ..

lemma altitude_observe (f : clearing d) :
    Tendsto (fun z => ‖f.val z‖) d.fronds (𝓝 ‖see d f‖) := by
  rw [norm_see]
  exact altitude_spec ..

lemma observe_exact (f : clearing d) (hf : see d f ≠ 0) :
    ∀ᶠ z in d.fronds, ‖f.val z‖ = ‖see d f‖ :=
  clearing_exact d f (altitude_observe ..) (norm_pos_iff.mpr hf)

lemma norm_embed (a : K) : ‖algebraMap K (Fog d) a‖ = ‖a‖ := by
  rw [← (see d).commutes, norm_see, altitude_const]

lemma same_value_group (x : Fog d) : ∃ a : K, ‖a‖ = ‖x‖ := by
  by_cases hx : x = 0
  · exact ⟨0, by rw [hx, norm_zero, norm_zero]⟩
  obtain ⟨f,rfl⟩ := see_surj d x
  obtain ⟨_,e⟩ := (observe_exact d f hx).exists
  exact ⟨_,e⟩

/-- A point representing the Gauss norm. -/
def eta : Fog d :=
  see d ⟨id, germ_le d (line_regOn_id d.g (Set.mem_univ _))⟩

lemma eta_norm (b : K) :
    ‖eta d - algebraMap K (Fog d) b‖ = d.g b := by
  rw [eta, ← (see d).commutes, ← map_sub, norm_see]
  refine tendsto_nhds_unique (altitude_spec d _) (tendsto_const_nhds.congr' ?_)
  exact (fronds_linear d b).mono fun _ e => e.symm.trans (dist_eq_norm_sub ..)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.Mist
