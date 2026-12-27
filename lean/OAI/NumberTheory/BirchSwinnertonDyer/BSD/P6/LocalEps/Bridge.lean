module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Cube

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}


open Common Band
namespace Coord

variable {V W : CRep ℚ_[p] (Gp p)} (c : Coord V) (d : Coord W)
variable {R S : Type} [NormedCommRing R] [NormedAlgebra ℚ_[p] R] [IsUltrametricDist R]
  [NormedCommRing S] [NormedAlgebra ℚ_[p] S] [IsUltrametricDist S]

/-- A morphism on annuli scaling φ by k. -/
structure Bridge (k : ℚ_[p]) where
  f {J : Band} : J ≤ core p → c.D J →L[ℚ_[p]] d.D J
  gal {J} (h : J ≤ core p) (g x) : f h (c.gal g x) = d.gal g (f h x)
  res {J} (h : J ≤ core p) (x) : d.res h (f le_rfl x) = f h (c.res h x)
  phi (x) : d.phi (core_hi p) (f le_rfl x) = k • f (core_lo p) (c.phi (core_hi p) x)

namespace Bridge

variable {c d} {k : ℚ_[p]} (b : Bridge c d k)
variable (R) in
def step {J} (h : J ≤ core p) : Box R (c.D J) →L[R] Box R (d.D J) :=
  Box.right p R (b.f h)

lemma step_v {J} (h : J ≤ core p) (w : R) (x) :
    b.step R h (c.v w J x) = d.v w J (b.step R h x) :=
  c.right_v d w _ (b.gal h _) x

lemma step_res {J} (h : J ≤ core p) :
    ∀ x, Box.right p R (d.res h) (b.step R le_rfl x) =
      b.step R h (Box.right p R (c.res h) x) :=
  Box.right_square p (b.res h)

lemma step_phi :
    ∀ x, Box.right p R (d.phi (core_hi p)) (b.step R le_rfl x) =
      k • b.step R (core_lo p) (Box.right p R (c.phi (core_hi p)) x) := by
  refine Box.ext_cont ((Box.right ..).continuous.comp (b.step ..).continuous)
    (((b.step ..).continuous.comp (Box.right ..).continuous).const_smul k)
    (by simp) (by simp) ?_
  simp [step,b.phi,Box.tmul_smul_right]

variable {a t : R}

lemma step_u (h : a = k • t) (x) :
    d.u t (b.step R le_rfl x) = b.step R (core_lo p) (c.u a x) := by
  rw [u_apply, u_apply, map_sub, map_smul, step_phi, step_res, h, smul_assoc, smul_comm t]

def cubeHom (h : a = k • t) (w : R) : Trio.Hom (c.cube a w) (d.cube t w) where
  f0 := (b.step R le_rfl).toLinearMap
  f1 := (b.step R le_rfl).toLinearMap.prodMap (b.step R (core_lo p)).toLinearMap
  f2 := (b.step R (core_lo p)).toLinearMap
  comm0 x := Prod.ext (b.step_v le_rfl w x).symm (b.step_u h x)
  comm1 x := by
    change d.u t (b.step R le_rfl x.1) - d.v w _ (b.step R (core_lo p) x.2) =
      b.step R (core_lo p) (c.u a x.1 - c.v w _ x.2)
    rw [map_sub, step_v, step_u _ h]

variable {J : Band}

def vert (w : R) (h : J ≤ core p) : c.coker w J →ₗ[R] d.coker w J :=
  c.cokerLift w ((d.qv w J).comp (b.step R h).toLinearMap)
    (fun x => show d.qv w J (b.step R h _) = 0 by rw [step_v, qv_v])

lemma vert_qv (w : R) (h : J ≤ core p) (x) :
    b.vert w h (c.qv w J x) = d.qv w J (b.step R h x) := rfl

lemma vert_res (w : R) (h : J ≤ core p) (x) :
    d.cokerRes w h (b.vert w le_rfl x) = b.vert w h (c.cokerRes w h x) := by
  obtain ⟨y,rfl⟩ := c.qv_surjective _ _ x
  exact congrArg (d.qv w J) (b.step_res h y)

lemma proj_cubeHom (h : a = k • t) (w : R) (x) :
    d.proj t w ((b.cubeHom h w).h1 x) = b.vert w le_rfl (c.proj a w x) := by
  obtain ⟨y,rfl⟩ := (c.cube a w).q1_surjective x
  rfl

variable (σ : R →ₐ[ℚ_[p]] S) (hσ : Continuous σ) {w : R} {w' : S}

lemma coeff_step (h : J ≤ core p) (x) :
    Box.coeff σ hσ (b.step R h x) = b.step S h (Box.coeff σ hσ x) :=
  Box.coeff_right p σ hσ _ x

lemma cokerMap_vert (hw : σ w = w') (h : J ≤ core p) (x) :
    d.cokerMap σ hσ hw (b.vert w h x) = b.vert w' h (c.cokerMap σ hσ hw x) := by
  obtain ⟨y,rfl⟩ := c.qv_surjective _ _ x
  exact congrArg (d.qv w' J) (b.coeff_step σ hσ h y)

lemma cubeMap_cubeHom {a' t' : S} (ha : σ a = a') (ht : σ t = t') (hw : σ w = w')
    (h : a = k • t) (h' : a' = k • t') :
    (d.cubeMap σ hσ ht hw).comp (b.cubeHom h w) =
      (b.cubeHom h' w').comp (c.cubeMap σ hσ ha hw) := by
  refine Trio.Map.ext (LinearMap.ext fun x => ?_) (LinearMap.ext fun x => ?_)
    (LinearMap.ext fun x => ?_)
  · exact b.coeff_step σ hσ le_rfl x
  · exact Prod.ext (b.coeff_step σ hσ le_rfl x.1) (b.coeff_step σ hσ (core_lo p) x.2)
  · exact b.coeff_step σ hσ (core_lo p) x

lemma vert_bijective (w : R) (h : J ≤ core p) (hf : Function.Bijective (b.step R h)) :
    Function.Bijective (b.vert w h) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨y,rfl⟩ := c.qv_surjective w J x
    rw [vert_qv,qv_eq_zero] at hx
    obtain ⟨z,hz⟩ := hx
    obtain ⟨t,rfl⟩ := hf.2 z
    exact (c.qv_eq_zero w).mpr ⟨t,hf.1 ((b.step_v h w t).trans hz)⟩
  · intro x
    obtain ⟨y,rfl⟩ := d.qv_surjective w J x
    obtain ⟨z,rfl⟩ := hf.2 y
    exact ⟨c.qv w J z,rfl⟩

end Bridge
end Coord

namespace Box

variable {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
  [NormedSpace ℚ_[p] X] [NormedSpace ℚ_[p] Y]
variable (p) (R : Type) [NormedCommRing R] [NormedAlgebra ℚ_[p] R] [IsUltrametricDist R]

lemma right_bound (f : X →L[ℚ_[p]] Y) {C : ℝ} (hC : 0 ≤ C) (hf : ∀ x, ‖f x‖ ≤ C * ‖x‖)
    (x) : ‖right p R f x‖ ≤ C * ‖x‖ :=
  (map p (.id _ R) f).le_of_opNorm_le ((norm_map_le ..).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_id_le ..)).trans
      (f.opNorm_le_bound hC hf))) x

lemma right_left {f : X →L[ℚ_[p]] Y} {g : Y →L[ℚ_[p]] X}
    (h : ∀ x, g (f x) = x) : ∀ x, right p R g (right p R f x) = x :=
  ext_cont ((right ..).continuous.comp (right ..).continuous) continuous_id
    (by simp) (by simp) (by simp [h])

lemma right_iso [CompleteSpace X] [CompleteSpace Y] (f : X →L[ℚ_[p]] Y)
    (h : Function.Bijective f) :
    Function.Bijective (right p R f) ∧
    ∀ C : ℝ, 0 < C → (∀ x, ‖f x‖ = C * ‖x‖) →
      ∀ x, ‖right p R f x‖ = C * ‖x‖ := by
  let e := ContinuousLinearEquiv.ofBijective f (LinearMap.ker_eq_bot.mpr h.1)
    (LinearMap.range_eq_top.mpr h.2)
  let g := e.symm.toContinuousLinearMap
  have hl : Function.LeftInverse (right p R g) (right p R f) :=
    right_left p R e.symm_apply_apply
  have hr : Function.RightInverse (right p R g) (right p R f) :=
    right_left p R e.apply_symm_apply
  refine ⟨⟨hl.injective,hr.surjective⟩,fun C hC hf x => ?_⟩
  refine (right_bound p R f hC.le (fun y => (hf y).le) x).antisymm ?_
  rw [← le_inv_mul_iff₀ hC]
  exact (congrArg Norm.norm (hl x)).ge.trans
    (right_bound p R g (by positivity) (fun y => by
      rw [le_inv_mul_iff₀ hC, ← hf, show f (g y) = y from e.apply_symm_apply y]) _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Box
