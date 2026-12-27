module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.Descent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Trio
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Box.BoxOps

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}


variable {R S T : Type}
  [NormedCommRing R] [NormedAlgebra ℚ_[p] R] [IsUltrametricDist R]
  [NormedCommRing S] [NormedAlgebra ℚ_[p] S] [IsUltrametricDist S]
  [NormedCommRing T] [NormedAlgebra ℚ_[p] T] [IsUltrametricDist T]

namespace Box

variable {X Y Z : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Z]
  [NormedSpace ℚ_[p] X] [NormedSpace ℚ_[p] Y] [NormedSpace ℚ_[p] Z]

def coeff (σ : R →ₐ[ℚ_[p]] S) (hσ : Continuous σ) :
    Box R X →SL[σ.toRingHom] Box S X :=
  let f := map p ⟨σ.toLinearMap, hσ⟩ (.id _ X)
  ⟨⟨⟨f, map_add _⟩, by
    intro r x
    change f (r • x) = σ r • f x
    induction x using Box.induction with
    | tmul => simp [smul_t,f]
    | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | add _ _ i j => simp only [smul_add,map_add,i,j]
  ⟩, f.continuous⟩

lemma coeff_tmul (σ : R →ₐ[ℚ_[p]] S) (hσ : Continuous σ) (r) (x : X) :
    coeff σ hσ (tmul r x) = tmul (σ r) x := map_tmul p ⟨σ.toLinearMap, hσ⟩ (.id _ X) r x

lemma coeff_smul (σ : R →ₐ[ℚ_[p]] S) (hσ : Continuous σ) (r) (x : Box R X) :
    coeff σ hσ (r • x) = σ r • coeff σ hσ x := (coeff σ hσ).map_smulₛₗ r x

variable (p R)

def right (f : X →L[ℚ_[p]] Y) : Box R X →L[R] Box R Y :=
  let g := map p (.id _ R) f
  ⟨⟨⟨g,map_add _⟩, by
    intro r x
    change g (r • x) = r • g x
    induction x using induction with
    | tmul => simp [smul_t,g]
    | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | add _ _ i j => simp only [smul_add,map_add,i,j]
  ⟩,g.continuous⟩

variable {R}

@[simp]
lemma right_tmul (f : X →L[ℚ_[p]] Y) (r : R) (x : X) :
    right p R f (tmul r x) = tmul r (f x) := map_tmul p (.id _ R) f r x

lemma coeff_right (σ : R →ₐ[ℚ_[p]] S) (hσ : Continuous σ) (f : X →L[ℚ_[p]] Y)
    (x : Box R X) :
    coeff σ hσ (right p R f x) = right p S f (coeff σ hσ x) := by
  revert x
  exact ext_cont ((coeff ..).continuous.comp (right ..).continuous)
    ((right ..).continuous.comp (coeff ..).continuous) (by simp)
    (by simp)
    (by intros; rw [right_tmul,coeff_tmul,coeff_tmul,right_tmul])

lemma right_square {W : Type} [NormedAddCommGroup W] [NormedSpace ℚ_[p] W]
    {a : Y →L[ℚ_[p]] W} {b : X →L[ℚ_[p]] Y}
    {c : Z →L[ℚ_[p]] W} {d : X →L[ℚ_[p]] Z} (h : ∀ x, a (b x) = c (d x)) :
    ∀ x, right p R a (right p R b x) = right p R c (right p R d x) :=
  ext_cont ((right ..).continuous.comp (right ..).continuous)
    ((right ..).continuous.comp (right ..).continuous) (by simp) (by simp) (by simp [h])

variable {p}

lemma coeff_coeff {σ : R →ₐ[ℚ_[p]] S} {τ : S →ₐ[ℚ_[p]] T}
    {υ : R →ₐ[ℚ_[p]] T} (h : ∀ r, τ (σ r) = υ r)
    (hσ : Continuous σ) (hτ : Continuous τ) (hυ : Continuous υ) :
    ∀ x : Box R X, coeff τ hτ (coeff σ hσ x) = coeff υ hυ x :=
  ext_cont ((coeff ..).continuous.comp (coeff ..).continuous)
    (coeff ..).continuous (by simp) (by simp)
    (by intros; rw [coeff_tmul,coeff_tmul,coeff_tmul,h])

end Box

lemma Band.core_lo (p : Nat.Primes) : pt c ≤ core p := (core p).pt_lo
lemma Band.core_hi (p : Nat.Primes) : (pt c).shift p ≤ core p := (core p).pt_hi

namespace Coord
open Band Common

variable {V : CRep ℚ_[p] (Gp p)} (c : Coord V)

-- Compact instance paths through tensor coefficients.
instance D_grp (J : Band) : NormedAddCommGroup (c.D J) := inferInstance

instance D_semi (J : Band) : SeminormedAddCommGroup (c.D J) :=
  NormedAddCommGroup.toSeminormedAddCommGroup

instance (priority := 2000) D_normed (J : Band) : NormedSpace ℚ_[p] (c.D J) :=
  inferInstance

def u (a : R) : Box R (c.D (core p)) →L[R] Box R (c.D (pt Band.c)) :=
  a • Box.right p R (c.phi (core_hi p)) - Box.right p R (c.res (core_lo p))

lemma u_apply (a : R) (x) :
    c.u a x = a • Box.right p R (c.phi (core_hi p)) x -
      Box.right p R (c.res (core_lo p)) x := rfl

def v (w : R) (J : Band) : Box R (c.D J) →L[R] Box R (c.D J) :=
  (1+w) • Box.right p R (c.gal (gamma p)) - .id _ _

lemma v_apply (w : R) (J : Band) (x) :
    c.v w J x = (1+w) • Box.right p R (c.gal (gamma p)) x - x := rfl

variable {I J : Band}

lemma right_v {W : CRep ℚ_[p] (Gp p)} (d : Coord W) (w : R)
    (f : c.D I →L[ℚ_[p]] d.D J)
    (h : ∀ x, f (c.gal (gamma p) x) = d.gal (gamma p) (f x)) (x) :
    Box.right p R f (c.v w I x) = d.v w J (Box.right p R f x) := by
  rw [v_apply, v_apply, map_sub, map_smul, Box.right_square p h]

lemma res_v (e : J ≤ I) (w : R) (x) :
    Box.right p R (c.res e) (c.v w I x) =
      c.v w J (Box.right p R (c.res e) x) :=
  c.right_v c w _ (fun _ => c.res_gal ..) x

lemma u_v (a w : R) (x) :
    c.u a (c.v w _ x) = c.v w _ (c.u a x) := by
  rw [u_apply, res_v, c.right_v c _ _ (fun _ => c.phi_gal ..),
    u_apply, map_sub, map_smul]

abbrev cube (a w : R) : Trio R where
  X0 := Box R (c.D (core p))
  X1 := Box R (c.D (core p)) × Box R (c.D (pt Band.c))
  X2 := Box R (c.D (pt Band.c))
  d0 := (c.v w _).toLinearMap.prod (c.u a).toLinearMap
  d1 := (c.u a).toLinearMap.comp (LinearMap.fst ..) -
    (c.v w _).toLinearMap.comp (LinearMap.snd ..)
  sq x := sub_eq_zero.mpr (c.u_v a w x)

lemma cube_d0 (a w : R) (x) : (c.cube a w).d0 x = (c.v w _ x, c.u a x) := rfl

lemma cube_d1 (a w : R) (x) : (c.cube a w).d1 x = c.u a x.1 - c.v w _ x.2 := rfl

variable (σ : R →ₐ[ℚ_[p]] S) (hσ : Continuous σ)
  {a w : R} {a' w' : S}

lemma coeff_u (ha : σ a = a') (x) :
    Box.coeff σ hσ (c.u a x) = c.u a' (Box.coeff σ hσ x) := by
  rw [u_apply, u_apply, map_sub, Box.coeff_smul, Box.coeff_right, Box.coeff_right, ha]

lemma coeff_v (hw : σ w = w') (x) :
    Box.coeff σ hσ (c.v w J x) = c.v w' J (Box.coeff σ hσ x) := by
  rw [v_apply, v_apply, map_sub, Box.coeff_smul, Box.coeff_right,
    map_add, map_one, hw]

def cubeMap (hσ : Continuous σ) (ha : σ a = a') (hw : σ w = w') :
    Trio.Map σ.toRingHom (c.cube a w) (c.cube a' w') where
  f0 := (Box.coeff σ hσ).toLinearMap
  f1 := {
    toFun := fun x => (Box.coeff σ hσ x.1, Box.coeff σ hσ x.2)
    map_add' := fun _ _ => Prod.ext (map_add (Box.coeff σ hσ) ..) (map_add (Box.coeff σ hσ) ..)
    map_smul' := fun _ _ => Prod.ext (Box.coeff_smul ..) (Box.coeff_smul ..)
  }
  f2 := (Box.coeff σ hσ).toLinearMap
  comm0 x := Prod.ext (c.coeff_v σ hσ hw x).symm (c.coeff_u σ hσ ha x).symm
  comm1 x := by
    change c.u a' (Box.coeff σ hσ x.1) - c.v w' _ (Box.coeff σ hσ x.2)
      = Box.coeff σ hσ ((c.cube a w).d1 x)
    rw [cube_d1,map_sub,coeff_u _ _ _ ha,coeff_v _ _ _ hw]

variable (ha : σ a = a') (hw : σ w = w')

lemma cubeMap_f0 (x) :
    (c.cubeMap σ hσ ha hw).f0 x = Box.coeff σ hσ x := rfl

lemma cubeMap_f1 (x) :
    (c.cubeMap σ hσ ha hw).f1 x = (Box.coeff σ hσ x.1, Box.coeff σ hσ x.2) := rfl

lemma cubeMap_f2 (x) :
    (c.cubeMap σ hσ ha hw).f2 x = Box.coeff σ hσ x := rfl

variable (w)

def coker (J : Band) := Box R (c.D J) ⧸ LinearMap.range (c.v w J).toLinearMap

instance : AddCommGroup (c.coker w J) := by unfold coker; infer_instance

instance : Module R (c.coker w J) := Submodule.Quotient.module _

def qv (J : Band) : Box R (c.D J) →ₗ[R] c.coker w J := Submodule.mkQ _

lemma qv_surjective (J : Band) : Function.Surjective (c.qv w J) :=
  Submodule.mkQ_surjective _

lemma qv_eq_zero {x} : c.qv w J x = 0 ↔ ∃ y, c.v w J y = x :=
  Submodule.Quotient.mk_eq_zero _

@[simp]
lemma qv_v (x) : c.qv w J (c.v w J x) = 0 := (c.qv_eq_zero w).mpr ⟨x,rfl⟩

lemma qv_eq {x y} : c.qv w J x = c.qv w J y ↔ ∃ z, c.v w J z = x-y := by
  rw [← sub_eq_zero, ← map_sub, qv_eq_zero]

section
variable {A N : Type} [CommRing A] [AddCommGroup N] [Module A N] {τ : R →+* A}
  (f : Box R (c.D J) →ₛₗ[τ] N) (hf : ∀ x, f (c.v w J x) = 0)

def cokerLift (h : ∀ x, f (c.v w J x) = 0) : c.coker w J →ₛₗ[τ] N :=
  Submodule.liftQ _ f (by rintro _ ⟨x,rfl⟩; exact h x)

@[simp] lemma cokerLift_qv (x) : c.cokerLift w f hf (c.qv w J x) = f x := rfl
end

def cokerRes (e : J ≤ I) : c.coker w I →ₗ[R] c.coker w J :=
  c.cokerLift w ((c.qv w _).comp (Box.right p R (c.res e)).toLinearMap)
    (fun x => show c.qv w _ (Box.right p R (c.res e) _) = 0 by rw [res_v, qv_v])

lemma cokerRes_qv (e : J ≤ I) (x) :
    c.cokerRes w e (c.qv w _ x) = c.qv w _ (Box.right p R (c.res e) x) := rfl

variable {w}
def cokerMap (hσ : Continuous σ) (hw : σ w = w') :
    c.coker w J →ₛₗ[σ.toRingHom] c.coker w' J :=
  c.cokerLift w ((c.qv w' J).comp (Box.coeff σ hσ).toLinearMap)
    (fun x => show c.qv w' _ (Box.coeff σ hσ _) = 0 by rw [coeff_v _ _ _ hw, qv_v])

lemma cokerMap_qv (x) :
    c.cokerMap σ hσ hw (c.qv w J x) = c.qv w' J (Box.coeff σ hσ x) := rfl

def proj (a w : R) : (c.cube a w).H1 →ₗ[R] c.coker w (core p) :=
  (c.cube a w).lift1
    (((c.qv w _).comp (LinearMap.fst ..)).comp (c.cube a w).Z.subtype)
    (fun x => c.qv_v w x)

lemma proj_q1 (a w : R) (x) :
    c.proj a w ((c.cube a w).q1 x) = c.qv w _ x.1.1 := rfl

lemma proj_cubeMap (x) :
    c.proj a' w' ((c.cubeMap σ hσ ha hw).h1 x) = c.cokerMap σ hσ hw (c.proj a w x) := by
  obtain ⟨y,rfl⟩ := (c.cube a w).q1_surjective x
  rfl

lemma proj_bijective {w : R} (h : Function.Bijective (c.v w (pt Band.c))) (a : R) :
    Function.Bijective (c.proj a w) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨y,rfl⟩ := (c.cube a w).q1_surjective x
    rw [proj_q1, qv_eq_zero] at hx
    obtain ⟨z,hz⟩ := hx
    refine ((c.cube a w).q1_eq_zero).mpr ⟨z,Prod.ext hz (h.1 ?_)⟩
    change c.v w _ (c.u a z) = _
    rw [← u_v,hz]
    exact sub_eq_zero.mp y.property
  · intro x
    obtain ⟨y,rfl⟩ := c.qv_surjective _ _ x
    obtain ⟨z,hz⟩ := h.2 (c.u a y)
    exact ⟨(c.cube a w).q1 ⟨(y,z),sub_eq_zero.mpr hz.symm⟩,rfl⟩

lemma cube_acyclic_edges {w : R}
    (h : Function.Surjective (c.v w (pt Band.c)))
    (h' : Function.Injective (c.v w (core p))) (a : R) :
    Subsingleton (c.cube a w).H0 ∧ Subsingleton (c.cube a w).H2 := by
  rw [Trio.h0_subsingleton_iff, Trio.h2_subsingleton_iff]
  refine ⟨fun _ _ e => h' (congrArg Prod.fst e), ?_⟩
  intro x
  obtain ⟨z,hz⟩ := h (-x)
  refine ⟨(0,z),?_⟩
  change c.u a 0 - c.v w _ z = _
  rw [map_zero, hz]
  rw [zero_sub, neg_neg]

variable {σ} {τ : S →ₐ[ℚ_[p]] T} {υ : R →ₐ[ℚ_[p]] T}
  (hτ : Continuous τ) (hυ : Continuous υ) {a'' w'' : T}

lemma cubeMap_comp [RingHomCompTriple σ.toRingHom τ.toRingHom υ.toRingHom]
    (ha' : τ a' = a'') (hw' : τ w' = w'') (ha'' : υ a = a'') (hw'' : υ w = w'') :
    (c.cubeMap τ hτ ha' hw').comp (c.cubeMap σ hσ ha hw) = c.cubeMap υ hυ ha'' hw'' := by
  have h : ∀ r, τ.toRingHom (σ.toRingHom r) = υ.toRingHom r := fun _ => RingHomCompTriple.comp_apply
  change ∀ r, τ (σ r) = υ r at h
  refine Trio.Map.ext (LinearMap.ext fun x => ?_) (LinearMap.ext fun x => ?_)
    (LinearMap.ext fun x => ?_)
  · exact Box.coeff_coeff h hσ hτ hυ x
  · exact Prod.ext (Box.coeff_coeff h hσ hτ hυ x.1) (Box.coeff_coeff h hσ hτ hυ x.2)
  · exact Box.coeff_coeff h hσ hτ hυ x

lemma cokerMap_comp (h : ∀ r, τ (σ r) = υ r)
    (hw' : τ w' = w'') (hw'' : υ w = w'') (x : c.coker w J) :
    c.cokerMap τ hτ hw' (c.cokerMap σ hσ hw x) = c.cokerMap υ hυ hw'' x := by
  obtain ⟨y,rfl⟩ := c.qv_surjective _ _ x
  exact congrArg (c.qv w'' J) (Box.coeff_coeff h hσ hτ hυ y)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord
