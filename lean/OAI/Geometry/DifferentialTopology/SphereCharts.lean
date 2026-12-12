import OAI.Geometry.DifferentialTopology.RadialDiffeomorphisms

/-!
Orthogonal splittings give stereographic and tubular coordinates on unit spheres. Compute the effect
of inversion and changes of frame on their orientations.
-/

/-! Splittings into orthogonal blocks for coordinates on spheres. -/

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {E F G : Type}
 [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
 [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

variable {x : UnitSphere E} {v : F} {w : G}

structure OrthogonalSplit (E F G : Type)
 [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
 [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G] where
 lin : E ≃L[ℝ] F×G
 norm_sq (x : E) : ‖(lin x).1‖^2 + ‖(lin x).2‖^2 = ‖x‖^2

def linearIsometry (d : finrank ℝ E = finrank ℝ F) : E ≃ₗᵢ[ℝ] F :=
 (stdOrthonormalBasis ℝ E).equiv (stdOrthonormalBasis ℝ F) (finCongr d)

def orthogonalSplitOfFinrank (d : finrank ℝ E = finrank ℝ F+finrank ℝ G) : OrthogonalSplit E F G :=
 let L := WithLp.prodContinuousLinearEquiv 2 ℝ F G
 let I := linearIsometry (d.trans (L.toLinearEquiv.finrank_eq.trans finrank_prod).symm)
 {lin := I.toContinuousLinearEquiv.trans L
  norm_sq x := by
    change ‖(I x).fst‖^2 + ‖(I x).snd‖^2 = ‖x‖^2
    rw [← WithLp.prod_norm_sq_eq_of_L2, I.norm_map]}

namespace OrthogonalSplit

variable (p : OrthogonalSplit E F G)

lemma symm_norm_sq (u : F×G) : ‖p.lin.symm u‖^2 = ‖u.1‖^2+‖u.2‖^2 := by
 rw [←p.norm_sq, p.lin.apply_symm_apply]

lemma unit (x : UnitSphere E) : ‖(p.lin x.val).1‖^2+‖(p.lin x.val).2‖^2 = 1 := by
  rw [p.norm_sq, x.unit, one_pow]

lemma mem_unitSphere {u : F×G} (h : ‖u.1‖^2+‖u.2‖^2 = 1) : p.lin.symm u ∈ sphere (0 : E) 1 := by
 rw [mem_sphere_zero_iff_norm]
 have e := (p.symm_norm_sq u).trans h
 nlinarith [norm_nonneg (p.lin.symm u)]

lemma edge_eq (x y : UnitSphere E) (e : p.lin x.val = p.lin y.val) :
    x = y := Subtype.ext (p.lin.injective e)

def swap : OrthogonalSplit E G F :=
 ⟨p.lin.trans (.prodComm ℝ F G), fun x => add_comm ..|>.trans (p.norm_sq x)⟩

def negateRight : OrthogonalSplit E F G :=
 ⟨p.lin.trans ((ContinuousLinearEquiv.refl ℝ F).prodCongr (ContinuousLinearEquiv.neg ℝ)), by
   intro x
   change ‖(p.lin x).1‖^2 + ‖-(p.lin x).2‖^2 = ‖x‖^2
   rw [norm_neg, p.norm_sq]⟩

@[simp] lemma lin_swap_symm (x : G×F) : p.swap.lin.symm x = p.lin.symm x.swap := rfl

@[simp] private lemma lin_negateRight (x : E) :
    p.negateRight.lin x = ((p.lin x).1, -(p.lin x).2) := rfl

@[simp] private lemma lin_negateRight_symm (x : F × G) :
    p.negateRight.lin.symm x = p.lin.symm (x.1, -x.2) := rfl

@[ext] lemma ext (p q : OrthogonalSplit E F G) (e : ∀x, p.lin x = q.lin x) : p = q := by
 have := DFunLike.ext _ _ e
 cases p;cases q; congr 1

@[simp] lemma negateRight_negateRight : p.negateRight.negateRight=p:= ext _ _ <|by intro x; simp

variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]

def move (t : D≃ₗᵢ[ℝ]E) : OrthogonalSplit D F G :=
 ⟨t.toContinuousLinearEquiv.trans p.lin,
  fun x => (p.norm_sq _).trans (congrArg (·^2) (t.norm_map x))⟩

@[simp] lemma lin_move_symm (t : D≃ₗᵢ[ℝ]E) (u : F×G) :
    (p.move t).lin.symm u = t.symm (p.lin.symm u) := rfl

lemma diff_norm (q : OrthogonalSplit D F G) (x : E) :
    ‖q.lin.symm (p.lin x)‖ = ‖x‖ := by
 nlinarith [norm_nonneg x, norm_nonneg (q.lin.symm (p.lin x)),
  (q.symm_norm_sq _).trans (p.norm_sq x)]

def change (q : OrthogonalSplit D F G) : E ≃ₗᵢ[ℝ] D :=
 ⟨(p.lin.trans q.lin.symm).toLinearEquiv, p.diff_norm q⟩

end OrthogonalSplit

@[fun_prop] lemma SmoothAt.linearIsometry (t : E≃ₗᵢ[ℝ]F) (x : E) :
    SmoothAt t x := SmoothAt.invertible (t.toContinuousLinearEquiv) _

def sphereIsometry (t : E≃ₗᵢ[ℝ]F) (x : UnitSphere E) : UnitSphere F :=
 ⟨t x, mem_sphere_zero_iff_norm.mpr ((t.norm_map _).trans x.unit)⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
@[simp] lemma sphereIsometry_val (t : E≃ₗᵢ[ℝ]F) (x : UnitSphere E) :
    (sphereIsometry t x).val = t x.val := rfl

@[fun_prop] lemma smoothAt_sphereIsometry (t : E≃ₗᵢ[ℝ]F) (x : UnitSphere E) :
    SmoothAt (sphereIsometry t) x :=
 SmoothAt.of_embed_comp (show SmoothAt (fun x => t x.val) x from by fun_prop)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
@[simp] lemma sphereIsometry_symm (t : E≃ₗᵢ[ℝ]F) (x : UnitSphere E) :
    sphereIsometry t.symm (sphereIsometry t x) = x :=
 Subtype.ext (t.symm_apply_apply _)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
@[simp] lemma symm_sphereIsometry (t : E≃ₗᵢ[ℝ]F) (x : UnitSphere F) :
    sphereIsometry t (sphereIsometry t.symm x) = x :=
 Subtype.ext (t.apply_symm_apply _)

lemma smoothInverseAt_sphereIsometry (t : E≃ₗᵢ[ℝ]F) (x : UnitSphere E) :
    SmoothInverseAt (sphereIsometry t) (sphereIsometry t.symm) x :=
 ⟨⟨smoothAt_sphereIsometry t x, smoothAt_sphereIsometry _ _, Eventually.of_forall
       (sphereIsometry_symm t)⟩, Eventually.of_forall (symm_sphereIsometry t)⟩

omit [FiniteDimensional ℝ E] in
lemma sphereIsometry_point (x y : UnitSphere E) : ∃t : E≃ₗᵢ[ℝ]E, sphereIsometry t x = y := by
 exact ⟨_, Subtype.ext (Submodule.reflection_sub (x.unit.trans y.unit.symm))⟩

end

end OAI.Geometry.DifferentialTopology

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

namespace OrthogonalSplit

variable {E F : Type}
 [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

variable (p : OrthogonalSplit E F ℝ)

/-- The pole. -/
def pole : UnitSphere E := ⟨p.lin.symm (0, 1), p.mem_unitSphere (by simp)⟩

def latitude (x : UnitSphere E) : ℝ := (p.lin x.val).2

lemma unit_latitude (x : UnitSphere E) : ‖(p.lin x.val).1‖^2+(p.latitude x)^2 = 1 := by
 have e := p.unit x; rwa [Real.norm_eq_abs, sq_abs] at e

include p in lemma nonempty_sphere : Nonempty (UnitSphere E):=⟨p.pole⟩
@[simp] lemma pole_val : p.pole.val = p.lin.symm (0, 1) := rfl

@[simp] lemma latitude_pole : p.latitude p.pole = 1 := by simp [latitude]

@[simp] lemma latitude_negPole : p.latitude p.negateRight.pole = -1 := by simp [latitude]

lemma latitude_range (x : UnitSphere E) : p.latitude x ∈ Icc (-1) 1 := by
 have e := p.unit_latitude x
 constructor <;> nlinarith

lemma latitude_eq {x : UnitSphere E} : p.latitude x = 1 ↔ x = p.pole := by
 refine ⟨fun e => p.edge_eq _ _ (Prod.ext ?_ (e.trans p.latitude_pole.symm)), by rintro rfl;exact latitude_pole _⟩
 have h := p.unit_latitude x
 rw [e] at h
 simp only [pole_val, ContinuousLinearEquiv.apply_symm_apply]
 apply norm_eq_zero.mp; nlinarith

@[simp] lemma latitude_negateRight (x : UnitSphere E) :
    p.negateRight.latitude x = -p.latitude x := rfl

lemma latitude_min {x : UnitSphere E} : p.latitude x = -1 ↔ x = p.negateRight.pole := by
 rw [←p.negateRight.latitude_eq, latitude_negateRight]
 exact neg_eq_iff_eq_neg.symm

lemma one_latitude {x : UnitSphere E} (a : x ≠ p.negateRight.pole) : 0 < 1+p.latitude x := by
 have r := p.latitude_range x
 have := mt p.latitude_min.mp a
 exact lt_of_not_ge <| by intro h;apply this;linarith [r.1]

@[fun_prop] lemma smoothAt_latitude (x : UnitSphere E) : SmoothAt p.latitude x := by
  unfold latitude;fun_prop

def stereo (x : UnitSphere E) : F := (1+p.latitude x)⁻¹ • (p.lin x.val).1

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] in
private lemma denominator_pos (x : F) : 0 < 1+‖x‖^2 := by positivity

def invStereo (v : F) : UnitSphere E :=
 ⟨p.lin.symm ((2/(1+‖v‖^2)) • v, (1-‖v‖^2)/(1+‖v‖^2)), p.mem_unitSphere <| by
  dsimp
  rw[norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, sq_abs]
  field_simp
  ring⟩

@[simp] lemma val_invStereo (v : F) : (p.invStereo v).val =
    p.lin.symm ((2/(1+‖v‖^2)) • v, (1-‖v‖^2)/(1+‖v‖^2)) := rfl

@[simp] lemma zero_invStereo : p.invStereo 0 = p.pole := Subtype.ext (by simp)

@[simp] lemma latitude_invStereo (v : F) : p.latitude (p.invStereo v) = (1-‖v‖^2)/(1+‖v‖^2) := by
  simp [latitude]

lemma latitude_invStereo_formula (v : F) : 1+p.latitude (p.invStereo v) = 2/(1+‖v‖^2) := by
 rw [latitude_invStereo]
 field_simp
 ring

lemma invStereo_ne (v : F) : p.invStereo v ≠ p.negateRight.pole := by
 have k:0<1+p.latitude (p.invStereo v):=by rw [latitude_invStereo_formula];positivity
 rintro h
 simp [h] at k

@[simp] lemma stereo_invStereo (v : F) : p.stereo (p.invStereo v) = v := by
 rw [stereo, latitude_invStereo_formula, val_invStereo, ContinuousLinearEquiv.apply_symm_apply]
 exact inv_smul_smul₀ (by positivity) v

lemma stereo_norm_sq {x : UnitSphere E} (a : x ≠ p.negateRight.pole) :
    1+‖p.stereo x‖^2 = 2/(1+p.latitude x) := by
 rw [stereo, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    show ‖(p.lin x.val).1‖^2 = 1-p.latitude x ^ 2 from eq_sub_of_add_eq (p.unit_latitude x)]
 field_simp [(p.one_latitude a).ne']
 ring

lemma invStereo_stereo {x : UnitSphere E} (a : x ≠ p.negateRight.pole) :
    p.invStereo (p.stereo x) = x := by
 have e:2/(1+‖p.stereo x‖^2)=1+p.latitude x:=by rw [p.stereo_norm_sq a]; field_simp
 apply p.edge_eq
 apply Prod.ext
 · simp only [val_invStereo, ContinuousLinearEquiv.apply_symm_apply, e]
   exact smul_inv_smul₀ (p.one_latitude a).ne' _
 · exact add_left_cancel ((p.latitude_invStereo_formula _).trans e)

lemma invStereo_inj : Injective p.invStereo :=
  (show LeftInverse p.stereo p.invStereo from p.stereo_invStereo).injective

lemma range_invStereo : range p.invStereo = {p.negateRight.pole}ᶜ := by
 ext x;exact ⟨by rintro ⟨v, rfl⟩;exact p.invStereo_ne v, fun a => ⟨_, p.invStereo_stereo a⟩⟩

@[fun_prop] lemma smoothAt_stereo {x : UnitSphere E} (a : x ≠ p.negateRight.pole) :
    SmoothAt p.stereo x := by
 have e := (p.one_latitude a).ne'
 unfold stereo;fun_prop

@[fun_prop] lemma smoothAt_invStereo (v : F) : SmoothAt p.invStereo v := by
 apply SmoothAt.of_embed_comp
 change SmoothAt (fun x : F => (p.invStereo x).val) _
 simp only [val_invStereo]
 fun_prop (disch := positivity)

lemma smoothInverseAt_invStereo (v : F) : SmoothInverseAt p.invStereo p.stereo v :=
 ⟨⟨p.smoothAt_invStereo v, p.smoothAt_stereo (p.invStereo_ne v),
       Eventually.of_forall p.stereo_invStereo⟩,
 (eventually_ne_nhds (p.invStereo_ne v)).mono fun _ h => p.invStereo_stereo h⟩

lemma injectiveRegularOn_invStereo : InjectiveRegularOn p.invStereo univ :=
  ⟨fun _ _ => (p.smoothInverseAt_invStereo _).regularAt, p.invStereo_inj.injOn⟩

lemma regularAt_stereo {x : UnitSphere E} (a : x ≠ p.negateRight.pole) :
    DifferentialTopology.RegularAt p.stereo x :=
 let h := (p.smoothInverseAt_invStereo (p.stereo x)).flip
 p.invStereo_stereo a ▸ h.regularAt

lemma d_invStereo (v : F) : ambientDeriv p.invStereo 0 v = p.lin.symm ((2 : ℝ)•v, 0) := by
 have e:1+‖(0:F)‖^2≠0:=by positivity
 rw [←deriv_embed_apply]
 change ambientDeriv (fun x : F => (p.invStereo x).val) 0 v = _
 simp [ambientDerivProc, tangentProj_euclidean]

end OrthogonalSplit

variable {E : Type} [NormedAddCommGroup E]
 [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {z : E}

section Dive
omit [FiniteDimensional ℝ E]

/-- Inversion transition. -/
def inversion (x : E) := (‖x‖^2)⁻¹ • x

lemma norm_inversion (x : E) : ‖inversion x‖ = ‖x‖⁻¹ := by
 rw [inversion, norm_smul, Real.norm_of_nonneg (by positivity)]
 field_simp

@[simp] lemma zero_inversion : inversion (0 : E) = 0 := by simp [inversion]

@[simp] lemma inversion_inversion (x : E) : inversion (inversion x) = x := by
 by_cases h : x = 0
 · simp [h]
 rw [inversion, norm_inversion, inv_pow, inv_inv, inversion, smul_inv_smul₀ (by positivity)]

lemma inversion_ne (n : z ≠ 0) : inversion z ≠ 0 := by rw[←norm_pos_iff, norm_inversion]; positivity

lemma inversion_smul (s : ℝ) (z : E) : inversion (s•z) = s⁻¹ • inversion z := by
 rw [inversion, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inversion, smul_smul, smul_smul]
 congr 1
 by_cases a : s = 0
 · simp [a]
 field_simp

end Dive

@[fun_prop] lemma smoothAt_inversion (n : z ≠ 0) : SmoothAt inversion z := by
  unfold inversion;fun_prop (disch := positivity)

lemma smoothInverseAt_inversion (n : z ≠ 0) : SmoothInverseAt inversion inversion z :=
 ⟨⟨smoothAt_inversion n, smoothAt_inversion (inversion_ne n), Eventually.of_forall
       (inversion_inversion ·)⟩,
    Eventually.of_forall (inversion_inversion ·)⟩

namespace OrthogonalSplit
variable {F : Type}
 [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

variable (p : OrthogonalSplit E F ℝ)

lemma negateRight_stereo_invStereo (v : F) :
    p.negateRight.stereo (p.invStereo v) = inversion v := by
 simp [stereo, inversion, smul_smul]
 by_cases a : v = 0
 · simp [a]
 congr 1
 field_simp
 ring_nf;field_simp

lemma negateRight_invStereo {v : F} (n : v ≠ 0) :
    p.negateRight.invStereo (inversion v) = p.invStereo v := by
 rw [←p.negateRight_stereo_invStereo]
 apply p.negateRight.invStereo_stereo
 rw [negateRight_negateRight, ←zero_invStereo];exact fun h => n (p.invStereo_inj h)

lemma latitude_pos_invStereo (v : F) : 0 < p.latitude (p.invStereo v) ↔ ‖v‖ < 1 := by
 rw [latitude_invStereo, lt_div_iff₀ (denominator_pos v)]
 constructor <;> intro <;> nlinarith [norm_nonneg v]

lemma latitude_not_neg_invStereo (v : F) : 0 ≤ p.latitude (p.invStereo v) ↔ ‖v‖ ≤ 1 := by
 rw [latitude_invStereo, le_div_iff₀ (denominator_pos v)]
 constructor <;> intro <;> nlinarith [norm_nonneg v]

lemma closed_cap : p.invStereo '' closedBall 0 1 = {x|0≤p.latitude x}:=by
 ext x
 simp only [mem_image, mem_ofPred_eq, mem_closedBall_zero_iff]
 refine ⟨by rintro ⟨v,n,rfl⟩;exact (p.latitude_not_neg_invStereo _).mpr n,
  fun a=>⟨p.stereo x,(p.latitude_not_neg_invStereo _).mp ?_, p.invStereo_stereo (by intro h; rw [h,p.latitude_negPole] at a;norm_num at a)⟩⟩
 rwa [p.invStereo_stereo (by intro h; rw [h, p.latitude_negPole] at a;norm_num at a)]

lemma open_cap : p.invStereo '' ball 0 1 = {x|0<p.latitude x}:=by
 ext x
 simp only [mem_image, mem_ofPred_eq, mem_ball_zero_iff]
 refine ⟨by rintro ⟨v,n,rfl⟩;exact (p.latitude_pos_invStereo _).mpr n,
  fun a => ⟨p.stereo x, (p.latitude_pos_invStereo _).mp ?_,
  p.invStereo_stereo (by intro h;rw [h,p.latitude_negPole] at a;norm_num at a)⟩⟩
 rwa [p.invStereo_stereo (by intro h; rw [h, p.latitude_negPole] at a;norm_num at a)]

include p in lemma exists_of_pole (x:UnitSphere E) : ∃q:OrthogonalSplit E F ℝ,q.pole=x:=by
 obtain ⟨t, h⟩ := sphereIsometry_point x p.pole
 refine ⟨p.move t, Subtype.ext ?_⟩
 rw[pole_val, p.lin_move_symm, ←pole_val, ←h, sphereIsometry_val, t.symm_apply_apply]

end OrthogonalSplit

end

end OAI.Geometry.DifferentialTopology

/-! Cover a sphere by two products of a sphere with a disk. -/

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

namespace OrthogonalSplit

variable {E F G : Type}
 [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
 [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

variable (p : OrthogonalSplit E F G)
      {x : UnitSphere E}{y : UnitSphere F×G}

private lemma tubularInput_ne_zero (a : UnitSphere F×G) :
    p.lin.symm (a.1.val, a.2) ≠ 0 := by
 intro e
 have := congrArg (fun q => (p.lin q).1) e
 simp [a.1.coe_ne_zero] at this

/-- Hemisphere with pole space F. Normalized join. -/
def tubularMap (a : UnitSphere F×G) : UnitSphere E :=
   unitDir (z := p.lin.symm (a.1.val, a.2)) (p.tubularInput_ne_zero a)

lemma lin_tubularMap (a : UnitSphere F×G) :
    p.lin (p.tubularMap a).val =
      ‖p.lin.symm (a.1.val, a.2)‖⁻¹ • (a.1.val, a.2) := by
 simp [tubularMap, unitDir]

lemma tubularMap_first (a : UnitSphere F×G) :
    (p.lin (p.tubularMap a).val).1 ≠ 0 := by
 simp [lin_tubularMap, p.tubularInput_ne_zero a, a.1.coe_ne_zero]

def tubularCoords [Nonempty (UnitSphere F)] (x : UnitSphere E) : UnitSphere F×G :=
 (direction (p.lin x.val).1,‖(p.lin x.val).1‖⁻¹ • (p.lin x.val).2)

@[simp] lemma tubularCoords_tubularMap [Nonempty (UnitSphere F)] (a : UnitSphere F×G) :
    p.tubularCoords (p.tubularMap a) = a := by
 have h : 0 < ‖p.lin.symm (a.1.val, a.2)‖⁻¹ :=
   inv_pos_of_pos (norm_pos_iff.mpr (p.tubularInput_ne_zero _))
 rw[tubularCoords, p.lin_tubularMap]
 simp only [Prod.smul_fst, Prod.smul_snd]
 rw[direction_smul h, direction_at, norm_smul, a.1.unit, mul_one, Real.norm_of_nonneg h.le,
     inv_smul_smul₀ h.ne']

lemma tubularMap_direction [Nonempty (UnitSphere E)] (a : UnitSphere F×G) :
    p.tubularMap a = direction (p.lin.symm (a.1.val, a.2)) := Subtype.ext
      (direction_val (p.tubularInput_ne_zero _) |>.symm)

lemma tubularMap_tubularCoords [Nonempty (UnitSphere F)] (n : (p.lin x.val).1 ≠ 0) :
    p.tubularMap (p.tubularCoords x) = x := by
 have : Nonempty (UnitSphere E) := ⟨x⟩
 have h:0<‖(p.lin x.val).1‖⁻¹:=by positivity
 simp only [tubularCoords, p.tubularMap_direction]
 rw [direction_val n]
 change direction (p.lin.symm (‖(p.lin x.val).1‖⁻¹ • p.lin x.val)) = _
 rw [map_smul, direction_smul h, p.lin.symm_apply_apply, direction_at]

lemma range_tubularMap :
    range p.tubularMap={x|(p.lin x.val).1≠0}:=by
 ext u;refine ⟨by rintro ⟨a, rfl⟩; exact p.tubularMap_first _, ?_⟩
 intro e
 have : Nonempty (UnitSphere F) := ⟨unitDir e⟩
 exact ⟨_, p.tubularMap_tubularCoords e⟩

@[fun_prop] lemma smoothAt_tubularMap (a : UnitSphere F×G) :
    SmoothAt p.tubularMap a := by
 have : Nonempty (UnitSphere E) := ⟨p.tubularMap a⟩
 rw[show p.tubularMap = _ from funext p.tubularMap_direction]
 have n := p.tubularInput_ne_zero a
 fun_prop

@[fun_prop] lemma smoothAt_tubularCoords [Nonempty (UnitSphere F)] (n : (p.lin x.val).1 ≠ 0) :
    SmoothAt p.tubularCoords x:=by unfold tubularCoords;fun_prop (disch:=positivity)

lemma smoothInverseAt_tubularMap [Nonempty (UnitSphere F)] (a : UnitSphere F×G) :
    SmoothInverseAt p.tubularMap p.tubularCoords a := by
 refine ⟨⟨p.smoothAt_tubularMap a, p.smoothAt_tubularCoords (p.tubularMap_first _),
       Eventually.of_forall p.tubularCoords_tubularMap⟩, ?_⟩
 exact ((show Continuous (fun u : UnitSphere E => (p.lin
         u.val).1) by fun_prop).continuousAt.eventually
    (eventually_ne_nhds (p.tubularMap_first _))).mono fun _ h => p.tubularMap_tubularCoords h

lemma tubularMap_inj : Injective p.tubularMap := by
 intro a b
 have : Nonempty (UnitSphere F) := ⟨a.1⟩
 exact (show LeftInverse p.tubularCoords p.tubularMap from p.tubularCoords_tubularMap).injective
   (a₁ := a) (a₂ := b)

lemma injectiveRegularOn_tubularMap : InjectiveRegularOn p.tubularMap univ := ⟨
 fun x _=>by have : Nonempty (UnitSphere F):=⟨x.1⟩;exact (p.smoothInverseAt_tubularMap _).regularAt,
 p.tubularMap_inj.injOn⟩

lemma tubularMap_swap {t : ℝ} (n : 0 < t) (u : UnitSphere F) (v : UnitSphere G) :
    p.tubularMap (u, t • v.val) = p.swap.tubularMap (v, t⁻¹ • u.val) := by
 have : Nonempty (UnitSphere E) := ⟨p.tubularMap (u, 0)⟩
 rw[p.swap.tubularMap_direction, p.lin_swap_symm, ←direction_smul n, p.tubularMap_direction,
     ←map_smul]
 simp [smul_inv_smul₀ n.ne']

end OrthogonalSplit

end

end OAI.Geometry.DifferentialTopology

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {E : Type}
 [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section
variable {F : Type}
 [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

variable (p : E ≃L[ℝ] F×ℝ)

/-- The orientation extends over the outward *last* radial coordinate. -/
def outward : Orientation (UnitSphere E) F :=
  (Orientation.ofLinearEquiv p).trim (1 : ℝ) (f := ofPolar) (fun _ => regularAt_ofPolar zero_lt_one)

lemma localSign_ofPolar (x : UnitSphere E) :
    localSign ((outward p).prod (.std ℝ)) (.ofLinearEquiv p) ofPolar (x, 1) = 1 :=
      localSign_trim _ _

lemma sign_outward (x : UnitSphere E) (A : F→L[ℝ] E) :
    (outward p).read x A =
      detSign ((p : E→L[ℝ] F×ℝ) ∘L ambientDeriv ofPolar (x, 1) ∘L A.prodMap (1 : ℝ→L[ℝ] ℝ)) :=
        Orientation.read_ofLinearEquiv p (ofPolar (x, 1)) _

lemma localSign_sphereIsometry (t : E ≃ₗᵢ[ℝ] E) (x : UnitSphere E) :
    localSign (outward p) (outward p) (sphereIsometry t) x = detSign (t.toContinuousLinearEquiv :
        E→L[ℝ] E) := by
 let A := Orientation.ofLinearEquiv p
 let C := (outward p).prod (.std ℝ)
 have a : DifferentialTopology.RegularAt t (ofPolar (x, 1)) :=
   RegularAt.lin t.toContinuousLinearEquiv _
 have u : DifferentialTopology.RegularAt (Prod.map (sphereIsometry t) (id : ℝ→ℝ)) (x, 1) :=
   (smoothInverseAt_sphereIsometry t x).regularAt.prodMap (DifferentialTopology.RegularAt.id _)
 have e : t ∘ ofPolar = ofPolar ∘ Prod.map (sphereIsometry t) id := funext fun _ => map_smul ..
 have k := localSign_compWith C A A (regularAt_ofPolar zero_lt_one) a
 rw[e, localSign_compWith C C A u (regularAt_ofPolar (show (0 : ℝ) < 1 from zero_lt_one))] at k
 change localSign C _ (Prod.map (sphereIsometry t) (id : ℝ→ℝ)) (x, 1) * localSign C A ofPolar
   (sphereIsometry t x, 1) = _ at k
 simp only [C, A, localSign_prod (outward p) (outward p) (.std ℝ) (.std ℝ)
     (smoothInverseAt_sphereIsometry t x).regularAt (DifferentialTopology.RegularAt.id (1 : ℝ)),
   localSign_ofPolar, localSign_id, mul_one, one_mul, localSign_invertible p a] at k
 exact k.trans (congrArg detSign (ambientDeriv_invertible t.toContinuousLinearEquiv _))

end

namespace OrthogonalSplit

variable {F : Type}
 [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

variable (p : OrthogonalSplit E F ℝ)

lemma out_zero :
    (p.lin : E→L[ℝ] F×ℝ) ∘L ambientDeriv ofPolar (p.invStereo 0, 1) ∘L
      (ambientDeriv p.invStereo 0).prodMap (1 : ℝ→L[ℝ] ℝ) =
    ((2 : ℝ) • (1 : F→L[ℝ] F)).prodMap 1 := by
 apply ContinuousLinearMap.ext
 intro v
 change p.lin (ambientDeriv ofPolar (p.invStereo 0, 1) (ambientDeriv p.invStereo 0 v.1, v.2)) =
   ( (2 : ℝ) • v.1, v.2)
 rw[SmoothAt.ofPolar_smoothAt.ambientDerivRule]
 change p.lin ((1 : ℝ)•tangentProj (p.invStereo 0) (ambientDeriv p.invStereo 0 v.1) +
     v.2 • (p.invStereo 0).val) = _
 rw[(p.smoothAt_invStereo 0).tangentProj_deriv, one_smul, p.d_invStereo, p.zero_invStereo,
     p.pole_val]
 simp

lemma localSign_invStereo_compare (q : E ≃L[ℝ] F×ℝ) (x : F) :
    localSign (.std F) (outward q) p.invStereo x = detSign ((q : E→L[ℝ] F×ℝ) ∘L
        (p.lin.symm : F×ℝ→L[ℝ] E)) := by
 rw[localSign_constant _ _ isPreconnected_univ p.injectiveRegularOn_invStereo.regularAt (mem_univ x)
     (mem_univ 0),
    localSign_read _ (p.smoothInverseAt_invStereo 0).regularAt, sign_outward]
 let y := (q : E→L[ℝ] F×ℝ) ∘L (p.lin.symm : F×ℝ→L[ℝ] E)
 have e:(q:E→L[ℝ] F×ℝ)=y ∘L (p.lin:E→L[ℝ] F×ℝ):= ContinuousLinearMap.ext fun _=>by simp [y]
 change _ = detSign y
 rw [e]
 let R :=
   ambientDeriv ofPolar (p.invStereo 0, 1) ∘L (ambientDeriv p.invStereo 0).prodMap (1 : ℝ→L[ℝ] ℝ)
 change detSign (y ∘L (p.lin : E→L[ℝ] F×ℝ) ∘L R) = detSign y
 rw [p.out_zero]
 have s := invertible_smul (invertible_one F) (t := (2 : ℝ)) (by norm_num)
 have t := invertible_one ℝ
 rw [detSign_comp ((invertible_invertible q).comp (invertible_invertible _))
     (invertible_product s t),
     detSign_prod s t,detSign_scale (by positivity),detSign_one,mul_one,mul_one]

lemma localSign_invStereo (x : F) :
    localSign (.std F) (outward p.lin) p.invStereo x = 1 := by
 rw[p.localSign_invStereo_compare]
 exact (congrArg detSign (ContinuousLinearMap.ext (fun v => p.lin.apply_symm_apply v)
       (g := 1))).trans (detSign_one _)

lemma negateRight_detSign :
    detSign ((p.lin : E→L[ℝ] F×ℝ) ∘L (p.negateRight.lin.symm : F×ℝ→L[ℝ] E)) = -1 := by
 let n := (-1 : ℝ) • (1 : ℝ→L[ℝ] ℝ)
 have d : n.det < 0 := by
    unfold n ContinuousLinearMap.det
    rw [ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul]
    norm_num
 have i := detSign_prod (invertible_one F) (invertible_det.mpr (ne_of_lt d))
 rw [detSign_minus d, detSign_one, one_mul] at i
 exact (congrArg detSign (ContinuousLinearMap.ext (by intro v; cases v;simp [n]))).trans i

lemma localSign_negateRight_invStereo (x : F) :
    localSign (.std F) (outward p.lin) p.negateRight.invStereo x = -1 := by
 rw [p.negateRight.localSign_invStereo_compare, p.negateRight_detSign]

/-- Orthogonal reflection reversing outward orientation. -/
lemma change_detSign :
    detSign ((p.negateRight.change p).toContinuousLinearEquiv : E→L[ℝ] E) = -1 := by

 change detSign ((p.lin.symm : F×ℝ→L[ℝ] E) ∘L (p.negateRight.lin : E→L[ℝ] F×ℝ)) = -1
 rw[detSign_comm (invertible_invertible _)]
 simpa only [negateRight_negateRight] using p.negateRight.negateRight_detSign

end OrthogonalSplit

lemma exists_isometry_det_neg [Nontrivial E] :
    ∃p : E ≃ₗᵢ[ℝ] E, (p.toContinuousLinearEquiv : E→L[ℝ] E).det < 0 := by
 obtain ⟨x, h⟩ := exists_ne (0 : E)
 let K := (ℝ ∙ x)ᗮ
 refine ⟨K.reflection, ?_⟩
 change LinearMap.det (K.reflection.toLinearEquiv.toLinearMap) < 0
 rw[K.det_reflection, Submodule.orthogonal_orthogonal, finrank_span_singleton h]
 norm_num

end

end OAI.Geometry.DifferentialTopology
