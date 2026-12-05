module

public import OAI.DifferentialTopology.Handles.WhitneyDisk.Collars

/-! Rotation of the normal frame along a boundary arc. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles.WhitneyDisk

def straightenParabola : complexTwoSpace → complexTwoSpace := fun z =>
 (toComplex z.1.re z.2.im, toComplex (z.1.im-z.1.re^2) z.2.re)
def restoreParabola : complexTwoSpace → complexTwoSpace := fun z =>
 (toComplex z.1.re (z.1.re^2+z.2.re), toComplex z.2.im z.1.im)
@[simp] lemma restoreParabola_straightenParabola (z) : restoreParabola (straightenParabola z) = z := by simp [straightenParabola, restoreParabola]
@[simp] lemma straightenParabola_restoreParabola (z) : straightenParabola (restoreParabola z) = z := by simp [straightenParabola, restoreParabola]
@[fun_prop] lemma smoothAt_straightenParabola z : SmoothAt straightenParabola z := by unfold straightenParabola; fun_prop
@[fun_prop] lemma smoothAt_restoreParabola z : SmoothAt restoreParabola z := by unfold restoreParabola; fun_prop
@[fun_prop] lemma cont_straightenParabola : Continuous straightenParabola := continuous_iff_continuousAt.mpr fun _ => (smoothAt_straightenParabola _).continuousAt
@[fun_prop] lemma cont_restoreParabola : Continuous restoreParabola := continuous_iff_continuousAt.mpr fun _ => (smoothAt_restoreParabola _).continuousAt
lemma inverseGerms_straightenParabola (z) : InverseGerms straightenParabola restoreParabola z :=
 ⟨⟨smoothAt_straightenParabola _, smoothAt_restoreParabola _, Eventually.of_forall restoreParabola_straightenParabola⟩, Eventually.of_forall straightenParabola_restoreParabola⟩

lemma diffeoOn_straightenParabola (K) : DiffeoOn straightenParabola K :=
  ⟨fun _ _ => (inverseGerms_straightenParabola _).localDiffeoAt, (show LeftInverse restoreParabola straightenParabola from restoreParabola_straightenParabola).injective.injOn⟩
lemma diffeoOn_restoreParabola (K) : DiffeoOn restoreParabola K :=
  ⟨fun _ _ => by
     simpa using (inverseGerms_straightenParabola (restoreParabola _)).flip.localDiffeoAt,
    (show LeftInverse straightenParabola restoreParabola from straightenParabola_restoreParabola).injective.injOn⟩

@[simp] lemma straightenParabola_zero : straightenParabola 0 = 0 := by ext <;> simp[straightenParabola]
@[simp] lemma restoreParabola_zero : restoreParabola 0 = 0 := by ext <;> simp[restoreParabola]
@[simp] lemma straightenParabola_re_re (z) : (straightenParabola z).1.re = z.1.re := rfl
lemma onLowerSheet_iff {x} : OnLowerSheet x ↔
    (straightenParabola x).2 = 0 := by simp[OnLowerSheet, straightenParabola, Complex.ext_iff, sub_eq_zero]

lemma bigonBoundary_0 : (0 : complexTwoSpace) ∈ inFirstPlane bigonBoundary := by simp [mem_inFirstPlane, bigonBoundary, openBigon, closedBigon]
def rotationChartDomain (δ : ℝ) : Set complexTwoSpace :=
    ball 0 δ ∪ (closedBall (0 : complexTwoSpace) δ)ᶜ ∪ {z|δ/2 < |z.1.re|}
lemma isOpen_rotationChartDomain (δ) : IsOpen (rotationChartDomain δ) := by
 exact (isOpen_ball.union isClosed_closedBall.isOpen_compl).union
   (isOpen_lt (f := fun _ : complexTwoSpace => δ/2) (g := fun z =>|z.1.re|) continuous_const (by fun_prop))

variable {δ : ℝ}
lemma straightened_lowerArc_mem {z : complexTwoSpace} (a : 0<δ)
    (b : z ∈ inFirstPlane bigonBoundary) (f :¬OnUpperSheet z) :
    straightenParabola z ∈ rotationChartDomain δ := by
  have : ‖straightenParabola z‖=|z.1.re| := by
     rw [Prod.norm_def, onLowerSheet_iff.mp ((boundary_mem_either_sheet b).resolve_left f), norm_zero]
     have : z.2 = 0 := b.2
     simp[straightenParabola, this]

  by_cases u : ‖straightenParabola z‖<δ
  · exact .inl (.inl (mem_ball_zero_iff.mpr u))
  exact Or.inr (show δ/2< |z.1.re| by linarith)

lemma exists_neighborhood_avoiding_upperArc {U : Set complexTwoSpace} (h : IsOpen U)
    (v : inFirstPlane bigonBoundary ⊆ U) :
  ∃ δ, 0<δ ∧ δ<1/2 ∧
  ∀ z ∈ closedBall (0 : complexTwoSpace) δ, restoreParabola z ∈ U ∧ ¬OnUpperSheet (restoreParabola z) := by
  have j:∀ᶠz in 𝓝 (0:complexTwoSpace),restoreParabola z∈U ∧ ¬OnUpperSheet (restoreParabola z):=by
    apply Eventually.and
    · exact cont_restoreParabola.continuousAt.eventually (h.eventually_mem (by rw [restoreParabola_zero]; exact v bigonBoundary_0))
    exact ((Complex.continuous_im.comp (cont_restoreParabola.fst)).tendsto 0 |>.eventually
      (eventually_lt_nhds (b := 1) (by simp))).mono fun _ a t => a.ne t.1
  obtain ⟨r, p, s⟩ := Metric.nhds_basis_closedBall.mem_iff.mp j
  exact ⟨min r (1/4), by positivity, (min_le_right _ _).trans_lt (by norm_num),
       fun z w => s (closedBall_subset_closedBall (min_le_left ..) w)⟩

def rotateNormal (f : ℝ → unitCircle) (z : complexTwoSpace) : complexTwoSpace :=
 (z.1, planeRotation (f z.1.re) z.2)

lemma rotateNormal_localDiffeoAt {f} (h :∀ z, SmoothAt f z) (x) : LocalDiffeoAt
    (rotateNormal f) x := by
   let r (z) := (planeRotation (f z)).inverse
   have v (z) : SmoothAt r z := ((h z).thenComp (planeRotation_smoothAt _)).thenComp <| smoothAt_inv_iso (planeRotation_invertible _)
   exact (show LeftInverseGerm (rotateNormal f) (fun y => (y.1, r y.1.re y.2)) x from
      ⟨by unfold rotateNormal; fun_prop, by fun_prop, Eventually.of_forall fun _ => Prod.ext rfl
         ((planeRotation_invertible _).inverse_apply_self _)⟩).immersionAt.localDiffeoAt_of_dim_eq (by simp)

@[simp] lemma rotateNormal_norm (f z) :‖rotateNormal f z‖=‖z‖ := by
 rw[Prod.norm_def, Prod.norm_def z, rotateNormal, planeRotation_apply, norm_mul, unitSphere.unit, one_mul]

open scoped Classical in
def localizedRotation (δ : ℝ) (f : ℝ → unitCircle) (z : complexTwoSpace) : complexTwoSpace :=
 if z ∈ ball 0 δ then rotateNormal f z else z

variable {f : ℝ → unitCircle}

def SupportedRotation (δ : ℝ) (f : ℝ → unitCircle) : Prop :=
 (∀ z, SmoothAt f z) ∧ ∀ z, δ/2< |z|→ f z = 1

lemma rotation_eq_id_near_exterior (h : SupportedRotation δ f) {z : complexTwoSpace}
    (g : z ∈ rotationChartDomain δ) (m : z ∉ ball 0 δ) :
    localizedRotation δ f=ᶠ[𝓝 z] id:=by
 rcases g with ((u|u)|u)
 · exact (m u).elim

 · filter_upwards [isClosed_closedBall.isOpen_compl.eventually_mem u] with z y
   exact ite_eq_right fun j => y (ball_subset_closedBall j)
 have t : IsOpen {z : complexTwoSpace|δ/2< |z.1.re|} := isOpen_lt continuous_const
    ((Complex.continuous_re.comp continuous_fst).abs)
 filter_upwards [t.eventually_mem u] with z y
 unfold localizedRotation
 split
 · simp [rotateNormal, h.2 z.1.re y]
 rfl

lemma localizedRotation_at (f : ℝ → unitCircle) {z : complexTwoSpace} (m : z ∈ ball 0 δ) :
    localizedRotation δ f=ᶠ[𝓝 z] rotateNormal f:=by
 filter_upwards[isOpen_ball.eventually_mem m] with z u using ite_eq_left u
lemma diffeoOn_localizedRotation (h : SupportedRotation δ f) : DiffeoOn (localizedRotation δ f)
    (rotationChartDomain δ) := by
 refine ⟨fun x m => by
       by_cases v : x ∈ ball 0 δ
       · exact (rotateNormal_localDiffeoAt h.1 x).congrNear (localizedRotation_at _ v)
       exact (LocalDiffeoAt.id _).congrNear (rotation_eq_id_near_exterior h m v),
    ?_⟩
 intro x hx y hy b
 unfold localizedRotation at b; split at b <;>split at b
 · have : x.1 = y.1 := (Prod.mk.inj b).1
   exact Prod.ext this <| (planeRotation_invertible _).injective (Eq.trans (Prod.mk.inj b).2 (by rw [this]))
 · subst y
   rename_i p n
   exact (n (mem_ball_zero_iff.mpr (by rw [rotateNormal_norm]; exact mem_ball_zero_iff.mp p))).elim
 · subst x
   rename_i p n
   exact (n (mem_ball_zero_iff.mpr (by rw [rotateNormal_norm]; exact mem_ball_zero_iff.mp p))).elim
 exact b

end DifferentialTopology.Handles.WhitneyDisk

end

end

end OAI
