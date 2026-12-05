module

public import OAI.GeometricTopology.TorusInsertion.Rescaling
public import OAI.GeometricTopology.MarkedCurve.Isotopy
public import OAI.DifferentialTopology.Handles.FramedSurface

namespace OAI

@[expose] public section

/-!
The parent and child attaching maps use separate scale parameters.
-/

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace GeometricTopology.TorusInsertion
open TorusSubdivision
open SquareCircle
open GeometricTopology.TorusEmbedding (circleEquiv squareHomeomorph)
open DifferentialTopology
open DifferentialTopology.Handles (TorusFactor toComplex twoTorus diskInTorus puncturedTorus)
open scoped CircleHomeomorphism

def ValidScales (δ ρ : ℝ) := 0<δ ∧ 0<ρ ∧ ρ<δ ∧ 8*ρ<1
lemma eventually_admissible {δ}(t:0<δ):∀ᶠρ in 𝓝[>] 0, ValidScales δ ρ:=by
 filter_upwards [self_mem_nhdsWithin, (nhdsWithin_le_nhds (s := Ioi 0)
   (gt_mem_nhds t)), (nhdsWithin_le_nhds (s := Ioi 0)
    (gt_mem_nhds (by norm_num : (0 : ℝ)<1/8)))] with ρ (b : 0<ρ) (c : ρ<δ) (d : ρ<1/8)
 exact ⟨t, b, c, by linarith⟩

def scaleEquiv (v:ℝ)(n:v≠0):ℝ≃L[ℝ]ℝ:=.smulLeft (Units.mk0 v n)

def parentScale : LinearContraction where
   L := Complex.equivRealProdCLM.trans (ContinuousLinearEquiv.prodCongr
     (scaleEquiv (1/8) (by norm_num)) (scaleEquiv (1/8) (by norm_num)))
   image_unitBall_subset {x} h := by
     change ‖((1/8 : ℝ)*x.re, (1/8 : ℝ)*x.im)‖<1
     have a := Complex.abs_re_le_norm x
     have b := Complex.abs_im_le_norm x
     simp [Prod.norm_def]
     constructor<;>linarith

variable {δ ρ : ℝ}

def childScale (s : ValidScales δ ρ) (r : TorusFactor) : LinearContraction where
   L := (Complex.equivRealProdCLM.trans (ContinuousLinearEquiv.prodComm _ _ _)).trans
        (ContinuousLinearEquiv.prodCongr
          (scaleEquiv (r.signedDistance (ρ/δ)) (by
             rw [← r.signedDistance_zero, r.injective_signedDistance.ne_iff]
             have := s.1; have := s.2.1; positivity))
          (scaleEquiv (-8*ρ) (by have := s.2.1; exact mul_ne_zero (by norm_num) (ne_of_gt s.2.1))))
   image_unitBall_subset {x} d := by
     change ‖((r.signedDistance (ρ/δ)*x.im,-8*ρ*x.re) : Plane)‖<1
     have a := Complex.abs_re_le_norm x
     have b := Complex.abs_im_le_norm x
     rw[Prod.norm_def, max_lt_iff]
     simp only [Real.norm_eq_abs, show |r.signedDistance (ρ/δ)|= ρ/δ from by
        cases r <;> simp [TorusFactor.signedDistance, abs_of_pos (div_pos s.2.1 s.1)],
        abs_mul, abs_neg, abs_of_pos s.2.1, abs_of_pos (by norm_num : 0<(8 : ℝ))]
     exact ⟨lt_of_le_of_lt (mul_le_of_le_one_right (div_pos s.2.1 s.1).le (b.trans d))
              ((div_lt_one s.1).mpr s.2.2.1),
           lt_of_le_of_lt (mul_le_of_le_one_right (by have := s.2.1; positivity) (a.trans d)) s.2.2.2⟩

def scales (s : ValidScales δ ρ) : InsertionScales where
   contractions
    | .none => parentScale
    | .some r => childScale s r

lemma leaves_in (s : ValidScales δ ρ) (z : ℂ) (y : SquareBoundary) :
    (scales s).localParametrization none z y = (DifferentialTopology.Handles.diskInTorus z, y) := by
   change (angleCoordinates ((1/8 : ℝ)*z.re, (1/8 : ℝ)*z.im), y) = _
   unfold angleCoordinates DifferentialTopology.Handles.diskInTorus DifferentialTopology.Handles.torusParam DifferentialTopology.Handles.ScaledDisk.parametrize
   simp
   constructor<;>(congr 1; ring)

lemma knob_shape (s : ValidScales δ ρ) :
    (scales s).Hole none = (puncturedTorus ×ˢ univ)ᶜ := by
  ext a
  constructor
  · rintro ⟨z, h, t, rfl⟩ m
    rw[leaves_in] at m
    exact m.1 ⟨_, mem_ball_zero_iff.mpr h, rfl⟩
  intro d
  obtain ⟨z, h, c⟩ : a.1 ∈ diskInTorus '' ball 0 1 := notMem_compl_iff.mp (fun t => d ⟨t, trivial⟩)
  exact ⟨_, mem_ball_zero_iff.mp h, _, (leaves_in ..).trans (Prod.ext c rfl)⟩

lemma slot_est {s : ValidScales δ ρ} {r : TorusFactor} {x z} (t :‖z‖ ≤ 1) :
    let g := (scales s).localParametrization (some r) z x
    g.1 ∈ puncturedTorus ∧ ∀ v : ℂ, ‖v‖ ≤ 1 → g.1 ≠ diskInTorus v := by
 intro g

 have c (v) (h :‖v‖ ≤ 1) (e : g.1 = diskInTorus v) : False := by
   have u := leaves_in s v g.2
   exact nomatch ((scales s).port_injective t h (show g = _ from (show g = (diskInTorus v, g.2) from Prod.ext e rfl).trans u.symm)).1
 exact ⟨fun w => by obtain ⟨z, j, m⟩ := w; exact c z (mem_ball_zero_iff.mp j).le m.symm, c⟩

def rotatedCoordinate (y : SquareBoundary) : ℂ := toComplex (-(circlePoint y).2) (circlePoint y).1

lemma leaves_out (s : ValidScales δ ρ) (r : TorusFactor) (x : SquareBoundary) {z : ℂ} (k :‖z‖ ≤ 1) :
    let g := (scales s).localParametrization (some r) z x
    g.1 = r.permute (circleEquiv x, circleParam (ρ*z.re)) ∧
     δ • rotatedCoordinate g.2 = toComplex (r.signedDistance δ) (ρ*z.im) := by
 intro g
 refine ⟨congrArg r.permute (Prod.ext rfl (show circleParam (- (-8*ρ*z.re)/8) = circleParam (ρ*z.re) by ring_nf)), ?_⟩
 have v :|ρ/δ*z.im| ≤ 1 := (lt_of_le_of_lt
      (abs_mul ..|>.le.trans_eq (by rw[abs_of_pos (div_pos s.2.1 s.1)]))
      (lt_of_le_of_lt (mul_le_of_le_one_right (div_pos s.2.1 s.1).le
       ((Complex.abs_im_le_norm z).trans k)) ((div_lt_one s.1).mpr s.2.2.1))).le

 have t : circlePoint g.2 = (ρ/δ*z.im, -r.signedDistance 1) := by
   change squarePoint (circleParam (offset r+(r.signedDistance (ρ/δ)*z.im)/8)) = _
   rcases r
   · exact parametrize_bottom (abs_le.mp v)
   simp only [offset, TorusFactor.signedDistance, neg_neg]
   rw[show 3/4+(- (ρ/δ)*z.im)/8 = 3/4-(ρ/δ*z.im)/8 by ring]
   exact parametrize_top (abs_le.mp v)
 apply Complex.ext
 · simp [rotatedCoordinate, t]; cases r<;>simp[TorusFactor.signedDistance]
 simp[rotatedCoordinate, t]
 have := s.1
 field_simp

variable (s : ValidScales δ ρ)
def twistedChildChart (q : TorusFactor → DifferentialTopology.unitCircle → DifferentialTopology.unitCircle) (r : TorusFactor) (x : SquareBoundary) (z : ℂ) : modelSpace :=
   (scales s).localParametrization (some r) (planeRotation (q r (circleEquiv x)) z) x
def twistedAttachments (q : TorusFactor → DifferentialTopology.unitCircle → DifferentialTopology.unitCircle) : AttachingMaps TorusFactor modelSpace where
   boundarySet := (scales s).modelAttachments.boundarySet
   outerMap := (scales s).modelAttachments.outerMap
   innerMaps r x y := twistedChildChart s q r x (circleEquiv y).val

lemma wheel_norm (w : DifferentialTopology.unitCircle) (z : ℂ) :
    ‖planeRotation w z‖=‖z‖ := by rw [planeRotation_apply, norm_mul, RadialCoordinates.norm_direction, one_mul]
lemma twistedChart_est (q r x) {z} (u :‖z‖ ≤ 1) :
  (twistedChildChart s q r x z).1 ∈ puncturedTorus ∧ ∀ v : ℂ, ‖v‖ ≤ 1 → (twistedChildChart s q r x z).1 ≠ diskInTorus v :=
   slot_est ((wheel_norm ..).trans_le u)

lemma twistedChart_unique {q r x z r' y w} (u :‖z‖ ≤ 1) (v :‖w‖ ≤ 1)
    (k : twistedChildChart s q r x z = twistedChildChart s q r' y w) : r = r' ∧ x = y ∧ z = w := by
 obtain ⟨e, t, rfl⟩ := (scales s).port_injective ((wheel_norm ..).trans_le u)
    ((wheel_norm ..).trans_le v) k
 obtain rfl := Option.some.inj e
 exact ⟨rfl, rfl, mul_left_cancel₀ (unitSphere.ne _) t⟩

def twistedInterior (q : TorusFactor → DifferentialTopology.unitCircle → DifferentialTopology.unitCircle) (r : TorusFactor) : Set modelSpace := {g|∃ x : SquareBoundary,∃ z : ℂ,‖z‖<1 ∧ twistedChildChart s q r x z = g}

lemma twistedInterior_eq (q r) : twistedInterior s q r = (scales s).Hole (some r) := by
 ext g; constructor
 · rintro ⟨x, z, u, rfl⟩; exact ⟨_, (wheel_norm ..).trans_lt u, x, rfl⟩
 rintro ⟨z, u, x, e⟩
 obtain ⟨w, m⟩ :∃ w : ℂ, planeRotation (q r (circleEquiv x)) w = z := by
   exact ⟨_, mul_div_cancel₀ z (unitSphere.ne _)⟩
 refine ⟨x, w, (wheel_norm ..).symm.trans_lt (m.symm ▸ u),?_⟩
 rwa [twistedChildChart, m]

lemma lip_ink (q) :
   (twistedAttachments s q).boundarySet = (puncturedTorus ×ˢ univ) \ ⋃r, twistedInterior s q r := by
 change (⋃i, (scales s).Hole i)ᶜ = _
 simp_rw [twistedInterior_eq]
 have t : (⋃i, (scales s).Hole i) =
      (puncturedTorus ×ˢ univ)ᶜ ∪ ⋃r, (scales s).Hole (some r) := by
    rw [← knob_shape s]; exact iUnion_option _
 rw [t, compl_union, compl_compl]
 exact (sdiff_eq _ _).symm

abbrev angleEquiv : SquareBoundary ≃ₜ DifferentialTopology.unitCircle:=circleEquiv
def angularRotation (w : DifferentialTopology.unitCircle) : CircleHomeomorphism :=
    (angleEquiv.trans (Homeomorph.mulLeft w)).trans angleEquiv.symm
@[fun_prop] lemma continuous_rotation : Continuous angularRotation := CircleHomeomorphism.continuous_of_uncurry (by
   show Continuous fun p : DifferentialTopology.unitCircle×SquareBoundary => angleEquiv.symm (p.1*angleEquiv p.2)
   fun_prop)

lemma rotated_child_eq (q r x y) : (twistedAttachments s q).innerMaps r x y =
    (scales s).modelAttachments.innerMaps r x (angularRotation (q r (angleEquiv x)) y) := by
 rw[twistedAttachments]; dsimp only
 change _ = (scales s).localParametrization (some r) (angleEquiv (angleEquiv.symm (q r (angleEquiv x)*angleEquiv y))).val x
 rw[angleEquiv.apply_symm_apply]
 rfl

lemma child_eq_of_trivialRotation {q r} (u : q r = 1) :
   (twistedAttachments s q).innerMaps r = (scales s).modelAttachments.innerMaps r := by
 funext x y
 rw [rotated_child_eq, u]
 congr
 change angleEquiv.symm (1*angleEquiv y) = y
 simp

theorem exists_marked_replacement (q) (u : q TorusFactor.second = 1)
    (w : Continuous (q TorusFactor.first)) :
   ∃ (C : TorusReplacement TorusFactor) (m : BoundaryMarkings TorusFactor), MarkedReplacement (twistedAttachments s q) C m ∧
    m.outerLongitude = Homeomorph.refl _ ∧ (q TorusFactor.first = 1 → C.HasEdgeAngles ∧ ∀ i, Nonempty (CoreParametrization (C.e i))) := by
 obtain ⟨C, d, t, o⟩ := (scales s).exists_decoration
 by_cases a : q TorusFactor.first = 1
 · refine ⟨C, (scales s).marks,?_, rfl, fun _ => ⟨t, o⟩⟩
   obtain ⟨b, z, r⟩ := d.exists_marked_correspondence
   exact ⟨b, z, by intro i; rw[child_eq_of_trivialRotation _ (by cases i; exact a; exact u)]; exact r _⟩
 obtain ⟨E, m, j, _, b⟩ := d.change_boundary_marking .first (o _).some _ (continuous_rotation.comp (w.comp angleEquiv.continuous))
     (L' := twistedAttachments s q) (show (twistedAttachments s q).boundarySet = (scales s).modelAttachments.boundarySet from rfl)
     rfl (fun i n => child_eq_of_trivialRotation _ (by cases i; exact (n rfl).elim; exact u)) (rotated_child_eq _ _ _)
 exact ⟨E, m, j, b, fun l => (a l).elim⟩

end GeometricTopology.TorusInsertion

end

end

end OAI
