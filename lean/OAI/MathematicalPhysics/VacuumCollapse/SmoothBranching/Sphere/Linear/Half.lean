module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Linear.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.StageCharts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DecArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GravityFacts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Linear.Ray

/-!
# Two radial charts for the linear solver

We work in open ranges of the two spherical panels covering (with the axis)
the lease. The radial equations and verifications will apply unchanged on
either panel. Here we set up the chart geometry, and turn a metric profile
(in the angular grids) into a genuine Cartesian mode variation.

For reconstruction we take a radial curve supported inside a compact
subinterval of the panel. The resulting field is defined globally, by zero
off the panel. We check regularity including joint regularity in parameters,
and the expression of its first jet in terms of value and velocity data.
For regularity, very little is needed about the relative positions of the two panels:
the support, modulo time similarity, is confined to a compact part of one
panel.

Key lemmas:

* `BaseShot.build`, `wave_build`, `poly_build`, `cd_build`: metric reconstruction
* `BaseShot.jet`, `BaseShot.linRic`: reading off jets and linear Ricci
* `ink`: chart source for the radial solver
* `Constraint.zero`: propagation of constraints for the *true* residual in
  the panel, from conservation, vanishing of evolution rows (even just
  on the grids) and initial vanishing. This is an angular-grid implementation
  of the regular constraint ODE in V.C6.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Linear

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section

open SmoothBranching.Extensions Sphere.Extensions

open _root_.Filter _root_.Set
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

open _root_.Matrix Cyl Render
open Real (exp)

/-! ## Geometry -/

inductive Half
  | past
  | late

namespace Half

def panel (d : Half) (S : Stage) : Panel := match d with
  | past => S.I
  | late => S.E

def model (d : Half) (S : Stage) : Model := match d with
  | past => ⟨S.qI, fun y => S.aI (0,y)⟩
  | late => ⟨S.qE, fun y => S.aE (0,y)⟩

def sign : Half → ℝ
  | past => 1
  | late => -1

def span (d : Half) (S : Stage) : Set ℝ := match d with
  | past => Iio (S.Y - S.h)
  | late => Ioo (S.e.height 0.209) (S.Y - S.c)

def horizon (d : Half) (S : Stage) : ℝ := match d with
  | past => S.c
  | late => 0

def launch (d : Half) (S : Stage) : ℝ := match d with
  | past => S.mid
  | late => (S.Y - S.c)/2

private lemma scale_sq (s r : ℝ) :
    exp (-2*s) * (exp (-0)/r)^2 = (exp (-s)/r)^2 := by
  rw [neg_zero, Real.exp_zero, show -2*s = -s + -s by ring, Real.exp_add, div_pow, div_pow]
  ring

lemma a_past (S t) : (past.model S).a t = S.aI t := scale_sq ..

lemma a_late (S t) : (late.model S).a t = S.aE t := scale_sq ..

lemma open_span (d : Half) (S : Stage) : IsOpen (d.span S) := by
  cases d
  · exact isOpen_Iio
  · exact isOpen_Ioo

lemma nonzero (d : Half) (S : Stage) (t) (g) : (d.panel S).atFrame t g ≠ 0 := by
  cases d
  · exact S.atFrameI_ne t g
  · exact S.atFrameE_ne t g

lemma similar (d : Half) (S : Stage) : (d.panel S).Similar := by
  cases d
  · exact S.similarI
  · exact S.similarE

lemma shift (d : Half) (S : Stage) (t g) (a : ℝ) :
    (d.panel S).atFrame (t.1-a,t.2) g = exp a • (d.panel S).atFrame t g :=
  (similar d S t (-a) g).trans (by rw [neg_neg])

end Half

open Half

variable {n k m : ℕ} {S : Stage} {d : Half} {w y : ℝ} {x : V 4}

namespace BaseShot
open scoped RealArith

variable (b : BaseShot n S)
include b

lemma dry : S.Dry := b.valid.toDry

lemma order : 3 ≤ n := b.valid.order

lemma e_floor : S.e.height 0.209 < 0 := by
  rw [← b.dry.radius_e_lt (by norm_num), b.dry.radius_zero]
  norm_num

lemma launch_order (d : Half) : d.horizon S < d.launch S := by
  cases d
  · exact b.dry.mid_lo
  simp only [horizon, launch]; rarith [b.dry.length_large]

lemma horizon_mem (d : Half) : d.horizon S ∈ d.span S := by
  cases d
  · exact b.dry.mid_lo.trans b.dry.mid_hi
  exact ⟨b.e_floor, by rw [horizon]; rarith [b.dry.length_large]⟩

lemma launch_mem (d : Half) : d.launch S ∈ d.span S := by
  cases d
  · exact b.dry.mid_hi
  exact ⟨(b.horizon_mem late).1.trans (b.launch_order late),
    by rw [launch]; rarith [b.dry.length_large]⟩

lemma radius_late (hy : y ∈ late.span S) : S.e.radius y < 0.209 :=
  (b.dry.radius_e_lt (by norm_num)).mpr hy.1

lemma true_late (hy : y ∈ late.span S) : -1.5*S.b < y :=
  b.dry.true_zone ((b.radius_late hy).le.trans (by norm_num))

lemma leased (hy : y ∈ d.span S) (s g) : (d.panel S).atFrame (s,y) g ∈ lease := by
  refine ⟨d.nonzero S _ _, not_le.mp ?_⟩
  have hr := radiusAt_half.le.trans (by norm_num : (0.126:ℝ) ≤ 0.209)
  cases d
  · rw [panel, Stage.atFrameI, le_lat_ofI hr, b.dry.sound_i.rad_atFrame]
    exact ((b.dry.i_range hy).trans (by norm_num)).not_ge
  · rw [panel, Stage.atFrameE, le_lat_ofE hr, b.dry.sound_e.rad_atFrame]
    exact (b.radius_late hy).not_ge

lemma view (hy : y ∈ d.span S) (s g) :
    View (met S.g ((d.panel S).atFrame (s,y) g)) ((d.panel S).frame (s,y) g)
      ((d.model S).q y) ((d.model S).a (s,y)) d.sign := by
  cases d
  · rw [a_past]
    exact b.valid.viewI (t := (s,y)) hy _
  rw [a_late]
  exact b.valid.viewE' (t := (s,y)) hy.2 ((b.radius_late hy).le.trans (by norm_num)) _

lemma regular (hy : y ∈ d.span S) (s g) :
    (d.panel S).RegularAt (n+2 : ℕ) (s,y) g := by
  cases d
  · exact b.valid.regularI (t := (s,y)) hy g
  exact b.valid.regularE hy.2 g

lemma reg (hy : y ∈ d.span S) (s g) :
    (d.panel S).RegularAt 1 (s,y) g :=
  (b.regular hy s g).of_le (Stage.one_le n)

lemma shift_frame (hy : y ∈ d.span S) (s g) (a : ℝ) :
    (d.panel S).frame (s-a,y) g = exp a • (d.panel S).frame (s,y) g :=
  ((d.similar S).frame (b.reg hy s g) (-a)).trans (by rw [neg_neg])

lemma radial (hy : y ∈ d.span S) (s R g) :
    (d.panel S).atFrame (s,y) (R*g) = SO.spin R *ᵥ (d.panel S).atFrame (s,y) g := by
  cases d
  · exact S.radialI _ _ _
  exact b.dry.radialE hy.2 _ _

lemma radial_frame (hy : y ∈ d.span S) (s R g) :
    (d.panel S).frame (s,y) (R*g) = SO.spin R * (d.panel S).frame (s,y) g := by
  cases d
  · exact b.valid.spinI (t := (s,y)) hy _ _
  exact b.valid.spinE hy.2 _ _

lemma inj (d : Half) (D) : (d.panel S).InjectiveOn D := by
  cases d
  · exact b.dry.injI D
  exact b.dry.injE D

end BaseShot

/-- The stage families used here. -/
structure Family (n : ℕ) (F : ℝ → Stage) : Prop where
  base : ∀ p, BaseShot n (F p)
  smooth : ∀ p, Stage.SmoothAt n F p

lemma BaseShot.const (b : BaseShot n S) : Family n (fun _ => S) where
  base _ := b
  smooth p := b.valid.smooth.comp (a := p) (p := fun _ => 0) contDiffAt_const

variable {F : ℝ → Stage} {p : ℝ}

namespace Family
variable (h : Family n F)
include h

lemma panel (hy : y ∈ d.span (F p)) (s θ) :
    Panel.SmoothAt (n+2 : ℕ) (fun u => d.panel (F u)) p (s,y) θ := by
  cases d
  · exact (h.smooth p).panelI (t := (s,y)) hy θ
  exact (h.smooth p).panelE hy.2 θ

lemma model (hy : y ∈ d.span (F p)) :
    Model.Family (n+2 : ℕ) (fun u => d.model (F u)) p y := by
  have sm := (h.smooth p).toSoftAt
  have b := (h.base p).dry
  have e : ContDiffAt ℝ (n+2 : ℕ) (fun z => (z.1, ((0:ℝ),z.2))) (p,y) :=
    contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd)
  cases d
  · exact ⟨(b.aI_pos (t := (0,y)) hy).ne', sm.qI hy,
      cda (sm.aI b (t := (0,y)) hy) e rfl⟩
  exact ⟨(b.aE_pos hy.2).ne', sm.qE hy.2, cda (sm.aE b (t := (0,y)) hy.2) e rfl⟩

lemma domain_open (d : Half) : IsOpen {z : ℝ × ℝ | z.2 ∈ d.span (F z.1)} := by
  have hy : Continuous (fun p => (F p).Y) :=
    continuous_iff_continuousAt.mpr fun p => (h.smooth p).Y.continuousAt
  cases d
  · have hh : Continuous (fun p => (F p).h) :=
      continuous_iff_continuousAt.mpr fun p => (h.smooth p).h
    exact isOpen_lt continuous_snd ((hy.sub hh).comp continuous_fst)
  have hc : Continuous (fun p => (F p).c) :=
    continuous_iff_continuousAt.mpr fun p => (h.smooth p).c.continuousAt
  have he : Continuous (fun p => (F p).e.height 0.209) :=
    continuous_iff_continuousAt.mpr fun p =>
      (cda ((h.smooth p).height_e (r := 0.209) (by norm_num))
        (contDiffAt_id.prodMk contDiffAt_const) rfl).continuousAt
  exact (isOpen_lt (he.comp continuous_fst) continuous_snd).inter
    (isOpen_lt continuous_snd ((hy.sub hc).comp continuous_fst))

end Family

lemma BaseShot.model (b : BaseShot n S) (hy : y ∈ d.span S) :
    (d.model S).Good (n+2 : ℕ) y :=
  (b.const.model (p := 0) hy).good

/-! ## Metric reconstruction -/

namespace Half
variable (d : Half) (S : Stage)

def image (A : Set ℝ) : Set (V 4) :=
  {x | ∃ y ∈ A, ∃ s g, (d.panel S).atFrame (s,y) g = x}

abbrev patch := d.image S (d.span S)

/-- Radial address. -/
@[no_expose] def addr : V 4 → ℝ :=
  (d.panel S).descend univ fun t _ => t.2

open Classical in
/-- Decoder of the Cartesian metric perturbation (including zero extension). -/
@[no_expose] def packet (w : ℝ) (i : Fin 2) (x : V 4) : Mv m →L[ℝ] EAlg.Ten ℝ :=
  if x ∈ d.patch S then
    (d.panel S).descend univ (fun t g =>
      clm (fun v =>
        EAlg.ten (pull ((d.model S).view w t g v i) ((d.panel S).frame t g)⁻¹)) {
          map_add := by intros; rw [map_add, Pi.add_apply, add_pull, map_add]
          map_smul := by intros; rw [map_smul, Pi.smul_apply, smul_pull, map_smul] })
      x
  else 0

/-- Global reconstructed metric for a radial grid curve. -/
def build (w : ℝ) (u : ℝ → Mv m) : Duo Tensor :=
  fun i x => d.packet S w i x (u (d.addr S x))

lemma mem_image {A : Set ℝ} (hy : y ∈ A) (s g) :
    (d.panel S).atFrame (s,y) g ∈ d.image S A := ⟨y,hy,s,g,rfl⟩

lemma image_mono : Monotone (d.image S) := by
  rintro A B h _ ⟨y,hy,s,g,rfl⟩
  exact ⟨y,h hy,s,g,rfl⟩

lemma image_ne {A : Set ℝ} (hx : x ∈ d.image S A) : x ≠ 0 := by
  obtain ⟨_,_,_,_,rfl⟩ := hx
  exact d.nonzero S _ _

lemma image_exp {A : Set ℝ} (a : ℝ) :
    exp a • x ∈ d.image S A ↔ x ∈ d.image S A := by
  have f (a) {x} : x ∈ d.image S A → exp a • x ∈ d.image S A := by
    rintro ⟨y,hy,s,g,rfl⟩
    exact ⟨y,hy,s-a,g,d.shift S (s,y) g a⟩
  refine ⟨fun h => ?_, f a⟩
  simpa only [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul] using f (-a) h

lemma image_dir {A : Set ℝ} (hx : x ≠ 0) :
    dir x ∈ d.image S A ↔ x ∈ d.image S A := by
  simpa only [dir, Real.exp_neg, Real.exp_log (rad_pos_iff.mpr hx)] using
    d.image_exp S (A := A) (x := x) (-Real.log (rad x))

lemma build_out (hx : x ∉ d.patch S) (w) (u : ℝ → Mv m) (i) :
    d.build S w u i x = 0 := by rw [build, packet, ite_eq_right hx]; rfl

lemma build_zero (w) (u : ℝ → Mv m) (i) :
    d.build S w u i 0 = 0 :=
  d.build_out S (fun h => d.image_ne S h rfl) _ _ _

end Half

namespace BaseShot
variable (b : BaseShot n S)
include b

lemma addr (d : Half) (t g) : d.addr S ((d.panel S).atFrame t g) = t.2 :=
  Panel.descend_eq (b.inj d univ) (mem_univ t) (fun _ _ => rfl)

lemma packet (hy : y ∈ d.span S) (s g w i) (v : Mv m) :
    d.packet S w i ((d.panel S).atFrame (s,y) g) v =
      EAlg.ten (pull ((d.model S).view w (s,y) g v i) ((d.panel S).frame (s,y) g)⁻¹) := by
  rw [Half.packet, ite_eq_left (d.mem_image S hy s g),
    Panel.descend_eq (b.inj d univ) (mem_univ _)]
  · rfl
  intro h e
  refine ContinuousLinearMap.ext fun z => ?_
  have hg := b.reg hy s g
  change EAlg.ten (pull ((d.model S).view w (s,y) g z i) _) =
    EAlg.ten (pull ((d.model S).view w (s,y) h z i) _)
  rw [← ((d.model S).framed_view w (s,y) z i).rel e, ← pull_mul]
  congr 2
  rw [← mul_one (((d.panel S).frame (s,y) g)⁻¹),
    ← mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (b.reg hy s h).det)]
  conv_lhs =>
    arg 2; arg 1
    rw [← Panel.frame_rel e (hg.smooth.differentiableAt one_ne_zero)]
  rw [mul_assoc, ← mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg.det), one_mul]

lemma build (hy : y ∈ d.span S) (s g w) (u : ℝ → Mv m) (i) :
    (d.panel S).read (met (d.build S w u i)) (s,y) g =
    (d.model S).view w (s,y) g (u y) i := by
  rw [Panel.read, met, Half.build, b.addr, b.packet hy,
    EAlg.mat_ten_of_isSymm ((((d.model S).framed_view ..).symm _).pull _),
    pull_inv_pull _ (b.reg hy s g).det]

lemma build_support (d : Half) (w) (u : ℝ → Mv m) (i) (hx : x ∉ lease) :
    d.build S w u i x = 0 := by
  refine d.build_out S ?_ w u i
  rintro ⟨y,hy,s,g,rfl⟩
  exact hx (b.leased hy s g)

lemma build_vanish {A : Set ℝ} {u : ℝ → Mv m}
    (hu : ∀ y ∈ d.span S, y ∉ A → u y = 0)
    (hx : x ∉ d.image S A) (w i) :
    d.build S w u i x = 0 := by
  by_cases h : x ∈ d.patch S
  · obtain ⟨y,hy,s,g,rfl⟩ := h
    rw [Half.build, b.addr, hu y hy (fun ha => hx (d.mem_image S ha s g)), map_zero]
  exact d.build_out S h w u i

end BaseShot

def pullMap (A : M) : M →L[ℝ] M :=
  clm (fun g => pull g A) ⟨fun _ _ => add_pull .., fun _ _ => smul_pull ..⟩

lemma pull_spin (A : M) (a) (v : Duo M) (i) :
    pull (spin a v i) A = spin a (fun j => pull (v j) A) i :=
  map_spin (pullMap A).toLinearMap ..

lemma mat_spin (a) (v : Duo (EAlg.Ten ℝ)) (i) :
    EAlg.mat (spin a v i) = spin a (fun j => EAlg.mat (v j)) i :=
  map_spin EAlg.mat.toLinearMap ..

lemma Model.view_shift (M : Model) (w t g) (a : ℝ) (v : Mv m) :
    M.view w (t.1-a,t.2) g v = exp a ^ 2 • spin (w*a) (M.view w t g v) := by
  simp only [view, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    spinL_apply, Model.a]
  rw [map_smul, ← spin_add, smul_smul, show -2*(t.1-a) = (a+a) + -2*t.1 by ring,
    show -w*(t.1-a) = w*a + -w*t.1 by ring, Real.exp_add, Real.exp_add, pow_two, mul_assoc]

namespace BaseShot
variable (b : BaseShot n S)
include b

lemma wave_build (d : Half) (w) (u : ℝ → Mv m) : Wave w (d.build S w u) := by
  refine wave_field.mpr fun a i x => ?_
  by_cases hx : x ∈ d.patch S
  · obtain ⟨y,hy,s,g,rfl⟩ := hx
    apply EAlg.mat_injective
    apply (pull_eq_iff (b.reg hy (s-a) g).det).mp
    rw [← d.shift S (s,y) g a]
    refine (b.build hy (s-a) g w u i).trans ?_
    rw [b.shift_frame hy, pull_smul, mat_spin, pull_spin,
      Model.view_shift (t := (s,y)), Pi.smul_apply]
    exact congrArg (fun z => exp a ^ 2 • spin (w*a) z i)
      (funext fun j => (b.build hy s g w u j).symm)
  rw [d.build_out S ((d.image_exp S a).not.mpr hx),
    show (fun j => d.build S w u j x) = 0 from funext fun j => d.build_out S hx w u j,
    map_zero, Pi.zero_apply]

lemma orbit_read (hy : y ∈ d.span S) (s g R) (T : V 4 → M) :
    pull (orbit T ((d.panel S).atFrame (s,y) g) R) ((d.panel S).frame (s,y) g) =
      (d.panel S).read T (s,y) (R*g) := by
  rw [orbit, Panel.read, b.radial hy, b.radial_frame hy, pull_mul]

lemma framed (hy : y ∈ d.span S) (s) {T : V 4 → M} (hs : ∀ x, (T x).IsSymm)
    (hp : ∀ x ∈ lease, APoly m (orbit T x)) :
    Framed m ((d.panel S).read T (s,y)) where
  rel e := Panel.read_rel e ((b.reg hy s _).smooth.differentiableAt one_ne_zero) T
  symm _ := (hs _).pull _
  poly := ((hp _ (b.leased hy s 1)).map (pullMap _).toLinearMap).congr fun g =>
    (b.orbit_read hy s 1 g T).trans (by rw [mul_one])

lemma patch_spin {R} (hx : SO.spin R *ᵥ x ∈ d.patch S) :
    x ∈ d.patch S := by
  obtain ⟨y,hy,s,g,e⟩ := hx
  refine ⟨y,hy,s,R⁻¹*g,?_⟩
  rw [b.radial hy, e, mulVec_mulVec, ← SO.spin_mul, inv_mul_cancel, SO.spin_one, one_mulVec]

lemma poly_build (d : Half) (w) (u : ℝ → Mv m) (i x) :
    APoly m (orbit (met (d.build S w u i)) x) := by
  by_cases hx : x ∈ d.patch S
  · obtain ⟨y,hy,s,g,rfl⟩ := hx
    refine ((((d.model S).framed_view w (s,y) (u y) i).poly.rot_right g).map
      (pullMap ((d.panel S).frame (s,y) g)⁻¹).toLinearMap).congr fun R => ?_
    rw [← b.build hy s (R*g) w u i, ← b.orbit_read hy]
    exact pull_pull_inv _ (b.reg hy s g).det
  refine (IsPoly.const 0).congr fun R => ?_
  rw [orbit, met, d.build_out S (mt b.patch_spin hx), map_zero, zero_pull]

end BaseShot

/-! ## Regularity of the packet decoder -/

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {L : ℕ∞ω}

lemma cd_pull {A B : P → M} {v : P}
    (hA : ContDiffAt ℝ L A v) (hB : ContDiffAt ℝ L B v) :
    ContDiffAt ℝ L (fun z => pull (A z) (B z)) v :=
  (hB.matrix_transpose.matrix_mul hA).matrix_mul hB

namespace Family

variable (h : Family n F)
include h

section

variable {a : P → ℝ} {t : P → ℝ × ℝ} {g : P → SO} {x : P}
  (hy : (t x).2 ∈ d.span (F (a x)))
  (ha : ContDiffAt ℝ L a x) (ht : ContDiffAt ℝ L t x)
  (hg : ContDiffAt ℝ L (fun z => (g z).1) x)
include hy ha ht hg

lemma point (hk : L ≤ (n+2 : ℕ)) :
    ContDiffAt ℝ L (fun z => (d.panel (F (a z))).atFrame (t z) (g z)) x :=
  ((h.panel hy (t x).1 _).of_le hk).atFrame (H := fun u => d.panel (F u)) ha ht hg

lemma frame (hk : L+1 ≤ (n+2 : ℕ)) :
    ContDiffAt ℝ L (fun z => (d.panel (F (a z))).frame (t z) (g z)) x :=
  ((h.panel hy (t x).1 _).of_le hk).frame (H := fun u => d.panel (F u)) ha ht hg

lemma decoder (hk : L+1 ≤ (n+2 : ℕ)) (w i) :
    ContDiffAt ℝ L (fun z =>
      d.packet (m := m) (F (a z)) w i ((d.panel (F (a z))).atFrame (t z) (g z))) x := by
  refine cd_clm fun v => ?_
  have hv := (((h.model hy).of_le ((le_self_add.trans hk))).comp ha).cd_view
    (m := m) (g := g) w ht hg
  have hf := (h.frame hy ha ht hg hk).matrix_inv ((h.base _).reg hy _ _).det
  refine ((cd_pull (contDiffAt_pi.mp (hv.clm_apply (contDiffAt_const (c := v))) i) hf)
    |> EAlg.ten.contDiff.contDiffAt.comp x).congr_of_eventuallyEq ?_
  filter_upwards [(ha.prodMk ht.snd).continuousAt.eventually
    ((h.domain_open d).mem_nhds hy)] with z hz
  exact (h.base _).packet (y := (t z).2) hz (t z).1 ..

end

lemma chart (hy : y ∈ d.span (F p)) (s g) :
    DiffeoAt (n+2 : ℕ)
      (fun z => (z.1, (d.panel (F z.1)).map g z.2)) (p,center4 (s,y)) :=
  (h.panel hy s _).diffeo (by simp) ((h.base p).reg hy s g).det

lemma addr (hx : x ∈ d.patch (F p)) :
    ContDiffAt ℝ (n+2 : ℕ) (fun z => d.addr (F z.1) z.2) (p,x) := by
  obtain ⟨y,hy,s,g,rfl⟩ := hx
  rw [← Panel.map_center4]
  apply ((h.chart hy s g).smooth_iff le_rfl _).mpr
  simp only [Function.comp_def, Panel.map_eq, (h.base _).addr]
  exact contDiffAt_snd.head2.snd

lemma packet (hx : x ∈ d.patch (F p)) (w i) :
    ContDiffAt ℝ (n+1 : ℕ) (fun z => d.packet (m := m) (F z.1) w i z.2) (p,x) := by
  obtain ⟨y,hy,s,g,rfl⟩ := hx
  rw [← Panel.map_center4]
  apply ((h.chart hy s g).smooth_iff (by exact_mod_cast Nat.le_succ _) _).mpr
  simp only [Function.comp_def, Panel.map_eq]
  exact h.decoder hy contDiffAt_fst contDiffAt_snd.head2
    ((Panel.contDiff_section _).contDiffAt.comp _ contDiffAt_snd)
    (by exact_mod_cast le_refl (n+2)) w i

end Family

lemma BaseShot.cd_addr (b : BaseShot n S) (hx : x ∈ d.patch S) :
    ContDiffAt ℝ (n+2 : ℕ) (d.addr S) x :=
  cda (b.const.addr (p := 0) hx) (contDiffAt_const.prodMk contDiffAt_id) rfl

lemma BaseShot.cd_packet (b : BaseShot n S) (hx : x ∈ d.patch S) (w i) :
    ContDiffAt ℝ (n+1 : ℕ) (d.packet (m := m) S w i) x :=
  cda (b.const.packet (p := 0) (m := m) hx w i)
    (contDiffAt_const.prodMk contDiffAt_id) rfl

/-! ## Compactness off axis -/

namespace Half

/-- Cross-section at Cartesian unit radius. -/
def slice (d : Half) (S : Stage) (y : ℝ) (g : SO) :=
  dir ((d.panel S).atFrame (0,y) g)

lemma dir_atFrame (d : Half) (S : Stage) (s y g) :
    dir ((d.panel S).atFrame (s,y) g) = d.slice S y g := by
  show _ = dir ((d.panel S).atFrame (0,y) g)
  rw [← sub_self s, d.shift S (s,y) g s, dir_smul (Real.exp_pos _)]

lemma slice_eq (d : Half) (S : Stage) (y g) :
    ∃ s, d.slice S y g = (d.panel S).atFrame (s,y) g := by
  have hp := rad_pos_iff.mpr (d.nonzero S (0,y) g)
  refine ⟨0 - (-Real.log (rad ((d.panel S).atFrame (0,y) g))), ?_⟩
  rw [d.shift S (0,y), Real.exp_neg, Real.exp_log hp]
  rfl

end Half

namespace Family
variable (h : Family n F)
include h

lemma slice (hy : y ∈ d.span (F p)) (g : SO) :
    ContinuousAt (fun z => d.slice (F z.1.1) z.1.2 z.2) ((p,y),g) := by
  suffices FrameAt (n+2 : ℕ) (fun z => d.slice (F z.1) z.2) (p,y) g from this.continuousAt
  unfold FrameAt Half.slice
  have ht : ContDiffAt ℝ (n+2 : ℕ) (fun z => ((0:ℝ),z.1.2)) ((p,y),g.1) :=
    contDiffAt_const.prodMk contDiffAt_fst.snd
  have hv := h.point (x := ((p,y),g.1)) (g := fun z => snap z.2)
    (a := fun z => z.1.1) (t := fun z => (0,z.1.2)) hy contDiffAt_fst.fst ht
    (cd_snap_snd (p,y) g) le_rfl
  exact cda (contDiffAt_dir (d.nonzero _ _ _)) hv rfl

lemma off {A : Set ℝ} (hA : IsCompact A) (hm : A ⊆ d.span (F p))
    (hx : x ≠ 0) (ho : x ∉ d.image (F p) A) :
    ∀ᶠ z in 𝓝 (p,x), z.2 ∉ d.image (F z.1) A := by
  have hv : ∀ᶠ z in 𝓝 (p,x), ∀ w ∈ A ×ˢ univ, dir z.2 ≠ d.slice (F z.1) w.1 w.2 := by
    apply (hA.prod isCompact_univ).eventually_forall_of_forall_eventually
    rintro ⟨y,g⟩ hy
    have hd := (contDiffAt_dir (k := 0) hx).continuousAt.comp (x := ((p,x),(y,g)))
      continuousAt_fst.snd
    have hs := (h.slice (hm hy.1) g).comp (x := ((p,x),(y,g)))
      ((continuousAt_fst.fst.prodMk continuousAt_snd.fst).prodMk continuousAt_snd.snd)
    refine (hd.prodMk hs).eventually ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds ?_)
    intro e
    obtain ⟨s,hs⟩ := d.slice_eq (F p) y g
    exact ho ((d.image_dir _ hx).mp ⟨y,hy.1,s,g,(e.trans hs).symm⟩)
  filter_upwards [hv] with z hz
  rintro ⟨y,hy,s,g,e⟩
  apply hz (y,g) ⟨hy,trivial⟩
  rw [← e, d.dir_atFrame]

lemma cd_build (hk : k ≤ n+1) {u : ℝ → ℝ → Mv m} {A : Set ℝ}
    (hA : IsCompact A) (hm : A ⊆ d.span (F p))
    (hu : ∀ y ∈ A, ContDiffAt ℝ k (Function.uncurry u) (p,y))
    (hs : ∀ᶠ a in 𝓝 p, ∀ y ∈ d.span (F a), y ∉ A → u a y = 0)
    (hx : x ≠ 0) (w i) :
    ContDiffAt ℝ k (fun z => d.build (F z.1) w (u z.1) i z.2) (p,x) := by
  by_cases hx' : x ∈ d.image (F p) A
  · have hi := d.image_mono _ hm hx'
    refine ((h.packet hi w i).of_le (Nat.cast_le.mpr hk)).clm_apply ?_
    have hy := (h.addr hi).of_le (Nat.cast_le.mpr (hk.trans (Nat.le_succ _)))
    obtain ⟨y,hyA,s,g,rfl⟩ := hx'
    exact cda (hu y hyA) (contDiffAt_fst.prodMk hy) (by rw [(h.base _).addr])
  refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
  filter_upwards [h.off hA hm hx hx', continuousAt_fst.eventually hs] with z hz hu
  exact (h.base z.1).build_vanish hu hz w i

end Family

namespace BaseShot

variable (b : BaseShot n S) {u : ℝ → Mv m} {A : Set ℝ}
include b

lemma cd_build (hk : k ≤ n+1)
    (hA : IsCompact A) (hm : A ⊆ d.span S)
    (hu : ∀ y ∈ A, ContDiffAt ℝ k u y)
    (hs : ∀ y ∈ d.span S, y ∉ A → u y = 0) (w i) :
    IsCd k (d.build S w u i) where
  at_zero := d.build_zero ..
  contDiffAt {_} hx :=
    cda (b.const.cd_build hk (p := 0) (u := fun _ => u) hA hm
      (fun y hy => cda (hu y hy) contDiffAt_snd rfl) (Eventually.of_forall fun _ => hs) hx w i)
      (contDiffAt_const.prodMk contDiffAt_id) rfl

lemma off_build (hA : IsCompact A) (hm : A ⊆ d.span S)
    (hs : ∀ y ∈ d.span S, y ∉ A → u y = 0)
    (hx : x ≠ 0) (ho : x ∉ d.image S A) (w i) :
    d.build S w u i =ᶠ[𝓝 x] 0 := by
  filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually
    (b.const.off (p := 0) hA hm hx ho)] with z hz
  exact b.build_vanish hs hz w i

end BaseShot

/-! ## Actual and chart fields -/

/-- A Cartesian variation (one component) agrees in all frames with
the radial grid value at level y. -/
def Seen (d : Half) (S : Stage) (w : ℝ) (i : Fin 2) (h : Tensor) (y : ℝ) (v : Mv m) : Prop :=
  ∀ s g, (d.panel S).read (met h) (s,y) g = (d.model S).view w (s,y) g v i

variable {h : Tensor} {i : Fin 2} {u : ℝ → Mv m} {v : Mv m}

lemma BaseShot.seen (b : BaseShot n S) (hy : y ∈ d.span S) (w i) (u : ℝ → Mv m) :
    Seen d S w i (d.build S w u i) y (u y) :=
  fun s g => b.build hy s g w u i

namespace Seen

lemma packet (e : Seen d S w i h y v) (b : BaseShot n S) (hy : y ∈ d.span S) (s g) :
    d.packet S w i ((d.panel S).atFrame (s,y) g) v = h ((d.panel S).atFrame (s,y) g) := by
  rw [b.packet hy, ← e, Panel.read, pull_pull_inv _ (b.reg hy s g).det]
  exact EAlg.ten_mat _

lemma twins (e : Seen d S 0 i h y v) (j) : Seen d S 0 j h y (twins i v) := by
  intro s g
  simp only [e s g, Model.view_apply, neg_zero, zero_mul, spin_zero, draw_twins]

end Seen

namespace BaseShot
variable (b : BaseShot n S)
include b

lemma near (hy : y ∈ d.span S) (s g) {Q : V 4 → Prop}
    (hq : ∀ᶠ t in 𝓝 y, ∀ r R, Q ((d.panel S).atFrame (r,t) R)) :
    ∀ᶠ x in 𝓝 ((d.panel S).atFrame (s,y) g), Q x := by
  rw [← (b.reg hy s g).nhds one_ne_zero, eventually_map]
  have ht : Tendsto (fun z : V 4 => z 1) (𝓝 (center4 (s,y))) (𝓝 y) :=
    (continuous_apply _).continuousAt
  filter_upwards [ht.eventually hq] with z hz
  rw [Panel.map_eq]
  exact hz (z 0) _

lemma germ (hy : y ∈ d.span S) (s g)
    (e : ∀ᶠ t in 𝓝 y, Seen d S w i h t (u t)) :
    h =ᶠ[𝓝 ((d.panel S).atFrame (s,y) g)] d.build S w u i := by
  refine b.near hy s g ?_
  filter_upwards [e, (open_span _ _).mem_nhds hy] with t et ht r R
  rw [Half.build, b.addr]
  exact (et.packet b ht _ _).symm

lemma pullback {z : V 4} (hz : z 1 ∈ d.span S) (g G) :
    Coord.pullback ((d.panel S).map g) G z =
      pull ((d.panel S).read G (head2 z) (g*SO.r (tail2 z))) (SO.zoom (tail2 z)) :=
  Panel.pullback_map
    ((b.reg hz (z 0) _).smooth.differentiableAt one_ne_zero) G

lemma back (hy : y ∈ d.span S) (s g) :
    Coord.pullback ((d.panel S).map g) (met S.g) =ᶠ[𝓝 (center4 (s,y))] (d.model S).back := by
  have ht : Tendsto (fun z : V 4 => z 1) (𝓝 (center4 (s,y))) (𝓝 y) :=
    (continuous_apply _).continuousAt
  filter_upwards [ht.eventually ((open_span _ _).mem_nhds hy)] with z hz
  rw [b.pullback hz, Panel.read, show head2 z = (z 0,z 1) from rfl,
    (b.view hz _ _).eqn, smul_pull]
  rfl

lemma dress (hy : y ∈ d.span S) (s g)
    (e : ∀ᶠ t in 𝓝 y, Seen d S w i h t (u t)) :
    Coord.pullback ((d.panel S).map g) (met h) =ᶠ[𝓝 (center4 (s,y))]
      Linear.dress ((d.model S).decode w g i) u := by
  have ht : Tendsto (fun z : V 4 => z 1) (𝓝 (center4 (s,y))) (𝓝 y) :=
    (continuous_apply _).continuousAt
  filter_upwards [ht.eventually e, ht.eventually ((open_span _ _).mem_nhds hy)] with z ez hz
  rw [b.pullback hz, Linear.dress, Model.decode_apply]
  exact congrArg (fun g => pull g _) (ez (z 0) _)

end BaseShot

/-! ## Evaluation of first jets

The gas stimuli use the Cartesian metric jets. Their calculation
is local in radial grid data of the same order.
-/

namespace Half

variable (d : Half) (S : Stage) (w : ℝ) (i : Fin 2) (x : V 4)

@[no_expose] def jet : Mv m × Mv m →L[ℝ] M × (Ix → M) :=
  clm (fun v => (EAlg.mat (d.packet S w i x v.1), fun j =>
    rad x • EAlg.mat (pd j (d.packet S w i) x v.1 +
      d.packet S w i x (pd j (d.addr S) x • v.2)))) (by
        constructor
        · intro v z
          refine Prod.ext (by simp) (funext fun j => ?_)
          simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, map_add, smul_add]
          rw [add_add_add_comm]
        · intro c v
          refine Prod.ext (by simp) (funext fun j => ?_)
          change rad x • EAlg.mat (pd j (d.packet S w i) x (c • v.1) +
            d.packet S w i x (pd j (d.addr S) x • c • v.2)) = c • rad x • EAlg.mat _
          rw [smul_comm (pd j (d.addr S) x), map_smul, map_smul, ← smul_add, map_smul, smul_comm])

lemma jet_apply (z : Mv m × Mv m) :
    d.jet S w i x z = (EAlg.mat (d.packet S w i x z.1), fun j =>
      rad x • EAlg.mat (pd j (d.packet S w i) x z.1 +
        d.packet S w i x (pd j (d.addr S) x • z.2))) := by rfl

end Half

lemma BaseShot.jet (b : BaseShot n S)
    (hy : y ∈ d.span S) (s g) (e : ∀ᶠ t in 𝓝 y, Seen d S w i h t (u t))
    (dv : HasDerivAt u v y) :
    d.jet S w i ((d.panel S).atFrame (s,y) g) (u y, v) =
    (met h ((d.panel S).atFrame (s,y) g), Gas.jet (met h) ((d.panel S).atFrame (s,y) g)) := by
  rw [Half.jet_apply]
  set x₀ := (d.panel S).atFrame (s,y) g
  refine Prod.ext (congrArg EAlg.mat (e.self_of_nhds.packet b hy s g)) (funext fun j => ?_)
  have hx : x₀ ∈ d.patch S := d.mem_image S hy s g
  have da := (b.cd_addr hx).differentiableAt (by simp)
  have dp := (b.cd_packet (m := m) hx w i).differentiableAt (by simp)
  have ex : d.addr S x₀ = y := b.addr _ _ _
  have dv' : HasDerivAt u v (d.addr S x₀) := ex.symm ▸ dv
  have dc := dv'.differentiableAt.comp x₀ da
  have hm : met h =ᶠ[𝓝 x₀] fun x => EAlg.mat (d.packet S w i x ((u ∘ d.addr S) x)) :=
    (b.germ hy s g e).mono fun _ => congrArg EAlg.mat
  change _ = rad x₀ • pd j (met h) x₀
  rw [pd, hm.fderiv_eq, ← pd, pd_clm_comp _ (dp.clm_apply dc), pd_clm_apply dp dc,
    pd_comp dv'.differentiableAt da, dv'.hasFDerivAt.fderiv, Function.comp_apply, ex]
  rfl

lemma Family.jet (h : Family n F) (hx : x ∈ d.patch (F p)) (w i) :
    ContDiffAt ℝ n (fun z => d.jet (m := m) (F z.1) w i z.2) (p,x) := by
  refine cd_clm fun z => ?_
  simp_rw [Half.jet_apply]
  have da := (h.addr hx).of_le (show (n:ℕ∞ω)+1 ≤ _ by exact_mod_cast Nat.le_succ (n+1))
  have dp := (h.packet (m := m) hx w i).of_le (show (n:ℕ∞ω)+1 ≤ _ by simp)
  have hp : ContDiffAt ℝ n _ _ := dp.of_le le_self_add
  refine (EAlg.mat.contDiff.contDiffAt.comp _ (hp.clm_apply contDiffAt_const)).prodMk
    (contDiffAt_pi.mpr fun j =>
      ((contDiffAt_rad (d.image_ne _ hx)).comp (p,x) contDiffAt_snd).smul ?_)
  have a := cd_pd_uncurry (f := fun p => d.addr (F p)) j da
  have r := cd_pd_uncurry (f := fun p => d.packet (F p) w i) j dp
  exact EAlg.mat.contDiff.contDiffAt.comp _
    ((r.clm_apply contDiffAt_const).add (hp.clm_apply (a.smul contDiffAt_const)))

/-! ## Bounds -/

lemma dir_cnorm {h : Tensor} (hh : IsCSS h) (hx : x ≠ 0) :
    cnorm k h x = jnorm k h (dir x) :=
  congrArg (fun f => jnorm k f (dir x)) (hh _ (rad_pos_iff.mpr hx))

namespace BaseShot
variable (b : BaseShot n S)
include b

lemma compact_slice {A : Set ℝ} (hA : IsCompact A) (hm : A ⊆ d.span S) :
    IsCompact (dir '' (d.image S A)) := by
  have : dir '' (d.image S A) = Function.uncurry (d.slice S) '' (A ×ˢ univ) := by
    ext x
    constructor
    · rintro ⟨x,⟨y,hy,s,g,rfl⟩,rfl⟩
      exact ⟨(y,g), ⟨hy,trivial⟩, (d.dir_atFrame ..).symm⟩
    · rintro ⟨⟨y,g⟩,hy,rfl⟩
      exact ⟨_, d.mem_image S hy.1 0 g, rfl⟩
  rw [this]
  refine (hA.prod isCompact_univ).image_of_continuousOn fun z hz => ?_
  exact ((b.const.slice (p := 0) (hm hz.1) z.2).comp (x := z)
    ((continuousAt_const.prodMk continuousAt_fst).prodMk continuousAt_snd)).continuousWithinAt

lemma addr_dir {A : Set ℝ} (hx : x ∈ d.image S A) :
    d.addr S (dir x) = d.addr S x := by
  obtain ⟨y,_,s,g,rfl⟩ := hx
  obtain ⟨s',e⟩ := d.slice_eq S y g
  rw [d.dir_atFrame, e, b.addr, b.addr]

/-- At points represented in a compact interval, only a pointwise radial jet enters. -/
lemma build_estimate (hk : k ≤ n+1) {A : Set ℝ} (hA : IsCompact A) (hm : A ⊆ d.span S)
    (m : ℕ) (i : Fin 2) :
    ∃ C ≥ 0, ∀ (u : ℝ → Mv m), ∀ x ∈ d.image S A, ContDiffAt ℝ k u (d.addr S x) →
      cnorm k (d.build S 0 u i) x ≤ C * jnorm k u (d.addr S x) := by
  have hp {x} (hx : x ∈ d.patch S) :=
    (b.cd_packet (m := m) hx 0 i).of_le (Nat.cast_le.mpr hk)
  have ha {x} (hx : x ∈ d.patch S) :=
    (b.cd_addr hx).of_le (Nat.cast_le.mpr (hk.trans (Nat.le_succ _)))
  let w (x) := 2 ^ k * jnorm k (d.packet (m := m) S 0 i) x *
    (k.factorial * max 1 (jnorm k (d.addr S) x) ^ k)
  have hw : ContinuousOn w (dir '' (d.image S A)) := by
    rintro _ ⟨x,hx,rfl⟩
    have hx' := d.image_mono S hm ((d.image_dir S (d.image_ne S hx)).mpr hx)
    exact ((continuousAt_const.mul (hp hx').continuousAt_jnorm).mul
      (continuousAt_const.mul ((continuousAt_const.max (ha hx').continuousAt_jnorm).pow
        k))).continuousWithinAt
  obtain ⟨C,hC⟩ := (b.compact_slice hA hm).exists_bound_of_continuousOn hw
  refine ⟨|C|, abs_nonneg _, fun u x hx hu => ?_⟩
  have wn := (le_abs_self _).trans ((hC (dir x) (mem_image_of_mem _ hx)).trans (le_abs_self _))
  have hx₀ := d.image_ne S hx
  have hx' := d.image_mono S hm ((d.image_dir S hx₀).mpr hx)
  rw [dir_cnorm (wave_zero_iff.mp (b.wave_build d 0 u) i) hx₀, ← b.addr_dir hx]
  rw [← b.addr_dir hx] at hu
  refine (jnorm_clm_apply (hp hx') (hu.comp _ (ha hx'))).trans ?_
  refine (mul_le_mul_of_nonneg_left (jnorm_comp hu (ha hx'))
    (mul_nonneg (by positivity) (jnorm_nonneg ..))).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right wn (jnorm_nonneg ..))
  unfold w
  ring

lemma cnorm_off {A : Set ℝ} {u : ℝ → Mv m} (hA : IsCompact A) (hm : A ⊆ d.span S)
    (hs : ∀ y ∈ d.span S, y ∉ A → u y = 0) (hx : x ≠ 0) (ho : x ∉ d.image S A) (i) :
    cnorm k (d.build S 0 u i) x = 0 := by
  rw [dir_cnorm (wave_zero_iff.mp (b.wave_build d 0 u) i) hx,
    jnorm_congr (b.off_build hA hm hs (dir_eq_zero.not.mpr hx)
      ((d.image_dir S hx).not.mpr ho) 0 i), jnorm_zero_fun]

end BaseShot

lemma norm_rj2 {h : V 4 → P} (hh : IsCd 2 h) (hx : x ≠ 0) :
    ‖rj2 h x‖ ≤ cnorm 2 h x := by
  let f := dilate (rad x) h
  rw [← rad_smul_dir x, ← dilate_apply _ (rj2 h), ← rj2_dilate (rad_pos_iff.mpr hx).le, rad_smul_dir,
    rj2, rad_dir hx]
  have hf : ContDiffAt ℝ (2 : ℕ) f (dir x) :=
    cda (hh.contDiffAt hx)
      ((contDiffAt_const (c := rad x)).smul contDiffAt_id) (rad_smul_dir x)
  simp only [EAlg.scaleJet2, EAlg.scaleJet1, one_pow, one_smul]
  change ‖WJ.j2 f (dir x)‖ ≤ jnorm 2 f (dir x)
  rw [WJ.j2, Prod.norm_def, WJ.j1]
  refine max_le ?_ ((pi_norm_le_iff_of_nonneg (jnorm_nonneg ..)).mpr fun i => ?_)
  · simp only [Prod.norm_def]
    refine max_le (norm_le_jnorm ..) ((pi_norm_le_iff_of_nonneg (jnorm_nonneg ..)).mpr
      fun i => norm_pds_le_jnorm (l := [i]) hf (by simp))
  · exact (pi_norm_le_iff_of_nonneg (jnorm_nonneg ..)).mpr fun j =>
      norm_pds_le_jnorm (l := [i,j]) hf le_rfl

/-- The gravitational part needs a second-order estimate only in a
regular overlap (bounded away from horizons). -/
lemma BaseShot.grav_bound (b : BaseShot n S) :
    ∃ C ≥ 0, ∀ h : Tensor, IsCd 2 h → ∀ x, x ≠ 0 →
      ‖gravLin S.g h x‖ ≤ C * cnorm 2 h x := by
  have hc : ContinuousOn (fun x => fderiv ℝ (EAlg.ein 0) (rj2 S.g x))
      {x | rad x = 1} := by
    intro x hx
    have hx' := rad_pos_iff.mp ((show rad x = 1 from hx).symm ▸ zero_lt_one)
    have hj := rj2_cd (l := 0) hx' (b.valid.g_cd hx')
      (by simpa using (Nat.cast_le (α := ℕ∞ω)).mpr (Nat.le_of_succ_le b.order))
    exact (Gravity.ein_fderiv_cd hj (b.det hx')).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_rad_eq 1).exists_bound_of_continuousOn hc
  refine ⟨|C|, abs_nonneg _, fun h hh x hx => ?_⟩
  have hd : rj2 S.g (dir x) = rj2 S.g x := by
    have e : dilate (rad x) S.g = S.g := funext (b.valid.css (rad_pos_iff.mpr hx))
    simpa only [e, dilate_apply, rad_smul_dir] using
      congrFun (rj2_dilate (rad_pos_iff.mpr hx).le S.g) (dir x)
  have hv := hC (dir x) (rad_dir hx)
  rw [hd] at hv
  rw [gravLin, puncture_eq _ hx]
  exact ((fderiv ℝ (EAlg.ein 0) (rj2 S.g x)).le_opNorm _).trans
    (mul_le_mul (hv.trans (le_abs_self _)) (norm_rj2 hh hx) (norm_nonneg _) (abs_nonneg _))

/-! ## Ricci splitting in practice -/

open Coord
open Model (o)

lemma linRic_local {g g' h h' : V 4 → M} (hg : g =ᶠ[𝓝 x] g') (hh : h =ᶠ[𝓝 x] h') :
    linRic g h x = linRic g' h' x :=
  congrArg (fun f : ℝ → M => deriv f 0) (funext fun t => ricci_congr (hg.add (hh.const_smul t)))

lemma BaseShot.metric (b : BaseShot n S) (hx : x ≠ 0) :
    IsMetricAt 2 (met S.g) x where
  contDiffAt :=
    EAlg.mat.contDiff.contDiffAt.comp _ ((b.valid.g_cd hx).of_le
      (by exact_mod_cast Nat.le_of_succ_le b.order))
  eventually_isSymm := .of_forall fun _ => EAlg.isSymm_mat _
  det_ne := b.det hx

lemma BaseShot.linRic (b : BaseShot n S) (hy : y ∈ d.span S)
    (e : ∀ᶠ t in 𝓝 y, Seen d S w i h t (u t)) (hh : IsCd 2 h) (g) :
    field (d.panel S) (Coord.linRic (met S.g) (met h)) y g =
      Coord.linRic (d.model S).back (Linear.dress ((d.model S).decode w g i) u) (o y) := by
  rw [show field _ _ y g = (d.panel S).read _ (0,y) g by rfl,
    ← Panel.pullback_center4, ← IsMetricAt.linRic_pullback]
  · exact linRic_local (b.back hy 0 g) (b.dress hy 0 g e)
  · rw [Panel.map_center4]
    exact b.metric (d.nonzero S _ _)
  · rw [Panel.map_center4]
    exact EAlg.mat.contDiff.contDiffAt.comp _ (hh.contDiffAt (d.nonzero S _ _))
  · exact .of_forall fun _ => EAlg.isSymm_mat _
  · exact (b.regular hy 0 g).map.of_le (by exact_mod_cast b.order.trans (Nat.le_add_right ..))
  · exact (b.reg hy 0 g).det

/-! ## Panel sources -/

def ink (d : Half) (S : Stage) (T : Duo Tensor) (y : ℝ) (g : SO) : Duo M :=
  fun i => field (d.panel S) (painted S (T i)) y g

lemma ink_sub (d : Half) (S : Stage) (T U : Duo Tensor) :
    ink d S (T-U) = ink d S T - ink d S U := by
  funext y g i
  simp only [Pi.sub_apply, ink, field, painted_sub, sub_pull]

lemma Family.cd_ink (h : Family n F) (hk : k ≤ n) (hy : y ∈ d.span (F p))
    {T : ℝ → Duo Tensor}
    (ht : ∀ i x, x ≠ 0 → ContDiffAt ℝ k (fun z => T z.1 i z.2) (p,x)) (g) :
    ContDiffAt ℝ k (fun z => ink d (F z.1) (T z.1) z.2 g) (p,y) := by
  have hy' : ContDiffAt ℝ k (fun z => ((0:ℝ),z.2)) (p,y) :=
    contDiffAt_const.prodMk contDiffAt_snd
  let f (z : ℝ × ℝ) := (d.panel (F z.1)).atFrame (0,z.2) g
  have hf : ContDiffAt ℝ k f (p,y) :=
    h.point (a := Prod.fst) (g := fun _ => g) hy contDiffAt_fst hy' contDiffAt_const
      (by exact_mod_cast hk.trans (Nat.le_add_right ..))
  have hx : f (p,y) ≠ 0 := d.nonzero _ _ _
  have hm := cda (((h.smooth p).g hx).of_le (Nat.cast_le.mpr hk))
    (contDiffAt_fst.prodMk hf) rfl
  have hp := cd_paint (p := (p,y)) (f := f) (g := fun z => (F z.1).g) hm hf hx ((h.base p).det hx)
  have he := h.frame (x := (p,y)) (a := Prod.fst) (t := fun z => (0,z.2)) (g := fun _ => g)
    hy contDiffAt_fst hy' contDiffAt_const
    (by exact_mod_cast (show k+1 ≤ n+2 by omega))
  refine contDiffAt_pi.mpr fun i => ?_
  have hv := cd_pull (hp.clm_apply (cda (ht i _ hx) (contDiffAt_fst.prodMk hf) rfl)) he
  exact hv

variable {T : Duo Tensor}

namespace Source

variable (t : Source k m w S T) (b : BaseShot n S)
include t b

lemma cd_ink (hk : k ≤ n) (hy : y ∈ d.span S) (g) :
    ContDiffAt ℝ k (fun y => ink d S T y g) y :=
  cda (b.const.cd_ink hk (p := 0) hy (T := fun _ => T)
    (fun i _ hx => cda ((t.cd i).contDiffAt hx) contDiffAt_snd rfl) g)
    (contDiffAt_const.prodMk contDiffAt_id) rfl

lemma framed (hy : y ∈ d.span S) (i) :
    Framed m (fun g => ink d S T y g i) :=
  b.framed hy 0 (isSymm_painted _ _) (t.poly i)

lemma read (hy : y ∈ d.span S) (s g i) :
    (d.panel S).read (painted S (T i)) (s,y) g = spin (-w*s) (ink d S T y g) i := by
  have hp : (s,y) = ((0:ℝ) - -s,y) := by simp
  rw [hp, Panel.read, d.shift S (0,y), t.painted_exp b, b.shift_frame hy, smul_pull,
    pull_smul, inv_smul_smul₀ (pow_ne_zero _ (Real.exp_pos _).ne'), pull_spin, mul_neg, neg_mul]
  rfl

lemma ink_zero (hy : y ∈ d.span S) :
    ink d S T y = 0 ↔ ∀ s g i, T i ((d.panel S).atFrame (s,y) g) = 0 := by
  constructor
  · intro hz s g i
    have hx := d.nonzero S (s,y) g
    apply paint_injective hx (b.det hx)
    apply (pull_eq_iff (b.reg hy s g).det).mp
    calc
      _ = spin (-w*s) (ink d S T y g) i := t.read b hy s g i
      _ = _ := by rw [hz, Pi.zero_apply, map_zero, map_zero, zero_pull]; rfl
  intro ht
  funext g i
  rw [ink, field, painted, ht, map_zero, zero_pull]
  rfl

end Source

/-! ## Constraint propagation

After solving a selected subsystem of Ricci rows, one has an actual
residual source, with pulled constraint on its reversed divergence. If the
residual has picked rows zero, its angular frame values have type Reg (by
framing). The constraint equation becomes a regular radial ODE for a single
grid variable of that type, including across all horizons.
-/

def reverse (a : M) : M →L[ℝ] M :=
  clm (fun h => h - ((a⁻¹ * h).trace/2) • a) (by
    constructor
    · intro h k; rw [mul_add, trace_add, add_div, add_smul, add_sub_add_comm]
    · intro c h; rw [Matrix.mul_smul, trace_smul, smul_eq_mul, mul_div_assoc,
        mul_smul, smul_sub])

lemma reverse_apply (a h) : reverse a h = h - ((a⁻¹ * h).trace/2) • a := rfl

lemma cd_reverse {a : M} (ha : a.det ≠ 0) : ContDiffAt ℝ L reverse a := by
  refine cd_clm fun v => ?_
  simp_rw [reverse_apply]
  have hc : ContDiffAt ℝ L (fun x => x⁻¹ * v) a :=
    (contDiffAt_id.matrix_inv ha).matrix_mul contDiffAt_const
  have ht : ContDiff ℝ L (fun x : M => x.trace) :=
    (traceLinearMap Ix ℝ ℝ).toContinuousLinearMap.contDiff
  exact contDiffAt_const.sub
    (((ht.contDiffAt.comp a hc).div_const _).smul contDiffAt_id)

lemma Gauge.reverse {h : M} (hh : Gauge h) {a : ℝ} (ha : a ≠ 0) (q) :
    Linear.reverse (a • base q) h = h - (tr h/2) • base q := by
  have ht : (dual q * h).trace = tr h := by
    rw [← hh.contract q]
    simp only [Matrix.trace, diag_apply, mul_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      congrArg (dual q i j * ·) (hh.symm.apply i j)
  rw [reverse_apply, smul_base_inv ha, Matrix.smul_mul, trace_smul, ht, smul_eq_mul,
    mul_div_assoc, mul_comm a⁻¹, smul_smul, mul_assoc, inv_mul_cancel₀ ha, mul_one]

/-- Pulled conservation in this panel. -/
def Constraint (d : Half) (S : Stage) (T : Duo Tensor) : Prop :=
  ∀ y ∈ d.span S, ∀ g i,
    let c := (d.panel S).map g
    let g := pullback c (met S.g)
    let h := pullback c (painted S (T i))
    Coord.div g (fun z => reverse (g z) (h z)) (o y) = 0

namespace Constraint

@[no_expose] def decoder (B : Model) (w : ℝ) (g : SO) (i : Fin 2) (z : V 4) : Rv m →L[ℝ] M :=
  (reverse (B.back z)).comp <| (pullMap (SO.zoom (tail2 z))).comp <|
    (ContinuousLinearMap.proj i).comp <| (spinL (-w*z 0)).comp <|
      (RG m).dval (g * SO.r (tail2 z))

lemma decoder_apply (B w g i z) (v : Rv m) :
    decoder B w g i z v = reverse (B.back z)
      (pull (spin (-w*z 0) ((RG m).dval (g*SO.r (tail2 z)) v) i) (SO.zoom (tail2 z))) := by rfl

lemma decoder_o {B : Model} (hb : B.Good L y) (w g i) (v : Rv m) :
    decoder B w g i (o y) v = (RG m).dval g v i -
      (tr ((RG m).dval g v i)/2) • base (B.q y) := by
  rw [decoder_apply, Model.back_o, show o y 0 = 0 from rfl, mul_zero, spin_zero, Model.o,
    tail2_center4, SO.r_zero, SO.zoom_zero, mul_one, pull_one]
  exact (RG_reg v g i).toGauge.reverse hb.ne _

lemma cd_decoder {B : Model} (hb : B.Good L y) (w g i) :
    ContDiffAt ℝ L (decoder (m := m) B w g i) (o y) := by
  have hr := (cd_reverse hb.det).comp (o y) hb.metric.contDiffAt
  refine cd_clm fun v => ?_
  simp_rw [decoder_apply]
  have hv : ContDiffAt ℝ L _ (o y) := ((RG m).cd_dval (Panel.contDiff_section g).contDiffAt).clm_apply
    (contDiffAt_const (c := v))
  have hz : ContDiffAt ℝ L _ (o y) := (SO.contDiff_zoom.comp contDiff_tail2).contDiffAt
  exact hr.clm_apply (cd_pull
    (contDiffAt_pi.mp (cd_spin (contDiffAt_const.mul contDiffAt_id.head2.fst) hv) i) hz)

@[no_expose] def rate (B : Model) (w y : ℝ) : Rv m →L[ℝ] Rv m :=
  clm (fun v => (RG m).scan fun g i =>
    B.sq y • propagation B.back (decoder B w g i) (o y) v)
    (by
      constructor
      · intro v w; rw [← map_add]; congr 1
        funext g i
        rw [Pi.add_apply, Pi.add_apply, map_add, smul_add]
      · intro c v; rw [← map_smul]; congr 1
        funext g i
        rw [Pi.smul_apply, Pi.smul_apply, map_smul, smul_comm])

lemma rate_apply (B w y) (v : Rv m) :
    rate B w y v = (RG m).scan fun g i =>
      B.sq y • propagation B.back (decoder B w g i) (o y) v := by rfl

lemma cont_rate {B : Model} (hb : B.Good 1 y) (w) :
    ContinuousAt (rate (m := m) B w) y := by
  suffices ContDiffAt ℝ 0 (rate (m := m) B w) y from this.continuousAt
  refine cd_clm fun v => ?_
  simp_rw [rate_apply]
  refine (RG m).cd_scan fun g => contDiffAt_pi.mpr fun i => ?_
  have hb' := hb.of_le (show 0+1 ≤ _ by simp)
  exact (hb.sq.of_le bot_le).smul (((cd_propagation hb'.metric (cd_decoder hb' w g i)).comp y
    Model.cd_o.contDiffAt).clm_apply contDiffAt_const)

/-- If the reversed decode represents a conserved tensor in each frame, the
grid automatically satisfies a regular homogeneous ODE. -/
lemma ode {B : Model} (hb : B.Good 1 y)
    {r : ℝ → Rv m} (hr : DifferentiableAt ℝ r y)
    (hc : ∀ g i, Coord.div B.back (dress (decoder B w g i) r) (o y) = 0) :
    HasDerivAt r (rate B w y (r y)) y := by
  let v := deriv r y
  have h (g i) :
      B.sq y • propagation B.back (decoder B w g i) (o y) (r y) = (RG m).dval g v i :=
    propagate ((cd_decoder hb w g i).differentiableAt one_ne_zero)
      hr.hasDerivAt .rfl (hc g i) hb.ne (B.back_o y) (RG_reg ..) (decoder_o hb ..)
  simp_rw [rate_apply, h]
  rw [(RG m).scan_dval]
  exact hr.hasDerivAt

def sample (d : Half) (m : ℕ) (S : Stage) (T : Duo Tensor) (y : ℝ) :=
  (RG m).scan (ink d S T y)

variable (b : BaseShot n S) (t : Source 1 m w S T)
include b t

lemma recover (hy : y ∈ d.span S) (hp : pick m (ink d S T y) = 0) (g : SO) :
    (RG m).dval g (sample d m S T y) = ink d S T y g :=
  (RG m).dval_scan (fun i => picked hp i (t.framed b hy i)) g

lemma deriv_sample (c : Constraint d S T) (hy : y ∈ d.span S)
    (hp : ∀ᶠ z in 𝓝 y, pick m (ink d S T z) = 0) :
    HasDerivAt (sample d m S T)
      (rate (d.model S) w y (sample d m S T y)) y := by
  have hd : ContDiffAt ℝ (1 : ℕ) (sample d m S T) y :=
    (RG m).cd_scan (t.cd_ink b ((by decide : 1 ≤ 3).trans b.order) hy)
  apply ode ((b.model hy).of_le (Stage.one_le n)) (hd.differentiableAt (by simp))
  intro g i
  refine (Coord.div_congr (b.back hy 0 g).symm ?_).trans (c y hy g i)
  have ht : Tendsto (fun z : V 4 => z 1) (𝓝 (o y)) (𝓝 y) :=
    (continuous_apply _).continuousAt
  filter_upwards [b.back hy 0 g, ht.eventually hp,
    ht.eventually ((open_span _ _).mem_nhds hy)] with z hz hp hy
  rw [dress, decoder_apply, hz, b.pullback hy, recover b t hy hp,
    show head2 z = (z 0,z 1) from rfl, t.read b hy]

/-- Vanishing of picked rows plus vanishing at a single radial level
implies vanishing throughout. -/
theorem zero (c : Constraint d S T)
    {I : Set ℝ} (ho : IsOpen I) (hc : I.OrdConnected) (hm : I ⊆ d.span S)
    (hp : ∀ y ∈ I, pick m (ink d S T y) = 0)
    (hz : ∃ y ∈ I, ink d S T y = 0) :
    ∀ y ∈ I, ink d S T y = 0 := by
  obtain ⟨a,ha,hz⟩ := hz
  intro y hy
  have hu := hc.uIcc_subset ha hy
  have hv : sample d m S T y = 0 :=
    zero_flow (a := a) (L := rate (d.model S) w)
      (fun _ h => (cont_rate ((b.model (hm (hu h))).of_le
        (Stage.one_le n)) w).continuousWithinAt)
      (fun _ h => deriv_sample b t c (hm (hu h)) (mem_of_superset (ho.mem_nhds (hu h)) hp))
      (by rw [sample, hz, map_zero])
  funext g
  rw [← recover b t (hm hy) (hp y hy), hv, map_zero, Pi.zero_apply]

end Constraint

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Linear
