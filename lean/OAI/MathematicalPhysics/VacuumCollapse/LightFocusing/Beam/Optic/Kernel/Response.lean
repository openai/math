module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.Kernel.Point

/-!
# Paying for derivatives via screening

We test fields by integration against arbitrary smooth disk kernels,
at nonzero radii r up to order N^(-0.4). A term is cheap
if after multiplication by r it tests linear; it is good if it tests
weak even as-is. Cheap terms can harmlessly be multiplied by the
linear forms in the offset which arise from the motion
of the frame.

By transverse IBP, transverse derivatives of flux are cheap. We exploit
curvature symmetries and Ricci flatness to bootstrap this, recovering
a good trace identity for the main Hessian correction (`good_lap`).
This leads to the weak response of the corrected force.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.Kernel

set_option genSizeOf false
set_option genInjectivity false
noncomputable section
set_option autoImplicit false

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.Ultra.Grow

open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

open Set Filter SmoothBranching.Ultra SmoothBranching.Stat MeasureTheory SmoothBranching.Coord Radial
open SmoothBranching.Geometry.Kernel SmoothBranching.Geometry.Kernel.Hue

variable [Freq]
open SmoothBranching.Stat.Freq (N)
local notation "R" => N ^ (-0.4 : ℝ)

variable {U : Set (V 3)} {g : G} {a : Hy G}
  {s : Hy State}
  {o : State} {z : Hy (Ω → State)} {P : Box}

/-! ## Vacuum partial traces -/

def cut (a : G) (i k : Ix) : Field := fun z u =>
  ∑ b : IxS, raised a i (idx b) k (idx b) z u

namespace Ready
variable {a : G} {z : State} {u : X} (h : Ready g a z u)
omit [Freq]
include h

lemma viewed : IsMetricAt 2 (view a z) u := view_metric (h.metric.of_le dc2) h.det

variable [CurvatureAPI]

lemma both (i j k l : Ix) : W a i j k l z u = W a j i l k z u := by
  rw [W, h.viewed.riemann_skew_left, h.viewed.riemann_skew_right, neg_neg]
  rfl

lemma left (i j k l : Ix) : raised a i j k l z u = -raised a j i k l z u := by
  rw [raised, Finset.sum_comm, raised]
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [factor_eq, factor_eq, W, h.viewed.riemann_skew_left, mul_neg]
  rw [mul_comm ((view a z u)⁻¹ i _)]
  rfl

lemma right (i j k l : Ix) : raised a i j k l z u = -raised a i j l k z u := by
  simp only [raised, W, h.viewed.riemann_skew_right _ _ k l, mul_neg, Finset.sum_neg_distrib]

lemma flip (i j k l : Ix) : raised a i j k l z u = raised a j i l k z u := by
  rw [h.left, h.right, neg_neg]

lemma left0 (i k l : Ix) : raised a i i k l z u = 0 :=
  neg_eq_self.mp (h.left ..).symm

lemma right0 (i j k : Ix) : raised a i j k k z u = 0 :=
  neg_eq_self.mp (h.right ..).symm

lemma trace (i k : Ix) : ∑ j, raised a i j k j z u = 0 := by
  have e p : ∑ j, ∑ q, (view a z u)⁻¹ j q * W a p q k j z u = 0 := by
    simp only [h.both p _ k]
    unfold W
    rw [← ricci_eq h.viewed.det_ne, view_vacuum (h.metric.of_le dc2) h.vacuum h.det]
    rfl
  simp only [raised, factor_eq, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, e, mul_zero, Finset.sum_const_zero]

lemma mixed : cut a 1 0 z u = 0 := by
  have e := h.trace 1 0
  rw [four_sum, h.right0, h.left0, zero_add, zero_add] at e
  exact e

lemma sum_rule : -(∑ b : IxS, cut a (idx b) (idx b) z u) / 2 = cut a 1 1 z u := by
  have e (i : Ix) : raised a 0 i 0 i z u + raised a 1 i 1 i z u + cut a i i z u = 0 := by
    have t := h.trace i i
    rw [four_sum, h.flip, h.flip i 1] at t
    exact t
  have e0 := e 0
  have e1 := e 1
  rw [h.left0, zero_add, h.flip] at e0
  rw [h.left0, add_zero] at e1
  have es := Finset.sum_eq_zero (s := Finset.univ) fun b _ => e (idx b)
  simp only [Finset.sum_add_distrib] at es
  change cut a 0 0 z u + cut a 1 1 z u + _ = 0 at es
  linear_combination (e0 - e1 - es) / 2

end Ready

/-! ## Testing fields -/

inductive Price
  | cheap
  | good

open Price

def Price.hue : Price → Hue
  | cheap => linear
  | good => weak

def Price.rate (r : Hy ℝ) : Price → Hy ℝ
  | cheap => 1
  | good => r

/-- Kernel bills: we test r times f. -/
def Paid (_ : Full U g a o z P) (p : Price) (f : G → Field) : Prop :=
  ∀ ⦃r : Hy ℝ⦄, r ≲ₛ R → ∀ {K}, Stamp K →
    Paint P p.hue (p.rate r) (fun n => disk.Q (fun η => K η * (r * f a (z n) (embed (r • η)))))

section
variable {h : Full U g a o z P} {f f' : G → Field}

namespace Paid
variable {p : Price}

lemma test (hf : Paid h good f) {r : Hy ℝ} (hr : r ≲ₛ R) (hn : Ev (r ≠ 0)) {K} (hK : Stamp K) :
    Tone P weak (fun n => disk.Q (fun η => K η * f a (z n) (embed (r • η)))) := by
  have hi : Paint P steady r⁻¹ (fun _ => r⁻¹) := .real (by ugrow [])
  have hm : r⁻¹ * r ≲ₛ 1 := by ugrow []
  refine ((hi.mul (hf hr hK)).mono hm).congr fun n => hn.mono fun h => ?_
  rw [← disk.mul]
  exact disk.congr fun _ _ => by rw [mul_left_comm, inv_mul_cancel_left₀ h]

lemma congr (hf : Paid h p f)
    (e : ∀ {a z w}, Ready g a z w → f a z w = f' a z w) : Paid h p f' := by
  intro r hr K hK
  refine (hf hr hK).congr fun n => ?_
  have hl : Ev (∀ η ∈ disk.set, Ready g a (z n) (embed (r • η))) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hη => h.valid_ready (allowed hr hη) n
  exact hl.mono fun hl => disk.congr fun η hη => by rw [e (hl η hη)]

lemma zero : Paid h p (fun _ _ _ => 0) := by
  intro r hr K hK
  simp only [mul_zero]
  exact disk.paint fun _ _ => .zero

lemma add (hf : Paid h p f) (hf' : Paid h p f') :
    Paid h p (fun a z w => f a z w + f' a z w) := by
  intro r hr K hK
  simp only [mul_add, disk.add]
  exact .add (hf hr hK) (hf' hr hK)

lemma neg (hf : Paid h p f) : Paid h p (fun a z w => -f a z w) := by
  intro r hr K hK
  simp only [mul_neg, disk.neg]
  exact .neg (hf hr hK)

lemma sub (hf : Paid h p f) (hf' : Paid h p f') :
    Paid h p (fun a z w => f a z w - f' a z w) := by
  simpa only [sub_eq_add_neg] using hf.add hf'.neg

lemma half (hf : Paid h p f) : Paid h p (fun a z w => f a z w / 2) := by
  intro r hr K hK
  simpa only [div_eq_mul_inv, ← mul_assoc, disk.mul'] using (hf hr hK).half

lemma sum {ι : Type} [Fintype ι] {f : G → State → X → ι → ℝ}
    (hf : ∀ i, Paid h p (fun a z w => f a z w i)) :
    Paid h p (fun a z w => ∑ i, f a z w i) := by
  intro r hr K hK
  simp only [Finset.mul_sum, disk.sum]
  exact .sum fun i => hf i hr hK

lemma cheaper (hf : Paid h good f) : Paid h cheap f := by
  intro r hr K hK
  exact (hf hr hK).small (hr.trans_strict R_small)

lemma point (hp : ∀ {w : Hy Plane}, Allowed w → Tone P weak (fun n => f a (z n) (embed w))) :
    Paid h good f := by
  intro r hr K hK
  have hr' : Paint P steady r (fun _ => r) := .real (by ugrow [])
  exact disk.paint fun _ hη => (hK.tone hη).mulL (hr'.mulR (hp (allowed hr hη)))

open Function

lemma transverse (b : IxS)
    (hc : ∀ {a z u}, Ready g a z u → ContDiffAt ℝ ∞ (uncurry (f a)) (z, u))
    (hp : ∀ ⦃r : Hy ℝ⦄, r ≲ₛ R → ∀ {η : Hy Plane}, Ev (η ∈ disk.set) →
      Paint P p.hue (p.rate r) (fun n => f a (z n) (embed (r • η)))) :
    Paid h p (fun a => D (idx b) (f a)) := by
  intro r hr K hK
  have t : Paint P p.hue (p.rate r) (fun n =>
      disk.Q (fun η => pd b K η * f a (z n) (embed (r • η)))) :=
    disk.paint fun _ hη => ((hK.D b).tone hη).mulL (hp hr hη)
  refine t.neg.congr fun n => ?_
  have hl : Ev (∀ η ∈ disk.set, Ready g a (z n) (embed (r • η))) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hη => h.valid_ready (allowed hr hη) n
  exact hl.mono fun hl => (transverse_ibp (fun η hη => hc (hl η hη)) hK b).symm

lemma spin_gain (hf : Paid h cheap f) (i : Ix) :
    Paid h good (fun a z u => (spin a z *ᵥ u) i * f a z u) := by
  intro r hr K hK
  simp only [mulVec_embed, Finset.sum_mul, Finset.mul_sum, disk.sum]
  refine .sum fun b => ?_
  have t := (h.spin_tone i (idx b)).mulL (hf hr (hK.mul (contDiff_apply _ _ b)))
  have hr' : Paint P steady r (fun _ => r) := .real (by ugrow [])
  refine (hr'.mulR t).congr fun n => .of_forall ?_
  intro
  rw [← disk.mul, ← disk.mul]
  refine disk.congr fun η _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ac_rfl

end Paid

/-! ## The trace argument -/

/-- Hessian representative (see `phi_hess`). -/
def H (g a : G) (b c : IxS) : Field := D (idx c) (pot (a - g) 0 0 (idx b))

def lap (g a : G) : Field := fun z u => ∑ b, H g a b b z u

namespace Full
variable (h)

lemma cheap_flux (b : IxS) (i j l : Ix) :
    Paid h cheap (fun a => D (idx b) (flux g a i j l)) :=
  .transverse b (fun t => t.flux_cd _ _ _) (fun {_} hr {_} hη => h.flux_tone (allowed hr hη) i j l)

lemma good_flux (b : IxS) :
    Paid h good (fun a z u => D (idx b) (flux g a 1 (idx b) 0) z u - H g a b b z u) := by
  let f (a : G) (z : State) (u : X) := flux g a 1 (idx b) 0 z u - pot (a - g) 0 0 (idx b) z u
  have t : Paid h good (fun a => D (idx b) (f a)) :=
    .transverse b (fun l => (l.flux_cd 1 (idx b) 0).sub (l.pot_cd 0 0 (idx b)))
      (fun {_} hr {_} hη => h.flux_gap hr hη b)
  refine t.congr fun {a z u} l => ?_
  have key {s : Field} (hs : ContDiffAt ℝ ∞ (Function.uncurry s) (z, u)) :
      DifferentiableAt ℝ (s z) u :=
    (hs.differentiableAt dnz).comp u ((differentiableAt_const z).prodMk differentiableAt_id)
  exact pd_fun_sub (key (l.flux_cd 1 (idx b) 0)) (key (l.pot_cd 0 0 (idx b)))

variable [CurvatureAPI]

lemma good_curl (i j k l : Ix) :
    Paid h good (fun a z u => raised a i j k l z u -
      (D k (flux g a i j l) z u - D l (flux g a i j k) z u)) :=
  .point fun hw => h.curl hw i j k l

lemma cheap_cut (i : Ix) (b : IxS) :
    Paid h cheap (fun a => cut a i (idx b)) :=
  .sum fun c =>
    ((h.good_curl i (idx c) (idx b) (idx c)).cheaper.add
      ((h.cheap_flux b i (idx c) (idx c)).sub (h.cheap_flux c i (idx c) (idx b)))).congr
        fun _ => sub_add_cancel ..

lemma cheap_one (i : Ix) : Paid h cheap (fun a => cut a 1 i) := by
  cases i using cases4 with
  | zero => exact Paid.zero.congr fun l => l.mixed.symm
  | one => exact (Paid.sum fun b => h.cheap_cut (idx b) b).neg.half.congr fun l => l.sum_rule
  | screen b => exact h.cheap_cut 1 b

lemma good_Y (i : Ix) :
    Paid h good (fun a z u => D i (Y g a) z u - cut a 1 i z u -
      ∑ b : IxS, D (idx b) (flux g a 1 (idx b) i) z u) :=
  (Paid.sum fun b : IxS => h.good_curl 1 (idx b) i (idx b)).neg.congr fun l => by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, l.D_Y, cut]
    abel

lemma cheap_Y (i : Ix) : Paid h cheap (fun a => D i (Y g a)) :=
  (((h.good_Y i).cheaper.add (.sum fun b => h.cheap_flux b 1 (idx b) i)).add
    (h.cheap_one i)).congr fun _ => by
      rw [sub_add_cancel, sub_add_cancel]

lemma good_frozen :
    Paid h good (fun a z u => D 0 (Y g a) z u - lap g a z u) :=
  ((h.good_Y 0).add (.sum fun b => h.good_flux b)).congr fun l => by
    rw [l.mixed, sub_zero, Finset.sum_sub_distrib, sub_add_sub_cancel, lap]

lemma good_lap :
    Paid h good (fun a z u => prime a (Y g a) z u - lap g a z u) := by
  have t : Paid h good (fun a => turn a (Y g a)) := .point fun hw => h.Y_turn hw
  exact ((h.good_frozen.add (.sum fun i => (h.cheap_Y i).spin_gain i)).add t).congr fun l => by
    rw [transport (l.Y_cd.differentiableAt dnz)]
    abel

end Full

end

/-! ## Reconstruction -/

section
variable [UIdx]

def fine (f : X → ℝ) :=
  disk.Q (fun η => ρ η * f (embed (radius 1 • η)))

def coarse (b c : IxS) (f : Plane → ℝ) :=
  (radius 0 ^ 2)⁻¹ * disk.Q (fun η => low c b η * f (radius 0 • η))

lemma fine_gap (f : X → ℝ) :
    disk.Q (fun η => ρ η * (f (embed (radius 1 • η)) - f 0)) = fine f - f 0 := by
  simp only [mul_sub, disk.sub, fine]
  rw [disk.mul', mass, one_mul]

lemma radial {z : State} {a : G} (hn : 0 < N)
    (hc : ∀ t ∈ scales.set, ∀ η ∈ disk.set,
      ContDiffAt ℝ ∞ (a - g) (look z (radius t • η))) (b c : IxS) :
    fine (H g a b c z) + bandpass cost radius b c (lap g a z) = coarse b c (phi (a - g) z) := by
  have hr := reconstruct (fun t _ => radius_deriv t) (by rw [radius_zero]; positivity)
    (fun t ht η hη => phi_cd (hc t ht η hη)) c b
  refine Eq.trans (congrArg₂ (· + ·) ?_ ?_) hr
  · exact disk.congr fun η hη => congrArg _ (phi_hess (hc 1 band_one η hη) b c).symm
  · exact congrArg (cost * ·) (scales.congr fun t ht => disk.congr fun η hη =>
      congrArg _ (Finset.sum_congr rfl fun i _ => (phi_hess (hc t ht η hη) i i).symm))

end

namespace Full

variable (h : Full U g a o z P)
include h

lemma fine_error (b c : IxS) :
    Tone P linear (fun n => fine (H g a b c (z n)) - H g a b c (z n) 0) := by
  simp only [← fine_gap]
  refine disk.paint fun η hη => (ρ_stamp.tone hη).mulL ?_
  have hs : ‖radius 1 • η‖ ≲ₛ N⁻¹ ^ 3 := by vgrow [disk_bound hη, radius_one]
  exact h.D_gap hs (idx c) 0 0 (idx b)

lemma coarse_tone (b c : IxS) :
    Tone P linear (fun n => coarse b c (phi (a - g) (z n))) := by
  have hn : (radius 0 ^ 2)⁻¹ ≲ₛ (R ^ 2)⁻¹ := by simp only [radius_zero]; ugrow []
  exact ((Paint.real hn).mul (disk.paint fun η hη =>
    ((low_stamp c b).tone hη).mulL (h.phi_paint (allowed (radius_size ev_band_zero) hη)))).small
      (by ugrow [Freq.large, Freq.huge.pos])

lemma lap_reconstruction (b c : IxS) :
    Tone P linear (fun n => H g a b c (z n) 0 + bandpass cost radius b c (lap g a (z n))) := by
  refine ((h.coarse_tone b c).sub (h.fine_error b c)).congr fun n => ?_
  have hc : Ev (∀ t ∈ scales.set, ∀ η ∈ disk.set,
      ContDiffAt ℝ ∞ (a - g) (look (z n) (radius t • η))) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun ht => ev_forall.mpr fun _ => ev_imp.mpr fun hη =>
      h.cd (h.spots (allowed (radius_size ht) hη) n)
  filter_upwards [hc, Freq.huge.pos] with _ hc hn
  rw [← radial hn hc]
  abel

variable [CurvatureAPI]

lemma bandpass_error (b c : IxS) :
    Tone P weak (fun n => bandpass cost radius b c (prime a (Y g a) (z n)) -
      bandpass cost radius b c (lap g a (z n))) := by
  simp only [bandpass, ← mul_sub, ← scales.sub, ← disk.sub]
  exact cost_color.mulL (scales.paint fun _ ht =>
    h.good_lap.test (radius_size ht) (radius_ne _) (wave_stamp c b))

/-- The centered Hessian, plus the screened part of the shear derivative,
is weak. -/
lemma Y_reconstruction (b c : IxS) :
    Tone P weak (fun n => H g a b c (z n) 0 + bandpass cost radius b c (prime a (Y g a) (z n))) :=
  (Paint.add (h.lap_reconstruction b c).relax (h.bandpass_error b c)).congr fun _ =>
    .of_forall (by intro; abel)

/-! ## The corrected force -/

lemma tidal_error (b c : IxS) :
    Tone P weak (fun n =>
      tidal a (z n) b c - D 0 (chi g a b c) (z n) 0 + H g a b c (z n) 0) := by
  refine (h.W_error .zero 0 (idx b) 0 (idx c)).congr fun n => ?_
  filter_upwards [h.metric (h.site n).point, (h.site n).valid, h.valid_ready .zero n] with _ ha hv l
  rw [l.both, W, map_zero, ← tidal_eq (ha.of_le dc2) hv, ← sub_add]
  rfl

lemma raw_error :
    Tone P weak (fun n => tidal a (z n) - raw' cost radius g a (z n)) := by
  refine .mat fun b c => ?_
  refine (((h.tidal_error b c).sub (h.Y_reconstruction b c)).sub
    (h.turn_tone .zero 0 (idx c) (idx b))).congr fun n => ?_
  filter_upwards [h.valid_ready .zero n] with _ r
  rw [map_zero] at r
  simp only [Matrix.sub_apply, raw', Matrix.of_apply, chi,
    transport ((r.pot_cd 0 (idx c) (idx b)).differentiableAt dnz),
    map_zero, Matrix.mulVec_zero, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  abel

lemma tf_tidal (n : Hy Ω) : Ev (tf (tidal a (z n)) = tidal a (z n)) := by
  have hs := h.site n
  filter_upwards [h.metric hs.point, hs.valid, h.vac hs.point] with _ ha hv hr
  refine tf_fixed (tidal_symm (ha.of_le dc2)) ?_
  rw [trace_tidal (ha.of_le dc2) hv, hr, bil, Matrix.zero_mulVec, dotProduct_zero]

public lemma force_tone :
    Tone P weak (fun n => force a (S g a) (z n)) := by
  unfold force
  refine .add ((h.raw_error.map tf).congr fun n => ?_) ?_
  · filter_upwards [h.tf_tidal n, h.shear (h.site n)] with _ ht hs
    rw [map_sub, ht, hs.2]
  · exact .mat fun b c => .sum fun k =>
      (h.shear_linear.entry b k).mulL (h.shear_linear.entry k c)

end Full

/-! ## Pointwise consequences -/

namespace Setup

def empty : Box where
  moment := Tap.diff default default
  mass := by simp only [Tap.diff_mass]; ugrow []
  prim f := ∀ i : Hy Ω, f i ≲ₛ 1
  one _ := by ugrow []
  bound hf := hf
  pair _ _ := by simp only [Tap.diff_act, sub_self]; ugrow []

variable (h : Setup U g a)
include h

lemma single_packet (hs : Site U a s) :
    ∃ o, Full U g a o (fun _ => s) empty := by
  refine h.signed (fun _ => hs) (fun _ _ => ?_) (fun _ => ?_) ?_
  · simp only [sub_self, norm_zero]; ugrow []
  · ugrow []
  intro w hw p i j
  simp only [one_mul]
  exact (Paint.real (h.bound [p] (by simp) i j (h.halo hs hw))).relax

public lemma field_bound : FieldBound U a := by
  intro s hs
  obtain ⟨o, hp⟩ := h.single_packet hs
  exact hp.field_tone.bound default

public lemma S_bound (hs : Site U a s) : ‖S g a s‖ ≲ₛ 1 := by
  obtain ⟨o, hp⟩ := h.single_packet hs
  exact hp.shear_linear.bound default

public lemma force_bound [CurvatureAPI] (hs : Site U a s) : ‖force a (S g a) s‖ ≲ₛ 1 := by
  obtain ⟨o, hp⟩ := h.single_packet hs
  exact hp.force_tone.bound default

public lemma S_smooth (hs : Site U a s) :
    Ev (ContDiffAt ℝ 1 (S g a) s ∧ (S g a s).IsSymm ∧ (S g a s).trace = 0 ∧
      (fderiv ℝ (S g a) s (spray a s)).trace = 0) :=
  (h.shear hs).mono fun e => ⟨e.1, tf_symm _, tf_trace _, by rw [e.2, tf_trace]⟩

public lemma S_cont (hs : Site U a s) : Ev (ContinuousAt (S g a) s) :=
  (h.shear hs).mono fun e => e.1.continuousAt

public lemma force_continuous (hs : Site U a s) : Ev (ContinuousAt (force a (S g a)) s) := by
  filter_upwards [h.metric hs.point, h.shear hs] with _ ha he
  exact force_cont ha he.1

public lemma defect_cont (hs : Site U a s) : Ev (ContinuousAt (fun z => field a z - field g z) s) := by
  filter_upwards [h.metric hs.point, h.base hs.point, hs.nz] with _ ha hg hn
  exact (field_cd ha hn).continuousAt.sub (field_cd hg hn).continuousAt

end Setup

end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.Kernel
