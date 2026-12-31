module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Response.RealForge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseActionFGTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.WaveWBaseActionMap
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryFace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.RealFactor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.FG.WaveWBaseActionEstimate
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Covariance

/-!
# Real secular solver

Final part of the construction for `RealTheory` (ADS Chapter Q).
The free and affine-periodic solution operators and the reduction
of wall driving to interior forcing.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Response

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-!
# Projecting to the master solution

The master field takes the time-affine source format `Datum`
and produces a Weyl field. We use `ringOut`, projected to commute
with conjugation and inversion. It still fits the forcing, since
fitting is invariant under these symmetries.

The corresponding master metric is obtained by flux recovery.

-/

section

open Matrix Set Filter RSec
open Collar (z border radius)
open scoped ContDiff Matrix.Norms.Elementwise Real ComplexConjugate
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

open WCart

/-! ## Transporting blends -/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [AddCommGroup F] [Module ℂ F]

def Carries (L : (V 4 → E) → V 4 → F) : Prop :=
  ∀ ⦃p : Test⦄ ⦃f g h⦄, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → ContDiff ℝ ∞ h →
    Blend p f g h → Blend p (L f) (L g) (L h)

variable {L : (V 4 → E) → V 4 → F} {f g : V 4 → E}

lemma Carries.shift (r : Carries L) (hf : ContDiff ℝ ∞ f) (s) :
    L (f ∘ τ s) = L f ∘ τ s := by
  funext x
  simpa using! r (p := ⟨s,1,0⟩) hf hf (hf.comp (sm_τ s)) (fun _ => by simp) x

lemma Carries.period (r : Carries L) (hf : ContDiff ℝ ∞ f) {s}
    (h : ∀ x, f (τ s x) = f x) (x) : L f (τ s x) = L f x :=
  congrFun ((r.shift hf s).symm.trans (congrArg L (funext h))) x

lemma Carries.zero (r : Carries L) : L 0 = 0 := by
  have a : ContDiff ℝ ∞ (0 : V 4 → E) := contDiff_const
  funext x
  simpa using! r (p := ⟨0,0,0⟩) a a a .zero x

lemma Carries.add (r : Carries L) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    L (f+g) = L f + L g := by
  funext x
  simpa using! r (p := ⟨0,1,1⟩) hf hg (hf.add hg) (fun _ => by simp) x

lemma Carries.smul [IsScalarTower ℝ ℂ E]
    (r : Carries L) (hf : ContDiff ℝ ∞ f) (c : ℂ) :
    L (c • f) = c • L f := by
  funext x
  simpa using! r (p := ⟨0,c,0⟩) hf hf (hf.const_smul c) (fun _ => by simp) x

end

/-! ## Involutions on the datum -/

namespace Master

def top (u : Datum) : TDisk := fun x => (u x).1

noncomputable def flip (u : Datum) : Datum :=
  fun x => (cc (top u x), cc (bottom u x))

local notation "R" => Motion.inv

noncomputable def turn (u : Datum) : Datum :=
  fun x => ((R).matrix (top u) x, (R).matrix (bottom u) x)

variable {ι : Type} {n : ℕ} {p : Test} {u v w : Datum}

lemma flip_flip (u) : flip (flip u) = u :=
  funext fun _ => Prod.ext (cc_cc _) (cc_cc _)

lemma turn_turn (u) : turn (turn u) = u :=
  funext fun _ => Prod.ext (congrFun (Motion.matrix_involution (top u)) _)
    (congrFun (Motion.matrix_involution (bottom u)) _)

lemma turn_flip (u) : turn (flip u) = flip (turn u) :=
  funext fun _ => Prod.ext (congrFun ((R).matrix_cc (top u)) _)
    (congrFun ((R).matrix_cc (bottom u)) _)

lemma flip_good {U : ι → Datum} (a : Good n U) : Good n (fun i => flip (U i)) :=
  (Good.cc a.fst).prodMk (Good.cc a.snd)

lemma turn_good {U : ι → Datum} (a : Good n U) : Good n (fun i => turn (U i)) :=
  ((R).matrix_good a.fst).prodMk ((R).matrix_good a.snd)

lemma flip_sm (a : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (flip u) :=
  (flip_good (Good.one a 0)).sm ()

lemma turn_sm (a : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (turn u) :=
  (turn_good (Good.one a 0)).sm ()

lemma top_blend (r : Blend p u v w) : Blend p (top u) (top v) (top w) :=
  fun _ => congrArg Prod.fst (r _)

lemma flip_blend (r : Blend p u v w) : Blend p.cc (flip u) (flip v) (flip w) :=
  (top_blend r).cc.prod r.bottom.cc

lemma turn_blend (r : Blend p u v w) : Blend p (turn u) (turn v) (turn w) :=
  ((R).matrix_blend (top_blend r)).prod ((R).matrix_blend r.bottom)

lemma flip_pair (f g) : flip (pair f g) = pair (cc ∘ f) (cc ∘ g) := by
  funext x
  simp only [flip, top, bottom, pair, cc_add, cc_smul]
  simp [stamp]

lemma turn_pair (f g) : turn (pair f g) = pair ((R).matrix f) ((R).matrix g) := by
  funext x
  simp only [turn, top, bottom, pair, Motion.matrix, pullM_add, pullM_smul, stamp, Motion.inv_time]

/-! ## Class of good operators and projections -/

abbrev Bank := Datum → Field4

structure OK (B : Bank) : Prop where
  good {ι : Type} {n : ℕ} {U : ι → Datum} :
    Good (4*n+103) U → Good n (fun i => B (U i))
  blend : Carries B
  fits {f g} : Loop f → Loop g → Fits g (B (pair f g))

variable {B D : Bank}

noncomputable def flipped (B : Bank) : Bank :=
  fun u => star (B (flip u))

noncomputable def turned (B : Bank) : Bank :=
  fun u => (R).frame (B (turn u))

local notation "half" => (2:ℂ)⁻¹

noncomputable def mid (B D : Bank) : Bank :=
  fun u => half • B u + half • D u

section
variable [Hyp.API] [Collar.Theory] [FG.Theory] [FluxTheory]

lemma OK.mid (a : OK B) (b : OK D) : OK (mid B D) where
  good h := ((Good.const half).smul (a.good h)).add ((Good.const half).smul (b.good h))
  blend _ _ _ _ i j k r :=
    ((a.blend i j k r).smul_const half).add ((b.blend i j k r).smul_const half)
  fits i j := by
    simpa [← add_smul, show half + half = 1 by norm_num, Master.mid] using
      (a.fits i j).combine (b.fits i j) j.sm j.sm half half

lemma OK.flipped (a : OK B) : OK (flipped B) where
  good h := (a.good (flip_good h)).conj
  blend p _ _ _ i j k r := by
    have q := star_blend (a.blend (flip_sm i) (flip_sm j) (flip_sm k) (flip_blend r))
    rw [p.cc_cc] at q
    exact q
  fits {f g} i j := by
    have t := (a.fits (Conj.loop i) (Conj.loop j)).cc (cc_sm j.sm)
    rw [show cc ∘ cc ∘ g = g from funext fun _ => cc_cc _] at t
    rwa [Master.flipped, flip_pair]

lemma OK.turned [Hyp.RealAPI] [TT.Theory] (a : OK B) : OK (turned B) where
  good h := (R).frame_good (a.good (turn_good h))
  blend _ _ _ _ i j k r :=
    (R).frame_blend (a.blend (turn_sm i) (turn_sm j) (turn_sm k) (turn_blend r))
  fits i j := by
    have t := (a.fits (Motion.inv_loop i) (Motion.inv_loop j)).inv ((R).matrix_sm j.sm)
    rw [Motion.matrix_involution] at t
    rwa [Master.turned, turn_pair]

end

/-! ## The master operator -/

variable [ChimeTheory]

noncomputable def bright : Bank := mid ringOut (flipped ringOut)

noncomputable def master : Bank := mid bright (turned bright)

noncomputable def answer (u : Datum) := forge (bottom u) (master u)

lemma bright_flip (u) : bright (flip u) = star (bright u) := by
  simp [bright, mid, flipped, flip_flip, add_comm]

lemma master_flip (u) : master (flip u) = star (master u) := by
  simp [master, mid, turned, turn_flip, bright_flip, Conj.frame_eq]

lemma master_turn [Hyp.API] (u) : master (turn u) = (R).frame (master u) := by
  simp [master, mid, turned, turn_turn, Motion.frame_add, Motion.frame_smul,
    Motion.frame_involution, add_comm]

variable [Hyp.API] [Collar.Theory] [FG.Theory] [FluxTheory] [WAction.Theory]
  [TractorTheory] [Hyp.RealAPI] [TT.Theory] [HalfTheory]

lemma master_ok : OK master := by
  have a : OK ringOut := ⟨ringOut_good, fun _ _ _ _ => ringOut_blend, ringOut_fits⟩
  have b := a.mid a.flipped
  exact b.mid b.turned

lemma ready (a : ContDiff ℝ ∞ u) : Ready (bottom u) (master u) :=
  ⟨a.snd, (master_ok.good (n := 0) (Good.one a _)).sm ()⟩

lemma answer_good {U : ι → Datum} (a : Good (4*n+103) U) :
    Good n (fun i => answer (U i)) :=
  forge_good (a.snd.of_le (by omega)) (master_ok.good a)

lemma answer_carries : Carries answer :=
  fun _ _ _ _ i j k r => (ready i).blend (ready j) (ready k) r.bottom
    (master_ok.blend i j k r)

lemma answer_flip (a : ContDiff ℝ ∞ u) : answer (flip u) = cc ∘ answer u := by
  rw [answer, master_flip]
  exact (ready a).cc_forge

lemma answer_turn (a : ContDiff ℝ ∞ u) : answer (turn u) = (R).matrix (answer u) := by
  rw [answer, master_turn]
  exact (ready a).motion_forge _

lemma answer_rest {f g} (a : Loop f) (b : Loop g) : Rest (answer (pair f g)) :=
  (master_ok.fits a b).rest b.toForce

lemma answer_solves {f g} (a : Loop f) (b : Loop g) {x} (hx : x ∈ tube) :
    L (answer (pair f g)) x = (z x)^4 • g x :=
  ((master_ok.fits a b).field b.toForce hx).1

end Master
end

/-!
# Free response

The free solver is direct flux recovery. We also give the converse
form needed for secular slopes: in zero source the recovery on any
fitting periodic frame field equals the free response at the same
data transported to the cylinder.
-/

section

open Matrix Set Filter RSec
open Collar (z border radius)
open scoped ContDiff Matrix.Norms.Elementwise Real ComplexConjugate
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

open WCart

namespace FreeOp

noncomputable def field (w : TWeyl) := coat (asDisk w)

noncomputable def socket (w) := pin 0 (field w)

noncomputable def free (w) := forge 0 (field w)

variable {w v : TWeyl}

lemma field_add (w v) : field (w+v) = field w + field v :=
  coat_add (asDisk w) (asDisk v)

lemma field_zero : field 0 = 0 :=
  add_right_inj (field 0) |>.mp (by rw [← field_add, add_zero, add_zero])

lemma field_smul (c : ℂ) (w) : field (c • w) = c • field w :=
  coat_smul c (asDisk w)

lemma field_star (w) : field (star w) = star (field w) :=
  coat_map starW (asDisk w)

lemma field_shift (s w) : field (w ∘ ESU.shift s) = field w ∘ τ s := by
  have e : asDisk (w ∘ ESU.shift s) = asDisk w ∘ τ s :=
    funext fun x => congrArg w (unstereo_τ s x).symm
  rw [field, e]
  exact coat_shift ..

variable [Hyp.RealAPI]

lemma field_eq (w) : EqOn (field w) (asDisk w) tube := coat_eq _

lemma four_eq (w) {x} (hx : x ∈ tube) :
    four w x = WCart.disk x (field w x) :=
  congrArg (WCart.disk x) (field_eq w hx).symm

lemma field_congr (h : EqOn w v ESU.half) : field w = field v :=
  coat_congr fun _ hx => h ((unstereo_mem _).mpr hx)

lemma field_period (a : Free w) : field w ∘ τ (2*π) = field w :=
  (field_shift ..).symm.trans (field_congr (fun _ => a.per _))

lemma free_congr (h : EqOn w v ESU.half) : free w = free v :=
  congrArg (forge 0) (field_congr h)

section
variable [Hyp.API] [Collar.Theory] [FG.Theory]

lemma free_zero : free 0 = 0 := by
  have t : Ready 0 0 := ⟨contDiff_const,contDiff_const⟩
  rw [free, field_zero]
  simpa using (t.combine (c := 0) (d := 0) t t (by simp [EqOn]) (by simp [EqOn])).2

end

variable [HalfTheory]

lemma field_sm (a : Free w) : ContDiff ℝ ∞ (field w) :=
  coat_sm fun _ hx => TT.cmAt_unstereo.mp (a.smooth _ ((unstereo_mem _).mpr hx))

lemma ready (a : Free w) : Ready 0 (field w) := ⟨contDiff_const,field_sm a⟩

variable [Hyp.API] [Collar.Theory] [FG.Theory]

lemma free_add (a : Free w) (b : Free v) : free (w+v) = free w + free v := by
  rw [free, field_add]
  have t : Ready 0 (field w + field v) := ⟨contDiff_const,(field_sm a).add (field_sm b)⟩
  simpa [free] using ((ready a).combine (c := 1) (d := 1) (ready b) t (by simp [EqOn]) (by simp [EqOn])).2

lemma scale (a : Free w) (c : ℂ) :
    socket (c • w) = c • socket w ∧ free (c • w) = c • free w := by
  have t : Ready 0 (c • field w) := ⟨contDiff_const,(field_sm a).const_smul c⟩
  simpa [socket, free, field_smul] using
    (ready a).combine (c := c) (d := 0) (ready a) t (by simp [EqOn]) (by simp [EqOn])

lemma free_star (a : Free w) : free (star w) = star (free w) := by
  have k := (ready a).cc_forge
  rw [show cc ∘ (0 : TDisk) = 0 from funext fun _ => map_zero ccL] at k
  rw [free, field_star, k]
  exact funext fun _ => cc_star (forge_symm ..)

variable [FluxTheory]

lemma free_shift (a : Free w) (s) : free (w ∘ ESU.shift s) = shiftT s (free w) := by
  rw [free, field_shift]
  exact (ready a).shift_forge s

lemma free_short (a : Free w) : Short (free w) where
  per := (free_shift a _).symm.trans (free_congr (fun _ => a.per _))
  far _ hx := forge_far _ _ (far_z hx)

lemma socket_short (a : Free w) : Short (socket w) where
  per := by
    have t := (ready a).period_pin
    rw [field_period a] at t
    exact t.symm
  far _ hx := pin_far _ _ (far_z hx)

lemma free_rotate {O : Mat 3 3} (a : Free w) (b : Free v) (hO : Oᵀ * O = 1)
    (h : ∀ x ∈ tube, four v x =
      WCart.pull ((border O).map Complex.ofReal) (four w (border O *ᵥ x))) :
    free v = rotate O (free w) := by
  let m : Motion := ⟨0,O,hO⟩
  have e : EqOn (field v) (m.frame (field w)) tube := by
    intro x hx
    have t := h x hx
    rw [← show m.go x = border O *ᵥ x from transform_zero ..,
      four_eq _ hx, four_eq _ ((m.mem x).mpr hx)] at t
    rw [← frameR_disk x (field v x), ← frameR_disk x (m.frame _ x), m.frame_disk, t]
    rfl
  rw [free, ((ready b).congr ((ready a).motion m)
      (fun x _ => congrFun m.matrix_zero.symm x) e).2, (ready a).motion_forge]
  exact congrFun (Motion.matrix_zero_time O hO) _

omit [FluxTheory] in
private lemma scaled_good (n : ℕ) :
    Good n (fun i : Sample.Weyl (n+100) => i.r⁻¹ • socket i.x) ∧
    Good n (fun i : Sample.Weyl (n+100) => i.r⁻¹ • free i.x) := by
  have h : Good n (fun i : Sample.Weyl (n+100) => field (i.r⁻¹ • i.x)) :=
    (Sample.weyl_good (n+100)).of_le (by omega)
  have e (i : Sample.Weyl (n+100)) :
      socket (i.r⁻¹ • i.x) = i.r⁻¹ • socket i.x ∧ free (i.r⁻¹ • i.x) = i.r⁻¹ • free i.x := by
    simpa only [Complex.coe_smul] using scale i.ok ((i.r⁻¹:ℝ):ℂ)
  constructor
  · rw [← show (fun i => _) = _ from funext fun i => (e i).1]
    exact pin_good (Good.const 0) h
  · rw [← show (fun i => _) = _ from funext fun i => (e i).2]
    exact forge_good (Good.const 0) h

lemma free_bound (n : ℕ) : ∃ C > 0, ∀ w, Free w → ∀ x,
    jnorm n (free w) x ≤ C * eSup (n+100) w ESU.half :=
  Sample.bound (out := free) (scaled_good n).2
    (fun _ => frSup_nonneg) (fun _ => free_short)

lemma socket_bound (n : ℕ) : ∃ C > 0, ∀ w, Free w → ∀ x,
    jnorm n (socket w) x ≤ C * eSup (n+100) w ESU.half :=
  Sample.bound (out := socket) (scaled_good n).1
    (fun _ => frSup_nonneg) (fun _ => socket_short)

variable [WAction.Theory] [TT.Theory]

lemma fits (a : Free w) : Fits 0 (field w) :=
  fits_zero a.toWeakFree.disk (field_sm a) (field_eq _)

lemma primitive (a : Free w) : Primitive w (socket w) := by
  have h := (fits a).sealed contDiff_const
  refine ⟨pin_sm contDiff_const (field_sm a), h.anti, (socket_short a).per, ?_, ?_, ?_⟩
  · intro x hx
    refine (h.exterior hx).trans ?_
    rw [stream, lower_zero, flux, field_eq _ hx]
    rfl
  · intro x hx
    exact h.vanishes (rad_eq_one.mpr (FG.z_eq_zero.mp hx))
  · intro x hx hi
    exact h.radial hx ((show (4:ℝ)/5 < 9/10 by norm_num).trans (hi.trans_eq (radius_tail x)))

lemma exact_free (a : Free w) : Exact (free w) :=
  ((fits a).rest Loop.zero.toForce).exact (fun x => congrFun (free_short a).per x)

lemma free_eq (a : Free w) (x) (hx : x ∈ tube) :
    L (free w) x = 0 ∧
    Ext.EE.Spot.linWeyl baseB (free w) x = z x • four w x := by
  obtain ⟨h,k⟩ := (fits a).field Loop.zero.toForce hx
  exact ⟨h.trans (smul_zero _), by rw [four_eq _ hx]; exact k⟩

lemma of_fits {u : Field4} (h : Fits 0 u) (p : ∀ x, u (τ (2*π) x) = u x) :
    Free (u ∘ ESU.stereo) ∧ free (u ∘ ESU.stereo) = forge 0 u := by
  have a : Free (u ∘ ESU.stereo) := by
    refine ⟨h.diskFree.esu, fun x _ => ?_⟩
    rw [Function.comp_apply, σ_shift, p]
    rfl
  refine ⟨a, ((ready a).congr ⟨contDiff_const, h.sm⟩ (fun _ _ => rfl) ?_).2⟩
  exact fun _ hx => (field_eq _ hx).trans (congrArg u (TT.stereo_inv _))

end FreeOp
end

/-!
# Secular solve

Apply the master solver to the datum `((t-s)F,F)` (with parameter
`s`). This solves for the source `F`. The difference between
`s=0` and `s=t` is `t/(2π)` times the master answer for the datum
`(2π F,0)`, giving the desired secular representation. This keeps
track of shift equivariance easily at fixed `t`, also for the
tensor's radial jets.

The second datum gives a fitting periodic frame field for zero
source, so the slope equals the result of applying the free solver.

-/

section

open Matrix Set Filter RSec
open Collar (z border radius)
open scoped ContDiff Matrix.Norms.Elementwise Real ComplexConjugate
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

open Master WCart

lemma Rest.splice (k : ℝ → TDisk) (a : ∀ t, Rest (k t))
    (b : ContDiff ℝ ∞ (fun x => k (x 0) x)) :
    Rest (fun x => k (x 0) x) where
  sm := b
  symm x := (a (x 0)).symm x
  radial x := (a (x 0)).radial x
  jets t y hy :=
    have h := (a t).jets t y hy
    ⟨⟨h.1.lower, h.1.rad⟩, h.2⟩

namespace Sec

local notation "T" => (2*π : ℝ)

noncomputable def bias (s : ℝ) (f : TDisk) :=
  pair ((-s:ℂ) • f) f

noncomputable def span (f : TDisk) :=
  pair ((T:ℂ) • f) 0

lemma span_apply (f x) : span f x = ((T:ℂ) • f x, 0) := by simp [span, pair]

lemma bias_apply (s f x) : bias s f x = ((stamp x - s) • f x, f x) := by
  rw [bias, pair, sub_eq_neg_add, add_smul]
  rfl

variable {f g h : TDisk} {p : Test} {ι : Type} {n : ℕ}

lemma span_blend (r : Blend p f g h) : Blend p (span f) (span g) (span h) := by
  intro x
  rw [span_apply, span_apply, span_apply, r x, smul_add,
    smul_comm _ p.c, smul_comm _ p.d]
  ext : 1
  · rfl
  · simp

lemma bias_blend (r : Blend p f g h) (t : ℝ) :
    Blend p (bias (t+p.s) f) (bias t g) (bias t h) := by
  intro x
  rw [bias_apply, bias_apply, bias_apply, r x, smul_add, smul_comm _ p.c, smul_comm _ p.d,
    stamp_τ, Complex.ofReal_add, add_sub_add_right_eq_sub]
  rfl

lemma bias_affine (s f) :
    bias 0 f = bias s f + ((s/T:ℝ):ℂ) • span f := by
  have e : ((s/T:ℝ):ℂ) * T = s := by
    rw [← Complex.ofReal_mul, div_mul_cancel₀ _ (by positivity : T ≠ 0)]
  funext x
  rw [Pi.add_apply, Pi.smul_apply, span_apply, bias_apply, bias_apply]
  apply Prod.ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_smul, e, ← add_smul, sub_add_cancel,
      Complex.ofReal_zero, sub_zero]
  · simp

lemma span_good {f : ι → TDisk} (a : Good n f) : Good n (fun i => span (f i)) :=
  pair_good ((Good.const (T:ℂ)).smul a) (Good.const 0)

lemma bias_good {f : ι → TDisk} (a : Good n f) (s) :
    Good n (fun i => bias s (f i)) :=
  pair_good ((Good.const (-s:ℂ)).smul a) a

lemma span_sm (a : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (span f) :=
  (span_good (Good.one a 0)).sm ()

lemma bias_sm (a : ContDiff ℝ ∞ f) (s) : ContDiff ℝ ∞ (bias s f) :=
  (bias_good (Good.one a 0) s).sm ()

lemma bias_cc (s f) : bias s (cc ∘ f) = Master.flip (bias s f) := by
  rw [bias, bias, flip_pair]
  congr 1
  funext x
  simp only [Pi.smul_apply, Function.comp_apply, cc_smul]
  simp

lemma span_cc (f) : span (cc ∘ f) = Master.flip (span f) := by
  rw [span, span, flip_pair, show cc ∘ (0 : TDisk) = 0 from funext fun _ => map_zero ccL]
  congr 1
  funext x
  simp only [Pi.smul_apply, Function.comp_apply, cc_smul]
  rw [Complex.star_def, Complex.conj_ofReal]

local notation "inv" => Motion.inv

lemma bias_inv (s f) : bias s ((inv).matrix f) = turn (bias s f) := by
  rw [bias, bias, turn_pair]
  congr 1
  exact funext fun _ => (pullM_smul ..).symm

lemma span_inv (f) : span ((inv).matrix f) = turn (span f) := by
  rw [span, span, turn_pair, Motion.matrix_zero]
  congr 1
  exact funext fun _ => (pullM_smul ..).symm

/-! ## Operators on loops -/

variable [ChimeTheory]

noncomputable def main (f : TDisk) : TDisk := fun x => answer (bias (x 0) f) x
noncomputable def jump (f) := answer (span f)
noncomputable def tune (f : TDisk) : TWeyl := master (span f) ∘ ESU.stereo

lemma main_symm (f x) : (main f x).IsSymm := forge_symm ..

lemma jump_symm (f x) : (jump f x).IsSymm := forge_symm ..

lemma main_far [Hyp.RealAPI] (f) {x} (h : 3 < rad (sp x)) : main f x = 0 :=
  forge_far _ _ (far_z h)

lemma jump_far [Hyp.RealAPI] (f) {x} (h : 3 < rad (sp x)) : jump f x = 0 :=
  forge_far _ _ (far_z h)

section
variable [Hyp.API] [Collar.Theory] [FG.Theory] [FluxTheory] [WAction.Theory]
  [TractorTheory] [Hyp.RealAPI] [TT.Theory] [HalfTheory]

lemma jump_carries : Carries jump :=
  fun _ _ _ _ i j k r => answer_carries (span_sm i) (span_sm j) (span_sm k) (span_blend r)

lemma main_carries : Carries main :=
  fun _ _ _ _ i j k r x =>
    answer_carries (bias_sm i _) (bias_sm j _) (bias_sm k _) (bias_blend r (x 0)) x

lemma master_span_carries : Carries (fun f => master (span f)) :=
  fun _ _ _ _ i j k r => master_ok.blend (span_sm i) (span_sm j) (span_sm k) (span_blend r)

lemma tune_smul (a : ContDiff ℝ ∞ f) (c : ℂ) : tune (c • f) = c • tune f :=
  congrArg (· ∘ ESU.stereo) (master_span_carries.smul a c)

lemma jump_cc (a : ContDiff ℝ ∞ f) : jump (cc ∘ f) = cc ∘ jump f := by
  rw [jump, span_cc]
  exact answer_flip (span_sm a)

lemma main_cc (a : ContDiff ℝ ∞ f) : main (cc ∘ f) = cc ∘ main f := by
  funext x
  rw [Function.comp_apply, main, main, bias_cc, answer_flip (bias_sm a _), Function.comp_apply]

lemma jump_inv (a : ContDiff ℝ ∞ f) :
    jump ((inv).matrix f) = (inv).matrix (jump f) := by
  rw [jump, span_inv]
  exact answer_turn (span_sm a)

lemma main_inv (a : ContDiff ℝ ∞ f) :
    main ((inv).matrix f) = (inv).matrix (main f) := by
  funext x
  rw [main, bias_inv, answer_turn (bias_sm a _), Motion.matrix, Motion.matrix, main,
    Motion.inv_time]

lemma affine_eq (a : ContDiff ℝ ∞ f) :
    affine (main f) (jump f) = answer (bias 0 f) := by
  funext x
  have k : ContDiff ℝ ∞ (((x 0 / T:ℝ):ℂ) • span f) := (span_sm a).const_smul ((x 0 / T:ℝ):ℂ)
  rw [bias_affine (x 0), answer_carries.add (bias_sm a _) k,
    answer_carries.smul (span_sm a), Pi.add_apply, Pi.smul_apply, Complex.coe_smul]
  rfl

lemma jump_good {f : ι → TDisk} (a : Good (4*n+103) f) :
    Good n (fun i => jump (f i)) :=
  answer_good (span_good a)

lemma tune_nice {f : ι → TDisk} (a : Good (4*n+103) f) :
    Nice ESU n (fun i => tune (f i)) ESU.half :=
  stereo_jets ((master_ok.good (span_good a)).mono (subset_univ _))

lemma main_good {f : ι → TDisk} (a : Good (4*n+103) f) :
    Good n (fun i => main (f i)) := by
  have t : ContDiff ℝ ∞ (fun x : V 4 => x 0 / T) := (contDiff_apply ..).div_const _
  have e (i x) : main (f i) x = answer (bias 0 (f i)) x - (x 0 / T) • jump (f i) x :=
    eq_sub_of_add_eq (congrFun (affine_eq (a.sm i)) x)
  rw [show (fun i => main (f i)) = _ from funext fun i => funext (e i)]
  exact (answer_good (bias_good a 0)).sub ((Good.fixed t).smul (jump_good a))

lemma main_sm (a : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (main f) :=
  (main_good (n := 0) (Good.one a _)).sm ()

lemma tune_free (a : Loop f) :
    Free (tune f) ∧ FreeOp.free (tune f) = jump f :=
  FreeOp.of_fits (master_ok.fits (a.smul (T:ℂ)) Loop.zero)
    (master_span_carries.period a.sm a.per)

lemma main_L (a : Loop f) (x) (hx : x ∈ tube) :
    L (affine (main f) (jump f)) x = (z x)^4 • f x := by
  rw [affine_eq a.sm]
  exact answer_solves (a.smul _) a hx

lemma main_rest (a : Loop f) : Rest (main f) :=
  Rest.splice (fun t => answer (bias t f)) (fun _ => answer_rest (a.smul _) a) (main_sm a.sm)

lemma main_short (a : Loop f) : Short (main f) :=
  ⟨funext (main_carries.period a.sm a.per), fun _ => main_far _⟩

lemma jump_short (a : Loop f) : Short (jump f) :=
  ⟨funext (jump_carries.period a.sm a.per), fun _ => jump_far _⟩

/-! ## Estimate templates -/

section
variable {P : ι → Prop} {cost : ι → ℝ} {input : ι → TDisk}

lemma tune_bound (start : ∀ i, P i → Loop (input i))
    (good : Good (4*n+103) (fun i : Sample P cost => i.r⁻¹ • input i.x))
    (nn : ∀ i, 0 ≤ cost i) :
    ∃ C > 0, ∀ i, P i → eSup n (tune (input i)) ESU.half ≤ C * cost i := by
  refine Sample.bound_eSup (out := fun i => tune (input i)) ?_ nn
    (fun i h => (tune_free (start i h)).1)
  have e (i : Sample P cost) : tune (i.r⁻¹ • input i.x) = i.r⁻¹ • tune (input i.x) := by
    simpa only [Complex.coe_smul] using tune_smul (start i.x i.ok).sm ((i.r⁻¹:ℝ):ℂ)
  rw [← show _ = (fun i : Sample P cost => i.r⁻¹ • tune (input i.x)) from funext e]
  exact tune_nice good

lemma metric_bounds (start : ∀ i, P i → Loop (input i))
    (good : Good (4*n+103) (fun i : Sample P cost => i.r⁻¹ • input i.x)) :
    Good n (fun i : Sample P cost => i.r⁻¹ • main (input i.x)) ∧
    Good n (fun i : Sample P cost => i.r⁻¹ • jump (input i.x)) := by
  have e {K : TDisk → TDisk} (h : Carries K) (i : Sample P cost) :
      K (i.r⁻¹ • input i.x) = i.r⁻¹ • K (input i.x) := by
    simpa only [Complex.coe_smul] using h.smul (start i.x i.ok).sm ((i.r⁻¹:ℝ):ℂ)
  rw [← funext (e main_carries), ← funext (e jump_carries)]
  exact ⟨main_good good, jump_good good⟩

end
end

omit [ChimeTheory] in
lemma bound_two {P : ι → Prop} {cost : ι → ℝ} {k l : ι → TDisk}
    (nn : ∀ i, 0 ≤ cost i)
    (a : ∀ i, P i → Short (k i)) (b : ∀ i, P i → Short (l i))
    (good : Good n (fun i : Sample P cost => i.r⁻¹ • k i.x) ∧
      Good n (fun i : Sample P cost => i.r⁻¹ • l i.x)) :
    ∃ C > 0, ∀ i, P i → ∀ x,
      jnorm n (k i) x ≤ C * cost i ∧ jnorm n (l i) x ≤ C * cost i := by
  obtain ⟨C,pos,h⟩ := Sample.bound good.1 nn a
  obtain ⟨D,-,t⟩ := Sample.bound good.2 nn b
  exact ⟨max C D, pos.trans_le (le_max_left ..), fun i hi x =>
    ⟨(h i hi x).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (nn i)),
     (t i hi x).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (nn i))⟩⟩

/-! ## Solver on tube inputs -/

noncomputable def sec (f) := (main (coat f), jump (coat f))

lemma sec_congr [Hyp.RealAPI] (e : EqOn f g tube) : sec f = sec g := by
  unfold sec
  rw [coat_congr e]

omit [ChimeTheory] in
lemma coat_zero : coat (0 : TDisk) = 0 := by
  simpa using coat_smul 0 (0 : TDisk)

omit [ChimeTheory] in
lemma coat_star [Hyp.RealAPI] (h : TCompatible f) :
    coat (star f) = cc ∘ coat f := by
  have e : EqOn (star f) (ccL ∘ f) tube := fun _ hx => (cc_star (h.symm _ hx)).symm
  rw [coat_congr e, coat_map]
  rfl

lemma cc_main_eq_star (f) : cc ∘ main f = star (main f) :=
  funext fun _ => cc_star (main_symm ..)

lemma cc_jump_eq_star (f) : cc ∘ jump f = star (jump f) :=
  funext fun _ => cc_star (jump_symm ..)

omit [ChimeTheory] in
lemma sec_good [Hyp.RealAPI] [HalfTheory] (n : ℕ) : Good (4*n+103)
    (fun i : Sample.Force (4*n+1000) => i.r⁻¹ • coat i.x) := by
  have e (i : Sample.Force (4*n+1000)) :
      coat (i.r⁻¹ • i.x) = i.r⁻¹ • coat i.x := by
    simpa only [Complex.coe_smul] using coat_smul ((i.r⁻¹:ℝ):ℂ) i.x
  rw [← funext e]
  exact (Sample.force_good (4*n+1000)).of_le (by omega)

variable [Hyp.API] [Collar.Theory] [FG.Theory] [FluxTheory] [WAction.Theory]
  [TractorTheory] [Hyp.RealAPI] [TT.Theory] [HalfTheory]

lemma sec_exact (a : TCompatible f) : Exact (sec f).1 := by
  have t := coat_loop a
  exact (main_rest t).exact (main_carries.period t.sm t.per)

lemma sec_L (a : TCompatible f) {x} (hx : x ∈ tube) :
    L (affine (sec f).1 (sec f).2) x = (z x)^4 • f x := by
  have e := main_L (coat_loop a) x hx
  rw [coat_eq f hx] at e
  exact e

lemma sec_zero : sec 0 = 0 := by
  rw [sec, coat_zero, main_carries.zero, jump_carries.zero]
  rfl

lemma sec_add (a : TCompatible f) (b : TCompatible g) : sec (f+g) = sec f + sec g := by
  have i := (coat_loop a).sm
  have j := (coat_loop b).sm
  rw [sec, coat_add, main_carries.add i j, jump_carries.add i j]
  rfl

lemma sec_smul (a : TCompatible f) (c : ℂ) : sec (c • f) = c • sec f := by
  have i := (coat_loop a).sm
  rw [sec, coat_smul, main_carries.smul i, jump_carries.smul i]
  rfl

lemma sec_star (a : TCompatible f) : sec (star f) = star (sec f) := by
  have i := (coat_loop a).sm
  rw [sec, coat_star a, main_cc i, jump_cc i, cc_main_eq_star, cc_jump_eq_star]
  rfl

lemma sec_shift (a : TCompatible f) (s) :
    sec (f ∘ τ s) = ((sec f).1 ∘ τ s, (sec f).2 ∘ τ s) := by
  have i := (coat_loop a).sm
  rw [sec, coat_shift, main_carries.shift i, jump_carries.shift i]
  rfl

lemma sec_inv (a : TCompatible f) :
    sec (invert f) = (invert (sec f).1, invert (sec f).2) := by
  have i := (coat_loop a).sm
  rw [← Motion.inv_matrix, sec, Motion.coat_matrix, main_inv i, jump_inv i]
  rfl

lemma sec_bound (n : ℕ) : ∃ C > 0, ∀ f, TCompatible f → ∀ x,
    jnorm n (sec f).1 x ≤ C * TNorm (4*n+1000) f ∧
    jnorm n (sec f).2 x ≤ C * TNorm (4*n+1000) f :=
  bound_two (k := fun f => main (coat f)) (l := fun f => jump (coat f))
    (TNorm_nonneg _) (fun _ a => main_short (coat_loop a)) (fun _ a => jump_short (coat_loop a))
    (metric_bounds (input := coat) (fun _ => coat_loop) (sec_good n))

lemma sec_slope_bound :
    ∃ C : ℕ → ℝ, (∀ n, 0 < C n) ∧ ∀ f, TCompatible f →
      ∃ w, Free w ∧ FreeOp.free w = (sec f).2 ∧
        ∀ n, eSup n w ESU.half ≤ C n * TNorm (4*n+1000) f := by
  choose C pos b using fun n =>
    tune_bound (input := coat) (fun _ => coat_loop) (sec_good n) (TNorm_nonneg _)
  refine ⟨C,pos,fun f a => ?_⟩
  have h := tune_free (coat_loop a)
  exact ⟨_,h.1,h.2,fun n => b n f a⟩

end Sec
end

/-!
# Wall driving: tangential quadratic

Given wall drive `a`, we also prescribe its companion, the quadratic
Fefferman–Graham coefficient (`dTarget`). Here we prove this is a
tame operator of order two on the wall.

-/

section

open Matrix Set Filter RSec
open Collar (z border radius)
open scoped ContDiff Matrix.Norms.Elementwise Real ComplexConjugate
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

open FG Collar Cal Ext Ext.EE.Spot

namespace DriveOp

attribute [local irreducible] CdWithinAt

variable {ι : Type} {n : ℕ} {x : V 4} {w : V 3}

/-- Patching a wall drive. At unit radius this is the original field;
the patch computes tangent derivatives too. -/
noncomputable def chart (a : TWall) (t : ℝ) (v : V 3) :=
  pullM (turn v) (a (t + radius v - 1, sph.toSph v))

abbrev ground : V 3 → CM 3 := patch (FG.wall baseB) 0

noncomputable def quad (a : TWall) (t : ℝ) (v : V 3) :=
  dNegSch ground (chart a t) v

noncomputable def companion (a : TWall) : TWall :=
  fun y => quad a y.1 y.2.val

lemma radius_eq (v : V 3) : radius v = SmoothBranching.rad v := by
  change √|v ⬝ᵥ v| = _
  rw [abs_of_nonneg (by rw [← rad_sq]; positivity)]
  rfl

lemma toSph_val (h : w ≠ 0) : (sph.toSph w).val = unit w := by
  rw [unit, radius_eq]
  exact sph.incl_toSph h

lemma ground_eq (t : ℝ) : patch (FG.wall baseB) t = ground := by
  have e (t t' : ℝ) (v) : FG.wall baseB t v = FG.wall baseB t' v := by
    simp [FG.wall, gamma, pack, pt, baseB, base, g]
  funext v
  rw [ground, patch, patch]
  rw [e _ (0 + radius v - 1)]

section
variable [Collar.Theory]

lemma ground_metric (hw : w ⬝ᵥ w = 1) : IsMetricAt ground w :=
  side_base.toSymSide.metric_patch hw (side_base.wall_ne hw (radial3_base hw))

end

abbrev Fine {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (f : ι → V 4 → E) (s : Set (V 4)) :=
  Nice (flat 4) n f s

lemma fine_linear {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module ℂ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Module ℂ F] [IsScalarTower ℝ ℂ F]
    {s} {f : ι → V 4 → E} (h : Fine n f s) {L : V 4 → E → F}
    (hl : ∀ x, IsLinearMap ℂ (L x)) (hs : ∀ v, ∀ x ∈ s, SmoothNear (L · v) x) :
    Fine n (fun i x => L x (f i x)) s :=
  nice_linear h
    (fun x => (((hl x).mk' _).restrictScalars ℝ).isLinear)
    (fun v => JetBound.fixed nat_le_infty fun x hx =>
      (hs v x hx).mono fun _ => cmAt_flat_iff.mpr)

abbrev skin : Set (V 4) := {x | tail x ⬝ᵥ tail x = 1}

lemma skin_pt {t} (h : w ⬝ᵥ w = 1) : put t w ∈ skin := by simpa [skin]

lemma skin_ne (h : x ∈ skin) : tail x ≠ 0 := sph.incl_ne_zero (⟨_, h⟩ : S2)

lemma open_axis : IsOpen {x : V 4 | tail x ≠ 0} :=
  isOpen_ne_fun continuous_sp continuous_const

lemma cd_dir (h : tail x ≠ 0) :
    CdAt (flat 4) S2 ∞ (fun y => sph.toSph (tail y)) x :=
  (sph.cdAt_toSph h).comp x (cdAt_flat_iff.mpr (niceV_real.mp nice_tail).contDiffAt)

lemma fine_chart [Collar.Theory] {a : ι → TWall} (h : Nice cyl n a univ) :
    Fine n (fun i x => chart (a i) (x 0) (tail x)) skin := by
  have r : Fine n (fun i x =>
      a i (x 0 + radius (tail x) - 1, sph.toSph (tail x))) skin := by
    refine h.comp (fun x hx => ?_) (mapsTo_univ ..)
    filter_upwards [open_axis.mem_nhds (skin_ne hx)] with y hy
    have t := ((nice_proj 0).add ((nice_radius hy).comp (x := y) nice_tail)).sub (nice_const 1)
    exact CdAt.prodMk ((cdAt_iff_contDiffAt (flat 4) line).mpr (nice_real.mp t).contDiffAt) (cd_dir hy)
  refine fine_linear (L := fun x => pullM (turn (tail x))) r
    (fun x => (pullML _).isLinear) ?_
  intro v x hx
  have m : niceM (fun x => (turn (tail x)).map Complex.ofReal) x :=
    fun i j => nice_map (((nice_turn (skin_ne hx)).comp nice_tail) i j)
  exact niceM_real.mp ((m.transpose.mul (show niceM (fun _ => v) x from
    fun _ _ => nice_const _)).mul m)

abbrev lift {E : Type} (f : ℝ → V 3 → E) (x : V 4) := f (x 0) (tail x)

lemma nice_insert {t : ℝ} {v} : niceV (put t) v :=
  nice_put (nice_const _) nice_proj

lemma D_lift {f : ℝ → V 3 → ℂ} (h : nice (lift f) x) (i) :
    D i (f (x 0)) (tail x) = D i.succ (lift f) x := by
  have m : nice (lift f) (put (x 0) (tail x)) := by rwa [put_tail]
  rw [show f (x 0) = (fun v => lift f (put (x 0) v)) from funext fun _ => by simp [lift],
    D_comp m nice_insert, put_tail, Fin.sum_univ_succ]
  simp [put_succ, D_const, D_proj]

lemma fine_sliceD {f : ι → ℝ → V 3 → ℂ} {s} (h : Fine (n+1) (lift ∘ f) s) (j) :
    Fine n (lift ∘ fun i t => D j (f i t)) s := by
  refine (h.pd j.succ).congr fun i x hx => ?_
  have r : nice (lift (f i)) x :=
    nice_real.mpr ((JetBound.flat_iff.mp h).2.1 i x hx)
  exact r.eventually.mono fun _ m => D_lift m j

abbrev TR := CM 3 × (Fin 3 → CM 3) × (Fin 3 → Fin 3 → CM 3)
noncomputable def trijet (f : V 3 → CM 3) (w : V 3) : TR :=
  (f w, dm f w, ddm f w)

lemma fine_trijet {f : ι → ℝ → V 3 → CM 3} {s} (h : Fine (n+2) (lift ∘ f) s) :
    Fine n (fun i => lift fun t => trijet (f i t)) s := by
  have m (k l) : Fine (n+2) (lift ∘ fun i t w => f i t w k l) s := h.matrix_elem k l
  refine (h.of_le (Nat.le_add_right ..)).prodMk (JetBound.prodMk ?_ ?_)
  · exact JetBound.pi nat_le_infty fun j => JetBound.matrix nat_le_infty fun k l =>
      (fine_sliceD (m k l) j).of_le (Nat.le_add_right ..)
  · exact JetBound.pi nat_le_infty fun i => JetBound.pi nat_le_infty fun j =>
      JetBound.matrix nat_le_infty fun k l => fine_sliceD (fine_sliceD (m k l) j) i

noncomputable def detract (w : V 3) (p : TR) : CM 3 :=
  -EE.linRicci (ground w)⁻¹ (dm ground w) (ddm ground w) p.1 p.2.1 p.2.2 +
    (EE.linScalar (ground w)⁻¹ (dm ground w) (ddm ground w) p.1 p.2.1 p.2.2 / 4) • ground w +
    (scalar ground w / 4) • p.1

lemma detract_linear (w) : IsLinearMap ℂ (detract w) := by
  have r := EE.linRicci_linear (ground w)⁻¹ (dm ground w) (ddm ground w)
  have s := EE.linScalar_linear (ground w)⁻¹ (dm ground w) (ddm ground w)
  unfold detract
  simp only [div_eq_inv_mul]
  exact ((-r.toLinearMap + (((4 : ℂ)⁻¹ • s.toLinearMap).smulRight (ground w))) +
    ((4:ℂ)⁻¹ * scalar ground w) • LinearMap.fst ℂ _ _).isLinear

section
variable [Collar.Theory]

lemma nice_detract (hw : w ⬝ᵥ w = 1) (p : TR) : niceM (detract · p) w :=
  have hg := ground_metric hw
  have k (c : CM 3) : niceM (fun _ => c) w := fun _ _ => nice_const _
  have g := hg.nice
  have u := g.inv hg.det_ne
  have a := nice_raw_ricci (dg := dm ground) (ddg := ddm ground) u (nice_dm g) (nice_ddm g)
  have b := nice_raw_linRicci (dg := dm ground) (ddg := ddm ground)
    (dh := fun _ => p.2.1) (ddh := fun _ => p.2.2) u (nice_dm g) (nice_ddm g) (k p.1)
    (fun _ => k _) (fun _ _ => k _)
  (b.1.neg.add (g.smul (nice_div_const b.2 4))).add ((k p.1).smul (nice_div_const a.2 4))

lemma fine_quad {a : ι → TWall} (h : Nice cyl (n+2) a univ) :
    Fine n (lift ∘ fun i => quad (a i)) skin :=
  fine_linear (L := fun x => detract (tail x))
    (fine_trijet (f := chart ∘ a) (fine_chart h)) (fun _ => detract_linear _)
    fun p _ hx => niceM_real.mp ((nice_detract hx p).comp nice_tail)

lemma fine_companion {a : ι → TWall} (h : Nice cyl (n+2) a univ) :
    Nice cyl n (companion ∘ a) univ := by
  refine ((fine_quad h).comp (fun _ _ => Eventually.of_forall cd_cylMap)
    (fun y (_ : y ∈ univ) => skin_pt y.2.property)).congr fun i _ _ =>
      Eventually.of_forall fun y => ?_
  change _ = quad _ (put _ _ 0) (tail (put _ _))
  rw [tail_put, put_zero]
  rfl

variable {a b : TWall} {t : ℝ}

omit [Collar.Theory] in
lemma fine_fixed (h : Drive a) (n : ℕ) : Nice cyl n (fun _ : Unit => a) univ :=
  JetBound.fixed nat_le_infty fun _ _ => Eventually.of_forall h.smooth

lemma nice_chart (h : Drive a) (hw : w ⬝ᵥ w = 1) : niceM (chart a t) w := by
  have r : niceM (lift (chart a)) (put t w) := niceM_real.mpr
    ((JetBound.flat_iff.mp (fine_chart (fine_fixed h 0))).2.1 () _ (skin_pt hw))
  simpa [lift] using r.comp nice_insert

lemma sym_chart (h : Drive a) (hw : w ⬝ᵥ w = 1) : IsSymmAt (chart a t) w :=
  ⟨nice_chart h hw, Eventually.of_forall fun _ =>
    by simp [chart, pullM, Matrix.IsSymm, (h.symm _).eq, Matrix.mul_assoc]⟩

omit [Collar.Theory] in
lemma companion_time (s : ℝ) (a) :
    companion (wallShift s a) = wallShift s (companion a) := by
  funext y
  simp only [companion, wallShift, quad]
  congr 1
  funext w
  simp [chart, wallShift, sub_eq_add_neg, add_assoc, add_comm]

lemma companion_good (h : Drive a) : Drive (companion a) where
  smooth y := (fine_companion (n := 0) (fine_fixed h _)).cmAt () y trivial
  symm y :=
    let b := ground_metric y.2.property
    let c := sym_chart (t := y.1) h y.2.property
    ((b.isSymmAt.linRicci_isSymm c).neg.add (b.isSymm.smul _)).add (c.isSymm.smul _)
  per := by rw [← companion_time, h.per]

lemma companion_add (h : Drive a) (j : Drive b) :
    companion (a + b) = companion a + companion b := by
  funext y
  have e : chart (a + b) y.1 = fun w => chart a y.1 w + chart b y.1 w :=
    funext fun _ => (pullML _).map_add _ _
  have m := nice_chart (t := y.1) h y.2.property
  have n := nice_chart (t := y.1) j y.2.property
  simp only [Pi.add_apply, companion, quad, dNegSch]
  rw [e, (linRicci_linear _).add m n, (linScalar_linear _).add m n, add_div, add_smul, smul_add]
  abel

lemma companion_smul (h : Drive a) (z : ℂ) : companion (z • a) = z • companion a := by
  funext y
  have e : chart (z • a) y.1 = fun w => z • chart a y.1 w :=
    funext fun _ => (pullML _).map_smul _ _
  have m := nice_chart (t := y.1) h y.2.property
  simp only [Pi.smul_apply, companion, quad, dNegSch]
  rw [e, (linRicci_linear _).smul _ m, (linScalar_linear _).smul _ m]
  simp_rw [smul_eq_mul, mul_div_assoc, mul_smul, smul_add, smul_neg]
  rw [smul_comm _ z]

lemma companion_target {Q : TDisk} (h : Drive a) (e : RSec.wall Q = a) (hw : w ⬝ᵥ w = 1) :
    dTarget (FG.wall baseB) (FG.wall Q) t w = companion a (t, ⟨w, hw⟩) := by
  rw [dTarget, ground_eq]
  refine (dNegSch_congr (ground_metric hw).nice (nice_chart h hw) EventuallyEq.rfl ?_).symm
  have : w ≠ 0 := sph.incl_ne_zero (⟨_, hw⟩ : S2)
  filter_upwards [eventually_ne_nhds this] with v hv
  simp only [chart, patch, ← e, RSec.wall, toSph_val hv]
  rfl

omit [Collar.Theory] in
lemma pull_conj {m : ℕ} (J : Mat m m) (v) :
    (pullM J v).map conj = pullM J (v.map conj) :=
  (pullM_cc _ _).symm

omit [Collar.Theory] in
lemma ground_conj : (fun v => (ground v).map conj) = ground := by
  funext v
  change (pullM _ _).map _ = pullM _ _
  rw [pull_conj, ← scalarMap_conj.wall_map, scalarMap_conj.base_map]

omit [Collar.Theory] in
lemma sym_star {n} {M : CM n} (h : M.IsSymm) : star M = M.map conj :=
  (cc_star h).symm

lemma companion_star (h : Drive a) : companion (star a) = star (companion a) := by
  funext y
  have e : chart (star a) y.1 = fun v => (chart a y.1 v).map conj := by
    funext v
    rw [chart, chart, pull_conj, Pi.star_apply, sym_star (h.symm _)]
  rw [Pi.star_apply, sym_star ((companion_good h).symm y)]
  unfold companion quad dNegSch
  have m := nice_chart (t := y.1) h y.2.property
  have g := (ground_metric y.2.property).nice
  rw [e, Matrix.map_add, Matrix.map_add, Matrix.map_neg, ← scalarMap_conj.linRicci_map g m,
    ground_conj]
  ext i j
  simp [← scalarMap_conj.linScalar_map g m, ← scalarMap_conj.scalar_map g, ground_conj,
    show conj (ground y.2.val i j) = _ from congrArg (· y.2.val i j) ground_conj, map_ofNat]
  all_goals simp

end

/-! ## Wall lift

We lay down a tangential form, using FG normal coordinates and the packed
metric convention; the wall value and companion are its only nonzero
Taylor coefficients. -/

noncomputable def foot (x : V 4) : cyl := (x 0, sph.toSph (tail x))
abbrev depth (x : V 4) := yOf (tail x)

noncomputable def pad : CM 3 →ₗ[ℂ] CM 4 where
  toFun := block 0 0 0
  map_add' := by
    intro _ _
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [block_succ, put_succ]
  map_smul' := by
    intro _ _
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [block_succ, put_succ]

lemma lay_linear (y : ℝ) (w : V 3) : IsLinearMap ℂ (lay (E := ℂ) y w) :=
  ((co y ^ 2)⁻¹ • ((pullML (invFrame y w)).comp pad)).isLinear

lemma lay_cc (y : ℝ) (w : V 3) (b : CM 3) :
    lay y w (cc b) = cc (lay y w b) := by
  have p : pad (cc b) = cc (pad b) := by
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [pad, cc, block_succ, put_succ]
  change _ • pullM _ (pad (cc b)) = ccL (_ • pullM _ _)
  rw [p, pullM_cc, map_smul]
  rfl

noncomputable def cut (y : ℝ) : ℝ := Real.smoothTransition (2 - 2 * y^2)

noncomputable def layer (y : ℝ) (p : CM 3 × CM 3) :=
  cut y • (p.1 + y^2 • p.2)

lemma layer_linear (y) : IsLinearMap ℂ (layer y) :=
  ((cut y) • (LinearMap.fst ℂ (CM 3) (CM 3) + y^2 • LinearMap.snd ℂ _ _)).isLinear

noncomputable def plank (x : V 4) (p : CM 3 × CM 3) :=
  lay (depth x) (unit (tail x)) (layer (depth x) p)

lemma plank_linear (x) : IsLinearMap ℂ (plank x) :=
  (((lay_linear _ _).mk' _).comp ((layer_linear _).mk' _)).isLinear

/-- The wall lift. -/
noncomputable def Q (a : TWall) : TDisk :=
  fun x => plank x (a (foot x), companion a (foot x))

lemma Q_time (a) (s) : Q (wallShift s a) = shiftT s (Q a) := by
  funext x
  simp only [shiftT, Q, companion_time, plank, foot, wallShift, depth]
  change _ = lay (yOf (sp _)) (unit (sp _))
    (layer (yOf (sp _)) (a (_, sph.toSph (sp _)), companion a (_, sph.toSph (sp _))))
  rw [sp_tx]
  rfl

lemma Q_off (a) (h : 1 < |depth x|) : Q a x = 0 := by
  have e : cut (depth x) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith [(sq_lt_sq.mpr (show |(1:ℝ)| < |depth x| by simpa using h))])
  rw [Q, plank, layer, e, zero_smul, (lay_linear ..).map_zero]

lemma axis (hx : tail x = 0) : 1 < |depth x| := by
  norm_num [depth, hx, yOf, invRad, radius_eq]

lemma Q_short {a} (h : Drive a) : Short (Q a) where
  per := by rw [← Q_time, h.per]
  far x hx := by
    change 3 < SmoothBranching.rad (tail x) at hx
    apply Q_off
    rw [depth, yOf, invRad, radius_eq, lt_abs]
    right
    rw [← neg_div, lt_div_iff₀ (by linarith)]
    linarith

lemma sm_layer (p) : ContDiff ℝ ∞ (layer · p) :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.sub
    (contDiff_const.mul (contDiff_id.pow 2)))).smul
      (contDiff_const.add ((contDiff_id.pow 2).smul contDiff_const))

variable [Collar.Theory]

lemma open_far : IsOpen {x | 1 < |depth x|} := by
  have c : Continuous fun x : V 4 => radius (tail x) := by
    simp_rw [radius_eq]
    exact continuous_rad.comp continuous_sp
  exact isOpen_lt continuous_const
    (((continuous_const.mul (continuous_const.sub c)).div (continuous_const.add c)
      fun x => (add_pos_of_pos_of_nonneg one_pos (radius_nonneg _)).ne').abs)

lemma nice_plank (hx : tail x ≠ 0) (p) : SmoothNear (plank · p) x := by
  have d : nice depth x := (nice_yOf hx).comp nice_tail
  refine niceM_real.mp (nice_lay d (abs_yOf_lt hx) ((nice_unit hx).comp nice_tail) ?_)
  exact niceM_real.mpr ((nice_real.mp d).mono fun _ m =>
    (sm_layer p).contDiffAt.comp _ m)

lemma Q_good {a : ι → TWall} (h : Nice cyl (n+2) a univ) :
    Good n (Q ∘ a) := by
  refine JetBound.of_local nat_le_infty fun x _ => ?_
  rw [nhdsWithin_univ]
  by_cases hx : tail x ≠ 0
  · refine ⟨_, open_axis.mem_nhds hx, ?_⟩
    unfold Function.comp Q
    refine fine_linear (L := plank) (f := fun i x => (a i (foot x), companion (a i) (foot x)))
      (((h.of_le (Nat.le_add_right ..)).prodMk (fine_companion h)).comp
        (M := flat 4) (P := foot) ?_ (mapsTo_univ ..)) plank_linear (fun p _ hy => nice_plank hy p)
    exact fun y hy => (open_axis.eventually_mem hy).mono fun _ hz =>
      CdAt.prodMk ((cdAt_iff_contDiffAt (flat 4) line).mpr
        (nice_real.mp (nice_proj 0)).contDiffAt) (cd_dir hz)
  · refine ⟨_, open_far.mem_nhds (axis (not_ne_iff.mp hx)),
      ((Good.const (0 : CM 4)).mono (subset_univ _)).congr ?_⟩
    exact fun i y hy => (open_far.eventually_mem hy).mono fun _ => Q_off _

variable {a b : TWall} {t y : ℝ}

lemma Q_ok (h : Drive a) : TGood (Q a) where
  smooth := Good.sm (Q_good (n := 0) (fine_fixed h _)) ()
  symm _ := lay_symm (((h.symm _).add (((companion_good h).symm _).smul _)).smul _)
  per := (Q_short h).per

lemma Q_add (h : Drive a) (j : Drive b) : Q (a+b) = Q a + Q b := by
  funext x
  simp only [Pi.add_apply, Q, companion_add h j]
  rw [← (plank_linear x).map_add]; rfl

lemma Q_smul (h : Drive a) (c : ℂ) : Q (c • a) = c • Q a := by
  funext x
  simp only [Pi.smul_apply, Q, companion_smul h]
  rw [← (plank_linear x).map_smul]; rfl

lemma Q_star (h : Drive a) : Q (star a) = star (Q a) := by
  funext x
  rw [Pi.star_apply, ← cc_star ((Q_ok h).symm x)]
  simp only [Q, companion_star h, Pi.star_apply, plank, ← lay_cc, layer]
  rw [← cc_star (h.symm _), ← cc_star ((companion_good h).symm _)]
  simp only [show @cc (Fin 3) = ⇑ccL from rfl, map_smul, map_add]

lemma pack_Q (a) (hy : |y| < 2) (hw : w ⬝ᵥ w = 1) :
    pack (Q a) y t w = pad (layer y (a (t, ⟨w, hw⟩), companion a (t, ⟨w, hw⟩))) := by
  have e := (unit_smul (rad_pos hy) w).trans (unit_eq hw)
  have r : sph.toSph (Collar.rad y • w) = (⟨w,hw⟩ : S2) :=
    Subtype.ext ((toSph_val (smul_ne_zero (rad_pos hy).ne'
      (sph.incl_ne_zero (⟨_,hw⟩ : S2)))).trans e)
  simp only [pack_box, Q, plank, depth, foot, pt, tail_put, put_zero,
    yOf_pt hy hw, e, r, box_lay hy hw]
  rfl

lemma Q_radial (a) (x) : FG.RadialVar (Q a) x := by
  by_cases hx : tail x = 0
  · rw [RadialVar, Q_off a (axis hx), zero_mulVec]
  have e : pt (depth x) (x 0) (unit (tail x)) = x := by
    rw [pt, depth, rad_yOf, radius_smul_unit, put_tail]
  have hy := abs_yOf_lt hx
  have hw := dot_unit hx
  rw [← e, radialVar_pack hy hw, pack_Q a hy hw]
  intro i
  cases i using Fin.cases <;> simp [pad, block_succ]

lemma Q_nice (h : Drive a) {x} : niceM (Q a) x :=
  niceM_real.mpr (Eventually.of_forall fun _ => (Q_ok h).smooth.contDiffAt)

lemma Q_radial3 (h : Drive a) (hw : w ⬝ᵥ w = 1) : RadialVar3 (Q a) t w :=
  radialVar3_side hw (Q_nice h) (Eventually.of_forall (Q_radial _))

lemma Q_coef (a) (hw : w ⬝ᵥ w = 1) (n : ℕ) : coef n (Q a) t w =
    if n = 0 then a (t, ⟨w,hw⟩) else if n = 2 then companion a (t, ⟨w,hw⟩) else 0 := by
  have u := niceAtM.const (t := (0 : ℝ)) (a (t, ⟨w,hw⟩))
  have v := niceAtM.const (t := (0 : ℝ)) (companion a (t, ⟨w,hw⟩))
  have q := v.smul_base (niceAt.id.pow 2)
  rw [coef, ← coeffM_congr (u.add q), coeffM_add u q, coeffM_pow_smul v]
  · match n with
    | 0 | 1 | 2 | _+3 => simp [coeffM_zero, coeffM_succ_const]
  · rw [hoodAt_real]
    filter_upwards [(continuous_id.abs.continuousAt.eventually
      (gt_mem_nhds (show |(0:ℝ)| < 1/2 by norm_num)))] with y (hy : |y| < 1/2)
    have e : cut y = 1 := by
      have : y^2 < (1/2)^2 := sq_lt_sq.mpr (hy.trans_le (le_abs_self _))
      exact Real.smoothTransition.one_of_one_le (by linarith)
    rw [gamma_tg, pack_Q _ (hy.trans (by norm_num)) hw]
    change _ = tg (block _ _ _ _)
    rw [tg_block, layer, e, one_smul]

lemma Q_wall (a) : RSec.wall (Q a) = a := by
  funext y
  rw [RSec.wall, ← coef_zero, Q_coef a y.2.property, ite_eq_left rfl]

lemma Q_clean (h : Drive a) : RSec.Clean (Q a) := by
  intro t w hw
  refine ⟨?_, ?_, ?_⟩
  · simp [Q_coef a hw]
  · simp [Q_coef a hw, companion_target h (Q_wall _) hw]
  · simp [Q_coef a hw, baseB, coef_base_odd hw (show Odd 3 from ⟨1,rfl⟩), EE.pair_zero]

end DriveOp
end

/-!
# Interior error of the wall lift

The FG theorem shows `L (Q a)` is divisible by the fourth power
of the defining function. We take the quotient and prove
compatibility via the linearized Bianchi identity. The resulting
source is in the domain of the forced solver.

-/

section

open Matrix Set Filter RSec
open Collar (z border radius)
open scoped ContDiff Matrix.Norms.Elementwise Real ComplexConjugate
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

namespace DriveOp

open Collar FG Cal Ext Ext.EE.Spot WAction
variable {x : V 4} {h k : TDisk} {a b : TWall}

variable {ι : Type} {n : ℕ}

lemma L_slot (x) : Slot x (fun h : TDisk => L h x) := dT_slot ..

lemma vol_eq : volB = baseVol ℂ := funext fun x => by simp [volB, baseVol]

lemma vol_τ (s : ℝ) : volB (τ s x) = volB x := by
  have : tail (τ s x) = tail x := sp_τ ..
  simp [volB, this]

noncomputable def law (x : V 4) (p) :=
  Raw.dT .den (data z volB baseB x)
    (Raw.weight (algebraMap ℝ ℂ (z x)) (dz ℂ z x) (ddz ℂ z x) p)

lemma law_linear (x) : IsLinearMap ℂ (law x) :=
  (((Raw.dT_linear .den (data z volB baseB x)).mk' _).comp
    ((Raw.weight_linear (algebraMap ℝ ℂ (z x)) (dz ℂ z x) (ddz ℂ z x)).mk' _)).isLinear

lemma jet_good {h : ι → TDisk} (u : Good (n+2) h) :
    Good n (fun i x => jet (h i) x) := by
  refine (u.of_le (Nat.le_add_right ..)).prodMk (JetBound.prodMk ?_ ?_)
  · exact Good.pi fun i => Good.mat fun j k =>
      ((u.matrix_elem j k).pd i).of_le (Nat.le_add_right ..)
  · exact Good.pi fun i => Good.pi fun j => Good.mat fun k l =>
      ((u.matrix_elem k l).pd j).pd i

section
variable {s : ℝ}

lemma shift_D (f : V 4 → ℂ) (i) :
    D i (shiftT s f) = shiftT s (D i f) := by
  simp_rw [shiftT_eq]
  funext x
  change fderiv ℝ (fun x => f (x + _)) x _ = fderiv ℝ f _ _
  rw [fderiv_comp_add_right]

lemma fixed_D {f : V 4 → ℂ} (h : ∀ x, f (τ s x) = f x) (i) (x) :
    D i f (τ s x) = D i f x := by
  change shiftT s _ x = _
  rw [← shift_D, show shiftT s f = f from funext h]

lemma dz_τ : dz ℂ z (τ s x) = dz ℂ z x :=
  funext fun i => fixed_D (by simp) i x

lemma ddz_τ : ddz ℂ z (τ s x) = ddz ℂ z x :=
  Matrix.ext fun i j => fixed_D (by simp [dz_τ]) i x

lemma jet_τ : jet (shiftT s h) x = jet h (τ s x) := by
  refine Prod.ext rfl (Prod.ext (funext fun i => Matrix.ext fun j k => ?_)
    (funext fun i => funext fun j => Matrix.ext fun k l => ?_))
  · exact congrFun (shift_D (fun y => h y j k) i) x
  · change D i (D j (shiftT s (fun y => h y k l))) x = _
    rw [shift_D, shift_D]
    rfl

lemma law_τ : law (τ s x) = law x := by
  funext v
  have e : jet baseB (τ s x) = jet baseB x := by
    rw [← jet_τ, show shiftT s baseB = baseB from funext fun _ => base_τ ..]
  simp only [law, data, wjet, e, vol_τ, base_τ, z_τ, dz_τ, ddz_τ]

lemma L_shift : L (shiftT s h) = shiftT s (L h) := by
  funext x
  change law x (jet _ _) = law (τ s x) (jet _ _)
  rw [law_τ, jet_τ]
  rfl

end

variable [FG.Theory]

lemma vol : IsVolumeAt baseB volB x := by rw [vol_eq]; exact FG.Theory.volume_base x

variable [Collar.Theory]

lemma nice_law (p) : niceM (law · p) x :=
  Raw.nice_dT _ (nice_data (nice_z _) vol.nice nice_base det_base_ne)
    (Raw.nice_weight (h := fun _ => p) (nice_map (nice_z _))
      (nice_dz (nice_z _)) (nice_ddz (nice_z _))
      ⟨fun _ _ => nice_const _, fun _ _ _ => nice_const _, fun _ _ _ _ => nice_const _⟩)

lemma L_good {h : ι → TDisk} (u : Good (n+2) h) : Good n (L ∘ h) :=
  fine_linear (jet_good u) law_linear fun _ _ _ => niceM_real.mp (nice_law _)

omit [FG.Theory] in
lemma L_cc (hh : niceM h x) : L (cc ∘ h) x = cc (L h x) := by
  have r := scalarMap_conj.dT_map (o := .den) (μ := volB) (nice_z x) nice_base hh
  rw [scalarMap_conj.base_map, show (fun y => conj (volB y)) = volB from funext fun _ => by simp [volB]] at r
  exact r

/-! ## Residual -/

noncomputable def residue (a : TWall) := stripM 4 (L (Q a))

lemma LQ_nice (h : Drive a) : niceM (L (Q a)) x :=
  nice_dT _ (nice_z _) vol.nice nice_base det_base_ne (Q_nice h)

lemma LQ_order (h : Drive a) (x) : OrderM 4 (L (Q a)) x := by
  by_cases hx : z x = 0
  · rw [← put_tail x]
    exact (FG.Theory.order_var_iff (z_eq_zero.mp hx) side_base
      (Here.of_forall fun _ _ => radial3_base)
      (Here.of_forall fun _ _ => clean_base)
      ⟨Q_nice h, Eventually.of_forall (Q_ok h).symm⟩
      (Here.of_forall fun _ _ => Q_radial3 h)
      _ vol.nice (fun _ => by rw [vol_eq]; exact baseVol_ne _)).mpr
      (Here.of_forall (Q_clean h))
  · exact OrderM.of_ne hx (LQ_nice h) _

lemma res_nice (h : Drive a) : niceM (residue a) x := (LQ_order h _).strip

lemma LQ_eq (h : Drive a) (x) : L (Q a) x = z x ^ 4 • residue a x :=
  (LQ_order h x).eqn.self_of_nhds

omit [FG.Theory] in
lemma res_eq {r : TDisk} (m : ∀ x, niceM r x)
    (e : ∀ x, L (Q a) x = z x ^ 4 • r x) : residue a = r :=
  funext fun x => stripM_factor (m x) (Eventually.of_forall e)

lemma res_add (h : Drive a) (j : Drive b) : residue (a+b) = residue a + residue b := by
  refine res_eq (fun x => (res_nice h).add (res_nice j)) fun x => ?_
  rw [Q_add h j, (L_slot _).add (Q_nice h) (Q_nice j),
    LQ_eq h, LQ_eq j, Pi.add_apply, smul_add]

lemma res_smul (h : Drive a) (c : ℂ) : residue (c • a) = c • residue a := by
  refine res_eq (fun x => (res_nice h).smul (nice_const _)) fun x => ?_
  rw [Q_smul h, (L_slot _).smul c (Q_nice h), LQ_eq h, smul_comm, Pi.smul_apply]

lemma res_shift (h : Drive a) (s) :
    residue (wallShift s a) = shiftT s (residue a) := by
  refine res_eq (fun x => (res_nice h).comp
    (niceV_real.mpr (Eventually.of_forall fun _ => (sm_τ s).contDiffAt))) fun x => ?_
  rw [Q_time, L_shift]
  change L (Q a) (τ s x) = _
  rw [LQ_eq h, z_τ]
  rfl

omit [FG.Theory] in
lemma sym_Q (h : Drive a) : SymAt (Q a) x :=
  ⟨Q_nice h, Eventually.of_forall (Q_ok h).symm⟩

omit [FG.Theory] [Collar.Theory] in
lemma dim4 : Fintype.card (Fin 4) = 4 := Fintype.card_fin _

section
variable [WAction.Theory]

omit [FG.Theory] in
lemma sym_LQ (h : Drive a) : (L (Q a) x).IsSymm :=
  (WAction.Theory.regular dim4 (nice_z _) metric_base).symm_dT _ _ (sym_Q h)

lemma res_ok (h : Drive a) : TGood (residue a) where
  smooth := contDiff_iff_contDiffAt.mpr fun _ => (niceM_real.mp (res_nice h)).contDiffAt
  symm x := by
    apply Eq.symm
    refine congrFun (res_eq (fun _ => (res_nice h).transpose) ?_) x
    intro y
    simpa only [transpose_smul, (sym_LQ h).eq] using congrArg transpose (LQ_eq h y)
  per := by rw [← res_shift h, h.per]

lemma res_star (h : Drive a) : residue (star a) = star (residue a) := by
  have e : L (Q (star a)) = cc ∘ L (Q a) := by
    have : star (Q a) = cc ∘ Q a := funext fun x => (cc_star ((Q_ok h).symm x)).symm
    rw [Q_star h, this]
    exact funext fun x => L_cc (Q_nice h)
  funext x
  rw [Pi.star_apply, ← cc_star ((res_ok h).symm x), residue, e]
  exact scalarMap_conj.stripM_map (LQ_nice h) _

lemma div_res_off (h : Drive a) (hx : z x ≠ 0) :
    divB z baseB (residue a) x = 0 :=
  have b : BalanceB z baseB x (L (Q a)) :=
    ((WAction.Theory.interior dim4 (nice_z _) metric_base hx).bianchiS vol).first
      (sym_Q h) (EventuallyEq.of_eq (T_base ..))
  have s : SymAt (residue a) x := ⟨res_nice h, Eventually.of_forall (res_ok h).symm⟩
  (balanceB_iff dim4 (nice_z _) metric_base hx s (Eventually.of_forall (LQ_eq h))).mp b

lemma div_res (h : Drive a) (hx : x ∈ tube) : divB z baseB (residue a) x = 0 :=
  have m : niceV (divB z baseB (residue a)) x :=
    ((metric_base.nice_divDen (res_nice h)).smul_base (nice_z x)).add
      (((nice_base.inv det_base_ne).mulVec (nice_dz (nice_z x))).smul
        (nice_pair nice_base (res_nice h)))
  side_eqV m (fun _ => nice_const _) ((tube_iff _).mp hx)
    (side_pos.mono fun _ hy => div_res_off h hy.ne')

lemma source (h : Drive a) : TCompatible (-residue a) := by
  let f := residue a
  have r : TGood (-f) :=
    ⟨(res_ok h).smooth.neg, fun x => ((res_ok h).symm x).neg, congrArg Neg.neg (res_ok h).per⟩
  refine ⟨r.toLocal, fun x hx => ?_⟩
  have d : divB z baseB ((-1:ℂ) • f) x = 0 := by
    exact (divB_const_smul _ (res_nice h)).trans (by rw [div_res h hx, smul_zero])
  rwa [neg_one_smul] at d

end

/-! ## Estimates -/

omit [FG.Theory] in
lemma LQ_short (h : Drive a) : Short (L (Q a)) where
  per := by rw [← L_shift, (Q_short h).per]
  far x hx := by
    have e : Q a =ᶠ[hood x] fun _ => 0 :=
      ((continuous_rad.comp continuous_sp).continuousAt.eventually (lt_mem_nhds hx)).mono
        fun _ hy => (Q_short h).far _ hy
    exact ((L_slot x).congr (Q_nice h) e).trans (L_slot x).zero

omit [FG.Theory] in
lemma Q_sample {m} (hm : n+2 ≤ m) :
    Good n (fun i : Sample.Wall m => i.r⁻¹ • Q i.x) := by
  have e (i : Sample.Wall m) : Q (i.r⁻¹ • i.x) = i.r⁻¹ • Q i.x := by
    simpa only [Complex.coe_smul] using Q_smul i.ok ((i.r⁻¹:ℝ):ℂ)
  rw [← funext e]
  exact Q_good ((Sample.wall_nice m).of_le hm)

abbrev cost (m : ℕ) (a : TWall) := bSup m a univ

omit [FG.Theory] [Collar.Theory] in
lemma nn (m) (a) : 0 ≤ cost m a := frSup_nonneg ..

omit [FG.Theory] in
lemma Q_bound {m} (hm : n+2 ≤ m) :
    ∃ C > 0, ∀ a, Drive a → ∀ x, jnorm n (Q a) x ≤ C * cost m a :=
  Sample.bound (Q_sample hm) (nn _) fun _ => Q_short

lemma LQ_bound {m} (hm : n+4 ≤ m) :
    ∃ C > 0, ∀ a, Drive a → ∀ x, jnorm n (L (Q a)) x ≤ C * cost m a := by
  refine Sample.bound (out := fun a => L (Q a)) ?_ (nn _) (fun _ => LQ_short)
  have e (i : Sample.Wall m) : L (i.r⁻¹ • Q i.x) = i.r⁻¹ • L (Q i.x) := by
    funext x
    simpa only [Complex.coe_smul, Pi.smul_apply] using (L_slot x).smul ((i.r⁻¹:ℝ):ℂ) (Q_nice i.ok)
  rw [← funext e]
  exact L_good (Q_sample hm)

lemma source_bound {m} (hm : n+8 ≤ m) :
    ∃ C > 0, ∀ a, Drive a → TNorm n (-residue a) ≤ C * cost m a := by
  obtain ⟨C,c,b⟩ := LQ_bound (n := n+4) hm
  obtain ⟨D,d,s⟩ := jnorm_stripM 4 n
  refine ⟨D*C,mul_pos d c,fun a h => TNorm_le (mul_nonneg (by positivity) (nn _ _)) (fun x hx => ?_)⟩
  rw [jnorm_neg, mul_assoc]
  exact s (fun _ _ => LQ_order h _) ((tube_iff _).mp hx) fun _ _ _ => b a h _

end DriveOp
end

/-!
# Wall response and assembly

Add to the wall lift the secular response to the negative residual,
restoring the homogeneous equation without affecting boundary value
or cleanliness of the FG expansion.

-/

section

open Matrix Set Filter RSec
open Collar (z border radius)
open scoped ContDiff Matrix.Norms.Elementwise Real ComplexConjugate
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
open WCart

namespace DriveOp

variable {a b : TWall} {k : TDisk}

section
variable [Collar.Theory]

lemma wall_add (h : Drive a) (j : Rest k) : wall (Q a + k) = a := by
  funext y
  rw [wall, ← FG.coef_zero, FG.coef_add (Q_nice h) (smM_iff.mp j.sm _),
    (j.jets _ _ y.2.property).1.coef _ (by decide), add_zero, FG.coef_zero]
  exact congrFun (Q_wall _) y

lemma clean_add (h : Drive a) (j : Rest k) : Clean (Q a + k) := by
  intro t w hw
  have c := Q_clean h t w hw
  have d := j.jets t w hw
  have e := FG.coef_add (t := t) (w := w) (Q_nice h) (smM_iff.mp j.sm _)
  refine ⟨?_, ?_, ?_⟩
  · rw [e, c.one, d.1.coef _ (by decide), zero_add]
  · rw [e, c.two, d.1.coef _ le_rfl, add_zero,
      companion_target h (Q_wall _) hw, companion_target h (wall_add h j) hw]
  · simp only [e, Q_coef a hw, baseB, FG.coef_base_odd hw (show Odd 3 from ⟨1,rfl⟩),
      Ext.EE.pair_zero, add_zero]
    simpa [FG.CubicTF, baseB] using d.2

omit [Collar.Theory] in
lemma sum_ok {k l : TDisk} (h : TGood k) (j : Radial k) (f : Exact l) :
    TGood (k+l) ∧ Radial (k+l) := by
  refine ⟨⟨h.smooth.add f.smooth, fun x => (h.symm x).add (f.symm x),
    congrArg₂ (·+·) h.per f.per⟩, ?_⟩
  intro x hx hi
  rw [FG.RadialVar, Pi.add_apply, add_mulVec, j x hx hi, f.radial x hx hi, zero_add]

end

variable [ChimeTheory]

noncomputable def drive (a : TWall) : TDisk × TDisk :=
  (Q a + (Sec.sec (-residue a)).1, (Sec.sec (-residue a)).2)

variable [Hyp.API] [Collar.Theory] [FG.Theory] [FluxTheory] [WAction.Theory]
  [TractorTheory] [Hyp.RealAPI] [TT.Theory] [HalfTheory]

lemma ok (h : Drive a) :
    TGood (drive a).1 ∧ Radial (drive a).1 ∧ Clean (drive a).1 :=
  have p := sum_ok (Q_ok h) (fun _ _ _ => Q_radial _ _) (Sec.sec_exact (source h))
  ⟨p.1, p.2, clean_add h (Sec.main_rest (coat_loop (source h)))⟩

lemma wall_drive (h : Drive a) : wall (drive a).1 = a :=
  wall_add h (Sec.main_rest (coat_loop (source h)))

lemma jump_exact {f} (h : TCompatible f) : Exact (Sec.sec f).2 := by
  obtain ⟨_,_,b⟩ := Sec.sec_slope_bound
  obtain ⟨w,hw,e,-⟩ := b f h
  rw [← e]
  exact FreeOp.exact_free hw

lemma drive_L (h : Drive a) (x) (hx : x ∈ tube) :
    L (affine (drive a).1 (drive a).2) x = 0 := by
  have s := source h
  let f := Sec.sec (-residue a)
  have d : ContDiff ℝ ∞ (affine f.1 f.2) := (Sec.sec_exact s).smooth.add
    (((contDiff_apply ..).div_const _).smul (jump_exact s).smooth)
  rw [show affine (drive a).1 (drive a).2 = Q a + affine f.1 f.2 from
      funext fun y => add_assoc ..,
    (L_slot x).add (Q_nice h) (smM_iff.mp d _), LQ_eq h, Sec.sec_L s hx,
    Pi.neg_apply, smul_neg, add_neg_cancel]

lemma drive_add (h : Drive a) (j : Drive b) :
    drive (a+b) = drive a + drive b := by
  rw [drive, Q_add h j, res_add h j, neg_add, Sec.sec_add (source h) (source j)]
  exact Prod.ext (add_add_add_comm ..) rfl

lemma drive_zero : drive 0 = 0 := by
  have h : Drive 0 := ⟨cm_const, fun _ => isSymm_zero, rfl⟩
  exact (add_left_cancel ((drive_add h h).symm.trans (by rw [zero_add, add_zero])))

lemma drive_smul (h : Drive a) (c : ℂ) : drive (c • a) = c • drive a := by
  rw [drive, Q_smul h, res_smul h, ← smul_neg, Sec.sec_smul (source h)]
  exact Prod.ext (smul_add ..).symm rfl

lemma drive_star (h : Drive a) : drive (star a) = star (drive a) := by
  rw [drive, Q_star h, res_star h, ← star_neg, Sec.sec_star (source h)]
  exact Prod.ext (star_add ..).symm rfl

lemma drive_shift (h : Drive a) (s) :
    drive (wallShift s a) = (shiftT s (drive a).1, shiftT s (drive a).2) := by
  rw [drive, Q_time, res_shift h,
    show -shiftT s (residue a) = (-residue a) ∘ τ s from rfl,
    Sec.sec_shift (source h)]
  rfl

lemma drive_bound (n : ℕ) : ∃ C > 0, ∀ a, Drive a → ∀ x,
    jnorm n (drive a).1 x ≤ C * cost (4*n+1100) a ∧
    jnorm n (drive a).2 x ≤ C * cost (4*n+1100) a := by
  obtain ⟨B,b,u⟩ := Q_bound (show n+2 ≤ 4*n+1100 by omega)
  obtain ⟨D,d,s⟩ := source_bound (show (4*n+1000)+8 ≤ 4*n+1100 by omega)
  obtain ⟨C,c,p⟩ := Sec.sec_bound n
  refine ⟨B+C*D, by positivity, fun a h x => ?_⟩
  obtain ⟨m,k⟩ := p _ (source h) x
  have e := mul_le_mul_of_nonneg_left (s a h) c.le
  rw [add_mul, mul_assoc C]
  exact ⟨(jnorm_add ((Q_ok h).smooth.of_le nat_le_infty).contDiffAt
    ((Sec.sec_exact (source h)).smooth.of_le nat_le_infty).contDiffAt).trans
      (add_le_add (u a h x) (m.trans e)), (k.trans e).trans
      (le_add_of_nonneg_left (mul_nonneg b.le (nn _ _)))⟩

lemma slope_bound : ∃ C : ℕ → ℝ, (∀ n, 0 < C n) ∧ ∀ a, Drive a →
    ∃ w, Free w ∧ FreeOp.free w = (drive a).2 ∧
      ∀ n, eSup n w ESU.half ≤ C n * cost (4*n+1100) a := by
  choose D d s using fun n => source_bound (show (4*n+1000)+8 ≤ 4*n+1100 by omega)
  obtain ⟨C,c,p⟩ := Sec.sec_slope_bound
  refine ⟨_, fun n => mul_pos (c n) (d n), fun a h => ?_⟩
  obtain ⟨w,h₁,h₂,h₃⟩ := p _ (source h)
  refine ⟨w,h₁,h₂,fun n => (h₃ n).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (s n a h) (c n).le

end DriveOp

@[instance_reducible]
noncomputable def solver [ChimeTheory] : RealOps where
  realFree := FreeOp.free
  realSec := Sec.sec
  realDrive := DriveOp.drive

attribute [local instance] solver

theorem theory [ChimeTheory] [Hyp.API] [Collar.Theory] [FG.Theory] [FluxTheory] [WAction.Theory]
    [TractorTheory] [Hyp.RealAPI] [TT.Theory] [HalfTheory] : @RealTheory solver where
  free := FreeOp.exact_free
  free_L a x hx := (FreeOp.free_eq a x hx).1
  free_four a x hx := (FreeOp.free_eq a x hx).2
  free_zero := FreeOp.free_zero
  free_add := FreeOp.free_add
  free_smul a c := (FreeOp.scale a c).2
  free_star := FreeOp.free_star
  free_time := FreeOp.free_shift
  free_congr := FreeOp.free_congr
  free_rotate := FreeOp.free_rotate
  free_bound := FreeOp.free_bound
  primitive := by
    choose C c b using FreeOp.socket_bound
    exact ⟨C,c,fun w a => ⟨FreeOp.socket w, FreeOp.primitive a, fun n => b n w a⟩⟩
  sec := Sec.sec_exact
  sec_L a _ := Sec.sec_L a
  sec_zero := Sec.sec_zero
  sec_add := Sec.sec_add
  sec_smul := Sec.sec_smul
  sec_star := Sec.sec_star
  sec_time := Sec.sec_shift
  sec_congr := Sec.sec_congr
  sec_invert := Sec.sec_inv
  sec_bound := Sec.sec_bound
  sec_slope_bound := Sec.sec_slope_bound
  drive := DriveOp.ok
  drive_wall := DriveOp.wall_drive
  drive_L := DriveOp.drive_L
  drive_zero := DriveOp.drive_zero
  drive_add := DriveOp.drive_add
  drive_smul := DriveOp.drive_smul
  drive_star := DriveOp.drive_star
  drive_time := DriveOp.drive_shift
  drive_bound := DriveOp.drive_bound
  drive_slope_bound := DriveOp.slope_bound

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Echo.Response.solver
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Echo.Response.theory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Response
