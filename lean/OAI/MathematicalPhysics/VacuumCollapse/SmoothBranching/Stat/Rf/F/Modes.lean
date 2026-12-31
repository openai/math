module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.Reply
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.Energy

/-!
# Wave modes and their readings

These will be the right and left waves of the principal generator,
at zero lower arguments. We combine gravity and auxiliary. In
addition to the wave modes there will be two damped clusters.

* `Pixel`: background, frequency and both longitudinal symbols at a
  point.
* `play`: from wave data (polarization, auxiliary amplitude) to
  state space. For the gravitational polarization this is the
  lift from `SeedLift`; for the auxiliary field a potential-wave
  lift.
* `listen`: from state space to wave data. Reads the gravitational
  polarization on just the spatial connection potential. Reads the
  auxiliary amplitude on the auxiliary potential and momentum, by
  a difference formula separating roots.
* Calculation convenience: `probe c v` sees a real shadow of
  a complex amplitude after multiplying by c. In `shade` we also
  unwind the factor i on the high fields and the weight on the lower
  fields. In particular one can compute a combined gravity-auxiliary
  wave as a real state, then transform.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open CEFE Micro
open scoped FastFD

open CEFE.Wave

local notation "ii" => Complex.I

/-! ## Probing -/

section Probe
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

def probe (c : ℂ) (v : CV X) := dec (c • v)

lemma probe_ext {u v : CV X} (h : ∀ c, probe c u = probe c v) : u = v := cv_ext h

lemma probe_enc (c) (x : X) : probe c (enc x) = c.re • x := dec_csmul_enc _ _

lemma probe_zero (c) : probe c (0 : CV X) = 0 := by rw [probe, smul_zero, dec_zero]

lemma probe_add (c) (u v : CV X) : probe c (u + v) = probe c u + probe c v := by
  rw [probe, smul_add, dec_add]; rfl

lemma probe_neg (c) (u : CV X) : probe c (-u) = -probe c u := by
  rw [probe, smul_neg, dec_neg]; rfl

lemma probe_sub (c) (u v : CV X) : probe c (u - v) = probe c u - probe c v := by
  rw [probe, smul_sub, dec_sub]; rfl

lemma probe_smul (c) (r : ℝ) (v : CV X) : probe c (r • v) = r • probe c v := by
  rw [probe, smul_comm, dec_smul]; rfl

lemma probe_csmul (c s : ℂ) (v : CV X) : probe c (s • v) = probe (c*s) v := by
  rw [probe, ← mul_smul]; rfl

lemma probe_mtx {f : X → Y} (h : Lin f) (c) (v) :
    probe c (mtx f *ᵥ v) = f (probe c v) := by
  rw [probe, ← Matrix.mulVec_smul, dec_mtx h]; rfl

lemma probe_mtx₁ (c) (v : CV (X × Y)) : probe c (π₁ *ᵥ v) = (probe c v).1 :=
  probe_mtx lin_fst _ _
lemma probe_mtx₂ (c) (v : CV (X × Y)) : probe c (π₂ *ᵥ v) = (probe c v).2 :=
  probe_mtx lin_snd _ _

lemma probe_sum {ι : Type} (c) (s : Finset ι) (v : ι → CV X) :
    probe c (∑ i ∈ s, v i) = ∑ i ∈ s, probe c (v i) := by
  simp only [probe, Finset.smul_sum, dec_sum]

lemma probe_minus (c) (v : CV X) : probe (-c) v = -probe c v := by
  rw [probe, neg_smul, dec_neg]; rfl

lemma probe_ii (c) (v : CV X) : probe (c * ii * ii) v = -probe c v := by
  rw [mul_assoc, Complex.I_mul_I, mul_neg_one, probe_minus]

lemma probe_star (c : ℂ) (v : CV X) : probe c (star v) = probe (star c) v := by
  apply coords.injective
  ext i
  rw [probe, probe, coords_dec, coords_dec]
  change (c * star (v i)).re = (star c * v i).re
  rw [← star_star c, ← star_mul', Complex.star_def, Complex.conj_re, starRingEnd_self_apply]

lemma mtxn_ext {ι κ : Type} [Fintype κ] {A B : Matrix ι κ ℂ}
    (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B := by
  classical
  exact Matrix.ext_of_mulVec_single fun _ => h _

end Probe

/-! ## Parameter at a frequency -/

def Pixel := Backdrop × V 3 × (Bool → LongValue)
cefe_inst Pixel as Backdrop × V 3 × (Bool → LongValue)

def Canvas.pixel (c : Canvas) (t : ℝ) (z : PS 3) : Pixel :=
  (c.slice t z.1, z.2, fun σ => signedLong c.long σ z.1 z.2)

namespace Pixel

variable (p : Pixel)

def b := p.1
def ξ := p.2.1
def long := p.2.2
def m := p.b.cof
def r := rad p.ξ
def unit := p.r⁻¹ • p.ξ
def φ (σ) := phi p.m σ p.ξ
def t (σ) := size p.m σ p.ξ
def n (σ) := normal p.m σ p.ξ
def k (σ) := root p.m σ p.ξ

structure Ok : Prop where
  frame : TimeFrame p.m
  ne : p.ξ ≠ 0

structure Valid : Prop where
  regular : p.b.Regular
  ne : p.ξ ≠ 0

def change (b' : Backdrop) : Pixel := (b',p.2)

/-- Tilt the background lower fields, in particular the coframe.
The new background is just a convenient argument for wave formulas.
It needn't satisfy the background requirements. -/
def tilt (l : Low) : Pixel :=
  p.change (Add.add p.b.bg (l.I,l.U,0), p.b.2)

lemma tilt_m (l) : (p.tilt l).m = p.m + l.cof := rfl

lemma tilt_zero : p.tilt 0 = p := by
  unfold tilt
  change p.change (p.b.bg + 0,_) = _
  rw [add_zero]; rfl

def scale (s : ℝ) : Pixel :=
  (p.b,s • p.ξ,s⁻¹ • p.long)

def rev : Pixel :=
  (p.b,-p.ξ,fun σ => -p.long (!σ))

lemma scale_r {s : ℝ} (hs : 0 < s) : (p.scale s).r = s * p.r := by
  change rad (s • p.ξ) = _
  rw [rad_smul, abs_of_pos hs]; rfl

lemma scale_unit {s : ℝ} (hs : 0 < s) : (p.scale s).unit = p.unit := by
  rw [unit, scale_r p hs, mul_inv_rev, mul_smul]
  exact congrArg _ (inv_smul_smul₀ hs.ne' p.ξ)

lemma rev_r : p.rev.r = p.r := rad_neg _
lemma rev_unit : p.rev.unit = -p.unit := by rw [unit, rev_r]; exact smul_neg _ p.ξ

lemma tilt_scale (l s) : (p.scale s).tilt l = (p.tilt l).scale s := rfl

lemma k_eq (σ) : p.k σ = join (p.φ σ) p.ξ := root_join ..

section
variable (σ : Bool)

lemma scale_φ {s : ℝ} (hs : 0 < s) : (p.scale s).φ σ = s * p.φ σ :=
  phi_scale _ _ _ hs.le

lemma scale_t {s : ℝ} (hs : 0 < s) : (p.scale s).t σ = s * p.t σ :=
  size_scale _ _ _ hs.le

lemma scale_n {s : ℝ} (hs : 0 < s) : (p.scale s).n σ = p.n σ :=
  normal_scale _ _ _ hs

lemma scale_k {s : ℝ} (hs : 0 < s) : (p.scale s).k σ = s • p.k σ :=
  root_scale _ _ _ hs.le

lemma rev_φ : p.rev.φ (!σ) = -p.φ σ := phi_reverse ..
lemma rev_t : p.rev.t (!σ) = -p.t σ := size_reverse ..
lemma rev_n : p.rev.n (!σ) = p.n σ := normal_reverse ..
lemma rev_k : p.rev.k (!σ) = -p.k σ := root_reverse ..

end

section
variable {p}
namespace Ok
variable (h : p.Ok)
include h

lemma pos : 0 < p.r := rad_pos_iff.mpr h.ne

lemma size (σ) : p.t σ ≠ 0 := size_ne h.frame h.ne
lemma normal (σ) : dot (p.n σ) (p.n σ) = 1 := normal_unit h.frame h.ne
lemma freq (σ) : Wave.freq p.m (p.t σ) (p.n σ) = p.k σ := freq_eq h.frame h.ne
lemma tail_freq (σ) : tail (Wave.freq p.m (p.t σ) (p.n σ)) = p.ξ :=
  (congrArg tail (h.freq σ)).trans (tail_root ..)
lemma gap (σ) : p.φ σ - p.φ (!σ) ≠ 0 := sub_ne_zero.mpr (gap_ne h.frame h.ne)

lemma scale {s : ℝ} (hs : 0 < s) : (p.scale s).Ok := ⟨h.frame, smul_ne_zero hs.ne' h.ne⟩
lemma rev : p.rev.Ok := ⟨h.frame, neg_ne_zero.mpr h.ne⟩

end Ok

namespace Valid
variable (h : p.Valid)
include h

lemma ok : p.Ok := ⟨h.regular.frame,h.ne⟩
lemma adapt : Adapt p.m := ⟨h.ok.frame,h.regular.adapted⟩

lemma other_t [FeedbackAPI] (σ) : p.t (!σ) = -p.t σ := size_other h.adapt h.ne
lemma other_n [FeedbackAPI] (σ) : p.n (!σ) = -p.n σ := normal_other h.adapt h.ne

lemma scale {s : ℝ} (hs : 0 < s) : (p.scale s).Valid := ⟨h.regular,(h.ok.scale hs).ne⟩
lemma rev : p.rev.Valid := ⟨h.regular,h.ok.rev.ne⟩
end Valid
end

lemma lin_b : Lin b := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
lemma lin_ξ : Lin ξ := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
lemma lin_long (σ) : Lin (fun p : Pixel => p.long σ) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
lemma lin_m : Lin m := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {z : X}
  {f : X → Pixel} (df : ContDiffAt ℝ ∞ f z)
include df

lemma cd_tilt {l : X → Low} (dl : ContDiffAt ℝ ∞ l z) :
    ContDiffAt ℝ ∞ (fun y => (f y).tilt (l y)) z := by
  have hl : Lin (fun l : Low => ((l.I,l.U,0) : Raw)) :=
    (lin_fst.pair ((lin_fst.comp lin_snd).pair lin_zero))
  have := (((Backdrop.lin_bg.cd (lin_b.cd df)).add (hl.cd dl)).prodMk
    (lin_snd.cd (lin_b.cd df))).prodMk (lin_snd.cd df)
  exact this

variable (h : (f z).Ok)
include h

lemma cd_r : ContDiffAt ℝ ∞ (fun y => (f y).r) z :=
  (contDiffAt_rad h.ne).comp z (lin_ξ.cd df)

lemma cd_unit : ContDiffAt ℝ ∞ (fun y => (f y).unit) z :=
  ((cd_r df h).inv h.pos.ne').smul (lin_ξ.cd df)

lemma cd_φ (σ) : ContDiffAt ℝ ∞ (fun y => (f y).φ σ) z :=
  cd_phi σ (lin_m.cd df) (lin_ξ.cd df) h.frame h.ne

lemma cd_t (σ) : ContDiffAt ℝ ∞ (fun y => (f y).t σ) z :=
  cd_size σ (lin_m.cd df) (lin_ξ.cd df) h.frame h.ne

lemma cd_n (σ) : ContDiffAt ℝ ∞ (fun y => (f y).n σ) z :=
  cd_normal σ (lin_m.cd df) (lin_ξ.cd df) h.frame h.ne

lemma cd_k (σ) : ContDiffAt ℝ ∞ (fun y => (f y).k σ) z :=
  cd_root σ (lin_m.cd df) (lin_ξ.cd df) h.frame h.ne

end

/-! ## Unpacking complex amplitudes -/

def shade (c : ℂ) (v : CV State) : State :=
  (p.r⁻¹ • (probe c v).1, (probe (c * -ii) v).2)

def atLo : MatC State State := mtx fun x => (x.1,0)
def atHi : MatC State State := mtx fun x => (0,x.2)

def color : MatC State State := p.r • atLo + ii • atHi
def strip : MatC State State := p.r⁻¹ • atLo + -ii • atHi

lemma shade_ext {p : Pixel} (h : p.Ok) {u v : CV State} (e : ∀ c, p.shade c u = p.shade c v) : u = v := by
  refine probe_ext fun c => Prod.ext
    (smul_right_injective _ (inv_ne_zero h.pos.ne') (congrArg Prod.fst (e c))) ?_
  have := congrArg Prod.snd (e (c*ii))
  simpa only [shade, mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, mul_one] using this

lemma probe_atLo (c) (v) : probe c (atLo *ᵥ v) = ((probe c v).1,0) :=
  probe_mtx (lin_fst.pair lin_zero) ..
lemma probe_atHi (c) (v) : probe c (atHi *ᵥ v) = (0,(probe c v).2) :=
  probe_mtx (lin_zero.pair lin_snd) ..

lemma probe_strip (c) (v) : probe c (p.strip *ᵥ v) = p.shade c v := by
  rw [strip, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, probe_add,
    probe_smul, probe_csmul, probe_atLo, probe_atHi]
  exact Prod.ext (add_zero _) ((congrArg (· + _) (smul_zero _)).trans (zero_add _))

lemma probe_color (c) (v) :
    probe c (p.color *ᵥ v) = (p.r • (probe c v).1, (probe (c * ii) v).2) := by
  rw [color, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, probe_add,
    probe_smul, probe_csmul, probe_atLo, probe_atHi]
  exact Prod.ext (add_zero _) ((congrArg (· + _) (smul_zero _)).trans (zero_add _))

lemma shade_color {p : Pixel} (h : p.Ok) (c) (v) :
    p.shade c (p.color *ᵥ v) = probe c v := by
  rw [shade, probe_color, probe_color, inv_smul_smul₀ h.pos.ne', mul_assoc, neg_mul,
    Complex.I_mul_I, neg_neg, mul_one]

lemma shade_zero (c) : p.shade c 0 = 0 := by rw [← probe_strip, Matrix.mulVec_zero, probe_zero]

lemma shade_add (c u v) : p.shade c (u + v) = p.shade c u + p.shade c v := by
  simp only [← probe_strip, Matrix.mulVec_add, probe_add]

lemma shade_neg (c u) : p.shade c (-u) = -p.shade c u := by
  simp only [← probe_strip, Matrix.mulVec_neg, probe_neg]

lemma shade_sub (c u v) : p.shade c (u - v) = p.shade c u - p.shade c v := by
  simp only [← probe_strip, Matrix.mulVec_sub, probe_sub]

lemma shade_smul (c) (s : ℝ) (u) : p.shade c (s • u) = s • p.shade c u := by
  simp only [← probe_strip, Matrix.mulVec_smul, probe_smul]

lemma shade_csmul (c s : ℂ) (u) : p.shade c (s • u) = p.shade (c*s) u := by
  simp only [← probe_strip, Matrix.mulVec_smul, probe_csmul]

lemma shade_minus (c u) : p.shade (-c) u = -p.shade c u := by
  simp only [← probe_strip, probe_minus]

lemma shade_ii (c u) : p.shade (c*ii*ii) u = -p.shade c u := by
  rw [mul_assoc, Complex.I_mul_I, mul_neg_one, shade_minus]

lemma shade_scale {s : ℝ} (hs : 0 < s) (c v) :
    (p.scale s).shade c v = (s⁻¹ • (p.shade c v).1,(p.shade c v).2) := by
  rw [shade, scale_r p hs, mul_inv, mul_smul]
  rfl

lemma shade_rev (c v) :
    p.rev.shade c (star v) = ((p.shade (star c) v).1,-(p.shade (star c) v).2) := by
  rw [shade, rev_r, probe_star, probe_star,
    star_mul', star_neg, show star ii = -ii from Complex.conj_I, mul_neg, probe_minus]
  rfl

/-! ## Right and left readings -/

end Pixel

abbrev Voice := Pol × V 4

namespace Pixel
variable (p : Pixel) (rpl : Reply)

def pol (σ) := polAt p.m σ p.ξ

def a (σ) := aWave p.m σ p.ξ

def u (σ) := uWave p.m p.b.bg.I σ p.ξ (p.long σ)

def left (σ) := Wave.left p.m (p.t σ) (p.n σ)

def polar (σ : Bool) (v : Voice) : Voice := (p.pol σ v.1,v.2)

def mo (σ : Bool) (w : V 4) := rpl.mo p.m (p.k σ) w

def waveLow (σ : Bool) (v : Voice) : Low := (0,p.u σ v.1,v.2)
def waveHigh (σ : Bool) (v : Voice) : HighFields := (0,p.a σ v.1,p.mo rpl σ v.2)

def playR (σ : Bool) (v : Voice) : State :=
  ((p.waveLow σ v).spatial,(p.waveHigh rpl σ v).spatial)

def listenAux (σ : Bool) (w m : V 4) :=
  (p.φ σ - p.φ (!σ))⁻¹ • rpl.unbase p.m (m - p.mo rpl (!σ) w)

def listenR (σ : Bool) (s : State) : Voice :=
  (p.left σ s.2.a, p.listenAux rpl σ s.1.potential s.2.momentum)

def play (σ : Bool) : MatC Voice State :=
  p.color * mtx (p.playR rpl σ)

def listen (σ : Bool) : MatC State Voice :=
  mtx (p.listenR rpl σ) * p.strip

def wave (σ : Bool) : MatC State State :=
  p.play rpl σ * p.listen rpl σ

section
variable (σ : Bool)

lemma lin_pol [LiftAPI] : Lin (p.pol σ) := lin_polAt ..
lemma lin_polar [LiftAPI] : Lin (p.polar σ) :=
  ((lin_pol p σ).comp lin_fst).pair lin_snd

lemma lin_a [LiftAPI] : Lin (p.a σ) := lin_aWave ..
lemma lin_u [LiftAPI] : Lin (p.u σ) := lin_uWave ..

lemma lin_left [FeedbackAPI] : Lin (p.left σ) := FeedbackAPI.linear_left ..
lemma lin_mo : Lin (p.mo rpl σ) := (rpl.bi_mo _).right _

lemma lin_waveLow [LiftAPI] : Lin (p.waveLow σ) :=
  lin_zero.pair (((p.lin_u σ).comp lin_fst).pair lin_snd)

lemma lin_waveHigh [LiftAPI] : Lin (p.waveHigh rpl σ) :=
  lin_zero.pair (((p.lin_a σ).comp lin_fst).pair ((p.lin_mo rpl σ).comp lin_snd))

lemma lin_playR [LiftAPI] : Lin (p.playR rpl σ) := by
  have h₁ : Lin Low.spatial := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have h₂ : Lin HighFields.spatial := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  exact (h₁.comp (p.lin_waveLow σ)).pair (h₂.comp (p.lin_waveHigh rpl σ))

variable {rpl} (hr : rpl.Law)
include hr

lemma lin_listenAux : Lin (Function.uncurry (p.listenAux rpl σ)) := by
  have := ((hr.lin_unbase p.m).comp (lin_snd.sub ((p.lin_mo rpl (!σ)).comp lin_fst))).smul
    (p.φ σ - p.φ (!σ))⁻¹
  exact this

lemma lin_listenR [FeedbackAPI] : Lin (p.listenR rpl σ) := by
  have hc : Lin (fun s : State => s.2.a) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hd : Lin (fun s : State => (s.1.potential,s.2.momentum)) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have := ((p.lin_left σ).comp hc).pair ((p.lin_listenAux σ hr).comp hd)
  exact this

lemma probe_listen [FeedbackAPI] (c v) :
    probe c (p.listen rpl σ *ᵥ v) = p.listenR rpl σ (p.shade c v) := by
  rw [listen, ← Matrix.mulVec_mulVec, probe_mtx (p.lin_listenR σ hr), probe_strip]

end

lemma mo_sub (σ τ w) :
    p.mo rpl σ w - p.mo rpl τ w = (p.φ σ - p.φ τ) • rpl.base p.m w :=
  rpl.mo_sub ..

section
variable {p}
namespace Ok
variable (h : p.Ok)
include h

lemma pol_idem [LiftAPI] (σ v) : p.pol σ (p.pol σ v) = p.pol σ v :=
  polAt_idem h.frame h.ne v
lemma a_pol [LiftAPI] (σ v) : p.a σ (p.pol σ v) = p.a σ v :=
  aWave_pol h.frame h.ne v
lemma u_pol [LiftAPI] (σ v) : p.u σ (p.pol σ v) = p.u σ v :=
  uWave_pol h.frame h.ne v

lemma playR_polar [LiftAPI] (σ v) :
    p.playR rpl σ (p.polar σ v) = p.playR rpl σ v := by
  simp only [playR, waveLow, waveHigh, polar, h.u_pol, h.a_pol]

lemma shade_play [LiftAPI] (σ c v) :
    p.shade c (p.play rpl σ *ᵥ v) = p.playR rpl σ (probe c v) := by
  rw [play, ← Matrix.mulVec_mulVec, shade_color h, probe_mtx (p.lin_playR rpl σ)]

lemma pol_left [FeedbackAPI] (σ x) : p.pol σ (p.left σ x) = p.left σ x :=
  FeedbackAPI.tt_left _ _ (h.normal σ) _

lemma polar_listenR [FeedbackAPI] (σ s) :
    p.polar σ (p.listenR rpl σ s) = p.listenR rpl σ s :=
  Prod.ext (h.pol_left σ _) rfl

variable {rpl} (hr : rpl.Law)
include hr

lemma listenAux_mo (σ w) :
    p.listenAux rpl σ w (p.mo rpl σ w) = w := by
  rw [listenAux, mo_sub, (hr.lin_unbase _).map_smul, hr.left_inv h.frame, inv_smul_smul₀ (h.gap _)]

lemma listenAux_zero (σ w m) :
    p.listenAux rpl σ w m = 0 ↔ m = p.mo rpl (!σ) w := by
  have hu : Function.Injective (rpl.unbase p.m) :=
    Function.LeftInverse.injective (hr.right_inv h.frame)
  rw [listenAux, smul_eq_zero, or_iff_right (inv_ne_zero (h.gap σ)),
    ← (hr.lin_unbase p.m).zero, hu.eq_iff, sub_eq_zero]

lemma aux_zero (s : State) (silent : ∀ σ, p.listenR rpl σ s = 0) :
    s.1.potential = 0 ∧ s.2.momentum = 0 := by
  have hp (σ) : p.listenAux rpl σ s.1.potential s.2.momentum = 0 :=
    congrArg Prod.snd (silent σ)
  have hm : s.2.momentum = p.mo rpl true s.1.potential :=
    (h.listenAux_zero hr false ..).mp (hp false)
  have hw : s.1.potential = 0 := by
    have := hp true
    rwa [hm, h.listenAux_mo hr] at this
  exact ⟨hw, by rw [hm, hw, (p.lin_mo ..).zero]⟩

end Ok

namespace Valid
variable (h : p.Valid) [FeedbackAPI]
include h

lemma left_a (σ v) : p.left σ (tail (p.a σ v)) = p.pol σ v :=
  FeedbackAPI.left_wave h.adapt (h.ok.size σ) (h.ok.normal σ) _

lemma left_other (σ v) : p.left σ (tail (p.a (!σ) v)) = 0 := by
  change p.left σ (tail (waveA p.m (p.t (!σ)) (p.n (!σ)) v)) = 0
  rw [h.other_t, h.other_n]
  exact FeedbackAPI.left_other h.adapt (h.ok.size σ) (h.ok.normal σ) _

variable {rpl} (hr : rpl.Law)
include hr

lemma listenR_play (σ v) :
    p.listenR rpl σ (p.playR rpl σ v) = p.polar σ v :=
  Prod.ext (h.left_a σ _) (h.ok.listenAux_mo hr σ _)

lemma listenR_other (σ v) :
    p.listenR rpl σ (p.playR rpl (!σ) v) = 0 :=
  Prod.ext (h.left_other σ _) ((h.ok.listenAux_zero hr σ ..).mpr rfl)

variable [LiftAPI]

lemma listen_play (σ) :
    p.listen rpl σ * p.play rpl σ = mtx (p.polar σ) := by
  refine mtxn_ext fun v => probe_ext fun c => ?_
  rw [← Matrix.mulVec_mulVec, p.probe_listen _ hr, h.ok.shade_play, h.listenR_play hr,
    probe_mtx (p.lin_polar σ)]

lemma listen_other (σ) : p.listen rpl σ * p.play rpl (!σ) = 0 := by
  refine mtxn_ext fun v => probe_ext fun c => ?_
  rw [← Matrix.mulVec_mulVec, p.probe_listen _ hr, h.ok.shade_play, h.listenR_other hr,
    Matrix.zero_mulVec, probe_zero]

lemma listen_wave (σ) :
    p.listen rpl σ * p.wave rpl σ = p.listen rpl σ := by
  rw [wave, ← Matrix.mul_assoc, h.listen_play hr]
  refine mtxn_ext fun v => probe_ext fun c => ?_
  rw [← Matrix.mulVec_mulVec, probe_mtx (p.lin_polar σ), p.probe_listen _ hr,
    h.ok.polar_listenR]

lemma wave_play (σ) :
    p.wave rpl σ * p.play rpl σ = p.play rpl σ := by
  rw [wave, Matrix.mul_assoc, h.listen_play hr]
  refine mtxn_ext fun v => shade_ext h.ok fun c => ?_
  rw [← Matrix.mulVec_mulVec, h.ok.shade_play, probe_mtx (p.lin_polar σ), h.ok.playR_polar,
    h.ok.shade_play]

lemma listen_zero {σ τ} (ne : σ ≠ τ) : p.listen rpl σ * p.wave rpl τ = 0 := by
  rw [show τ = !σ by cases σ <;> cases τ <;> simp_all,
    wave, ← Matrix.mul_assoc, h.listen_other hr, Matrix.zero_mul]

end Valid
end

lemma play_enc [LiftAPI] (σ v) :
    p.play rpl σ *ᵥ enc v =
      let s := p.playR rpl σ v
      p.r • enc ((s.1,0) : State) + ii • enc ((0,s.2) : State) := by
  rw [play, ← Matrix.mulVec_mulVec, mtx_enc (p.lin_playR ..), color, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, atLo, atHi, mtx_enc (lin_fst.pair lin_zero),
    mtx_enc (lin_zero.pair lin_snd)]

lemma play_grav [LiftAPI] (σ v) :
    p.play rpl σ *ᵥ enc (v, (0 : V 4)) =
      lifted p.m p.b.bg.I σ p.ξ (p.long σ) v := by
  simp only [play_enc, playR, waveLow, waveHigh, (p.lin_mo ..).zero]
  rfl

/-! ## Homogeneity -/

section
variable (σ : Bool) {s : ℝ} (hs : 0 < s)
include hs

lemma scale_pol : (p.scale s).pol σ = p.pol σ :=
  polAt_scale _ _ _ hs

lemma scale_a (v) : (p.scale s).a σ v = s • p.a σ v := aWave_scale _ _ _ hs v
lemma scale_u (v) : (p.scale s).u σ v = p.u σ v := uWave_scale _ _ _ _ _ hs v

lemma scale_left [FeedbackAPI] (x) :
    (p.scale s).left σ x = s⁻¹ • p.left σ x := by
  rw [left, scale_t p σ hs, scale_n p σ hs, FeedbackAPI.left_scale _ hs.ne']
  rfl

lemma scale_mo (w) : (p.scale s).mo rpl σ w = s • p.mo rpl σ w := by
  rw [mo, scale_k p σ hs, ((rpl.bi_mo _).left _).map_smul]
  rfl

lemma scale_waveLow (v) :
    (p.scale s).waveLow σ v = p.waveLow σ v := by rw [waveLow, p.scale_u σ hs]; rfl

lemma scale_waveHigh (v) :
    (p.scale s).waveHigh rpl σ v = s • p.waveHigh rpl σ v := by
  rw [waveHigh, p.scale_a σ hs, p.scale_mo rpl σ hs]
  exact Prod.ext (smul_zero _).symm rfl

lemma scale_play [LiftAPI] : (p.scale s).play rpl σ = s • p.play rpl σ := by
  apply mat_ext
  intro v
  rw [Matrix.smul_mulVec, play_enc, play_enc, scale_r p hs]
  simp only [playR, p.scale_waveLow σ hs, p.scale_waveHigh rpl σ hs]
  have e (x : HighFields) :
      ((0,(s • x).spatial) : State) = s • ((0,x.spatial) : State) :=
    Prod.ext (smul_zero _).symm rfl
  rw [e, enc_smul, smul_add, mul_smul, smul_comm ii]

lemma scale_listenAux (w mome) :
    (p.scale s).listenAux rpl σ (s⁻¹ • w) mome = s⁻¹ • p.listenAux rpl σ w mome := by
  rw [listenAux, scale_φ p _ hs, scale_φ p _ hs, ← mul_sub,
    scale_mo p rpl _ hs, (p.lin_mo ..).map_smul, smul_inv_smul₀ hs.ne', mul_inv, mul_smul]
  rfl

variable {rpl} (hr : rpl.Law) [FeedbackAPI]
include hr

lemma scale_listen : (p.scale s).listen rpl σ = s⁻¹ • p.listen rpl σ := by
  refine mtxn_ext fun v => probe_ext fun c => ?_
  rw [Matrix.smul_mulVec, probe_smul, probe_listen _ _ hr, probe_listen _ _ hr, shade_scale p hs]
  exact Prod.ext (p.scale_left σ hs _) (p.scale_listenAux rpl σ hs _ _)

lemma scale_wave [LiftAPI] : (p.scale s).wave rpl σ = p.wave rpl σ := by
  rw [wave, p.scale_play rpl σ hs, p.scale_listen σ hs hr, Matrix.smul_mul, Matrix.mul_smul,
    smul_inv_smul₀ hs.ne']
  rfl

end

section
variable (σ : Bool)

lemma rev_pol : p.rev.pol (!σ) = p.pol σ := polAt_reverse ..
lemma rev_a (v) : p.rev.a (!σ) v = -p.a σ v := aWave_reverse ..
lemma rev_u (v) : p.rev.u (!σ) v = p.u σ v := by
  have hl : p.rev.long (!σ) = -p.long σ := by cases σ <;> rfl
  rw [u, hl]
  exact uWave_reverse ..

lemma rev_left [FeedbackAPI] (x) :
    p.rev.left (!σ) x = -p.left σ x := by
  rw [left, rev_t, rev_n, ← neg_one_mul,
    FeedbackAPI.left_scale _ (neg_ne_zero.mpr one_ne_zero), inv_neg, inv_one, neg_one_smul]
  rfl

end

/-! ## Smoothness -/

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {z : X}
  {f : X → Pixel} (σ : Bool) (df : ContDiffAt ℝ ∞ f z) (h : (f z).Ok)
include df h

lemma cd_color : ContDiffAt ℝ ∞ (fun y => (f y).color) z :=
  ((cd_r df h).smul contDiffAt_const).add contDiffAt_const

lemma cd_strip : ContDiffAt ℝ ∞ (fun y => (f y).strip) z :=
  (((cd_r df h).inv h.pos.ne').smul contDiffAt_const).add contDiffAt_const

lemma cd_a [LiftAPI] {v : X → Pol} (dv : ContDiffAt ℝ ∞ v z) :
    ContDiffAt ℝ ∞ (fun y => (f y).a σ (v y)) z :=
  cd_aWave σ (lin_m.cd df) (lin_ξ.cd df) h.frame h.ne dv

lemma cd_u [LiftAPI] {v : X → Pol} (dv : ContDiffAt ℝ ∞ v z) :
    ContDiffAt ℝ ∞ (fun y => (f y).u σ (v y)) z := by
  have hl : Lin (fun p : Pixel => p.b.bg.I) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  exact cd_uWave σ (lin_m.cd df) (hl.cd df) (lin_ξ.cd df) ((lin_long σ).cd df) h.frame h.ne dv

lemma cd_left [FeedbackAPI] {x : X → MaxA} (dx : ContDiffAt ℝ ∞ x z) :
    ContDiffAt ℝ ∞ (fun y => (f y).left σ (x y)) z := by
  have hcd := FeedbackAPI.cd_left ∞ ((f z).m,(f z).t σ,(f z).n σ,x z) h.frame.det (h.size σ)
  have := hcd.comp z ((lin_m.cd df).prodMk ((cd_t df h σ).prodMk ((cd_n df h σ).prodMk dx)))
  dsimp only [Function.comp_def] at this
  exact this

variable {rpl} (hr : rpl.Law)
include hr

lemma cd_mo {w : X → V 4} (dw : ContDiffAt ℝ ∞ w z) :
    ContDiffAt ℝ ∞ (fun y => (f y).mo rpl σ (w y)) z :=
  hr.cd_mo (lin_m.cd df) h.frame (cd_k df h σ) dw

lemma cd_listenAux {w mome : X → V 4} (dw : ContDiffAt ℝ ∞ w z)
    (dm : ContDiffAt ℝ ∞ mome z) :
    ContDiffAt ℝ ∞ (fun y => (f y).listenAux rpl σ (w y) (mome y)) z :=
  (((cd_φ df h σ).sub (cd_φ df h _)).inv (h.gap σ)).smul
    (hr.cd_unbase (lin_m.cd df) h.frame (dm.sub (cd_mo (!σ) df h hr dw)))

lemma cd_play [LiftAPI] :
    ContDiffAt ℝ ∞ (fun y => (f y).play rpl σ) z := by
  refine cd_mul (cd_color df h) (cd_mtx fun v => ?_)
  have d₁ : ContDiffAt ℝ ∞ (fun y => (f y).waveLow σ v) z :=
    contDiffAt_const.prodMk ((cd_u σ df h contDiffAt_const).prodMk contDiffAt_const)
  have d₂ : ContDiffAt ℝ ∞ (fun y => (f y).waveHigh rpl σ v) z :=
    contDiffAt_const.prodMk ((cd_a σ df h contDiffAt_const).prodMk
      (cd_mo σ df h hr contDiffAt_const))
  have h₁ : Lin Low.spatial := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have h₂ : Lin HighFields.spatial := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  exact (h₁.cd d₁).prodMk (h₂.cd d₂)

lemma cd_listen [FeedbackAPI] :
    ContDiffAt ℝ ∞ (fun y => (f y).listen rpl σ) z := by
  refine cd_mul (cd_mtx fun s => ?_) (cd_strip df h)
  exact (cd_left σ df h contDiffAt_const).prodMk
    (cd_listenAux σ df h hr contDiffAt_const contDiffAt_const)

lemma cd_wave [LiftAPI] [FeedbackAPI] :
    ContDiffAt ℝ ∞ (fun y => (f y).wave rpl σ) z :=
  cd_mul (cd_play σ df h hr) (cd_listen σ df h hr)
end
end Pixel

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F
