module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Clip
public import OAI.Analysis.AsymptoticField.PlanarIsometry.Calculus
public import OAI.Analysis.AsymptoticField.VectorOps
public import OAI.Analysis.AsymptoticField.Length
public import OAI.Analysis.AsymptoticField.VectorIdentities
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.BoxCoordinateEstimates
import OAI.Analysis.AsymptoticField.TwoSidedCutoffs
import OAI.Analysis.AsymptoticField.Flow.Quantitative
import OAI.Analysis.AsymptoticField.Flow.Chart

/-!
# Elementary fields for the trim bracket

On the disk neighborhoods (Fog × Deck in normalized coordinates),
we need three kinds of motions; realize them by compactly supported
solenoidal fields, at unit width with unit cost. Results:
* `flame_swirl`, `rotor`: twist at angular speed |u|² (horizontal coordinate u).
* `kick_flame`, `pt_kick`, `kick_slide`: horizontal translation and vertical shear.

The twist will play a particular double role.

The same field generates both the low step and the accumulated twist.
Normalized horizontal unit `C`. Angular coefficients of the field
are in radians; we divide by `τ` in acting by `O2`.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Flow
open OAI.Analysis.AsymptoticField.PlanarIsometry
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Tip.PrescribedStep.Lathe

open Analysis.AsymptoticField Set Function Filter Metric
open scoped FastCol Topology

variable [Scale]

section

/-! ### Disk neighborhoods and radial cutoff -/

abbrev τ : 𝓡 := 2 * cpi

theorem norm_tau : ‖τ‖ = 1 := by rw [norm_mul, norm_cpi, norm_ofNat_col, one_mul]
theorem tau_ne : τ ≠ 0 := norm_ne_zero_iff.mp (norm_tau.symm ▸ one_ne_zero)

/-- Working near the disks. -/
def Deck (b : Bool) (z : 𝓡) := ‖z - guideZ b‖ < 1

def Fog (u : AsymptoticVector2) := ∃ x, x ⬝ᵥ x ≤ 1 ∧ ‖u - x‖ < 1

variable {C : 𝓡} {u : AsymptoticVector2} {b : Bool} {z : 𝓡}

def pt (C : 𝓡) (u : AsymptoticVector2) (z : 𝓡) := mk3 (C • u) z

theorem act_pt (C u z) (g : O2) : g.act (pt C u z) = pt C (g.act2 u) z := by
  simp only [pt, g.act_apply, hor_mk3, mk3_two, map_smul]

theorem deck (b : Bool) : Deck b (guideZ b) := by simp [Deck]

theorem Deck.add (h : Deck b z) {t} (s : ‖t‖ < 1) : Deck b (z + t) := by
  unfold Deck
  rw [add_sub_right_comm]
  exact um_add_lt h s

private theorem Deck.gap (h : Deck b z) : |z - guideZ b| ≤ topZ :=
  (col_abs_lt topZ_pos.le ((show ‖z - guideZ b‖ < 1 from h).trans_eq norm_topZ.symm)).le

theorem Deck.size (h : Deck b z) : |z| ≤ 2 := by
  rw [← sub_add_cancel z (guideZ b)]
  exact (abs_add_le ..).trans
    ((add_le_add h.gap (Turn.abs_guide b).le).trans (by norm_num [topZ]))

theorem fog (h : u ⬝ᵥ u ≤ 1) : Fog u := ⟨_, h, by simp⟩

theorem Fog.add (h : Fog u) {v} (s : ‖v‖ < 1) : Fog (u + v) := by
  obtain ⟨x, h, m⟩ := h
  refine ⟨x, h, ?_⟩
  rw [add_sub_right_comm]
  exact um_add_lt m s

theorem Fog.rotate (h : Fog u) (g : O2) : Fog (g.act2 u) := by
  obtain ⟨x, h, m⟩ := h
  exact ⟨g.act2 x, by rwa [g.dotProduct_act2], by rwa [← map_sub, g.norm_act2]⟩

theorem Fog.size (h : Fog u) : clen u ≤ 2 := by
  obtain ⟨x, h, m⟩ := h
  rw [← sub_add_cancel u x, ← (one_add_one_eq_two : (1 : 𝓡) + 1 = 2)]
  refine (clen_add_le ..).trans (add_le_add
    (col_lt zero_le_one (by rwa [norm_clen, norm_one])).le ?_)
  exact (sq_le_sq₀ (clen_nonneg x) zero_le_one).mp (by rwa [sq_clen, one_pow])

theorem Fog.norm (h : Fog u) : ‖u‖ ≤ 1 := by
  simpa only [norm_clen, norm_ofNat_col] using norm_mono (clen_nonneg u) h.size

def radius (C : 𝓡) : 𝓡 := 8 + 4 * C^2

theorem one_radius (C) : 1 ≤ radius C :=
  le_add_of_le_of_nonneg (by norm_num) (by positivity)

theorem norm_radius (c : ‖C‖ = 1) : ‖radius C‖ ≤ 1 :=
  um_add (norm_ofNat_col ..).le (by rw [norm_mul, norm_ofNat_col, norm_pow, c, one_pow, one_mul])

abbrev mask (C : 𝓡) := rCut (d := 3) (radius C) 1

variable {x : AsymptoticVector3}

theorem mask_rotate (g : O2) : mask C (g.act x) = mask C x := by simp [mask, rCut]

private theorem continuous_dot : Continuous (fun x : AsymptoticVector3 => x ⬝ᵥ x) := by
  unfold dotProduct; fun_prop

theorem mask_pt (h : Fog u) (d : Deck b z) :
    ∀ᶠ y in 𝓝 (pt C u z), mask C y = 1 := by
  have hm : pt C u z ⬝ᵥ pt C u z < radius C - 1 := by
    rw [pt, dotProduct_mk3, ← sq_clen, clen_smul, mul_pow, sq_abs]
    refine (add_le_add (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (clen_nonneg u) h.size _) (sq_nonneg C))
      (show z * z ≤ 2^2 from ?_)).trans_lt ?_
    · rw [← sq]
      exact sq_le_sq.mpr (d.size.trans (le_abs_self _))
    · unfold radius; linarith only
  exact (continuous_dot.continuousAt.eventually (gt_mem_nhds hm)).mono
    fun _ hy => rCut_one (by rw [one_mul]; exact hy.le)

theorem mask_out (h : radius C < clen x) : ∀ᶠ y in 𝓝 x, mask C y = 0 := by
  have h' : radius C < x ⬝ᵥ x := by
    rw [← sq_clen]
    exact h.trans_le (le_self_pow₀ ((one_radius C).trans h.le) (by decide))
  exact (continuous_dot.continuousAt.eventually (lt_mem_nhds h')).mono
    fun _ hy => rCut_zero (by rw [one_mul]; exact hy.le)

theorem out (c : ‖C‖ = 1) (hx : 1 < ‖x‖) : radius C < clen x :=
  col_lt (clen_nonneg _) ((norm_radius c).trans_lt (by rwa [norm_clen]))

abbrev J {X Y : Type} {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    (f : X → Y) (x : X) (A := (1 : ℝ)) :=
  JetBound {v | ‖v‖ ≤ 1} f x A

theorem jmask (c : ‖C‖ = 1) (x) : J (mask C) x :=
  cjet_rCut (norm_radius c) zero_lt_one norm_one x

theorem jextent {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    {f : AsymptoticVector3 → Y} (c : ‖C‖ = 1)
    (jet : ∀ y, ‖y‖ ≤ 1 → J f y)
    (away : ∀ y, radius C < clen y → ∀ᶠ v in 𝓝 y, f v = 0) (y) :
    J f y := by
  rcases le_or_gt ‖y‖ 1 with hy | hy
  · exact jet y hy
  · exact (JetBound.zero zero_le_one).congr (away y (out c hy))

/-- Unit-width compact solenoidal field with cost A. -/
structure Flame (C : 𝓡) (A : ℝ) (v : Map3) : Prop where
  reg : Regular v
  jet x : J v x A
  support {x : AsymptoticVector3} : radius C < clen x → v x = 0
  sol x : cdiv univ v x = 0

namespace Flame

variable {v w : Map3} {A B : ℝ}

theorem mono (h : Flame C A v) (l : A ≤ B) : Flame C B v where
  reg := h.reg
  support := h.support
  sol := h.sol
  jet x := (h.jet x).mono l

theorem add (h : Flame C A v) (k : Flame C A w) : Flame C A (fun x => v x + w x) where
  reg := h.reg.add k.reg
  support g := by rw [h.support g, k.support g, add_zero]
  sol x := by rw [(h.reg.regAt univ_mem).cdiv_add (k.reg.regAt univ_mem), h.sol, k.sol, add_zero]
  jet x := (h.jet x).add_same (k.jet x)

theorem smul (h : Flame C A v) (s : 𝓡) : Flame C (‖s‖ * A) (fun x => s • v x) where
  reg := (RegularOn.const s).smul h.reg
  support g := by rw [h.support g, smul_zero]
  sol x := by rw [cdiv_smul_post, h.sol, smul_zero]
  jet x := (JetBound.const s).smul (h.jet x)

end Flame

/-! ### Twist -/

def phase (C : 𝓡) (x : AsymptoticVector3) :=
  mask C x * ((C⁻¹ • hor x) ⬝ᵥ (C⁻¹ • hor x))

def swirl (C : 𝓡) : Map3 := fun x => phase C x • O2.spin x

theorem phase_rotate (g : O2) : phase C (g.act x) = phase C x := by
  rw [phase, mask_rotate, g.hor_act, ← map_smul, g.dotProduct_act2, phase]

theorem phase_out (hx : radius C < clen x) : ∀ᶠ y in 𝓝 x, phase C y = 0 :=
  (mask_out hx).mono fun y hy => by rw [phase, hy, zero_mul]

theorem nz (c : ‖C‖ = 1) : C ≠ 0 := norm_ne_zero_iff.mp (c.symm ▸ one_ne_zero)

theorem phase_pt (c : ‖C‖ = 1) (h : Fog u) (d : Deck b z) : phase C (pt C u z) = u ⬝ᵥ u := by
  rw [phase, (mask_pt h d).self_of_nhds, pt, hor_mk3, inv_smul_smul₀ (nz c), one_mul]

theorem regular_phase (C) : Regular (phase C) := by
  apply (regular_rCut (radius C) 1).mul
  fun_prop

theorem jphase (c : ‖C‖ = 1) (x) : J (phase C) x :=
  jextent c (fun y hx => by
    have a := (JetBound.const C⁻¹).smul (CJet.hor (JetBound.id_box hx))
    exact ((jmask c y).mul (a.dot a)).mono (by simp [c])) (fun _ => phase_out) x

theorem flame_swirl (c : ‖C‖ = 1) : Flame C 1 (swirl C) := by
  have out' (y) (h : radius C < clen y) : ∀ᶠ v in 𝓝 y, swirl C v = 0 :=
    (phase_out h).mono fun v hv => by rw [swirl, hv, zero_smul]
  exact {
    reg := (regular_phase C).smul (RegularOn.id.clm _)
    jet := jextent c (fun y hy => (jphase c y).smul_one_right (CJet.spin (JetBound.id_box hy))) out'
    support h := (out' _ h).self_of_nhds
    sol := O2.cdiv_smul_spin (fun _ _ => phase_rotate _) }

/-- Angle in turns given the radial scalar. -/
def angle (k u : 𝓡) := (k * u) * τ⁻¹

def spin (C k : 𝓡) : Map3 := fun x => O2.rotate (angle k (phase C x)) x

theorem spin_zero (C) : spin C 0 = id := by funext x; simp [spin, angle]

theorem spin_add (s t : 𝓡) (x : AsymptoticVector3) :
    spin C (s + t) x = spin C s (spin C t x) := by
  simp only [spin, O2.rotate, phase_rotate, angle, add_mul, O2.proper_add, O2.mul_act]

theorem spin_left (k : 𝓡) : LeftInverse (spin C (-k)) (spin C k) := fun x => by
  rw [← spin_add, neg_add_cancel, spin_zero, id_eq]

theorem spin_right (k : 𝓡) : RightInverse (spin C (-k)) (spin C k) := fun x => by
  rw [← spin_add, add_neg_cancel, spin_zero, id_eq]

theorem spin_comm (k t) (x : AsymptoticVector3) :
    spin C k (O2.rotate t x) = O2.rotate t (spin C k x) := by
  simp only [spin, O2.rotate, phase_rotate, ← O2.mul_act, ← O2.proper_add]
  rw [add_comm]

def via (k : 𝓡) (u : AsymptoticVector2) : O2 := O2.proper (angle k (u ⬝ᵥ u))

theorem spin_pt (c : ‖C‖ = 1) (h : Fog u) (d : Deck b z) (k) :
    spin C k (pt C u z) = pt C ((via k u).act2 u) z := by
  rw [spin, phase_pt c h d, O2.rotate, act_pt, via]

theorem regular_spin_joint (C) : Regular (uncurry (spin C)) :=
  RegOn.rotate ((RegularOn.id.fst.mul ((regular_phase C).after RegularOn.id.snd)).mul
    (RegularOn.const τ⁻¹)) RegularOn.id.snd

theorem ode_spin (C k) (x : AsymptoticVector3) :
    HasDerivAt (fun t => spin C t x) (swirl C (spin C k x)) k := by
  have d : HasRegularDerivAlongAt k 1 (fun t => angle t (phase C x)) (phase C x * τ⁻¹) :=
    ((HasRegularDerivAlongAt.id.mul (.const (phase C x))).mul (.const τ⁻¹)).of_eq (by simp)
  have e : HasRegularDerivAlongAt k 1 (fun t => spin C t x) (swirl C (spin C k x)) :=
    (CDAt.rotate d (.const x)).of_eq (by
      rw [map_zero, add_zero, swirl, spin, O2.rotate, phase_rotate,
        mul_left_comm, mul_inv_cancel₀ tau_ne, mul_one])
  rw [← e.eqn, dirDerivWithin_univ]
  exact e.reg.diff.hasDerivAt

private theorem det_spin (c : ‖C‖ = 1) (k) (x : AsymptoticVector3) :
    (jacobianWithin univ (spin C k) x).det = 1 := by
  have h : CFlowChart (fun _ => swirl C) (spin C) univ univ :=
    RegOn.chart ((flame_swirl c).reg.after RegularOn.id.snd)
      ((regular_spin_joint C).mono (subset_univ _))
      isOpen_univ (fun _ _ _ _ => (ode_spin ..).hasDerivWithinAt)
  rw [h.det_eq ordConnected_univ (mem_univ x) (fun _ _ => (flame_swirl c).sol _)
    (mem_univ 0) (mem_univ k), spin_zero, jacobianWithin_id, Matrix.det_one]

theorem phase_span (c : ‖C‖ = 1) : Span 1 (phase C) :=
  Span.of_jet zero_lt_one (regular_phase C) (jphase c)

theorem phase_lip (c : ‖C‖ = 1) (x y) : ‖phase C x - phase C y‖ ≤ ‖x - y‖ := by
  simpa using ((phase_span c).mono inv_one.le).lip zero_lt_one
    (fun z => (jphase c z).norm) x y

theorem spin_span (c : ‖C‖ = 1) {r} (hr : 1 ≤ r) {k} (hk : ‖k‖ ≤ r) :
    Span r⁻¹ (spin C k) := by
  intro x q dq mq
  have d := ((phase_span c).mono (inv_le_one_of_one_le₀ hr)) x dq mq
  refine Disc.rotate (((Disc.const k).mul d).mul (.const τ⁻¹)) dq fun z hz => ?_
  unfold angle
  rw [← sub_mul, ← mul_sub, norm_mul, norm_inv, norm_tau, inv_one, mul_one, norm_mul]
  have u := um_trans_lt' (mem_ball_iff_norm.mp (mq z hz))
    (mem_ball_iff_norm.mp (mq 0 (by simp)))
  exact (mul_le_mul hk ((phase_lip c ..).trans u.le) (norm_nonneg _) (zero_le_one.trans hr)).trans
    (mul_inv_cancel₀ (zero_lt_one.trans_le hr).ne').le

theorem spin_pocket (c : ‖C‖ = 1) {r} (hr : 1 ≤ r) {k} (hk : ‖k‖ ≤ r) :
    Pocket r (spin C k) where
  reg := RegOn.rotate (((RegularOn.const k).mul (regular_phase C)).mul
    (RegularOn.const τ⁻¹)) RegularOn.id
  bijective := ⟨(spin_left k).injective, (spin_right k).surjective⟩
  det := det_spin c k
  span := spin_span c hr hk
  outside hx := by simp [spin, (phase_out (out c hx)).self_of_nhds, angle]

theorem rotor (c : ‖C‖ = 1) {r} (hr : 1 ≤ r) {k} (hk : ‖k‖ ≤ r) :
    Rotor r (spin C k) where
  toPocket := spin_pocket c hr hk
  rotates _ := ⟨_, rfl⟩
  commutes := spin_comm k
  back x y := by
    have h := (spin_pocket c hr (k := -k) (by rwa [norm_neg])).lip hr (spin C k x) (spin C k y)
    rwa [spin_left, spin_left] at h

end

/-!
### Compact translation and shear fields

In the marked disk neighborhoods, Hamiltonian fields realize the desired
horizontal translation and vertical shear, independently assigning
the shear for the two planes. Potentials here use just the first and third
coordinates as the Hamiltonian pair.
-/

/-- Coefficients: horizontal translation amount (normalized), vertical shear
linear functional (also in normalized horizontal coordinates). -/
abbrev Cue := 𝓡 × (Bool → AsymptoticVector2)

private def ham (p : AsymptoticVector3 → 𝓡) : Map3 := fun x =>
  dirDerivWithin univ (asymptoticUnitVec 0) p x • asymptoticUnitVec 2 -
    dirDerivWithin univ (asymptoticUnitVec 2) p x • asymptoticUnitVec 0

private theorem single {v : AsymptoticVector3 → 𝓡}
    (hv : Regular v) (i : Fin 3) (x : AsymptoticVector3) :
    cdiv univ (fun y => v y • asymptoticUnitVec i) x =
      dirDerivWithin univ (asymptoticUnitVec i) v x := by
  rw [(hv.regAt univ_mem).cdiv_smul ((RegularOn.const _).regAt univ_mem),
    cdiv_const, mul_zero, add_zero]

variable {C : 𝓡} {b : Bool} {u : AsymptoticVector2} {z : 𝓡}

private theorem ham_congr {p q : AsymptoticVector3 → 𝓡} {x} (e : p =ᶠ[𝓝 x] q) :
    ham p x = ham q x := by simp only [ham, dirDerivWithin_univ, e.fderiv_eq]

private theorem ham_zero {p : AsymptoticVector3 → 𝓡} {x} (e : p =ᶠ[𝓝 x] fun _ => 0) :
    ham p x = 0 := by rw [ham_congr e, ham, dirDerivWithin_const,
      dirDerivWithin_const, zero_smul, zero_smul, sub_self]

private theorem flame_ham {p : AsymptoticVector3 → 𝓡} (hp : Regular p) (jp : ∀ x, J p x)
    (away : ∀ x, radius C < clen x → ∀ᶠ y in 𝓝 x, p y = 0) :
    Flame C 1 (ham p) := by
  have d i := hp.cd uniqueDiffOn_univ (asymptoticUnitVec i)
  have r i (j : Fin 3) := (d i).smul (RegularOn.const (asymptoticUnitVec j))
  exact {
    reg := (r 0 2).sub (r 2 0)
    jet x := by
      have j i (k : Fin 3) :=
        ((jp x).cd (v := asymptoticUnitVec i) (norm_asymptoticUnitVec i).le).smul_one_right
          (JetBound.const_of (norm_asymptoticUnitVec k).le)
      exact (j 0 2).sub_same (j 2 0)
    support h := ham_zero (away _ h)
    sol x := by
      unfold ham
      rw [((r 0 2).regAt univ_mem).cdiv_sub ((r 2 0).regAt univ_mem),
        single (d 0), single (d 2), (hp.regAt univ_mem).dirDerivWithin_comm, sub_self] }

private def wick (C : 𝓡) (p : AsymptoticVector3 → 𝓡) :=
  ham (fun x => mask C x * p x)

private theorem wick_pt (p : AsymptoticVector3 → 𝓡) (h : Fog u) (d : Deck b z) :
    wick C p (pt C u z) = ham p (pt C u z) :=
  ham_congr ((mask_pt h d).mono fun _ hy => by simp only [hy, one_mul])

private theorem wick_flame (c : ‖C‖ = 1) {p : AsymptoticVector3 → 𝓡} (hp : Regular p)
    (jp : ∀ x, ‖x‖ ≤ 1 → J p x) : Flame C 1 (wick C p) := by
  have o x (h : radius C < clen x) : ∀ᶠ y in 𝓝 x, mask C y * p y = 0 :=
    (mask_out h).mono fun _ hy => by rw [hy, zero_mul]
  exact flame_ham ((regular_rCut (radius C) 1).mul hp)
    (jextent c (fun x hx => (jmask c x).mul_one_right (jp x hx)) o) o

private def slide (C : 𝓡) := wick C fun x => -x 2

private theorem slide_flame (c : ‖C‖ = 1) : Flame C 1 (slide C) :=
  wick_flame c (RegularOn.id.apply 2).neg (fun _ hx => ((JetBound.id_box hx).apply 2).neg)

private theorem slide_pt (h : Fog u) (d : Deck b z) :
    slide C (pt C u z) = asymptoticUnitVec 0 := by
  have d' (w : AsymptoticVector3) (x) :
    dirDerivWithin univ w (fun y : AsymptoticVector3 => -y 2) x = -w 2 :=
    (HasRegularDerivAlongAt.id.apply 2).neg.eqn
  unfold slide
  rw [wick_pt _ h d, ham, d', d']
  simp [asymptoticUnitVec]

private def gate (b : Bool) (x : AsymptoticVector3) := ccut topZ (x 2 - guideZ b)

private theorem gate_pt (d : Deck b z) (b' : Bool) :
    ∀ᶠ y in 𝓝 (pt C u z), gate b' y = if b = b' then 1 else 0 := by
  have e : ContinuousAt (fun y => ‖y 2 - guideZ b‖) (pt C u z) :=
    ((continuous_apply _).sub continuous_const).norm.continuousAt
  filter_upwards [e.eventually (gt_mem_nhds d)] with y hy
  change ‖y 2 - guideZ b‖ < 1 at hy
  split_ifs with hb
  · subst b'
    exact ccut_eq_one_of_lt topZ_pos (hy.trans_eq norm_topZ.symm)
  · rw [← Bool.not_eq.mpr hb]
    exact ccut_eq_zero topZ_pos (Turn.far_dist (Turn.side_of_dist (Deck.gap hy)))

private theorem gate_regular (b : Bool) : Regular (gate b) :=
  (regular_ccut _).after ((RegularOn.id.apply 2).sub (.const _))

private theorem gate_jet (b : Bool) {x} (hx : ‖x‖ ≤ 1) : J (gate b) x :=
  (cjet_ccut_of_le topZ_pos norm_topZ.ge _).comp_ball
    (((JetBound.id_box hx).apply 2).sub_same (JetBound.const_of (norm_guideZ b).le))

-- Hamiltonian primitives for elementary vertical lift, one per coordinate.
private def factor (i : Fin 2) : 𝓡 := if i = 0 then 2⁻¹ else 1
private def bar (i : Fin 2) (x : AsymptoticVector3) := x 0 * x i.castSucc * factor i

private theorem ham_bar (i : Fin 2) (x : AsymptoticVector3) :
    ham (bar i) x = x i.castSucc • asymptoticUnitVec 2 := by
  have d (w : AsymptoticVector3) : dirDerivWithin univ w (bar i) x =
      (w 0 * x i.castSucc + x 0 * w i.castSucc) * factor i :=
    (((HasRegularDerivAlongAt.id.apply 0).mul (.apply .id i.castSucc)).mul
      (.const (factor i))).eqn.trans
      (by rw [mul_zero, add_zero])
  rw [ham, d, d]
  fin_cases i <;> simp [factor, asymptoticUnitVec, ← two_mul]
  ring

private def liftBar (C : 𝓡) (b : Bool) (i : Fin 2) := wick C (fun x => gate b x * bar i x)

private theorem lift_flame (c : ‖C‖ = 1) (b i) : Flame C 1 (liftBar C b i) := by
  have e : ‖factor i‖ = 1 := by
    unfold factor
    split
    · rw [norm_inv, norm_ofNat_col, inv_one]
    · exact norm_one
  refine wick_flame c ((gate_regular b).mul ?_) ?_
  · exact ((RegularOn.id.apply 0).mul (RegularOn.id.apply _)).mul (.const _)
  · intro x hx
    have j := JetBound.id_box hx
    exact (gate_jet b hx).mul_one_right
      (((j.apply 0).mul_one_right (j.apply _)).mul_one_right (JetBound.const_of e.le))

private theorem lift_pt (h : Fog u) (d : Deck b z) (b' : Bool) (i : Fin 2) :
    liftBar C b' i (pt C u z) = if b = b' then (C * u i) • asymptoticUnitVec 2 else 0 := by
  unfold liftBar
  rw [wick_pt _ h d]
  have g := gate_pt (C := C) (u := u) d b'
  split
  next e =>
    exact (ham_congr (q := bar i)
      (g.mono fun _ hg => by simp only [hg, ite_eq_left e, one_mul])).trans
      ((ham_bar ..).trans (by fin_cases i <;> rfl))
  next e =>
    exact ham_zero (g.mono fun _ hg => by simp only [hg, ite_eq_right e, zero_mul])

private def liftOne (C : 𝓡) (b : Bool) (j : Cue) (x : AsymptoticVector3) :=
  (j.2 b 0 * C⁻¹) • liftBar C b 0 x + (j.2 b 1 * C⁻¹) • liftBar C b 1 x

private theorem liftOne_pt (c : ‖C‖ = 1) (h : Fog u) (d : Deck b z) (b' : Bool) (j : Cue) :
    liftOne C b' j (pt C u z) = if b = b' then (j.2 b' ⬝ᵥ u) • asymptoticUnitVec 2 else 0 := by
  rw [liftOne, lift_pt h d, lift_pt h d]
  split
  · simp only [smul_smul, mul_assoc, inv_mul_cancel_left₀ (nz c), dotProduct, Fin.sum_univ_two,
      add_smul]
  · rw [smul_zero, smul_zero, add_zero]

@[no_expose]
def kick (C : 𝓡) (j : Cue) : Map3 := fun x =>
  (C * j.1) • slide C x + (liftOne C false j x + liftOne C true j x)

theorem kick_pt (c : ‖C‖ = 1) (h : Fog u) (d : Deck b z) (j : Cue) :
    kick C j (pt C u z) = (C * j.1) • asymptoticUnitVec 0 + (j.2 b ⬝ᵥ u) • asymptoticUnitVec 2 := by
  rw [kick, slide_pt h d, liftOne_pt c h d, liftOne_pt c h d]
  cases b <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, zero_add, add_zero]

theorem cue_hor (j : Cue) : ‖j.1‖ ≤ ‖j‖ := le_max_left ..

theorem cue_ver (j : Cue) (b) : ‖j.2 b‖ ≤ ‖j‖ :=
  (norm_le_pi_norm ..).trans (le_max_right ..)

theorem kick_flame (c : ‖C‖ = 1) (j : Cue) : Flame C ‖j‖ (kick C j) := by
  have v (b) : Flame C ‖j‖ (liftOne C b j) := by
    have w (i) := ((lift_flame c b i).smul (j.2 b i * C⁻¹)).mono (B := ‖j‖) (by
      rw [mul_one, norm_mul, norm_inv, c, inv_one, mul_one]
      exact (norm_le_pi_norm ..).trans (cue_ver j b))
    exact (w 0).add (w 1)
  exact (((slide_flame c).smul (C * j.1)).mono
    (by rw [mul_one, norm_mul, c, one_mul]; exact cue_hor j)).add ((v false).add (v true))

theorem kick_disc {j : 𝓡 → Cue} (d : Disc j) (x : AsymptoticVector3) :
    Disc (fun z => kick C (j z) x) := by
  have v (b) : Disc (fun z => liftOne C b (j z) x) :=
    ((((d.snd.apply b).apply 0).mul (.const C⁻¹)).smul (.const _)).add
      ((((d.snd.apply b).apply 1).mul (.const C⁻¹)).smul (.const _))
  exact (((Disc.const C).mul d.fst).smul (.const _)).add ((v false).add (v true))

theorem kick_ni {X : Type} {X₀ : ℕ → Type} [Model X X₀] {s : Set X}
    {j : X → Cue} {x : X → AsymptoticVector3}
    (c : ‖C‖ = 1) (d : NearlyInternalOn j s) (dx : NearlyInternalOn x s) :
      NearlyInternalOn (fun z => kick C (j z) (x z)) s := by
  have v (b) : NearlyInternalOn (fun z => liftOne C b (j z) (x z)) s :=
    ((((d.snd.apply b).apply 0).mul (.const C⁻¹)).smul
      ((lift_flame c b 0).reg.ni.after dx)).add
      ((((d.snd.apply b).apply 1).mul (.const C⁻¹)).smul
        ((lift_flame c b 1).reg.ni.after dx))
  exact (((NearlyInternalOn.const C).mul d.fst).smul ((slide_flame c).reg.ni.after dx)).add
    ((v false).add (v true))

def Single (j : Cue) := j.1 = 0 ∨ j.2 = 0

variable {j : Cue}

theorem shear_cost (j : Cue) (h : Fog u) (b) : ‖j.2 b ⬝ᵥ u‖ ≤ ‖j‖ :=
  (norm_dotProduct_le ..).trans
    ((mul_le_of_le_one_right (norm_nonneg _) h.norm).trans (cue_ver j b))

abbrev e : AsymptoticVector2 := asymptoticUnitVec 0

private theorem pt_shift (C u z s t) :
    pt C (u + s • e) (z + t) = pt C u z +
      ((C * s) • asymptoticUnitVec 0 + t • asymptoticUnitVec 2) := by
  ext i; fin_cases i <;> simp [pt, e, asymptoticUnitVec]

theorem pt_kick (c : ‖C‖ = 1) (h : Fog u) (d : Deck b z) (j : Cue) :
    pt C u z + kick C j (pt C u z) =
      pt C (u + j.1 • e) (z + j.2 b ⬝ᵥ u) := by rw [kick_pt c h d, pt_shift]

theorem e_fee (s : 𝓡) : ‖s • e‖ = ‖s‖ := by rw [norm_smul, norm_asymptoticUnitVec, mul_one]

/-- In either component of a single kick the field is constant along
its short trajectories starting in the marked neighborhood; this will
make the shear formulas literal (rather than approximate). -/
theorem kick_slide (c : ‖C‖ = 1) (h : Fog u) (d : Deck b z)
    (hj : Single j) (fj : ‖j‖ < 1) {s : 𝓡} (hs : ‖s‖ ≤ 1) :
    kick C j (pt C u z + s • kick C j (pt C u z)) = kick C j (pt C u z) := by
  have a {t : 𝓡} (ht : ‖t‖ ≤ ‖j‖) : ‖s * t‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs).trans_lt (ht.trans_lt fj)
  rw [kick_pt c h d, smul_add, smul_smul, smul_smul, mul_left_comm, ← pt_shift,
    kick_pt c (h.add (by rw [e_fee]; exact a (cue_hor j))) (d.add (a (shear_cost _ h b)))]
  rcases hj with l | l
  · simp only [l, mul_zero, zero_smul, add_zero]
  · rw [l, Pi.zero_apply, zero_dotProduct, zero_dotProduct]

end HarmonicTransfer.Tip.PrescribedStep.Lathe

end

end OAI.MathematicalPhysics.NavierStokes
