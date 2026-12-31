module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Cell.Battery
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Cell.Film
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Cell.Amplification.Action


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.ShearAmplifier.Cell

open Analysis.AsymptoticField Set
open scoped FastCol Estimates Costs

/-! ## Kernel and its collapse -/

namespace Jump

open Side

variable [Scale] [p : Params] (d : Pulse) (s : State) (q : Pitch)

/-- Site-independent assumptions; the vertical shift is unrestricted. -/
structure High : Prop where
  ok : d.OK
  late : LateOK s
  pos : 0 < q.ν
  freq : 1 ≤ ‖q.ν / mu‖ ∧ ‖q.ν / mu‖ ≤ ‖sp 1.4‖

/-- Phase with the normal modulation removed. -/
def lift (x : 𝓡) :=
  q.ν * s.η * x + q.chirp d.bed s x

/-- Decay kernel with phase, both orientations, vertical shift removed. -/
def K (y x : 𝓡) :=
  wilt (q.k s * |y - x|) (lift d s q y - lift d s q x)

def beam (g : Row) (y x : 𝓡) :=
  K d s q y x * (wave (q.ρ * x) * g x)

def source (g : Row) (y x : 𝓡) :=
  d.bed.edge x * beam d s q g y x

def port (σ : 𝓡) (g : Row) (y : 𝓡) :=
  wave (q.ρ * y) * R d.bed s q σ (d.bed.charge g) y

variable {d s q} {g : Row} {σ : 𝓡}

namespace High

variable (h : High d s q)
include h

lemma ready : Amplification.Ready d.bed s q :=
  ⟨d.bed_ok, h.late.pos, h.pos⟩

lemma nonneg (z) : 0 ≤ q.k s * |z| :=
  mul_nonneg h.ready.k_pos.le (abs_nonneg _)

lemma ni_beam (hg : Loop g) (y) : NearlyInternal (beam d s q g y) :=
  (Laplace.ni_wilt ((NearlyInternalOn.const _).mul (((NearlyInternalOn.const _).sub .id).abs))
    ((NearlyInternalOn.const _).sub
      (((NearlyInternalOn.const _).mul .id).add (h.ready.port (.inl rfl)).chirp.ni))
    (fun _ _ => h.nonneg _)).mul (((NearlyInternalOn.const _).mul .id).wave.mul hg.ni)

lemma ni (hg : Loop g) (y) : NearlyInternal (source d s q g y) :=
  d.bed_ok.loopEdge.ni.ofReal.mul (h.ni_beam hg y)

lemma norm_K (y x) : ‖K d s q y x‖ ≤ 1 := by
  exact wilt_le (h.nonneg _)

variable [Separated p]

lemma k_big : cap 729 ≤ ‖q.k s‖ := by
  unfold Pitch.k
  trop [h.freq, h.late.norm]

lemma support {y x} (ne : beam d s q g y x ≠ 0) :
    ‖x - y‖ ≤ (cap 729)⁻¹ := by
  by_contra! lt
  have e : 1 < ‖q.k s * |y - x|‖ := by trop [h.k_big, lt, norm_sub_rev x y]
  have pos := (h.nonneg _).lt_of_ne (norm_pos_iff.mp (zero_lt_one.trans e)).symm
  simp [beam, K, wilt_zero pos e] at ne

lemma near {x y} (hy : ‖y‖ < 1) (ne : beam d s q g y x ≠ 0) : ‖x‖ < 1 := by
  trop [hy, h.support ne]

/-- Each modulated port is the same kernel integral on its half-line. -/
lemma unfold_port (hs : Cell.sign σ) (hg : Loop g) (y) :
    HasCI y (y - σ) (source d s q g y) (-σ • port d s q σ g y) := by
  have ch := h.ready.port hs
  have hm := ch.free.has (ch.loop_send (Amplification.loop_charge d.bed_ok hg)).ni y
  have e : HasCI 0 1 (fun z => source d s q g y (y + z * (-σ))) (port d s q σ g y) := by
    rw [port, R, laplace, wilt_zero h.ready.k_pos (by trop [h.k_big]), sub_zero, div_one]
    refine ((hm.const_mul _).const_mul _).congr (fun z hz => ?_)
    rw [show y + z * -σ = y - σ * z by ring]
    let x := y - σ * z
    have phase : lift d s q y - lift d s q x + q.ρ * x =
        q.ρ * y + q.chirp d.bed s y + σ * q.carrier s * z + -q.chirp d.bed s x := by
      unfold lift Pitch.carrier x
      ring
    have dist : |y - x| = z := by
      rw [uIcc_of_le zero_le_one] at hz
      rw [show y - x = σ * z by dsimp [x]; ring, abs_mul, abs_of_nonneg hz.1]
      rcases hs with rfl | rfl <;> simp
    change _ = source d s q g y x
    simp only [Laplace.seed, wilt, Laplace.send, source, beam, K, dist]
    have wave_eq := congrArg wave phase
    simp only [wave_add] at wave_eq
    simp only [Bed.charge, Algebra.smul_def]
    linear_combination
      -(cexp (-(q.k s * z)) : 𝓒) * d.bed.edge x * g x * wave_eq
  refine ⟨(h.ni hg y).mono (subset_univ _), ?_⟩
  rw [← e.eq, intervalIntegral_affine ((h.ni hg y).mono (subset_univ _))]
  simp [sub_eq_add_neg]

variable {y : 𝓡}

/-- At an inner point, we may stop either integral at the band endpoint. -/
lemma short (hs : Cell.sign σ) (hg : Loop g) (hy : ‖y‖ < 1) :
    HasCI y ((-σ) / 2) (source d s q g y) (-σ • port d s q σ g y) := by
  refine ⟨(h.ni hg y).mono (subset_univ _), Eq.trans ?_ (h.unfold_port hs hg y).eq⟩
  refine (h.ni hg y).intervalIntegral_extend ordConnected_univ trivial trivial trivial ?_
  intro x hx
  suffices e : beam d s q g y x = 0 by simp [source, e]
  by_contra ne
  have small {w : 𝓡} (hw : ‖w‖ < 1) : |w| < 1 / 2 :=
    col_abs_lt (by positivity) (by trop [hw])
  have sx := abs_lt.mp (small (h.near hy ne))
  have sy := abs_lt.mp (small hy)
  rcases hs with rfl | rfl
  · rw [uIcc_of_ge (by tiny_linarith)] at hx
    exact (not_le_of_gt sx.1) (by tiny_linarith [hx.2])
  · rw [uIcc_of_le (by tiny_linarith)] at hx
    exact (not_le_of_gt sx.2) (by tiny_linarith [hx.1])

lemma plus (hg : Loop g) (hy : ‖y‖ < 1) :
    HasCI (-(1 / 2)) y (source d s q g y) (port d s q 1 g y) := by
  simpa only [neg_div, neg_smul, one_smul, neg_neg] using
    (h.short (.inl rfl) hg hy).flip

lemma minus (hg : Loop g) (hy : ‖y‖ < 1) :
    HasCI y (1 / 2) (source d s q g y) (port d s q (-1) g y) := by
  simpa only [neg_neg, one_smul] using h.short (.inr rfl) hg hy

/-! ### Outer band

In the outer band the integrals only see outer sources; their charge
density is smooth, no jump. Each port costs at most the charge size
times decay length.
-/

lemma edge (hy : y ∈ outer) : ‖d.bed.edge y‖ ≤ ‖J d.f‖ := by
  simpa only [Pulse.tail, h.ok.bump_far _ hy.2, mul_zero, sub_zero] using h.ok.tail_norm hy.1

omit h [Params] [Separated p] in
lemma outer_far {x : 𝓡} (hx : 1 / 4 ≤ |x|) (xh : |x| ≤ 1 / 2) : x ∈ outer :=
  ⟨mem_band.mpr xh, by trop [norm_le_of_abs_le xh, norm_mono (by positivity) hx]⟩

omit h [Params] [Separated p] in
lemma seam {f : Row} (hf : Loop f) (hy : y ∈ outer) {x : 𝓡} (hx : ‖x - y‖ < 1) :
    ∃ x' ∈ outer, f x = f x' := by
  rcases le_or_gt |x| (1 / 2) with le | gt
  · exact ⟨x, ⟨mem_band.mpr le, by trop [hy.2, hx]⟩, rfl⟩
  have hxy : |x - y| < 1 / 4 := col_abs_lt (by positivity) (by trop [hx])
  have xh := abs_lt.mp hxy
  have yh := abs_le.mp (mem_band.mp hy.1)
  rcases lt_abs.mp gt with l | l
  · exact ⟨x - 1, outer_far (le_abs.mpr (.inr (by tiny_linarith)))
      (abs_le.mpr (by constructor <;> tiny_linarith)),
      (hf.periodic.sub_eq x).symm⟩
  · exact ⟨x + 1, outer_far (le_abs.mpr (.inl (by tiny_linarith)))
      (abs_le.mpr (by constructor <;> tiny_linarith)),
      (hf.periodic x).symm⟩

variable {C : ℝ}

lemma outer_port (hs : Cell.sign σ) (hg : Loop g) (c : 0 ≤ C)
    (hb : ∀ x ∈ outer, ‖g x‖ ≤ C) (hy : y ∈ outer) :
    ‖port d s q σ g y‖ ≤ (cap 725)⁻¹ * C := by
  have unit : ‖ - σ‖ = 1 := by rcases hs with rfl | rfl <;> simp
  rw [← one_mul ‖port ..‖, ← unit, ← norm_smul]
  apply (h.unfold_port hs hg y).bound_center y
  intro x _
  by_cases ne : beam d s q g y x = 0
  · simp only [source, ne]; trop [c]
  have dx := h.support ne
  obtain ⟨z, hz, e⟩ := seam (d.bed_ok.loopEdge.ofReal.mul hg) hy
    (show ‖x - y‖ < 1 by trop [dx])
  unfold source beam
  rw [mul_left_comm, mul_left_comm (d.bed.edge x : 𝓒), e]
  trop [dx, h.ok.cost, h.edge hz, hb z hz, h.norm_K y x]

omit h [Separated p] in
lemma demod (d : Pulse) s q g y :
    wave (q.ρ * y) * H d.bed s q g y =
      (s.D / 2 : 𝓒) * (port d s q 1 g y + port d s q (-1) g y) := by
  rw [H, Algebra.smul_def, port, port]
  ring

lemma outer_H (hg : Loop g) (c : 0 ≤ C) (hb : ∀ x ∈ outer, ‖g x‖ ≤ C) (hy : y ∈ outer) :
    ‖H d.bed s q g y‖ ≤ (cap 720)⁻¹ * C := by
  rw [← one_mul ‖H ..‖, ← norm_wave (q.ρ * y), ← norm_mul, demod]
  trop [c, h.outer_port (.inl rfl) hg c hb hy, h.outer_port (.inr rfl) hg c hb hy, h.late.D_bound]

/-! ### Freezing across the slabs

With the vertical modulation removed, we can freeze either end
of the kernel across a slab. First do so in the combined port
formula through the inner band (full-site integrals). This controls
the Hamiltonian by edge observations.
-/

lemma lift_close {x x'} (hx : ‖x - x'‖ ≤ ‖δ‖) :
    ‖lift d s q x - lift d s q x'‖ ≤ (cap 725)⁻¹ := by
  unfold lift Pitch.chirp
  rw [add_sub_add_comm, ← mul_sub, ← mul_sub]
  trop [hx, h.late.norm, h.ok.P_lip x x', h.ok.cost, h.freq]

open scoped DiffRules in
lemma freeze {x x' y'} (hx : ‖x - x'‖ ≤ ‖δ‖) (hy : ‖y - y'‖ ≤ ‖δ‖) :
    ‖K d s q y x - K d s q y' x'‖ ≤ (cap 725)⁻¹ := by
  have k : ‖q.k s‖ ≤ cap 731 := by unfold Pitch.k; trop [h.freq, h.late.norm]
  refine (wilt_lip (h.nonneg _) (h.nonneg _)).trans ?_
  trop [hx, hy, k, h.lift_close hx, h.lift_close hy]

def knot (d : Pulse) (s : State) (q : Pitch) (y : 𝓡) (i : Side) (z : Edge) :=
  (i.root * K d s q y (d.site i)) * i.proj z

/-- Reconstruction from edge coordinates via the two knots. -/
def chord (d : Pulse) (s : State) (q : Pitch) (y : 𝓡) (z : Edge) :=
  (s.D / 2 : 𝓒) * (d.shot * (knot d s q y left z - knot d s q y right z))

/-- Near the interaction, kernel freezing on both sides. -/
lemma compare {y'} (hg : Loop g) (hb : ∀ x, ‖g x‖ ≤ C) (hy : ‖y‖ < 1) (dy : ‖y - y'‖ ≤ ‖δ‖) :
    ‖wave (q.ρ * y) * H d.bed s q g y - chord d s q y' (d.Z q.ρ g)‖ ≤ (cap 720)⁻¹ * C := by
  have p := h.plus hg hy
  have m := h.minus hg hy
  have silent : Silent (beam d s q g y) :=
    fun _ hx => by_contra fun ne => (h.near hy ne).ne hx.2

  have jump : ‖intervalIntegral (-(1 / 2)) (1 / 2) (source d s q g y) -
      d.shot * (knot d s q y' left (d.Z q.ρ g) - knot d s q y' right (d.Z q.ρ g))‖ ≤
      ‖d.shot‖ * ((cap 725)⁻¹ * C) := by
    -- Sum both half-line kernels before freezing. Its continuity
    -- across x = y is important in the freeze estimate.
    refine h.ok.split_approx (h.ni_beam hg y) silent (fun i => knot d s q y' i (d.Z q.ρ g))
      (fun i => (d.Z_spec hg.ni q.ρ i).mul _) (fun i x hx => ?_)
    have e : (i.root : 𝓒) ^ 2 * beam d s q g y x -
        (i.root * K d s q y' (d.site i)) * Tip q.ρ g i x =
        (i.root : 𝓒) ^ 2 * ((K d s q y x - K d s q y' (d.site i)) * (wave (q.ρ * x) * g x)) := by
      unfold beam Tip
      ring
    rw [e]
    trop [hb x, h.freeze (d.slab_size hx) dy]

  rw [demod, ← p.eq, ← m.eq, intervalIntegral_add_adjacent p.ni m.ni, chord, ← mul_sub]
  trop [jump, hb y, h.late.D_bound, h.ok.cost]

lemma chord_bound (y z) : ‖chord d s q y z‖ ≤ cap 705 * ‖z‖ := by
  unfold chord knot
  trop [h.ok.cost, h.late.D_bound, h.norm_K y (d.site left), h.norm_K y (d.site right)]

/-- On the full line by periodicity. -/
lemma cost (hg : Loop g) (hb : ∀ x, ‖g x‖ ≤ C) (y) :
    ‖H d.bed s q g y‖ ≤ max (cap 705 * ‖d.Z q.ρ g‖) ((cap 720)⁻¹ * C) := by
  have c := (norm_nonneg _).trans (hb y)
  obtain ⟨x, hx, e⟩ := (h.ready.loop_H hg).base (-(1 / 2)) y
  rw [show -((1 : 𝓡) / 2) + 1 = 1 / 2 by ring] at hx
  rw [e]
  have unit : ‖x‖ ≤ 1 := by trop [col_between_max hx]
  rcases unit.eq_or_lt with far | near
  · exact le_max_of_le_right (h.outer_H hg c (fun _ _ => hb _) ⟨hx, far⟩)
  trop [h.chord_bound x (d.Z q.ρ g), c,
    h.compare (y' := x) hg hb near (by simp)]

/-! ### Site algebra

Sampling the chord at the two sites gives the center formula exactly.
-/

omit h [Separated p] in
lemma gap_k (m) : q.k s * gap d.f = (d.tone q m).k s := by
  change (q.ν * s.r) * (mu * d.f.r)⁻¹ = q.ν / mu * (s.r / d.f.r)
  rw [mul_inv]
  ring

lemma gap_phase (m) (hc : d.χ ≠ 0) :
    lift d s q (d.site right) - lift d s q (d.site left) = (d.tone q m).phase s := by
  calc
    _ = q.ν * (s.η + d.stem * s.T) * (d.site right - d.site left) := by
      simp only [lift, Pitch.chirp, h.ok.P_site]; ring
    _ = _ := by
      rw [d.site_gap, Pulse.stem, h.ok.full hc, one_mul, gap, mul_inv]
      change _ = q.ν / mu / d.f.r * (s.η + (d.shot - d.f.L) * s.T)
      ring

lemma site_eval (m i z) :
    i.root * chord d s q (d.site i) z = i.proj ((d.tone q m).H s z) := by
  have amp : (d.tone q m).amp s = (s.D / 2) * d.shot := by
    change s.D * d.χ * J d.f / 2 = _ * (d.χ * J d.f)
    ring
  rw [chord, Tone.H, amp, matrix]
  by_cases hc : d.χ = 0
  · rw [Pulse.shot, hc, zero_mul, RingHom.map_zero, zero_mul, mul_zero, mul_zero,
      mul_zero, zero_smul, i.proj.map_zero]
  let k := (d.tone q m).k s
  let φ := (d.tone q m).phase s
  have rflK y : K d s q y y = 1 := by simp [K, wilt]
  have dt := gap_pos h.ok.focus
  have kd : q.k s * gap d.f = k := gap_k _
  have rl : K d s q (d.site right) (d.site left) = wilt k φ := by
    rw [K, d.site_gap, abs_of_pos dt, kd, h.gap_phase m hc]
  have lr : K d s q (d.site left) (d.site right) = wilt k (-φ) := by
    rw [K, abs_sub_comm, d.site_gap, abs_of_pos dt, kd, ← neg_sub, h.gap_phase m hc]
  have off_k : off ((d.tone q m).k s) = left.root * right.root * cexp (-k) :=
    off_alt (show 0 ≤ k from kd ▸ (mul_pos h.ready.k_pos dt).le)
  cases i <;> simp only [knot, rflK, rl, lr, off_k, wilt, ← left_sq, ← right_sq, proj,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.smul_fst, Prod.smul_snd] <;>
    simp only [Algebra.smul_def, RingHom.map_mul, RingHom.map_pow, map_div₀, map_ofNat] <;> ring

lemma collapse (m) : Collapse d s q m where
  cost := h.cost
  slab hg hb i y hy := by
    rw [Tip, ← h.site_eval, ← mul_sub]
    trop [h.compare hg hb (h.ok.slab_small hy) (d.slab_size hy), hb y]
  far hg c hb _ := h.outer_H hg c hb

end High
end Jump

/-- Collapse at matched tone. -/
public theorem collapsed [Scale] [p : Params] [Separated p] {d : Pulse} {s q m}
    (hd : d.OK) (hs : LateOK s) (ht : (d.tone q m).OK) : Collapse d s q m :=
  let fq := ht.norm_freq
  Jump.High.collapse ⟨hd, hs, (div_pos_iff_of_pos_right mu_pos).mp ht.eff_pos,
    fq.2.symm ▸ fq.1⟩ _

/-! ## Signal strength -/

@[expose] public section
open Side SeedResponse

variable [Scale] [Params]

def sample (f : Focus) (s : State) (g : Row) (v : PlaneKinematics.Shape) :=
  intervalIntegral 0 1 (fun y => (spot (full f).bed s g y).load s v)

def mag (f : Focus) (g : Row) (i : Side) :=
  cEnergy (i.root * g ((full f).site i))

def strong (f : Focus) (g : Row) (v : PlaneKinematics.Shape) :=
  v.Q * gap f * J f ^ 2 / 2 * (mag f g left + mag f g right)

end

namespace Jump

open Side SeedResponse
open scoped ComplexConjugate

variable [Scale]

/-! ### Signal: cross-port overlap

At zero variation of axial length, flux is an algebraic cross-communication
between the two ports. Each port only sees transition sources on
its own side of the observation point.
-/

variable [p : Params] [Separated p] {d : Pulse} {s : State} {q : Pitch} {v : PlaneKinematics.Shape}
variable {g : Row} {C : ℝ}

namespace High

variable (h : High d s q) (b : Bright d g C)

omit [Separated p] in
lemma nonneg_C (b : Bright d g C) : 0 ≤ C :=
  b.size left ▸ mul_nonneg (norm_nonneg _) (norm_nonneg _)

lemma slab (b : Bright d g C) (i) : ∀ x ∈ d.slab i, ‖i.root‖ * ‖g x‖ ≤ C :=
  fun x hx => by trop [b.size i, b.const i x hx, nonneg_C b]

include h b

/-- Near-band port half-integral. The root-weighted bound applies
provided it holds at slabs meeting the interval. -/
lemma half {y a z : 𝓡} {r : 𝓒}
    (hy : ‖y‖ < 1) (hr : HasCI a z (source d s q g y) r) {B : ℝ} (bp : 0 ≤ B)
    (hb : ∀ i, ∀ x ∈ d.slab i, x ∈ uIcc a z → ‖J d.f‖ * ‖i.root‖ * C ≤ B) :
    ‖r‖ ≤ B := by
  rw [← hr.eq]
  apply norm_intervalIntegral_le_of_centers hr.ni {d.site left, d.site right}
  intro x hx
  by_cases ne : source d s q g y x = 0
  · exact ⟨d.site left, by simp, by simp [ne, bp]⟩
  have ex : d.bed.edge x ≠ 0 := fun e => ne (by simp [source, e])
  have near := h.near hy (show beam d s q g y x ≠ 0 from fun e => ne (by simp [source, e]))
  have jump := sub_eq_zero.mp (h.ok.tail_zero near)
  rw [← left_sq, ← right_sq] at jump
  obtain ⟨i, hi⟩ : ∃ i : Side,
      ‖d.bed.edge x‖ ≤ ‖d.shot‖ * ‖i.root ^ 2 * d.bump i x‖ := by
    rw [jump, norm_mul]
    exact (le_max_iff.mp (um_sub_max ..)).elim
      (fun l => ⟨left, mul_le_mul_of_nonneg_left l (norm_nonneg _)⟩)
      (fun l => ⟨right, mul_le_mul_of_nonneg_left l (norm_nonneg _)⟩)
  have hs : x ∈ d.slab i := d.bump_support (by intro e; simp [e, ex] at hi)
  refine ⟨d.site i, by cases i <;> simp, ?_⟩
  unfold source beam
  trop [hi, h.ok.cost, nonneg_C b, slab b i x hs, d.slab_size hs, h.norm_K y x, hb i x hs hx]

lemma scaled {y a z : 𝓡} {r : 𝓒}
    (hy : ‖y‖ < 1) (hr : HasCI a z (source d s q g y) r)
    {B P : ℝ} (bp : 0 ≤ B)
    (hb : ∀ i, ∀ x ∈ d.slab i, x ∈ uIcc a z → P * (‖J d.f‖ * ‖i.root‖ * C) ≤ B) :
    P * ‖r‖ ≤ B := by
  rcases le_or_gt P 0 with l | l
  · exact (mul_nonpos_of_nonpos_of_nonneg l (norm_nonneg _)).trans bp
  rw [← le_div_iff₀' l]
  exact h.half b hy hr (div_nonneg bp l.le) fun i x xi hx => (le_div_iff₀' l).mpr (hb i x xi hx)

/-- Overlap, weighted against distance from left site.

Indeed both ports come from slabs, one on either side of the
observation point. If either slab is the second one we win by that
root factor; if both are first we win in the distance factor. -/
lemma overlap (hg : Loop g) {y} (hy : y ∈ band) :
    ‖y - d.site left‖ * ‖port d s q (-1) g y‖ * ‖port d s q 1 g y‖ ≤
      ‖sp (-0.005)‖ * ‖gap d.f‖ * ‖J d.f‖ ^ 2 * C ^ 2 := by
  have mem := mem_band.mp hy
  have unit : ‖y‖ ≤ 1 := by trop [col_between_max hy]
  have c := nonneg_C b
  rcases unit.eq_or_lt with far | near
  · have e := h.outer_port (.inl rfl) hg (show 0 ≤ (0 : ℝ) by rfl)
      (fun x hx => by simp [b.silent x hx]) ⟨hy, far⟩
    trop [e, c]
  -- Estimate first one port, then the other, so it suffices to
  -- check the product bound for every pair of participating sites.
  apply h.scaled b near (h.plus hg near) (by trop [c])
  intro i x xi hx
  rw [mul_right_comm]
  apply h.scaled b near (h.minus hg near) (by trop [c])
  intro j z zj hz
  rw [uIcc_of_le (abs_le.mp mem).1] at hx
  rw [uIcc_of_le (abs_le.mp mem).2] at hz
  have tiny i : ∀ a ∈ d.slab i, ‖a - d.site left‖ * ‖i.root‖ ≤
      ‖sp (-0.005)‖ * ‖gap d.f‖ := by
    intro a ha
    cases i <;> trop [d.slab_size ha, h.ok.cost]
  have ord : y - d.site left ∈ uIcc (x - d.site left) (z - d.site left) :=
    Icc_subset_uIcc ⟨sub_le_sub hx.2 le_rfl, sub_le_sub hz.1 le_rfl⟩
  trop [col_between_max ord, tiny i x xi, tiny j z zj, c]

omit h b

def polarization (s : State) (v : PlaneKinematics.Shape) : 𝓒 :=
  v.Q + cI * s.D * v.η

def cross (d : Pulse) (s : State) (q : Pitch) (g : Row) (v : PlaneKinematics.Shape) (y) :=
  polarization s v * (star (R d.bed s q 1 (d.bed.charge g) y) * R d.bed s q (-1) (d.bed.charge g) y)

omit [Params] [Separated p] in
lemma flux {s : State} {p m : 𝓒} (hv : v.D = 0) (z : Spot) (hz : z.1 = amplitudes (-p) (-m)) :
    z.flux s v = cre (polarization s v * (star p * m)) := by
  have half (x : 𝓒) : x / 2 = (2 : 𝓡)⁻¹ • x := by
    simp [Algebra.smul_def, div_eq_mul_inv, mul_comm, map_ofNat]
  simp only [Spot.flux, Spot.r, Spot.v, hz, amplitudes, hv, zero_div, mul_zero, zero_mul, sub_zero,
    polarization, half, cEnergy, cre_mul, cim_mul, starRingEnd_apply, cre_star, cim_star,
    ContinuousLinearMap.map_add, ContinuousLinearMap.map_sub, ContinuousLinearMap.map_neg,
    ContinuousLinearMap.map_smul, cre_ofReal, cim_ofReal, cre_cI, cim_cI, smul_eq_mul]
  ring

include h in
omit [Separated p] in
lemma loop_cross (hg : Loop g) : Loop (cross d s q g v) := by
  have ch := Amplification.loop_charge d.bed_ok hg
  have l := (h.ready.port (.inl rfl)).loop ch
  exact (Loop.const _).mul
    (l.loopStar.mul ((h.ready.port (.inr rfl)).loop ch))

include h b in
lemma flux_cost (hg : Loop g) (hv : ‖v.Q‖ ≤ ‖s.Q‖) (hk : ‖v.η‖ ≤ ‖s.r‖) :
    ‖intervalIntegral (-(1 / 2)) (1 / 2) (cross d s q g v)‖ ≤
      ‖sp (-0.005)‖ * ‖s.Q‖ * ‖gap d.f‖ * ‖J d.f‖ ^ 2 * C ^ 2 := by
  apply (hasCI _ _ (h.loop_cross hg).ni).bound_center (d.site left)
  intro y hy
  have i := h.overlap b hg hy
  unfold port at i
  unfold cross polarization
  trop [i, hv, hk, nonneg_C b]

/-! ### Displacement term

At full shot we may replace the profile $P$ on each slab by
$J$ times site position. This term then only reads the displacement
at the two sites; we get the strong signal of the test.
-/

omit [Params] [Separated p] in
lemma mass (x : 𝓒) : (cEnergy x : 𝓒) = star x * x := by
  rw [cEnergy, ← cabs_sq, map_pow, ← mul_star_eq_cabs_sq, mul_comm]

def weight (d : Pulse) (g : Row) (x) :=
  d.bed.P x * (star (g x) * g x)

omit [Separated p] in
lemma loop_weight (hg : Loop g) : Loop (weight d g) :=
  d.bed_ok.loopP.ofReal.mul (hg.loopStar.mul hg)

def displacement (d : Pulse) (g : Row) (x) :=
  d.bed.edge x * weight d g x

def ideal (d : Pulse) (g : Row) (i : Side) : 𝓒 :=
  (J d.f * d.site i : 𝓡) * cEnergy (i.root * g (d.site i))

include h b

lemma replace (hc : d.χ = 1) (i) : ∀ x ∈ d.slab i,
    ‖(i.root : 𝓒) ^ 2 * weight d g x - ideal d g i‖ ≤
      ‖sp (-0.005)‖ * ‖gap d.f‖ * ‖J d.f‖ * C ^ 2 := by
  intro x hx
  have at_site : d.bed.P (d.site i) - J d.f * d.site i = -(d.f.L * d.site i) := by
    rw [h.ok.P_site, Pulse.stem, h.ok.full (by simp [hc]), Pulse.shot, hc]
    ring
  have k : ‖d.bed.P x - J d.f * d.site i‖ ≤
      ‖sp (-0.005)‖ * ‖gap d.f‖ * ‖J d.f‖ := by
    rw [← sub_add_sub_cancel (d.bed.P x) (d.bed.P (d.site i)), at_site]
    trop [h.ok.cost, h.ok.focus.L_bound,
      h.ok.P_lip x (d.site i), d.slab_size hx]
  rw [weight, ideal, mass, star_mul', star_ofReal, show
    (J d.f * d.site i : 𝓡) * ((i.root * star (g (d.site i))) * (i.root * g (d.site i))) =
    (i.root : 𝓒) ^ 2 * ((J d.f * d.site i : 𝓡) *
      (star (g (d.site i)) * g (d.site i))) by ring, ← mul_sub]
  open scoped DiffRules in
    trop [k, slab b i x hx, b.size i, b.const i x hx, nonneg_C b]

/-- Displacement term, integrating the site approximation. -/
lemma displacement_cost (hc : d.χ = 1) (hg : Loop g) :
    ‖intervalIntegral (-(1 / 2)) (1 / 2) (displacement d g) -
      (J d.f * (ideal d g left - ideal d g right))‖ ≤
      ‖sp (-0.005)‖ * ‖gap d.f‖ * ‖J d.f‖ ^ 2 * C ^ 2 := by
  have k := h.ok.split_approx (loop_weight hg).ni
    (fun y hy => by simp [weight, b.silent y hy])
    (ideal d g) (fun i => (h.ok.reads i _)) (h.replace b hc)
  rw [Pulse.shot, hc, one_mul] at k
  exact k.trans (by apply le_of_eq; ring)

omit h b [Separated p] in
lemma read_load (hd : v.D = 0) (d) (x) :
    cre (cross d s (harmonic 1) g v x - v.Q * displacement d g x) =
      (spot d.bed s g x).load s v := by
  rw [cre.map_sub, cross, Spot.load, flux hd _ rfl]
  simp only [spot, Spot.f, Spot.P, Spot.edge, displacement, weight, ← mass,
    ← map_mul, cre_ofReal]
  ring

end High

open High

omit [Separated p] in
lemma read_ideal (f : Focus) :
    (strong f g v : 𝓒) =
      -(v.Q * (J f * (ideal (full f) g left - ideal (full f) g right))) := by
  rw [ideal, ideal, ← RingHom.map_mul, ← RingHom.map_mul, ← RingHom.map_sub,
    ← RingHom.map_mul, ← RingHom.map_mul, ← RingHom.map_neg]
  refine congrArg _ ?_
  simp only [strong, mag, Pulse.site, Side.sign, show (full f).f = f by rfl]
  ring

omit [Separated p] in
lemma read_sample {f : Focus} (h : High (full f) s (harmonic 1)) (hg : Loop g)
    (hd : v.D = 0) :
    sample f s g v = cre (intervalIntegral (-(1 / 2)) (1 / 2) (High.cross (full f) s (harmonic 1) g v)
       - v.Q * intervalIntegral (-(1 / 2)) (1 / 2) (displacement (full f) g)) := by
  have dq : Loop (displacement (full f) g) :=
    (full f).bed_ok.loopEdge.ofReal.mul (loop_weight hg)
  have cr := h.loop_cross (v := v) hg
  have loop := cr.sub ((Loop.const (v.Q : 𝓒)).mul dq)
  rw [← ((hasCI _ _ cr.ni).sub ((hasCI _ _ dq.ni).const_mul _)).eq, loop.band_avg]
  exact (((hasCI _ _ loop.ni).map cre).congr fun x _ => read_load hd _ x).eq

/-- One-time signal test after collapse. -/
public lemma signal {f : Focus} (hf : f.OK) (hs : LateOK s) (hg : Loop g)
    (b : Bright (full f) g C)
    (hd : v.D = 0) (hv : ‖v.Q‖ ≤ ‖s.Q‖) (hk : ‖v.η‖ ≤ ‖s.r‖) :
    ‖sample f s g v - strong f g v‖ ≤
      ‖sp (-0.005)‖ * ‖s.Q‖ * ‖gap f‖ * ‖J f‖ ^ 2 * C ^ 2 := by
  have h : High (full f) s (harmonic 1) := by
    have freq : (harmonic 1).ν = mu := by simp [harmonic]
    refine ⟨full_ok hf, hs, freq.symm ▸ mu_pos, ?_⟩
    rw [freq, div_self mu_pos.ne']; exact ⟨by simp, by trop []⟩
  rw [read_sample h hg hd, ← cre_ofReal (strong ..), ← cre.map_sub, read_ideal,
      sub_sub, ← sub_eq_add_neg, ← mul_sub]
  have fcost := h.flux_cost b hg hv hk
  have dcost := h.displacement_cost b rfl hg
  rw [show (full f).f = f by rfl] at fcost dcost
  trop [fcost, dcost, hv, nonneg_C b]

end Jump

end PressureFeedback.ShearAmplifier.Cell

end

end OAI.MathematicalPhysics.NavierStokes
