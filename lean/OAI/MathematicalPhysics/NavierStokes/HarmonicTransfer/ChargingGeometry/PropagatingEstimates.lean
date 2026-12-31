module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChargingGeometry.FrameForGeodesicJetEstimates
import OAI.Analysis.AsymptoticField.CIWidth

/-!
# Propagating estimates by geodesic transport

Set up a study of symbol estimates on one passive fiber.
First the zeroth-order integration estimate (`propagate`). The
favorable potentials for transport have decay (of homogeneous
solutions) at least matching that of J. This lets us propagate
bounds with weights including a factor of j = ‖J‖. Then on
to the jets.
-/

open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.ChargingGeometry

open Analysis.AsymptoticField MovingLoop Set Filter
open scoped Topology

variable [Scale]

lemma window_band : TimeBand window where
  isOpen := isOpen_Ioo
  connected := ordConnected_Ioo
  subset := Subset.rfl
  core := seeds_still.trans still_window

lemma rate_progress {a s t : 𝓡} (seed : a ∈ seeds)
    (hs : s ∈ uIcc a t) (wt : t ∈ window) (slow) :
    rate slow s ≤ rate slow t := by
  unfold rate tick
  split
  · exact le_rfl
  refine inv_anti₀ (norm_pos_iff.mpr (sub_pos.mpr wt.2).ne') ?_
  rcases mem_uIcc.mp hs with h | h
  · exact norm_mono (sub_nonneg.mpr wt.2.le) (sub_le_sub_left h.2 1)
  · have k : (1 : 𝓡) / 4 ≤ 1 - s := by
      rw [le_sub_comm]
      exact (h.2.trans seed.2).trans (by norm_num)
    exact (tick_le false wt).trans <|
      (show 1 ≤ ‖(1 : 𝓡) / 4‖ by trop).trans (norm_mono (by positivity) k)

private lemma rate_payment {s : 𝓡} (ws : s ∈ window) (slow) :
    ‖s - 1‖ * rate slow s ≤ 1 := by
  rw [norm_sub_rev]
  have k : ‖1 - s‖ ≤ 1 := tick_le false ws
  unfold rate tick
  split <;> trop [k]

/-! ## Fiber data and weights -/

variable {𝕜 : Type} [RCLike 𝕜]
variable [Selected]
variable {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀] [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]

/-- Fiber (at parameter `z`), time cost and parameter directions,
and jet bound on terminal speed data. -/
structure Study (p : Patch Z) where
  z : Z
  mem : z ∈ p.U
  slow : Bool
  C : Set Z
  zero : 0 ∈ C
  jet : JetBound C p.v z (max 1 ‖p.v z‖)

namespace Study

variable {p : Patch Z} (s : Study p) {x : State}

abbrev v := p.v s.z
abbrev cost := max 1 ‖s.v‖
abbrev d (x : State) := rate s.slow x.1

/-- Point and directional data for jets, as in Frame. -/
abbrev post (hx : x ∈ strip p.I) : Post Z where
  x := (x, s.z)
  slow := s.slow
  C := s.C
  time := p.band.subset hx.1
  zero := s.zero

lemma stage (hx : x ∈ strip p.I) : (x, s.z) ∈ p.Ω := ⟨hx, s.mem⟩

lemma base (hx : x ∈ strip p.I) : p.Ω ∈ 𝓝 (x, s.z) := p.base (s.stage hx)

lemma one_d (hx : x ∈ strip p.I) : 1 ≤ s.d x :=
  one_rate _ (p.band.subset hx.1)

lemma safe : SafeOn p.I s.v := p.safe _ s.mem

lemma usable {t} (ht : t ∈ p.I) : Usable t s.v := p.band.usable s.safe ht

variable [MovingLoop] [Pilot]

/-- Decay weight (sharp norm). -/
abbrev j (x) := ‖p.J (x, s.z)‖

/-- Distill what happens progressing along a geodesic
from any time in the quiet core to any other time in the band.
Think: x somewhere on the way; y destination. -/
structure Progress (x y : State) : Prop where
  left : x ∈ strip p.I
  right : y ∈ strip p.I
  decay : s.j y ≤ s.j x
  rate : s.d x ≤ s.d y

/-- Admissible weight. Does not decrease any faster than j. -/
structure Weight (w : State → ℝ) : Prop where
  nn {x : State} : x ∈ strip p.I → 0 ≤ w x
  order {x y : State} : s.Progress x y → (s.j y / s.j x) * w x ≤ w y

variable [Timed]
variable {w : State → ℝ} {A : ℝ} {c b : Script Z ℝ}

lemma j_pos (hx : x ∈ strip p.I) : 0 < s.j x :=
  norm_pos_iff.mpr (Pilot.J_pos (s.usable hx.1)).ne'

lemma j_le (hx : x ∈ strip p.I) : s.j x ≤ 1 :=
  Pilot.J_le (s.usable hx.1)

lemma j_still (hx : x.1 ∈ still) : s.j x = 1 := by
  change ‖Pilot.J s.v x‖ = 1
  rw [Pilot.J_still s.v hx, norm_one]

lemma norm_P (hx : x ∈ strip p.I) : ‖p.P (x, s.z)‖ = ‖s.v‖ * s.j x :=
  Pilot.P_norm (s.usable hx.1)

lemma constant (a : 0 ≤ A) : s.Weight (fun _ => A) where
  nn _ := a
  order k := by trop [a, k.decay, s.j_pos k.right]

lemma weighted (a : 0 ≤ A) : s.Weight (fun x => A * s.j x) where
  nn hx := mul_nonneg a (s.j_pos hx).le
  order k := by trop [a, s.j_pos k.left, s.j_pos k.right]

lemma weight_j : s.Weight s.j := by simpa using s.weighted zero_le_one

variable {s} in
omit [Timed] in
lemma Weight.rate (h : s.Weight w) : s.Weight (fun x => w x * s.d x) where
  nn hx := mul_nonneg (h.nn hx) (zero_le_one.trans (s.one_d hx))
  order k := by
    rw [← mul_assoc]
    exact mul_le_mul (h.order k) k.rate (zero_le_one.trans (s.one_d k.left)) (h.nn k.right)

/-! ## Along the geodesics -/

variable {a : 𝓡} {u : Script Z 𝕜}

/-- Geodesic at study speed. -/
abbrev line (y : 𝓡) := Pilot.dot (y, s.v)

private lemma progress {r t : 𝓡} (seed : a ∈ seeds)
    (ht : t ∈ p.I) (hr : r ∈ uIcc a t) (y) :
    s.Progress (s.line y r) (s.line y t) := by
  have n := p.band.connected.uIcc_subset (p.band.core seed) ht hr
  refine ⟨⟨n, trivial⟩, ⟨ht, trivial⟩, ?_, rate_progress seed hr (p.band.subset ht) _⟩
  rcases mem_uIcc.mp hr with k | k
  · rw [s.j_still (x := s.line y r)
      ⟨(seeds_still seed).1.trans_le k.1, (p.band.subset n).2⟩]
    exact s.j_le ⟨ht, trivial⟩
  · exact Pilot.J_order (s.usable ht) (s.usable n) k.1

omit [Timed] in
private lemma ni (r : RegularOn u p.Ω) (y) :
    NearlyInternalOn (fun t => u (s.line y t, s.z)) p.I :=
  (r.holdRight s.mem).ni.comp
    ((Pilot.reg_track _).ni.mono (fun _ h => (s.usable h).time)) (fun _ h => ⟨h, trivial⟩)

private lemma along (r : RegularOn u p.Ω) (y) {t} (h : t ∈ p.I) :
    HasDerivAt (fun t => u (s.line y t, s.z)) (p.D u (s.line y t, s.z)) t := by
  have k := r.regAt (s.base (x := s.line y t) ⟨h, trivial⟩)
  rw [p.D_slice k]
  exact Pilot.along (s.usable h) k.holdRight

/-! ## Integrating factors -/

/-- Favorable decay for transport by `D+c`. Along each geodesic,
to estimate a solution at time `t`, we can multiply by
an integrating factor `k` normalized to 1 there. In sharp norm,
it is bounded by `j(t) / j(r)` at time `r` with progress to `t`. -/
def Decay (c : Script Z ℝ) : Prop :=
  ∀ y, ∀ t ∈ p.I, ∃ k : 𝓡 → 𝓡, NearlyInternalOn k p.I ∧ k t = 1 ∧
    (∀ r ∈ p.I, HasDerivAt k (k r * c (s.line y r, s.z)) r) ∧
    ∀ r, s.Progress (s.line y r) (s.line y t) → ‖k r‖ ≤ s.j (s.line y t) / s.j (s.line y r)

/-- Prove it by exhibiting a homogeneous solution b whose
norm is proportional to j. Then take k(r) = b(t)/b(r). -/
private lemma decay_of (reg : RegularOn b p.Ω) (a : 0 < A)
    (eqn : ∀ x ∈ strip p.I, p.D b (x, s.z) = -c (x, s.z) * b (x, s.z))
    (size : ∀ x ∈ strip p.I, ‖b (x, s.z)‖ = A * s.j x) :
    s.Decay c := by
  intro y t ht
  let u r := b (s.line y r, s.z)
  have nz : ∀ r ∈ p.I, u r ≠ 0 := by
    intro r hr
    have h : s.line y r ∈ strip p.I := ⟨hr, trivial⟩
    exact norm_pos_iff.mp ((mul_pos a (s.j_pos h)).trans_eq (size _ h).symm)
  refine ⟨fun r => u t / u r, (NearlyInternalOn.const _).div
    (s.ni reg y) nz, div_self (nz t ht), ?_, ?_⟩
  · intro r hr
    have d := s.along reg y hr
    rw [eqn _ ⟨hr, trivial⟩] at d
    have n := nz r hr
    refine ((hasDerivAt_const r (u t)).div d n).congr_deriv ?_
    unfold u at n ⊢
    field_simp
    rw [zero_sub, neg_neg]
  · intro r h
    rw [norm_div, size _ h.right, size _ h.left, mul_div_mul_left _ _ a.ne']

lemma decayQ : s.Decay p.Q :=
  s.decay_of p.regJ zero_lt_one
    (fun _ hx => p.DJ (s.stage hx)) (fun _ _ => (one_mul _).symm)

lemma decay_strain : s.Decay strainM := by
  rcases s.safe with v | i
  · exact s.decay_of p.regP (zero_lt_one.trans v.norm_lower)
      (fun _ hx => p.DP (s.stage hx)) (fun _ hx => s.norm_P hx)
  · -- Only on still times; then Q also equals strain.
    refine s.decay_of p.regJ zero_lt_one ?_ (fun _ _ => (one_mul _).symm)
    intro x hx
    have hs := i hx.1
    have e : p.Q (x, s.z) = strainM (x, s.z) :=
      (Pilot.Q_still s.v hs).trans ((paused_calm hs.1.le).zero x.2).symm
    rw [← e, p.DJ (s.stage hx)]

variable {s} in
lemma Decay.add {c'} (h : s.Decay c) (h' : s.Decay c') : s.Decay (c + c') := by
  intro y t ht
  obtain ⟨k, n, kt, d, g⟩ := h y t ht
  obtain ⟨k', n', kt', d', g'⟩ := h' y t ht
  refine ⟨fun r => k r * k' r, n.mul n', by simp only [kt, kt', one_mul], ?_, ?_⟩
  · intro r hr
    refine ((d r hr).mul (d' r hr)).congr_deriv ?_
    rw [Pi.add_apply, mul_add, mul_right_comm (k r), ← mul_assoc (k r)]
  · intro r hr
    trop [g r hr, g' r hr, hr.decay, s.j_pos hr.right]

/-! ## Integration -/

/-- If the source is estimated with weight times rate, propagate
the estimate for u (with weight) from a quiet core time. -/
lemma propagate (seed : a ∈ seeds) (ru : RegularOn u p.Ω) (rc : RegularOn c p.Ω)
    (hw : s.Weight w) (decay : s.Decay c)
    (init : ∀ x ∈ strip p.I, x.1 = a → ‖u (x, s.z)‖ ≤ w x)
    (source : ∀ x ∈ strip p.I, ‖p.drive c u (x, s.z)‖ ≤ w x * s.d x)
    (hx : x ∈ strip p.I) : ‖u (x, s.z)‖ ≤ w x := by
  obtain ⟨y, t, ht, rfl⟩ : ∃ y t, t ∈ p.I ∧ x = s.line y t :=
    ⟨_, _, hx.1, (Pilot.dot_root (s.usable hx.1)).symm⟩
  have rf : RegularOn (p.drive c u) p.Ω := (p.regD ru).add (rc.smul ru)
  have sub := p.band.connected.uIcc_subset (p.band.core seed) ht
  obtain ⟨k, n, kt, d, g⟩ := decay y t ht
  have e : HasCI a t (fun r => k r • p.drive c u (s.line y r, s.z))
      (u (s.line y t, s.z) - k a • u (s.line y a, s.z)) := by
    refine ⟨(n.smul (s.ni rf y)).mono sub, ?_⟩
    rw [← one_smul 𝓡 (u (s.line y t, s.z)), ← kt]
    refine intervalIntegral_eq_sub
      ((n.smul (s.ni ru y)).mono sub) fun r hr => HasDerivAt.hasDerivWithinAt ?_
    refine ((d _ (sub hr)).smul (s.along ru y (sub hr))).congr_deriv ?_
    rw [Patch.drive, smul_add, mul_smul]
  -- Bound the integral; width centered at time one pays for the rate.
  have ratio {r} (h : s.Progress (s.line y r) (s.line y t)) :
      ‖k r‖ * w (s.line y r) ≤ w (s.line y t) := by
    exact (mul_le_mul_of_nonneg_right (g _ h) (hw.nn h.left)).trans (hw.order h)
  rw [← sub_add_cancel (u _) (k a • u (s.line y a, s.z))]
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le (e.bound_center 1 ?_) ?_)
  · intro r hr
    have h := s.progress seed ht hr y
    refine le_trans ?_ (ratio h)
    have pay : ‖r - 1‖ * s.d (s.line y r) ≤ 1 := rate_payment (p.band.subset (sub hr)) _
    trop [pay, source _ h.left, hw.nn h.left, s.one_d h.left]
  · have h := s.progress seed ht left_mem_uIcc y
    refine le_trans ?_ (ratio h)
    trop [init _ h.left rfl]

end Study
end HarmonicTransfer.ChargingGeometry
end

/-!
## Geodesic jet estimates

Induct on total order of differentiation in the frame,
bootstrapping transport control together with estimates on
the fields Q, J, P. Here are two important devices:

* The T-commutator in terms of D and T themselves (to avoid
  a speed loss).
* At high speed, improving the estimate on S using P S = D-T,
  so that the Y-commutator (with D; this yields an S and a fast
  coefficient) is still acceptable.

We do not need a hierarchy by number of spatial or parameter
derivatives: once the general transport estimate is in place
to order n, it can be reused for the different
differentiated quantities.
-/

@[expose] public noncomputable section
namespace HarmonicTransfer.ChargingGeometry

open Analysis.AsymptoticField MovingLoop Set Filter
open scoped Topology

variable [Scale] [Selected] [MovingLoop] [Pilot]
variable {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀] [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]

namespace Study

variable {p : Patch Z} (s : Study p)
variable {𝕜 : Type} [RCLike 𝕜]

/-- Frame bounds on each location in the passive fiber. -/
def Reports (n : ℕ) (u : Script Z 𝕜) (w : State → ℝ) : Prop :=
  ∀ ⦃x⦄ (hx : x ∈ strip p.I), (s.post hx).Reads n u (w x)

/-- Frame bounds at startup time a. -/
def Ready (a : 𝓡) (n : ℕ) (u : Script Z 𝕜) (w : State → ℝ) : Prop :=
  ∀ ⦃x⦄ (hx : x ∈ strip p.I), x.1 = a → (s.post hx).Reads n u (w x)

/-- Admissible potential in transport. -/
structure Potential (n : ℕ) (c : Script Z ℝ) : Prop where
  reg : RegularOn c p.Ω
  decay : s.Decay c
  reports : s.Reports n c (fun _ => 1)

/-- General transport estimate through order n. -/
def Control (n : ℕ) : Prop :=
  ∀ ⦃𝕜' : Type⦄ [RCLike 𝕜'] ⦃a u w c⦄, a ∈ seeds →
    RegularOn u p.Ω → s.Weight w → s.Potential n c →
    s.Ready a n u w →
    s.Reports n (p.drive (𝕜 := 𝕜') c u) (fun x => w x * s.d x) →
    s.Reports n u w

/-- What we bootstrap: control through this order; Q jet through this order. -/
structure Guidance (n : ℕ) : Prop where
  control : s.Control n
  reportsQ : s.Reports n p.Q (fun _ => 1)

variable {a : 𝓡} {u u' : Script Z 𝕜} {w : State → ℝ} {c c' : Script Z ℝ} {n : ℕ} {x : State}

omit [MovingLoop] [Pilot] in
lemma germ (hx : x ∈ strip p.I) (h : EqOn u u' p.Ω) :
    u =ᶠ[𝓝 (s.post hx).x] u' :=
  h.eventuallyEq_of_mem (s.base hx)

variable {s} in
lemma Potential.pred (h : s.Potential (n + 1) c) : s.Potential n c where
  reg := h.reg
  decay := h.decay
  reports _ hx := (h.reports hx).pred

variable [Timed]

variable {s} in
lemma Potential.add (h : s.Potential n c) (h' : s.Potential n c') :
    s.Potential n (c + c') where
  reg := h.reg.add h'.reg
  decay := h.decay.add h'.decay
  reports _ hx := (h.reports hx).add_same (h'.reports hx)

lemma pot_strain (n) : s.Potential n strainM where
  reg := regular_strain.mono (subset_univ _)
  decay := s.decay_strain
  reports _ hx := Post.read (s.post hx).jet_strain n

variable {s} in
lemma Guidance.potQ (h : s.Guidance n) : s.Potential n p.Q where
  reg := p.regQ
  decay := s.decayQ
  reports := h.reportsQ

/-! ## Base case -/

lemma control_zero : s.Control 0 := by
  intro 𝕜' _ a u w c seed ru hw hc start source x hx
  exact .start (ru.regAt (s.base hx)) (s.propagate seed ru hc.reg hw hc.decay
    (fun _ hy e => (start hy e).le) (fun _ hy => (source hy).le) hx)

private lemma guidance_zero : s.Guidance 0 := by
  refine ⟨s.control_zero, ?_⟩
  intro x hx
  exact .start (p.regQ.regAt (s.base hx)) (Pilot.Q_norm (s.usable hx.1))

/-! ## Consequences and preparation of the induction step

Once we have Guidance, also control J and P by homogeneous transport:
just check the jets at anchor, easy since quiet throughout a neighborhood.
-/

abbrev speed (x) := max 1 ‖p.P (x, s.z)‖

lemma cost_le (hx : x ∈ strip p.I) : s.cost * s.j x ≤ s.speed x := by
  unfold cost speed
  trop [s.norm_P hx, s.j_le hx, s.j_pos hx]

omit [MovingLoop] [Pilot] [Timed] in
private lemma anchor_near (hx : x ∈ strip p.I) (e : x.1 = anchor) :
    ∀ᶠ y in 𝓝 (s.post hx).x, y.1.1 ∈ still :=
  continuous_fst.fst.continuousAt
    (isOpen_Ioo.mem_nhds (show x.1 ∈ still from e.symm ▸ anchor_still))

private lemma j_anchor (e : x.1 = anchor) : s.j x = 1 :=
  s.j_still (e.symm ▸ anchor_still)

private lemma readyQ (n) : s.Ready anchor n p.Q (fun _ => 1) := by
  intro x hx e
  refine Post.read ((JetBound.zero zero_le_one).congr ?_) n
  exact (s.anchor_near hx e).mono (fun _ k => Pilot.Q_still _ k)

variable {s}

omit [Timed] in
private lemma Guidance.homogeneous (h : s.Guidance n) {u : Script Z ℝ}
    (r : RegularOn u p.Ω) (hw : s.Weight w) (hc : s.Potential n c)
    (eq : ∀ {y}, y ∈ p.Ω → p.D u y = -c y * u y)
    (init : s.Ready anchor n u w) : s.Reports n u w := by
  apply h.control anchor_seed r hw hc init
  intro x hx
  refine Post.read ((JetBound.zero (hw.rate.nn hx)).congr (s.germ hx ?_)) n
  intro y hy
  rw [Patch.drive, eq hy, smul_eq_mul, neg_mul, neg_add_cancel]

private lemma Guidance.reportsJ (h : s.Guidance n) : s.Reports n p.J s.j := by
  apply h.homogeneous p.regJ s.weight_j h.potQ p.DJ
  intro x hx e
  rw [s.j_anchor e]
  refine Post.read ((JetBound.const_of norm_one.le).congr ?_) n
  exact (s.anchor_near hx e).mono (fun _ k => Pilot.J_still _ k)

variable [ModelVectorSpace Z Z₀]

private lemma Guidance.reportsP (h : s.Guidance n) :
    s.Reports n p.P (fun x => s.cost * s.j x) := by
  have k : 0 ≤ s.cost := zero_le_one.trans (le_max_left ..)
  apply h.homogeneous p.regP (s.weighted k) (s.pot_strain n) p.DP
  intro x hx e
  dsimp only
  rw [s.j_anchor e, mul_one]
  refine Post.read ((s.jet.comp (f := Prod.snd) (s.post hx).passive).congr ?_) n
  exact (s.anchor_near hx e).mono (fun _ k => Pilot.P_still _ k)

/-! ## Paying for the Y commutator -/

private lemma Guidance.yp (h : s.Guidance n) {y} (hy : y ∈ s.C) :
    s.Reports n (Y y p.P) s.speed := by
  intro x hx
  have k : (s.post hx).Jet (fun x => dirDerivWithin univ y p.v x.2) s.cost :=
    (s.jet.cd hy).comp (f := Prod.snd) (s.post hx).passive
  refine (((h.reportsJ hx).smul (Post.read k n)).mono
    ((mul_comm ..).trans_le (s.cost_le hx))).congr (s.germ hx ?_)
  exact fun _ hj => p.YP hj y

/-- Accept the Y commutator once we have both space and time bounds. -/
private lemma Guidance.paid (h : s.Guidance n)
    (d : s.Reports n (p.D u) (fun x => w x * s.d x))
    (t : s.Reports n (T u) (fun x => w x * s.d x))
    (k : s.Reports n (S u) w)
    {y} (hy : y ∈ s.C) :
    s.Reports n (fun x => Y y p.P x • S u x) (fun x => w x * s.d x) := by
  intro x hx
  let yp := h.yp hy hx
  rcases le_total ‖p.P (x, s.z)‖ 1 with lo | hi
  · exact (yp.smul (k hx)).mono (by unfold speed; trop [lo, (k hx).nonneg, s.one_d hx])
  -- Improve S by writing S = P⁻¹ (D-T).
  have nz := norm_pos_iff.mp (zero_lt_one.trans_le hi)
  let iv := ((h.reportsP hx).mono (s.cost_le hx)).inv nz (max_le hi le_rfl)
  refine ((yp.smul (iv.smul ((d hx).sub (t hx)))).mono ?_).congr ?_
  · have pos : 1 ≤ s.speed x := le_max_left ..
    trop [pos, (d hx).nonneg]
  · filter_upwards [(h.reportsP hx).reg.continuousAt.eventually_ne nz] with y ny
    rw [Patch.D, add_sub_cancel_left, inv_smul_smul₀ ny]

/-! ## The derivative step -/

/-- Raise the transport estimate. Same step for the general linear
equation and for Riccati. Hypotheses bridging the two cases:

* source estimate (new order) with potential `b`;
* estimates on spill (old order; defined in Frame) with potential `c`,
  available once we already control the old order of `u`.
  For linear, both potentials are the same; for Riccati,
  `b = Q` and `c = Q+Q`. -/
private lemma Guidance.raise (h : s.Guidance n)
    (seed : a ∈ seeds) (ru : RegularOn u p.Ω)
    (hw : s.Weight w) {b} (hb : s.Potential n b) (hc : s.Potential n c)
    (start : s.Ready a (n + 1) u w)
    (source : s.Reports (n + 1) (p.drive b u) (fun x => w x * s.d x))
    (spill : s.Reports n u w →
      ∀ ⦃x⦄ (hx : x ∈ strip p.I) (e : Tool Z), e.ok s.C →
        (s.post hx).Reads n (p.spill c e u) (w x * s.d x * (s.post hx).fee e)) :
    s.Reports (n + 1) u w := by
  have base : s.Reports n u w := h.control seed ru hw hb
    (fun _ hx eq => (start hx eq).pred)
    (fun _ hx => (source hx).pred)
  have d : s.Reports n (p.D u) (fun x => w x * s.d x) := by
    intro x hx
    have k : 1 * w x ≤ w x * s.d x := by trop [s.one_d hx, hw.nn hx]
    exact (((source hx).pred.sub ((hb.reports hx).smul (base hx))).mono (max_le le_rfl k)).congr
      (Eventually.of_forall fun _ => (add_sub_cancel_right ..).symm)
  specialize spill base
  -- Apply control three more times, to the frame derivatives;
  -- for time and space we change the potential.
  have space : s.Reports n (S u) w := by
    apply h.control seed (p.tool ru .space) hw (hc.add h.potQ)
      (fun _ hx eq => (start hx eq).space)
    intro x hx
    exact ((spill hx .space trivial).mono (mul_one _).le).congr (s.germ hx (p.driveS c ru))
  have time : s.Reports n (T u) (fun x => w x * s.d x) := by
    have k := h.potQ.add (s.pot_strain n)
    apply h.control seed (p.tool ru .time) hw.rate (hc.add k)
      (fun _ hx eq => (start hx eq).time)
    intro x hx
    refine ((spill hx .time trivial).add_same
      (((k.reports hx).smul (d hx)).mono ?_)).congr (s.germ hx (p.driveT c ru))
    exact (one_mul _).trans_le (le_mul_of_one_le_right (d hx).nonneg (s.one_d hx))
  have param (y) (hy : y ∈ s.C) : s.Reports n (Y y u) w := by
    apply h.control seed (p.tool ru (.param y)) hw hc
      (fun _ hx eq => (start hx eq).param hy)
    intro x hx
    refine (((spill hx (.param y) hy).sub (h.paid d time space hy hx)).mono ?_).congr
      (s.germ hx (p.driveY c ru y))
    exact max_le (mul_one _).le le_rfl
  intro x hx
  -- Reassemble via frame characterization.
  exact .next (base hx) (time hx) (space hx) fun y hy => param y hy hx

private lemma Guidance.linear (h : s.Guidance n) : s.Control (n + 1) := by
  intro 𝕜' _ a u w c seed ru hw hc start source
  apply h.raise seed ru hw hc.pred hc.pred start source
  intro base x hx e he
  refine ((((source hx).act e he).sub
    (((hc.reports hx).act e he).smul (base hx))).mono ?_).congr
      (s.germ hx (p.linear hc.reg ru e))
  dsimp only
  trop [(s.post hx).fee_nn e, s.one_d hx, hw.nn hx]

private lemma Guidance.quadratic (h : s.Guidance n) :
    s.Reports (n + 1) p.Q (fun _ => 1) := by
  have source : s.Reports (n + 1) (p.drive p.Q p.Q) (fun x => 1 * s.d x) := by
    intro x hx
    refine Post.read (((s.post hx).jet_bend.congr (s.germ hx p.driveQ)).mono ?_) _
    exact le_mul_of_one_le_right zero_le_one (s.one_d hx)
  apply h.raise anchor_seed p.regQ (s.constant zero_le_one) h.potQ (h.potQ.add h.potQ)
    (s.readyQ _) source
  intro _ x hx e he
  exact ((source hx).act e he).congr (s.germ hx (p.riccati e))

variable (s)

theorem guidance (n : ℕ) : s.Guidance n := by
  induction n with
  | zero => exact s.guidance_zero
  | succ n ih => exact ⟨ih.linear, ih.quadratic⟩

/-! ## All orders -/

lemma jetP (hx : x ∈ strip p.I) : (s.post hx).Jet p.P (s.cost * s.j x) :=
  Post.all (fun n => (s.guidance n).reportsP hx)

lemma speedP (hx : x ∈ strip p.I) : (s.post hx).Jet p.P (s.speed x) :=
  (s.jetP hx).mono (s.cost_le hx)

lemma jetJ (hx : x ∈ strip p.I) : (s.post hx).Jet p.J (s.j x) :=
  Post.all (fun n => (s.guidance n).reportsJ hx)

/-- Symbol transport estimate (for the continuity operator). -/
theorem transport (seed : a ∈ seeds) (ru : RegularOn u p.Ω) (hw : s.Weight w)
    (start : ∀ x (hx : x ∈ strip p.I), x.1 = a → (s.post hx).Jet u (w x))
    (source : ∀ x (hx : x ∈ strip p.I),
      (s.post hx).Jet (p.drive p.Q u) (w x * s.d x))
    (hx : x ∈ strip p.I) : (s.post hx).Jet u (w x) :=
  Post.all (fun n => (s.guidance n).control seed ru hw (s.guidance n).potQ
    (fun y hy eq => Post.read (start y hy eq) n)
    (fun y hy => Post.read (source y hy) n) hx)

end Study

/-! In particular the joint estimates with terminal speed parameter. -/

namespace Pilot

private abbrev allSpeeds : Patch 𝓡 where
  I := window
  band := window_band
  U := {v | grid.Safe v}
  op := safe_open grid
  v := id
  safe _ h := .inl h
  reg := RegularOn.id

variable {V : 𝓡}

private abbrev study (h : grid.Safe V) : Study allSpeeds where
  z := V
  mem := h
  slow := true
  C := {w | ‖w‖ ≤ ‖V‖}
  zero := by simp
  jet := (JetBound.id_box le_rfl).mono (le_max_right ..)

variable [Timed] {x : State}

lemma P_jet (h : grid.Safe V) (t : x.1 ∈ window) :
    JetBound (cap x ×ˢ {w | ‖w‖ ≤ ‖V‖}) (joint P) (x, V) ‖P V x‖ := by
  have e : ‖V‖ = (study h).cost := (max_eq_right h.norm_lower.le).symm
  have k : ‖P V x‖ = (study h).cost * (study h).j x := by
    rw [← e]
    exact P_norm (h.usable t)
  rw [k]
  exact (study h).jetP (x := x) ⟨t, trivial⟩

lemma J_jet (h : grid.Safe V) (t : x.1 ∈ window) :
    JetBound (cap x ×ˢ {w | ‖w‖ ≤ ‖V‖}) (joint J) (x, V) ‖J V x‖ :=
  (study h).jetJ (x := x) ⟨t, trivial⟩

end Pilot
end HarmonicTransfer.ChargingGeometry

end

end OAI.MathematicalPhysics.NavierStokes
