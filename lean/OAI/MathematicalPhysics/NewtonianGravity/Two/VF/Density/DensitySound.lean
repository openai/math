module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Enclosure
public import OAI.MathematicalPhysics.NewtonianGravity.Two.VF.BVPData
import Mathlib.Analysis.Complex.Liouville
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector

/-!
# Soundness of the density checker

`Density.sound` is used at fixed masses on the sweep disk. The last
variable in the enclosures is set to the canonical nilpotent jet;
thus in the application we'll have simultaneous approximations
of the data and their transverse derivatives. We also need derivatives along the sweep.
We differentiate the model polynomials, using Cauchy's estimate on
the fit error.

We form the density and its derivative from these enclosures.
Here we only care about real arguments and real parts, and the jets
are no longer needed. The remainder of the check takes place over
the reals.
-/

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Density

open OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Kronecker

variable {b : Box} {p : Poly b}

/-! ### Renaming s to t

For convenience, so we can reuse the differentiation operations.
-/

section Rename
variable {m y s : ℕ}

def swap (v : Vars) : Vars := { v with s := v.t, t := v.s }
def swapDeg (d : Deg) : Deg := { d with s := d.t, t := d.s }

theorem sweep_good (ha : Box.Good ⟨m, y, s, 1⟩) : Box.Good ⟨m, y, 1, s⟩ :=
  ⟨ha.m, ha.y, ha.t, ha.s⟩

/-- Preserve an enclosure under variable swap; one axis of length one. -/
theorem sweep_encl (ha : Box.Good ⟨m, y, s, 1⟩)
    {r : Poly ⟨m, y, s, 1⟩} {v x} (h : Encl (swap v) r x) :
    Encl v (sweep r) x := by
  let a : Box := ⟨m, y, s, 1⟩
  let b' : Box := ⟨m, y, 1, s⟩
  have n : a.n₄ = b'.n₄ := by
    change m * y * s * 1 = m * y * 1 * s; rw [mul_one, mul_one]
  have size : b'.size = a.size := congrArg (· * 2) n.symm
  have fit d (hd : fits a d) : fits b' (swapDeg d) :=
    ⟨⟨⟨hd.1.1.1, hd.1.2⟩, hd.1.1.2⟩, hd.2⟩
  have pos d (hd : fits a d) : idx a d = idx b' (swapDeg d) := by
    have t := Nat.lt_one_iff.mp hd.1.2
    change slot a.n₄ (slot a.n₃ (slot (m * y) (idx₂ a d) d.s) d.t) d.h =
      slot b'.n₄ (slot (m * y * 1) (slot (m * y) (idx₂ a d) d.t) d.s) d.h
    rw [n, t, slot_zero, slot_zero, mul_one]
  refine ⟨fun _ hv ok ↦ ?_⟩
  have hs := h.sound ha ⟨hv.m, hv.y, hv.t, hv.s, hv.h, hv.nil⟩ ok
  have store : Stores b'.size r.bits (terms a) (entry a r.bits) (fun d ↦ idx b' (swapDeg d)) := by
    rw [size]
    exact (stores_terms hs.small).congr_pos (fun _ hd ↦ pos _ (mem_terms.mp hd))
  have e : raw b' (sweep r).bits v = raw a r.bits (swap v) := by
    refine (dot_idx (D := swapDeg) store _ (fun _ hd _ ↦ fit _ (mem_terms.mp hd))).trans ?_
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    dsimp only [mon, mon₄, swapDeg, swap]
    rw [mul_right_comm _ (v.s ^ _)]
  exact ⟨ok, by rw [size]; exact hs.weight_le, by
    rw [e]; exact hs.near⟩

end Rename

/-! ### Derivative estimates on disk -/

open Filter Set
open scoped Topology

def disk : Set ℂ := {z | ‖z‖ < 1}

theorem disk_open : IsOpen disk := isOpen_lt continuous_norm continuous_const

theorem disk_nhds {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) : disk ∈ 𝓝 z :=
  disk_open.mem_nhds (hz.trans_lt (half_lt_self one_pos))

theorem disk_mem {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) : z ∈ disk :=
  mem_of_mem_nhds (disk_nhds hz)

theorem arc_bound {t : ℝ} (ht : t ∈ arcDomain) : ‖(t : ℂ)‖ ≤ 1 / 2 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le, ← neg_div]
  exact ht

section
open scoped ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem center_mem : (0 : ℂ) ∈ disk := (norm_zero.trans_lt one_pos)

theorem neg_mem_disk {w : ℂ} (hw : w ∈ disk) : -w ∈ disk :=
  (norm_neg _).trans_lt hw

theorem cauchy_zero {f : ℂ → E} {C : ℝ} (hf : DifferentiableOn ℂ f disk)
    (bound : ∀ w ∈ disk, ‖f w‖ ≤ C) (n : ℕ) :
    ‖iteratedDeriv n f 0‖ ≤ n.factorial * C := by
  have hc : ContinuousAt (fun r : ℝ ↦ n.factorial * C / r ^ n) 1 :=
    continuousAt_const.div (continuousAt_id.pow _) (pow_pos one_pos _).ne'
  refine (ge_of_tendsto (hc.continuousWithinAt (s := Iio 1)) ?_).trans_eq (by simp)
  refine (eventually_mem_set.mpr (Ioo_mem_nhdsLT zero_lt_one)).mono ?_
  intro r hr
  have sub : Metric.closedBall 0 r ⊆ disk := fun w hw ↦
    (mem_closedBall_zero_iff.mp hw).trans_lt hr.2
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr.1
    (hf.mono (Metric.closure_ball_subset_closedBall.trans sub)).diffContOnCl
    (fun w hw ↦ bound w (sub (Metric.sphere_subset_closedBall hw)))

/-- Second derivative at zero via Cauchy on the even part. -/
theorem cauchy_even {H : ℂ → E} {C : ℝ} (h : DifferentiableOn ℂ H disk)
    (bound : ∀ w ∈ disk, ‖H w + H (-w)‖ ≤ C) :
    ‖deriv (deriv H) 0‖ ≤ C := by
  have g : DifferentiableOn ℂ (fun w ↦ H (-w)) disk :=
    h.comp differentiableOn_id.neg (fun _ ↦ neg_mem_disk)
  have h₀ := cauchy_zero (h.add g) bound 2
  have hn := disk_open.mem_nhds center_mem
  rw [iteratedDeriv_add (h.analyticAt hn).contDiffAt (g.analyticAt hn).contDiffAt,
    iteratedDeriv_comp_neg, neg_zero, neg_one_sq, one_smul, ← two_smul ℂ,
    norm_smul, Complex.norm_ofNat, show Nat.factorial 2 = 2 from rfl, Nat.cast_ofNat,
    iteratedDeriv_succ, iteratedDeriv_one] at h₀
  exact le_of_mul_le_mul_left h₀ two_pos

theorem pair_bound (x : ℂ) (h : ‖x‖ ≤ 1 / 2) : ‖1 + x‖ + ‖1 - x‖ ≤ 9 / 4 := by
  have p := parallelogram_law_with_norm ℂ 1 x
  rw [norm_one] at p
  est [p, h, sq_nonneg (‖1 + x‖ - 1), sq_nonneg (‖1 - x‖ - 1)]

/-- Sharper than Cauchy with a disk of radius 1/2. Compose with a disk
automorphism `φ`; for the second derivative also multiply by its denominator,
which cancels lower-order terms in the chain rule. -/
theorem cauchy {f : ℂ → E} {C : ℝ}
    (hf : DifferentiableOn ℂ f disk) (bound : ∀ w ∈ disk, ‖f w‖ ≤ C)
    {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖deriv f z‖ ≤ 4 / 3 * C ∧ ‖deriv (deriv f) z‖ ≤ 4 * C := by
  let a := conj z
  let q w := 1 + a * w
  let φ w := (z + w) / q w
  have gap w (hw : w ∈ disk) : ‖z + w‖ < ‖q w‖ := by
    have i : ‖q w‖ ^ 2 = ‖z + w‖ ^ 2 + (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
      simp only [q, a, ← Complex.normSq_eq_norm_sq]
      vector
    change ‖w‖ < 1 at hw
    est [i, hw, hz]
  have pos w hw := (norm_nonneg _).trans_lt (gap w hw)
  have ne w hw := norm_pos_iff.mp (pos w hw)
  have maps w hw : φ w ∈ disk :=
    (norm_div (z + w) (q w)).trans_lt <| (div_lt_one (pos w hw)).mpr (gap w hw)
  have dq w : HasDerivAt q a w :=
    (((hasDerivAt_id' w).const_mul a).const_add 1).congr_deriv (mul_one _)
  have dφ w (hw : w ∈ disk) : HasDerivAt φ ((1 - a * φ w) / q w) w := by
    refine (((hasDerivAt_id' w).const_add z).div (dq w) (ne w hw)).congr_deriv ?_
    unfold φ
    vector [ne w hw]
  have q0 : q 0 = 1 := by simp only [q, mul_zero, add_zero]
  have φ0 : φ 0 = z := by simp only [φ, q0, div_one, add_zero]
  have k : 3 / 4 ≤ ‖1 - a * z‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (a * z)
    rw [norm_one, norm_mul, Complex.norm_conj] at h
    est [h, hz]
  have df x (hx : x ∈ disk) := (hf.differentiableAt (disk_open.mem_nhds hx)).hasDerivAt
  have dG w hw := (df _ (maps w hw)).scomp w (dφ w hw)
  have bG w hw := bound _ (maps w hw)
  constructor
  · have h := cauchy_zero (f := f ∘ φ)
      (fun w hw ↦ (dG w hw).differentiableAt.differentiableWithinAt) bG 1
    rw [iteratedDeriv_one, (dG 0 center_mem).deriv, norm_smul, φ0, q0, div_one,
      Nat.factorial_one, Nat.cast_one, one_mul] at h
    est [k, h]
  -- Second derivative: H' = D ∘ φ.
  let H := q • (f ∘ φ)
  let D x := (1 - a * x) • deriv f x + a • f x
  have dD x (hx : x ∈ disk) : HasDerivAt D ((1 - a * x) • deriv (deriv f) x) x := by
    have e := ((hf.deriv disk_open).differentiableAt (disk_open.mem_nhds hx)).hasDerivAt
    refine (((((hasDerivAt_id' x).const_mul a).const_sub 1).smul e).add
      ((df x hx).const_smul a)).congr_deriv ?_
    rw [mul_one, neg_smul, neg_add_cancel_right]
  have dH w (hw : w ∈ disk) : HasDerivAt H (D (φ w)) w := by
    refine ((dq w).smul (dG w hw)).congr_deriv ?_
    rw [smul_smul, mul_div_cancel₀ _ (ne w hw)]
    rfl
  have e : deriv H =ᶠ[𝓝 0] D ∘ φ :=
    mem_of_superset (disk_open.mem_nhds center_mem) fun w hw ↦ (dH w hw).deriv
  have ev w (hw : w ∈ disk) : ‖H w + H (-w)‖ ≤ 9 / 4 * C := by
    have qp : ‖q w‖ + ‖q (-w)‖ ≤ 9 / 4 := by
      unfold q
      rw [mul_neg, ← sub_eq_add_neg]
      apply pair_bound
      rw [norm_mul, Complex.norm_conj]
      change ‖w‖ < 1 at hw
      est [hz, hw]
    change ‖q w • f (φ w) + q (-w) • f (φ (-w))‖ ≤ _
    est [qp, bG w hw, bG (-w) (neg_mem_disk hw)]
  have h := cauchy_even (fun w hw ↦ (dH w hw).differentiableAt.differentiableWithinAt) ev
  rw [e.deriv_eq, ((dD _ (maps 0 center_mem)).scomp 0 (dφ 0 center_mem)).deriv, φ0, q0,
    div_one, norm_smul, norm_smul] at h
  est [h, k]

end

theorem to_units (e : ℕ) : 4 / 3 * units e ≤ units ((4 * e + 2) / 3) := by
  have h := units.mono (show 4 * e ≤ 3 * ((4 * e + 2) / 3) by omega)
  rw [units.mul, Nat.cast_ofNat, units.mul, Nat.cast_ofNat] at h
  est [h]

theorem derivative_error {f g : ℂ → Jet} {e : ℕ}
    (hf : DifferentiableOn ℂ f disk) (hg : DifferentiableOn ℂ g disk)
    (bound : ∀ w ∈ disk, ‖f w - g w‖ ≤ units e) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖deriv f z - deriv g z‖ ≤ units ((4 * e + 2) / 3) ∧
    ‖deriv (deriv f) z - deriv (deriv g) z‖ ≤ units (4 * e) := by
  have h := cauchy (hf.sub hg) bound hz
  have hn := disk_nhds hz
  have eq (n : ℕ) := iteratedDeriv_sub (n := n)
    (hf.analyticAt hn).contDiffAt (hg.analyticAt hn).contDiffAt
  have e₁ := eq 1
  have e₂ := eq (1 + 1)
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at e₁ e₂
  rw [← e₁, ← e₂, units.mul, Nat.cast_ofNat]
  exact ⟨h.1.trans (to_units _), h.2⟩

structure Params where
  m : ℝ
  y : ℝ
  hm : |m| ≤ 1
  hy : |y| ≤ 1

/-- Canonical transverse jet, the nilpotent generator. -/
@[expose] public def nil : Jet := Jet.pair 0 1

public theorem nil_norm : ‖nil‖ = 1 := by
  rw [nil, Jet.norm_def, Jet.fst_pair, Jet.snd_pair, norm_zero, norm_one, zero_add]

public theorem nil_sq : nil * nil = 0 := by
  apply Jet.ext <;> simp [nil]

namespace Params

def point (P : Params) (z : ℂ) : Vars :=
  ⟨Jet.ofReal P.m, Jet.ofReal P.y, Jet.ofReal 0, Jet.ofComplex z, nil⟩

def real (P : Params) (t : ℝ) : Vars := .onReal P.m P.y 0 t 0

theorem valid_point (P : Params) {z} (hz : z ∈ disk) : (P.point z).Valid :=
  ⟨(norm_algebraMap' Jet P.m).trans_le P.hm, (norm_algebraMap' Jet P.y).trans_le P.hy,
   by change ‖Jet.ofReal 0‖ ≤ 1; rw [map_zero, norm_zero]; exact zero_le_one,
   (norm_algebraMap' Jet z).trans_le (le_of_lt hz), nil_norm.le, nil_sq⟩

theorem valid_real (P : Params) {t} (ht : t ∈ arcDomain) : (P.real t).Valid :=
  let h := P.valid_point (disk_mem (arc_bound ht))
  ⟨h.m, h.y, h.s, h.t, (norm_zero.trans_le zero_le_one), zero_mul 0⟩

end Params

/-- Analyticity and input enclosure. -/
structure Approx (P : Params) (p : Poly b) (f : ℂ → Jet) : Prop where
  diff : DifferentiableOn ℂ f disk
  onDisk : ∀ z ∈ disk, Encl (P.point z) p (f z)

variable {P : Params}

/-- Enclose first and second derivatives. -/
theorem Approx.derivs {f : ℂ → Jet}
    (h : Approx P p f) (hb : b.Good) (ok : valid p) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    Encl (P.point z) (first p) (deriv f z) ∧
    Encl (P.point z) (second p) (deriv (deriv f) z) := by
  rw [valid, Bool.and_eq_true] at ok
  let g z := p.center.eval (P.point z)
  have dg z : HasDerivAt g (p.center.evalDt (P.point z)) z :=
    p.center.deriv_complex (P.point 0) z
  obtain ⟨e₁, e₂⟩ := derivative_error h.diff
    (fun z _ ↦ (dg z).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ ((h.onDisk z hz).sound hb (P.valid_point hz) ok.1).center) hz
  rw [(dg z).deriv] at e₁
  refine ⟨p.center.encl_dt.pad e₁, ?_⟩
  let q := p.center.dt.center
  have e : deriv g = fun z ↦ q.eval (P.point z) :=
    funext fun z ↦ (dg z).deriv.trans ((sound_dt hb ok.2).exact rfl).symm
  have dg' : HasDerivAt (deriv g) (q.evalDt (P.point z)) z := by
    rw [e]
    exact q.deriv_complex (P.point 0) z
  rw [dg'.deriv] at e₂
  exact q.encl_dt.pad e₂

/-! ### Projection to reals -/

def coord (second : Bool) : Jet →L[ℝ] ℝ :=
  Complex.reCLM.comp ((cond second Jet.sndCLM Jet.fstCLM).restrictScalars ℝ)

theorem norm_coord (second : Bool) (x) : ‖coord second x‖ ≤ ‖x‖ := by
  rw [Real.norm_eq_abs]
  cases second
  · exact (Complex.abs_re_le_norm _).trans x.norm_fst_le
  · exact (Complex.abs_re_le_norm _).trans x.norm_snd_le

theorem coord_pair (second : Bool) (a b : ℝ) :
    coord second (Jet.ofReal a + Jet.ofReal b * nil) = cond second b a := by
  cases second
  · change (algebraMap ℝ Jet a + algebraMap ℝ Jet b * nil).fst.re = a
    simp [nil]
  · change (algebraMap ℝ Jet a + algebraMap ℝ Jet b * nil).snd.re = b
    simp [nil]

theorem coord_layer (P : Params) (t : ℝ) (b p second) :
    layer b p second (P.real t) = Jet.ofReal (coord second (raw b p (P.point t))) := by
  rw [raw_layers]
  change layer b p second (.onReal P.m P.y 0 t 0) =
    Jet.ofReal (coord second (layer b p false (.onReal P.m P.y 0 t nil) +
      layer b p true (.onReal P.m P.y 0 t nil) * nil))
  rw [layer_real, layer_real, layer_real, coord_pair]
  cases second <;> rfl

/-- Encloses a real at real sweep point t. -/
structure RealAt (P : Params) (t : ℝ) (p : Poly b) (x : ℝ) : Prop where
  encl : Encl (P.real t) p (Jet.ofReal x)

variable {t : ℝ}

namespace RealAt

/-- Project to the real part of a component of the jet. -/
theorem slice (second : Bool) {x : Jet} (ht : t ∈ arcDomain) (h : Encl (P.point t) p x) :
    RealAt P t (p.slice second) (coord second x) := by
  refine ⟨⟨fun hb _ ok ↦ ?_⟩⟩
  have hs := h.sound hb (P.valid_point (disk_mem (arc_bound ht))) ok
  obtain ⟨hw, he⟩ := slice_spec hs.small second (P.real t)
  refine ⟨ok, hw.trans hs.weight_le, ?_⟩
  have e : (scale : ℝ) • Jet.ofReal (coord second x) =
      Jet.ofReal (coord second ((scale : ℝ) • x)) := by
    rw [map_smul, smul_eq_mul, map_mul, Algebra.smul_def]
  rw [Near, e, he, coord_layer, ← map_sub, ← map_sub, norm_algebraMap']
  exact (norm_coord ..).trans hs.near

variable {q : Poly b} {x y : ℝ}

theorem congr (h : RealAt P t p x) (eq : x = y) : RealAt P t p y := eq ▸ h

theorem lit (n : ℕ) : RealAt P t (Poly.lit (b := b) n) (units n) := ⟨.lit n⟩

theorem half : RealAt P t (half (b := b)) (1 / 2) :=
  (lit (scale / 2)).congr units.half

theorem varT : RealAt P t (Poly.varT (b := b)) t := ⟨Encl.varT⟩

theorem pack (r : Packed b) : RealAt P t r.poly (r.evalReal P.m P.y 0 t) :=
  ⟨r.encl.congr (r.eval_onReal ..)⟩

theorem add (h : RealAt P t p x) (k : RealAt P t q y) : RealAt P t (p + q) (x + y) :=
  ⟨(h.encl.add k.encl).congr (map_add Jet.ofReal ..).symm⟩

theorem sub (h : RealAt P t p x) (k : RealAt P t q y) : RealAt P t (p - q) (x - y) :=
  ⟨(h.encl.sub k.encl).congr (map_sub Jet.ofReal ..).symm⟩

theorem neg (h : RealAt P t p x) : RealAt P t (-p) (-x) :=
  ⟨h.encl.neg.congr (map_neg Jet.ofReal ..).symm⟩

theorem mul (h : RealAt P t p x) (k : RealAt P t q y) : RealAt P t (p * q) (x * y) :=
  ⟨(h.encl.mul k.encl).congr (map_mul Jet.ofReal ..).symm⟩

theorem pos (h : RealAt P t p x) (hb : b.Good) (ht : t ∈ arcDomain) (hp : p.pos) : 0 < x :=
  h.encl.pos hb (P.valid_real ht) hp

theorem of_positive (h : RealAt P t p x) (hb : b.Good) (ht : t ∈ arcDomain)
    {r : Packed b} (hp : positive p r) : 0 < x :=
  (mul_self_nonneg _).trans_lt
    (sub_pos.mp ((h.sub ((pack r).mul (pack r))).pos hb ht hp))

end RealAt

/-! ### Value-and-derivative enclosures -/

/-- Propagate simultaneous enclosures of a value and a derivative. -/
structure Tracks (P : Params) (t : ℝ) (p dp : Poly b) (f : ℝ → ℝ) : Prop where
  val : RealAt P t p (f t)
  step : ∃ d, RealAt P t dp d ∧ HasDerivAt f d t

namespace Tracks

variable {dp q dq : Poly b} {f g : ℝ → ℝ}

theorem derivative (h : Tracks P t p dp f) : RealAt P t dp (deriv f t) :=
  let ⟨_, hd, e⟩ := h.step
  hd.congr e.deriv.symm

theorem add (h : Tracks P t p dp f) (k : Tracks P t q dq g) :
    Tracks P t (p + q) (dp + dq) (fun z ↦ f z + g z) :=
  let ⟨_, hd, e⟩ := h.step
  let ⟨_, kd, e'⟩ := k.step
  ⟨h.val.add k.val, _, hd.add kd, e.add e'⟩

theorem sub (h : Tracks P t p dp f) (k : Tracks P t q dq g) :
    Tracks P t (p - q) (dp - dq) (fun z ↦ f z - g z) :=
  let ⟨_, hd, e⟩ := h.step
  let ⟨_, kd, e'⟩ := k.step
  ⟨h.val.sub k.val, _, hd.sub kd, e.sub e'⟩

theorem mul (h : Tracks P t p dp f) (k : Tracks P t q dq g) :
    Tracks P t (p * q) (dp * q + p * dq) (fun z ↦ f z * g z) :=
  let ⟨_, hd, e⟩ := h.step
  let ⟨_, kd, e'⟩ := k.step
  ⟨h.val.mul k.val, _, (hd.mul k.val).add (h.val.mul kd), e.mul e'⟩

theorem cube (h : Tracks P t p dp f) (a c : ℕ) :
    Tracks P t
      ((Poly.lit a * (p * p)) * (Poly.lit c * p))
      (triple ((Poly.lit a * (p * p)) * (Poly.lit c * dp)))
      (fun z ↦ units a * units c * f z ^ 3) := by
  obtain ⟨d, hd, e⟩ := h.step
  have sq := (RealAt.lit a).mul (h.val.mul h.val)
  have v := sq.mul ((RealAt.lit c).mul h.val)
  have w := sq.mul ((RealAt.lit c).mul hd)
  refine ⟨v.congr (by ring), _, ?_, (e.fun_pow 3).const_mul (units a * units c)⟩
  exact ((w.add w).add w).congr (by ring)

end Tracks

namespace Approx

variable {f : ℂ → Jet}

theorem real_deriv (hf : DifferentiableOn ℂ f disk) (ht : (t : ℂ) ∈ disk) (second : Bool) :
    HasDerivAt (fun z : ℝ ↦ coord second (f z)) (coord second (deriv f t)) t :=
  (coord second).hasFDerivAt.comp_hasDerivAt t
    (Jet.deriv_on_real (hf.differentiableAt (disk_open.mem_nhds ht)).hasDerivAt)

theorem tracks (h : Approx P p f) (hb : b.Good) (ok : valid p) (ht : t ∈ arcDomain) (second) :
    Tracks P t (p.slice second) ((first p).slice second) (fun z : ℝ ↦ coord second (f z)) :=
  let hz := disk_mem (arc_bound ht)
  ⟨.slice second ht (h.onDisk t hz), _, .slice second ht (h.derivs hb ok (arc_bound ht)).1,
    real_deriv h.diff hz second⟩

theorem tracks_ds (h : Approx P p f) (hb : b.Good) (ok : valid p) (ht : t ∈ arcDomain) :
    Tracks P t (fst (first p)) (fst (second p))
      (fun z ↦ deriv (fun u : ℝ ↦ (f u).fst.re) z) := by
  have hz := disk_mem (arc_bound ht)
  refine ⟨(h.tracks hb ok ht false).derivative, _, RealAt.slice false ht
    (h.derivs hb ok (arc_bound ht)).2, ?_⟩
  refine (real_deriv (h.diff.deriv disk_open) hz false).congr_of_eventuallyEq ?_
  exact (Complex.continuous_ofReal.continuousAt.eventually
      (eventually_mem_set.mpr (disk_open.mem_nhds hz))).mono
    fun _ hu ↦ (real_deriv h.diff hu false).deriv

end Approx

/-! ### Closing the check -/

theorem left_pos (hb : b.Good) {x : ℝ} (h : RealAt P (-1 / 2) p x) {q r : Packed b}
    (hp : positive (p - (Poly.varT + half) * q.poly) r) : 0 < x := by
  have k := h.sub ((RealAt.varT.add RealAt.half).mul (RealAt.pack q))
  have k' := k.of_positive hb arc_left hp
  simpa only [neg_div, neg_add_cancel, zero_mul, sub_zero] using k'

theorem right_neg (hb : b.Good) {x : ℝ} (h : RealAt P (1 / 2) p x) {q r : Packed b}
    (hp : positive ((Poly.varT - half) * q.poly - p) r) : x < 0 := by
  have k := ((RealAt.varT.sub RealAt.half).mul (RealAt.pack q)).sub h
  have k' := sub_pos.mp (k.of_positive hb arc_right hp)
  simpa only [sub_self, zero_mul] using k'

variable {du dH : ℕ} {f : ℂ → Fin 3 → Jet}

theorem core_sound (hb : b.Good) (data : Fin 3 → Poly b)
    (h : ∀ i, Approx P (data i) (fun z ↦ f z i)) {hint : Hints b}
    (ok : checkCore du dH (data 0) (data 1) (data 2) hint) :
    ArcSigns (jetDensity (units du) (units dH) f) := by
  simp only [checkCore, Bool.and_eq_true, and_assoc] at ok
  obtain ⟨bOk, jOk, gOk, lOk, rOk, sOk⟩ := ok
  have track t (ht : t ∈ arcDomain) :
      Tracks P t (value du dH (data 0) (data 1) (data 2))
        (slope du dH (data 0) (data 1) (data 2))
        (jetDensity (units du) (units dH) f) :=
    let g' := (h 2).tracks_ds hb gOk ht
    let b' := (h 0).tracks_ds hb bOk ht
    let dg := (h 2).tracks hb gOk ht true
    let db := (h 0).tracks hb bOk ht true
    let j := (h 1).tracks hb jOk ht false
    ((g'.mul db).sub (b'.mul dg)).add (j.cube du dH)
  exact
    { left := left_pos hb (track _ arc_left).val lOk
      right := right_neg hb (track _ arc_right).val rOk
      slope t ht := neg_pos.mp ((track t ht).derivative.neg.of_positive hb ht sOk) }

end OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Density

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Density

/-- The density check is sound for families enclosed on the sweep disk. -/
public theorem sound {du dH m y s : ℕ} {data : Fin 3 → Poly ⟨m, y, s, 1⟩}
    {hint : Hints ⟨m, y, 1, s⟩} {M Y : ℝ} {f : ℂ → Fin 3 → Jet}
    (hb : Box.Good ⟨m, y, s, 1⟩) (hm : |M| ≤ 1) (hy : |Y| ≤ 1)
    (hf : ∀ z, ‖z‖ < 1 → ∀ i, DifferentiableAt ℂ (fun t ↦ f t i) z)
    (h : ∀ z, ‖z‖ < 1 → ∀ i,
      Encl ⟨Jet.ofReal M, Jet.ofReal Y, Jet.ofComplex z, 0, nil⟩ (data i) (f z i))
    (ok : check du dH data hint) :
    ArcSigns (jetDensity (units du) (units dH) f) := by
  let P : Params := ⟨M, Y, hm, hy⟩
  refine core_sound (P := P) (sweep_good hb) (fun i ↦ sweep (data i)) (fun i ↦ ?_) ok
  refine ⟨fun z hz ↦ (hf z hz i).differentiableWithinAt, fun z hz ↦ sweep_encl hb ?_⟩
  rw [Params.point, map_zero]
  exact h z hz i

end OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Density
