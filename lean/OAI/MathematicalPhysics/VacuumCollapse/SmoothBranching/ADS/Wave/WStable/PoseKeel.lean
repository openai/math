module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.LABand
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.FPrice

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Size
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Reverse
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Tip

/-!
# Reducing a sideband to a finite Hermitian pencil

We prove reduction lemmas, then apply to both vertical pencils.

In the low sidebands we will have very explicit comparison columns.
They needn't form an invariant subspace, or have tiny equation error in
the ambient norm. Use the band graph theorem to pass to an invariant
space; we record here what is preserved.

* Precision for **columns with smaller mixed test errors**.
* Exact preservation of cyclic columns.
* A positive-semidefinite correction to leading order.
* Freedom to set a rank-one coefficient to zero for the spectral tests
  (infrared length, paired with a cyclic column).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable

set_option autoImplicit false

@[expose] public section
noncomputable section
section
namespace Keel
open scoped ZoomCalc.FPrice
open Pins TrackBand ZoomCalc Ultra
open scoped Matrix ComplexConjugate

variable [Zoom] {p : Pins} {ι : Type} [Fintype ι] [DecidableEq ι]

variable {a t e : ℝ} {b : TrackBand p} {H : p.V → p.V} {C U : ι → p.V}

/-- Allowed rank-one term. `H` is the more convenient form. -/
structure Ballast (b : TrackBand p) (H : p.V → p.V)
    (C : ι → p.V) (e : ℝ) (u : ι → KC) (k : KC) : Prop where
  price : Price e k
  bounded : Price 0 u
  cycle : b.g (p.frame C u) = 0
  rank (v w : p.V) :
    v.ip (b.g w) = v.ip (H w) +
      k * v.ip (b.J (p.frame C u)) * (p.frame C u).ip (b.J w)

/-- Tests in an approximately invariant frame. `a` is the price of
center entries; `t` is the price in mixed tests against the
excitations. `e` is the price of the rank coefficient. -/
structure Hull (b : TrackBand p) (H : p.V → p.V) (C U : ι → p.V)
    (a t e : ℝ) : Prop where
  good : b.Good
  herm : Herm H
  ballast : ∃ u k, Ballast b H C e u k
  narrow (i) : b.Narrow (C i)
  scale (i) : Price (-10) (C i)
  gram : ∃ G : Matrix ι ι ℂ, Shadows (b.gram C) G ∧
    ∀ y, G *ᵥ y = 0 → y = 0
  gate (i) : b.Narrow (U i)
  rates : 0 < t ∧ t ≤ a ∧ a ≤ t+t ∧ a ≤ e
  small (i j) : Price a ((C i).ip (H (C j)))
  test (v) (hv : p.row U v = 0) (hn : b.Narrow v) (hp : Price 0 v) :
    (Low 0 v → Negative H v) ∧
    (∀ i, Price 0 ((C i).ip (b.J v))) ∧
    (∀ i, Price t ((C i).ip (H v)))

section shadow

variable {A : Matrix ι ι KC} {A₀ : Matrix ι ι ℂ}

omit [Zoom] in
theorem det_ne {k : Type} [Field k] {m : Matrix ι ι k}
    (h : ∀ y, m *ᵥ y = 0 → y = 0) : m.det ≠ 0 := by
  intro hz
  obtain ⟨y, ne, ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  exact ne (h y ker)

theorem regular (h : Shadows A A₀) (h₀ : A₀.det ≠ 0) :
    A.det ≠ 0 ∧ Shadows A⁻¹ A₀⁻¹ := by
  have rep := Reads.rep A
  have conv := h.tendsto rep
  have hd : Shadows A.det A₀.det :=
    rep.det.shadows ((continuous_id.matrix_det.tendsto A₀).comp conv)
  have dense := hd.ne_zero h₀
  refine ⟨dense, (rep.inv_mat dense).shadows ?_⟩
  have ok := continuousAt_matrix_inv A₀ (by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ h₀)
  exact ok.tendsto.comp conv

end shadow

section ballast

variable {d d' : ℝ} {v w : p.V}

omit [DecidableEq ι] in
theorem frameLeft {u} (h : ∀ i, Price d ((C i).ip v)) (hu : Price d' u) :
    Price (d+d') ((p.frame C u).ip v) := by
  have us : Price d' (star u) := fun i => (hu.apply i).conj
  rw [frame_ip, add_comm]
  exact FPrice.dot us (show Price d (p.row C v) from h)

omit [DecidableEq ι] in
theorem Ballast.err {u k} (hb : Ballast b H C e u k)
    (bg : b.Good)
    (hv : ∀ i, Price d ((C i).ip (b.J v))) (hw : ∀ i, Price d' ((C i).ip (b.J w))) :
    Price (e+d+d') (v.ip (b.g w) - v.ip (H w)) := by
  have p1 := frameLeft hv hb.bounded
  have p2 := frameLeft hw hb.bounded
  rw [add_zero] at p1 p2
  rw [hb.rank, add_sub_cancel_left, ← bg.J.conj_ip _ v]
  exact (hb.price.mul p1.conj).mul p2

end ballast

namespace Hull
variable (h : Hull b H C U a t e)
include h

omit [DecidableEq ι] in
theorem positive : 0 < a := h.rates.1.trans_le h.rates.2.1

theorem grams : (b.gram C).det ≠ 0 ∧ Price 0 (b.gram C) ∧ Price 0 (b.gram C)⁻¹ :=
  let ⟨_, s, inject⟩ := h.gram
  let ⟨ne,r⟩ := regular s (det_ne inject)
  ⟨ne, s.price, r.price⟩

theorem spin (i j) : Price 0 ((C i).ip (b.J (C j))) := h.grams.2.1.entry i j

omit [DecidableEq ι] in
theorem trimmed {v w : p.V} {d d' s : ℝ}
    (hv : ∀ i, Price d ((C i).ip (b.J v))) (hw : ∀ i, Price d' ((C i).ip (b.J w)))
    (hs : Price s (v.ip (H w))) (hd : s ≤ e + d + d') :
    Price s (v.ip (b.g w)) := by
  obtain ⟨_,_,hb⟩ := h.ballast
  exact sub_add_cancel (v.ip (b.g w)) (v.ip (H w)) ▸ ((hb.err h.good hv hw).mono hd).add hs

theorem center_est : Price a (pairing b.g C) := fun i j =>
  h.trimmed (fun k => h.spin k i) (fun k => h.spin k j) (h.small i j)
    (by simpa only [add_zero] using h.rates.2.2.2)

theorem center : b.Center C :=
  ⟨h.narrow, h.scale, h.grams.1, h.grams.2.1, h.grams.2.2, h.center_est.high h.positive⟩

theorem mixed {v} (hu : p.row U v = 0) (hn : b.Narrow v) (hp : Price 0 v)
    (i) : Price t (v.ip (b.g (C i))) := by
  obtain ⟨_,x,y⟩ := h.test v hu hn hp
  rw [← h.good.herm.conj_ip]
  exact (h.trimmed (fun k => h.spin k i) x (y i)
    (by simpa only [add_zero] using h.rates.2.1.trans h.rates.2.2.2)).conj

theorem tests : b.Tests C U := by
  refine ⟨h.center, h.gate, fun v hv hn hp => ?_⟩
  obtain ⟨neg, off, _⟩ := h.test v hv hn hp.price
  refine ⟨?_, fun i => ?_, fun i => (h.mixed hv hn hp.price i).high h.rates.1⟩
  · obtain ⟨lt, low⟩ := neg hp.low
    obtain ⟨_,_,hb⟩ := h.ballast
    have err := (hb.err h.good off off).re
    rw [KC.sub_re, add_zero, add_zero] at err
    have pe := err.high (h.positive.trans_le h.rates.2.2.2)
    constructor
    · zprice +sign [lt, low, pe]
    · zprice [low, pe]
  · rw [← h.good.J.conj_ip]
    exact (off i).conj

end Hull

/-- Package the graph and witnesses to its construction. -/
structure Course (b : TrackBand p) (H : p.V → p.V) (C U : ι → p.V)
    (a t e : ℝ) where
  h : Hull b H C U a t e
  project : p.V → p.V
  fit : b.Fits ⟨C, project⟩
  gates (v) : project v = v ↔ p.row U v = 0
  f : TrackGraph p ι
  graph : b.Graph ⟨C, project⟩ f
  small (i) : Price t (f.z i - C i)
  speed : Price a f.d

theorem Hull.course [TrackTheory] (h : Hull b H C U a t e) :
    Nonempty (Course b H C U a t e) := by
  obtain ⟨x,fit,gates⟩ := TrackTheory.chart h.good h.tests
  obtain ⟨f,hf⟩ := (TrackTheory.graph h.good fit).exists
  have mixed (i) : Price t (x (b.g (C i))) :=
    TrackTheory.mixed h.good fit i fun v hv hn hp =>
      h.mixed ((gates v).mp hv) hn hp.price i
  obtain ⟨small,speed⟩ :=
    TrackTheory.refine_price h.good fit hf h.positive h.rates.1 h.center_est mixed
  rw [min_eq_right h.rates.2.1] at small
  rw [two_mul, min_eq_left h.rates.2.2.1] at speed
  exact ⟨⟨h,x,fit,gates,f,hf,small,speed⟩⟩

namespace Course
variable (c : Course b H C U a t e)

abbrev chart : TrackChart p ι := ⟨C, c.project⟩

def A : Matrix ι ι KC := pairing H c.f.z
def G : Matrix ι ι KC := b.gram c.f.z

def x (i) := c.f.z i - C i

theorem z (i) : c.f.z i = C i + c.x i := (add_sub_cancel ..).symm

theorem narrow (i) : b.Narrow (c.x i) :=
  (c.graph.center.narrow i).sub (c.h.narrow i)

theorem excited (i) : c.chart.Excited (c.x i) := c.graph.excited i

theorem gate (i) : p.row U (c.x i) = 0 :=
  (c.gates _).mp (c.excited i)

theorem price (i) : Price t (c.x i) := c.small i

theorem herm : c.Aᴴ = c.A := c.h.herm.pairing _

theorem herm_G : c.Gᴴ = c.G := c.h.good.gram _

variable [GenericTheory]

/-- Can apply unit excitation tests at price `t` by scaling up first. -/
theorem from_test {M : p.V → p.V} (hm : Herm M) {i : ι} {r d : ℝ}
    (test : ∀ v, p.row U v = 0 → b.Narrow v → Price 0 v → Price r ((C i).ip (M v)))
    {v} (hv : c.chart.Excited v) (hn : b.Narrow v) (hp : Price d v) :
    Price (r+d) ((C i).ip (M v)) := by
  have k := test _ ((c.gates _).mp (c.fit.ksmul hv (mon (-d)))) (hn.ksmul _)
    (by fprice [hp])
  rw [hm.map_ksmul, V.ip_ksmul] at k
  zprice [k]

theorem offJ {v} (hv : c.chart.Excited v) (hn : b.Narrow v) {d}
    (hp : Price d v) (i) : Price d ((C i).ip (b.J v)) := by
  simpa only [zero_add] using
    c.from_test c.h.good.J (fun v h n p => (c.h.test v h n p).2.1 i) hv hn hp

theorem z_off {v} (hv : c.chart.Excited v) (hn : b.Narrow v) {d}
    (hp : Price d v) (i) : Price d ((c.f.z i).ip (b.J v)) := by
  rw [c.z, V.add_ip]
  exact (c.offJ hv hn hp i).add
    (((c.price i).ip (c.h.good.J_price hp)).mono (le_add_of_nonneg_left c.h.rates.1.le))

theorem off (i j) : Price t ((C i).ip (b.J (c.x j))) :=
  c.offJ (c.excited _) (c.narrow _) (c.price _) _

theorem spin (i j) : Price 0 ((C i).ip (b.J (c.f.z j))) := by
  rw [c.z, c.h.good.J.map_add, V.ip_add]
  exact (c.h.spin ..).add ((c.off ..).mono c.h.rates.1.le)

theorem G_error (i j) : Price t (c.G i j - (C i).ip (b.J (C j))) := by
  change Price _ ((c.f.z i).ip (b.J (c.f.z j)) - _)
  rw [c.z j, c.h.good.J.map_add, V.ip_add, add_sub_right_comm]
  refine Price.add ?_ (c.z_off (c.excited _) (c.narrow _) (c.price _) _)
  rw [← V.sub_ip, ← c.h.good.J.conj_ip]
  exact (c.off ..).conj

theorem shadow {G₀} (h : Shadows (b.gram C) G₀) : Shadows c.G G₀ :=
  have err : Price t (c.G - b.gram C) := fun _ _ => c.G_error ..
  by simpa only [sub_add_cancel, zero_add] using (err.high c.h.rates.1).shadows.add h

/-- Relation of the reduced dynamics matrix to this pencil. -/
theorem equation_error (i j) :
    Price e ((c.G * c.f.d) i j - c.A i j) := by
  rw [G, ← c.graph.pairing c.h.good]
  obtain ⟨_,_,hb⟩ := c.h.ballast
  have r := hb.err c.h.good (fun i' => c.spin i' i) (fun j' => c.spin j' j)
  rw [add_zero, add_zero] at r
  exact r

/-- Added correction to center rows. -/
def kick (i j : ι) := (C i).ip (H (c.x j))

theorem kick_of_test {i : ι} {r : ℝ}
    (test : ∀ v, p.row U v = 0 → b.Narrow v → Price 0 v → Price r ((C i).ip (H v))) (j) :
    Price (r+t) (c.kick i j) :=
  c.from_test c.h.herm test (c.excited _) (c.narrow _) (c.price _)

theorem kick_price (i j) : Price (t+t) (c.kick i j) :=
  c.kick_of_test (fun v u n p => (c.h.test v u n p).2.2 i) j

/-- Graph column against excitation. -/
theorem residual_at {j} {r : ℝ} (hr : r ≤ e)
    (col : Price r (c.f.d.col j)) (i) :
    Price (t+r) ((c.x i).ip (H (c.f.z j))) := by
  have h₁ : Price (t+r) ((c.x i).ip (b.g (c.f.z j))) := by
    rw [c.graph.invariant, ← c.h.good.J.conj_ip]
    exact (frameLeft (c.z_off (c.excited _) (c.narrow _) (c.price _)) col).conj
  obtain ⟨_,_,hb⟩ := c.h.ballast
  have h₂ := hb.err c.h.good (fun k => c.off k i) (fun k => c.spin k j)
  rw [add_zero, add_comm e] at h₂
  simpa only [sub_sub_cancel] using h₁.sub (h₂.mono (add_le_add le_rfl hr))

theorem residual (i j) : Price (t+a) ((c.x i).ip (H (c.f.z j))) :=
  c.residual_at c.h.rates.2.2.2 (fun _ => c.speed.entry ..) i

theorem A_eq (i j) :
    c.A i j = (C i).ip (H (C j)) + c.kick i j + (c.x i).ip (H (c.f.z j)) := by
  change (c.f.z i).ip _ = _
  rw [c.z i, V.add_ip]
  congr 1
  rw [c.z j, c.h.herm.map_add, V.ip_add]
  rfl

theorem A_error (i j) :
    Price (t+a) (c.A i j - ((C i).ip (H (C j)) + c.kick i j)) := by
  rw [c.A_eq, add_sub_cancel_left]
  exact c.residual ..

theorem A_error₀ (i j) : Price (t+t) (c.A i j - (C i).ip (H (C j))) := by
  rw [c.A_eq, add_assoc, add_sub_cancel_left]
  exact (c.kick_price ..).add ((c.residual ..).mono (add_le_add le_rfl c.h.rates.2.1))

theorem A_price (i j) : Price a (c.A i j) := by
  have h := (c.A_error₀ i j).mono c.h.rates.2.2.1
  simpa only [sub_add_cancel] using h.add (c.h.small i j)

omit [GenericTheory] in
theorem recover (y : ι → KC) {r} (h : Price r (c.G *ᵥ y)) :
    Price r y := by
  have invPrice : Price 0 (c.G⁻¹) := c.graph.center.inverse
  have inv : IsUnit c.G.det := c.graph.center.det.isUnit
  have k := invPrice.mulVec h
  rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ inv, Matrix.one_mulVec, zero_add] at k

/-- More precision in the lower-order block if an entire column
has smaller entries. -/
theorem A_finer {j} {r} (hr : r ≤ t+t) (hr' : r ≤ e)
    (small : ∀ i, Price r ((C i).ip (H (C j)))) (i) :
    Price (t+r) (c.A i j - ((C i).ip (H (C j)) + c.kick i j)) := by
  rw [c.A_eq, add_sub_cancel_left]
  refine c.residual_at hr' (c.recover _ (fun k => ?_)) i
  have s := ((c.equation_error k j).mono hr').add
    (((c.A_error₀ k j).mono hr).add (small k))
  rw [sub_add_cancel, sub_add_cancel] at s
  exact s

/-- The PSD correction. -/
def rescue := -pairing H c.x

omit [GenericTheory] in
theorem rescue_herm : c.rescueᴴ = c.rescue := by
  rw [rescue, Matrix.conjTranspose_neg, c.h.herm.pairing]

private theorem normalize {v : p.V} (hv : v ≠ 0) :
    ∃ z : K, ExactPrice 0 (z • v) ∧ z ≠ 0 := by
  have s := v.size_pos.mpr hv
  refine ⟨_, ?_, (inv_pos.mpr s).ne'⟩
  have e : (v.size⁻¹ • v).size = 1 := by
    rw [v.size_ksmul, abs_of_pos (inv_pos.mpr s), inv_mul_cancel₀ s.ne']
  zprice [e, V.valZ_size (v.size⁻¹ • v)]

theorem rescue_pos (y : ι → KC) :
    0 ≤ (star y ⬝ᵥ c.rescue *ᵥ y).re := by
  rw [rescue, Matrix.neg_mulVec, dotProduct_neg, c.h.herm.pairing_mulVec, ← frame_ip,
    KC.neg_re, neg_nonneg]
  let v := p.frame c.x y
  change quad H v ≤ 0
  by_cases hv : v = 0
  · rw [hv, quad_zero]
  obtain ⟨z,hp,ne⟩ := normalize hv
  have gate := (c.gates _).mp (c.fit.ksmul (c.fit.frame c.excited y) z)
  have neg : quad H (z • v) < 0 :=
    ((c.h.test _ gate ((Supported.frame c.narrow y).ksmul z) hp.price).1 hp.low).1
  rw [c.h.herm.quad_ksmul] at neg
  exact le_of_not_gt fun h => neg.not_ge (mul_nonneg (sq_nonneg _) h.le)

theorem rescue_error (i j) : Price (t+a) (c.kick i j - c.rescue i j) := by
  have h := c.residual j i
  have r := h.conj
  rw [c.h.herm.conj_ip, c.z, V.add_ip] at r
  change Price _ (_ - -(c.x i).ip _)
  rw [sub_neg_eq_add]
  exact r

theorem rescued (i j) :
    Price (t+a) (c.A i j - ((C i).ip (H (C j)) + c.rescue i j)) := by
  have h := (c.A_error i j).add (c.rescue_error i j)
  rwa [← sub_sub, sub_add_sub_cancel, sub_sub] at h

/-! ## Cyclic directions -/

omit [GenericTheory] in
theorem frame (y : ι → KC) :
    p.frame c.f.z y = p.frame C y + p.frame c.x y := by
  rw [funext c.z, ← add_frame]
  rfl

private theorem not_kernel {y : ι → KC}
    (rel : b.g (p.frame C y) = 0)
    (hp : ExactPrice 0 (p.frame c.x y)) : False := by
  let v := p.frame c.x y
  have exc : c.chart.Excited v := c.fit.frame c.excited y
  have narrow : b.Narrow v := Supported.frame c.narrow y
  have eq : b.g v = b.J (p.frame c.f.z (c.f.d *ᵥ y)) := by
    have eq := c.graph.eqn c.h.good y
    rwa [c.frame y, c.h.good.herm.map_add, rel, zero_add] at eq
  have hv (u : ι → KC) (hu : Price a u) : Price a ((b.J (p.frame c.f.z u)).ip v) := by
    rw [c.h.good.J.ip]
    simpa only [zero_add] using frameLeft (c.z_off exc narrow hp.price) hu
  have dp : Price a (c.f.d *ᵥ y) := by
    apply c.recover
    rw [G, c.h.good.gram_mulVec, ← eq]
    intro i
    change Price _ ((c.f.z i).ip _)
    rw [← c.h.good.herm.ip, c.graph.invariant]
    exact hv _ (fun _ => c.speed.entry ..)
  have small := (hv _ dp).conj.re
  rw [← eq, V.conj_ip] at small
  have low := (c.fit.gap v exc narrow hp).2
  zprice [small, low, c.h.positive]

theorem cycle {u : ι → KC} (hu : b.g (p.frame C u) = 0) :
    p.frame c.f.z u = p.frame C u := by
  rw [c.frame, add_eq_left]
  by_contra ne
  obtain ⟨z,hp,_⟩ := normalize ne
  rw [V.ksmul, ← frame_smul] at hp
  exact c.not_kernel (by rw [frame_smul, c.h.good.herm.map_smul, hu, smul_zero]) hp

theorem cycle_col {i : ι} (hi : b.g (C i) = 0) :
    c.f.z i = C i := by
  simpa only [frame_single, one_smul] using
    c.cycle (u := Pi.single i 1) (by rw [frame_single, one_smul, hi])

theorem nullCol {i : ι} (hi : b.g (C i) = 0) (h : H (C i) = 0) (j) :
    c.A j i = 0 := by
  change (c.f.z j).ip _ = _
  rw [c.cycle_col hi, h, V.ip_zero]

/-! ## Spectral test -/

/-- Non-imaginary eigenvalues of the generator, in Hessian units,
must come from the pencil even with rank term omitted. -/
theorem spectrum {s : KC} (bad : (KC.I * b.u * s).re ≠ 0) {y : ι → KC}
    (eig : b.gen c.f *ᵥ y = (KC.I * b.u * s) • y) :
    c.A *ᵥ y = s • (c.G *ᵥ y) ∧ star y ⬝ᵥ c.G *ᵥ y = 0 := by
  have nz : KC.I * b.u * s ≠ 0 := by rintro h; rw [h, KC.zero_re] at bad; contradiction
  obtain ⟨nu,ns⟩ := mul_ne_zero_iff.mp nz
  have eig' := c.graph.eigen c.h.good eig
  rw [gen, Matrix.smul_mulVec, mul_smul _ s, smul_right_inj nu] at eig
  have eq := c.graph.eqn c.h.good y
  rw [eig, frame_smul, c.h.good.J.map_smul] at eq
  obtain ⟨u,k,hb⟩ := c.h.ballast
  let w := p.frame c.f.z y
  have hu : (p.frame C u).ip (b.J w) = 0 := by
    apply (mul_eq_zero.mp _).resolve_left ns
    rw [← V.ip_smul, ← eq, ← c.h.good.herm.ip, hb.cycle, V.zero_ip]
  rw [G, c.h.good.gram_mulVec, ← frame_ip]
  refine ⟨?_, (c.h.good.null bad eig').1⟩
  rw [A, c.h.herm.pairing_mulVec]
  funext i
  change (c.f.z i).ip (H w) = s * (c.f.z i).ip (b.J w)
  rw [← V.ip_smul, ← eq, hb.rank, hu, mul_zero, add_zero]

end Course

/-! ## Pencils and their ordinary shadows -/

variable {κ ν : Type}

omit [DecidableEq ι] in section

theorem dot {x y : ι → KC} {x₀ y₀} (hx : Shadows x x₀) (hy : Shadows y y₀) :
    Shadows (x ⬝ᵥ y) (x₀ ⬝ᵥ y₀) :=
  .sum fun _ _ => (hx.apply _).mul (hy.apply _)

theorem mv {A : Matrix κ ι KC} {y : ι → KC} {A₀ y₀}
    (h : Shadows A A₀) (g : Shadows y y₀) :
    Shadows (A *ᵥ y) (A₀ *ᵥ y₀) :=
  .pi fun _ => dot (.pi fun _ => h.entry ..) g

theorem mm {A : Matrix κ ι KC} {B : Matrix ι ν KC} {A₀ B₀}
    (h : Shadows A A₀) (g : Shadows B B₀) :
    Shadows (A * B) (A₀ * B₀) :=
  shadows_matrix_iff.mpr fun _ _ =>
    dot (.pi fun _ => h.entry ..) (.pi fun _ => g.entry ..)

omit [Fintype ι] in
theorem vs {x : ι → KC} {x₀} (h : Shadows x x₀) :
    Shadows (star x) (star x₀) :=
  .pi fun _ => (h.apply _).conj

omit [Fintype ι] in
/-- Read a frequency from a row (or from just a subset of the rows). -/
theorem frequency {x y : ι → KC} {x₀ y₀} {z : KC}
    (hx : Shadows x x₀) (hy : Shadows y y₀) (hn : y₀ ≠ 0) (eq : x = z • y) :
    ∃ z₀, Shadows z z₀ ∧ x₀ = z₀ • y₀ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  have s : Shadows z (x₀ i / y₀ i) := by
    have h := (hx.apply i).div (hy.apply i) hi
    rwa [eq, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ ((hy.apply i).ne_zero hi)] at h
  exact ⟨_, s, hx.uniq (eq.symm ▸ s.smul hy)⟩

theorem rescale {x : ι → KC} (hx : x ≠ 0) :
    ∃ c : KC, ∃ y₀, Shadows (c • x) y₀ ∧ y₀ ≠ 0 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  obtain ⟨i,_,h⟩ := Finset.exists_max_image Finset.univ (fun i => (x i).abs)
    ⟨j,Finset.mem_univ _⟩
  have pos := (KC.abs_pos.mpr hj).trans_le (h _ (Finset.mem_univ _))
  have l : Limited ((x i)⁻¹ • x) := by
    refine limited_pi_iff.mpr fun j => limited_norm_iff.mp
      (Limited.one.of_le (KC.abs_nonneg _) ?_)
    rw [Pi.smul_apply, smul_eq_mul, KC.abs_mul, KC.abs_inv]
    exact (inv_mul_le_one₀ pos).mpr (h _ (Finset.mem_univ _))
  obtain ⟨y₀,s⟩ := l
  refine ⟨_,_,s,?_⟩
  rintro rfl
  have t := s.apply i
  rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ (KC.abs_pos.mp pos)] at t
  exact zero_ne_one (t.uniq Shadows.one)

end

/-- An eigenvector of a Hermitian pencil, also null. -/
structure Ghost {F : Type} [Field F] [StarRing F] (A G : Matrix ι ι F) (z : F)
    (x : ι → F) : Prop where
  ne : x ≠ 0
  eig : A *ᵥ x = z • (G *ᵥ x)
  iso : star x ⬝ᵥ G *ᵥ x = 0

namespace Ghost

variable {A G : Matrix ι ι KC} {x : ι → KC} {z : KC}

omit [DecidableEq ι] in section

theorem scale (h : Ghost A G z x) (c : KC) :
    Ghost (c • A) G (c*z) x :=
  ⟨h.ne, by rw [Matrix.smul_mulVec, h.eig, mul_smul], h.iso⟩

theorem normalized (h : Ghost A G z x) :
    ∃ y y₀, Ghost A G z y ∧ Shadows y y₀ ∧ y₀ ≠ 0 := by
  obtain ⟨c,y₀,s,n⟩ := rescale h.ne
  refine ⟨_,_,⟨s.ne_zero n, ?_,?_⟩,s,n⟩
  · rw [Matrix.mulVec_smul, Matrix.mulVec_smul, h.eig, smul_comm c z]
  · rw [Matrix.mulVec_smul, star_smul, dotProduct_smul, smul_dotProduct, h.iso,
      smul_zero, smul_zero]

theorem iso_at (h : Ghost A G z x) (w : KC) :
    star x ⬝ᵥ (A - w • G) *ᵥ x = 0 := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, h.eig,
      dotProduct_smul, dotProduct_smul, h.iso, smul_zero, smul_zero, sub_self]

theorem shadow (h : Ghost A G z x) {x₀ A₀ G₀} (sx : Shadows x x₀) (nx : x₀ ≠ 0)
    (sA : Shadows A A₀) (sG : Shadows G G₀) (inj : ∀ y, G₀ *ᵥ y = 0 → y = 0) :
    ∃ z₀, Shadows z z₀ ∧ Ghost A₀ G₀ z₀ x₀ := by
  obtain ⟨z₀,sz,eq⟩ :=
    frequency (mv sA sx) (mv sG sx) (fun eq => nx (inj _ eq)) h.eig
  refine ⟨_,sz,nx,eq,?_⟩
  have iso := dot (vs sx) (mv sG sx)
  rw [h.iso] at iso
  exact iso.uniq Shadows.zero

end
end Ghost

namespace Course
variable [GenericTheory] (c : Course b H C U a t e)

theorem toGhost (hu : b.u ≠ 0) {l : KC} (bad : l.re ≠ 0) {x} (hx : x ≠ 0)
    (eig : b.gen c.f *ᵥ x = l • x) :
    ∃ z, KC.I * b.u * z = l ∧ Ghost c.A c.G z x := by
  have nu : KC.I * b.u ≠ 0 := mul_ne_zero KC.I_ne_zero ((KC.ofK_eq_zero _).not.mpr hu)
  obtain ⟨z,rfl⟩ : ∃ z, KC.I * b.u * z = l :=
    ⟨_, mul_inv_cancel_left₀ nu l⟩
  exact ⟨_,rfl,hx,(c.spectrum bad eig).1,(c.spectrum bad eig).2⟩

theorem stable [TrackTheory] (hu : b.u ≠ 0)
    (test : ∀ z x, Ghost c.A c.G z x → 0.898 < |(KC.I * b.u * z).re| → False)
    {r : ℝ} (hr : 500 * (Fintype.card ι + 1 : ℝ) ≤ r) :
    b.Stable r := by
  refine TrackTheory.stable c.h.good c.fit c.graph ?_ hr
  intro l x hx eig
  by_contra! bad
  have nz := abs_pos.mp (lt_trans (by norm_num) bad)
  obtain ⟨z,rfl,g⟩ := c.toGhost hu nz hx eig
  exact test _ _ g bad

/-- Compute the limiting scaled dynamics, when the rank term
is negligible at this scale. Supplies the matrix fact needed for
passing the intertwining identity to the limit. -/
theorem shadow_speed {belt : K} {G₀ A₀ : Matrix ι ι ℂ} {r : ℝ}
    (sG : Shadows c.G G₀) (ng : ∀ y, G₀ *ᵥ y = 0 → y = 0)
    (sA : Shadows (((belt : KC) * (KC.I * b.u)) • c.A) A₀)
    (gap : 0 < r + e)
    (price : Price r ((belt : KC) * (KC.I * b.u))) :
    Shadows (belt • b.gen c.f) (G₀⁻¹ * A₀) := by
  let k := (belt : KC) * (KC.I * b.u)
  have err : Price e (c.G * c.f.d - c.A) := c.equation_error
  have row : Shadows (k • (c.G * c.f.d)) A₀ := by
    have h := ((price.smul err).high gap).shadows.add sA
    rwa [smul_sub, sub_add_cancel, zero_add] at h
  obtain ⟨ne,sI⟩ := regular sG (det_ne ng)
  have h := mm sI row
  rw [Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ne.isUnit,
    Matrix.one_mul] at h
  unfold k at h
  rw [mul_smul, ← KC.algebraMap_apply, IsScalarTower.algebraMap_smul] at h
  exact h

end Course

/-! ## Splitting a cyclic zero pair -/

section
omit [Zoom]
variable {F : Type} [Field F] [StarRing F] {A G : Matrix ι ι F} {z : F}
open Matrix

/-- A dual coupling. If `A t = 0` but `G t ≠ 0`, adding this with
`h = G t` can make the leading-order Hessian nonsingular. -/
def brace (h w : ι → F) : Matrix ι ι F :=
  vecMulVec h (star w) + vecMulVec w (star h)

/-- A nonzero root must still be a root after adding a brace across
the cyclic direction and its conjugate variable. -/
theorem Ghost.braced {x : ι → F} (g : Ghost A G z x) (nz : z ≠ 0)
    (ha : Aᴴ = A) (hg : Gᴴ = G) (v w : ι → F) (hv : A *ᵥ v = 0)
    (null : star v ⬝ᵥ G *ᵥ v = 0) :
    (A + brace (G *ᵥ v) w - z • G).det = 0 := by
  let P := A - z • G
  have det : P.det = 0 :=
    exists_mulVec_eq_zero_iff.mp ⟨x,g.ne,by
      unfold P
      rw [sub_mulVec, smul_mulVec, g.eig, sub_self]⟩
  have col : P *ᵥ v = (-z) • (G *ᵥ v) := by
    unfold P
    rw [sub_mulVec, hv, smul_mulVec, zero_sub, neg_smul]
  have row : star v ᵥ* P = (-z) • star (G *ᵥ v) := by
    unfold P
    rw [vecMul_sub, vecMul_smul, ← ha, ← star_mulVec, hv, star_zero,
      zero_sub, neg_smul, star_mulVec, hg]
  let c := (-z)⁻¹
  have cancel (M : Matrix ι ι F) : c • (-z) • M = M :=
    inv_smul_smul₀ (neg_ne_zero.mpr nz) _
  let L := vecMulVec w (star v)
  let U := vecMulVec v (star w)
  have fac : (1 + c • L) * (P * (1 + c • U)) = P + brace (G *ᵥ v) w := by
    unfold L U brace
    rw [mul_add P, mul_one, Matrix.mul_smul, mul_vecMulVec, col, smul_vecMulVec, cancel,
      add_mul, one_mul, Matrix.smul_mul, mul_add, vecMulVec_mul, row,
      vecMulVec_mul_vecMulVec, null, zero_smul, vecMulVec_zero, add_zero,
      vecMulVec_smul, cancel, add_assoc]
  rw [add_sub_right_comm, ← fac, det_mul, det_mul, det, zero_mul, mul_zero]

end

/-! ## A two-scale zero-cluster test -/

section Split
open Sum (inl inr)
open Matrix
variable [Fintype κ] [DecidableEq κ]

/-- Shape needed to clear unwanted small modes in a two-scale Hermitian
pencil. This is used *after* splitting any exact cyclic zero pair.
Units: larger energy scale is one; smaller has price `r`. -/
structure Split (A G : Matrix (ι ⊕ κ) (ι ⊕ κ) KC) (r : ℝ) : Prop where
  major : ∃ M : Matrix ι ι ℂ, M.det ≠ 0 ∧
    (∀ i j, Shadows (A (inl i) (inl j)) (M i j)) ∧
    (∀ i j, Limited (G (inl i) (inl j)))
  minor : ∃ N : Matrix κ κ ℂ, N.det ≠ 0 ∧
    (∀ i j, Shadows (G (inr i) (inr j)) (N i j))
  speed (i : κ) : ∃ w : K, Price r w ∧
    ∀ j, High r (A (inr i) (inr j) - w * G (inr i) (inr j))
  cross (i : ι) (j : κ) :
    High (r/2) (A (inl i) (inr j)) ∧ High (r/2) (A (inr j) (inl i)) ∧
    High 0 (G (inl i) (inr j)) ∧ High 0 (G (inr j) (inl i))

variable {A G : Matrix (ι ⊕ κ) (ι ⊕ κ) KC} {r : ℝ} {z : KC}

private theorem samePrice {q} {w : K} (pq : ExactPrice q z) (bad : Low r z.im)
    (pw : Price r w) : ExactPrice q ((w:KC)-z) := by
  have bad' : Low r ((w:KC)-z).im := by
    simpa only [KC.sub_im, KC.ofK_im, zero_sub] using bad.neg
  zprice [pq,bad,pw,bad']

private theorem crossScale {q} (pq : ExactPrice q z) (lo : 0 ≤ q) (hi : q ≤ r)
    {x y c : KC} (hx : High (r/2) x) (hy : High 0 y) (hc : Price (-(q/2)) c) :
    Shadows ((x-z*y)*c) 0 := by
  have h : High (q/2) (x-z*y) := by zprice [pq, hx, hy, lo, hi]
  exact (show High 0 _ from by zprice [h,hc]).shadows

/-- If the small-scale block has just its real speeds to leading order,
then any spectrum limiting to zero has imaginary part small even on
the smaller scale. -/
theorem Split.test (s : Split A G r) (sz : Shadows z 0) (bad : Low r z.im) :
    (A - z • G).det ≠ 0 := by
  obtain ⟨M,dm,sm,sg⟩ := s.major
  obtain ⟨N,dn,sn⟩ := s.minor
  choose w pw lead using s.speed
  obtain ⟨q,hq⟩ : ∃ q, ExactPrice q z :=
    ⟨_, exactPrice_iff_valZ.mpr <|
      (EReal.coe_toReal (by zprice [bad]) (bot_lt_valZ z).ne').symm⟩
  have lo := sz.price.le hq.low
  have hi := hq.price.im.le bad

  -- Scale columns and rows of the second block (price -q/2 each),
  -- splitting each inverse detuning factor. This kills both crosses.
  let c : KC := mon (-(q/2))
  have pc : ExactPrice (-(q/2)) c := (ExactPrice.mon _).ofK
  let d (i) : KC := w i - z
  have pd (i) : ExactPrice q (d i) := samePrice hq bad (pw _)
  let R : ι ⊕ κ → KC := Sum.elim (fun _ => 1) (fun i => (d i)⁻¹ * c⁻¹)
  let C : ι ⊕ κ → KC := Sum.elim (fun _ => 1) (fun _ => c)
  let Z := diagonal R * (A - z • G) * diagonal C
  suffices shadow : Shadows Z (fromBlocks M 0 0 N) by
    have h := regular shadow (by rw [det_fromBlocks_zero₂₁]; exact mul_ne_zero dm dn)
    intro he
    exact h.1 (by unfold Z; rw [det_mul, det_mul, he, mul_zero, zero_mul])
  refine shadows_matrix_iff.mpr fun i j => ?_
  unfold Z
  rw [mul_diagonal, diagonal_mul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rcases i with i|i <;> rcases j with j|j <;>
    simp only [R, C, Sum.elim_inl, Sum.elim_inr, one_mul, mul_one]
  · obtain ⟨_,h⟩ := sg i j
    change Shadows _ (M i j)
    simpa only [zero_mul, sub_zero] using (sm i j).sub (sz.mul h)
  · exact crossScale hq lo hi (s.cross i j).1 (s.cross i j).2.2.1 pc.price
  · rw [mul_comm]
    exact crossScale hq lo hi (s.cross j i).2.1 (s.cross j i).2.2.2
      (by fprice [pc,pd])
  · have h := ((pd i).inv.price.mul_high ((lead i j).mono hi))
    rw [neg_add_cancel] at h
    have id (x y : KC) : x - z*y = x - w i*y + d i*y := by
      unfold d
      rw [sub_mul, ← add_sub_assoc, sub_add_cancel]
    rw [mul_right_comm, mul_assoc _ c⁻¹, inv_mul_cancel₀ pc.ne_zero, mul_one, id, mul_add,
      inv_mul_cancel_left₀ (pd i).ne_zero]
    change Shadows _ (N i j)
    simpa only [zero_add] using h.shadows.add (sn i j)

end Split

end Keel
end

/-!
# Vertical sectors: from motion and spin tests to gap and observation

* A cyclic translation (exact kernel vector).
* On reduction by it, the leading motion pencil has invertible
  energy matrix, by radical reversal. Nonzero-speed limiting-vertical
  motion modes may grow fast (the exception); their radial observation
  and its time derivative detect the entire nonzero spectrum.
* Near zero speed use two scales. The remaining (spin) block is
  important here.
-/

open Pack WGeo Mem ZoomCalc Ultra Fan Keel Pins TrackBand Matrix
open Complex (I)
open scoped ComplexConjugate

variable [Request] [Design]

namespace Dome

abbrev rise := 1 - a₀

theorem big {q : ℚ} (hq : Slot.Coarse q) : 200000 ≤ c q :=
  le_trans ((by decide : 200000 ≤ (2:ℕ)^18).trans
    (pow_le_pow_right₀ (by decide) (by decide))) <|
  (Slot.step_spec Request.k).base.le.trans (c_start hq)

theorem range : 0.999 ≤ rise ∧ rise ≤ 1 := by
  have h : (200000:ℝ) ≤ c 20 := by exact_mod_cast big (q:=20) (by decide)
  have := one_div_le_one_div_of_le (by norm_num) h
  unfold rise a₀
  exact ⟨by linarith, sub_le_self _ (by positivity)⟩

variable [Book]

theorem room [SmallBook] {n : ℕ} (h : n ≤ 100 * book.n) :
    500 * (n + 1 : ℝ) ≤ c 19 := by
  suffices 500 * (n + 1) ≤ c 19 by exact_mod_cast this
  apply le_trans _ (c_step (p:=10) (by decide) (by decide) (by decide))
  have top := (Slot.step_spec (c 10)).pow
  apply le_trans _ top.le
  have bot := big (q:=10) (by decide)
  have sq := Nat.mul_le_mul_right (c 10) bot
  refine le_trans (b := c 10 ^ 2) ?_ (Nat.pow_le_pow_right (by omega)
    (Nat.le_add_right_of_le (by omega)))
  rw [pow_two]
  have := SmallBook.size
  omega

theorem total_pos : 0 < book.total :=
  Finset.sum_pos (fun _ _ => book_good.m_pos _) Finset.univ_nonempty

theorem factor_pos : 0 < book.factor :=
  div_pos (one_div_pos.mpr (Nat.cast_pos.mpr (c_pos (by decide)))) total_pos

omit [Request] [Design] [Book] in
theorem target_pos : 0 < target := by unfold target; norm_num

section
variable [Block]

theorem cursor_price : ExactPrice (-(2*rise)) cursor := by
  unfold cursor
  zprice [factor_pos, target_pos, plank_price]

theorem cursor_price' : Price (-2) cursor :=
  cursor_price.price.mono (by linarith [range.2])

/-- Plume-scaled Hessian per unit leading energy. -/
def swell : K := (plume * (K.real book.factor)^2)⁻¹
theorem swell_price : ExactPrice (-rise) swell := by
  unfold swell
  zprice [factor_pos, plume_price]

omit [Block] in def delay : ℂ := -I * book.factor / target
omit [Block] in theorem delay_ne : delay ≠ 0 :=
  div_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr factor_pos.ne')) (Complex.ofReal_ne_zero.mpr target_pos.ne')

theorem swell_relation :
    Shadows ((plume:KC)*(KC.I * cursor)/swell) delay := by
  have sf := (Shadows.real book.factor).ofK
  have st := (Shadows.real target).ofK
  have hf := sf.ne_zero (Complex.ofReal_ne_zero.mpr factor_pos.ne')
  have hp := plume_price.ofK.ne_zero
  convert (Shadows.I.neg.mul sf).div st (Complex.ofReal_ne_zero.mpr target_pos.ne') using 1
  simp only [swell,cursor,plank,KC.ofK_mul,KC.ofK_pow,KC.ofK_inv,KC.ofK_neg]
  field_simp
  rfl

theorem drifting {z : KC} (bad : 0.898 < |(KC.I * cursor * z).re|) :
    Low rise ((swell:KC)*z).im := by
  rw [KC.mul_re, KC.mul_re, KC.mul_im] at bad
  simp only [KC.I_re, KC.I_im, KC.ofK_re, KC.ofK_im, zero_mul, one_mul,
    sub_zero, zero_add, zero_sub, abs_neg] at bad
  rw [KC.mul_im, KC.ofK_re, KC.ofK_im, zero_mul, add_zero]
  have l : Low 0 (0.898:K) := by zprice []
  zprice +sign [l,bad,cursor_price,swell_price]

/-! Symmetry covers the opposite sign in both vertical and horizontal sectors. -/

section
open Fan.FanTheory
variable [Loom] [WGeo.Prime] [Rotor] [Through] [FanTheory] [GenericTheory]

private theorem tail_sharp {x}
    (hx : Supported (fun i => tail i = 1) x) : Supported (fun i => tail i = 1) (sharp x) := by
  intro i ne
  by_contra miss
  have core : Core (sharp (pins.e i)) := by
    apply core_sharp.mpr
    intro j hj
    rw [Pins.e_apply, ite_eq_right (show j ≠ i by rintro rfl; contradiction)]
  have zero : x.ip (sharp (pins.e i)) = 0 :=
    V.ip_disjoint fun j hj => core j (hx j hj)
  apply ne
  rw [← V.e_ip, ← sharp_sharp (pins.e i), ip_sharp, V.conj_ip, zero]

theorem unit_band {L u : K} {b : Bool} {r : ℝ}
    (s : (band L u 1 b).Stable r) {k : K} (hk : |k| = 1) :
    (band L u k b).Stable r := by
  rcases (abs_eq (by norm_num : (0:K) ≤ 1)).mp hk with rfl|rfl
  · exact s
  obtain ⟨G,h,t,pos⟩ := s
  let B x := sharp (G (sharp x))
  have j x : sharp (B x) = G (sharp x) := sharp_sharp _
  have lifts : Lifts B := (sharp_lifts.post h.lifts).post sharp_lifts
  refine ⟨B, ⟨lifts,lifts, fun x y => ?_⟩,fun x hx => ?_,fun x hx => ?_⟩
  · apply (starRingEnd KC).injective
    rw [← ip_sharp, ← ip_sharp, j, j, h.ip]
  · unfold B
    rw [t _ (tail_sharp hx), sharp_sharp]
  · have nz : sharp x ≠ 0 := fun e =>
      hx (by rw [← sharp_sharp x,e]; exact map_zero sharpLinear)
    have o := pos _ nz
    have op : (band L u 1 b).rhs (sharp x) = sharp ((band L u (-1) b).rhs x) := by
      change (KC.I * u) • Fan.J (H L 1 b _) =
        sharp ((KC.I * u) • Fan.J (H L (-1) b _))
      rw [sharp_smul, sharp_J, sharp_H L GoodK.one.neg, neg_neg,
        map_mul, KC.conj_I, KC.conj_ofK, neg_mul, neg_smul, smul_neg, neg_neg]
    rw [V.sq_size]
    rw [V.sq_size, ← j x, op] at o
    simpa only [ip_sharp, KC.conj_re] using o

end

end

section
variable [Block]
variable {M S : Type} [Fintype M] [Fintype S] [DecidableEq M] [DecidableEq S]

/-- Leading motion energy, motion and spin signatures. `t` is
simultaneous translation, or zero in the tilt case. -/
structure Forms (M S : Type) where
  energy : Matrix M M ℂ
  motion : Matrix M M ℂ
  spin : Matrix S S ℂ
  t : M → ℂ

namespace Forms

section
variable (f : Forms M S)

def A := fromBlocks f.energy 0 0 (0 : Matrix S S ℂ)
def G := fromBlocks f.motion 0 0 f.spin

structure Rank : Prop where
  motion : f.motion.det ≠ 0
  spin : f.spin.det ≠ 0
  brace : (f.energy + Keel.brace (f.motion *ᵥ f.t) f.t).det ≠ 0

variable [Loom] [WGeo.Prime] [Rotor] [Through]

open Sum (inl inr)

abbrev B (L k : K) := band L cursor k false
abbrev h (k : K) := H 0 k false

/-- Required tests. `C` lists motion and spin columns. `U`
specifies the conditions cutting out excitations. -/
structure Tests (L k : K) (C U : M ⊕ S → pins.V) : Prop where
  good : (B L k).Good
  herm : Herm (h k)
  ballast : ∃ u c, Ballast (B L k) (h k) C (2*rise) u c
  narrow (i) : Thin (C i)
  scale (i) : Price (-10) (C i)
  gate (i) : Thin (U i)
  motion (i j) : Shadows ((swell:KC) * (C (inl i)).ip (h k (C (inl j)))) (f.energy i j)
  spin (i : S) : ∃ w : K, Price (2*rise) w ∧ ∀ j,
    High (2*rise) ((C (inr i)).ip (h k (C (inr j))) -
      w * (C (inr i)).ip (Fan.J (C (inr j))))
  gMotion (i j) : Shadows ((C (inl i)).ip (Fan.J (C (inl j)))) (f.motion i j)
  gSpin (i j) : Shadows ((C (inr i)).ip (Fan.J (C (inr j)))) (f.spin i j)
  cross (i j) :
    High (1.5*rise) ((C (inl i)).ip (h k (C (inr j)))) ∧
    High 0 ((C (inl i)).ip (Fan.J (C (inr j))))
  test (v) (hv : pins.row U v = 0) (hn : Thin v) (hp : Price 0 v) :
    (Low 0 v → Negative (h k) v) ∧
    (∀ i, Price 0 ((C i).ip (Fan.J v))) ∧
    (∀ i, Price 0.89 ((C (inl i)).ip (h k v))) ∧
    (∀ i, Price 1.2 ((C (inr i)).ip (h k v)))
  cycle : ∃ t : M → KC, Shadows t f.t ∧
    let v := pins.frame C (Sum.elim t 0)
    (B L k).g v = 0 ∧ h k v = 0 ∧ v.ip (Fan.J v) = 0 ∧
      ∀ i, High (rise/2) ((C (inr i)).ip (Fan.J v))

abbrev Graph (L k : K) (C U : M ⊕ S → pins.V) :=
  Course (B L k) (h k) C U rise 0.89 (2*rise)

end

open Sum (inl inr)
variable {f : Forms M S}

omit [Request] [Design] [Book] [Block] in
theorem Rank.g (r : f.Rank) (y) (hy : f.G *ᵥ y = 0) : y = 0 := by
  by_contra ne
  have z := Matrix.exists_mulVec_eq_zero_iff.mp ⟨y,ne,hy⟩
  rw [G, det_fromBlocks_zero₁₂] at z
  exact (mul_ne_zero r.motion r.spin) z

namespace Tests
variable [Loom] [WGeo.Prime] [Rotor] [Through]
  {L k : K} {C U : M ⊕ S → pins.V} (w : f.Tests L k C U)

include w
omit [DecidableEq M] [DecidableEq S] in section

theorem spinHigh (i j) : High (1.5*rise) ((C i).ip (h k (C (inr j)))) := by
  rcases i with i|i
  · exact (w.cross i j).1
  obtain ⟨_,p,l⟩ := w.spin i
  zprice [l j,p,(w.gSpin i j).price,range.1]

theorem crossG (i j) : High 0 ((C (inr j)).ip (Fan.J (C (inl i)))) := by
  have herm : Herm Fan.J := w.good.J
  rw [← herm.conj_ip]
  exact (w.cross i j).2.conj

theorem gram : Shadows ((B L k).gram C) f.G := by
  refine shadows_matrix_iff.mpr fun i j => ?_
  rcases i with i|i <;> rcases j with j|j
  · exact w.gMotion i j
  · exact (w.cross i j).2.shadows
  · exact (w.crossG j i).shadows
  · exact w.gSpin i j

theorem leading (i j) :
    Shadows ((swell:KC) * (C i).ip (h k (C j))) (f.A i j) := by
  rcases j with j|j
  · rcases i with i|i
    · exact w.motion i j
    rw [← w.herm.conj_ip]
    apply High.shadows
    zprice [w.spinHigh (inl j) i, swell_price, range.1]
  · have H : f.A i (inr j) = 0 := by cases i <;> rfl
    rw [H]
    apply High.shadows
    zprice [w.spinHigh i j, swell_price, range.1]

end

theorem graph [TrackTheory] (r : f.Rank) :
    Nonempty (Graph L k C U) := by
  refine Hull.course ⟨w.good,w.herm,w.ballast,w.narrow,w.scale,
    ⟨_,w.gram,r.g⟩,w.gate,?_,fun i j => ?_,fun v hv hn hp => ?_⟩
  · obtain ⟨lo,hi⟩ := range
    exact ⟨by norm_num, by linarith only [lo], by linarith only [hi], by linarith only [lo]⟩
  · zprice [(w.leading i j).price,swell_price]
  · obtain ⟨gap,off,test,test'⟩ := w.test v hv hn hp
    refine ⟨gap,off, fun i => ?_⟩
    rcases i with i|i
    · exact test i
    · exact (test' i).mono (by norm_num)

variable [GenericTheory] (d : Graph L k C U)
local notation "E" => (swell:KC) • d.A

theorem shadowsE : Shadows E f.A := by
  refine shadows_matrix_iff.mpr fun i j => ?_
  rw [Matrix.smul_apply, smul_eq_mul]
  have h : High 0 ((swell:KC) * (d.A i j - (C i).ip (h k (C j)))) :=
    (swell_price.ofK.price.mul (d.A_error₀ i j)).high (by linarith only [range.2])
  simpa only [mul_sub, sub_add_cancel, zero_add] using h.shadows.add (w.leading i j)

theorem crossE (i j) : High (rise/2) ((E) i (inr j)) := by
  rw [Matrix.smul_apply, smul_eq_mul]
  zprice [w.spinHigh i j,d.A_error₀ i (inr j),swell_price,range.2]

theorem crossSig (i j) : High 0 (d.G (inl i) (inr j)) := by
  have g : Price 0.89 (d.G (inl i) (inr j) -
      (C (inl i)).ip (Fan.J (C (inr j)))) := d.G_error ..
  zprice [(w.cross i j).2,g]

theorem spinError (i j) :
    High (2*rise) (d.A (inr i) (inr j) - (C (inr i)).ip (h k (C (inr j)))) := by
  have r := d.A_finer (r:=1.5*rise) (by linarith only [range.2])
    (by linarith only [range.1]) (fun k => (w.spinHigh k j).price) (inr i)
  rw [← sub_sub] at r
  have t := d.kick_of_test (fun v a b c => (w.test v a b c).2.2.2 i) (inr j)
  zprice [r,t,range.2]

theorem speed (i) : ∃ v : K, Price rise v ∧ ∀ j,
    High rise ((E) (inr i) (inr j) - v * d.G (inr i) (inr j)) := by
  obtain ⟨z,p,hz⟩ := w.spin i
  refine ⟨swell * z, by zprice [swell_price,p], fun j => ?_⟩
  rw [Matrix.smul_apply, smul_eq_mul, KC.ofK_mul, mul_assoc, ← mul_sub]
  have jerr : Price 0.89 (d.G (inr i) (inr j) -
      (C (inr i)).ip (Fan.J (C (inr j)))) := d.G_error ..
  have err := (w.spinError d i j).add (hz j)
  rw [sub_add_sub_cancel] at err
  have small := p.ofK.mul jerr
  rw [mul_sub (z:KC)] at small
  have r := err.sub (small.high (lt_add_of_pos_right _ (by norm_num)))
  rw [sub_sub_sub_cancel_right] at r
  zprice [swell_price,r]

omit w [GenericTheory] in
theorem hermE : (E)ᴴ = E := by
  rw [conjTranspose_smul, d.herm, ← starRingEnd_apply, KC.conj_ofK]

theorem split (r : f.Rank) {t} (st : Shadows t f.t)
    (minor : ∀ i : S, High (rise/2) ((d.G *ᵥ Sum.elim t 0) (inr i))) :
    Split ((E) + brace (d.G *ᵥ Sum.elim t 0) (Sum.elim t 0)) d.G rise := by
  let v : M ⊕ S → KC := Sum.elim t 0
  have sv : Shadows v (Sum.elim f.t 0) := .pi (by
    rintro (i|i)
    · exact st.apply i
    · exact Shadows.zero)
  have g := d.shadow w.gram
  let y := d.G *ᵥ v
  have sy (i) : Shadows (y (inl i)) ((f.motion *ᵥ f.t) i) := by
    have h := (mv g sv).apply (inl i)
    rw [G, fromBlocks_mulVec, zero_mulVec, add_zero] at h
    exact h
  refine ⟨⟨_,r.brace,fun i j => ?_,fun _ _ => (g.entry ..).limited⟩,
    ⟨_,r.spin,fun i j => g.entry (inr i) (inr j)⟩,fun i => ?_,fun i j => ?_⟩
  · exact ((w.shadowsE d).entry (inl i) (inl j)).add
      (((sy i).mul (st.apply j).conj).add ((st.apply i).mul (sy j).conj))
  · simpa only [brace, Matrix.add_apply, vecMulVec_apply, Pi.star_apply,
      Sum.elim_inr, Pi.zero_apply, star_zero, mul_zero, zero_mul, add_zero] using w.speed d i
  · have e := w.crossE d (inl i) j
    have s := w.crossSig d i j
    simp only [brace, Matrix.add_apply, vecMulVec_apply, Pi.star_apply,
      Sum.elim_inr, Pi.zero_apply, Sum.elim_inl, star_zero, mul_zero,
      zero_add, zero_mul, add_zero]
    refine ⟨e.add ?_, High.add ?_ ?_, s, ?_⟩
    · simpa only [zero_add] using! (st.apply i).price.mul_high (minor j).conj
    · rw [← hermE d]
      exact e.conj
    · simpa only [add_zero] using! (minor j).mul_price (st.apply i).conj.price
    · rw [← d.herm_G]
      exact s.conj

theorem away (r : f.Rank) {z x} (g : Ghost (E) d.G z x)
    (bad : Low rise z.im) : ¬ Shadows z 0 := by
  intro sz
  obtain ⟨t,st,kernel,zero,null,sm⟩ := w.cycle
  let v : M ⊕ S → KC := Sum.elim t 0
  have braceCycle := d.cycle kernel
  have annihilate : (E) *ᵥ v = 0 := by
    rw [smul_mulVec, Course.A, d.h.herm.pairing_mulVec, braceCycle, zero]
    have r0 : pins.row d.f.z 0 = 0 := funext fun _ => V.ip_zero _
    rw [r0, smul_zero]
  have iso : star v ⬝ᵥ d.G *ᵥ v = 0 := by
    rw [Course.G, w.good.gram_mulVec, ← frame_ip, braceCycle]
    exact null
  have high (i) : High (rise/2) ((d.G *ᵥ v) (inr i)) := by
    have p : Price 0 v := by
      rintro (i|i)
      · exact (st.apply i).price
      · exact Price.zero
    have pe : Price 0.89 (d.G - (B L k).gram C) := d.G_error
    have diff := pe.mulVec p
    rw [sub_mulVec, w.good.gram_mulVec, add_zero] at diff
    simpa only [Pi.sub_apply, sub_add_cancel] using!
      ((diff.apply (inr i)).high (by linarith only [range.2])).add
        (show High _ (pins.row C ((B L k).J (pins.frame C v)) (inr i)) from sm i)
  exact (w.split d r st high).test sz bad
    (g.braced (by zprice [bad]) (hermE d) d.herm_G v v annihilate iso)

theorem stable [SmallBook] [TrackTheory] (r : f.Rank)
    (size : Fintype.card (M ⊕ S) ≤ 100 * book.n)
    (none : ∀ z x, Ghost f.A f.G z x → z = 0) :
    (B L k).Stable (c 19) := by
  obtain ⟨d⟩ := w.graph r
  refine d.stable cursor_price.ne_zero (fun z x g bad => ?_) (room size)
  obtain ⟨_,_,g,sy,ne⟩ := (g.scale swell).normalized
  obtain ⟨_,sz,g₀⟩ := g.shadow sy ne (w.shadowsE d) (d.shadow w.gram) r.g
  exact w.away d r g (drifting bad) ((none _ _ g₀) ▸ sz)

theorem scale_speed (r : f.Rank) :
    Shadows (plume • (B L k).gen d.f) (f.G⁻¹ * (delay • f.A)) := by
  refine d.shadow_speed (d.shadow w.gram) r.g ?_ (r:= -rise)
    (by linarith only [range.1]) ?_
  · have t := swell_relation.smul (w.shadowsE d)
    rw [← mul_smul, div_mul_cancel₀ _ swell_price.ofK.ne_zero] at t
    exact t
  · change Price _ ((plume:KC) * (KC.I * cursor))
    zprice [plume_price,cursor_price]

theorem score_test (r : f.Rank) (l : KC) (x) (ne : x ≠ 0)
    (eig : (B L k).gen d.f *ᵥ x = l • x) (bad : l.re < -0.9) :
    ¬ Shadows (plume • l) 0 := by
  obtain ⟨z,rfl,g⟩ := d.toGhost cursor_price.ne_zero
    ((lt_trans bad (by norm_num)).ne) ne eig
  change (KC.I * cursor * z).re < _ at bad
  have step := drifting (lt_of_lt_of_le
    ((by norm_num : (0.898:K) < - -0.9).trans (neg_lt_neg bad)) (neg_le_abs _))
  intro h
  apply w.away d r (g.scale swell) step
  have eq : plume • ((KC.I * cursor) * z) =
      ((plume:KC)*(KC.I * cursor)/swell) * ((swell:KC)*z) := by
    rw [← mul_assoc, div_mul_cancel₀ _ swell_price.ofK.ne_zero, mul_assoc (plume:KC),
      Algebra.smul_def, KC.algebraMap_apply]
  change Shadows (plume • ((KC.I * cursor) * z)) 0 at h
  have t := (swell_relation.inv delay_ne).mul h
  rwa [mul_zero, eq, inv_mul_cancel_left₀ (swell_relation.ne_zero delay_ne)] at t

end Tests

/-! ## The exceptional sector. Transfer detection to the fast dual. -/

section
omit [Block]

/-- Radial sensor rows `q` detect motion and annihilate spin in
the limit. For two dark observations, the first vector must have
no motion. This suffices since the fast generator is invertible. -/
def Detect (f : Forms M S) (q : Matrix Chamber (M ⊕ S) ℝ) : Prop :=
  ∀ y y' : M ⊕ S → ℝ, q *ᵥ y = 0 → q *ᵥ y' = 0 →
    delay • (f.energy *ᵥ Complex.ofReal ∘ y ∘ inl) =
      f.motion *ᵥ Complex.ofReal ∘ y' ∘ inl → Complex.ofReal ∘ y ∘ inl = 0

omit [Request] [Design] [Book] in
private theorem castmv {m n : Type} [Fintype n] (W : Matrix m n ℝ) (x : n → ℝ) :
    Complex.ofReal ∘ (W *ᵥ x) = W.map Complex.ofReal *ᵥ Complex.ofReal ∘ x :=
  funext (Complex.ofRealHom.map_mulVec W x)

theorem detected (r : f.Rank) {q} (det : f.Detect q)
    {n : ℕ} {W : Matrix (M ⊕ S) (Fin n) ℝ} {C : Matrix (Fin n) (Fin n) ℝ}
    (iso : Wᵀ * W = 1)
    (eq : (f.G⁻¹ * (delay • f.A)) * W.map Complex.ofReal = (W * C).map Complex.ofReal)
    (inv : C.det ≠ 0)
    (x) (h : (q * W) *ᵥ x = 0) (h' : (q * W) *ᵥ (C *ᵥ x) = 0) :
    x = 0 := by
  let y := Complex.ofReal ∘ (W *ᵥ x)
  let y' := Complex.ofReal ∘ (W *ᵥ (C *ᵥ x))
  have step : delay • (f.A *ᵥ y) = f.G *ᵥ y' := by
    unfold y y'
    rw [mulVec_mulVec, castmv, castmv, ← eq,
      mulVec_mulVec (Complex.ofReal ∘ x) f.G, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc f.G, mul_nonsing_inv _ (det_ne r.g).isUnit,
      Matrix.one_mul, ← mulVec_mulVec, smul_mulVec]
  have ae : f.A *ᵥ y = Sum.elim (f.energy *ᵥ y ∘ inl) 0 := by
    rw [A,fromBlocks_mulVec,zero_mulVec,zero_mulVec,zero_mulVec,add_zero,add_zero]
  rw [ae] at step
  rw [← mulVec_mulVec] at h h'
  have z : y ∘ inl = 0 := by
    refine det _ _ h h' ?_
    rw [G, fromBlocks_mulVec, zero_mulVec, add_zero] at step
    exact funext fun i => congrFun step (inl i)
  rw [z,mulVec_zero,show (Sum.elim 0 0 : M ⊕ S → ℂ) = 0 by ext i; cases i <;> rfl,
    smul_zero] at step
  have zy' := r.g _ step.symm
  have dark : W *ᵥ (C *ᵥ x) = 0 :=
    funext fun i => Complex.ofReal_eq_zero.mp (congrFun zy' i)
  apply (not_ne_iff.mp fun ne => inv (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_,ne,?_⟩))
  rw [← one_mulVec (C *ᵥ x), ← iso, ← mulVec_mulVec,dark,mulVec_zero]

end

variable [Loom] [WGeo.Prime] [Rotor]

structure Lit (L : K) (C U : M ⊕ S → pins.V)
    (q : Matrix Chamber (M ⊕ S) ℝ) : Prop where
  real (i) : sharp (C i) = C i
  exc (v) : pins.row U v = 0 → pins.row U (sharp v) = 0
  view (y y') : Shadows y y' → ∃ D : pins.V →ₗ[K] K,
    (∀ v, D ((-KC.I) • Fan.J v) = torch L v y) ∧
    (∀ v, Thin v → Price 0.89 v → Shadows (D v) 0) ∧
    ∀ i, Shadows (D (C i)) ((qᵀ *ᵥ fun j => erf (y' / book.width j)) i)

variable [Through] [GenericTheory] {L : K} {C U : M ⊕ S → pins.V}

private theorem link (d : Graph L 0 C U) {a W}
    (score : (B L 0).Scored d.f a W) {y} {D : pins.V →ₗ[K] K}
    (read : ∀ v, D ((-KC.I) • (B L 0).J v) = torch L v y) :
    a.Pᵀ *ᵥ (fun i => torch L (a.y i) y) = Wᵀ *ᵥ (D ∘ d.f.z) := by
  funext j
  have h := score.link j
  rw [frame_def, d.h.good.J.map_sum, Finset.smul_sum, frame_def] at h
  have r := congrArg D h
  rw [map_sum, map_sum] at r
  have term (p : K) (v : pins.V) :
      D ((-KC.I) • (B L 0).J ((p:KC) • v)) = p * torch L v y := by
    rw [d.h.good.J.map_smul, smul_comm, ← V.ksmul, map_smul, read, smul_eq_mul]
  simp only [col_apply,Matrix.map_apply,term] at r
  simp only [← V.ksmul,map_smul] at r
  exact r

theorem Tests.exception [FanTheory] [TrackTheory] [SmallBook] (w : f.Tests L 0 C U)
    (r : f.Rank) (size : Fintype.card (M ⊕ S) ≤ 100 * book.n)
    {q} (s : Lit L C U q) (det : f.Detect q) :
    ∃ a : TrackDial pins, a.m ≤ 100 * book.n ∧
      (B L 0).Exception (c 19) sharp a ∧ Flaring L a := by
  obtain ⟨d⟩ := w.graph r
  have h := FanTheory.respects L cursor false
  have chart : d.chart.Real sharp :=
    ⟨s.real,TrackTheory.sharp_x d.fit h (fun v hv =>
      (d.gates _).mpr (s.exc v ((d.gates _).mp hv)))⟩
  obtain ⟨a,W,he,score,count⟩ :=
    TrackTheory.exception w.good d.fit d.graph h chart (room size)
  obtain ⟨W₀,C₀,ws,cs,iso,eq,ne⟩ :=
    TrackTheory.scored_limit he score (w.scale_speed d r) (w.score_test d r)
  refine ⟨a,count.trans size,he,C₀,q * W₀,cs,ne,fun y y' sy => ?_,detected r det iso eq ne⟩
  obtain ⟨D,read,thin,look⟩ := s.view _ _ sy
  rw [link d score read, transpose_mul, ← mulVec_mulVec]
  refine Shadows.pi fun i => Shadows.sum fun j _ => (ws.entry j i).mul ?_
  rw [Function.comp_apply, d.z j, map_add]
  simpa only [add_zero] using (look j).add (thin _ (d.narrow _) (d.price _))

end Forms
end

/-! ## Spring rows -/
section
omit [Request] [Design] [Book]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Matrix given by prescribed off-diagonals and row sums. -/
def spring (a : ι → ι → ℂ) (b : ι → ℂ) :=
  Matrix.of a + diagonal (fun i => b i - ∑ j, a i j)

theorem spring_mul (a : ι → ι → ℂ) (b v) (i) :
    (spring a b *ᵥ v) i = (∑ j, a i j * (v j - v i)) + b i * v i := by
  rw [spring, add_mulVec, Pi.add_apply, mulVec_diagonal, sub_mul, Finset.sum_mul]
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [sub_add_eq_add_sub, add_sub_assoc]
  rfl

theorem spring_shadow [Zoom] (a : ι → ι → ℂ) (b) (i) (x : ι → KC)
    (off : ∀ j, i ≠ j → Shadows (x j) (a i j))
    (sum : Shadows (∑ j, x j) (b i)) (j) :
    Shadows (x j) (spring a b i j) := by
  rw [spring, Matrix.add_apply, diagonal_apply, of_apply]
  split
  next h =>
    subst j
    have s := Shadows.sum (s := Finset.univ.erase i)
      (fun j hj => off j (Finset.mem_erase.mp hj).1.symm)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at sum ⊢
    have t := sum.sub s
    rw [add_sub_cancel_right] at t
    rw [add_comm (a i i) (∑ _ ∈ _, _), ← sub_sub, add_sub_cancel]
    exact t
  next h => rw [add_zero]; exact off _ h

end

/-! ## Tilt -/

open Sum (inl inr)
open Reverse (pairWeight tiltWeight hZ hY hTilt)

def mass (i : Chamber) := book.factor * book.m i
def moment (i) := mass i * book.R i

theorem mass_pos (i) : 0 < mass i := mul_pos factor_pos (book_good.m_pos i)
theorem moment_pos (i) : 0 < moment i := mul_pos (mass_pos i) (book_good.R_pos i)

variable {S : Type} [Fintype S] [DecidableEq S]

def tilt (g : Matrix S S ℂ) : Forms Chamber S where
  energy := spring (fun i j => tiltWeight book i j) (fun i => (Reverse.rise book i / 2 : ℝ))
  motion := diagonal (fun i => -(moment i : ℂ))
  spin := g
  t := 0

variable {g : Matrix S S ℂ}

theorem tilt_rank [AlgebraBase] [Reverse.FlipTheory] [BookWidths] (ng : g.det ≠ 0) :
    (tilt g).Rank := by
  refine ⟨?_, ng, ?_⟩
  · rw [tilt,det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (moment_pos i).ne')
  · simp only [tilt, mulVec_zero, brace, zero_vecMulVec, add_zero]
    refine det_ne fun v h => funext (Reverse.tilt_rank book_good (BookWidths.ok _) v fun i => ?_)
    have e := congrFun h i
    rw [spring_mul, Pi.zero_apply] at e
    rw [hTilt, ← e]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [← mul_neg, neg_sub]

theorem tilt_none (r : (tilt g).Rank) (z x)
    (G : Ghost (tilt g).A (tilt g).G z x) : z = 0 := by
  by_contra ne
  have spin (i) : ((tilt g).G *ᵥ x) (inr i) = 0 := by
    have e := congrFun G.eig (inr i)
    rw [Forms.A, fromBlocks_mulVec, Sum.elim_inr, zero_mulVec, zero_mulVec, add_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_left ne
  have motion (i) : ((tilt g).G *ᵥ x) (inl i) = -(moment i : ℂ) * x (inl i) := by
    rw [Forms.G, fromBlocks_mulVec, Sum.elim_inl, zero_mulVec, add_zero,tilt,mulVec_diagonal]
    rfl
  have null := G.iso
  simp only [dotProduct, Fintype.sum_sum_type, spin, mul_zero, Finset.sum_const_zero,
    add_zero,motion, neg_mul, mul_neg, Finset.sum_neg_distrib, neg_eq_zero] at null
  have q : ∑ i, moment i * Complex.normSq (x (inl i)) = 0 := by
    apply Complex.ofReal_eq_zero.mp
    rw [Complex.ofReal_sum]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) null
    rw [Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self, mul_left_comm]
    rfl
  refine G.ne (r.g _ (funext ?_))
  rintro (i|i)
  · have h := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_nonneg (moment_pos j).le (Complex.normSq_nonneg _))).mp q i (Finset.mem_univ i)
    rw [motion, Complex.normSq_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (moment_pos i).ne'),
      mul_zero,Pi.zero_apply]
  · exact spin i

/-! ## Axial motion -/

abbrev Strut := Chamber ⊕ Chamber

def lag := I * (book.factor : ℂ)
def link (i : Chamber) := lag * book.m i

theorem lag_ne : lag ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr factor_pos.ne')
theorem link_ne (i) : link i ≠ 0 :=
  mul_ne_zero lag_ne (Complex.ofReal_ne_zero.mpr (book_good.m_pos i).ne')

def deck : Matrix Strut Strut ℂ :=
  fromBlocks 0 (diagonal link) (diagonal fun i => -link i) 0

def ridge : Matrix Strut Strut ℂ :=
  let a i j : ℂ := pairWeight book i j
  let b i j := a i j * book.tau i j
  fromBlocks (spring a 0) (spring b 0) (spring b 0)
    (spring (fun i j => b i j * book.tau i j) (fun i => Reverse.rise book i))

def mast : Strut → ℂ := Sum.elim (fun _ => 1) 0

def axial (g : Matrix S S ℂ) : Forms Strut S where
  energy := ridge
  motion := deck
  spin := g
  t := mast

section
variable (v : Strut → ℂ)
local notation "z" => v ∘ inl
local notation "y" => v ∘ inr

theorem deckZ (i) : (deck *ᵥ v) (inl i) = link i * v (inr i) := by
  rw [deck, fromBlocks_mulVec, Sum.elim_inl, zero_mulVec, zero_add, mulVec_diagonal]; rfl

theorem deckY (i) : (deck *ᵥ v) (inr i) = -link i * v (inl i) := by
  rw [deck, fromBlocks_mulVec, Sum.elim_inr, zero_mulVec, add_zero, mulVec_diagonal]; rfl

theorem ridgeZ (i) : (ridge *ᵥ v) (inl i) = hZ book z y i := by
  simp only [ridge,fromBlocks_mulVec, Sum.elim_inl, Pi.add_apply, spring_mul, Pi.zero_apply,
    zero_mul, add_zero, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Reverse.kickZ,Reverse.height,Reverse.height,Reverse.tau_swap _ j i]
  ring

theorem ridgeY (i) : (ridge *ᵥ v) (inr i) = hY book z y i := by
  simp only [ridge,fromBlocks_mulVec, Sum.elim_inr, Pi.add_apply, spring_mul, Pi.zero_apply,
    zero_mul, add_zero, hY]
  rw [← add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Reverse.kickZ,Reverse.height,Reverse.height,Reverse.tau_swap _ j i]
  ring

theorem sumZ : ∑ i, hZ book z y i = 0 := by
  have h : (∑ i, hZ book z y i) = -(∑ i, hZ book z y i) := by
    unfold hZ
    rw [← Finset.sum_neg_distrib, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Reverse.kickZ,Reverse.kickZ,Reverse.pair_symm,neg_neg,← mul_neg,neg_sub]
  exact neg_eq_self.mp h.symm

theorem mastDot : star mast ⬝ᵥ v = ∑ i, (z) i := by
  rw [dotProduct,Fintype.sum_sum_type]
  simp [mast]

theorem mastDeckZ (i) : (deck *ᵥ mast) (inl i) = 0 := by
  rw [deckZ,mast,Sum.elim_inr,Pi.zero_apply,mul_zero]

theorem mastDeckY (i) : (deck *ᵥ mast) (inr i) = -link i := by
  rw [deckY,mast,Sum.elim_inl,mul_one]

theorem mastImpulse :
    star (deck *ᵥ mast) ⬝ᵥ v = -star lag * (∑ i, book.m i * (y) i) := by
  simp only [dotProduct,Fintype.sum_sum_type,Pi.star_apply,mastDeckZ,star_zero,zero_mul,
    Finset.sum_const_zero,zero_add,mastDeckY,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [link,star_neg,star_mul',Complex.star_def,Complex.conj_ofReal,
    ← neg_mul,mul_assoc]
  rfl

private theorem from_sum (u : Chamber → ℂ) (hu : ∑ i, u i = 0)
    {a} (h : ∀ i, u i = a) : a = 0 := by
  simp only [h,Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hu
  exact (mul_eq_zero.mp hu).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

theorem ridgeRank [AlgebraBase] [Reverse.FlipTheory] [BookWidths]
    (e : (ridge + brace (deck *ᵥ mast) mast) *ᵥ v = 0) : v = 0 := by
  let a := ∑ i, book.m i * (y) i
  let b := ∑ i, (z) i
  rw [brace,add_mulVec,add_mulVec,vecMulVec_mulVec,vecMulVec_mulVec,mastDot,mastImpulse] at e
  have step (i) :
      (ridge *ᵥ v) i + ((deck *ᵥ mast) i * b + mast i * (-star lag * a)) = 0 :=
    congrFun e i
  have ez (i) : hZ book z y i = star lag * a := by
    have k := step (inl i)
    rwa [ridgeZ,mastDeckZ,zero_mul, zero_add,mast, Sum.elim_inl,one_mul,neg_mul,
      ← sub_eq_add_neg, sub_eq_zero] at k
  have null := from_sum _ (sumZ v) ez
  have az := (mul_eq_zero.mp null).resolve_left (star_ne_zero.mpr lag_ne)
  have ey (i) : hY book z y i = book.m i * (lag * b) := by
    have k := step (inr i)
    rwa [ridgeY,mastDeckY,az,mul_zero,mul_zero,add_zero,neg_mul, ← sub_eq_add_neg,
      sub_eq_zero,link,mul_comm lag,mul_assoc] at k
  obtain ⟨hy,hz,bz⟩ := Reverse.reduced_rank book_good (BookWidths.ok _) z y _
    az (fun i => (ez i).trans null) ey
  funext i
  rcases i with i|i
  · exact from_sum (z) ((mul_eq_zero.mp bz).resolve_left lag_ne) (fun j => hz j i)
  · exact hy i

end

theorem axial_rank [AlgebraBase] [Reverse.FlipTheory] [BookWidths] (ng : g.det ≠ 0) :
    (axial g).Rank := by
  refine ⟨det_ne ?_, ng, det_ne (fun v => ridgeRank v)⟩
  change ∀ v, deck *ᵥ v = 0 → v = 0
  intro v h
  funext i
  rcases i with i|i
  · have k := congrFun h (inr i)
    rw [deckY] at k
    exact (mul_eq_zero.mp k).resolve_left (neg_ne_zero.mpr (link_ne i))
  · have k := congrFun h (inl i)
    rw [deckZ] at k
    exact (mul_eq_zero.mp k).resolve_left (link_ne i)

variable (p : Chamber → ℝ)

/-- Motion-only radial reading, diagonal weight on the displaced
position at the optical crossing. -/
def radial : Matrix Chamber (Strut ⊕ S) ℝ :=
  Matrix.of (fun i => Sum.elim
    (Sum.elim
      (fun j => if i = j then p i else 0)
      (fun j => if i = j then p i * book.cross i else 0)) 0)

omit [Fintype S] [DecidableEq S] in
theorem radial_transpose (u) :
    (radial (S:=S) p)ᵀ *ᵥ u = Sum.elim (Sum.elim
      (fun i => p i * u i) (fun i => p i * book.cross i * u i)) 0 := by
  funext i
  rcases i with (i|i)|i <;>
    simp [mulVec,dotProduct,radial,ite_mul]

omit [DecidableEq S] in section

theorem dark (hp : ∀ i, p i ≠ 0) {u : Strut ⊕ S → ℝ}
    (hu : radial p *ᵥ u = 0) (i) :
    (u (inl (inl i)) : ℂ) + book.cross i * u (inl (inr i)) = 0 := by
  have h := congrFun hu i
  simp [mulVec,dotProduct,radial,ite_mul,Fintype.sum_sum_type] at h
  rw [mul_assoc, ← mul_add] at h
  exact_mod_cast (mul_eq_zero.mp h).resolve_left (hp i)

theorem radial_detect [AlgebraBase] [Reverse.FlipTheory] [BookWidths]
    (hp : ∀ i, p i ≠ 0) :
    (axial g).Detect (radial p) := by
  intro y y' hy hy' step
  let v := Complex.ofReal ∘ y ∘ inl
  let v' := Complex.ofReal ∘ y' ∘ inl
  change delay • (ridge *ᵥ v) = deck *ᵥ v' at step
  have heat (i) : hY book (v ∘ inl) (v ∘ inr) i =
      book.cross i * hZ book (v ∘ inl) (v ∘ inr) i := by
    have ez := congrFun step (inl i)
    have ey := congrFun step (inr i)
    rw [Pi.smul_apply,smul_eq_mul,ridgeZ,deckZ] at ez
    rw [Pi.smul_apply,smul_eq_mul,ridgeY,deckY] at ey
    have dz : v' (inl i) = -(book.cross i * v' (inr i)) :=
      eq_neg_of_add_eq_zero_left (dark p hp hy' i)
    apply mul_left_cancel₀ delay_ne
    rw [ey,mul_left_comm delay,ez,dz,neg_mul_neg,mul_left_comm]
  obtain ⟨h₁,h₂⟩ := Reverse.radial_rank book_good (BookWidths.ok _)
    (v ∘ inl) (v ∘ inr) (dark p hp hy) heat
  funext i
  rcases i with i|i
  · exact h₂ i
  · exact h₁ i

end

variable [Block] [Loom] [WGeo.Prime] [Rotor] [Through] [FanTheory] [TrackTheory]
  [GenericTheory] [SmallBook] [AlgebraBase] [Reverse.FlipTheory] [BookWidths]

theorem polarGap
    (size : Fintype.card S ≤ 98 * book.n)
    (tilting : ∀ L, Price 0 L → ∃ g : Matrix S S ℂ, ∃ C U,
      g.det ≠ 0 ∧ (tilt g).Tests L 1 C U)
    (axis : ∀ L, Price 0 L → ∃ g : Matrix S S ℂ, ∃ C U, ∃ p : Chamber → ℝ,
      g.det ≠ 0 ∧ (axial g).Tests L 0 C U ∧ (∀ i, p i ≠ 0) ∧ Forms.Lit L C U (radial p)) :
    PolarGap where
  stable hL hk := by
    obtain ⟨g,_,_,n,t⟩ := tilting _ hL
    exact unit_band (t.stable (tilt_rank n)
      (by rw [Fintype.card_sum,Fintype.card_fin]; omega) (tilt_none (tilt_rank n))) hk
  exception hL := by
    obtain ⟨g,_,_,p,n,t,hp,lit⟩ := axis _ hL
    exact t.exception (axial_rank n)
      (by rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin]; omega)
      lit (radial_detect p hp)

end Dome

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable
