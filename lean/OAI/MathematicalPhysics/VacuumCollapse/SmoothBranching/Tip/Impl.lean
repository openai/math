module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Tip.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Tip.Ray
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger.Shallow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger.Input
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter.AJTide
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeFrame
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Packing for the continuous obstruction

Near any point of a hypothetical continuous extension use arbitrarily many
fixed boosts at small scale. Each gives a set of backward shots from a
top point in a chamber window. Normalized volume arguments:

* each boost has a pack of shots whose endpoints have volume bounded
  below uniformly in the boost;
* the boosts can be chosen to make these packs disjoint;
* the window has bounded volume.

So not all shots can lift. But for the windows of interest this
contradicts `Launch.through` for the blocker from the stationary
tide test.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Tip

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

open Cone.Extensions SmoothBranching.Extensions

open Lor
open scoped FastInstances FastInstances.Elementwise
attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

local notation "M" => flat 4
local notation "E" => V 4

open MeasureTheory

/-! ## A pack of endpoints and its comparison cones -/

def OK (c : Cone 4) := c.Good ∧ c.temporal axis ∧ c.time axis

lemma wider {c d : Cone 4} (hc : OK c) (hd : OK d) (h : (d.g - c.g).PosDef) : Wider c d := by
  have le (v) := h.bil_nonneg v
  simp only [sub_bil, sub_nonneg] at le
  refine ⟨fun {v} => ?_, fun {v} => ?_, le⟩
  · rw [hc.1.causal_iff_temporal hc.2.1, hd.1.causal_iff_temporal hd.2.1]
    exact fun a => ⟨(le _).trans a.1, a.2⟩
  · rw [hc.1.time_iff_temporal hc.2.1, hd.1.time_iff_temporal hd.2.1]
    exact fun a => ⟨(le _).trans_lt a.1, a.2⟩

lemma sandwich (B : Blocker) :
    ∃ c ∈ B.cones, ∃ d ∈ B.cones, OK c ∧ OK d ∧
      ∀ᶠ p in 𝓝 mink, p.Good ∧ Wider c p ∧ Wider p d := by
  have good : ∀ᶠ p in 𝓝 mink, OK p :=
    mink_good.eventually.and
      (((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually mink_temporal.eventually).and
        (tendsto_id.eventually_time tendsto_const_nhds mink_good mink_time))
  let f (r : ℝ) := Cone.ofSlice (mink.g + r • 1)
  have tm : Tendsto f (𝓝 0) (𝓝 mink) := by
    have t : Tendsto (fun r : ℝ => mink.g + r • 1) (𝓝 0) (𝓝 mink.g) := by
      simpa using tendsto_const_nhds (x := mink.g) |>.add
        (tendsto_id (x := 𝓝 (0:ℝ)) |>.smul (tendsto_const_nhds (x := (1:Mat 4 4))))
    exact t.cone_ofSlice (sliced_eta _) (.of_forall fun _ =>
      mink_good.isSymm.add (Matrix.isSymm_one.smul _))
  have ok := tm.eventually (good.and B.cones_mem)
  have neg : Tendsto Neg.neg (𝓝 0) (𝓝 (0:ℝ)) := by simpa using (tendsto_id (x := 𝓝 (0:ℝ))).neg
  obtain ⟨r, hr, ⟨hc, hc'⟩, hd, hd'⟩ := (eventually_mem_nhdsWithin (s := Ioi 0) (a := (0:ℝ)) |>.and
    (((neg.eventually ok).and ok).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨_, hc', _, hd', hc, hd, ?_⟩
  have pos : (r • (1:Mat 4 4)).PosDef := Matrix.PosDef.one (n := Fin 4) |>.smul (show 0 < r from hr)
  have l : (mink.g - (f (-r)).g).PosDef := by simpa [f, Cone.ofSlice_g, sub_eq_add_neg] using pos
  have u : ((f r).g - mink.g).PosDef := by simpa [f, Cone.ofSlice_g, sub_eq_add_neg] using pos
  have t := Cone.continuous_g.tendsto mink
  filter_upwards [good, (t.sub tendsto_const_nhds).eventually l.eventually_symm,
    (tendsto_const_nhds.sub t).eventually u.eventually_symm] with p h l u
  exact ⟨h.1, wider hc h (l (h.1.isSymm.sub hc.1.isSymm)), wider h hd (u (hd.1.isSymm.sub h.1.isSymm))⟩

structure Pack (B : Blocker) where
  c : Cone 4
  d : Cone 4
  K : Set E
  w : ℝ
  D : ℝ
  outer : OK c
  inner : OK d
  mem_outer : c ∈ B.cones
  mem_inner : d ∈ B.cones
  compact : IsCompact K
  positive : 0 < volume K
  weight : 0 < w
  mass : 1 ≤ D
  past : ∀ x ∈ K, mink.causal (-x - w • axis)
  subset : K ⊆ box
  allowed : ∀ x ∈ K, ∃ δ ∈ B.lengths, 0 < δ ∧
    ∃ v ∈ B.velocities, d.time v ∧ -δ • v = x
  works : ∀ᶠ p in 𝓝 mink, p.Good ∧ Wider c p ∧ Wider p d ∧ 1 ≤ D * |p.g.det|

lemma pack (B : Blocker) : Nonempty (Pack B) := by
  obtain ⟨c, hc, d, hd, co, de, w⟩ := sandwich B
  obtain ⟨D, hD, hdet⟩ : ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ p in 𝓝 mink, 1 ≤ D * |p.g.det| := by
    obtain ⟨D, h⟩ := exists_gt (max 1 (1 / |mink.g.det|))
    exact ⟨D, ((le_max_left ..).trans h.le), (tendsto_const_nhds.mul
      (Cone.continuous_g.matrix_det.tendsto mink).abs).eventually
      (le_mem_nhds ((div_lt_iff₀ (abs_pos.mpr mink_good.det_ne)).mp
        ((le_max_right ..).trans_lt h)))⟩
  obtain ⟨δ, hδ, hl, hb⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ∈ B.lengths ∧ -δ • axis ∈ box := by
    have t : Tendsto (fun δ : ℝ => -δ • axis) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_id (x := 𝓝 (0:ℝ))).neg.smul (tendsto_const_nhds (x := axis))
    exact ((eventually_mem_nhdsWithin (s := Ioi (0:ℝ))).and
      (mem_nhdsWithin_of_mem_nhds (inter_mem B.lengths_mem (t (box_open.mem_nhds box_zero))))).exists
  let x := -δ • axis
  have t : Tendsto (fun y : E => (-δ)⁻¹ • y) (𝓝 x) (𝓝 axis) := by
    simpa only [id_eq, x, inv_smul_smul₀ (neg_ne_zero.mpr hδ.ne')] using
      (tendsto_id (x := 𝓝 x)).const_smul (-δ)⁻¹
  have past : ∀ᶠ y in 𝓝 x, mink.time (-y - (δ/2) • axis) := by
    apply ((tendsto_id (x := 𝓝 x)).neg.sub tendsto_const_nhds).eventually
    apply mink_good.isOpen_time.mem_nhds
    simp only [x, neg_smul, neg_neg, ← sub_smul, sub_half]
    exact mink_good.time_smul (half_pos hδ) mink_time
  obtain ⟨K, hK, hx, sub⟩ := exists_compact_subset isOpen_interior
    (mem_interior_iff_mem_nhds.mpr (inter_mem past
      (inter_mem (box_open.mem_nhds hb)
        (t (inter_mem B.velocities_mem (de.1.isOpen_time.mem_nhds de.2.2))))))
  have m := sub.trans interior_subset
  refine ⟨⟨c, d, K, _, D, co, de, hc, hd, hK, volume.measure_pos_of_mem_nhds
    (mem_interior_iff_mem_nhds.mp hx), half_pos hδ, hD,
    fun _ hy => mink_good.causal_of_time (m hy).1, fun _ hy => (m hy).2.1,
    fun y hy => ⟨δ, hl, hδ, _, (m hy).2.2.1, (m hy).2.2.2,
      smul_inv_smul₀ (neg_ne_zero.mpr hδ.ne') y⟩, ?_⟩⟩
  filter_upwards [w, hdet] with p h using fun e => ⟨h.1, h.2.1, h.2.2, e⟩

variable {B : Blocker}

lemma Pack.boost (p : Pack B) (L : Set E) (hL : IsCompact L) :
    ∃ A : Mat 4 4, (A.det ≠ 0 ∧ mink.pull A = mink) ∧
      Disjoint (A.mulVec '' p.K) L := by
  obtain ⟨R, hR⟩ := hL.bddBelow_image continuous_slice.continuousOn
  obtain ⟨T, hT⟩ := exists_gt (max 1 (-R/p.w))
  have one := (le_max_left ..).trans_lt hT
  let u : E := tx T (Pi.single 0 (√(T^2-1)))
  have hu : u 0 = T := tx_zero ..
  have unit : bil (eta 4) u u = -1 := by
    rw [bil_eta_tx, single_dotProduct, Pi.single_eq_same, ← sq, ← sq,
      Real.sq_sqrt (sub_nonneg.mpr (one_le_pow₀ one.le))]
    ring
  obtain ⟨A, hA, e, c⟩ := mink_good.exists_minkowski_unit (Cone.minkowski_time.mpr
    ⟨unit.trans_lt (neg_neg_of_pos zero_lt_one), hu.symm ▸ zero_lt_one.trans one⟩) unit
  refine ⟨A, ⟨hA, e⟩, disjoint_left.mpr ?_⟩
  rintro _ ⟨x, hx, rfl⟩ hl
  have g : mink.causal (A *ᵥ (-x - p.w • axis)) :=
    (mink.pull_causal hA).mp (by rw [e]; exact p.past x hx)
  have a := (Cone.minkowski_causal.mp g).2
  have ax : A *ᵥ axis = u := by rw [axis, Matrix.mulVec_single_one, c]
  rw [Matrix.mulVec_sub, Matrix.mulVec_neg, Matrix.mulVec_smul, ax, Pi.sub_apply,
    Pi.neg_apply, Pi.smul_apply, hu, smul_eq_mul, mul_comm] at a
  exact ((div_lt_iff₀ p.weight).mp ((le_max_right ..).trans_lt hT)).not_ge
    ((sub_nonneg.mp a).trans (neg_le_neg (hR (mem_image_of_mem slice hl))))

lemma Pack.boosts (p : Pack B) (n : ℕ) :
    ∃ A : Fin n → Mat 4 4, (∀ i, (A i).det ≠ 0 ∧ mink.pull (A i) = mink) ∧
      Pairwise (fun i j => Disjoint ((A i).mulVec '' p.K) ((A j).mulVec '' p.K)) := by
  induction n with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun {i} => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨A, hA, d⟩ := ih
    obtain ⟨A₀, h₀, d₀⟩ := p.boost (⋃ i, (A i).mulVec '' p.K)
      (isCompact_iUnion fun _ => p.compact.image (continuous_const.matrix_mulVec continuous_id))
    refine ⟨Fin.cases A₀ A, ?_, ?_⟩
    · simpa only [Fin.forall_fin_succ, Fin.cases_zero, Fin.cases_succ] using And.intro h₀ hA
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp only [Fin.cases_zero, Fin.cases_succ] <;> intro h
    · exact (h rfl).elim
    · exact d₀.mono_right (subset_iUnion (fun i => (A i).mulVec '' p.K) _)
    · exact d₀.symm.mono_left (subset_iUnion (fun i => (A i).mulVec '' p.K) _)
    · exact d (ne_of_apply_ne _ h)

/-! ## Each pack lifts to a set of appreciable volume -/

variable {X : Mfd 4} {H : Lor X} {a bmax R : ℝ} {p : Pack B} {y : X}

/-- Chamber window in a common ambient spacetime. -/
structure Scene (B : Blocker) (a bmax R : ℝ) (H : Lor X) (y : X) where
  b : ℝ
  O : Set E
  g : Lor M
  f : E → X
  high : B.height ≤ b
  short : b ≤ bmax
  domain : tube a b ⊆ O
  reg : g.GoodOn O
  out : Outflow g (tube a b)
  blocked : B.Prevents g a
  bound : ∀ x ∈ tube a b, |(g.mat x).det| ≤ R
  iso : g.IsoEmb H 0 O univ f
  center : ∃ x ∈ tube a b, slice x = b ∧ f x = y

/-- Boosted box chart, in the same ambient spacetime. -/
structure Cell (p : Pack B) (H : Lor X) (y : X) where
  g : Lor M
  f : E → X
  near : ∀ x ∈ box, (g.cone x).Good ∧ Wider p.c (g.cone x) ∧ Wider (g.cone x) p.d ∧
    1 ≤ p.D * |(g.mat x).det|
  iso : g.IsoEmb H 0 box univ f
  center : f 0 = y

namespace Scene

variable (s : Scene B a bmax R H y) (t : Cell p H y)

def e : OpenPartialHomeomorph E E :=
  s.iso.toOpenPartialHomeomorph.trans t.iso.toOpenPartialHomeomorph.symm

lemma on {x} (hx : x ∈ (s.e t).source) :
    t.f (s.e t x) = s.f x :=
  t.iso.toOpenPartialHomeomorph.right_inv hx.2

lemma off {x z} (hx : x ∈ s.O) (hz : z ∈ box) (h : t.f z = s.f x) :
    x ∈ (s.e t).source ∧ s.e t x = z := by
  have h' : x ∈ (s.e t).source := ⟨hx, z, hz, h⟩
  exact ⟨h', t.iso.injOn ((s.e t).map_source h').1 hz ((s.on t h').trans h.symm)⟩

lemma overlap : Overlap s.g t.g s.O box (s.e t) where
  source := fun _ h => h.1
  target := fun _ h => h.1
  iso := by
    have i := t.iso.invFunOn.comp (s.iso.mono (s.e t).open_source (fun _ h => h.1)
      (fun _ h => h.2))
    exact i.toLocalIso.maps (s.e t).mapsTo
  compact {K L} hK hL ck cl := by
    have eq : (s.e t).source ∩ (K ∩ s.e t ⁻¹' L) = K ∩ s.f ⁻¹' (t.f '' L) := by
      ext x
      refine ⟨fun ⟨h, k, l⟩ => ⟨k, _, l, s.on t h⟩, ?_⟩
      rintro ⟨k, z, l, e⟩
      obtain ⟨h, rfl⟩ := s.off t (hK k) (hL l) e
      exact ⟨h, k, l⟩
    rw [eq]
    exact ck.of_isClosed_subset
      ((s.iso.continuousOn.mono hK).preimage_isClosed_of_isClosed ck.isClosed
        (cl.image_of_continuousOn (t.iso.continuousOn.mono hL)).isClosed) inter_subset_left

def lift : Set E := (s.e t).symm '' p.K

variable [PathTheory]

lemma lifted {z} (hz : z ∈ p.K) :
    z ∈ (s.e t).target ∧ (s.e t).symm z ∈ tube a s.b := by
  let w : View := ⟨s.O, t.g, s.e t, p.c, p.d⟩
  have L : Launch w B s.g a s.b := by
    obtain ⟨x, hx, ex, fx⟩ := s.center
    obtain ⟨h, e⟩ := s.off t (s.domain hx) box_zero (t.center.trans fx.symm)
    have e' : w.e.symm 0 = x := e ▸ (s.e t).left_inv h
    have snd : Sandwich t.g p.c p.d :=
      ⟨fun _ hu => (t.near _ hu).1, p.outer.1, p.inner.1, fun _ hu => (t.near _ hu).2.1,
        fun _ hu => (t.near _ hu).2.2.1⟩
    exact ⟨⟨s.overlap t, snd⟩, s.domain, s.blocked, s.out, s.high, p.mem_outer, p.mem_inner,
      e ▸ (s.e t).map_source h, e'.symm ▸ hx, e'.symm ▸ ex⟩
  obtain ⟨δ, hδ, pos, v, hv, time, rfl⟩ := p.allowed z hz
  exact L.through s.reg s.iso.isOpen s.domain hδ pos hv time (p.subset hz)

lemma compact : IsCompact (s.lift t) :=
  p.compact.image_of_continuousOn
    ((s.e t).symm.continuousOn.mono (fun _ hz => (s.lifted t hz).1))

lemma inside {x} (hx : x ∈ s.lift t) :
    x ∈ tube a s.b ∧ x ∈ (s.e t).source ∧ s.f x ∈ t.f '' p.K := by
  obtain ⟨z, hz, rfl⟩ := hx
  obtain ⟨h, k⟩ := s.lifted t hz
  have m := (s.e t).map_target h
  exact ⟨k, m, z, hz, by rw [← s.on t m, (s.e t).right_inv h]⟩

lemma volume_le :
    volume p.K ≤ ENNReal.ofReal (√(p.D * R)) * volume (s.lift t) := by
  have hm := (s.compact t).measurableSet
  have iso := (s.overlap t).iso
  have sub : p.K ⊆ s.e t '' s.lift t :=
    fun _ hz => ⟨_, mem_image_of_mem _ hz, (s.e t).right_inv (s.lifted t hz).1⟩
  rw [← setLIntegral_const]
  refine (measure_mono sub).trans
    ((addHaar_image_le_lintegral_abs_det_fderiv volume hm (fun _ hx =>
      (hasJacAt_flat_iff.mp
        ((iso.cdAt_one (s.inside t hx).2.1).hasJacAt le_rfl)).hasFDerivWithinAt)).trans
      (setLIntegral_mono' hm (fun x hx => ENNReal.ofReal_le_ofReal ?_)))
  let A := jac M M (s.e t) x
  have de : ((matCL _ _) A).det = A.det := LinearMap.det_toLin' _
  rw [de]
  obtain ⟨k, m, _⟩ := s.inside t hx
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (s.bound x k) (zero_le_one.trans p.mass))
  rw [← iso.mat m, det_pull, abs_mul, abs_of_nonneg (sq_nonneg _), mul_left_comm]
  exact le_mul_of_one_le_right (sq_nonneg _)
    (t.near _ ((s.e t).map_source m).1).2.2.2

include s in
lemma packed {n : ℕ} (ts : Fin n → Cell p H y)
    (d : Pairwise (fun i j => Disjoint ((ts i).f '' p.K) ((ts j).f '' p.K))) :
    n * volume p.K ≤ ENNReal.ofReal (√(p.D * R)) * volume (tube a bmax) := by
  have sub : (⋃ i, s.lift (ts i)) ⊆ tube a bmax :=
    iUnion_subset fun _ _ hx =>
      let h := (s.inside _ hx).1
      ⟨⟨h.1.1, h.1.2.trans s.short⟩, h.2⟩
  refine le_trans ?_ (mul_le_mul_right (measure_mono sub) _)
  have hd : Pairwise (fun i j => Disjoint (s.lift (ts i)) (s.lift (ts j))) :=
    fun _ _ h => disjoint_left.mpr fun _ hx hx' =>
      disjoint_left.mp (d h) (s.inside _ hx).2.2 (s.inside _ hx').2.2
  rw [measure_iUnion hd (fun _ => (s.compact _).measurableSet), tsum_fintype, Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_sum (fun _ _ => s.volume_le _))
  simp

end Scene

/-! ## Packing near an ambient point -/

lemma scale_cancel {c : Cone 4} (hc : c.Good) {r : ℝ} (hr : 0 < r) (A : Mat 4 4) :
    (c.scale ((r^2)⁻¹)).pull (r • A) = c.pull A := by
  apply Cone.ext
  · rw [Cone.pull_scale, Cone.scale_g, Cone.pull_g, pull_smul, inv_smul_smul₀ (pow_ne_zero _ hr.ne')]
    rfl
  · funext v
    exact propext (by rw [Cone.pull_time, Cone.scale_time, Matrix.smul_mulVec, hc.time_smul_iff hr, Cone.pull_time])

def aff (A : Mat 4 4) (y : E) (r : ℝ) (z : E) := y + (r • A) *ᵥ z

lemma iso_aff {h : Lor M} {S : Set E} {r : ℝ} {A : Mat 4 4} {z : E}
    (hr : 0 < r) (hA : A.det ≠ 0) (m : MapsTo (aff A z r) box S) (g : h.GoodOn S) :
    (Lor.mk (fun x => (h.cone (aff A z r x)).pull A) : Lor M).IsoEmb
      (h.scale ((r^2)⁻¹)) 0 box S (aff A z r) := by
  have det : (r • A).det ≠ 0 := by rw [Matrix.det_smul]; exact mul_ne_zero (pow_ne_zero _ hr.ne') hA
  have J (x) : jac M M (aff A z r) x = r • A :=
    (hasJacAt_flat_iff.mpr (((matCL _ _) (r • A)).hasFDerivAt.const_add z)).jac
  refine ⟨⟨box_open, m, ?_, ?_, ?_⟩, fun _ _ _ _ e =>
    mulVec_injective_iff_det_ne.mpr det (add_left_cancel e)⟩
  · exact cdOn_flat_iff.mpr (contDiff_const.add (((matCL _ _) (r • A)).contDiff)).contDiffOn
  · intro x hx
    rw [J]
    exact scale_cancel (g.good _ (m hx)) hr A
  · intro x _
    rwa [J]

variable {q : OpenPartialHomeomorph X E} {S : Set E}

lemma Pack.chart (p : Pack B) (g : (H.inChart q).GoodOn S) (hs : S ∈ 𝓝 (q y)) (sub : S ⊆ q.target)
    (hq : IsChart X 1 q) (hy : y ∈ q.source) {A : Mat 4 4} (hA : A.det ≠ 0)
    (eq : ((H.inChart q).cone (q y)).pull A = mink) :
    ∀ᶠ z in 𝓝 y ×ˢ 𝓝[>] 0, ∃ t : Cell p (H.scale ((z.2^2)⁻¹)) z.1,
      EqOn (q ∘ t.f) (aff A (q z.1) z.2) box := by
  let h := H.inChart q
  obtain ⟨C, hC, c⟩ := eventually_iff_exists_mem.mp p.works
  have ev : ∀ᶠ z in 𝓝 y ×ˢ 𝓝[>] 0, ∀ x ∈ Metric.closedBall (0:E) 1,
      aff A (q z.1) z.2 x ∈ S ∧ (h.cone (aff A (q z.1) z.2 x)).pull A ∈ C := by
    refine eventually_all_compact (isCompact_closedBall ..) fun x _ => ?_
    have t : Tendsto (fun z => aff A (q z.1.1) z.1.2 z.2) ((𝓝 y ×ˢ 𝓝[>] 0) ×ˢ 𝓝 x) (𝓝 (q y)) := by
      have r : Tendsto (fun z => z.1.2) ((𝓝 y ×ˢ 𝓝[>] 0) ×ˢ 𝓝 x) (𝓝 (0:ℝ)) :=
        (tendsto_snd.comp tendsto_fst).mono_right nhdsWithin_le_nhds
      have t := ((q.continuousAt hy).tendsto.comp (tendsto_fst.comp tendsto_fst)).add
        ((r.smul (tendsto_const_nhds (x := A))).matrix_mulVec tendsto_snd)
      rw [zero_smul, Matrix.zero_mulVec, add_zero] at t
      exact t
    rw [← eq] at hC
    exact inter_mem (t hs)
      ((((g.continuousOn.continuousAt hs).tendsto.comp t).cone_pull tendsto_const_nhds
        (g.good _ (mem_of_mem_nhds hs)) hA) hC)
  filter_upwards [ev, tendsto_fst (q.open_source.mem_nhds hy), tendsto_snd self_mem_nhdsWithin]
    with z e hz r
  have m : MapsTo (aff A (q z.1) z.2) box S :=
    fun _ hx => (e _ (Metric.ball_subset_closedBall hx)).1
  have i := ((H.isoEmb_chart_symm₁ hq).scale ((z.2^2)⁻¹)).comp
    ((iso_aff r hA m g).maps (m.mono_right sub))
  refine ⟨⟨_, _, ?_, i.maps (mapsTo_univ ..), ?_⟩, fun _ hx => q.right_inv (sub (m hx))⟩
  · exact fun _ hx => c _ (e _ (Metric.ball_subset_closedBall hx)).2
  · simp only [Function.comp_apply, aff, Matrix.mulVec_zero, add_zero]
    exact q.left_inv hz

lemma no_scene [PathTheory] {U : Set X} (g : H.GoodOn U) (hu : U ∈ 𝓝 y) :
    ∀ᶠ z in 𝓝 y ×ˢ 𝓝[>] 0, ∀ _ : Scene B a bmax R (H.scale ((z.2^2)⁻¹)) z.1, False := by
  let q := X.chart y
  have hy := X.mem y
  let S := q.target ∩ q.symm ⁻¹' U
  have g' : (H.inChart q).GoodOn S :=
    g.inChart (X.isChart y) inter_subset_left (fun _ h => h.2)
  have hs : S ∈ 𝓝 (q y) := by
    have hu' : U ∈ 𝓝 (q.symm (q y)) := by rwa [q.left_inv hy]
    exact inter_mem (q.open_target.mem_nhds (q.map_source hy)) (q.symm.continuousAt (q.map_source hy) hu')
  obtain ⟨J, hJ, j⟩ := (g'.good _ (mem_of_mem_nhds hs)).exists_minkowski
  obtain ⟨p⟩ := pack B
  obtain ⟨n, hn⟩ : ∃ n : ℕ,
      ENNReal.ofReal (√(p.D * R)) * volume (tube a bmax) < n * volume p.K :=
    ENNReal.exists_nat_mul_gt p.positive.ne'
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top tube_compact.measure_lt_top).ne
  obtain ⟨A, ok, d⟩ := p.boosts n
  have det i : (J * A i).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hJ (ok i).1
  have c := fun i => p.chart g' hs inter_subset_left (X.isChart y) hy (det i)
    (by rw [Cone.pull_mul, j, (ok i).2])
  filter_upwards [eventually_all.mpr c, tendsto_snd self_mem_nhdsWithin] with z e hz s
  choose t ht using e
  refine hn.not_ge (s.packed t (fun {i k} h => disjoint_left.mpr ?_))
  rintro _ ⟨x, hx, rfl⟩ ⟨w, hw, h'⟩
  have eq : aff (J * A k) (q z.1) z.2 w = aff (J * A i) (q z.1) z.2 x := by
    rw [← ht k (p.subset hw), ← ht i (p.subset hx), Function.comp_apply, h']; rfl
  have eq' := add_left_cancel eq
  simp only [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec] at eq'
  have ew := mulVec_injective_iff_det_ne.mpr hJ
    (smul_right_injective E (ne_of_gt (show 0 < z.2 from hz)) eq')
  exact disjoint_left.mp (d h) (mem_image_of_mem _ hx) ⟨w, hw, ew⟩

/-! ## Back to chamber ends -/

open World

variable {T : ℝ}

def shift (T : ℝ) (k : ℕ) (z : E) := tx (k*T) 0 + z

lemma tail (hT : 0 < T) (b : ℝ) {S : Set E}
    (h : ∀ᶠ k in atTop, MapsTo (shift T k) (tube b (b+T)) S) : S ∈ endI := by
  obtain ⟨n, hn⟩ := eventually_atTop.mp h
  refine mem_inf_principal.mpr ⟨_, eventually_ge_atTop (b+n*T), ?_⟩
  intro x hx hX
  have le : (n:ℝ) ≤ (x 0 - b) / T := (le_div_iff₀ hT).mpr (le_sub_iff_add_le'.mpr hx)
  let k := ⌊(x 0 - b) / T⌋₊
  have lo : k*T ≤ x 0 - b :=
    (le_div_iff₀ hT).mp (Nat.floor_le ((Nat.cast_nonneg n).trans le))
  have hi : x 0 - b < (k+1 : ℝ)*T :=
    (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one _)
  have m : x - tx (k*T) 0 ∈ tube b (b+T) := by
    constructor
    · rw [slice, Pi.sub_apply, tx_zero]
      constructor <;> linarith only [lo, hi]
    · rw [sp_sub, sp_tx, sub_zero]; exact hX.2
  simpa only [shift, add_sub_cancel] using hn k (Nat.le_floor le) m

lemma tunnel (hT : 0 < T) (b : ℝ) {S : Set E} (h : S ∈ endI) :
    ∀ᶠ k in atTop, MapsTo (shift T k) (tube a b) S := by
  obtain ⟨_, hl, hs⟩ := mem_inf_principal.mp h
  obtain ⟨r, hr⟩ := mem_atTop_sets.mp hl
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const' hT).eventually
    (eventually_ge_atTop (max r 0 - a))] with k hk x hx
  have le : max r 0 ≤ shift T k x 0 := by
    rw [shift, Pi.add_apply, tx_zero]
    exact (sub_le_iff_le_add.mp hk).trans (add_le_add_right hx.1.1 _)
  exact hs (hr _ ((le_max_left ..).trans le)) ⟨(le_max_right ..).trans le,
    by rw [shift, sp_add, sp_tx, zero_add]; exact hx.2⟩

open Merger

def view (f : ℕ → E → Mat 4 4) (T : ℝ) (L : ℕ × ℕ → ℝ) (k : ℕ × ℕ) : Lor M :=
  ofSlice (Coord.window (f k.1) (k.2*T) (L k))

/-- Family of launches. We use only window convergence as the launch index
grows, uniformly in cycle index; no convergence at fixed launch is needed. -/
structure Cycle (f : ℕ → E → Mat 4 4) (T : ℝ) (L : ℕ × ℕ → ℝ) (g : Lor M)
    (Ω : Set E) (a : ℝ) : Prop extends Setting shallowI (view f T L) g Ω a where
  period : 0 < T
  unit (k) : 0 < L k
  lim : ∀ᶠ n in atTop, Tendsto (fun k => L (n, k)) atTop (𝓝 0)
  tested : ¬ BadRay g
  sliced : ∀ᶠ n in atTop, ∀ p ∈ iCoords, Sliced (f n p)

variable {f : ℕ → E → Mat 4 4} {L : ℕ × ℕ → ℝ} {Ω : Set E} {g : Lor M}
    (C : Cycle f T L g Ω a)

include C

lemma Cycle.scale (k : ℕ × ℕ) (z : E) :
    (L k)^2 • (view f T L k).mat z = f k.1 (shift T k.2 z) :=
  smul_inv_smul₀ (pow_ne_zero _ (C.unit k).ne') _

lemma Cycle.mass (b : ℝ) {Φ : Mat 4 4 → ℝ} (hΦ : Continuous Φ) :
    ∃ R, ∀ᶠ k in shallowI, ∀ x ∈ tube a b, Φ ((view f T L k).mat x) ≤ R := by
  have h : ∀ᶠ z in atTop ×ˢ shallowI, ∀ x ∈ tube a b, Φ ((view f T L z.2).mat x) ≤ z.1 := by
    refine eventually_all_compact tube_compact fun x hx => ?_
    obtain ⟨R, hR⟩ := exists_gt (Φ (g.mat x))
    have t := (hΦ.tendsto _).comp (C.cones x (C.covers _ hx)).cone_g
    exact (((t.comp ((tendsto_snd.comp tendsto_fst).prodMk tendsto_snd)).eventually
      (ge_mem_nhds hR)).and ((tendsto_fst.comp tendsto_fst).eventually
        (eventually_ge_atTop R))).mono fun _ h => le_trans h.1 h.2
  exact h.curry.exists

lemma Cycle.contracting : ∀ᶠ n in atTop, Contracting (f n) := by
  obtain ⟨R, hR⟩ := C.mass (a+T) continuous_norm
  filter_upwards [C.sliced, C.lim, eventually_shallower.mp hR] with n hs hl hr
  refine ⟨hs, Metric.tendsto_nhds.mpr fun ε he => tail C.period a ?_⟩
  have t := (hl.pow 2).mul_const R
  rw [zero_pow (by decide), zero_mul] at t
  filter_upwards [t.eventually (gt_mem_nhds he)] with k hk x hx
  change dist (f n (shift T k x)) 0 < ε
  rw [← C.scale (n, k) x, dist_zero_right, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (hr k x hx) (sq_nonneg _)).trans_lt hk

lemma Cycle.isoEmb (k : ℕ × ℕ) :
    (view f T L k).IsoEmb ((ofSlice (f k.1)).scale ((L k^2)⁻¹)) 0 univ univ (shift T k.2) := by
  have j (x) : jac M M (shift T k.2) x = 1 := by
    rw [← jac_id (x := x), jac_flat, jac_flat]
    exact congrArg _ (fderiv_const_add (f := id) (tx (k.2*T) 0))
  refine ⟨⟨isOpen_univ, mapsTo_univ .., cdOn_flat_iff.mpr
    ((contDiff_const.add contDiff_id).contDiffOn), ?_, ?_⟩,
    fun _ _ _ _ => add_left_cancel⟩
  · intro x _
    rw [j, Cone.pull_one]
    exact (Cone.ofSlice_smul (inv_pos.mpr (pow_pos (C.unit k) 2)) (f k.1 (shift T k.2 x))).symm
  · intro x _
    rw [j, Matrix.det_one]; exact one_ne_zero

variable [GeoAPI] [GeoConvergenceAPI] [PathTheory] [NormalAPI]
  [CurvatureAPI] [SecondAPI] [Slope.GeoAPI] [Slope.API]

theorem Cycle.engine : ∀ᶠ n in atTop, Engine (f n) := by
  obtain ⟨B, block⟩ := C.blocker C.tested
  let b := B.height + T
  obtain ⟨R, r⟩ := C.mass b (continuous_id.matrix_det.abs)
  filter_upwards [C.contracting, C.lim,
    eventually_shallower.mp (block.and (r.and (C.eventually_reg.and (C.outflow b))))]
    with n cont lim ok
  refine ⟨cont, ?_⟩
  intro S hS X H U φ i ho g' y hy
  obtain ⟨V, hV, _, hl, no⟩ := mem_prod_iff.mp
    (no_scene (B := B) (a := a) (bmax := b) (R := R) g' (ho.mem_nhds hy))
  refine Filter.disjoint_iff.mpr ⟨Vᶜ, ?_, V, hV, disjoint_compl_left⟩
  change φ ⁻¹' Vᶜ ∈ endI
  refine tail C.period B.height ?_
  have t := tendsto_nhdsWithin_iff.mpr
    ⟨lim, show ∀ᶠ k in atTop, L (n, k) ∈ Ioi 0 from .of_forall (fun _ => C.unit _)⟩
  filter_upwards [t hl, tunnel (a := a) C.period b hS]
    with k hL sub x hx hy
  obtain ⟨hk, hr, reg, out⟩ := ok k
  have ht : tube a (slice x) ⊆ tube a b :=
    fun _ h => ⟨⟨h.1.1, h.1.2.trans hx.1.2⟩, h.2⟩
  refine no (a := (φ (shift T k x), L (n, k))) ⟨hy, hL⟩ {
    b := slice x
    O := Ω ∩ shift T k ⁻¹' S
    g := view f T L (n, k)
    f := φ ∘ shift T k
    high := hx.1.1
    short := hx.1.2
    domain := fun _ h => ⟨C.covers _ h, sub (ht h)⟩
    reg := reg.toGoodOn.mono inter_subset_left
    out := ⟨fun _ h => out.time _ (ht h), fun _ h => out.out _ (ht h)⟩
    blocked := hk
    bound := fun _ h => hr _ (ht h)
    iso := ?_
    center := ⟨x, ⟨⟨C.past.le.trans (B.height_pos.le.trans hx.1.1), le_rfl⟩, hx.2⟩, rfl, rfl⟩
  }
  exact ((i.scale _).comp ((C.isoEmb (n, k)).mono
    (reg.isOpen.inter (i.isOpen.preimage (continuous_const.add continuous_id)))
    (subset_univ _) (fun _ h => h.2))).maps (mapsTo_univ ..)

omit C

/-! ## Application to the merger -/

open BaseStation
open scoped Assembly.Merger

omit [GeoAPI] [GeoConvergenceAPI] [PathTheory] [NormalAPI]
  [CurvatureAPI] [SecondAPI] [Slope.GeoAPI] [Slope.API] in
lemma vanish {P : ℝ} (L : ℕ → ℝ → ℝ) (h : 0 < P)
    (pos : ∀ n t, 0 < L n t)
    (r : Tendsto (fun k => L k.1 (k.2*P+P) / L k.1 (k.2*P)) shallowI (𝓝 (Real.exp (-P)))) :
    ∀ᶠ n in atTop, Tendsto (fun k : ℕ => L n (k*P)) atTop (𝓝 0) := by
  obtain ⟨q, q₁, q₂⟩ := exists_between (Real.exp_lt_one_iff.mpr (neg_neg_of_pos h))
  filter_upwards [eventually_shallower.mp (r.eventually (ge_mem_nhds q₁))] with n hn
  apply (summable_of_ratio_norm_eventually_le q₂ ?_).tendsto_atTop_zero
  filter_upwards with k
  simpa only [Real.norm_of_nonneg (pos _ _).le, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    using (div_le_iff₀ (pos _ _)).mp (hn k)

attribute [local irreducible] IField.unit

public theorem ready
    [Run] [BaseStation] [BaseOK] [Stride] [IField] [EField]
    [IShallow] [IBase] [Emitter.Tide] : Ready := by
  have h5 : (5:ℕ∞ω) ≤ order Run.r := by
    exact_mod_cast show 5 ≤ order Run.r by unfold order; omega
  let W := {x : E | -IField.margin < x 0 ∧ rad (sp x) < 0.1302}
  let aa := -(IField.margin/2)
  have ho : IsOpen W :=
    (isOpen_lt continuous_const continuous_slice).inter
      (isOpen_lt (continuous_rad.comp cont_sp) continuous_const)
  have ha := half_pos IField.margin_pos
  have hw {x : E} (t : aa ≤ x 0) (d : sp x ∈ disk) : x ∈ W :=
    ⟨(neg_lt_neg (half_lt_self IField.margin_pos)).trans_le t,
      (show rad (sp x) ≤ rim from d).trans_lt (by norm_num [rim])⟩
  have sl x (hx : x ∈ W) : Sliced (gi x) :=
    (IBase.sliced x (hx.2.trans (by norm_num))).smul (Real.exp_pos _)
  have out : Outflow (ofSlice gi) W := by
    refine ⟨temporalOn_ofSlice sl, fun x _ e => ⟨?_, fun v hv ne => ?_⟩⟩
    · exact (cdAt_iff_contDiffAt M line).mpr
        (((contDiff_apply ℝ ℝ 0).comp contDiff_switch).contDiffAt.of_le (by decide))
    · change (Cone.ofSlice (_ • i x)).causal v at hv
      rw [Cone.ofSlice_smul (Real.exp_pos _), Cone.scale_causal _ (Real.exp_pos _)] at hv
      rw [jac_mulVec]
      exact IBase.temporal x (by rw [radClock_eq_zero.mpr e]; exact ⟨le_rfl, zero_le_one⟩) v hv ne
  have hn : ¬ BadRay (ofSlice gi) := by
    rintro ⟨z, h, st, flat⟩
    obtain ⟨t, ht, no⟩ := Emitter.Tide.test z st h
    exact no (flat t ht.le).2

  constructor
  let f := IField.phys
  let L := fun k : ℕ × ℕ => IField.unit k.1 (k.2*P)
  let w := fun k : ℕ × ℕ => Coord.window (f k.1) (k.2*P) (L k)
  have pos k : 0 < L k := IField.unit_pos ..
  have wk : ∀ᶠ k in shallowI, ∀ x ∈ W, ContDiffAt ℝ 2 (w k) x ∧ Sliced (w k x) := by
    filter_upwards [tendsto_shallower_fst.eventually IShallow.smooth] with k reg x hx
    have m : tx (k.2*P) 0 + x ∈ W := by
      refine ⟨?_, ?_⟩
      · rw [Pi.add_apply, tx_zero]
        exact hx.1.trans_le (le_add_of_nonneg_left
          (mul_nonneg (Nat.cast_nonneg _) BaseOK.P_pos.le))
      · rw [sp_add, sp_tx, zero_add]; exact hx.2
    obtain ⟨c, s⟩ := reg _ m.1 m.2
    exact ⟨(show ContDiffAt ℝ 2 (fun _ => (L k ^ 2)⁻¹) x from contDiffAt_const).smul
      ((c.of_le (by decide : (2 : ℕ∞ω) ≤ ∞)).comp x (contDiffAt_const.add contDiffAt_id)),
      s.smul (inv_pos.mpr (pow_pos (pos k) _))⟩
  have t x (hx : x ∈ W) : TendsCAt 5 shallowI w gi x :=
    (IShallow.window hx.1 hx.2).of_le h5
  exact Cycle.engine (show Cycle f P L (ofSlice gi) W aa from {
    reg := regular_ofSlice sl ho (fun _ hx => (t _ hx).contDiffAt.contDiffWithinAt)
    eventually_reg := wk.mono fun _ wk => regular_ofSlice
      (fun _ hx => (wk _ hx).2) ho (fun _ hx => (wk _ hx).1.contDiffWithinAt)
    tends hx := t _ hx
    toOutflow := out
    cones x hx := (t x hx).tendsto.cone_ofSlice (sl x hx)
      (((tendsto_fst.eventually wk).and
        (tendsto_snd.eventually (ho.eventually_mem hx))).mono fun _ hz => (hz.1 _ hz.2).2.isSymm)
    covers _ := fun _ hx => hw hx.1.1 hx.2
    past := neg_neg_of_pos ha
    period := BaseOK.P_pos
    unit := pos
    lim := vanish _ BaseOK.P_pos IField.unit_pos (IShallow.unit_ratio P)
    tested := hn
    sliced := by
      filter_upwards [IShallow.smooth] with n reg x hx
      have h := hw ((neg_neg_of_pos ha).le.trans hx.1) hx.2
      exact (reg x h.1 h.2).2
  })

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Tip.ready

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Tip
