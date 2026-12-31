module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky.Zone.Guard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky.Cap
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryBuilderAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryCausalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.InnerEndWallGeoAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundarySection
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky.Horizontal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMDeriv

/-!
# Two regions above the cap

Taking our point of departure at the cap (rather than launch),
we use compact slabs of the all-time exterior chart, cut along
two cylinders at which radius is a (reversed) temporal function.
Thus both slabs have the property of containing short causal
predecessors of every point except the entry, with data on
that entry agreeing with the cap.

The larger regions give coherent copies into the greatest
development. The smaller regions avoid the trapped spheres.
These regions, and geometric properties of their union,
are packaged into a `Shelter` for use in the causal argument.

In particular we trap the (openly) visible region above the cap
inside this union: at any finite wall time we can use a single
compact piece and its causal barrier property. To close that
argument to the horizon itself, we use short timelike geodesics
and the finite-interval compactness criterion from the exterior.

Cf. ADS `zcausal`, especially passage to the closure.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky.Zone

set_option autoImplicit false

-- Group standing hypotheses together in internal arguments.

set_option linter.unusedSectionVars false

noncomputable section

open Set Filter Align
open scoped Real ContDiff Topology Matrix

/-! ## Regional criteria -/

structure Stock (X : Universe) (τ : V 3 → X.M) (K E : Set X.M) : Prop where
  compact : IsCompact K
  sub : K ⊆ X.U
  down : ∀ x ∈ K \ E, X.W.Down K x
  entry : E ⊆ τ '' disk

/-- A part `Z` of spacetime, supplied by the exterior.
`τ` is the cap disk with rim time `T`. -/
structure Shelter (X : Universe) (τ : V 3 → X.M) (T : ℝ) (Z : Set X.M) : Prop where
  sub : Z ⊆ X.U
  wall (q : cyl) : T ≤ q.1 → ∃ K E, Stock X τ K E ∧ K ⊆ Z ∧ q ∈ X.W.dom K
  trap : ∃ f, TrappedSphere X.g f ∧ ∃ K E, Stock X τ K E ∧ range f ⊆ X.phys ∩ ((K \ E) \ Z)
  cap : ∃ f, TrappedSphere X.g f ∧ range f ⊆ X.phys ∩ (τ '' disk)
  ceiling {a b : ℝ} {γ : ℝ → Tangent X.M} :
    a < b → X.g.GeoOn γ (Ioo a b) →
    (∀ t ∈ Ioo a b, X.g.IsCausal (γ t)) →
    (∀ t ∈ Ioo a b, (γ t).base ∈ X.phys ∩ (Z \ τ '' disk)) →
    ∃ K, IsCompact K ∧ K ⊆ Z ∧ ∀ t ∈ Ioo a b, (γ t).base ∈ K

/-- Inputs on the exterior. -/
structure Secured [Request] [Design] [Moment] (δ : ℝ) (g : Rep) : Prop extends Guard δ g where
  small : m < 1 / 8
  slow : m * (2 - δ) ≤ r0
  pos : 0 < δ
  le : δ ≤ 0.01
  sol : ∀ p ∈ outerTube δ, Canvas.Solution 1 ∞ g p
  mark : ∃ t : Twist, t.Aligned g ∧ ∀ p ∈ short, t.map p = p

section Geometry

/-! ## Transport -/

section
variable {M N : Mfd 4}

lemma copy_down [Lor.PathCalc] {W : Wall M} {X : Wall N} {K : Set M} {f : M → N} {x : M}
    (c : W.Copy X ∞ K f) (hx : x ∈ K) (d : W.Down K x) : X.Down (f '' K) (f x) := by
  obtain ⟨A, B, a, b, hs, i⟩ := c
  obtain ⟨U, u, pred⟩ := d
  have p := hs hx
  have : Nonempty M := ⟨x⟩
  obtain ⟨r, j, e⟩ := i.exists_inverse a.toBasic b.toBasic
  refine ⟨f '' (A ∩ U), ?_, fun y hy => ?_⟩
  · rw [← b.isOpen.nhds_eq (i.maps a.toBasic p), ← i.map_nhds a.toBasic b.toBasic p]
    exact image_mem_map (inter_mem self_mem_nhdsWithin (by rwa [a.isOpen.nhds_eq p]))
  · obtain ⟨z, ⟨h, _⟩, rfl⟩ := hy.left_mem
    refine mem_image_of_mem _ (pred _ ?_)
    rw [← e h, ← e p]
    refine j.map_causal' (b.mono (i.relOpen_image a.toBasic b.toBasic)).toBasic a.toBasic
      (image_mono inter_subset_left) ?_ hy
    rintro _ ⟨_, ⟨h', h''⟩, rfl⟩; rwa [e h']

lemma trap_iso [SurfaceAPI] {g : Lor M} {h : Lor N} {U W} {f : M → N} {s : sph 2 → M}
    (i : g.IsoEmb h ∞ U W f) (hg : h.Regular 1 W)
    (t : TrappedSphere g s) (m : ∀ x, s x ∈ U) :
    TrappedSphere h (f ∘ s) := by
  have c x := (t.smooth x).of_le (by decide : (1:ℕ∞ω) ≤ ∞)
  refine ⟨fun x => CdAt.comp x ((i.cdAt (m x)).of_le le_rfl) (t.smooth x),
    fun x y e => t.injective (i.injOn (m x) (m y) e), fun x => ?_, fun x v => ?_⟩
  · rw [i.first_comp (c x) (m x)]
    exact t.spacelike x
  obtain ⟨v, rfl⟩ := mulVec_surjective_iff_det_ne.mpr (i.det _ (m x)) v
  intro nh ne hc
  rw [i.first_comp (c x) (m x), (i.toLocalIso.of_le (by decide)).second_comp hg
    ((t.smooth x).of_le (by decide)) (m x)]
  refine t.trapped _ _ ?_ (by rintro rfl; simp at ne) ((i.causal_iff (m x)).mp hc)
  have gm : pull (h.mat (f (s x))) (jac M N f (s x)) = g.mat (s x) :=
    congrArg Cone.g (i.cone _ (m x))
  rw [jac_comp x ((i.cdAt (m x)).of_le (by decide)) (c x), Matrix.transpose_mul] at nh
  rw [← gm, pull]
  simp only [Function.comp_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc] at nh ⊢
  exact nh

lemma copy_eqOn [Lor.GeoAPI] [SurfaceAPI]
    {W : Wall M} {X : Wall N} {K : Set M} {f f' : M → N}
    (c : W.Copy X ∞ K f) (c' : W.Copy X ∞ K f') (hc : IsPreconnected K)
    {B σ z} (s : W.Section ∞ B σ) (hz : z ∈ interior B) (hx : σ z ∈ K)
    (he : f ∘ σ =ᶠ[𝓝 z] f' ∘ σ) : EqOn f f' K := by
  obtain ⟨U, _, h, b, hu, i⟩ := c
  obtain ⟨U', _, h', b', hu', i'⟩ := c'
  have o := h.isOpen.inter h'.isOpen
  have l := h.mono (o.mono inter_subset_left h.isOpen.subset)
  let V := connectedComponentIn (U ∩ U') (σ z)
  have r : RelOpen V (U ∩ U') := l.component _
  have sub : K ⊆ V := hc.subset_connectedComponentIn hx (subset_inter hu hu')
  refine EqOn.mono sub ?_
  exact (i.toImm.restrict (r.subset.trans inter_subset_left) b.subset_region).eqOn_of_section
    (i'.toImm.restrict (r.subset.trans inter_subset_right) b'.subset_region)
    (l.mono r).toBasic b.around.region.toBasic isPreconnected_connectedComponentIn
    s hz (sub hx) he

lemma lift_geo [Lor.GeoCore] [Nonempty M] {g : Lor M} {h : Lor N} {U W}
    {f : M → N} (i : g.IsoEmb h ∞ U W f)
    (hg : g.Regular 2 U) (hh : h.Regular 2 W)
    {Z : Set M} (hz : Z ⊆ U) {I} {γ}
    (geo : h.GeoOn γ I) (hc : ∀ t ∈ I, h.IsCausal (γ t))
    (hm : ∀ t ∈ I, (γ t).base ∈ f '' Z) :
    ∃ x, g.GeoOn x I ∧ (∀ t ∈ I, g.IsCausal (x t)) ∧ ∀ t ∈ I,
      (x t).base ∈ Z ∧ f (x t).base = (γ t).base := by
  have j := i.invFunOn.toLocalIso.of_le (by decide : 1 ≤ (∞:ℕ∞ω))
  have hmem := fun t ht => image_mono (f := f) hz (hm t ht)
  refine ⟨_, j.geoOn (hh.mono j.isOpen i.mapsTo.image_subset) hg geo (fun t ht => hmem t ht),
    fun t ht => (j.causal_iff (hmem t ht)).mpr (hc t ht), fun t ht => ?_⟩
  change Function.invFunOn f U (γ t).base ∈ Z ∧ f (Function.invFunOn f U (γ t).base) = _
  obtain ⟨x, hx, e⟩ := hm t ht
  rw [← e, i.injOn.leftInvOn_invFunOn (hz hx)]
  exact ⟨hx, rfl⟩

end

variable [Request] [Design] [Moment]

set_option genSizeOf false
set_option genInjectivity false

structure Setup where
  X : Universe
  C : ℝ
  τ : V 3 → X.M
  full : X.W.Full X.U
  whole : X.W.Whole X.U τ
  δ : ℝ
  g : Rep
  safe : Secured δ g
  t : Twist
  align : t.Aligned g
  short : ∀ p ∈ short, t.map p = p
  anchors : Anchors δ g (X.W.reverse.remark (cylShift C)) τ

namespace Setup
variable (D : Setup)

def b := m * (2 - D.δ)
def pad := m * (2 - D.δ / 2)
abbrev lo := low D.δ
abbrev mi := mid D.δ
abbrev hi := high D.δ
def W := (GW D.g D.t.mark).reverse.remark (cylShift D.C)
def U := {p | D.b < χ p ∧ χ p ≤ π / 2}

-- Slabs between a and b, at radius ≥ r

def region (r : ℝ) := {p : V 4 | p 0 ≤ D.b ∧ r ≤ χ p ∧ χ p ≤ π / 2}
def K (r a : ℝ) := {p ∈ D.region r | a ≤ p 0}
def E (r : ℝ) := {p ∈ D.region r | p 0 = D.b}
def A (r : ℝ) := {x ∈ disk | r ≤ π / 2 * rad x}

def piece (r a : ℝ) : Piece := ⟨_, D.W, D.K r a, D.E r⟩

lemma bpos : 0 < D.b := mul_pos m_pos (by linarith only [D.safe.le])
lemma b_pad : D.b < D.pad := mul_lt_mul_of_pos_left (by linarith only [D.safe.pos]) m_pos
lemma pad_lo : D.pad < D.lo := mul_lt_mul_of_pos_left (by linarith only [D.safe.pos]) m_pos
lemma lo_mi : D.lo < D.mi := mul_lt_mul_of_pos_left (by linarith only [D.safe.pos]) m_pos
lemma mi_hi : D.mi < D.hi := mul_lt_mul_of_pos_left (by linarith only [D.safe.pos]) m_pos
lemma lo_hi : D.lo < D.hi := D.lo_mi.trans D.mi_hi
lemma b_lo : D.b < D.lo := D.b_pad.trans D.pad_lo
lemma hipi : D.hi < π / 2 := by
  have : D.hi < m * 2 := mul_lt_mul_of_pos_left (by linarith only [D.safe.pos]) m_pos
  exact this.trans (by linarith only [Real.two_le_pi, D.safe.small])
lemma mipi : D.mi < π / 2 := D.mi_hi.trans D.hipi

variable {r a : ℝ} {p : V 4}

lemma Ksub (hr : D.b < r) : D.K r a ⊆ D.U :=
  fun _ h => ⟨hr.trans_le h.1.2.1, h.1.2.2⟩

lemma Esub (ha : a ≤ D.b) : D.E r ⊆ D.K r a :=
  fun _ h => ⟨h.1, ha.trans_eq h.2.symm⟩

lemma sol (p) (hp : p ∈ D.U) : Canvas.Solution 1 ∞ D.g p := by
  have h : m * (2 - 2 * D.δ) < D.b :=
    mul_lt_mul_of_pos_left (by linarith only [D.safe.pos]) m_pos
  exact D.safe.sol p ⟨(h.trans hp.1).le, hp.2⟩

lemma contχ : Continuous χ := continuous_rad.comp continuous_sp

lemma op : Canvas.Open 1 D.U := by
  have e : Canvas.ball 1 = {p | χ p ≤ π / 2} := by simp [Canvas.ball, χ]
  unfold Canvas.Open
  rw [e]
  refine ⟨fun _ h => h.2, fun p h => ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    contχ.continuousAt.continuousWithinAt (lt_mem_nhds h.1)] with q h h'
  exact ⟨h', h⟩

variable [Twist.API]

lemma good : D.W.Good ∞ D.U :=
  (Twist.API.wall_good D.align D.op D.sol).reverse.remark (isWarp_cylShift D.C)

/-! ## Compact pieces in the exterior chart -/

lemma χsphere {R s : ℝ} (θ : sph 2) (hr : 0 < R) : χ (roundSphere R s θ) = R := by
  rw [χ, roundSphere, sp_tx, rad_smul, rad_eq_one.mpr θ.property, mul_one, abs_of_pos hr]

lemma Ktop (hr : D.b < r) : IsCompact (D.K r a) ∧ IsPreconnected (D.K r a) := by
  let f (p : ℝ × ℝ × sph 2) := roundSphere p.2.1 p.1 p.2.2
  have e : D.K r a = f '' (Icc a D.b ×ˢ (Icc r (π / 2) ×ˢ univ)) := by
    ext p; constructor
    · rintro ⟨⟨t, h, h'⟩, t'⟩
      have j : 0 < rad (sp p) := (D.bpos.trans hr).trans_le h
      refine ⟨(p 0, χ p, ⟨dir (sp p), rad_eq_one.mp (rad_dir ?_)⟩),
        ⟨⟨t', t⟩, ⟨h, h'⟩, trivial⟩, ?_⟩
      · intro e; simp [e] at j
      simp [f, χ, roundSphere]
    · rintro ⟨⟨s, R, θ⟩, ⟨ht, ⟨h, h'⟩, _⟩, rfl⟩
      refine ⟨⟨ht.2, ?_⟩, ht.1⟩
      rw [show f (s, R, θ) = roundSphere R s θ from rfl, χsphere (R := R) θ ((D.bpos.trans hr).trans_le h)]
      exact ⟨h, h'⟩
  have c : Continuous f := by
    apply continuous_pi
    intro i
    unfold f roundSphere
    cases i using Fin.cases with
    | zero => exact continuous_fst
    | succ i =>
      exact (continuous_apply i).comp
        (continuous_snd.fst.smul (continuous_subtype_val.comp continuous_snd.snd))
  rw [e]; exact ⟨(isCompact_Icc.prod (isCompact_Icc.prod isCompact_univ)).image c,
    (isPreconnected_Icc.prod (isPreconnected_Icc.prod isPreconnected_univ)).image _ c.continuousOn⟩

variable [Lor.PathTheory]

lemma temporal : D.W.h.TemporalOn (fun p => -(p 0 - D.b)) D.U := by
  change (Lor.ofSlice D.g).reverse.TemporalOn (-(fun p => p 0 - D.b)) D.U
  refine Lor.TemporalOn.reverse fun p hp => ⟨?_, fun v hc ne => ?_⟩
  · rw [cdAt_iff_contDiffAt (flat 4) line]; fun_prop
  · rw [jac_mulVec_line, mderiv_flat,
      ((hasFDerivAt_apply (𝕜 := ℝ) 0 p).sub_const D.b).fderiv]
    exact (D.sol _ hp).sliced.causal_pos hc ne

lemma down (hr : r ∈ Icc D.lo D.hi) (h : p ∈ D.K r a \ D.E r) :
    D.W.Down (D.K r a) p := by
  have hu := D.Ksub (D.b_lo.trans_le hr.1) h.1
  have hp : p 0 < D.b := lt_of_le_of_ne h.1.1.1 fun e => h.2 ⟨h.1.1, e⟩
  obtain ⟨V, hV, hpred⟩ :
      ∃ V ∈ 𝓝[D.U] p, ∀ y, D.W.h.Causal V y p → r ≤ χ y := by
    rcases lt_or_eq_of_le h.1.1.2.1 with lt|rfl
    · refine ⟨{y | r < χ y}, contχ.continuousAt.continuousWithinAt (lt_mem_nhds lt), ?_⟩
      exact fun y hy => le_of_lt hy.left_mem
    · have tp : D.W.h.TemporalAt (-χ) p := D.safe.barrier hr
      exact ⟨_, tp.eventually D.good.around.goodOn hu,
        fun y hy => neg_le_neg_iff.mp (hy.temporal_le fun _ h => h)⟩
  refine ⟨(V ∩ D.U) ∩ {y | y 0 < D.b}, ?_, fun y hy => ?_⟩
  · rw [← D.good.isOpen.nhds_eq hu]
    exact inter_mem (inter_mem hV self_mem_nhdsWithin)
      ((continuous_apply 0).continuousAt.continuousWithinAt (gt_mem_nhds hp))
  · obtain ⟨⟨_, u⟩, s⟩ := hy.left_mem
    refine ⟨⟨le_of_lt s, hpred y (hy.mono fun _ h => h.1.1), u.2⟩, h.1.2.trans ?_⟩
    simpa only [neg_le_neg_iff, sub_le_sub_iff_right] using
      (hy.mono (show _ ⊆ D.U from fun _ h => h.1.2)).temporal_le D.temporal

lemma around (hr : D.b < r) : D.W.Around ∞ (D.K r a) :=
  D.good.around.mono (D.Ksub hr)

lemma ok (hr : r ∈ Icc D.lo D.hi) (ha : a ≤ D.b) : (D.piece r a).Ok ∞ := by
  have h := D.b_lo.trans_le hr.1
  refine ⟨by decide, D.around h, (D.Ktop h).1, ⟨_, fun p hp => D.temporal p (D.Ksub h hp)⟩,
    D.Esub ha, ?_, fun _ => D.down hr⟩
  have : D.E r = D.K r D.b := Subset.antisymm (D.Esub le_rfl)
    (fun _ h => ⟨h.1, h.1.1.antisymm h.2⟩)
  exact (show IsCompact (D.E r) from this.symm ▸ (D.Ktop h).1)

/-! ## Entry on the cap annulus -/

lemma horiz_image : horizontal D.b '' A r = D.E r := by
  apply Subset.antisymm
  · rintro _ ⟨x, ⟨h, h'⟩, rfl⟩
    refine ⟨⟨le_rfl, ?_⟩, rfl⟩
    rw [χ, horizontal_rad]
    exact ⟨h', mul_le_of_le_one_right Real.pi_div_two_pos.le (mem_disk.mp h)⟩
  · rintro p ⟨⟨-, h, h'⟩, e⟩
    let x := (π / 2)⁻¹ • sp p
    have ex : horizontal D.b x = p := by
      rw [← e, horizontal]
      unfold x
      rw [smul_inv_smul₀ Real.pi_div_two_pos.ne', tx_sp]
    rw [← ex, χ, horizontal_rad] at h h'
    exact ⟨x, ⟨mem_disk.mpr ((mul_le_mul_iff_right₀ Real.pi_div_two_pos).mp
      (h'.trans_eq (mul_one _).symm)), h⟩, ex⟩

lemma sectionA (hr : D.b < r) : D.W.Section ∞ (A r) (horizontal D.b) := by
  have sub : horizontal D.b '' A r ⊆ D.U := by
    rw [D.horiz_image]
    exact (D.Esub le_rfl).trans (D.Ksub hr)
  exact section_horizontal (D.good.around.mono sub)
    (isCompact_disk.inter_right (isClosed_le continuous_const (continuous_const.mul continuous_rad)))
    (fun p hp => (D.sol _ (sub hp)).sliced)

lemma foot (hr : D.b < r) : (D.piece r a).Foot ∞ (A r) (horizontal D.b) := by
  refine ⟨D.sectionA hr, D.horiz_image, fun x hx => ⟨_, ⟨D.temporal _ ?_, ?_⟩, ?_⟩⟩
  · apply (D.Esub le_rfl).trans (D.Ksub hr)
    rw [← D.horiz_image]
    exact mem_image_of_mem _ hx
  · exact Eventually.of_forall (by simp [horizontal_time])
  · refine Eventually.of_forall fun y hy => ?_
    exact ⟨neg_nonneg.mpr (sub_nonpos.mpr hy.1.1),
      fun h => ⟨hy.1, sub_eq_zero.mp (neg_eq_zero.mp h)⟩⟩

lemma rim : D.X.W.rim D.τ = Prod.mk (D.C - D.b) := by
  funext θ
  let q := D.X.W.rim D.τ θ
  obtain ⟨e, e'⟩ := Prod.mk.inj (show (-q.1 + D.C, q.2) = (D.b, θ) from D.anchors.mark θ)
  exact Prod.ext (show q.1 = D.C - D.b by linarith only [e]) e'

variable [Canvas.API]

lemma int (hu : p ∈ D.U) (hp : χ p < π / 2) : p ∈ interior D.U := by
  rw [Canvas.API.interior_eq zero_lt_one D.op]
  exact ⟨hu, by rwa [one_mul]⟩

lemma omega (hp : χ p = π / 2) : D.W.Ω p = 0 := by
  change Real.cos (1 * χ p) / 1 = _
  rw [one_mul, hp, Real.cos_pi_div_two, div_one]

lemma padU {x} (hx : x ∈ A D.pad) : horizontal D.b x ∈ D.U := by
  apply (D.Esub le_rfl).trans (D.Ksub D.b_pad)
  rw [← D.horiz_image]
  exact mem_image_of_mem _ hx

lemma padInt {x} (hx : x ∈ A D.pad) (hi : x ∈ interior disk) : horizontal D.b x ∈ interior D.U := by
  refine D.int (D.padU hx) ?_
  rw [χ, horizontal_rad]
  exact mul_lt_of_lt_one_right Real.pi_div_two_pos (mem_interior_disk.mp hi)

lemma mark_edge (θ : sph 2) : D.t.mark (horizontal D.b θ.val) = (D.b, θ) := by
  rw [Twist.mark, Function.comp_apply, D.short]
  · simpa only [Canvas.edge, horizontal, div_one] using Canvas.API.mark_edge zero_lt_one (D.b, θ)
  · constructor
    · rw [horizontal_time, abs_of_pos D.bpos]
      exact D.safe.slow.trans (le_mul_of_one_le_left (D.bpos.le.trans D.safe.slow) (by norm_num))
    · rw [horizontal_rad, rad_eq_one.mpr θ.property, mul_one]

variable [SurfaceAPI]

lemma matchEntry : D.X.W.Match D.W D.τ (horizontal D.b) (A D.lo) := by
  have e : D.W.g.reverse = (Canvas.wall 1 D.g).g := Lor.reverse_reverse (Canvas.wall 1 D.g).g
  have l : D.X.W.g.reverse = (D.X.W.reverse.remark (cylShift D.C)).g := rfl
  have u : horizontal D.b = slot (2 - D.δ) := rfl
  refine ⟨A D.pad, D.sectionA D.b_pad, fun _ h => h.1, ?_, fun _ h => h.1, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have lt := D.pad_lo.trans_le hx.2
    filter_upwards [self_mem_nhdsWithin,
      (continuous_const.mul continuous_rad).continuousAt.continuousWithinAt (lt_mem_nhds lt)] with y h h'
    exact ⟨h, le_of_lt h'⟩
  · intro x hx
    refine ⟨fun e hi => (D.good.pos (D.padInt hx hi)).ne' e, fun h => D.omega ?_⟩
    rw [χ, horizontal_rad, (mem_disk.mp hx.1).eq_or_lt.resolve_right (mt mem_interior_disk.mpr h), mul_one]
  · intro θ _
    change cylShift D.C (cylRev (D.t.mark _)) = D.X.W.rim D.τ θ
    rw [D.mark_edge, D.rim]
    simp [cylShift, cylRev, sub_eq_add_neg, add_comm]
  · intro x hx
    by_cases h : x ∈ interior disk
    · have rev {N : Mfd 4} (g : Lor N) : g.first (flat 3) = g.reverse.first (flat 3) := rfl
      rw [Wall.data_h h, Wall.data_h h, rev D.W.g, rev D.X.W.g, e, l, u]
      exact (D.anchors.first _ (mem_interior_disk.mp h) hx.2).symm
    · simp [Wall.data, h]
  · intro x hx
    by_cases h : x ∈ interior disk
    · rw [Wall.data_k h, Wall.data_k h, ← neg_inj,
        ← Lor.reverse_dataK (D.good.phys.good _ (D.padInt hx h)) ((D.sectionA D.b_pad).phys hx),
        ← Lor.reverse_dataK (D.whole.phys.good _ (D.whole.maps_interior h)) (D.whole.span.phys hx.1),
        e, l, u]
      exact (D.anchors.dataK _ (mem_interior_disk.mp h) hx.2).symm
    · simp [Wall.data, h]

/-! ## Coherent copies -/

abbrev Map := V 4 → D.X.M

structure Slice (a : ℝ) (f : D.Map) : Prop where
  bound : a ≤ D.b
  copy : D.W.Copy D.X.W ∞ (D.K D.lo a) f
  maps : MapsTo f (D.K D.lo a) D.X.U
  agrees : EqOn (f ∘ horizontal D.b) D.τ (A D.lo)

variable [Piece.ConsumeAPI] [Lor.GeoAPI]

lemma exists_slice (ha : a ≤ D.b) : ∃ f, D.Slice a f := by
  obtain ⟨f, c, m, h⟩ := D.full.consumePart D.whole (D.ok ⟨le_rfl, D.lo_hi.le⟩ ha)
    (D.foot D.b_lo) D.matchEntry
  exact ⟨f, ha, c, m, fun _ hx => (h _ hx).eq_of_nhdsWithin hx.1⟩

lemma intA : (interior (A D.lo)).Nonempty := by
  obtain ⟨θ⟩ : Nonempty (sph 2) := inferInstance
  let x := (D.mi / (π / 2)) • θ.val
  have e : rad x = D.mi / (π / 2) := by
    have p := D.bpos.trans (D.b_lo.trans D.lo_mi)
    simp [x, rad_smul, rad_eq_one.mpr θ.property, abs_of_pos (div_pos p Real.pi_div_two_pos)]
  have xd : x ∈ interior disk := by
    rw [mem_interior_disk, e]
    exact (div_lt_one Real.pi_div_two_pos).mpr D.mipi
  have lt : D.lo < π / 2 * rad x := by
    rw [e, mul_div_cancel₀ _ Real.pi_div_two_pos.ne']
    exact D.lo_mi
  exact ⟨x, mem_interior_iff_mem_nhds.mpr
    (inter_mem (mem_interior_iff_mem_nhds.mp xd)
      ((continuous_const.mul continuous_rad).continuousAt (le_mem_nhds lt)))⟩

variable {D} {f f' : D.Map}

lemma Slice.unique (h : D.Slice a f) (h' : D.Slice a f') : EqOn f f' (D.K D.lo a) := by
  obtain ⟨x, hx⟩ := D.intA
  refine copy_eqOn h.copy h'.copy (D.Ktop D.b_lo).2 (D.sectionA D.b_lo) hx
    (D.Esub h.bound ?_) ?_
  · rw [← D.horiz_image]
    exact mem_image_of_mem _ (interior_subset hx)
  filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
  exact (h.agrees hy).trans (h'.agrees hy).symm

lemma Slice.mono (h : D.Slice a f) {b} (hab : a ≤ b) (hb : b ≤ D.b) : D.Slice b f :=
  have s : D.K D.lo b ⊆ D.K D.lo a := fun _ hp => ⟨hp.1, hab.trans hp.2⟩
  ⟨hb, h.copy.mono s, h.maps.mono_left s, h.agrees⟩

/-- Global chart. We use its derivatives only on open interior;
on edges of the region we work with individual copies. -/
def F (D : Setup) : D.Map :=
  fun p => (D.exists_slice (min_le_right (p 0) _)).choose p

lemma Slice.chart (h : D.Slice a f) : EqOn D.F f (D.K D.lo a) :=
  fun _ hp => (D.exists_slice (min_le_right _ _)).choose_spec.unique
    (h.mono (le_min hp.2 h.bound) (min_le_right _ _)) ⟨hp.1, min_le_left _ _⟩

variable (D)

lemma inj : InjOn D.F (D.region D.lo) := by
  intro p hp q hq e
  obtain ⟨f, h⟩ := D.exists_slice ((min_le_left _ (q 0)).trans hp.1)
  have mp : p ∈ D.K D.lo (min (p 0) (q 0)) := ⟨hp, min_le_left _ _⟩
  have mq : q ∈ D.K D.lo (min (p 0) (q 0)) := ⟨hq, min_le_right _ _⟩
  rw [h.chart mp, h.chart mq] at e
  exact h.copy.injOn mp mq e

lemma region_mono (hr : D.lo ≤ r) : D.region r ⊆ D.region D.lo :=
  fun _ hp => ⟨hp.1, hr.trans hp.2.1, hp.2.2⟩

lemma maps : MapsTo D.F (D.region D.lo) D.X.U := by
  intro p hp
  obtain ⟨f, h⟩ := D.exists_slice hp.1
  rw [h.chart ⟨hp, le_rfl⟩]
  exact h.maps ⟨hp, le_rfl⟩

lemma base (hp : p ∈ D.E D.lo) : D.F p ∈ D.τ '' disk := by
  obtain ⟨f, h⟩ := D.exists_slice hp.1.1
  rw [h.chart ⟨hp.1, le_rfl⟩]
  rw [← D.horiz_image] at hp
  obtain ⟨x, hx, rfl⟩ := hp
  exact ⟨x, hx.1, (h.agrees hx).symm⟩

lemma stock (ha : a ≤ D.b) (hr : r ∈ Icc D.lo D.hi) :
    Stock D.X D.τ (D.F '' D.K r a) (D.F '' D.E r) := by
  obtain ⟨f, h⟩ := D.exists_slice ha
  have s : D.K r a ⊆ D.K D.lo a := fun _ hp => ⟨D.region_mono hr.1 hp.1, hp.2⟩
  have eq := h.chart.mono s
  have c := h.copy.mono s
  refine ⟨?_, (D.maps.mono_left (fun _ hp => (s hp).1)).image_subset, ?_, ?_⟩
  · rw [eq.image_eq]
    exact (D.Ktop (D.b_lo.trans_le hr.1)).1.image_of_continuousOn c.cdNear.continuousOn
  · rw [eq.image_eq, (eq.mono (D.Esub ha)).image_eq]
    rintro _ ⟨⟨p, hp, rfl⟩, hne⟩
    exact copy_down c hp (D.down hr ⟨hp, fun h => hne ⟨p, h, rfl⟩⟩)
  · rintro _ ⟨p, hp, rfl⟩
    exact D.base ⟨D.region_mono hr.1 hp.1, hp.2⟩

lemma face (hp : p ∈ D.region D.lo) (hr : χ p = π / 2) :
    D.X.W.Ω (D.F p) = 0 ∧ D.X.W.mark (D.F p) = D.W.mark p := by
  obtain ⟨f, h⟩ := D.exists_slice hp.1
  rw [h.chart ⟨hp, le_rfl⟩]
  have pface : p ∈ D.W.face (D.K D.lo (p 0)) := ⟨⟨hp, le_rfl⟩, D.omega hr⟩
  refine ⟨?_, h.copy.mark pface⟩
  have mf := mem_image_of_mem f pface
  rw [← h.copy.face_image] at mf
  exact mf.2

lemma all_marks (q : cyl) (hq : D.C - D.b ≤ q.1) :
    ∃ p ∈ D.region D.hi, χ p = π / 2 ∧ D.W.mark p = q := by
  have g := D.align.toGood
  let z : cyl := (D.C-q.1, q.2)
  let p := D.t.inv.map (Canvas.edge 1 z)
  have e : D.t.map p = Canvas.edge 1 z := by
    change (D.t.map ∘ D.t.inv.map) (Canvas.edge 1 z) = _
    rw [← Twist.comp_map, Twist.API.comp_inv g, Twist.ident_map]
    rfl
  have me : D.t.mark p = z := by
    rw [Twist.mark, Function.comp_apply, e, Canvas.API.mark_edge zero_lt_one]
  have rp : χ p = π / 2 := by
    rw [χ, ← Twist.API.rad_map g, e]
    simpa only [one_mul] using Canvas.API.edge_radius zero_lt_one z
  refine ⟨p, ⟨(Twist.API.strictMono_clock g).le_iff_le.mp ?_, D.hipi.le.trans_eq rp.symm, rp.le⟩, rp, ?_⟩
  · have edge : rad (sp (horizontal D.b q.2.val)) = π / 2 := by
      rw [horizontal_rad, rad_eq_one.mpr q.2.property, mul_one]
    rw [← Twist.API.mark_time g rp, me, ← horizontal_time D.b q.2.val,
      ← Twist.API.mark_time g edge, D.mark_edge]
    exact show D.C - q.1 ≤ D.b by linarith only [hq]
  · change cylShift D.C (cylRev (D.t.mark p)) = q
    rw [me]
    exact Prod.ext (show -(D.C - q.1) + D.C = q.1 by ring) rfl

def sphere (s : ℝ) := roundSphere D.mi s

lemma radial {s} (θ : sph 2) : χ (D.sphere s θ) = D.mi :=
  χsphere _ (D.bpos.trans (D.b_lo.trans D.lo_mi))

lemma sphereK (ha : a ≤ D.b) (θ) : D.sphere a θ ∈ D.K D.lo a :=
  ⟨⟨ha, D.lo_mi.le.trans_eq (D.radial θ).symm, (D.radial θ).le.trans D.mipi.le⟩, le_rfl⟩

lemma trap (ha : a ≤ D.b) :
    TrappedSphere D.X.g (D.F ∘ D.sphere a) ∧
      range (D.F ∘ D.sphere a) ⊆ D.X.phys := by
  obtain ⟨f, h⟩ := D.exists_slice ha
  obtain ⟨U, u, sub, i⟩ := h.copy.restrict D.whole.isOpen h.maps
  have m := D.sphereK ha
  have hm (θ) : D.sphere a θ ∈ interior U :=
    u.interior_iff.mpr ⟨sub (m θ),
      D.good.pos (D.int (D.Ksub D.b_lo (m θ)) ((D.radial θ).trans_lt D.mipi))⟩
  have e : D.F ∘ D.sphere a = f ∘ D.sphere a := funext fun θ => h.chart (m θ)
  rw [e]
  refine ⟨trap_iso i.phys_emb (D.whole.phys.of_le (by decide)) (D.safe.trap _) hm, ?_⟩
  rintro _ ⟨θ, rfl⟩
  exact i.phys_emb.mapsTo (hm θ)

/-! ## Physical open chart -/

def O := interior (D.region D.lo)

lemma setO : D.O ⊆ interior D.U :=
  interior_mono fun _ h => D.Ksub D.b_lo ⟨h, le_rfl⟩

lemma iso : D.W.g.IsoEmb D.X.g ∞ D.O D.X.phys D.F := by
  have loc p (hp : p ∈ D.O) : ∃ U, p ∈ U ∧ D.W.g.LocalIso D.X.g ∞ U D.X.phys D.F := by
    obtain ⟨a, ha⟩ := exists_lt (p 0)
    obtain ⟨f, h⟩ := D.exists_slice (ha.le.trans (interior_subset hp).1)
    obtain ⟨V, -, sub, i⟩ := h.copy.restrict D.whole.isOpen h.maps
    refine ⟨interior (D.K D.lo a), ?_,
      (i.phys_emb.toLocalIso.mono isOpen_interior (interior_mono sub)
        (i.phys_emb.mapsTo.mono_left (interior_mono sub))).congr (h.chart.mono interior_subset)⟩
    exact mem_interior_iff_mem_nhds.mpr (inter_mem (mem_interior_iff_mem_nhds.mp hp)
      ((continuous_apply 0).continuousAt (le_mem_nhds ha)))
  choose U m i using loc
  exact ⟨⟨isOpen_interior, fun p hp => (i p hp).mapsTo (m p hp),
    fun p hp => ((i p hp).cdAt (m p hp)).cdWithinAt,
    fun p hp => (i p hp).cone _ (m p hp),
    fun p hp => (i p hp).det _ (m p hp)⟩,
    D.inj.mono interior_subset⟩

def Z := D.F '' D.region D.hi

def band := {p ∈ D.O | χ p ∈ Ico D.hi (π / 2)}

lemma cover : D.X.phys ∩ (D.Z \ D.τ '' disk) ⊆ D.F '' D.band := by
  rintro _ ⟨h, ⟨p, hp, rfl⟩, hne⟩
  have r := D.region_mono D.lo_hi.le hp
  have t := lt_of_le_of_ne hp.1 fun e => hne (D.base ⟨r, e⟩)
  have u := lt_of_le_of_ne hp.2.2 fun e => (D.whole.pos h).ne' (D.face r e).1
  refine ⟨p, ⟨mem_interior_iff_mem_nhds.mpr ?_, hp.2.1, u⟩, rfl⟩
  exact inter_mem ((continuous_apply 0).continuousAt (ge_mem_nhds t)) (inter_mem
    (contχ.continuousAt (le_mem_nhds (D.lo_hi.trans_le hp.2.1)))
    (contχ.continuousAt (ge_mem_nhds u)))

lemma shelter : Shelter D.X D.τ (D.C - D.b) D.Z := by
  have stock := fun a ha => D.stock (a := a) ha ⟨D.lo_hi.le, le_rfl⟩
  refine ⟨(D.maps.mono_left (D.region_mono D.lo_hi.le)).image_subset, ?_, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨p, hp, r, e⟩ := D.all_marks q hq
    have h := D.face (D.region_mono D.lo_hi.le hp) r
    exact ⟨_, _, stock _ hp.1, image_mono (fun _ hy => hy.1),
      _, ⟨⟨p, ⟨hp, le_rfl⟩, rfl⟩, h.1⟩, h.2.trans e⟩
  · obtain ⟨a, ha⟩ := exists_lt D.b
    refine ⟨_, (D.trap ha.le).1, _, _, D.stock ha.le ⟨le_rfl, D.lo_hi.le⟩,
      subset_inter (D.trap ha.le).2 ?_⟩
    rintro _ ⟨θ, rfl⟩
    have m := D.sphereK ha.le θ
    refine ⟨⟨⟨_, m, rfl⟩, ?_⟩, ?_⟩
    · rintro ⟨q, hq, e⟩
      obtain rfl := D.inj hq.1 m.1 e
      exact ha.ne hq.2
    · rintro ⟨q, hq, e⟩
      obtain rfl := D.inj (D.region_mono D.lo_hi.le hq) m.1 e
      exact D.mi_hi.not_ge (hq.2.1.trans_eq (D.radial θ))
  · refine ⟨_, (D.trap le_rfl).1, subset_inter (D.trap le_rfl).2 ?_⟩
    rintro _ ⟨θ, rfl⟩
    exact D.base ⟨(D.sphereK le_rfl θ).1, rfl⟩
  · intro a b γ hab geo causal hm
    obtain ⟨x, g, c, r⟩ := lift_geo D.iso
      ((D.good.phys.of_le (by decide)).mono isOpen_interior D.setO)
      (D.whole.phys.of_le (by decide)) (show D.band ⊆ D.O from fun _ h => h.1)
      geo causal (fun t ht => D.cover (hm t ht))
    obtain ⟨L, bd⟩ := D.safe.ceiling hab g c (fun t ht => (r t ht).1.2)
    refine ⟨_, (stock _ (min_le_right L _)).compact, image_mono (fun _ hp => hp.1), fun t ht => ?_⟩
    obtain ⟨⟨m, h, h'⟩, e⟩ := r t ht
    exact ⟨_, ⟨⟨(interior_subset m).1, h, h'.le⟩, (min_le_left ..).trans (bd t ht)⟩, e⟩

end Setup

theorem Secured.shelter [Twist.API] [Lor.PathTheory] [Canvas.API] [SurfaceAPI]
    [Piece.ConsumeAPI] [Lor.GeoAPI]
    {δ : ℝ} {g : Rep} {X : Universe} {τ C} (s : Secured δ g)
    (full : X.W.Full X.U) (whole : X.W.Whole X.U τ)
    (h : Anchors δ g (X.W.reverse.remark (cylShift C)) τ) :
    X.W.rim τ = Prod.mk (C - m * (2 - δ)) ∧ ∃ Z, Shelter X τ (C - m * (2 - δ)) Z := by
  obtain ⟨t, a, m⟩ := s.mark
  let D : Setup := ⟨_, _, _, full, whole, _, _, s, t, a, m, h⟩
  exact ⟨D.rim, _, D.shelter⟩

end Geometry

/-! ## The causal argument -/

abbrev above (X : Universe) (τ) := X.h.chronFuture X.U (τ '' disk)

section Causal

variable [Wall.CausalAPI] [Lor.LimitAPI]
variable {X : Universe} {τ : V 3 → X.M} {K E : Set X.M} {x y : X.M}
variable (w : X.W.Whole X.U τ)
include w

lemma Stock.hit (s : Stock X τ K E) {a b : ℝ} (hab : a ≤ b)
    {p : ℝ → X.M} (hp : X.h.CausalOn p (Icc a b)) (hm : MapsTo p (Icc a b) X.U)
    (ha : p a ∉ K) (hb : p b ∈ K) : ∃ t ∈ Icc a b, p t ∈ E := by
  obtain ⟨t, ⟨ht, hk⟩, low⟩ := (isCompact_Icc.of_isClosed_subset
    (hp.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc s.compact.isClosed)
    inter_subset_left).exists_isLeast ⟨_, right_mem_Icc.mpr hab, hb⟩
  refine ⟨t, ht, ?_⟩
  have lt : a < t := lt_of_le_of_ne ht.1 (by rintro rfl; exact ha hk)
  have hI : Icc a b ∈ 𝓝[≤] t :=
    mem_of_superset (Icc_mem_nhdsLE lt) (Icc_subset_Icc_right ht.2)
  by_contra hn
  obtain ⟨U, u, pred⟩ := s.down _ ⟨hk, hn⟩
  have h : p ⁻¹' U ∈ 𝓝[≤] t :=
    ((hp.continuousOn _ ht).tendsto_nhdsWithin (hm.mono_right w.isOpen.subset)).mono_left
      (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hI)) u
  obtain ⟨l, hl, sub⟩ := mem_nhdsLE_iff_exists_Icc_subset.mp (inter_mem hI h)
  exact hl.not_ge (low ⟨(sub (left_mem_Icc.mpr hl.le)).1, pred _
    ((hp.mono (sub.trans inter_subset_left)).causal hl.le (fun _ h => (sub h).2))⟩)

lemma Stock.above (s : Stock X τ K E) : K \ E ⊆ above X τ := by
  rintro x ⟨hx, n⟩
  obtain ⟨p, h, rfl, c⟩ := w.exists_line (by decide) (s.sub hx)
  obtain ⟨a, ha, hp⟩ : ∃ a, a ≤ 0 ∧ p a ∉ K := by
    by_contra! hpk
    exact (w.gh.strong.reverse.mono s.sub).not_ray s.compact
      (h.reverse.ray.mono s.sub (fun t ht => hpk (-t) (neg_nonpos.mpr ht)))
  obtain ⟨t, ht, he⟩ := s.hit w ha (h.causalOn.mono (subset_univ _)) (fun _ _ => h.mem _) hp hx
  exact ⟨_, s.entry he, c (lt_of_le_of_ne ht.2 (by rintro rfl; exact n he))⟩

lemma forward (a : x ∈ above X τ) (c : X.h.Causal X.U x y) : y ∈ above X τ := by
  obtain ⟨z, hz, h⟩ := a
  exact ⟨z, hz, (w.pushUp (by decide)).left h c⟩

lemma strict (a : x ∈ above X τ) : x ∉ τ '' disk := by
  intro h
  have p : x ∈ X.h.past X.U (τ '' disk) := by
    rw [w.past_eq_union]; exact Or.inl h
  rw [w.past_eq_diff] at p
  exact p.2 a

lemma back (s : Stock X τ K E) (a : x ∈ above X τ) (c : X.h.Causal X.U x y)
    (hy : y ∈ K) : x ∈ K := by
  by_contra n
  obtain ⟨p, h, m, rfl, rfl⟩ := c
  obtain ⟨t, ht, he⟩ := s.hit w zero_le_one h m n hy
  have sub : Icc 0 t ⊆ Icc 0 1 := Icc_subset_Icc_right ht.2
  exact strict w (forward w a ((h.mono sub).causal ht.1 (m.mono_left sub))) (s.entry he)

omit w in
lemma cut {b} (r : X.W.rim τ = Prod.mk b) (z : sph 2) : X.W.cut τ z = b := by
  rw [Wall.cut, r]

variable [Lor.PathTheory]

lemma behind (hc : X.h.Chron X.U y x) (hx : x ∈ X.phys) (hv : x ∈ closure X.visible) :
    y ∈ X.visible := by
  have o := w.eventually_chron_right (by decide) hc
  rw [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hx)] at o
  obtain ⟨z, ⟨q, m, c⟩, d⟩ := ((mem_closure_iff_frequently.mp hv).and_eventually o).exists
  exact ⟨q, m, (d.causal w.goodOn).trans c⟩

omit w in
lemma same (X : Universe) : X.g.SameCones X.h := by
  refine ⟨rfl, ?_⟩
  ext x v
  exact Cone.scale_causal (r := if 0 < X.Ω x then (X.Ω x ^ 2)⁻¹ else 1) _ (by split <;> positivity)

lemma reg : X.g.Regular 2 X.phys := w.phys.of_le (by decide)

variable [Lor.GeoAPI]

section
variable {T : ℝ} {Z : Set X.M}
variable (r : X.W.rim τ = Prod.mk T) (s : Shelter X τ T Z)
include r s

lemma cover_visible (a : x ∈ above X τ) (hx : x ∈ X.visible) : x ∈ Z := by
  obtain ⟨y, m, c⟩ := hx
  have g := (w.stamp m).chronFuture.mp (forward w a c)
  rw [cut r] at g
  obtain ⟨K, E, st, sub, z, ⟨zk, zh⟩, e⟩ := s.wall _ g.le
  obtain rfl := w.toGood.injOn ⟨st.sub zk, zh⟩ m e
  exact sub (back w st a c zk)

lemma cover_closure (hx : x ∈ X.phys) (a : x ∈ above X τ)
    (hv : x ∈ closure X.visible) : x ∈ Z := by
  have g := reg w
  obtain ⟨v, h⟩ := (g.good _ hx).exists_time
  let p : Tangent X.M := ⟨x, v⟩
  let f := X.g.pos X.phys p
  have z : X.g.Lives X.phys p 0 := g.lives_zero hx
  have tend : Tendsto f (𝓝 0) (𝓝 x) :=
    (show f 0 = x from X.g.pos_zero X.phys p) ▸ z.continuousAt_path g
  obtain ⟨y, ym, c⟩ := a
  have ev := w.eventually_chron_right (by decide) c
  rw [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hx)] at ev
  obtain ⟨l, lt, u⟩ := mem_nhdsLE_iff_exists_Icc_subset.mp
    (nhdsWithin_le_nhds ((z.eventually_time g).and (tend.eventually ev)))
  have lives {t} (ht : t ∈ Ioo l 0) := (u (Ioo_subset_Icc_self ht)).1
  obtain ⟨K, cp, sub, k⟩ := s.ceiling lt ((g.geoOn_flow p).mono fun _ => lives)
    (fun t ht => (lives ht).isCausal g ((g.good _ hx).causal_of_time h))
    (by
      intro t ht
      have a : f t ∈ above X τ := ⟨y, ym, (u (Ioo_subset_Icc_self ht)).2⟩
      have tc : X.h.Chron X.U (f t) x := by
        rw [← (same X).chron]
        exact ((lives ht).chron_past g h ht.2).mono interior_subset
      exact ⟨(lives ht).pos_mem, cover_visible w r s a (behind w tc hx hv), strict w a⟩)
  exact sub (cp.isClosed.mem_of_tendsto (tend.mono_left nhdsWithin_le_nhds)
    (mem_of_superset (Ioo_mem_nhdsLT lt) (fun _ => k _)))

lemma complete [WallGeoAPI] (p : Tangent X.M) (hm : p.base ∈ X.phys)
    (hc : X.g.IsCausal p)
    (hv : MapsTo (X.g.pos X.phys p) (X.g.life X.phys p ∩ Ici 0) (closure X.visible)) :
    Ici 0 ⊆ X.g.life X.phys p := by
  by_contra bad
  let I := X.g.life X.phys p
  let u := X.g.pos X.phys p
  have g := reg w
  have zero : 0 ∈ I := g.lives_zero hm
  have int : I.OrdConnected := X.g.life_ordConnected _ _
  have mu : MapsTo u I X.U := Lor.mapsTo_pos.mono_right interior_subset
  have cu : X.h.CausalOn u I := by
    rw [← (same X).causalOn]
    exact g.causalOn_pos hc
  have ne : p.vec ≠ 0 := by
    rintro e
    have : p = ⟨p.base, 0⟩ := by rw [← e]
    exact bad (fun t _ => by rw [this]; exact X.g.lives_zero_vec hm t)
  have no x (hx : x ∈ X.U) : ¬ Tendsto u (upperEnd I) (𝓝 x) := by
    intro lim
    rcases (w.nonneg hx).eq_or_lt with e|l
    · exact bad (WallGeoAPI.upper w.toDirichlet ne hc.1 hm isOpen_interior
        subset_rfl ⟨hx, e.symm⟩ lim).2
    · exact g.no_endpoint hm ne (.inl rfl) (w.interior_iff.mpr ⟨hx, l⟩) lim
  obtain ⟨f, ray, _, eq, -, mono⟩ := cu.reparam_ray int mu zero no
  obtain ⟨t, ht, a⟩ : ∃ t ∈ Ici (0 : ℝ), u (f t) ∈ above X τ := by
    by_contra! n
    apply w.not_ray_past
    rw [w.past_eq_diff]
    exact ray.mono sdiff_subset (fun t ht => ⟨ray.mapsTo ht, n t ht⟩)
  have mf := mapsTo_iff_image_subset.mpr eq.subset
  obtain ⟨ti, t0⟩ := mf ht
  have bd : BddAbove I := by
    obtain ⟨b, hb, n⟩ := not_subset.mp bad
    exact ⟨b, fun x hx => le_of_not_gt (fun h => n (int.out zero hx ⟨hb, h.le⟩))⟩
  have lt {x : ℝ} (hx : x ∈ Ici 0) : f x < sSup I := by
    obtain ⟨y, hy⟩ := exists_gt x
    exact (mono hx (le_trans hx hy.le) hy).trans_le (le_csSup bd (mf (le_trans hx hy.le)).1)
  have sub : Ioo (f t) (sSup I) ⊆ I := by
    rintro x ⟨h, h'⟩
    obtain ⟨y, hy, l⟩ := exists_lt_of_lt_csSup ⟨_, zero⟩ h'
    exact int.out ti hy ⟨h.le, l.le⟩
  obtain ⟨K, cp, su, k⟩ := s.ceiling (lt ht) ((g.geoOn_flow p).mono sub)
    (fun _ hx => Lor.Lives.isCausal (sub hx) g hc)
    (by
      intro x hx
      have m := Lor.mapsTo_pos (sub hx)
      have j := int.out ti (sub hx)
      have a' := forward w a ((cu.mono j).causal hx.1.le (mu.mono_left j))
      exact ⟨m, cover_closure w r s m a' (hv ⟨sub hx, le_trans t0 hx.1.le⟩), strict w a'⟩)
  obtain ⟨t', l⟩ := exists_gt t
  have ku := su.trans s.sub
  refine (w.gh.strong.mono ku).not_ray cp ((ray.shift (le_trans ht l.le)).mono ku ?_)
  intro x hx
  have l' : t < x + t' := l.trans_le (le_add_of_nonneg_left hx)
  have h' := le_trans ht l'.le
  exact k _ ⟨mono ht h' l', lt h'⟩

omit r w in
lemma future_wall (mg : X.MG) : X.W.dom X.future = {q : cyl | 0 ≤ q.1} := by
  have stamp {x} (m : x ∈ X.face) : x ∈ X.future ↔ 0 ≤ (X.mark x).1 := by
    have h := (mg.whole.stamp m).future
    rw [cut (X := X) (funext mg.slice.rim)] at h
    exact h
  ext q; constructor
  · rintro ⟨x, ⟨h, z⟩, rfl⟩
    obtain ⟨_, _, c⟩ := h
    exact (stamp ⟨c.right_mem, z⟩).mp ⟨_, by assumption, c⟩
  · intro h
    obtain ⟨_, _, st, -, z, ⟨m, e⟩, eq⟩ := s.wall (max T q.1, q.2) (le_max_left ..)
    have d : q ∈ X.dom := by
      refine mg.whole.dom_between (x := (0, q.2)) ?_ ⟨z, ⟨st.sub m, e⟩, eq⟩ ?_ ?_
      · exact ⟨_, ⟨mg.whole.maps (mem_disk.mpr (rad_eq_one.mpr q.2.property).le),
          mg.whole.span.toFace q.2⟩, mg.slice.rim q.2⟩
      · simpa only [cylLE, q.2.property, Real.arccos_one, sub_zero] using (show 0 ≤ q.1 from h)
      · simp [cylLE, q.2.property]
    obtain ⟨x, hx, rfl⟩ := d
    exact ⟨x, ⟨(stamp hx).mpr h, hx.2⟩, rfl⟩

lemma formation [WallGeoAPI] (mg : X.MG) (after : above X τ ⊆ above X X.σ) : Formed X := by
  refine ⟨future_wall s mg, ?_, complete w r s⟩
  obtain ⟨f, t, K, E, st, m⟩ := s.trap
  refine ⟨f, t, fun x hx => ?_⟩
  obtain ⟨h, d, n⟩ := m hx
  have a := st.above w d
  obtain ⟨y, hy, c⟩ := after a
  exact ⟨h, ⟨y, hy, c.causal w.goodOn⟩, fun hv => n (cover_closure w r s h a hv)⟩

end

lemma later {σ : V 3 → X.M} (w' : X.W.Whole X.U σ) {t t' : ℝ}
    (r : X.W.rim τ = Prod.mk t) (r' : X.W.rim σ = Prod.mk t')
    (d : Disjoint (τ '' disk) (σ '' disk)) (l : t < t') :
    σ '' disk ⊆ above X τ ∧ above X σ ⊆ above X τ := by
  obtain ⟨θ⟩ : Nonempty (sph 2) := inferInstance
  have h := w.span_after (θ := θ) w'.span w'.maps d (by rwa [cut r, cut r'])
  refine ⟨h, ?_⟩
  rintro x ⟨y, hy, c⟩
  exact forward w (h hy) (c.causal w.goodOn)

end Causal

/-! ## Assembly with the scale data -/

variable [Request] [Design]
variable [Twist.API] [Canvas.API] [SurfaceAPI]
  [Piece.ConsumeAPI] [Wall.CausalAPI] [Wall.FullAPI] [WallGeoAPI]
  [Lor.PathTheory] [Lor.GeoAPI] [Lor.LimitAPI]

lemma Secured.result [Moment] {δ : ℝ} {g : Rep} (s : Secured δ g)
    (l : m * (2 - δ) < r0) (h : r0 ≤ Scale.tol Request.k)
    (R : Scale) (rg : R.Good Request.k)
    (cap : Capped δ g R) : Formed R.ref ∧ R.Beacon Request.k := by
  obtain ⟨σ, τ, decked, w, r, w', d, a⟩ := cap
  obtain ⟨r', Z, z⟩ := s.shelter rg.mg.full w' a
  have disj : Disjoint R.ref.initial (σ '' disk) := by
    refine disjoint_left.mpr fun x hx hs => ?_
    obtain ⟨y, m, h, c⟩ := rg.reach _ hx
    have t := (w.stamp m).chronFuture.mp ⟨x, hs, c⟩
    rw [cut (X := R.ref) r] at t
    exact (t.trans_le h).not_ge (sub_le_self _ zero_le_one)
  obtain ⟨a, b⟩ := later rg.mg.whole w (funext rg.mg.slice.rim) r disj
    (by linarith only [rg.later, rg.room])
  have lt : R.T < R.T + r0 - m * (2 - δ) := by linarith only [l]
  have p : 0 < m * (2 - δ) := mul_pos m_pos (by linarith only [s.le])
  obtain ⟨a', b'⟩ := later (X := R.ref) w w' r r' d lt
  exact ⟨formation w' r' z rg.mg (b'.trans b),
    _, ⟨lt, by linarith only [h, p]⟩, σ, τ, decked, w, r, w', r', a, a', z.cap⟩

open Ultra

public theorem makeZone [Scene] [Sparse] [Arenas] [ArenaAPI] [WorldAPI] [GuardAPI] :
    ZoneAPI := by
  have b : Ev (m < 1 / 8) := by price []
  have d := ArenaAPI.δ_pos
  have l : Ev (m * 2 < r0) := by unfold r0; price []
  have h : Ev (r0 ≤ Scale.tol Request.k) := by
    have t : 0 < Scale.tol Request.k := by unfold Scale.tol; positivity
    unfold r0; price [t]
  constructor
  filter_upwards [b, l, h, WorldAPI.cap.solution, WorldAPI.mark, GuardAPI.cap] with i bi li hi sol mark g
  have lt := (mul_lt_mul_of_pos_left (sub_lt_self 2 d) m_pos).trans li
  exact Secured.result ⟨g, bi, lt.le, d, ArenaAPI.δ_le, sol, mark⟩ lt hi

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Sky.Zone.makeZone

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky.Zone
