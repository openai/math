module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Reactor.Ignition
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegWaveUltra
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Wiring.WiringAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Therm
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabWorkshopBoxAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

open scoped Names

open_stabilization_methods

/-!
# Tools for regularity estimates

Auxiliary results for Ha4 and the other uses of the extension argument.
Contents:

* Imposing vanishing on the inner chamber.
* Edges; boxes of fields.
* Higher difference estimate by induction from the a priori estimate.
  This part is for the applications to parameter boxes, not needed
  for proving `Reactor.API`.
* Regularity estimates for the coefficients and residual.
* High time regularity for solutions.

## Derivatives on inner chambers

Straight past segments give uniqueness of jets from values, and thus
propagate the homogeneous inner chamber condition to derivatives even
in case of a moving boundary.

Also helpers for checking shop fit and regularity.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped Extensions.Matrix SmoothBranching.FilterAll

section
namespace Reactor
open SmoothBranching SmoothBranching.Ha

open Set Branching.Ground SmoothBranching.Ground Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg
open EAlg.Reduced (Param)
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "U" => Ground G

open Metric

open Filter

theorem optic_sliced [ClipAPI] (γ : ℕ) (u : U) (z : V 4) :
    Sliced (optic γ u z) := by
  obtain ⟨h, a⟩ := ClipAPI.good γ (0, u.uncurry z)
  change Sliced ((clip γ).form.a (0, u.uncurry z))⁻¹
  exact ⟨h.inv, by simp [h.inv_inv, a]⟩

/-- The tangent cone includes an open cone: straight segments in
timelike directions. -/
theorem step_uniqueDiff {g : V 4 → Mat 4 4} {K : Set (V 4)} {z : V 4}
    (hg : Sliced (g z)) (hz : z ∈ K) (h : PDE.PastStep g K z) :
    UniqueDiffWithinAt ℝ K z := by
  refine ⟨fun x => subset_closure ?_, subset_closure hz⟩
  let S := Submodule.span ℝ (tangentConeAt ℝ K z)
  let c := Cone.ofSlice (g z)
  have mem (v : V 4) (hv : c.time v) : v ∈ S := by
    apply neg_mem_iff.mp
    apply Submodule.subset_span
    obtain ⟨hb, hp⟩ := (Cone.ofSlice_time ..).mp hv
    exact mem_tangentConeAt_of_add_smul_mem
      (tendsto_id.mono_right (nhdsGT_le_nhdsNE _))
      ((h v hp hb).mono (fun _ ht => by simpa [sub_eq_add_neg]))
  obtain ⟨v, hv⟩ : ∃ v, c.time v := ⟨_, hg.inv_col_time⟩
  have ho : IsOpen {v | c.time v} := hg.good.isOpen_time
  have t : Tendsto (fun r : ℝ => r • x + v) (𝓝[>] 0) (𝓝 v) := by
    have t : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (t.smul_const x).add_const v
  obtain ⟨r, hr, hvr⟩ := ((eventually_mem_nhdsWithin).and
    (t.eventually (ho.mem_nhds hv))).exists
  change 0 < r at hr
  change x ∈ S
  rw [← S.smul_mem_iff hr.ne', ← add_sub_cancel_right (r • x) v]
  exact S.sub_mem (mem _ hvr) (mem _ hv)

section
open SmoothBranching.Extensions

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : V 4 → E} {K : Set (V 4)}

theorem same_pd (u : UniqueDiffOn ℝ K)
    (hf : ∀ z ∈ K, ContDiffAt ℝ 1 f z) (hg : ∀ z ∈ K, ContDiffAt ℝ 1 g z)
    (e : EqOn f g K) (i : Fin 4) : EqOn (pd i f) (pd i g) K :=
  fun _ h => DFunLike.congr_fun ((u _ h).eq
    ((hf _ h).differentiableAt (by decide)).hasFDerivAt.hasFDerivWithinAt
    (((hg _ h).differentiableAt (by decide)).hasFDerivAt.hasFDerivWithinAt.congr e (e h))) _

theorem same_j2 (u : UniqueDiffOn ℝ K)
    (hf : ∀ z ∈ K, ContDiffAt ℝ 2 f z) (hg : ∀ z ∈ K, ContDiffAt ℝ 2 g z)
    (e : EqOn f g K) : EqOn (WJ.j2 f) (WJ.j2 g) K :=
  have h := same_pd u (fun _ h => (hf _ h).of_le (by decide))
    (fun _ h => (hg _ h).of_le (by decide)) e
  fun _ hx => Prod.ext (Prod.ext (e hx) (funext fun i => h i hx)) (funext fun i =>
    funext fun j => same_pd u (fun _ h => (hf _ h).pd j (by decide))
      (fun _ h => (hg _ h).pd j (by decide)) (h j) i hx)

theorem ct_slice {w : Ground E} {k}
    (hu : w.Class k univ) (t) : Continuous (w t) := by
  have c : Continuous w.uncurry :=
    continuous_iff_continuousAt.mpr fun _ => (hu.at trivial).continuousAt
  rw [show w t = w.uncurry ∘ tx t from funext fun _ => (uncurry_tx ..).symm]
  exact c.comp ((txCLE 3).continuous.comp (continuous_const.prodMk continuous_id))

end

variable {γ : ℕ} {x : Cell} {w : U}

theorem Equipped.safe_j2 [ClipAPI] (h : Equipped γ x)
    (hw : w.Class 2 univ) (hw' : ∀ t, x.shop.Safe t (w t)) :
    ∀ t, x.shop.Safe t (w.j2 t) := by
  have e : EqOn w.uncurry (0 : U).uncurry (Shop.region x.shop.inner) :=
    fun z hz => EqOn.closure (fun _ hy => hw' (z 0) _ hy) (ct_slice hw _) continuous_const hz
  have u : UniqueDiffOn ℝ (Shop.region x.shop.inner) := fun z hz =>
    step_uniqueDiff (optic_sliced ..) hz (h.inner.step z hz trivial)
  have e' := same_j2 u (fun _ _ => hw.at trivial) (fun _ _ => contDiffAt_const) e
  intro t y hy
  have z : (0 : U).j2 = 0 := by simpa using j2_smul 0 (0 : U)
  change w.j2 t y = (0 : Ground _) t y
  rw [← z]
  exact e' (show tx t y ∈ Shop.region x.shop.inner by simpa [Shop.region] using subset_closure hy)

theorem Equipped.safe_dt [ClipAPI] (h : Equipped γ x)
    (hw : w.Class 2 univ) (hw' : ∀ t, x.shop.Safe t (w t)) :
    ∀ t, x.shop.Safe t (w.dt t) := by
  intro t y hy
  change w.derivSlice 0 t y = _
  rw [← (hw.of_le (by decide)).grad trivial]
  exact congrArg (fun p : Jet2 G => p.1.2 0) (h.safe_j2 hw hw' t y hy)

theorem Equipped.inner_offset (h : Equipped γ x)
    (hw : w.Class 2 univ) (fit : x.shop.FitsOn univ w) :
    Shop.Past (optic γ (x.u+w)) univ x.shop.inner where
  isClosed := h.inner.isClosed
  step z hz ht := by
    have e : w (z 0) (sp z) = 0 :=
      EqOn.closure (fun _ hy => (fit _ ht).1.2 _ hy) (ct_slice hw _) continuous_const hz
    exact (h.inner.step z hz ht).congr (by simp only [optic, uncurry, Pi.add_apply, e, add_zero])

/-! ## Solution class helpers -/

variable [RegAPI]
  {k n : ℕ} {s : ℝ} {c : Shop}

theorem tri_wave (h : (Tri s k univ).mem w) (hk : 1 ≤ k)
    (hc : w.Class 1 univ) : (Wave s univ).mem w :=
  h.imp fun _ h => Wave_iff.mpr ⟨hc, Tri_ws_zero h, Tri_ws_zero (Tri_dt (j := 0)
    (Tri_of_le h le_rfl hk) hc Span.univ)⟩

theorem iso_tri (h : (Iso k univ).mem w) (hp : w.Per univ) (hn : n+1 ≤ k) :
    (Tri n n univ).mem w :=
  let ⟨_, _, t⟩ := Iso_tri (E := G) n
  let ⟨_, h⟩ := h
  ⟨_, t (Iso_of_le h hn) hp⟩

theorem iso_wave (h : (Iso k univ).mem w) (hp : w.Per univ)
    (hn : n+1 ≤ k) (hn' : 1 ≤ n) :
    (Wave n univ).mem w :=
  tri_wave (iso_tri h hp hn) hn'
    (Iso_class (Iso_of_le h.choose_spec (by omega)) isOpen_univ)

theorem canon_dt (hc : c.Good) (hw : (Wave 6 univ).mem w)
    (he : ∀ t, c.Canon (w t)) (t) : c.Canon (w.dt t) := by
  obtain ⟨_, hw⟩ := hw
  obtain ⟨cd, h, d⟩ := Wave_iff.mp hw
  exact dt_extendPhys hc.out Span.univ cd
    (fun _ ht => ⟨_, WS_apply (WS_of_le h (by norm_num) le_rfl) ht⟩)
    (fun _ _ => he _) (mem_univ t) ⟨_, WS_apply (WS_of_le d (by norm_num) le_rfl) trivial⟩
    (fun _ _ => rfl)

theorem Equipped.fits [ClipAPI] (h : Equipped γ x) (hw : (Iso k univ).mem w)
    (hp : w.Per univ) (hk : 7 ≤ k)
    (hw' : ∀ t, x.shop.Safe t (w t)) (he : ∀ t, x.shop.Canon (w t)) :
    x.shop.FitsOn univ w := by
  have g := iso_wave hw hp (n := 6) hk (by decide)
  norm_num at g
  exact fun t _ => ⟨⟨he t, hw' t⟩, canon_dt h.good g he t,
    h.safe_dt (Iso_class (Iso_of_le hw.choose_spec (by omega)) isOpen_univ) hw' t⟩

end Reactor
end

/-!
# Carrying estimates through boxes

Here we use absolute NSA (ordinary constants, bounded dimension).

Our preferred way to prove statements of continuity or Lipschitz continuity
is to reuse box estimates with a 1-dimensional box of infinitesimal length.
If two inputs are infinitely close in some gauge, they give such a box with
finite box bound, whenever the length is chosen large enough among infinitesimals.
We can do the same for inputs known to be Lipschitz at a scale: replace
"large enough" with "whenever the length is at least that scale".

The box language lets us carry closeness simultaneously through many
constructions. For instance, after we have chamber data with box bounds in
some strong class (`Cargo`, say), we can compute wave operators etc. with
the desired continuity without explicitly calculating error terms.
-/

section
namespace Reactor
open SmoothBranching SmoothBranching.Ha

open Set Filter Branching.Ultra SmoothBranching.Ultra Branching.Micro SmoothBranching.Micro Branching.Ground SmoothBranching.Ground
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open scoped FastGround

/-- Edge scale. -/
structure Edge where
  size : Hy ℝ
  pos [UIdx] : 0 < size
  le_one [UIdx] : size ≤ 1
  lim : Near (𝓝 0) size

theorem inf_small {r : Hy ℝ} : r ≺₀[Budget.base] 1 ↔ Near (𝓝 0) r :=
  Budget.little_base.trans (little_iff_isLittleO.trans (Asymptotics.isLittleO_one_iff ℝ))

namespace Edge

instance : Preorder Edge where
  le a b := Ev (a.size ≤ b.size)
  le_refl _ := .of_forall (le_refl _)
  le_trans _ _ _ h k := filter_all _i => le_trans ¡h ¡k

theorem total (a b : Edge) : a ≤ b ∨ b ≤ a :=
  ev_or.mp (.of_forall (le_total _ _))

instance : IsDirectedOrder Edge where
  directed a b := (a.total b).elim (fun h => ⟨_, h, le_rfl⟩) fun h => ⟨_, le_rfl, h⟩

theorem exists_edge {r : Hy ℝ} (hr : Near (𝓝 0) r) (hp : Ev (0 < r)) :
    ∃ a : Edge, Ev (r = a.size) := by
  let x : Hy ℝ := if 0 < r then min r 1 else 1
  have e : Ev (r = x) := by
    filter_upwards [hp, hr.tendsto.eventually (gt_mem_nhds zero_lt_one)] with _ h g
    rw [show x = _ from ite_eq_left h, min_eq_left (le_of_lt g)]
  exact ⟨⟨x, by intro; unfold x; split; exact lt_min ‹_› zero_lt_one; exact zero_lt_one,
    by intro; unfold x; split; exact min_le_right ..; exact le_rfl, hr.congr e⟩, e⟩

instance : Nonempty Edge := by
  obtain ⟨x, h⟩ := exists_near (𝓝[>] (0 : ℝ))
  obtain ⟨a, _⟩ := exists_edge (h.tendsto.mono_right nhdsWithin_le_nhds)
    (h.tendsto.eventually self_mem_nhdsWithin)
  exact ⟨a⟩

theorem tiny (a : Edge) : a.size ≺₀[Budget.base] 1 := inf_small.mpr a.lim

theorem dominates {r : Hy ℝ} (hr : Near (𝓝 0) r) :
    ∀ᶠ a : Edge in atTop, r ≲[Budget.base] a.size := by
  inhabit Edge
  have h := hr.tendsto.abs.add (default : Edge).lim.tendsto
  rw [abs_zero, zero_add] at h
  obtain ⟨a, h⟩ := exists_edge h
    (.of_forall (add_pos_of_nonneg_of_pos (abs_nonneg _) (default : Edge).pos))
  filter_upwards [eventually_ge_atTop a] with b hb
  exact Budget.bound_base.mpr (.of_abs_le
    (filter_all _i => ((le_add_of_nonneg_right (default : Edge).pos.le).trans
      (le_of_eq ¡h)).trans ((¡hb).trans (le_abs_self _))))

variable (a : Edge)

abbrev box [UIdx] : Box :=
  (Box.unit ∅).extend 0 a.size a.pos a.le_one

end Edge

variable {α : Type}

abbrev tip (x y : α) [CIdx] : α :=
  if 0 ∈ bits then y else x

abbrev left (x : Cu α) : α := vertex ∅ x
abbrev right (x : Cu α) : α := vertex {0} x

theorem edge_cases (a : Edge) [UIdx] (p : Cu Prop) :
    a.box.At p ↔ left p ∧ right p := by
  change OnCube {0} p ↔ _
  rw [onCube_iff]
  refine ⟨fun h => ⟨h _ (by simp), h _ (by simp)⟩, fun h s hs => ?_⟩
  rcases Finset.subset_singleton_iff.mp hs with rfl | rfl
  · exact h.1
  · exact h.2

namespace Edge

variable (a : Edge)

theorem all_iff {p : HC Prop} :
    Ev (a.box.At p) ↔ Ev (left p) ∧ Ev (right p) := by
  simp only [edge_cases, ev_and]

section

variable {E : Type} [AddCommGroup E] [Module ℝ E]
  {p : Gauge E} {x : HC E}

theorem iff (hp : p.Valid) :
    x ≲g[p.box a.box] 1 ↔ left x ≲g[p] 1 ∧ right x - left x ≲g[p] a.size := by
  rw [hp.evValid.box_extend_faces_iff (x := left x) (y := right x)
    (.of_forall (by simp)) _ _]
  simp only [one_mul]
  exact and_congr ⟨GBound.of_const_box, fun h => h.const_box hp.evValid _⟩
    ⟨GBound.of_const_box, fun h => h.const_box hp.evValid _⟩
  all_goals
    apply Ev.of_forall
    intro
    refine onCube_iff.mpr ?_
    intro s hs
    rw [show s = ∅ by simpa using hs]
    rfl

theorem diff (hp : p.Valid) (hx : x ≲g[p.box a.box] 1) :
    right x - left x ≺₀g[p] 1 :=
  ((a.iff hp).mp hx).2.trans_rel a.tiny

theorem build {δ : Hy ℝ} (hp : p.Valid)
    (ha : δ ≲[Budget.base] a.size)
    (hl : left x ≲g[p] 1) (hr : right x - left x ≲g[p] δ) :
    x ≲g[p.box a.box] 1 :=
  (a.iff hp).mpr ⟨hl, hr.trans ha⟩

theorem eventually (hp : p.Valid)
    (hl : left x ≲g[p] 1) (hr : right x - left x ≺₀g[p] 1) :
    ∀ᶠ a : Edge in atTop, x ≲g[p.box a.box] 1 := by
  obtain ⟨r, hr, ht⟩ := hr
  filter_upwards [dominates (inf_small.mp ht)] with a ha
  exact a.build hp ha hl (.of_ball hr)

theorem of_all {y : Hy E} (hp : p.Valid)
    (h : ∀ a : Edge, y ≲g[p] a.size) :
    Ev (p y 0) := by
  inhabit Edge
  suffices he : Ev (∀ r : ℝ, 0 < r → p y r) from he.mono fun g => hp.closed g
  refine ev_forall.mpr fun r => ev_imp.mpr fun hr => ?_
  let t : Edge := default
  obtain ⟨a, e⟩ := exists_edge (r := t.size * min r 1)
    (squeeze_zero' (g := @t.size)
      (filter_all _i => mul_nonneg t.pos.le (le_min (¡hr).le zero_le_one))
      (filter_all _i => mul_le_of_le_one_right t.pos.le (min_le_right ..)) t.lim.tendsto)
    (filter_all _i => mul_pos t.pos (lt_min ¡hr zero_lt_one))
  obtain ⟨c, hc, z⟩ := hp.evValid.bound_iff.mp (h a)
  have ht := t.lim.tendsto.const_mul c
  rw [mul_zero] at ht
  filter_upwards [z, hr, e, ht.eventually (gt_mem_nhds zero_lt_one)] with _ z hr e ht
  rw [abs_of_pos a.pos, ← e, ← mul_assoc] at z
  exact hp.mono z ((mul_le_of_le_one_left (le_min hr.le zero_le_one) ht.le).trans
    (min_le_left ..))

theorem transfer {δ : Hy ℝ} {y : Hy E} (hp : p.Valid) (tiny : Near (𝓝 0) δ)
    (h : ∀ a : Edge, δ ≲[Budget.base] a.size → y ≲g[p] a.size) :
    y ≲g[p] δ := by
  rcases (ev_or (p := δ = 0) (q := 0 < |δ|)).mp
    (.of_forall (by intro; simpa [abs_pos] using eq_or_ne δ 0)) with z|pos
  · have g (a) := h a (Budget.bound_base.mpr (.of_abs_le (by
      filter_upwards [z] with _ h
      rw [h, abs_zero]; exact abs_nonneg _)))
    exact ⟨0, of_all hp g, GRel.zero⟩
  have ht := tiny.tendsto.abs
  rw [abs_zero] at ht
  obtain ⟨a, e⟩ := exists_edge ht pos
  have v : Ev (|δ| = |a.size|) := filter_all _i => (¡e).trans (abs_of_pos a.pos).symm
  exact (h a (Budget.bound_base.mpr (.of_abs_le (v.mono fun h => h.le)))).trans
    (Budget.bound_base.mpr (.of_abs_le (v.mono fun h => h.ge)))

end
end Edge

/-! ## Boxes of fields -/

variable {B : Hy Box}

theorem Edge.dim (a : Edge) : Std 0 a.box.dim := Std.const 1

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev ramp (k : ℕ) : Gauge (Ground E) := Tri (k+12) k univ

/-- Convenient bounded regularity class for cubes of fields,
including bounded cube dimension. Underlying fields are on the
whole torus and time axis. The level `k` is the number of time
derivatives; the spatial Sobolev order is higher by 12. -/
structure Cargo (B : Hy Box) (k : ℕ) (u : HC (Ground E)) : Prop where
  dim : Std 0 B.dim
  tri : u ≲g[(ramp k).box B] 1

variable {u v : HC (Ground E)} {w : HC (Ground F)} {k j : ℕ}

namespace Cargo

theorem congr (h : Cargo B k u) (e : Ev (B.At (u = v))) :
    Cargo B k v :=
  ⟨h.dim, h.tri.box_congr e⟩

theorem down (h : Cargo B k u) (le : j ≤ k) : Cargo B j u :=
  ⟨h.dim, h.tri.box_tri_of_le (add_le_add_left (by exact_mod_cast le) _) le⟩

theorem sub (h : Cargo B k u) (g : Cargo B k v) : Cargo B k (u-v) :=
  ⟨h.dim, (Tri_evValid.box B).sub h.tri g.tri⟩

theorem add (h : Cargo B k u) (g : Cargo B k v) : Cargo B k (u+v) :=
  ⟨h.dim, (Tri_evValid.box B).add h.tri g.tri⟩

theorem per (h : Cargo B k u) : Ev (B.At (u.Per univ)) := by
  filter_upwards [h.tri.mem] with _ hv _ i
  exact let ⟨_, h⟩ := hv; Tri_per (Gauge.box_at h i)

theorem zero (h : Std 0 B.dim) : Cargo (E := E) B k (fun _ _ => 0) :=
  ⟨h, (Tri_evValid.box B).zero⟩

theorem prod (h : Cargo B k u) (g : Cargo B k w) :
    Cargo B k (fun t x => (u t x, w t x)) :=
  ⟨h.dim, h.tri.box_tri_prod g.tri⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [RegAPI]

theorem iso (h : Cargo B k u) : u ≲g[(Iso k univ).box B] 1 :=
  (h.tri.box_tri_of_le (add_le_add_right (by norm_num) _) le_rfl).box_tri_iso

theorem cd (h : Cargo B k u) (le : j+1 ≤ k) : Ev (B.At (u.Class j univ)) := by
  filter_upwards [(h.down le).iso.mem] with _ hv _ i
  exact let ⟨_, h⟩ := hv; Iso_class (Gauge.box_at h i) isOpen_univ

theorem of_iso (dim : Std 0 B.dim)
    (h : u ≲g[(Iso k univ).box B] 1)
    (per : Ev (B.At (u.Per univ))) (le : j+13 ≤ k) :
    Cargo B j u :=
  ⟨dim, ((h.box_iso_of_le le).box_iso_tri per).box_tri_of_le
    (le_of_eq (by push_cast; rfl)) (Nat.le_add_right ..)⟩

theorem fixed (dim : Std 0 B.dim) {u : Ground E}
    (h : (Iso k univ).mem u) (per : u.Per univ) (le : j+13 ≤ k) :
    Cargo B j u :=
  of_iso dim ((Iso_valid.bound_const h).const_box Iso_evValid _)
    (filter_all _i => fun _ _ => per) le

omit [FiniteDimensional ℝ E] [RegAPI] in
theorem lower (h : Cargo B (k+1) u) : Cargo B k u := h.down (Nat.le_succ _)

theorem j1 (h : Cargo B (k+1) u) (hk : 1 ≤ k) : Cargo B k u.j1 :=
  ⟨h.dim, (h.tri.box_tri_j1 (h.cd (by omega)) (ev_const.mpr Span.univ)).box_tri_of_le
    (by push_cast; linarith) le_rfl⟩

theorem j2 (h : Cargo B (k+2) u) (hk : 1 ≤ k) : Cargo B k u.j2 :=
  ⟨h.dim, (h.tri.box_tri_j2 (h.cd (by omega)) (ev_const.mpr Span.univ)).box_tri_of_le
    (by push_cast; linarith) le_rfl⟩

omit [RegAPI] in
theorem cut [ParaPhysAPI] (h : Cargo B k u) (st : Stencil 3) {O} (ho : IsOpen O) :
    Cargo B k (fun t => st.extendPhys O (u t)) :=
  ⟨h.dim, h.tri.box_tri_extendPhys st (by linarith) (ev_const.mpr ho)⟩

theorem compact (h : Cargo B k u) :
    ∃ K, IsCompact K ∧ Ev (B.At (∀ t x, u t x ∈ K)) := by
  obtain ⟨r, _, hu⟩ := (Iso_evValid.box _).bound_iff.mp h.iso
  simp only [abs_one, mul_one] at hu
  exact ⟨_, isCompact_closedBall (0 : E) r, filter_all _i => fun _ i t x =>
    Metric.mem_closedBall.mpr ((dist_zero_right _).trans_le
      (Iso_eval (Gauge.box_at ¡hu i) (mem_univ t) x))⟩

omit [RegAPI] in
theorem compose [MoserAPI] (h : Cargo B k u) {f : E → F}
    {K} (cp : IsCompact K) (ok : Ev (B.At (∀ t x, u t x ∈ K)))
    (cd : ∀ z ∈ K, ContDiffAt ℝ ∞ f z) :
    Cargo B k (fun t x => f (u t x)) := by
  obtain ⟨d, hd⟩ := std_zero_iff.mp h.dim
  refine ⟨h.dim, GBound.box_tri_of_ws fun i hi => ?_⟩
  have : (i : ℝ) ≤ k := by exact_mod_cast hi
  exact (h.tri.box_tri_ws le_rfl hi).box_ws_comp (by linarith)
    (hd.mono fun e => e.le) cp (filter_all _i => fun _ a t _ => (¡ok) a t)
    (fun z hz => (cd z hz).of_le (WithTop.coe_le_coe.mpr le_top))

theorem smooth [MoserAPI] (h : Cargo B k u) {f : E → F}
    (cd : ContDiff ℝ ∞ f) : Cargo B k (fun t x => f (u t x)) :=
  let ⟨_, cp, ok⟩ := h.compact
  h.compose cp ok fun _ _ => cd.contDiffAt

end Cargo

end Reactor
end

/-!
# Box regularity for solutions

Here perturbation data and forcing have many-term bounds involving mixed
differences, and chamber itself stays fixed; we know corrections individually
small. They too obey mixed difference estimates, with regularity loss per
axis. We use the absolute nonlinear stability, not estimating derivatives
of a solution operator.

Indeed, we can restrict to all subfaces, freeing axes and fixing remaining
bits to zero. If we have the desired bound below the top face, fill in for
the final vertex a guess giving vanishing top mixed difference. This is
a good box. Taking the residual again gives a good box (regularity cost);
on chamber its values are zero except possibly at our guess. Thus that
residual is as small as we wanted, on the chamber. Applying stability
with the guessed vertex as new background gives that the error from the
actual vertex is as small as we wanted.
-/

section
namespace Reactor
open SmoothBranching SmoothBranching.Ha

open Set Branching.Ground SmoothBranching.Ground Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg
open EAlg.Reduced (Param)
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "U" => Ground G

open Filter Branching.Ultra SmoothBranching.Ultra Branching.Micro SmoothBranching.Micro
open scoped FastGround

variable {γ k : ℕ} {P : ℝ} {h : Cell} {B : Hy Box}

/-! ## Filling lemmas -/

theorem base_local : Local 0 Budget.base.ok :=
  local_zero_iff.mpr fun _ _ e => Budget.base.down (e.mono fun h => (congrArg abs h).ge)

section

variable {E : Type} [AddCommGroup E] [Module ℝ E] {p : Gauge E}

theorem cdif_mem (V : Submodule ℝ E) {s : Finset ℕ} {x : Cu E}
    (h : OnCube s (x ∈ V)) : cdif s x ∈ V :=
  V.sum_mem fun t ht =>
    V.smul_of_tower_mem _ (onCube_iff.mp h t (Finset.mem_powerset.mp ht))

theorem cfill_mem (V : Submodule ℝ E) {s : Finset ℕ} {x : Cu E}
    (h : OnCube s (x ∈ V)) : OnCube s (cfill s x ∈ V) := by
  rw [onCube_iff]
  intro t ht
  change vertex t (cfill s x) ∈ V
  rcases lt_or_eq_of_le ht with l | rfl
  · rw [← (exceptTop_cfill _ _).vertex_eq l]
    exact onCube_iff.mp h t ht
  · rw [vertex_cfill]
    exact V.sub_mem (onCube_iff.mp h _ le_rfl) (cdif_mem V h)

variable {x : HC E}

theorem cdif_to_coeff (hp : p.Valid)
    (h : cdif B.axes x ≲g[p] B.step B.axes) :
    B.coeff B.axes x ≲g[p] 1 := by
  have z := hp.evValid.smul (.refl (B.step B.axes)⁻¹) h
  simpa only [Box.coeff, inv_mul_cancel₀ (Box.step_pos _ _).ne'] using z

theorem box_cfill (hp : p.Valid) (hd : Std 0 B.dim)
    (h : ∀ s : Hy (Finset ℕ), Ev (s ⊂ B.axes) → B.coeff s x ≲g[p] 1) :
    cfill B.axes x ≲g[p.box B] 1 := by
  refine hp.evValid.box_of_coeff (base_local.powClosed hd) fun s hs => ?_
  rcases ev_or.mp (hs.mono fun h => lt_or_eq_of_le h) with l|e
  · refine (h _ l).congr ?_
    filter_upwards [l] with _ l
    rw [Box.coeff, Box.coeff, cdif_congr ((exceptTop_cfill _ _).subset l)]
  · refine hp.evValid.zero.congr ?_
    filter_upwards [e] with _ e
    rw [e, Box.coeff, cdif_cfill, smul_zero]

end

def spatial : Submodule ℝ U where
  carrier := {u | u.Per univ}
  add_mem' p q _ ht := (p _ ht).add (q _ ht)
  smul_mem' r _ p t ht x k := congrArg (r • ·) (p t ht x k)
  zero_mem' _ _ := TPer.zero

def fittingPer (c : Shop) : Submodule ℝ U := fitting c ⊓ spatial

def error (γ : ℕ) (x : Cell) (f w : U) : U :=
  f - ((clip γ).eval x.scene (x.u + w) - (clip γ).eval x.scene x.u)

theorem Corr.zero {x : Cell} {f w : U} (h : Corr γ x f w) (t) {y} (hy : y ∈ x.shop.out) :
    error γ x f w t y = 0 :=
  sub_eq_zero.mpr (h.solves t hy).symm

theorem Corr.error {x : Cell} {f w z : U} (h : Corr γ x f w)
    (hz : w - z ∈ fittingPer x.shop) :
    Corr γ (offset x z) (Reactor.error γ x f z) (w - z) where
  fits := hz.1.2
  per := hz.2
  solves := by
    intro t y hy
    simp only [show x.u + z + (w-z) = x.u + w by abel, Reactor.error,
      Pi.sub_apply]
    rw [← h.solves t hy]
    exact (sub_sub_sub_cancel_right ..).symm

/-- The key algebra at a single face. -/
theorem residual {c : Shop} {x : Cu Cell} {f w : Cu U} {s : Finset ℕ}
    (hc : OnCube s (x.shop = c)) (hw : OnCube s (Corr γ x f w))
    (hp : OnCube s (w ∈ fittingPer c)) :
    Corr γ (offset (vertex s x) (vertex s (cfill s w)))
      (cdif s (error γ x f (cfill s w))) (cdif s w) := by
  let z : Cu U := cfill s w
  have eq : vertex s w - vertex s z = cdif s w := by rw [vertex_cfill, sub_sub_cancel]
  have same : (vertex s x).shop = c := onCube_iff.mp hc s le_rfl
  have ht : Corr γ (vertex s x) (vertex s f) (vertex s w) :=
    onCube_iff.mp hw s le_rfl
  have e := ht.error (z := vertex s z) (by rw [eq, same]; exact cdif_mem _ hp)
  rw [eq] at e
  refine { e with solves := fun t y hy => (e.solves t hy).trans ?_ }
  have hy' : y ∈ c.out := same ▸ hy
  rw [cdif_apply, cdif_apply]
  refine ((exceptTop_cfill s w).cdif_residual
    (f := fun v => error γ x f v t y) ?_).symm
  exact fun _ i => (hw i).zero _ (by rw [hc i]; exact hy')

/-- Estimate assuming an input-output bound for `error` on this face.
If proper initial faces were already estimated, the desired bound for
the full mixed difference follows. -/
theorem face_cdif [API] [RegAPI] {x : HC Cell} {f w : HC U} {m : ℕ}
    (hd : Std 0 B.dim)
    (work : Working γ P h (m+100))
    (calm : Calm P h (m+100) (vertex B.axes x))
    (tiny : ∀ s : Hy (Finset ℕ), Ev (s ⊆ B.axes) →
      vertex s w ≺₀g[Iso (m+100) univ] 1)
    (same : Ev (B.At (x.shop = h.shop)))
    (corr : Ev (B.At (Corr γ x f w)))
    (fits : Ev (B.At (w ∈ fittingPer h.shop)))
    (bound : ∀ v : HC U, Cargo B (m+180) v → Cargo B (m+100) (error γ x f v))
    (ih : ∀ s : Hy (Finset ℕ), Ev (s ⊂ B.axes) →
      B.coeff s w ≲g[Iso (m+200) univ] 1) :
    cdif B.axes w ≲g[Iso m univ] B.step B.axes := by
  let v : HC U := cfill B.axes w
  have tv : Ev (B.At (v ∈ fittingPer h.shop)) :=
    fits.mono fun g => cfill_mem _ g
  have g := bound v (.of_iso hd (box_cfill Iso_valid hd ih)
    (tv.mono fun p _ i => (p i).2) (by omega))
  have res := g.iso.cdif Iso_evValid (s := B.axes) (.of_forall (by intro; exact fun _ i => i))
  simp only [one_mul] at res
  have tw : cdif B.axes w ≺₀g[Iso (m+100) univ] 1 :=
    (Iso_evValid.addDisk base_local _).cdif hd tiny
  have cv := calm.offset_input (v := vertex B.axes v)
    (tv.mono fun a => (onCube_iff.mp a _ le_rfl).2)
    ((Iso_evValid.sub (tiny B.axes (.of_forall (by intro; exact fun _ i => i))) tw).congr
      (.of_forall (vertex_cfill ..).symm))
  have fp : Ev ((cdif B.axes (error γ x f v)).Per univ) :=
    g.per.mono fun a => cdif_mem spatial a
  exact (API.control work cv
    (filter_all _i => residual ¡same ¡corr ¡fits) tw fp res).iso_of_le (by omega)

theorem at_iff {p : HC Prop} :
    Ev (B.At p) ↔ ∀ s : Hy (Finset ℕ), Ev (s ⊆ B.axes) → Ev (vertex s p) := by
  simp only [Box.At, onCube_iff]
  exact ev_forall.trans (forall_congr' fun _ => ev_imp)

theorem box_control [API] [RegAPI]
    {x : HC Cell} {f w : HC U} {m d : ℕ}
    (lo : 600000 ≤ m)
    (le : m + 200*(d+1) ≤ k)
    (hd : Ev (B.dim ≤ d))
    (work : ∀ i, m ≤ i → i ≤ k → Working γ P h i)
    (same : Ev (B.At (x.shop = h.shop)))
    (calm : ∀ s : Hy (Finset ℕ), Ev (s ⊆ B.axes) → Calm P h k (vertex s x))
    (corr : Ev (B.At (Corr γ x f w)))
    (tiny : ∀ s : Hy (Finset ℕ), Ev (s ⊆ B.axes) →
      vertex s w ≺₀g[Iso k univ] 1)
    (bound : ∀ s : Hy (Finset ℕ), Ev (s ⊆ B.axes) →
      ∀ i : ℕ, m ≤ i → i+80 ≤ k → ∀ v : HC U,
      Cargo (B.withAxes s) (i+80) v → Cargo (B.withAxes s) i (error γ x f v)) :
    w ≲g[(Iso m univ).box B] 1 := by
  have dim : Std 0 B.dim := (Std.const d).of_le hd
  have fits : Ev (B.At (w ∈ fittingPer h.shop)) := by
    refine at_iff.mpr fun s hs => ?_
    filter_upwards [at_iff.mp same _ hs, at_iff.mp corr _ hs, (tiny _ hs).mem] with _ sh c b
    change (vertex s x).shop = h.shop at sh
    rw [← sh]
    exact ⟨⟨iso_cd b (by omega), c.fits⟩, c.per⟩
  suffices ∀ n, ∀ s : Hy (Finset ℕ), Ev (s ⊆ B.axes) → Ev (s.card ≤ n) →
      ∀ i : ℕ, m ≤ i → i+200*(n+1) ≤ k → B.coeff s w ≲g[Iso i univ] 1 by
    refine Iso_evValid.box_of_coeff (base_local.powClosed dim) fun s hs =>
      this d s hs (filter_all _i => (Finset.card_le_card ¡hs).trans ¡hd) m le_rfl le
  intro n
  induction n using Nat.strong_induction_on with | h n ih =>
  intro s hs hn i hi hik
  have ds : Std 0 s.card := (Std.const n).of_le hn
  have k' : i+100 ≤ k := by omega
  refine cdif_to_coeff (B := B.withAxes s) Iso_valid (face_cdif ds
    (work (i+100) (by omega) k') (calm_le (calm s hs) k') ?_
    (filter_all _i => (¡same).subset ¡hs) (filter_all _i => (¡corr).subset ¡hs)
    (filter_all _i => (¡fits).subset ¡hs)
    (bound s hs (i+100) (by omega) (by omega)) ?_)
  · exact fun t ht => (tiny t (filter_all _i => (¡ht).trans ¡hs)).iso_of_le k'
  · intro t ht
    have hnt : Ev (t.card < n) :=
      filter_all _i => (Finset.card_lt_card ¡ht).trans_le ¡hn
    have : 0 < n := ev_const.mp (hnt.mono fun g => Nat.zero_lt_of_lt g)
    exact ih (n-1) (by omega) t (filter_all _i => (¡ht).1.trans ¡hs)
      (hnt.mono fun g => Nat.le_pred_of_lt g) (i+200) (by omega) (by omega)

end Reactor
end

/-!
# Circuit estimates on boxes

`Cargo` tracks boxes with joint finite-difference and spatial Sobolev
control. Given such control on the fields and enough regularity on
the wires, we get it on the residual and the secant machine coefficients.
In particular, we only need one extra derivative of the displacement
for that machine. Used even in single-solution statements via an edge
from a reference.
-/

section
namespace Reactor
open SmoothBranching SmoothBranching.Ha

open Set Branching.Ground SmoothBranching.Ground Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg
open EAlg.Reduced (Param)
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "U" => Ground G
set_option synthInstance.maxSize 1024

open Branching.Ultra SmoothBranching.Ultra Branching.Micro SmoothBranching.Micro
open scoped FastGround

abbrev Rig := Wiring.Mix Budget.base

variable {B : Hy Box} {k j : ℕ} {base : Hy Setup} {s : HC Scene} {u : HC U}

namespace Cargo

theorem touch [RegAPI] [Wiring.API] (h : Cargo B k u) (hk : 2 ≤ k) :
    Wiring.Touch .base B {z | z 0 ∈ univ} u 1 :=
  Wiring.touch_of_iso ((h.down (by omega : 1 ≤ k)).iso) (h.cd hk) (ev_const.mpr .univ)

end Cargo

namespace Rig

theorem base_per (h : Rig B k base s) :
    Ev (B.At (s.envBase.Per univ)) :=
  h.shape.mono fun g _ i t _ => (g i).smooth.envBase.per t

theorem env_per (h : Rig B k base s) (d : Doctrine) (u : HC U) :
    Ev (B.At ((d.env s u).Per univ)) :=
  h.shape.mono fun g _ i t _ => ((g i).env d u).per t

variable [Wiring.API] [RegAPI]

theorem base_env (h : Rig B k base s) (le : j+13 ≤ k) :
    Cargo B j s.envBase :=
  Cargo.of_iso h.dim h.bounds.envBase h.base_per le

variable [ClipAPI]

omit [RegAPI] in
theorem ready (h : Rig B k base s) (γ : ℕ)
    (hu : Wiring.Touch .base B {z | z 0 ∈ univ} u 1) :
    Wiring.CReady (clip γ) B univ s {z | z 0 ∈ univ} u :=
  .of_smooth (ClipAPI.C_cd γ) .full h.envBase_safe hu.j1.safeValues

omit [RegAPI] in
theorem env_box (h : Rig B k base s) (γ : ℕ)
    (hu : Wiring.Touch .base B {z | z 0 ∈ univ} u 1) :
    (clip γ).env s u ≲g[(Iso k univ).box B] 1 :=
  Wiring.Mix.env h (h.ready γ hu) hu (.of_forall .univ)

theorem env (h : Rig B k base s) (γ : ℕ)
    (hu : Cargo B 2 u) (le : j+13 ≤ k) :
    Cargo B j ((clip γ).env s u) :=
  Cargo.of_iso h.dim (h.env_box γ (hu.touch le_rfl)) (h.env_per ..) le

theorem state (h : Rig B k base s) (γ : ℕ)
    (hu : Cargo B (j+2) u) (le : j+13 ≤ k) (hj : 1 ≤ j) :
    Cargo B j ((clip γ).state s u) :=
  (h.env γ (hu.down (by omega)) le).prod (hu.j2 hj)

theorem eval [MoserAPI] (h : Rig B k base s) (γ : ℕ)
    (hu : Cargo B (j+2) u) (le : j+13 ≤ k) (hj : 1 ≤ j) :
    Cargo B j ((clip γ).eval s u) :=
  (h.state γ hu le hj).smooth (ClipAPI.resid_cd γ)

theorem frames {x : HC Cell} {v : HC U} (h : Rig B k base x.scene) (γ : ℕ)
    (hu : Cargo B (j+2) x.u) (hv : Cargo B (j+1) v) (le : j+13 ≤ k) (hj : 1 ≤ j) :
    Cargo B j (frame γ x v) :=
  let hy := hu.lower.add hv
  (h.base_env le).prod ((h.state γ hu le hj).prod
    ((h.env γ (hy.down (by omega)) le).prod (hy.j1 hj)))

omit [RegAPI] [ClipAPI] in
theorem sender (h : Rig B k base s) {d : HC Duty}
    (hr : Cargo B j d.recv) (le : j+13 ≤ k) (a : Hy ℕ) :
    Cargo B j ((d.delay s).sender a) := by
  refine ⟨h.dim, GBound.box_tri_of_ws fun i hi => h.bounds.sender_ws d
    (hr.tri.box_tri_ws le_rfl hi) ?_ ?_ a⟩
  · linarith only [show (i : ℝ) ≤ j by exact_mod_cast hi]
  · linarith only [show (j : ℝ)+13 ≤ k by exact_mod_cast le]

end Rig

/-- Secant circuit control. -/
structure WireBox (B : Hy Box) (j γ : ℕ) (x : HC Cell) (v : HC U) : Prop where
  lc : Cargo B j (sec γ x v).lc
  feed : Cargo B j (duty γ x v).feed
  recv : Cargo B j (duty γ x v).recv
  sender (a : Hy ℕ) : Cargo B j ((sec γ x v).delay.sender a)

theorem Rig.wire [Wiring.API] [RegAPI] [ClipAPI] [MoserAPI]
    {x : HC Cell} {v : HC U} (h : Rig B k base x.scene) (γ : ℕ)
    (hu : Cargo B (j+2) x.u) (hv : Cargo B (j+1) v) (le : j+13 ≤ k) (hj : 1 ≤ j) :
    WireBox B j γ x v := by
  have f := h.frames γ hu hv le hj
  have r : Cargo B j (duty γ x v).recv := f.smooth (Frame.recv_cd γ)
  exact ⟨f.smooth (Frame.lc_cd γ), f.smooth (Frame.feed_cd γ), r, h.sender r le⟩

end Reactor
end

/-!
# Booting solutions in time

If the coefficients and actuators are regular, a sufficiently high
spatial wave bound also implies high regularity in time. Here the
norm uses Sobolev on space and finite differences in time.

See `ThermAPI` for qualitative statement.
-/

open SmoothBranching SmoothBranching.Ha

open Set Branching.Ultra SmoothBranching.Ultra Branching.Micro SmoothBranching.Micro Branching.Ground SmoothBranching.Ground
open scoped Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open scoped FastGround

namespace Reactor

variable {I : Type} [Fintype I]

/-- Coefficients for booting. -/
structure Warm (l : Hy (Machine I)) (c : Hy Shop) (s : ℝ) (j : ℕ) (T : Hy (Set ℝ)) :
    Prop where
  high : 30 ≤ s
  gap : j + 10 ≤ s
  span : Ev (Span T)
  st : ∃ st : Stencil 3, Ev (c.st = st)
  regular : ∃ r C : ℝ, Ev (l.Regular c r T C)
  actual : Ev (l.choice = .actual)
  k : Ev (l.k = 0)
  window : Ev (l.Window T)
  fixed : ∃ p : ℝ, Ev (l.delay.count ≠ 0 → l.delay.span = p)
  lc : l.lc ≲g[Tri (s-2) j T] 1
  sender : ∀ i : ℕ, Ev (i < l.delay.count) →
    l.delay.sender i ≲g[Tri (s-2) j T] 1

variable {l : Hy (Machine I)} {c : Hy Shop} {s : ℝ} {j : ℕ} {T T' : Hy (Set ℝ)}
    {f u : Hy (Ground (I → ℝ))} {δ : Hy ℝ}

theorem Warm.mono (h : Warm l c s j T) (hsub : Ev (T' ⊆ T))
    (hT : Ev (Span T')) (hw : Ev (l.Window T')) :
    Warm l c s j T' :=
  { h with
    span := hT
    regular := h.regular.imp fun _ => Exists.imp fun _ hr =>
      filter_all _i => (¡hr).mono ¡hsub
    window := hw
    lc := h.lc.tri_mono hsub
    sender := fun i hi => (h.sender i hi).tri_mono hsub }

/-- For time boot of either linear or nonlinear equations. -/
theorem kit [RegAPI] [ParaPhysAPI]
    (hj : j + 8 ≤ s)
    (hT : Ev (Span T))
    (hc : Ev c.Good)
    (hst : ∃ st : Stencil 3, Ev (c.st = st))
    (hu : u ≲g[Wave s T] δ)
    (hd : Ev (u.Class 2 T))
    (he : Ev (∀ t ∈ T, c.Canon (u t))) :
    Boot.Kit Budget.base.Bound (Box.unit ∅) s j T c.out δ u := by
  let D := Box.unit ∅
  have seed : Boot.Seed Budget.base.Bound D s j T δ u :=
    ⟨hj, hT, (filter_all _i => fun _ _ => ¡hd),
      (hu.map (.of_forall fun _ h => (Wave_iff.mp h).2.1)).const_box WS_evValid _,
      (hu.map (.of_forall fun _ h => (Wave_iff.mp h).2.2)).const_box WS_evValid _⟩
  obtain ⟨st, hst⟩ := hst
  exact seed.canon st (filter_all _i => (¡hst) ▸ (¡hc).out)
    (by filter_upwards [hst, he] with _ e h _ _ t ht
        rw [← e]; exact h t ht)

theorem small_nat {m : Hy ℕ} {n : ℕ} (h : Ev (m ≤ n)) : ∃ p : ℕ, Ev (m = p) := by
  induction n with
  | zero => exact ⟨0, h.mono Nat.eq_zero_of_le_zero⟩
  | succ n ih =>
    rcases ev_or.mp (h.mono Nat.lt_or_eq_of_le) with e | e
    · exact ih (e.mono Nat.le_of_lt_succ)
    · exact ⟨_, e⟩

/-- A helper: regularity of the feedback term. -/
theorem Warm.act [BoxAPI] (h : Warm l c s j T) (hu : u ≲g[Wave s T] δ) :
    l.delay.actL u ≲g[Tri (s-2) j T] δ := by
  obtain ⟨_, C, hr⟩ := h.regular
  have hn := hr.mono fun h => h.delay.count
  apply GBound.tri_of_ws
  intro a ha
  have g : ∀ i : Hy ℕ, Ev (i < l.delay.count) →
      l.delay.sender i ≲g[WS (s-2-a) a T] 1 := by
    intro i hi
    obtain ⟨p, e⟩ := small_nat (n := ⌈C⌉₊) (filter_all _j =>
      (¡hi).le.trans (Nat.cast_le.mp ((¡hn).trans (Nat.le_ceil C))))
    exact ((h.sender p (filter_all _j => (¡e) ▸ ¡hi)).tri_ws le_rfl ha).congr
      (e.mono fun e => congrArg _ e.symm)
  let B := Box.unit ∅
  have hu' : u ≲g[Wave 1 T] δ :=
    hu.map (.of_forall fun _ hu => Wave_of_le hu ((by norm_num : (1:ℝ) ≤ 30).trans h.high))
  refine (BoxAPI.delay (c := c) (B := B) (d := l.delay) ?_ ?_ ?_ h.span
    (ev_const.mpr le_rfl)
    (hu'.const_box (Ev.of_forall Wave_valid) _)).of_const_box
  · obtain ⟨p, hp⟩ := h.fixed
    refine ⟨l.delay.count, p, hp.mono (fun h _ _ => ⟨rfl, h⟩),
      (Budget.Bound.of_le (.of_forall (Nat.cast_nonneg _)) hn).trans (.const C),
      .const _, fun i hi => ?_⟩
    have sen : l.delay.sensor i ≲g[WS 0 0 T] 1 :=
      ⟨C, filter_all _j => (¡hr).delay.sensor _ ¡hi, .const _⟩
    exact ⟨sen.const_box WS_evValid _, ((g i hi).ws_of_le le_rfl (Nat.zero_le _)).const_box
      WS_evValid _⟩
  · intro i hi
    exact (g i (hi.mono fun h => h.vertex (Finset.empty_subset _))).const_box WS_evValid _
  · exact filter_all _j => fun _ _ => ⟨⟨_, _, (¡hr).delay⟩, ¡h.window⟩

variable [RegAPI] [ParaPhysAPI] [TorBoxAPI] [BoxAPI]

theorem Warm.boot (h : Warm l c s j T) (hv : Ev (l.Sol c s T f u))
    (hu : u ≲g[Wave s T] δ)
    (hf : f ≲g[Tri (s-2) j T] δ) :
    u ≲g[Tri s (j+2) T] δ := by
  obtain ⟨_, _, hr⟩ := h.regular
  have hk := kit (show j + 8 ≤ s by linarith only [h.gap]) h.span
    (hr.mono fun h => h.shop) h.st hu (hv.mono fun h => h.smooth)
    (hv.mono fun h _t ht => (h.fits _ ht).1.1)
  refine (hk.boot_actual (h.lc.const_box Tri_evValid _)
    (filter_all _i => fun _ _ _ ht x _ => ((¡hr).path.hyp _ ht).time x)
    (.const _) ?_).of_const_box
  refine (Boot.Charge.of_tri ((Tri_evValid.sub hf (Warm.act h hu)).const_box
    Tri_evValid _)).congr ?_
  filter_upwards [hv, h.actual, h.k] with _ h ha hk _ _ t ht x hx
  have e := h.eqn t ht hx
  rw [Machine.op_def, LinearMap.add_apply, Pi.add_apply, l.now_apply h.smooth ht, ha,
    hk, He.Damp.op_off, Pi.zero_apply, add_zero, Pi.add_apply] at e
  exact sub_eq_iff_eq_add.mpr e.symm

end Reactor

open Reactor

theorem makeTherm [RegAPI] [ParaPhysAPI] [TorBoxAPI] [BoxAPI] :
    ThermAPI where
  boot {I _ l c T r s j f u} hT hw hs hj hr ha hk hv hl hd hf := by
    obtain ⟨C, hr⟩ := hr
    have h : Warm l c s j T :=
      { high := hs
        gap := hj
        span := ev_const.mpr hT
        st := ⟨_, ev_const.mpr rfl⟩
        regular := ⟨_, _, ev_const.mpr hr⟩
        actual := ev_const.mpr ha
        k := ev_const.mpr hk
        window := ev_const.mpr hw
        fixed := ⟨_, ev_const.mpr fun _ => rfl⟩
        lc := Tri_valid.bound_const hl
        sender i hi := Tri_valid.bound_const (hd i (ev_const.mp hi)) }
    exact ev_const.mp (h.boot (ev_const.mpr hv) (Wave_valid.bound_const hv.wave)
      (Tri_valid.bound_const hf)).mem

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Ha.makeTherm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha
