module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Grid
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Charts
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CLSpec

@[expose] public section

noncomputable section
open Function Set Filter MeasureTheory
open scoped Topology ENNReal

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

namespace Grid

/-! ### Permutations in cell coordinates -/

variable {d : ℕ} (g : Grid d)

/-- Map into cell `j`, keeping the offset. -/
def place (j : g.Idx) (z : Pairs d ℝ) := g.center j + g.offset z

/-- Effect of the permutation `π`. -/
def move (π : Equiv.Perm g.Idx) (z : Pairs d ℝ) := g.place (π (g.index z)) z

variable {B : Type*}

def send (π : B → Equiv.Perm g.Idx) (x : B × Pairs d ℝ) : B × Pairs d ℝ :=
  (x.1, g.move (π x.1) x.2)

@[simp] theorem send_fst (π : B → _) (x) : (g.send π x).1 = x.1 := rfl

lemma place_eq_add {i z} (hz : z ∈ g.cell i) (j) :
    g.place j z = z + (g.center j - g.center i) := by
  rw [place, offset, g.index_eq_of_mem_cell hz, add_sub_left_comm]

variable (hg : g.Valid)
include hg

lemma place_mem {z} (hz : z ∈ g.box) (j) : g.place j z ∈ g.cell j :=
  (g.center_add_mem_cell j).mpr (g.offset_mem hg hz)

lemma index_move {z} (hz : z ∈ g.box) (π) : g.index (g.move π z) = π (g.index z) :=
  g.index_eq_of_mem_cell (g.place_mem hg hz _)

lemma offset_move {z} (hz : z ∈ g.box) (π) : g.offset (g.move π z) = g.offset z :=
  g.offset_center_add _ (g.offset_mem hg hz)

lemma move_mem {z} (hz : z ∈ g.box) (π) : g.move π z ∈ g.box :=
  g.cell_subset_box hg _ (g.place_mem hg hz _)

lemma move_symm {z} (hz : z ∈ g.box) (π : Equiv.Perm g.Idx) :
    g.move π.symm (g.move π z) = z := by
  rw [move, place, g.index_move hg hz, Equiv.symm_apply_apply, g.offset_move hg hz,
    center_index_add_offset]

lemma move_injOn (π) : InjOn (g.move π) g.box :=
  LeftInvOn.injOn fun _ hz => g.move_symm hg hz π

lemma send_symm (π : B → _) {x} (hx : x.2 ∈ g.box) :
    g.send (fun b => (π b).symm) (g.send π x) = x :=
  Prod.ext rfl (g.move_symm hg hx _)

lemma send_bijOn (π : B → _) (r : Set B) :
    BijOn (g.send π) (r ×ˢ g.box) (r ×ˢ g.box) := by
  refine ⟨fun x hx => ⟨hx.1, g.move_mem hg hx.2 _⟩,
    LeftInvOn.injOn fun x hx => g.send_symm hg π hx.2, fun x hx => ?_⟩
  exact ⟨g.send (fun b => (π b).symm) x, ⟨hx.1, g.move_mem hg hx.2 _⟩,
    g.send_symm hg (fun b => (π b).symm) hx.2⟩

omit hg in
private lemma move_image_piece (π) (s : Set _) (i) :
    g.move π '' (s ∩ g.cell i) =
      (· + -(g.center (π i) - g.center i)) ⁻¹' (s ∩ g.cell i) := by
  have eq z (hz : z ∈ g.cell i) : g.move π z = z + (g.center (π i) - g.center i) := by
    rw [move, g.index_eq_of_mem_cell hz, g.place_eq_add hz]
  ext y; rw [mem_preimage]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rwa [eq z hz.2, add_neg_cancel_right]
  · intro hy; exact ⟨_, hy, (eq _ hy.2).trans (neg_add_cancel_right ..)⟩

lemma volume_image_move (π) {s : Set _} (hs : MeasurableSet s) (h : s ⊆ g.box) :
    volume (g.move π '' s) = volume s := by
  have hm i := hs.inter (g.measurableSet_cell i)
  have hm' i : MeasurableSet (g.move π '' (s ∩ g.cell i)) := by
    rw [move_image_piece]; exact (hm i).preimage (measurable_id.add_const _)
  have hd : Pairwise (Disjoint on fun i => s ∩ g.cell i) :=
    fun _ _ ne => (g.pairwiseDisjoint_cell ne).mono inter_subset_right inter_subset_right
  have hd' : Pairwise (Disjoint on fun i => g.move π '' (s ∩ g.cell i)) := by
    refine fun i j ne => disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
    obtain rfl := g.move_injOn hg π (h hy.1) (h hx.1) e
    exact disjoint_left.mp (hd ne) hx hy
  have hs' : s = ⋃ i, s ∩ g.cell i := by
    rw [← inter_iUnion, ← g.box_eq_iUnion hg, inter_eq_self_of_subset_left h]
  rw [hs', image_iUnion, measure_iUnion hd hm, measure_iUnion hd' hm']
  exact tsum_congr fun i => by rw [move_image_piece, measure_preimage_add_right]

/-- A permutation preserves the product of any base measure with pair volume. -/
lemma send_carries [MeasurableSpace B] [StandardBorelSpace B] (μ : Measure B)
    {r : Set B} (hr : MeasurableSet r) {π : B → Equiv.Perm g.Idx}
    (hπ : ∀ i, Measurable (fun b : r => π b i)) :
    Carries (μ.prod volume) (μ.prod volume) (g.send π) (r ×ˢ g.box) := by
  let s := r ×ˢ g.box
  have hs : MeasurableSet s := hr.prod g.measurableSet_box
  have em : MeasurableEmbedding (s.domRestrict (g.send π)) := by
    have := hs.standardBorel
    refine Measurable.measurableEmbedding ?_ (g.send_bijOn hg π r).injOn.injective
    have p : Measurable (fun x : g.Idx × r => π x.2 x.1) := measurable_from_prod_countable_right hπ
    have a : Measurable (fun x : s => (⟨x.val.1, x.prop.1⟩ : r)) :=
      measurable_subtype_coe.fst.subtype_mk
    have b := (measurable_subtype_coe (p := s)).snd
    have q : Measurable (fun x : s => π x.val.1 (g.index x.val.2)) :=
      p.comp ((g.measurable_index.comp b).prodMk a)
    exact measurable_subtype_coe.fst.prodMk
      ((g.measurable_center.comp q).add (g.measurable_offset.comp b))
  refine ⟨hs, em, ?_⟩
  intro t hts ht
  have hi : MeasurableSet (g.send π '' t) := by
    have he : g.send π '' t = s.domRestrict (g.send π) '' (Subtype.val ⁻¹' t) :=
      Subset.antisymm (by
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨⟨x, hts hx⟩, hx, rfl⟩) (by
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨x, hx, rfl⟩)
    rw [he]
    exact em.measurableSet_image' (ht.preimage measurable_subtype_coe)
  rw [Measure.prod_apply hi, Measure.prod_apply ht]
  refine lintegral_congr fun b => ?_
  have fiber : Prod.mk b ⁻¹' (g.send π '' t) = g.move (π b) '' (Prod.mk b ⁻¹' t) := by
    ext z; rw [mem_preimage]
    constructor
    · rintro ⟨⟨b', z'⟩, hx, h⟩
      obtain rfl : b' = b := congrArg Prod.fst h
      exact ⟨_, hx, congrArg Prod.snd h⟩
    · rintro ⟨z', hx, rfl⟩
      exact ⟨⟨b, z'⟩, hx, rfl⟩
  rw [fiber]
  exact g.volume_image_move hg _ (ht.preimage (measurable_const.prodMk measurable_id))
    fun _ hz => (hts hz).2

/-- The ideal permutation prescribed by a circuit, reading the bus. -/
def ideal (c : Rev.Circuit) (bus : B → ℕ) :=
  g.send (fun b => g.perm c (bus b))

lemma ideal_carries [MeasurableSpace B] [StandardBorelSpace B] (μ : Measure B)
    {r : Set B} (hr : MeasurableSet r) (c : Rev.Circuit) {bus : B → ℕ}
    (hb : Measurable (r.domRestrict bus)) :
    Carries (μ.prod volume) (μ.prod volume) (g.ideal c bus) (r ×ˢ g.box) :=
  g.send_carries hg μ hr (fun i => (measurable_of_countable (fun m => g.perm c m i)).comp hb)

end Grid

/-! ### Maps between the two coordinate conventions -/

structure Processor (D : Dim) where
  /-- Base flow for the action unit; used for small shifts only. Arguments: energy, time, base. -/
  shift : ℝ → ℝ → D.Base → D.Base
  /-- The passage in ordinary coordinates. -/
  passage : ℝ → D.Box → D.Box
  /-- Its success set in cell coordinates. -/
  success : ℝ → Set D.Box

namespace Processor

variable {D : Dim} (p : Processor D)

/-- Symplectic lift of translation by `v`. -/
def lift (e : ℝ) (v : D.Z) (x : D.Box) : D.Box :=
  (p.shift e (pairsForm D.d v x.2 / 2) x.1, v + x.2)

variable (g : Grid D.d) (e : ℝ)

/-- From cell coordinates to ordinary coordinates. -/
def ordinary (x : D.Box) : D.Box :=
  ((p.lift e (g.center (g.index x.2)) (x.1, g.offset x.2)).1, x.2)

def cell (x : D.Box) : D.Box :=
  ((p.lift e (-g.center (g.index x.2)) x).1, x.2)

@[simp] lemma ordinary_snd (x) : (p.ordinary g e x).2 = x.2 := rfl

@[simp] lemma cell_snd (x) : (p.cell g e x).2 = x.2 := rfl

lemma ordinary_center_add (b i) {ξ} (hξ : ξ ∈ g.offsets) :
    p.ordinary g e (b, g.center i + ξ) = p.lift e (g.center i) (b, ξ) := by
  unfold ordinary
  rw [g.index_center_add i hξ, g.offset_center_add i hξ]
  rfl

/-- A passage expressed in cell coordinates. -/
def actionOf (f : ℝ → D.Box → D.Box) (e : ℝ) : D.Box → D.Box :=
  p.cell g e ∘ f e ∘ p.ordinary g e

abbrev action := p.actionOf g p.passage

/-- The success set expressed in ordinary coordinates. -/
def domain : Set D.Box :=
  p.ordinary g e '' p.success e

end Processor

/-! ### Processor specification

The following is fiberwise in energy (in encounter units); admissible ordinary
inputs are all pairs of a base in `region e` and virtual coordinates in `grid.box`.
We include buffers so that at a given *cell* base we can work on the whole
grid. No measurability assumption on `region` is needed.

All analytic/symplectic properties of maps are at fixed energy. Measure preservation
(`Carries`) includes Borel and injectivity requirements.
-/

namespace Digital

/-- Data of one processor problem. In the encounter theorem,
`S`, `ω`, `flux` are the action unit, virtual symplectic form
and virtual section measure (per angular volume element if `some j`, unconditioned
if `none`). `passes e x y` requires a physical passage between the two
section points, with duration and size controls. -/
structure Goal (D : Dim) where
  grid : Grid D.d
  circuit : Rev.Circuit
  bus : ℝ → D.Base → ℕ
  region : ℝ → Set D.Base
  lam : ℝ
  tolerance : ℝ
  loss : ℝ
  S : ℝ → D.Base → ℝ
  ω : ℝ → D.Box → Symp.Bil D.Box
  flux : ℝ → Option (Biv D.d) → Measure D.Box
  budget : ℝ
  leg : ℝ → ℝ → Checkpoint → D.Box → Checkpoint → D.Box → Prop

namespace Goal

variable {D : Dim} (q : Goal D) (e : ℝ)

def passes (x y : D.Box) : Prop :=
  q.leg e q.budget (.hatch false) x (.hatch true) y

def core : Set D.Base :=
  Metric.thickening (q.lam ^ 2) (q.region e)

def pad : Set D.Base :=
  Metric.thickening (2 * q.lam ^ 2) (q.region e)

def cylinder : Set D.Box := q.core e ×ˢ q.grid.box

def buffer : Set D.Box := q.pad e ×ˢ q.grid.box

/-- Bound for the discrepancy between ordinary and cell bases. -/
def gap : ℝ := q.grid.mesh / q.lam ^ 10

def ideal (c : Rev.Circuit) (e : ℝ) : D.Box → D.Box := q.grid.ideal c (q.bus e)

def ham (v : D.Z) : D.Box → D.Box :=
  Symp.ham (q.ω e) (fun x => q.S e x.1 * pairsForm D.d v x.2)

theorem cylinder_subset : q.cylinder e ⊆ q.buffer e :=
  prod_mono (Metric.thickening_mono (le_mul_of_one_le_left (sq_nonneg q.lam) one_le_two) _)
    Subset.rfl

theorem measurableSet_cylinder : MeasurableSet (q.cylinder e) :=
  Metric.isOpen_thickening.measurableSet.prod q.grid.measurableSet_box

theorem measurableSet_buffer : MeasurableSet (q.buffer e) :=
  Metric.isOpen_thickening.measurableSet.prod q.grid.measurableSet_box

end Goal

variable {D : Dim}

/-- Integral curve requirement, used from offsets in each cell. -/
def LiftFlow (q : Goal D) (p : Processor D) (e : ℝ) (v : D.Z) (x : D.Box) : Prop :=
  let f := fun t : ℝ => p.lift e (t • v) x
  f 0 = x ∧ ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (q.ham e v (f t)) t

/-- Properties common to the two changes, ordinary↔cell. -/
structure Change (q : Goal D) (f f' : ℝ → D.Box → D.Box) : Prop where
  inverse e : LeftInvOn (f' e) (f e) (q.buffer e)
  close e : ∀ x ∈ q.buffer e, dist (f e x) x ≤ q.gap
  angular e : ∀ x ∈ q.buffer e, D.J q.lam (f e x).1 = D.J q.lam x.1
  carries e j : Carries (q.flux e j) (q.flux e j) (f e) (q.buffer e)
  equivariant (g : D.Symmetry) (hg : g.Diag) e x :
    x ∈ q.buffer e → g.vbox x ∈ q.buffer (g.energy * e) →
    f (g.energy * e) (g.vbox x) = g.vbox (f e x)

structure Cells (q : Goal D) (p : Processor D) : Prop where
  lam_pos : 0 < q.lam
  valid : q.grid.Valid
  gap_lt : q.gap < q.lam ^ 2
  ordinary : Change q (p.ordinary q.grid) (p.cell q.grid)
  cell : Change q (p.cell q.grid) (p.ordinary q.grid)
  lift e i : ∀ x ∈ q.pad e ×ˢ q.grid.offsets,
    let v := q.grid.center i
    LiftFlow q p e v x ∧ AnalyticAt ℝ (p.lift e v) x ∧
    Symp.pull2 (q.ω e) (p.lift e v) x = q.ω e x

/-- Measured permutations, geometric part (T(ii)). Motion by the
passage `f`, implementing circuit `c`, with target checkpoint `tgt`.

`success` and the accuracy statements about `actionOf` use cell coordinates.
On this open set, the action approximates the ideal permutation, locally a
translation in virtual coordinates with base fixed. `domain` is the
corresponding set in ordinary coordinates. `f` is the same actual
map, but in ordinary coordinates, where in particular we can speak
of symplecticity.
-/
structure Motion (q : Goal D) (p : Processor D) (c : Rev.Circuit)
    (tgt : Checkpoint) (f : ℝ → D.Box → D.Box) : Prop extends Cells q p where
  -- Common geometry for all circuit prefixes (including success set and loss bound).
  measurable_bus e : Measurable ((q.pad e).domRestrict (q.bus e))
  bus_invariant (g : D.Symmetry) (hg : g.Diag) e b :
    b ∈ q.pad e → g.base b ∈ q.pad (g.energy * e) →
    q.bus (g.energy * e) (g.base b) = q.bus e b
  success_in e : p.success e ⊆ q.cylinder e
  success_open e : IsOpen (p.success e)
  stable e : ∀ x ∈ p.success e, ∀ᶠ y in 𝓝 x,
    q.grid.index y.2 = q.grid.index x.2 ∧ q.bus e y.1 = q.bus e x.1
  domain_open e : IsOpen (p.domain q.grid e)
  success_equivariant (g : D.Symmetry) (hg : g.Diag) e x :
    x ∈ p.success e → g.vbox x ∈ q.cylinder (g.energy * e) →
    g.vbox x ∈ p.success (g.energy * e)
  omitted e j :
    q.flux e (some j) (q.cylinder e \ p.success e) ≤ ENNReal.ofReal q.loss

  -- Requirements on the passage and its action.
  action_in e : MapsTo (p.actionOf q.grid f e) (p.success e) (q.buffer e)
  action_analytic e : AnalyticOnNhd ℝ (p.actionOf q.grid f e) (p.success e)
  destination e : ∀ x ∈ p.success e,
    q.grid.index (p.actionOf q.grid f e x).2 = q.grid.perm c (q.bus e x.1) (q.grid.index x.2)
  bus_kept e : ∀ x ∈ p.success e,
    q.bus e (p.actionOf q.grid f e x).1 = q.bus e x.1
  passage_in e : MapsTo (f e) (p.domain q.grid e) (q.buffer e)
  passed e : ∀ x ∈ p.domain q.grid e, q.leg e q.budget (.hatch false) x tgt (f e x)
  passage_analytic e : AnalyticOnNhd ℝ (f e) (p.domain q.grid e)
  symplectic e : EqOn (Symp.pull2 (q.ω e) (f e)) (q.ω e) (p.domain q.grid e)
  angular e : ∀ x ∈ p.domain q.grid e, D.J q.lam (f e x).1 = D.J q.lam x.1
  passage_carries e j :
    Carries (q.flux e j) (q.flux e j) (f e) (p.domain q.grid e)
  action_carries e j :
    Carries (q.flux e j) (q.flux e j) (p.actionOf q.grid f e) (p.success e)
  equivariant (g : D.Symmetry) (hg : g.Diag) e x :
    x ∈ p.domain q.grid e → g.vbox x ∈ p.domain q.grid (g.energy * e) →
    f (g.energy * e) (g.vbox x) = g.vbox (f e x)
  close e : ∀ x ∈ p.success e, dist (p.actionOf q.grid f e x) (q.ideal c e x) ≤ q.tolerance
  deriv_close e : ∀ x ∈ p.success e, dist (fderiv ℝ (p.actionOf q.grid f e) x) 1 ≤ q.tolerance
  ordinary_close e : ∀ x ∈ p.success e,
    dist (f e (p.ordinary q.grid e x)) (p.ordinary q.grid e (q.ideal c e x)) ≤ q.tolerance

end Digital

/-- Requirements for the processor to realize its full task, end-to-end. -/
abbrev Digital {D : Dim} (q : Digital.Goal D) (p : Processor D) :=
  Digital.Motion q p q.circuit (.hatch true) p.passage

namespace Digital
variable {D : Dim}

/-- Follow the gates of the circuit one by one. After the first `i`
gates, we are at `y i` (in ordinary coordinates at checkpoint `cp i`).
In particular every nonempty prefix has all the measured permutation
guarantees, for the *same* lift and success set as the full circuit.
`spent` budgets cost between stops. -/
structure Execution (q : Goal D) (p : Processor D) (cp : ℕ → Checkpoint)
    (y : ℕ → ℝ → D.Box → D.Box) (spent : ℕ → ℝ) : Prop where
  length : 0 < q.circuit.length
  first : cp 0 = .hatch false
  last : cp q.circuit.length = .hatch true
  start (e) : ∀ x ∈ p.domain q.grid e, y 0 e x = x
  finish : y q.circuit.length = p.passage
  mono : Monotone spent
  cost : spent q.circuit.length - spent 0 ≤ q.budget
  leg (i j) (lt : i < j) (le : j ≤ q.circuit.length) (e) :
    ∀ x ∈ p.domain q.grid e, q.leg e (spent j - spent i) (cp i) (y i e x) (cp j) (y j e x)
  motion (i) (pos : 0 < i) (le : i ≤ q.circuit.length) :
    Motion q p (q.circuit.take i) (cp i) (y i)

def Executes (q : Goal D) (p : Processor D) (cp : ℕ → Checkpoint) : Prop :=
  ∃ y spent, Execution q p cp y spent

variable {q : Goal D} {p : Processor D}

lemma Executes.digital {cp} (h : Executes q p cp) : Digital q p := by
  obtain ⟨y, spent, e⟩ := h
  have := e.motion _ e.length le_rfl
  rwa [e.last, e.finish, List.take_length] at this

lemma Cells.core_cover (h : Cells q p) (e) :
    q.region e ×ˢ q.grid.box ⊆ p.ordinary q.grid e '' q.cylinder e := by
  have pos := pow_pos h.lam_pos 2
  intro x hx
  have hx' : x ∈ q.buffer e :=
    q.cylinder_subset e ⟨Metric.self_subset_thickening pos _ hx.1, hx.2⟩
  refine ⟨p.cell q.grid e x, ⟨?_, hx.2⟩, h.cell.inverse e hx'⟩
  exact Metric.mem_thickening_iff.mpr ⟨_, hx.1, (le_max_left _ _).trans_lt
    ((h.cell.close e x hx').trans_lt h.gap_lt)⟩

lemma Cells.shift_zero (h : Cells q p) (e) {b} (hb : b ∈ q.pad e) :
    p.shift e 0 b = b := by
  have h0 := (h.lift e (q.grid.index 0) (b, 0) ⟨hb, q.grid.zero_mem_offsets⟩).1.1
  have := congrArg Prod.fst h0
  simp only [Processor.lift, map_zero, zero_div] at this
  exact this

lemma Cells.ordinary_center (h : Cells q p) (e) {b} (hb : b ∈ q.pad e) (i) :
    p.ordinary q.grid e (b, q.grid.center i) = (b, q.grid.center i) := by
  simp only [Processor.ordinary, Processor.lift, Grid.offset_center, map_zero, zero_div,
    h.shift_zero e hb]

lemma Cells.cell_center (h : Cells q p) (e) {b} (hb : b ∈ q.pad e) (i) :
    p.cell q.grid e (b, q.grid.center i) = (b, q.grid.center i) := by
  have := h.ordinary.inverse e
    (show (b, q.grid.center i) ∈ q.buffer e from ⟨hb, q.grid.center_mem_box h.valid i⟩)
  rwa [h.ordinary_center e hb] at this

lemma Goal.mem_buffer_of_dist {q : Goal D} {e} {x : D.Box} {b} (hx : x.2 ∈ q.grid.box)
    (hb : b ∈ q.core e) (hd : dist x.1 b ≤ q.lam ^ 2) :
    x ∈ q.buffer e := by
  obtain ⟨c, hc, hc'⟩ := Metric.mem_thickening_iff.mp hb
  refine ⟨Metric.mem_thickening_iff.mpr ⟨c, hc, (dist_triangle _ b _).trans_lt ?_⟩, hx⟩
  rw [two_mul]
  exact add_lt_add_of_le_of_lt hd hc'

lemma Cells.ordinary_mem_buffer (h : Cells q p) (e) {x} (hx : x ∈ q.cylinder e) :
    p.ordinary q.grid e x ∈ q.buffer e :=
  Goal.mem_buffer_of_dist hx.2 hx.1 <| (le_max_left _ _).trans
    ((h.ordinary.close e _ (q.cylinder_subset e hx)).trans h.gap_lt.le)

variable {c : Rev.Circuit} {tgt : Checkpoint} {f : ℝ → D.Box → D.Box}
variable (h : Motion q p c tgt f)
include h

/-- The omissions in ordinary coordinates have small absolute flux on every joint.
Indeed this holds even on the filled cylinder described using cell bases in the
core, a domain also suited to applying ideal permutations. -/
lemma Motion.omitted_domain (e j) :
    q.flux e (some j) ((q.region e ×ˢ q.grid.box) \ p.domain q.grid e) ≤
      ENNReal.ofReal q.loss := by
  let A := q.cylinder e \ p.success e
  have mc := h.ordinary.carries e (some j)
  refine le_trans (measure_mono ?_) ((mc.measure_image'
    (show A ⊆ q.buffer e from sdiff_subset.trans (q.cylinder_subset e))
    ((q.measurableSet_cylinder e).diff (h.success_open e).measurableSet)).le.trans
    (h.omitted e j))
  intro x hx
  obtain ⟨y, hy, rfl⟩ := h.core_cover e hx.1
  exact ⟨y, ⟨hy, fun hy' => hx.2 ⟨_, hy', rfl⟩⟩, rfl⟩

lemma Motion.conjugacy (e) {x} (hx : x ∈ p.success e) :
    f e (p.ordinary q.grid e x) = p.ordinary q.grid e (p.actionOf q.grid f e x) :=
  (h.cell.inverse e (h.passage_in e ⟨_, hx, rfl⟩)).symm

lemma Motion.action_angular (e) {x} (hx : x ∈ p.success e) :
    D.J q.lam (p.actionOf q.grid f e x).1 = D.J q.lam x.1 :=
  (h.cell.angular e _ (h.passage_in e ⟨_, hx, rfl⟩)).trans
    ((h.angular e _ ⟨_, hx, rfl⟩).trans
      (h.ordinary.angular e _ (q.cylinder_subset e (h.success_in e hx))))

lemma Motion.action_equivariant (g : D.Symmetry) (hg : g.Diag) (e) {x} (hx : x ∈ p.success e)
    (hx' : g.vbox x ∈ q.cylinder (g.energy * e)) :
    p.actionOf q.grid f (g.energy * e) (g.vbox x) = g.vbox (p.actionOf q.grid f e x) := by
  have ho := h.ordinary.equivariant g hg e x
    (q.cylinder_subset e (h.success_in e hx)) (q.cylinder_subset _ hx')
  have hd : _ ∈ p.domain q.grid e := ⟨_, hx, rfl⟩
  have hd' : _ ∈ p.domain q.grid (g.energy * e) :=
    ⟨_, h.success_equivariant g hg e x hx hx', ho⟩
  have hp := h.equivariant g hg e _ hd hd'
  have hm := h.passage_in _ hd'
  rw [hp] at hm
  unfold Processor.actionOf
  simp only [comp_apply, ho, hp]
  exact h.cell.equivariant g hg e _ (h.passage_in _ hd) hm

lemma Motion.domain_subset (e) : p.domain q.grid e ⊆ q.buffer e := by
  rintro _ ⟨x, hx, rfl⟩
  exact h.ordinary_mem_buffer e (h.success_in e hx)

end Digital

end OAI.MathematicalPhysics.NewtonianGravity.Three

end

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open Dim Filter

variable {D : Dim}

/-- Bit array as a function of weights, index, setting, energy and base. -/
abbrev BusFn (D : Dim) := D.Weights → ℕ → Setting D → ℝ → D.Base → ℕ

variable (S : Setup D) (k : Knobs) (j : ℝ) (microcode : ℕ)

/-- Normalized data at a base. -/
def Setup.cf (w : D.Weights) (n : ℕ) (e : ℝ) (b : D.Base) : D.CF :=
  (D.physical n w e).cf S.idx b

def Knobs.processorWidth (k : Knobs) (n : ℕ) :=
  scaleL n ^ (-6.98 * k.A)

def Knobs.decodeWidth (k : Knobs) (n : ℕ) :=
  scaleL n ^ (-6.95 * k.A)

/-- The decoding task (`BusDecode.predict`). -/
def DecodeQuery (bus : BusFn D)
    (K : D.Env) (c : ℝ) (n : ℕ) (x : Setting D × ℕ × D.Order) (p : D.CF) :=
  x.1.Ready S k microcode n ∧
  ∃ w e b, S.Near j K n (k.decodeWidth n) w e b ∧
    x.2.1 = bus w n x.1 e b ∧ p = S.cf w n e b ∧
    p.Geometry c (scaleL n ^ (-1.1 * k.η)) x.2.2

structure BusDecode (bus : BusFn D) : Prop where
  size (K) (hK : Bounded S.idx K) :
    ∀ᶠ n in atTop, ∀ s : Setting D, s.Ready S k microcode n → ∀ w e b,
      S.Near j K n (k.decodeWidth n) w e b →
      (bus w n s e b).size ≤ n ^ 2
  predict (K) (hK : Bounded S.idx K) (C : ℝ) (hC : 1 ≤ C) :
    NC.PredictA k.req k.PM (DecodeQuery S k j microcode bus K C)

/-- Basic region for digital guarantees. -/
def Setup.region (K : D.Env) (C : ℝ) (w : D.Weights) (n : ℕ) (e : ℝ) : Set D.Base :=
  {b | S.Near j K n (k.processorWidth n) w e b ∧
    ∃ o, (S.cf w n e b).Geometry C (scaleL n ^ (-k.η)) o}

variable (virtual : Virtual D) (ch : ℕ → Setting D → D.Charts) (bus : BusFn D)

/-- Problem instance for the processor. -/
def Setup.goal (K : D.Env) (C : ℝ) (w : D.Weights) (n : ℕ) (s : Setting D) : Digital.Goal D where
  grid := k.board S.sidePow n
  circuit := virtual n s
  bus := bus w n s
  region := S.region k j K C w n
  lam := (scaleL n)⁻¹
  tolerance := scaleL n ^ (-k.PI)
  loss := scaleL n ^ (-k.PM)
  S := (ch n s).S w
  ω e := D.vform (scaleL n)⁻¹ ((ch n s).S w e)
  flux e := D.flux (scaleL n)⁻¹ ((ch n s).S w e)
  budget := scaleL n ^ (1000 * k.A)
  leg e cost a x b y :=
    D.Pass S.idx (w.mass S.idx) (scaleL n)⁻¹ cost true
      ((ch n s).stop a w e x) ((ch n s).stop b w e y)

abbrev ProcessorFn (D : Dim) := D.Weights → D.Env → ℝ → ℕ → Setting D → Processor D

/-- Geometric and physical realization specification for the processor.
See `Digital` (end-to-end) and `Digital.Execution` (gate-by-gate). -/
def RunsDigital (proc : ProcessorFn D) : Prop :=
  ∃ cp : ℕ → Setting D → ℕ → Checkpoint,
    ∀ K, Bounded S.idx K → ∀ C, 1 ≤ C →
      ∀ᶠ n in atTop, ∀ s : Setting D, s.Ready S k microcode n →
        ∀ w, Digital.Executes (S.goal k j virtual ch bus K C w n s) (proc w K C n s) (cp n s)

end OAI.MathematicalPhysics.NewtonianGravity.Three
