module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeBox

/-!
# Edges at infinitesimal widths

* `daisy x y`: a two-point cube on the axis 0.
* Edge formula for gauge box bounds (`EvValid.box_singleton_iff`).
* Suppose using many gauges, controlling several quantities. If in each
  we have a budget bound on the base and smallness for the difference,
  the box bounds can all be obtained using the same box length (itself
  still infinitesimal with the budget). To streamline this use a filter
  on such boxes, `buds b`. See `EvValid.vine`.

Useful in going from cubes to difference estimates (e.g. Hm).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace Ultra

open Filter

/-- Two points, viewed as a cube (switching on the axis 0). -/
def daisy {α : Sort*} (x y : α) : Cu α := cjoin 0 x y

theorem vertex_daisy_left {α : Sort*} (x y : α) :
    vertex ∅ (daisy x y) = x := by rfl

theorem vertex_daisy_right {α : Sort*} (x y : α) :
    vertex {0} (daisy x y) = y := by rfl

theorem Box.at_singleton {i : ℕ} {B : Box} (h : B.axes = {i}) {p : Cu Prop} :
    B.At p ↔ vertex ∅ p ∧ vertex {i} p := by
  rw [Box.At, onCube_iff, h]
  refine ⟨fun g => ⟨g _ (Finset.empty_subset _), g _ (by rfl)⟩, ?_⟩
  rintro ⟨g₁, g₂⟩ s hs
  rcases Finset.subset_singleton_iff.mp hs with rfl | rfl
  · exact g₁
  · exact g₂

theorem ev_at_singleton {B : Hy Box} {i : Hy ℕ} (h : Ev (B.axes = {i})) {p : HC Prop} :
    Ev (B.At p) ↔ Ev (vertex ∅ p) ∧ Ev (vertex {i} p) :=
  ⟨fun g => ⟨(h.and g).mono fun ⟨h,g⟩ => ((Box.at_singleton h).mp g).1,
    (h.and g).mono fun ⟨h,g⟩ => ((Box.at_singleton h).mp g).2⟩,
    fun ⟨gl,gr⟩ => (h.and (gl.and gr)).mono fun ⟨h,g⟩ => (Box.at_singleton h).mpr g⟩

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gauge.Valid.box_singleton_iff
    {E : Type*} [AddCommGroup E] [Module ℝ E] {p : Gauge E} (hp : p.Valid)
    {B : Box} {i : ℕ} (h : B.axes = {i}) {x : Cu E} {r : ℝ} :
    p.box B x r ↔
      p (vertex ∅ x) r ∧ p (vertex {i} x) r ∧ p (vertex {i} x - vertex ∅ x) (r * B.len i) := by
  have hi : i ∈ B.axes := by simp [h]
  have he : (B.erase i).axes = ∅ := by simp [Box.axes_erase, h]
  rw [hp.box_peel_iff hi, hp.box_empty he, hp.box_empty he, hp.box_empty he]
  have hc : vertex {i} x = vertex ∅ (cshift {i} x) := by
    rw [vertex_cshift, Finset.empty_union]
  rw [hc]
  rfl

theorem EvValid.box_singleton_iff
    {E : Hy (Type*)} [∀ [UIdx], AddCommGroup E] [∀ [UIdx], Module ℝ E]
    {p : Family (Gauge E)} (hp : EvValid p)
    {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} [hr : GRel R b]
    {B : Hy Box} {i : Hy ℕ} (h : Ev (B.axes = {i}))
    {x : Family (Cu E)} {r : Hy ℝ} :
    GBound R (p.box B) x r ↔
      GBound R p (vertex ∅ x) r ∧
      GBound R p (vertex {i} x - vertex ∅ x) (r * B.len i) := by
  have hi : Ev (i ∈ B.axes) := h.mono fun h => by rw [h]; exact Finset.mem_singleton_self _
  have he : Ev ((B.erase i).axes = ∅) := h.mono fun h => by simp [Box.axes_erase, h]
  rw [hp.box_peel_iff hi, hp.box_empty he, hp.box_empty he]
  have hc [UIdx] : vertex {i} x = vertex ∅ (cshift {i} x) := by
    rw [vertex_cshift, Finset.empty_union]
  simp only [hc]
  rfl

/-- A one-dimensional edge with infinitesimal length. -/
structure Bud (b : Budget) (B : Hy Box) : Prop where
  axes : Ev (B.axes = {0})
  tiny : B.len 0 ≺[b] 1

/-- Take large enough edges of infinitesimal length. -/
def buds (b : Budget) : Filter (Hy Box) where
  sets := {s | ∃ a : Hy ℝ, a ≺[b] 1 ∧ Ev (0 < a) ∧
    ∀ B : Hy Box, Bud b B → Ev (a ≤ B.len 0) → @B ∈ s}
  univ_sets := by
    obtain ⟨a, ha, ha'⟩ := b.exists_eps
    exact ⟨a, ha, ha', fun _ _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨a, ha, ha', h⟩ le
    exact ⟨a, ha, ha', fun _ hg hw => le (h _ hg hw)⟩
  inter_sets := by
    rintro _ _ ⟨a, ha, ha', h⟩ ⟨d, hd, hd', k⟩
    have cmp : Ev (a ≤ d ∨ d ≤ a) := .of_forall (by intro; exact le_total ..)
    rcases ev_or.mp cmp with g | g
    · exact ⟨d, hd, hd', fun _ hg hw => ⟨h _ hg ((g.and hw).mono fun ⟨x,y⟩ => x.trans y),
        k _ hg hw⟩⟩
    · exact ⟨a, ha, ha', fun _ hg hw => ⟨h _ hg hw,
        k _ hg ((g.and hw).mono fun ⟨x,y⟩ => x.trans y)⟩⟩

instance (b : Budget) : (buds b).NeBot where
  ne' h := by
    have hem : ∅ ∈ buds b := by rw [h]; trivial
    obtain ⟨a, ha, hp, hh⟩ := hem
    have : Ev (∃ B : Box, B.axes = {0} ∧ B.len 0 = a) := by
      filter_upwards [ha.strict.lt, hp] with _ h hp
      rw [abs_of_pos hp, abs_one] at h
      exact ⟨⟨{0}, fun _ => a, fun _ => hp, fun _ => h.le⟩, rfl, rfl⟩
    obtain ⟨B, hB⟩ := ev_exists.mp this
    refine hh B ⟨hB.mono (fun e => e.1), ?_⟩ (hB.mono fun e => e.2.ge)
    intro h
    exact ha (h.trans (.of_le (.of_forall (by intro; exact (B.pos _).le)) (hB.mono fun e => e.2.le)))

theorem eventually_bud (b : Budget) : ∀ᶠ B : Hy Box in buds b, Bud b B := by
  obtain ⟨a, ha, ha'⟩ := b.exists_eps
  exact ⟨a, ha, ha', fun _ h _ => h⟩

theorem eventually_le_bud {b : Budget} {a : Hy ℝ} (ha : a ≺[b] 1) (hp : Ev (0 < a)) :
    ∀ᶠ B : Hy Box in buds b, Ev (a ≤ B.len 0) :=
  ⟨a, ha, hp, fun _ _ h => h⟩

variable {b : Budget} {B : Hy Box}

theorem Bud.split (h : Bud b B) {v : Hy (Finset ℕ)} (hv : Ev (v ⊆ B.axes)) :
    Ev (v = ∅) ∨ Ev (v = {0}) := by
  apply ev_or.mp
  filter_upwards [h.axes, hv] with _ e hv
  exact Finset.subset_singleton_iff.mp (by rwa [e] at hv)

theorem Bud.small (h : Bud b B) (r : Hy ℝ) : r * B.len 0 ≺₀[b] r := by
  apply GRel.pre _ (GRel.scale h.tiny.little r)
  apply Budget.Bound.of_abs_le
  exact .of_forall (by intro; rw [abs_mul, abs_mul, abs_abs, mul_comm])

theorem Budget.Little.buds {x y : Hy ℝ} (h : x ≺₀[b] y) :
    ∀ᶠ B in Ultra.buds b, x ≲[b] y * B.len 0 := by
  obtain ⟨a, ha, hp, he⟩ := h.out
  refine (eventually_le_bud ha hp).mono fun B hw => Bound.of_abs_le ?_
  filter_upwards [hw, he] with _ hw he
  rw [abs_mul, mul_comm, abs_of_pos (B.pos _)]
  exact he.trans (mul_le_mul_of_nonneg_right hw (abs_nonneg _))

variable {E : Hy (Type*)} {p : Family (Gauge E)} {r : Hy ℝ}

theorem GBound.buds {x : Family E} (hx : x ≺₀g[b, p] r) :
    ∀ᶠ B in Ultra.buds b, x ≲g[b, p] r * B.len 0 := by
  obtain ⟨_, hg, hw⟩ := hx
  exact hw.buds.mono fun _ h => ⟨_, hg, h⟩

variable [∀ [UIdx], AddCommGroup E] [∀ [UIdx], Module ℝ E]
variable {x : Family (Cu E)}

/-- Promote two pointwise estimates to a box estimate, for every sufficiently
long infinitesimal edge. Thus one can obtain simultaneous estimates at the
same edge via the filter. -/
theorem EvValid.vine (hp : EvValid p) (hl : vertex ∅ x ≲g[b, p] r)
    (hd : vertex {0} x - vertex ∅ x ≺₀g[b, p] r) :
    ∀ᶠ B : Hy Box in buds b, x ≲g[b, p.box B] r := by
  filter_upwards [eventually_bud b, hd.buds] with B h hw
  exact (hp.box_singleton_iff h.axes).mpr ⟨hl, hw⟩

theorem EvValid.vine_daisy (hp : EvValid p) {x y : Family E} (hl : x ≲g[b, p] r)
    (hd : y - x ≺₀g[b, p] r) :
    ∀ᶠ B : Hy Box in buds b, daisy x y ≲g[b, p.box B] r :=
  hp.vine hl hd

/-- Recover the infinitesimal difference from a box estimate, needing it
only at a single edge. -/
theorem GBound.sub_bud (hx : x ≲g[b, p.box B] r) (hp : EvValid p) (hb : Bud b B) :
    Ultra.vertex {0} x - Ultra.vertex ∅ x ≺₀g[b, p] r :=
  ((hp.box_singleton_iff hb.axes).mp hx).2.trans_rel (hb.small r)

end Ultra

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
