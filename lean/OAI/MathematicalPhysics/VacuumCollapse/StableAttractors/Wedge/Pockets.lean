module

public import Mathlib.Topology.LocallyFinite
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Assembly by locally finite pockets

A topological lemma underlying assembly of ribbons in EUncut (and ECouple, EXLow).
A pocket is the image, in the ambient space X, of a compact coordinate box.
We put together fields, one per pocket, each expressed in ambient coordinates
and understood only on its pocket. We want a classification by **germs**:
zero around points outside all pockets, the prescribed germ at points in a pocket.
That way one can certify smoothness, check the PDE locally, estimate derivatives etc.

Subtlety: positions vary with a parameter p, and we check charts and disjointness
only at a particular p, yet we want *joint* germs. To ensure local finiteness we
provide, per index, a buffer region outside of which the field won't count; these
regions are independent of p (think time slabs, with the indices including echoes).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Set Topology

structure Pockets (ι X : Type*) where
  /-- Boxes in local coordinates. -/
  box : ι → Set X
  /-- Buffers in ambient space. -/
  buffer : ι → Set X

namespace Pockets

variable {ι X E P : Type*} (c : Pockets ι X)

/-- Points hit by a pocket, subject to the buffer guard. -/
def patch (e : ι → X → X) (i : ι) : Set X :=
  e i '' c.box i ∩ c.buffer i

open Classical in
/-- Assemble from local fields expressed in ambient coordinates. -/
def join [Zero E] (e : ι → X → X) (f : ι → X → E) (x : X) : E :=
  if h : ∃ i, x ∈ c.patch e i then f h.choose x else 0

/-! ## Pointwise lemmas -/

section
variable {c} {e : ι → X → X} {x : X}

theorem join_zero [Zero E] : c.join e (0 : ι → X → E) = 0 := by
  funext x
  unfold join
  split <;> rfl

theorem join_add [AddZeroClass E] (f g : ι → X → E) :
    c.join e (f + g) = c.join e f + c.join e g := by
  funext x
  rw [Pi.add_apply]
  unfold join
  split
  · rfl
  · exact (add_zero _).symm

variable [Zero E] (f : ι → X → E)

theorem join_miss (h : ∀ i, x ∉ c.patch e i) :
    c.join e f x = 0 :=
  dite_eq_right (not_exists.mpr h)

theorem join_hit {i : ι} (h : x ∈ c.patch e i)
    (uniq : ∀ j, x ∈ c.patch e j → j = i) :
    c.join e f x = f i x := by
  have hex : ∃ j, x ∈ c.patch e j := ⟨i, h⟩
  rw [join, dite_eq_left hex, uniq _ hex.choose_spec]

end

/-- Each point lies in at most one pocket. -/
def Exclusive (e : ι → X → X) : Prop :=
  ∀ ⦃x i j⦄, x ∈ c.patch e i → x ∈ c.patch e j → i = j

/-! ## Topological lemmas -/

variable [TopologicalSpace X] [TopologicalSpace P]

/-- The maps are good at parameter p. -/
structure GoodAt (e : P → ι → X → X) (p : P) : Prop where
  compact : ∀ i, IsCompact (c.box i)
  finite : LocallyFinite c.buffer
  cont : ∀ i y, y ∈ c.box i → ContinuousAt (fun z : P × X => e z.1 i z.2) (p, y)
  buffered : ∀ i, MapsTo (e p i) (c.box i) (interior (c.buffer i))
  exclusive : c.Exclusive (e p)
  pers : ∀ i y, y ∈ interior (c.box i) →
    ∀ᶠ z in 𝓝 (p, e p i y), z.2 ∈ e z.1 i '' c.box i

variable {c} {e : P → ι → X → X} {p : P} {x : X} {i : ι}

namespace GoodAt

theorem patch_iff (h : c.GoodAt e p) :
    x ∈ c.patch (e p) i ↔ x ∈ e p i '' c.box i :=
  ⟨fun hx => hx.1, fun hx =>
    ⟨hx, interior_subset ((h.buffered i).image_subset hx)⟩⟩

variable [T2Space X]

/-- Upper semicontinuity of occupied indices. -/
theorem upper (h : c.GoodAt e p) (x : X) :
    ∀ᶠ z in 𝓝 (p, x), ∀ i, z.2 ∈ c.patch (e z.1) i → x ∈ c.patch (e p) i := by
  have one (i : ι) :
      ∀ᶠ z in 𝓝 (p, x), z.2 ∈ c.patch (e z.1) i → x ∈ c.patch (e p) i := by
    by_cases hx : x ∈ c.patch (e p) i
    · exact Eventually.of_forall fun _ _ => hx
    have hu : ∀ᶠ z in 𝓝 (p, x), ∀ y ∈ c.box i, e z.1 i y ≠ z.2 := by
      apply (h.compact i).eventually_forall_of_forall_eventually
      intro y hy
      have hc : ContinuousAt (fun z => e z.1.1 i z.2) ((p, x), y) :=
        (h.cont i y hy).tendsto.comp
          (show Tendsto (fun z => (z.1.1, z.2)) (𝓝 ((p, x), y)) (𝓝 (p, y)) from
            continuousAt_fst.fst.prodMk_nhds continuousAt_snd)
      exact (hc.ne_iff_eventually_ne continuousAt_fst.snd).mp fun he =>
        hx (h.patch_iff.mpr ⟨y, hy, he⟩)
    filter_upwards [hu] with z hz hm
    obtain ⟨y, hy, he⟩ := hm.1
    exact (hz y hy he).elim
  obtain ⟨u, hu, fin⟩ := h.finite x
  have hz : ∀ᶠ z in 𝓝 (p, x), z.2 ∈ u := continuousAt_snd hu
  filter_upwards [hz, (eventually_all_finite fin).mpr fun i _ => one i] with z hm hall i hi
  exact hall i ⟨_, hi.2, hm⟩ hi

variable [Zero E]

/-- Outside all pockets, the assembly has zero joint germ. -/
theorem germ_zero (h : c.GoodAt e p)
    (hx : ∀ i, x ∉ e p i '' c.box i) (f : P → ι → X → E) :
    (fun z => c.join (e z.1) (f z.1) z.2) =ᶠ[𝓝 (p, x)] 0 := by
  filter_upwards [h.upper x] with z hz
  exact join_miss _ fun i hi => hx i (hz i hi).1

/-- On a pocket, the assembly has the prescribed joint germ;
if at a box boundary, we ask that this germ be zero. -/
theorem germ (h : c.GoodAt e p) {y : X} (hy : y ∈ c.box i) {f : P → ι → X → E}
    (hb : y ∉ interior (c.box i) →
      (fun z => f z.1 i z.2) =ᶠ[𝓝 (p, e p i y)] 0) :
    (fun z => c.join (e z.1) (f z.1) z.2) =ᶠ[𝓝 (p, e p i y)] (fun z => f z.1 i z.2) := by
  have ev : ∀ᶠ z in 𝓝 (p, e p i y), z.2 ∉ c.patch (e z.1) i → f z.1 i z.2 = 0 := by
    by_cases hi : y ∈ interior (c.box i)
    · have hz : ∀ᶠ z in 𝓝 (p, e p i y), z.2 ∈ c.buffer i :=
        continuousAt_snd (mem_interior_iff_mem_nhds.mp (h.buffered i hy))
      filter_upwards [hz, h.pers i y hi] with z hz hp hm
      exact (hm ⟨hp, hz⟩).elim
    · exact (hb hi).mono fun _ hz _ => hz
  have hx : e p i y ∈ c.patch (e p) i := h.patch_iff.mpr ⟨y, hy, rfl⟩
  filter_upwards [ev, h.upper _] with z hz hu
  have uniq : ∀ j, z.2 ∈ c.patch (e z.1) j → j = i :=
    fun j hj => h.exclusive (hu j hj) hx
  by_cases hi : z.2 ∈ c.patch (e z.1) i
  · exact join_hit _ hi uniq
  · exact (join_miss _ fun j hj => hi (uniq j hj ▸ hj)).trans (hz hi).symm

end GoodAt

end Pockets

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge
