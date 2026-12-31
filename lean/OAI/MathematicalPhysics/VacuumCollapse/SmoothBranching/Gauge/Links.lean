module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gauge.Gauge
public import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Paths in a gauge

In the independent construction we will join stations satisfying qualitative
conditions, via paths of stations continuous through some number of derivatives.
We package gauge continuity of these paths without passing to subtypes at API boundaries.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gauge

set_option autoImplicit false

@[expose] public section

open scoped unitInterval Topology

variable {E : Type*}

/-- Joined by a path in `s` in the space of the gauge. -/
def Links [Sub E] (p : Gauge E) (s : E → Prop) (x y : E) : Prop :=
  ∃ f : I → E, f 0 = x ∧ f 1 = y ∧ (∀ t, s (f t)) ∧ (∀ t, p.mem (f t)) ∧
    ∀ t, p.Tendsto f (𝓝 t) (f t)

namespace Links

variable {p : Gauge E} {s t : E → Prop} {x y z : E}

section

variable [Sub E]

theorem left (h : p.Links s x y) : s x := by
  obtain ⟨_, rfl, _, hs, _⟩ := h
  exact hs 0

theorem right (h : p.Links s x y) : s y := by
  obtain ⟨_, _, rfl, hs, _⟩ := h
  exact hs 1

theorem mem_left (h : p.Links s x y) : p.mem x := by
  obtain ⟨_, rfl, _, _, hm, _⟩ := h
  exact hm 0

theorem mem_right (h : p.Links s x y) : p.mem y := by
  obtain ⟨_, _, rfl, _, hm, _⟩ := h
  exact hm 1

theorem mono (h : p.Links s x y) (hst : ∀ ⦃u⦄, s u → t u) : p.Links t x y := by
  obtain ⟨f, hx, hy, hs, hf⟩ := h
  exact ⟨f, hx, hy, fun i => hst (hs i), hf⟩

theorem symm (h : p.Links s x y) : p.Links s y x := by
  obtain ⟨f, rfl, rfl, hs, hm, hc⟩ := h
  refine ⟨f ∘ (σ : I → I), congrArg f unitInterval.symm_zero, congrArg f unitInterval.symm_one,
    fun i => hs _, fun i => hm _, fun i ε hε => ?_⟩
  exact (unitInterval.continuous_symm.tendsto i).eventually (hc _ ε hε)

end

variable [AddCommGroup E] [Module ℝ E]

theorem iff_joinedIn (hp : p.Valid) {x y : hp.Space} :
    p.Links s x.val y.val ↔ JoinedIn {a : hp.Space | s a.val} x y := by
  constructor
  · rintro ⟨f, hx, hy, hs, hm, hc⟩
    let g : I → hp.Space := fun t => ⟨f t, hm t⟩
    have hg : Continuous g :=
      continuous_iff_continuousAt.mpr fun t => hp.tendsto_iff.mpr (hc t)
    exact ⟨⟨⟨g, hg⟩, Valid.Space.ext hx, Valid.Space.ext hy⟩, hs⟩
  · rintro ⟨f, hs⟩
    exact ⟨fun t => (f t).val, congrArg _ f.source, congrArg _ f.target,
      hs, fun t => (f t).mem, fun t => hp.tendsto_iff.mp (f.continuous.tendsto t)⟩

theorem refl (hp : p.Valid) (hx : p.mem x) (hs : s x) : p.Links s x x :=
  (iff_joinedIn hp (x := ⟨x, hx⟩) (y := ⟨x, hx⟩)).mpr (.refl hs)

theorem trans (hxy : p.Links s x y) (hp : p.Valid) (hyz : p.Links s y z) : p.Links s x z :=
  (iff_joinedIn hp (x := ⟨x, hxy.mem_left⟩) (y := ⟨z, hyz.mem_right⟩)).mpr
    (((iff_joinedIn hp (y := ⟨y, hxy.mem_right⟩)).mp hxy).trans ((iff_joinedIn hp).mp hyz))

/-- Local-to-global lift.

Along a connected family `f` continuous for gauge `p`, suppose each point
admits arbitrarily good approximants in `t`, and its sufficiently close
approximants are all mutually linked (for gauge `q`, within `s`).
Then approximants at different points are also linked, if close enough.

We don't impose compatibility of the gauges: for example, linkage may be
required at higher regularity than available along `f`.
-/
theorem of_local {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {q : Gauge E} (hp : p.Valid) (hq : q.Valid) (f : X → E)
    (hc : ∀ i, p.Tendsto f (𝓝 i) (f i))
    (hd : ∀ i, ∀ δ > (0 : ℝ), ∃ x, t x ∧ p (x - f i) δ)
    (hl : ∀ i, ∃ δ > (0 : ℝ), ∀ ⦃x y⦄, t x → p (x - f i) δ → t y → p (y - f i) δ →
      q.Links s x y)
    (a b : X) :
    ∃ δ > (0 : ℝ), ∀ ⦃x y⦄, t x → p (x - f a) δ → t y → p (y - f b) δ → q.Links s x y := by
  choose d pos link using hl
  choose r hr hnear using fun i => hd i (d i) (pos i)
  have claim (i) : ∀ᶠ j in 𝓝 i, q.Links s (r i) (r j) := by
    refine (hc i _ (half_pos (pos i))).mono fun j hj => ?_
    -- `r j` need not be close enough at `i`, so insert a third point.
    obtain ⟨u, hu, h⟩ := hd j _ (lt_min (pos j) (half_pos (pos i)))
    have hi : p (u - f i) (d i) := by
      simpa only [sub_add_sub_cancel, add_halves] using hp.add (hp.mono h (min_le_right ..)) hj
    exact (link i (hr i) (hnear i) hu hi).trans hq
      (link j hu (hp.mono h (min_le_left ..)) (hr j) (hnear j))
  refine ⟨_, lt_min (pos a) (pos b), fun x y hx px hy py => ?_⟩
  have hlc : IsLocallyConstant (fun i => q.Links s x (r i)) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr fun i =>
      (claim i).mono fun _ hij => propext ⟨fun h => h.trans hq hij.symm, fun h => h.trans hq hij⟩
  have h : q.Links s x (r b) :=
    (hlc.apply_eq_of_preconnectedSpace a b).mp
      (link a hx (hp.mono px (min_le_left ..)) (hr a) (hnear a))
  exact h.trans hq (link b (hr b) (hnear b) hy (hp.mono py (min_le_right ..)))

end Links

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gauge
