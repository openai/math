module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.RouteLight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.RouteFoyerClean
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact.Bog.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Shadow

/-!
# Local joins

Record of what is needed from path construction to obtain the
infinite-rank path for the independence corollary (compare PRS IV).
Per segment of the initial path, and for large values of the laser
parameter, an assignment of emission stations to parameter points.
It need not be continuous itself: it should be locally constant up to
joins by continuous arcs. The joins are to stay within the class of
stations with capability for emission and core swapping. At a junction
with the next segment there should be a rank increase available, and
also a way back to the initial path (for accessing regular fills etc.).

The conditions use two levels in the ultrapower, encoding the order of
"large enough": segment index, then laser parameter.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Cyl Filter Ultra
open scoped Topology ContDiff unitInterval

/-- Capability along the final path. -/
structure Glows (H p : ℕ) (a : Lantern) : Prop where
  clean : Clean H p a.g
  witness : Outward.Exact.Bog.SeamWitness a.g
  light : Light H p a

namespace Lantern

/-- Join by an arc of such stations, with continuous rates. -/
def Join (H p : ℕ) (a b : Lantern) : Prop :=
  ∃ w : I → Lantern, w 0 = a ∧ w 1 = b ∧ Motion H w ∧ ∀ t, Glows H p (w t)

variable {H p : ℕ} {a b c : Lantern}

theorem Join.left (h : Join H p a b) : Glows H p a := by
  obtain ⟨w, rfl, -, -, hw⟩ := h
  exact hw 0

theorem Join.right (h : Join H p a b) : Glows H p b := by
  obtain ⟨w, -, rfl, -, hw⟩ := h
  exact hw 1

theorem Join.refl (h : Glows H p a) : Join H p a a :=
  ⟨fun _ => a, rfl, rfl, Motion.refl h.light.sound.cd
    (fun x hx => (h.light.cd x hx).of_le (WithTop.coe_le_coe.mpr le_top)), fun _ => h⟩

theorem Join.symm (h : Join H p a b) : Join H p b a := by
  obtain ⟨w, rfl, rfl, cont, hw⟩ := h
  refine ⟨_, ?_, ?_, cont.comp unitInterval.continuous_symm, fun t => hw _⟩ <;> simp

theorem Join.trans (h : Join H p a b) (h' : Join H p b c) : Join H p a c := by
  obtain ⟨u, rfl, e₁, cu, hu⟩ := h
  obtain ⟨v, e₀, rfl, cv, hv⟩ := h'
  obtain ⟨w, cw, w₀, w₁, hw⟩ := cu.trans cv (e₁.trans e₀.symm)
  refine ⟨w, w₀, w₁, cw, fun t => ?_⟩
  rcases hw t with ⟨s, hs⟩ | ⟨s, hs⟩
  · rw [← hs]; exact hu s
  · rw [← hs]; exact hv s

/-- Chaining a symmetric transitive relation. -/
theorem chain {α : Type} [TopologicalSpace α] {s : Set α} (hs : IsPreconnected s)
    (r : α → α → Prop) (sym : ∀ ⦃x y⦄, r x y → r y x)
    (trans : ∀ ⦃x y z⦄, r x y → r y z → r x z)
    (loc : ∀ x ∈ s, ∀ᶠ y in 𝓝 x, r x y) {x y : α} (hx : x ∈ s) (hy : y ∈ s) : r x y := by
  let t : Set α := {z | r x z}
  have hd : Disjoint (interior t) (interior tᶜ) :=
    disjoint_compl_right.mono interior_subset interior_subset
  have cover : s ⊆ interior t ∪ interior tᶜ := by
    intro z hz
    by_cases h : r x z
    · left
      rw [mem_interior_iff_mem_nhds]
      exact (loc z hz).mono fun _ hw => trans h hw
    · right
      rw [mem_interior_iff_mem_nhds]
      exact (loc z hz).mono fun _ hw hy' => h (trans hy' (sym hw))
  have sub := hs.subset_left_of_subset_union isOpen_interior isOpen_interior hd cover
    ⟨x, hx, mem_interior_iff_mem_nhds.mpr (loc x hx)⟩
  exact interior_subset (sub hy)

/-- Segment beyond level 0, standard at level 1.
Positive laser parameter beyond level 1. -/
def Window (n : Hy ℕ) (K : Hy ℝ) : Prop :=
  (¬ Std 0 n) ∧ Std 1 n ∧ Ev (0 < K) ∧ 1 ≺[Budget.level 1] K

end Lantern

/-- Local claim at one height and one parameter point.
`pitch n` gives ticks on segment `n`.
`knot n` is at the junction of segments `n` and `n+1` of the initial path. -/
def Shows (H : ℕ) (pitch : ℕ → ℕ) (knot : ℕ → Fabric)
    (f : ℕ → I → ℝ → Lantern) (n : ℕ) (x : I) (K : ℝ) : Prop :=
  let p := pitch n
  let a := f n x K
  let b := f (n + 1) 0 K
  (∀ᶠ z in 𝓝 (x, K), Lantern.Join H p a (f n z.1 z.2)) ∧
  (x = 1 → a.tune b.rate = b ∧ Rise H p a b.rate ∧ RootPath H p a.g (knot n))

/-- There's a single assignment working through arbitrarily high
heights (for each large standard height, the local claim is to hold on
the window). -/
def Braided (pitch : ℕ → ℕ) (knot : ℕ → Fabric) : Prop :=
  ∃ f, ∀ᶠ H in atTop,
    ∀ (n : Hy ℕ) (x : Hy I) (K : Hy ℝ),
      Lantern.Window n K → Ev (Shows H pitch knot f n x K)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS
