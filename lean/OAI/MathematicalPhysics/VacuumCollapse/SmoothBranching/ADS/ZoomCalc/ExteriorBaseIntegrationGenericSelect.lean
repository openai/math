module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDefs

/-!
# Lifting compact selections and unique solutions in the zoom calculus

Compact minimization. Even without uniqueness, one can solve the problem
with parameters in such a way that the representative of a solution is
available. Uniqueness in zoom variables then yields liftability.

As with other liftability claims remember that in corner cases some function
on raw variables must exist even for the empty domain condition.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

public section
noncomputable section

open Ultra

variable [Zoom]
variable {X Y R S : Type} [Reps X R] [Reps Y S]

namespace CompactSelection

/-! ## Raw near-minimizer -/

/-- A positive flat error allowance exists. -/
theorem exists_error : ∃ δ : Hy ℝ, Reads (0:K) δ ∧ Ev (0 < δ) := by
  refine ⟨stepR Zoom.big, reads_zero_iff.mpr (flat_iff.mpr fun p => ?_),
    .of_forall (stepR_pos _)⟩
  filter_upwards [Zoom.huge.one_lt, Zoom.huge.const_lt p] with i h hp
  rw [abs_of_pos (stepR_pos _)]
  exact Real.rpow_lt_rpow_of_exponent_lt h (neg_lt_neg hp)

omit [Zoom] in
private theorem near_min {T : Type} {s : Set T} (hs : s.Nonempty) (g : T → ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ x ∈ s, ∀ y ∈ s, g x ≤ max (g y) (-1 / δ) + δ := by
  let h y := max (g y) (-1 / δ)
  have hb : BddBelow (h '' s) := by
    refine ⟨-1 / δ, ?_⟩
    rintro _ ⟨y, _, rfl⟩
    exact le_max_right ..
  obtain ⟨_, ⟨x, hx, rfl⟩, hx'⟩ :=
    exists_lt_of_csInf_lt (hs.image h) (lt_add_of_pos_right _ hδ)
  refine ⟨x, hx, fun y hy => ?_⟩
  exact (le_max_left ..).trans
    (hx'.le.trans (add_le_add_left (csInf_le hb ⟨y, hy, rfl⟩) _))

private theorem reads_bound {a : K} {x δ : Hy ℝ} (hx : Reads a x)
    (hδ : Reads (0:K) δ) (hp : Ev (0 < δ)) :
    Reads a (max x (-1 / δ) + δ) := by
  have : Reads a (max x (-1 / δ)) := by
    have h1 : Reads (-1:K) (-1) := .neg .one
    apply hx.congr
    filter_upwards [hp, h1.ev_lt (hx.mul hδ) (by simp)] with i hi h
    exact (max_eq_left ((div_le_iff₀ hi).mpr h.le)).symm
  simpa only [add_zero] using this.add hδ

/--
Given compact `t`, there is an algorithm (choice-based) on raw data: input
a model for the scalar objective, get a representative of a minimizer.

It can also be used with parameters and only pointwise model assumptions.
-/
theorem exists_algo {t : Set Y} (ht : CompactZ t) (hne : t.Nonempty) :
    ∃ α : Hy ((S → ℝ) → S),
      ∀ {f : Y → K} {g : Hy (S → ℝ)}, ModelsOn f g t →
      ∃ y ∈ t, IsMinOn f t y ∧ Reads y (α g) := by
  obtain ⟨u, hu⟩ := ht
  have hne' : Ev u.Nonempty := by
    obtain ⟨y, hy⟩ := hne
    obtain ⟨x,hx,_⟩ := hu.complete hy
    exact hx.mono (fun h => ⟨_, h⟩)
  obtain ⟨δ,hδ,hp⟩ := exists_error
  have h : Ev (∃ α : (S → ℝ) → S, ∀ g,
      α g ∈ u ∧ ∀ z ∈ u, g (α g) ≤ max (g z) (-1 / δ) + δ) := by
    filter_upwards [hne',hp] with i hi hi'
    exact Classical.axiomOfChoice fun g => near_min hi g hi'
  obtain ⟨α,hα⟩ := ev_exists.mp h
  refine ⟨α, fun {f g} hg => ?_⟩
  obtain ⟨y,hy,ry⟩ := hu.sound (x := α g) (hα.mono (fun h => (h g).1))
  refine ⟨y,hy,?_,ry⟩
  intro y' hy'
  obtain ⟨z,hz,rz⟩ := hu.complete hy'
  exact (hg hy ry).le (reads_bound (hg hy' rz) hδ hp)
    ((hα.and hz).mono fun h => (h.1 g).2 _ h.2)

end CompactSelection

namespace LiftsOn

variable {s : Set X} {t : Set Y} {f : X → Y → K}

/-- Liftable optimizer output, given that all optimizers give the same output.
Here the last hypothesis asks for lifting `g x` as a function of **both**
arguments (on the optimizer graph). It is thus suitable even for observation
maps only liftable along that graph. -/
theorem min_output {Z T : Type} [Reps Z T] {g : X → Z}
    (hf : LiftsOn (Function.uncurry f) (s ×ˢ t))
    (ht : CompactZ t) (hne : t.Nonempty)
    (hout : LiftsOn (fun p : X × Y => g p.1)
      {p | p.1 ∈ s ∧ p.2 ∈ t ∧ IsMinOn (f p.1) t p.2}) :
    LiftsOn g s := by
  obtain ⟨α,hα⟩ := CompactSelection.exists_algo ht hne
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hout
  refine ⟨fun u => b (u, α fun v => a (u,v)), fun x hx u hu => ?_⟩
  obtain ⟨y,hy,hm,r⟩ := hα (f := f x) (g := fun v => a (u,v))
    (fun y hy _ hv => ha (a := (x,y)) ⟨hx,hy⟩ (.pair hu hv))
  exact hb (a := (x,y)) ⟨hx,hy,hm⟩ (.pair hu r)

/-- Unique minimizer. -/
theorem argmin {g : X → Y}
    (hf : LiftsOn (Function.uncurry f) (s ×ˢ t))
    (ht : CompactZ t) (hne : t.Nonempty)
    (hg : ∀ x ∈ s, ∀ y ∈ t, IsMinOn (f x) t y → y = g x) :
    LiftsOn g s := by
  refine hf.min_output ht hne ⟨Prod.snd, ?_⟩
  intro p hp _ hu
  change Reads (g p.1) _
  rw [← hg p.1 hp.1 p.2 hp.2.1 hp.2.2]
  exact hu.snd

/-- Liftable output of a solve, given some zero at each parameter.
The output liftability hypothesis is only along the solution graph (see
`min_output`). -/
theorem solve_output {Z T : Type} [Reps Z T] [Nonempty T] {g : X → Z}
    (hf : LiftsOn (Function.uncurry f) (s ×ˢ t))
    (ht : CompactZ t)
    (hex : ∀ x ∈ s, ∃ y ∈ t, f x y = 0)
    (hout : LiftsOn (fun p : X × Y => g p.1)
      {p | p.1 ∈ s ∧ p.2 ∈ t ∧ f p.1 p.2 = 0}) :
    LiftsOn g s := by
  by_cases hs : s.Nonempty
  · have hne : t.Nonempty :=
      let ⟨x,hx⟩ := hs
      let ⟨_,hy,_⟩ := hex x hx
      ⟨_,hy⟩
    obtain ⟨a,ha⟩ := hf
    obtain ⟨b,hb⟩ := hout
    refine min_output (f := fun x y => |f x y|)
      ⟨fun p => |a p|, fun _ hp _ hu => (ha hp hu).abs⟩ ht hne
      ⟨b, fun p hp => hb ⟨hp.1,hp.2.1,?_⟩⟩
    obtain ⟨y,hy,e⟩ := hex p.1 hp.1
    have le : |f p.1 p.2| ≤ |f p.1 y| := hp.2.2 hy
    rwa [e, abs_zero, abs_nonpos_iff] at le
  · exact ⟨fun _ => Classical.ofNonempty, fun x hx => (hs ⟨x,hx⟩).elim⟩

/-- Unique zero. -/
theorem solve [Nonempty S] {g : X → Y}
    (hf : LiftsOn (Function.uncurry f) (s ×ˢ t))
    (ht : CompactZ t)
    (hg : Set.MapsTo g s t)
    (hu : ∀ x ∈ s, ∀ y ∈ t, f x y = 0 ↔ y = g x) :
    LiftsOn g s := by
  refine hf.solve_output ht
    (fun x hx => ⟨_,hg hx,(hu _ hx _ (hg hx)).mpr rfl⟩)
    ⟨Prod.snd, ?_⟩
  intro p hp _ h
  change Reads (g p.1) _
  rw [← (hu p.1 hp.1 p.2 hp.2.1).mp hp.2.2]
  exact h.snd

end LiftsOn

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
