module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.Defs
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.RigidBase

/-!
# Transfer of finite geometry to compactified momenta

The rigid approximation filter `P.rigid` on the plane remembers about a momentum `P` not
just each finite tuple of linear coordinates approximately, but all its comparisons with
real numbers (including equalities). In `RigidBase`, finite-dimensionality implies this
filter is nontrivial. Moreover when `P + Q = R` in the closed-relation sense, they admit
joint rigid realizations as well (`SumsTo.realize`).
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace
open Filter Topology

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum

open RigidApprox

/-- Rigid approximation of a momentum `P` by points in the plane. -/
def rigid (P : Momentum) : Filter Plane :=
  approx (fun u x ↦ (of x).coord u) P.coord

theorem tendsto_rigid_iff {α : Type*} {l : Filter α} {f : α → Plane} {P : Momentum} :
    Tendsto f l P.rigid ↔
      ∀ u, Tendsto (fun x ↦ (of (f x)).coord u) l (atValue (P.coord u)) :=
  tendsto_approx

theorem tendsto_rigid_coord (P : Momentum) (u : Plane) :
    Tendsto (fun x ↦ (of x).coord u) P.rigid (atValue (P.coord u)) :=
  tendsto_rigid_iff.mp tendsto_id u

/-- Rigid approximation strengthens ordinary approximation. -/
theorem tendsto_rigid_of (P : Momentum) : Tendsto of P.rigid (𝓝 P) :=
  tendsto_subtype_rng.mpr (tendsto_pi_nhds.mpr fun u ↦
    (P.tendsto_rigid_coord u).mono_right (atValue_le _))

private theorem exists_tendsto_range {α X : Type*} [TopologicalSpace X] {f : α → X} {x : X}
    (h : x ∈ closure (Set.range f)) : ∃ l, l.NeBot ∧ Tendsto f l (𝓝 x) := by
  refine ⟨comap f (𝓝 x), comap_neBot_iff.mpr fun u hu ↦ ?_, tendsto_comap⟩
  obtain ⟨_, hy, y, rfl⟩ := mem_closure_iff_nhds.mp h u hu
  exact ⟨y, hy⟩

instance rigid_neBot (P : Momentum) : P.rigid.NeBot := by
  obtain ⟨l, _, hl⟩ := exists_tendsto_range P.prop
  exact approx_neBot (innerₗ Plane) (x := id) (l := l) (tendsto_pi_nhds.mp hl)

/-- On a finite momentum the filter imposes exact equality. -/
theorem rigid_of (x : Plane) : (of x).rigid = pure x := by
  have h : ∀ᶠ y in (of x).rigid, ∀ i : Fin 2, y i = x i := by
    refine eventually_all.mpr fun i ↦ ?_
    let u : Plane := EuclideanSpace.single i 1
    filter_upwards [(tendsto_rigid_coord (of x) u).eventually (eventually_eq ⟪u,x⟫)] with y hy
    change (↑⟪u,y⟫ : EReal) = ↑⟪u,x⟫ at hy
    simpa [u, EuclideanSpace.inner_single_left] using hy
  apply (rigid_neBot _).le_pure_iff.mp
  rw [le_pure_iff]
  change ∀ᶠ y in (of x).rigid, y = x
  exact h.mono fun _ hy ↦ by ext i; exact hy i

/-- Simultaneous rigid approximation for a family of linear images. -/
theorem exists_tendsto_rigid_family {E I : Type*}
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (f : I → E →ₗ[ℝ] Plane) {l : Filter E} [l.NeBot] {P : I → Momentum}
    (h : ∀ i, Tendsto (fun x ↦ of (f i x)) l (𝓝 (P i))) :
    ∃ m : Filter E, m.NeBot ∧ ∀ i, Tendsto (f i) m (P i).rigid := by
  let obs (k : I × Plane) : E →ₗ[ℝ] ℝ := (innerₗ Plane k.2).comp (f k.1)
  refine ⟨approx (fun k x ↦ ↑(obs k x)) (fun k ↦ (P k.1).coord k.2),
    approx_neBot obs (x := id) (l := l) (fun k ↦ ?_), fun i ↦ tendsto_rigid_iff.mpr (fun u ↦ ?_)⟩
  · exact tendsto_pi_nhds.mp (tendsto_subtype_rng.mp (h k.1)) k.2
  · exact tendsto_obs (fun k x ↦ ↑(obs k x)) _ (i,u)

/-- Simultaneous rigid approximation of summands and sum. -/
theorem SumsTo.exists_tendsto_rigid {P Q R : Momentum} (h : SumsTo P Q R) :
    ∃ l : Filter (Plane × Plane), l.NeBot ∧
      Tendsto Prod.fst l P.rigid ∧ Tendsto Prod.snd l Q.rigid ∧
      Tendsto (fun p ↦ p.1 + p.2) l R.rigid := by
  let f := LinearMap.fst ℝ Plane Plane
  let g := LinearMap.snd ℝ Plane Plane
  obtain ⟨l, hl, hnet⟩ := exists_tendsto_range h
  rw [nhds_prod_eq, nhds_prod_eq] at hnet
  let tri {α : Type} (a b c : α) : Option Bool → α
    | some false => a
    | some true => b
    | none => c
  have ht : ∀ i, Tendsto (fun x ↦ of (tri f g (f + g) i x)) l (𝓝 (tri P Q R i)) := by
    rintro (_ | (_ | _))
    · exact hnet.snd.snd
    · exact hnet.fst
    · exact hnet.snd.fst
  obtain ⟨m, hm, hm'⟩ := exists_tendsto_rigid_family _ ht
  exact ⟨m, hm, hm' (some false), hm' (some true), hm' none⟩

/-- Simultaneous realization of predicates true in rigid approximation. -/
theorem SumsTo.realize {P Q R : Momentum} (h : SumsTo P Q R) {p q r : Plane → Prop}
    (hp : ∀ᶠ x in P.rigid, p x) (hq : ∀ᶠ y in Q.rigid, q y) (hr : ∀ᶠ z in R.rigid, r z) :
    ∃ x y : Plane, p x ∧ q y ∧ r (x + y) := by
  obtain ⟨l, _, hf, hg, hs⟩ := h.exists_tendsto_rigid
  obtain ⟨⟨x,y⟩, hxy⟩ :=
    ((hf.eventually hp).and ((hg.eventually hq).and (hs.eventually hr))).exists
  exact ⟨x, y, hxy⟩

/-- A predicate whose truth is stable under rigid approximation. -/
def Stable (p : Momentum → Prop) : Prop :=
  ∀ P : Momentum, ∀ᶠ x in P.rigid, p (of x) ↔ p P

namespace Stable

variable {p q : Momentum → Prop}

theorem eventually {P : Momentum} (h : Stable p) (hp : p P) :
    ∀ᶠ x in P.rigid, p (of x) :=
  (h P).mono fun _ hx ↦ hx.mpr hp

/-- For a stable predicate, universal truth can be checked on the plane. -/
theorem lift (h : Stable p) (hp : ∀ x : Plane, p (of x)) (P : Momentum) : p P := by
  obtain ⟨x, hx⟩ := (h P).exists
  exact hx.mp (hp x)

theorem const (r : Prop) : Stable (fun _ ↦ r) :=
  fun _ ↦ .of_forall fun _ ↦ .rfl

theorem congr (h : Stable p) (hpq : ∀ P, p P ↔ q P) : Stable q := by
  rwa [← show p = q from funext fun P ↦ propext (hpq P)]

theorem not (h : Stable p) : Stable (fun P ↦ ¬ p P) :=
  fun P ↦ (h P).mono fun _ hx ↦ _root_.not_congr hx

theorem and (hp : Stable p) (hq : Stable q) : Stable (fun P ↦ p P ∧ q P) :=
  fun P ↦ ((hp P).and (hq P)).mono fun _ h ↦ _root_.and_congr h.1 h.2

theorem or (hp : Stable p) (hq : Stable q) : Stable (fun P ↦ p P ∨ q P) :=
  fun P ↦ ((hp P).and (hq P)).mono fun _ h ↦ _root_.or_congr h.1 h.2

theorem imp (hp : Stable p) (hq : Stable q) : Stable (fun P ↦ p P → q P) :=
  fun P ↦ ((hp P).and (hq P)).mono fun _ h ↦ _root_.imp_congr h.1 h.2

theorem iff (hp : Stable p) (hq : Stable q) : Stable (fun P ↦ (p P ↔ q P)) :=
  fun P ↦ ((hp P).and (hq P)).mono fun _ h ↦ _root_.iff_congr h.1 h.2

theorem all {ι : Sort*} [Finite ι] {r : ι → Momentum → Prop}
    (h : ∀ i, Stable (r i)) : Stable (fun P ↦ ∀ i, r i P) :=
  fun P ↦ (eventually_all.mpr (fun i ↦ h i P)).mono fun _ hx ↦ forall_congr' hx

theorem ex {ι : Sort*} [Finite ι] {r : ι → Momentum → Prop}
    (h : ∀ i, Stable (r i)) : Stable (fun P ↦ ∃ i, r i P) :=
  fun P ↦ (eventually_all.mpr (fun i ↦ h i P)).mono fun _ hx ↦ exists_congr hx

theorem ball {ι : Type*} (s : Finset ι) {r : ι → Momentum → Prop}
    (h : ∀ i ∈ s, Stable (r i)) : Stable (fun P ↦ ∀ i ∈ s, r i P) :=
  (all (fun i : s ↦ h i i.prop)).congr (fun _ ↦ Subtype.forall)
end Stable

/-- An observable whose comparisons to ordinary real numbers are stable.
Examples include linear coordinates and polytopal support functions. -/
structure StableObs (f : Momentum → EReal) : Prop where
  le (x : ℝ) : Stable (fun P ↦ f P ≤ ↑x)
  ge (x : ℝ) : Stable (fun P ↦ ↑x ≤ f P)

theorem stableObs_coord (u : Plane) : StableObs (fun P ↦ P.coord u) where
  le x P :=
    ((P.tendsto_rigid_coord u).eventually (eventually_cmp _ x)).mono (fun _ hx ↦ hx.1)
  ge x P :=
    ((P.tendsto_rigid_coord u).eventually (eventually_cmp _ x)).mono (fun _ hx ↦ hx.2)

theorem stableObs_s : StableObs s := stableObs_coord _
theorem stableObs_r : StableObs r := stableObs_coord _

namespace StableObs

variable {f g : Momentum → EReal}

theorem lt (h : StableObs f) (x : ℝ) : Stable (fun P ↦ f P < ↑x) :=
  (h.ge x).not.congr (fun _ ↦ not_le)

theorem gt (h : StableObs f) (x : ℝ) : Stable (fun P ↦ ↑x < f P) :=
  (h.le x).not.congr (fun _ ↦ not_le)

theorem eq (h : StableObs f) (x : ℝ) : Stable (fun P ↦ f P = ↑x) :=
  ((h.le x).and (h.ge x)).congr (fun _ ↦ le_antisymm_iff.symm)

theorem const (y : EReal) : StableObs (fun _ ↦ y) where
  le _ := Stable.const _
  ge _ := Stable.const _

theorem congr (h : StableObs f) (hfg : ∀ P, f P = g P) : StableObs g := by
  rwa [← funext hfg]

theorem max (hf : StableObs f) (hg : StableObs g) : StableObs (fun P ↦ max (f P) (g P)) where
  le x := ((hf.le x).and (hg.le x)).congr (fun _ ↦ max_le_iff.symm)
  ge x := ((hf.ge x).or (hg.ge x)).congr (fun _ ↦ le_max_iff.symm)

theorem min (hf : StableObs f) (hg : StableObs g) : StableObs (fun P ↦ min (f P) (g P)) where
  le x := ((hf.le x).or (hg.le x)).congr (fun _ ↦ min_le_iff.symm)
  ge x := ((hf.ge x).and (hg.ge x)).congr (fun _ ↦ le_min_iff.symm)

theorem finset_sup {ι : Type*} (s : Finset ι) {f : ι → Momentum → EReal}
    (h : ∀ i ∈ s, StableObs (f i)) : StableObs (fun P ↦ s.sup (fun i ↦ f i P)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sup_empty]; exact const _
  | @insert i s hi ih =>
    simp only [Finset.sup_insert]
    exact (h i (by simp)).max (ih fun j hj ↦ h _ (by simp [hj]))

theorem finset_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {f : ι → Momentum → EReal}
    (h : ∀ i ∈ s, StableObs (f i)) : StableObs (fun P ↦ s.sup' hs (fun i ↦ f i P)) :=
  (finset_sup s h).congr fun _ ↦ (Finset.sup'_eq_sup _ _).symm

end StableObs

/-- Comparison of an inner product against a real threshold in rigid approximation. -/
theorem eventually_inner_le_iff (P : Momentum) (u : Plane) (b : ℝ) :
    ∀ᶠ x in P.rigid, ⟪u,x⟫ ≤ b ↔ P.coord u ≤ ↑b :=
  ((stableObs_coord u).le b P).mono fun _ h ↦ EReal.coe_le_coe_iff.symm.trans h

/-- Comparison of an inner product against a real threshold in rigid approximation. -/
theorem eventually_inner_ge_iff (P : Momentum) (u : Plane) (b : ℝ) :
    ∀ᶠ x in P.rigid, b ≤ ⟪u,x⟫ ↔ ↑b ≤ P.coord u :=
  ((stableObs_coord u).ge b P).mono fun _ h ↦ EReal.coe_le_coe_iff.symm.trans h

end OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum
