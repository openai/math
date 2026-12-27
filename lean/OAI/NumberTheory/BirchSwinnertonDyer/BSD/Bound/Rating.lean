module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic

/-!
# Strict selection for ordinary tame data

Suppose a lifting problem over a space of stars, possibly stratified,
can be solved in families. We want to make choices of splittings or
gauges **pointwise** that still give tame families. The input families
are controlled by countably many scores (e.g. log of bounds on
derivatives of order `m`). The desired output control, at polynomial
parameters, should be characterized by an estimate with a single
natural number as witness (e.g. a uniform degree bound).

Then a diagonal argument works; in fact we obtain a selector that does
not even depend on the stratum, and improves linear to polynomial
control hypotheses on input families.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

/-- Predicate on families. -/
abbrev Requirement (α : Type*) := ∀ {I : Type}, (I → ℝ) → (I → α) → Prop

/-- Good families are specified by countably many increasing sets of
points with sizes (`ok`); a family is good iff one set works uniformly. -/
structure Counted {α : Type*} (G : Requirement α) : Prop where
  mono : ∀ {I} {u v : I → ℝ} {x}, G u x → Poly v u → G v x
  tests : ∃ ok : ℕ → ℝ → α → Prop,
    (∀ ⦃n m u v x⦄, ok n u x → n ≤ m → |u| ≤ |v| → ok m v x) ∧
    (∀ {I} (u : I → ℝ) x, G u x ↔ ∃ n, ∀ i, ok n (u i) (x i))

namespace Counted

variable {α β : Type*} {G H : Requirement α}

theorem comp (h : Counted G) (f : β → α) :
    Counted (fun u x => G u (fun i => f (x i))) where
  mono h' := h.mono h'
  tests := by
    obtain ⟨ok,hmono,hiff⟩ := h.tests
    exact ⟨fun n u x => ok n u (f x), fun _ _ _ _ _ hi => hmono hi, fun _ _ => hiff ..⟩

theorem congr (h : Counted G)
    (hiff : ∀ {I} (u : I → ℝ) x, G u x ↔ H u x) : Counted H := by
  have : @G = @H := by funext I u x; exact propext (hiff u x)
  rwa [← this]

theorem and (h : Counted G) (k : Counted H) :
    Counted (fun u x => G u x ∧ H u x) where
  mono h' k' := ⟨h.mono h'.1 k', k.mono h'.2 k'⟩
  tests := by
    obtain ⟨ok,hmono,hiff⟩ := h.tests
    obtain ⟨ok',hmono',hiff'⟩ := k.tests
    refine ⟨fun n u x => ok n u x ∧ ok' n u x, fun _ _ _ _ _ hi e e' =>
      ⟨hmono hi.1 e e', hmono' hi.2 e e'⟩, fun u x => ?_⟩
    rw [hiff, hiff']
    constructor
    · rintro ⟨⟨n,hn⟩,m,hm⟩
      exact ⟨max n m, fun i =>
        ⟨hmono (hn i) (le_max_left ..) le_rfl, hmono' (hm i) (le_max_right ..) le_rfl⟩⟩
    · rintro ⟨n,hn⟩
      exact ⟨⟨n,fun i => (hn i).1⟩,n,fun i => (hn i).2⟩

/-- Requirement tested jointly on entries. -/
theorem entries (h : Counted G) {ι : β → Type} (f : ∀ b, ι b → α) :
    Counted (fun {I} u x => G (fun ij : Σ i : I, ι (x i) => u ij.1)
      (fun ij => f (x ij.1) ij.2)) where
  mono h' k := h.mono h' (k.comp _)
  tests := by
    obtain ⟨ok,hmono,hiff⟩ := h.tests
    refine ⟨fun n u x => ∀ j, ok n u (f x j),
      fun _ _ _ _ _ hi e e' j => hmono (hi j) e e', fun u x => ?_⟩
    simp [hiff, Sigma.forall]

theorem restrict (h : Counted G) (p : α → Prop) :
    Counted (fun {I} u x => G (fun i : {i : I // p (x i)} => u i) (fun i => x i)) where
  mono h' k := h.mono h' (k.comp _)
  tests := by
    obtain ⟨ok,hmono,hiff⟩ := h.tests
    refine ⟨fun n u x => p x → ok n u x,
      fun _ _ _ _ _ hi e e' j => hmono (hi j) e e', fun u x => ?_⟩
    simp [hiff]

theorem poly : Counted (fun u x => Poly u x) where
  mono := Poly.mono
  tests := by
    refine ⟨fun n u x => |x| ≤ (2+|u|)^n, fun n m u v x h e e' => h.trans ?_,
      fun u x => ?_⟩
    · exact (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl e') n).trans
        (pow_le_pow_right₀ (by linarith [abs_nonneg v]) e)
    · constructor
      · rintro ⟨P,h⟩
        obtain ⟨n,hn⟩ := P.power
        exact ⟨n, fun i => (h i).trans (hn _ (abs_nonneg _))⟩
      · rintro ⟨n,h⟩
        exact ⟨(Growth.const 2 + Growth.id)^n, fun i => by simpa using h i⟩

theorem moderate : Counted (fun u x => Moderate u x) := poly.comp ell

end Counted

/-- Countable family of scores controlling inputs. -/
abbrev Rating (α : Type*) := ℕ → α → ℝ

abbrev DepRequirement {α : Type*} (β : α → Type*) :=
  ∀ {I : Type}, (I → ℝ) → (x : I → α) → (∀ i, β (x i)) → Prop

abbrev DepCounted {α : Type*} {β : α → Type*} (G : DepRequirement β) : Prop :=
  Counted (fun u (x : _ → Sigma β) => G u (fun i => (x i).1) (fun i => (x i).2))

namespace Rating

variable {α : Type*} {β : α → Type*} (R : Rating α) (G : DepRequirement β)

private def scan : ℕ → α → ℝ
  | 0, _ => 0
  | n+1, x => max (scan n x) |R n x|

private theorem scan_mono (x : α) : Monotone (fun n => scan R n x) :=
  monotone_nat_of_le_succ (fun _ => le_max_left ..)

private theorem scan_nonneg (n : ℕ) (x : α) : 0 ≤ scan R n x :=
  scan_mono R x (Nat.zero_le n)

private theorem lin_scan (x : ℕ → α) (n : ℕ) :
    Lin (fun i => scan R i (x i)) (fun i => R n (x i)) := by
  obtain ⟨C,hC⟩ := ((Set.finite_Iic n).image (fun i => |R n (x i)|)).bddAbove
  refine ((Lin.refl _).max (Lin.const _ C)).of_le' fun i => ?_
  rcases lt_or_ge n i with h|h
  · exact le_max_of_le_left ((le_max_right ..).trans (scan_mono R (x i) h))
  · exact le_max_of_le_right (hC ⟨i,h,rfl⟩)

private theorem poly_scan {I : Type} {u : I → ℝ} {x : I → α}
    (h : ∀ n, Poly u (fun i => R n (x i))) (n : ℕ) :
    Poly u (fun i => scan R n (x i)) := by
  induction n with
  | zero => exact Poly.const ..
  | succ n ih => exact ih.max (h n).abs

private theorem exists_min (x : α) (hne : Nonempty (β x)) :
    ∃ y : β x, ∀ (h : DepCounted G) n,
      (∃ z, h.tests.choose n (scan R n x) ⟨x,z⟩) →
      h.tests.choose n (scan R n x) ⟨x,y⟩ := by
  classical
  by_cases h : DepCounted G
  · by_cases h' : ∃ n z, h.tests.choose n (scan R n x) ⟨x,z⟩
    · obtain ⟨y,hy⟩ := Nat.find_spec h'
      refine ⟨y,fun _ n hn => h.tests.choose_spec.1 hy (Nat.find_min' h' hn) ?_⟩
      simpa only [abs_of_nonneg (scan_nonneg ..)] using scan_mono R x (Nat.find_min' h' hn)
    · exact ⟨hne.some, fun _ n hn => (h' ⟨n,hn⟩).elim⟩
  · exact ⟨hne.some, fun hh => (h hh).elim⟩

/-- Strict selector for a lifting problem. Encode any pointwise
condition as part of `β`. -/
@[no_expose] noncomputable def select (x : α) (hne : Nonempty (β x)) : β x :=
  (exists_min R G x hne).choose

/-- If the lifting problem is solvable for all score-linearly
controlled sequences in a family, the strict selector works on that
family provided its scores are polynomially controlled. -/
theorem select_spec (h : DepCounted G) {I : Type} {u : I → ℝ} {x : I → α}
    (hx : ∀ n, Poly u (fun i => R n (x i)))
    (lift : ∀ (r : ℕ → I) (v : ℕ → ℝ), (∀ n, Lin v (fun j => R n (x (r j)))) →
      ∃ y, G v (fun j => x (r j)) y)
    (hne : ∀ i, Nonempty (β (x i))) : G u x (fun i => R.select G (x i) (hne i)) := by
  have hex : ∃ n, ∀ i, ∃ z,
      h.tests.choose n (scan R n (x i)) ⟨x i,z⟩ := by
    by_contra! hh
    choose r hr using hh
    obtain ⟨y,hy⟩ := lift r _ (lin_scan R _)
    obtain ⟨n,hn⟩ := (h.tests.choose_spec.2 _ (fun j => ⟨x (r j),y j⟩)).mp hy
    exact hr n (y n) (hn n)
  obtain ⟨n,hn⟩ := hex
  exact h.mono (x := fun i => ⟨x i,R.select G (x i) (hne i)⟩)
    ((h.tests.choose_spec.2 ..).mpr ⟨n, fun i =>
      (exists_min R G _ (hne i)).choose_spec h n (hn i)⟩) (poly_scan R hx n)

end Rating

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
