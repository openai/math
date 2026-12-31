module

public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Algebra.Ring.Idempotent

/-!
# Masks and clocks
Paper 2 (forms), fc:fm:pack and fc:fm:clock.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms

open MeasureTheory Set

/-- Lebesgue probability on the unit interval (on ambient ℝ). -/
def probability : Measure ℝ := StieltjesFunction.id.measure.restrict (Ioc 0 1)

instance : IsProbabilityMeasure probability :=
  ⟨by simp [probability, StieltjesFunction.measure_Ioc]⟩

/-- Events. Use Borel representatives, imposing measure-zero relations via `Mask.null`. -/
abbrev Event := {s : Set ℝ // MeasurableSet s}

/-- Volume of an event. -/
def mass (s : Event) : ℝ := probability.real s.val

theorem mass_nonneg (s : Event) : 0 ≤ mass s := measureReal_nonneg

/-- Boolean hom into idempotents. -/
structure Mask (R : Type) [CommRing R] where
  toFun : Event → R
  inf (s t : Event) : toFun (s ⊓ t) = toFun s * toFun t
  compl (s : Event) : toFun sᶜ = 1 - toFun s
  null {s : Event} (h : mass s = 0) : toFun s = 0

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

namespace Mask

instance : CoeFun (Mask R) (fun _ => Event → R) := ⟨toFun⟩

variable (m : Mask R)

@[ext]
theorem ext (n : Mask R) (h : ∀ s, m s = n s) : m = n := by
  cases m; cases n; simp only [mk.injEq]
  exact funext h

theorem idempotent (s) : IsIdempotentElem (m s) :=
  (m.inf s s).symm.trans (by rw [inf_idem])

@[simp] theorem bot : m ⊥ = 0 := m.null (show probability.real ∅ = _ by simp)

@[simp] theorem top : m ⊤ = 1 := by rw [← compl_bot, m.compl, bot, sub_zero]

/-- Restrict scalars (affine pullback). -/
def map (f : R →+* S) : Mask S where
  toFun s := f (m s)
  inf s t := by rw [m.inf, map_mul]
  compl s := by rw [m.compl, map_sub, map_one]
  null h := by rw [m.null h, map_zero]

theorem map_apply (f : R →+* S) (s) : m.map f s = f (m s) := rfl

/--
Packing. We test on disjoint sequences with reindexing/repetitions and blank allowed.
Equivalently, for countable ι test just partitions indexed by `Option ι`:
group events by label (the cost sum is unchanged), adding blank on leftovers;
then use monotonicity of mask idempotents to restrict to each event.
Conversely one can list that partition with empty events as padding.
Events can be taken actually disjoint, not just modulo null sets.
-/
def Packs {ι : Type} (x : ι → R) (c : ι → ℝ) : Prop :=
  (∀ i, 1 ≤ c i) ∧
  ∀ (s : ℕ → Event) (l : ℕ → Option ι), (Pairwise fun i j => Disjoint (s i) (s j)) →
    Summable (fun n => mass (s n) * (l n).elim 1 c) →
    ∃ a : R, ∀ n, m (s n) * a = m (s n) * (l n).elim 0 x

/-- Packing with unspecified (finite) costs. -/
def Packable {ι : Type} (x : ι → R) : Prop := ∃ c, m.Packs x c

variable {m} {ι κ : Type} {x : ι → R} {c : ι → ℝ}

theorem Packs.map (h : m.Packs x c) (f : R →+* S) : (m.map f).Packs (fun i => f (x i)) c := by
  refine ⟨h.1, fun s l hd hs => ?_⟩
  obtain ⟨a, ha⟩ := h.2 s l hd hs
  refine ⟨f a, fun n => ?_⟩
  rw [map_apply, ← map_mul, ha n, map_mul]
  cases l n
  · rw [Option.elim_none, Option.elim_none, map_zero]
  · rfl

theorem Packable.map (h : m.Packable x) (f : R →+* S) : (m.map f).Packable (fun i => f (x i)) :=
  ⟨_, h.choose_spec.map f⟩

theorem Packs.comp (h : m.Packs x c) (g : κ → ι) : m.Packs (x ∘ g) (c ∘ g) := by
  refine ⟨fun i => h.1 _, fun s l hd hs => ?_⟩
  have hmap {A : Type} (a : A) (f : ι → A) (n : ℕ) :
      ((l n).map g).elim a f = (l n).elim a (f ∘ g) := by cases l n <;> rfl
  simpa only [hmap] using h.2 s (fun n => (l n).map g) hd (by simpa only [hmap])

theorem Packable.comp (h : m.Packable x) (g : κ → ι) : m.Packable (x ∘ g) :=
  ⟨_, h.choose_spec.comp g⟩

end Mask

/-- The tests of a clock. Index n represents the manuscript's n+1. -/
def Thin (s : ℕ → Event) : Prop :=
  Antitone s ∧ ∀ n, mass (s n) ≤ (1/2 : ℝ) ^ (n + 1)

/-- The equations of a detector. -/
def Detects (m : Mask R) (a b : R) (s : ℕ → Event) (w : R) (z : ℕ → R) : Prop :=
  ∀ n, m (s n) * (1 - b * w) = m (s n) * (a ^ (n + 1) * z n)

theorem Detects.map {m : Mask R} {a b : R} {s : ℕ → Event} {w : R} {z : ℕ → R}
    (h : Detects m a b s w z) (f : R →+* S) :
    Detects (m.map f) (f a) (f b) s (f w) (fun i => f (z i)) := by
  intro n
  simpa only [Mask.map_apply, map_mul, map_sub, map_pow, map_one] using congrArg f (h n)

/-- Clock. Enumerate loci externally; `r` will additionally be subject to vanishing
requirements. We work with the component relation without vanishing requirements;
along any path of clocks the vanishing loci are the same by mutual power divisibility. -/
@[ext]
structure Clock (R : Type) [CommRing R] where
  mask : Mask R
  r : ℕ → R
  detects {p q : ℕ} (hpq : p ≠ q) {s} (hs : Thin s) :
    ∃ w z, Detects mask (r p) (r q) s w z

namespace Clock

variable (x y : Clock R)

/-- Transfer condition. -/
structure Transfers : Prop where
  dvd (p : ℕ) :
    ∃ (a : ℕ) (b : R), 0 < a ∧ y.r p ^ a = x.r p * b ∧ x.mask.Packable (fun n : ℕ => b ^ n)
  detects {p q : ℕ} (hpq : p ≠ q) {s} (hs : Thin s) :
    ∃ w z, Detects y.mask (y.r p) (y.r q) s w z ∧
      x.mask.Packable (fun n : ℕ => w ^ n) ∧ x.mask.Packable z

/-- Undirected edge on clocks. -/
def Edge : Prop := x.Transfers y ∧ y.Transfers x

/-- Same connected component. -/
abbrev Path : Prop := Relation.ReflTransGen Edge x y

/-- Pullback of clocks. -/
def map (f : R →+* S) : Clock S where
  mask := x.mask.map f
  r p := f (x.r p)
  detects hpq _ hs := by
    obtain ⟨_, _, h⟩ := x.detects hpq hs
    exact ⟨_, _, h.map f⟩

@[simp] theorem map_id : x.map (RingHom.id R) = x := rfl

theorem map_comp (f : R →+* S) (g : S →+* T) :
    x.map (g.comp f) = (x.map f).map g := rfl

variable {x y}

theorem Edge.symm (h : x.Edge y) : y.Edge x := ⟨h.2, h.1⟩

theorem Path.symm (h : x.Path y) : y.Path x := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact .head h.symm ih

theorem Transfers.map (h : x.Transfers y) (f : R →+* S) : (x.map f).Transfers (y.map f) where
  dvd p := by
    obtain ⟨a, b, hpos, he, hb⟩ := h.dvd p
    refine ⟨a, f b, hpos, ?_, ?_⟩
    · simpa only [map_mul, map_pow] using! congrArg f he
    · simpa only [map_pow] using! hb.map f
  detects hpq _ hs := by
    obtain ⟨_, _, he, hw, hz⟩ := h.detects hpq hs
    exact ⟨_, _, he.map f, by simpa only [map_pow] using! hw.map f, hz.map f⟩

theorem Edge.map (h : x.Edge y) (f : R →+* S) : (x.map f).Edge (y.map f) :=
  ⟨h.1.map f, h.2.map f⟩

theorem Path.map (h : x.Path y) (f : R →+* S) : (x.map f).Path (y.map f) := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact .tail ih (h.map f)

end Clock
end OAI.NumberTheory.Langlands.FundamentalCurve.Forms
