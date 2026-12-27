module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Lens
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Raw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SPlace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Entry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Height

/-!
# Site for raw arithmetic performances

Change primary within one site (for exact sequences etc.). `list` gives
a finite menu used for taking maxima of costs. `Admits` means being on
the list, and good reduction outside the punctured places.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect

open Common

theorem guard_two {s : Set Nat.Primes} (h : Guarded s) :
    (⟨2,Nat.prime_two⟩ : Nat.Primes) ∈ s :=
  h.spaced.mem (by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num
    nlinarith [T₀_large])

structure Site where
  S : Finset Nat.Primes
  guard : Guarded S
  list : Finset Primary

namespace Site
variable (p : Site)

/-- Configuration.
Vertices of the place set are a subtype of `Place ℚ`. -/
@[instance_reducible]
def cfg : Cfg where
  height := p.list.sup Primary.height
  T := T₀
  bound := (by norm_num : (10:ℝ) ≤ 10000).trans T₀_large
  V := SPlace ℚ p.S
  nontrivial := ⟨SPlace.arch _, SPlace.rat _ (guard_two p.guard),
    fun e ↦ by cases e⟩

abbrev arch : p.cfg.V := SPlace.arch _

structure Admits (Y : Primary) : Prop where
  mem : Y ∈ p.list
  good : Entry p.S Y

theorem Admits.height_le {p : Site} {Y : Primary} (h : p.Admits Y) :
    Y.height ≤ p.cfg.height :=
  Finset.le_sup (f := Primary.height) h.mem

end Site

variable {S : Finset Nat.Primes}

/-- Extend poles by zero off the punctures. -/
def prolong (a : Wide.Pole (SPlace ℚ S)) : Wide.Pole (Place ℚ) :=
  Finsupp.embDomain (.subtype _) a

@[simp] theorem prolong_val (a : Wide.Pole (SPlace ℚ S)) (v : SPlace ℚ S) :
    prolong a v = a v :=
  Finsupp.embDomain_apply_self (.subtype _) a v

theorem prolong_off (a : Wide.Pole (SPlace ℚ S)) {v : Place ℚ} (h : v ∉ Splaces ℚ S) :
    prolong a v = 0 :=
  _root_.Finsupp.embDomain_of_notMem_range (.subtype _) a v (by rintro ⟨w,rfl⟩; exact h w.property)

@[simp] theorem deg_prolong (a : Wide.Pole (SPlace ℚ S)) :
    Wide.deg (prolong a) = Wide.deg a := by
  simp only [Wide.deg, prolong, Finsupp.sum, Finsupp.support_embDomain,
    Finset.sum_map, Finsupp.embDomain_apply_self]

@[simp] theorem prolong_le_prolong {a b : Wide.Pole (SPlace ℚ S)} :
    prolong a ≤ prolong b ↔ a ≤ b := by
  refine ⟨fun h v ↦ ?_, fun h v ↦ ?_⟩
  · simpa using h v
  by_cases hv : v ∈ Splaces ℚ S
  · change prolong a (⟨v,hv⟩ : SPlace ℚ S) ≤ prolong b (⟨v,hv⟩ : SPlace ℚ S)
    rw [prolong_val, prolong_val]
    exact h _
  rw [prolong_off _ hv, prolong_off _ hv]


theorem exists_prolong (a : Wide.Pole (Place ℚ))
    (ha : ∀ v ∉ Splaces ℚ S, a v = 0) :
    ∃ b : Wide.Pole (SPlace ℚ S), prolong b = a := by
  refine ⟨Finsupp.subtypeDomain _ a, ?_⟩
  ext v
  by_cases hv : v ∈ Splaces ℚ S
  · exact prolong_val (Finsupp.subtypeDomain _ a) ⟨v,hv⟩
  rw [prolong_off _ hv, ha _ hv]

namespace Lens

variable {V : Type} (l : Lens)

def depths (i : ℝ) (a : Wide.Pole V) : Wide.Pole V where
  support := a.support
  toFun v := l.depth i (a v)
  mem_support_toFun v := by simp [l.depth_eq, (l.pos _).ne']

@[simp] theorem depths_val (i) (a : Wide.Pole V) (v) :
    l.depths i a v = l.depth i (a v) := rfl

@[simp] theorem deg_depths (i) (a : Wide.Pole V) :
    Wide.deg (l.depths i a) = l.depth i (Wide.deg a) := by
  change ∑ v ∈ a.support, l.depth i (a v) = l.depth i (∑ v ∈ a.support, a v)
  simp [l.depth_eq, Finset.mul_sum]

@[simp] theorem depths_le_depths (i) {a b : Wide.Pole V} :
    l.depths i a ≤ l.depths i b ↔ a ≤ b :=
  forall_congr' fun _ ↦ l.depth_le_depth i


/-- Pole used to interpret a `high` vertex. -/
def pole (i : ℝ) (a : Wide.Pole (SPlace ℚ S)) : Wide.Pole (Place ℚ) :=
  prolong (l.depths i a)

@[simp] theorem pole_val (i) (a : Wide.Pole (SPlace ℚ S)) (v : SPlace ℚ S) :
    l.pole i a v = l.depth i (a v) :=
  prolong_val _ v

theorem pole_off (i) (a : Wide.Pole (SPlace ℚ S))
    {v : Place ℚ} (h : v ∉ Splaces ℚ S) :
    l.pole i a v = 0 :=
  prolong_off _ h

@[simp] theorem deg_pole (i) (a : Wide.Pole (SPlace ℚ S)) :
    Wide.deg (l.pole i a) = l.depth i (Wide.deg a) := by simp [pole]

@[simp] theorem pole_le_pole (i) {a b : Wide.Pole (SPlace ℚ S)} :
    l.pole i a ≤ l.pole i b ↔ a ≤ b := by simp [pole]

@[simp] theorem pole_nominal (i) (a : Wide.Pole (SPlace ℚ S)) :
    nominal.pole i a = prolong a := rfl

end Lens

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
