module
public import OAI.NumberTheory.HeckeWeil.AR.Rank
import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false

@[expose] public section
noncomputable section
open OAI.NumberTheory.HeckeWeil.AR NNReal Filter Topology

namespace OAI.NumberTheory.BSD

/-- A list of nonnegative charges against targets of type `α`. -/
@[ext] structure Penalty (α : Type*) where
  entries : List (ℝ≥0 × α)

namespace Penalty

variable {α β γ ι : Type*}

instance : Zero (Penalty α) := ⟨⟨[]⟩⟩
instance : Add (Penalty α) := ⟨fun p q => ⟨p.entries ++ q.entries⟩⟩

instance : AddMonoid (Penalty α) where
  zero_add _ := rfl
  add_zero p := Penalty.ext (List.append_nil p.entries)
  add_assoc p q r := Penalty.ext (List.append_assoc p.entries q.entries r.entries)
  nsmul := nsmulRec

instance : Inhabited (Penalty α) := ⟨0⟩

instance : Membership α (Penalty α) where
  mem p x := x ∈ p.entries.map Prod.snd

/-- A single charge of weight `max c 0`. -/
def one (c : ℝ) (x : α) : Penalty α := ⟨[(c.toNNReal, x)]⟩

/-- Scale charges by `max c 0`. -/
def scale (p : Penalty α) (c : ℝ) : Penalty α :=
  ⟨p.entries.map fun a => (c.toNNReal * a.1, a.2)⟩

/-- Apply `f` to targets. -/
def push (p : Penalty α) (f : α → β) : Penalty β :=
  ⟨p.entries.map fun a => (a.1, f a.2)⟩

/-- Weighted sum. -/
def sum (p : Penalty α) (f : α → ℝ) : ℝ :=
  (p.entries.map fun a => (a.1 : ℝ) * f a.2).sum

def mass (p : Penalty α) : ℝ := p.sum (fun _ => 1)

variable (p q : Penalty α)

@[simp] theorem entries_zero : (0 : Penalty α).entries = [] := rfl
@[simp] theorem entries_one (c : ℝ) (x : α) :
    (one c x).entries = [(c.toNNReal, x)] := rfl
@[simp] theorem entries_add : (p + q).entries = p.entries ++ q.entries := rfl
@[simp] theorem entries_push (f : α → β) :
    (p.push f).entries = p.entries.map (fun a => (a.1, f a.2)) := rfl
@[simp] theorem entries_scale (c : ℝ) :
    (p.scale c).entries = p.entries.map (fun a => (c.toNNReal * a.1, a.2)) := rfl

@[elab_as_elim]
theorem induction {motive : Penalty α → Prop}
    (p : Penalty α) (zero : motive 0)
    (cons : ∀ c, 0 ≤ c → ∀ x p, motive p → motive (one c x + p)) :
    motive p := by
  rcases p with ⟨l⟩
  induction l with
  | nil => exact zero
  | cons a l ih =>
    have e : one a.1 a.2 + (⟨l⟩ : Penalty α) = ⟨a :: l⟩ := by apply Penalty.ext; simp
    rw [← e]; exact cons _ a.1.coe_nonneg _ _ ih

theorem mem_def (x : α) : x ∈ p ↔ x ∈ p.entries.map Prod.snd := .rfl

theorem mem_iff {p : Penalty α} {x : α} : x ∈ p ↔ ∃ w, (w, x) ∈ p.entries := by
  simp [mem_def]

@[simp] theorem notMem_zero (x : α) : x ∉ (0 : Penalty α) := by simp [mem_def]
@[simp] theorem mem_one (c : ℝ) (x y : α) : x ∈ one c y ↔ x = y := by simp [mem_def]
@[simp] theorem mem_add (x : α) : x ∈ p + q ↔ x ∈ p ∨ x ∈ q := by simp [mem_def]
@[simp] theorem mem_scale (x : α) (c : ℝ) : x ∈ p.scale c ↔ x ∈ p := by
  simp [mem_def, Function.comp_def]
@[simp] theorem mem_push (f : α → β) (y : β) :
    y ∈ p.push f ↔ ∃ x ∈ p, f x = y := by
  rw [mem_def, entries_push, List.map_map]
  change y ∈ List.map (f ∘ Prod.snd) p.entries ↔ _
  rw [← List.map_map, List.mem_map]; rfl

theorem finite_mem : {x | x ∈ p}.Finite := (p.entries.map Prod.snd).finite_toSet

@[simp] theorem zero_push (f : α → β) : (0 : Penalty α).push f = 0 := rfl
@[simp] theorem one_push (c : ℝ) (x : α) (f : α → β) :
    (one c x).push f = one c (f x) := rfl
@[simp] theorem add_push (f : α → β) :
    (p + q).push f = p.push f + q.push f := by apply Penalty.ext; simp
@[simp] theorem push_push (f : α → β) (g : β → γ) :
    (p.push f).push g = p.push (fun x => g (f x)) := by apply Penalty.ext; simp [Function.comp_def]
@[simp] theorem push_id : p.push id = p := by apply Penalty.ext; simp
@[simp] theorem push_id' : p.push (fun x => x) = p := push_id p

theorem push_congr {f g : α → β} (h : ∀ x ∈ p, f x = g x) :
    p.push f = p.push g := by
  apply Penalty.ext
  rw [entries_push, entries_push]
  exact List.map_congr_left fun a ha => Prod.ext rfl (h _ (mem_iff.mpr ⟨_, ha⟩))

/-- Lift penalty targets through a partial correspondence. -/
theorem exists_push (R : β → Prop) (f : β → α)
    (h : ∀ x ∈ p, ∃ y, R y ∧ f y = x) :
    ∃ q : Penalty β, (∀ y ∈ q, R y) ∧ q.push f = p := by
  induction p using Penalty.induction with
  | zero => exact ⟨0, by simp, rfl⟩
  | cons c hc x p ih =>
    obtain ⟨y, hy, ey⟩ := h x (by simp)
    obtain ⟨q, hq, eq⟩ := ih (fun z hz => h z ((mem_add ..).mpr (.inr hz)))
    exact ⟨one c y + q, by simpa [hy] using hq, by simp [ey, eq]⟩

@[simp] theorem zero_scale (c : ℝ) : (0 : Penalty α).scale c = 0 := rfl
@[simp] theorem scale_one : p.scale 1 = p := by apply Penalty.ext; simp
theorem one_scale (d : ℝ) (x : α) {c : ℝ} (hc : 0 ≤ c) :
    (one d x).scale c = one (c * d) x := by
  apply Penalty.ext; simp [Real.toNNReal_mul hc]
@[simp] theorem add_scale (c : ℝ) :
    (p + q).scale c = p.scale c + q.scale c := by apply Penalty.ext; simp
theorem scale_scale (d : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    (p.scale d).scale c = p.scale (c * d) := by
  apply Penalty.ext; simp [Real.toNNReal_mul hc, Function.comp_def, mul_assoc]
theorem scale_push (c : ℝ) (f : α → β) :
    (p.scale c).push f = (p.push f).scale c := by apply Penalty.ext; simp [Function.comp_def]

@[simp] theorem zero_sum (f : α → ℝ) : (0 : Penalty α).sum f = 0 := rfl
@[simp] theorem one_sum (c : ℝ) (x : α) (f : α → ℝ) :
    (one c x).sum f = max c 0 * f x := by simp [sum]
@[simp] theorem add_sum (f : α → ℝ) :
    (p + q).sum f = p.sum f + q.sum f := by simp [sum]
@[simp] theorem push_sum (f : α → β) (g : β → ℝ) :
    (p.push f).sum g = p.sum (fun x => g (f x)) := by simp [sum, Function.comp_def]
@[simp] theorem scale_sum (c : ℝ) (f : α → ℝ) :
    (p.scale c).sum f = max c 0 * p.sum f := by
  rcases p with ⟨l⟩
  induction l <;> simp_all [sum, scale, Function.comp_def, mul_add, mul_assoc]

theorem sum_add (f g : α → ℝ) :
    p.sum (fun x => f x + g x) = p.sum f + p.sum g := by
  induction p using Penalty.induction <;> simp [*, mul_add, add_add_add_comm]

theorem sum_mul (f : α → ℝ) (c : ℝ) : p.sum (fun x => f x * c) = p.sum f * c := by
  induction p using Penalty.induction <;> simp [*, add_mul, mul_assoc]

theorem sum_mul' (c : ℝ) (f : α → ℝ) : p.sum (fun x => c * f x) = c * p.sum f := by
  simp only [mul_comm c, sum_mul]

theorem sum_const (c : ℝ) : p.sum (fun _ => c) = p.mass * c := by
  simpa [mass] using p.sum_mul (fun _ => 1) c

@[simp] theorem sum_zero : p.sum (fun _ => 0) = 0 := by rw [sum_const, mul_zero]

theorem sum_sub (f g : α → ℝ) :
    p.sum (fun x => f x - g x) = p.sum f - p.sum g := by
  rw [eq_sub_iff_add_eq, ← sum_add]
  simp

theorem sum_mono {f g : α → ℝ} (h : ∀ x ∈ p, f x ≤ g x) : p.sum f ≤ p.sum g := by
  induction p using Penalty.induction with
  | zero => exact le_rfl
  | cons c hc x p ih =>
    rw [add_sum, add_sum, one_sum, one_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left (h x (by simp)) (le_max_right ..))
      (ih fun z hz => h z ((mem_add ..).mpr (.inr hz)))

theorem sum_nonneg {f : α → ℝ} (h : ∀ x ∈ p, 0 ≤ f x) : 0 ≤ p.sum f := by
  simpa using p.sum_mono h

theorem sum_congr {f g : α → ℝ} (h : ∀ x ∈ p, f x = g x) : p.sum f = p.sum g :=
  le_antisymm (p.sum_mono fun x hx => (h x hx).le) (p.sum_mono fun x hx => (h x hx).ge)

theorem tendsto_sum {l : Filter ι} {f : ι → α → ℝ} {g : α → ℝ}
    (h : ∀ x ∈ p, Tendsto (fun i => f i x) l (𝓝 (g x))) :
    Tendsto (fun i => p.sum (f i)) l (𝓝 (p.sum g)) := by
  induction p using Penalty.induction with
  | zero => exact tendsto_const_nhds
  | cons c hc x p ih =>
    simp only [add_sum, one_sum]
    exact ((h x (by simp)).const_mul _).add (ih fun z hz => h z ((mem_add ..).mpr (.inr hz)))

@[simp] theorem mass_zero : (0 : Penalty α).mass = 0 := rfl
@[simp] theorem mass_one (c : ℝ) (x : α) :
    (one c x).mass = max c 0 := by simp [mass]
@[simp] theorem mass_add : (p + q).mass = p.mass + q.mass := add_sum ..
@[simp] theorem mass_push (f : α → β) :
    (p.push f).mass = p.mass := push_sum ..
@[simp] theorem mass_scale (c : ℝ) :
    (p.scale c).mass = max c 0 * p.mass := scale_sum ..
theorem mass_nonneg : 0 ≤ p.mass := p.sum_nonneg fun _ _ => zero_le_one


section
variable {L : Type*}
variable [ValLat L] (p q : Penalty L) (x y : L)

/-- Cost against targets. -/
def cost : ℝ := p.sum (gap x)

theorem cost_nonneg : 0 ≤ p.cost x := p.sum_nonneg fun _ _ => gap_nonneg ..

@[simp] theorem cost_bot [OrderBot L] : p.cost ⊥ = 0 := by
  unfold cost
  rw [← p.sum_zero]
  exact p.sum_congr fun _ _ => gap_of_le bot_le

@[simp] theorem zero_cost : (0 : Penalty L).cost x = 0 := rfl
@[simp] theorem one_cost (c : ℝ) (x y : L) :
    (one c y).cost x = max c 0 * gap x y := one_sum ..
@[simp] theorem add_cost : (p + q).cost x = p.cost x + q.cost x := add_sum ..
@[simp] theorem scale_cost (c : ℝ) :
    (p.scale c).cost x = max c 0 * p.cost x := scale_sum ..
theorem push_cost (p : Penalty α) (f : α → L) (x : L) :
    (p.push f).cost x = p.sum (fun a => gap x (f a)) := push_sum ..

theorem cost_submod : p.cost (x ⊓ y) + p.cost (x ⊔ y) ≤ p.cost x + p.cost y := by
  unfold cost
  rw [← p.sum_add, ← p.sum_add]
  exact p.sum_mono fun z _ => by simpa using gap_sort x y z z

theorem cost_sort (p : Penalty α) (f g : α → L) (x y : L) :
    (p.push (fun z => f z ⊓ g z)).cost (x ⊓ y)
      + (p.push (fun z => f z ⊔ g z)).cost (x ⊔ y)
    ≤ (p.push f).cost x + (p.push g).cost y := by
  simp only [push_cost, ← sum_add]
  exact p.sum_mono fun _ _ => gap_sort ..

theorem cost_sub_cost_le : p.cost x - p.cost y ≤ p.mass * gap x y := by
  unfold cost
  rw [← sum_sub, ← sum_const]
  exact p.sum_mono fun z _ => sub_le_iff_le_add.mpr (gap_triangle x y z)

theorem cost_mono : Monotone p.cost :=
  fun _ _ h => p.sum_mono fun _ _ => gap_mono_left h _

theorem cost_push_sub_le (p : Penalty α) (f g : α → L) (x : L) :
    (p.push f).cost x - (p.push g).cost x ≤ p.sum (fun z => gap (g z) (f z)) := by
  rw [push_cost, push_cost, ← sum_sub]
  exact p.sum_mono fun _ _ => sub_le_iff_le_add'.mpr (gap_triangle ..)

theorem cost_push_anti (p : Penalty α) {f g : α → L}
    (h : ∀ z ∈ p, f z ≤ g z) (x : L) :
    (p.push g).cost x ≤ (p.push f).cost x := by
  rw [push_cost, push_cost]
  exact p.sum_mono fun z hz => gap_anti_right x (h z hz)

end

section
variable {L : Type*} [RankLat L] (p : Penalty L)

theorem cost_le (x : L) : p.cost x ≤ p.mass * len x := by
  simpa [cost_bot, gap_of_ge bot_le] using p.cost_sub_cost_le x ⊥

theorem lipschitz_cost : LipschitzWith ⟨p.mass, p.mass_nonneg⟩ p.cost := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, dist_eq_d1]
  have h (x y : L) := (p.cost_sub_cost_le x y).trans
    (mul_le_mul_of_nonneg_left (gap_le_d1 ..) p.mass_nonneg)
  exact abs_sub_le_iff.mpr ⟨h x y, by rw [d1_comm]; exact h y x⟩

theorem continuous_cost : Continuous p.cost := p.lipschitz_cost.continuous

end

/-! ### Finite indexing -/

section family
variable [Fintype ι] (w : ι → ℝ) (x : ι → α)

/-- Penalty list from a finite family in the order `Finset.univ.toList`,
truncating weights below at zero. -/
def ofFamily : Penalty α :=
  ⟨Finset.univ.toList.map fun i => ((w i).toNNReal, x i)⟩

@[simp] theorem mem_ofFamily (a : α) : a ∈ ofFamily w x ↔ ∃ i, x i = a := by
  simp [ofFamily, mem_def]

theorem ofFamily_sum (f : α → ℝ) :
    (ofFamily w x).sum f = ∑ i, max (w i) 0 * f (x i) := by
  simp [sum, ofFamily, Function.comp_def]

theorem ofFamily_cost {L : Type*} [ValLat L] (x : ι → L) (y : L) :
    (ofFamily w x).cost y = ∑ i, max (w i) 0 * gap y (x i) := ofFamily_sum ..

theorem mass_ofFamily :
    (ofFamily w x).mass = ∑ i, max (w i) 0 := by simp [mass, ofFamily_sum]

theorem ofFamily_push (f : α → β) :
    (ofFamily w x).push f = ofFamily w (fun i => f (x i)) := by
  apply Penalty.ext
  simp [ofFamily, Function.comp_def]

end family

/-! ### Enumerating a penalty -/

/-- Canonical small type indexing occurrences in a penalty. -/
abbrev Spots := Fin p.entries.length

def target (i : p.Spots) : α := (p.entries.get i).2

def weight (i : p.Spots) : ℝ := (p.entries.get i).1

theorem weight_nonneg (i : p.Spots) : 0 ≤ p.weight i := (p.entries.get i).1.coe_nonneg

theorem mem_iff_target (x : α) : x ∈ p ↔ ∃ i, p.target i = x := by
  rw [mem_def, List.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ha
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, List.get_mem .., rfl⟩

theorem target_mem (i : p.Spots) : p.target i ∈ p :=
  (p.mem_iff_target ..).mpr ⟨i, rfl⟩

/-- Rewriting `p` as the image of a penalty on a finite type in universe 0. -/
def indexed : Penalty p.Spots := ⟨List.ofFn fun i => ((p.entries.get i).1, i)⟩

@[simp] theorem indexed_push_target : p.indexed.push p.target = p := by
  apply Penalty.ext
  simp [indexed, target, Function.comp_def]

theorem indexed_sum (f : p.Spots → ℝ) :
    p.indexed.sum f = ∑ i, p.weight i * f i := by
  simp [indexed, sum, weight, Function.comp_def, List.sum_ofFn]

theorem sum_eq_sum_idx (f : α → ℝ) :
    p.sum f = ∑ i, p.weight i * f (p.target i) := by
  rw [← indexed_sum, ← push_sum p.indexed p.target f, indexed_push_target]

end Penalty
end OAI.NumberTheory.BSD
