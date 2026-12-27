module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wrd

/-!
# Erasing occurrences

We will frequently remove some letters (using Betti coordinates over an arch
marker) but retain their coefficient multiplicities. For comparison purposes we
prefer to erase a whole class of occurrences at once, namely all occurrences on
an axis at or above a cutoff. This way comparisons through permutations do
not require tracking individual positions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WW

variable {L M : Type}
open scoped Classical

/-- Replace occurrences satisfying a predicate by scalar words of the same shapes. -/
@[instance_reducible] def erase (p : Letter → L → Prop) (x : WW L) : WW L :=
  ⟨x.ι, ind (motive := fun x => WTree L x.ι)
    .base (fun a l => if p a l then .base _ else .atom a l)
    (fun _ _ => .prod) x⟩

variable (p q : Letter → L → Prop)
variable (x y : WW L) (s : Shape) (a : Letter) (l : L)

@[simp] theorem erase_base : (base s).erase p = base s := rfl

@[simp] theorem erase_one : (1 : WW L).erase p = 1 := rfl

@[simp] theorem erase_mul : (x * y).erase p = x.erase p * y.erase p := rfl

theorem erase_atom : (atom a l).erase p = if p a l then base a.ι else atom a l := by
  change (⟨a.ι, if p a l then _ else _⟩ : WW L) = _
  split <;> rfl

theorem erase_atom_pos (h : p a l) : (atom a l).erase p = base a.ι := by
  rw [erase_atom, _root_.ite_eq_left h]

theorem erase_atom_neg (h : ¬p a l) : (atom a l).erase p = atom a l := by
  rw [erase_atom, _root_.ite_eq_right h]

theorem atoms_erase :
    (x.erase p).atoms = x.atoms.filter (fun u => !decide (p u.1 u.2)) := by
  induction x with
  | base => rfl
  | atom a l =>
    rw [erase_atom]; split <;> simp_all
  | mul => simp_all

theorem atoms_erase_sublist : (x.erase p).atoms.Sublist x.atoms := by
  rw [atoms_erase]; exact List.filter_sublist

theorem all_erase :
    (x.erase p).All q ↔ x.All (fun a l => ¬p a l → q a l) := by
  simp [All, atoms_erase]

theorem length_erase_le : (x.erase p).length ≤ x.length :=
  (atoms_erase_sublist ..).length_le

theorem erase_erase :
    (x.erase p).erase q = x.erase (fun a l => p a l ∨ q a l) := by
  induction x with
  | base => rfl
  | atom a l =>
    by_cases hp : p a l <;> simp [erase_atom, hp]
  | mul => simp_all

theorem erase_comm : (x.erase p).erase q = (x.erase q).erase p := by
  simp [erase_erase, or_comm]

theorem erase_congr {x : WW L} {p q : Letter → L → Prop}
    (h : x.All (fun a l => p a l ↔ q a l)) :
    x.erase p = x.erase q := by
  induction x <;> simp_all [erase_atom]

theorem erase_false : x.erase (fun _ _ => False) = x := by
  induction x <;> simp_all [erase_atom]

theorem erase_eq_self (h : x.All (fun a l => ¬p a l)) : x.erase p = x :=
  (erase_congr (q := fun _ _ => False) (by simpa using h)).trans x.erase_false

theorem length_erase_lt (h : (a,l) ∈ x.atoms) (hp : p a l) :
    (x.erase p).length < x.length := by
  by_contra! hle
  rw [← (atoms_erase_sublist p x).eq_of_length_le hle, atoms_erase] at h
  simp [hp] at h

theorem erase_or_length_lt : x.erase p = x ∨ (x.erase p).length < x.length := by
  by_cases h : x.All (fun a l => ¬p a l)
  · exact .inl (erase_eq_self _ _ h)
  unfold All at h
  push Not at h
  obtain ⟨a,l, h, hp⟩ := h
  exact .inr (length_erase_lt _ _ _ _ h hp)

theorem map_erase (f : L → M) (r : Letter → M → Prop) :
    (x.erase (fun a l => r a (f l))).map f = (x.map f).erase r := by
  induction x <;> simp_all [erase_atom, apply_ite]

/-- Words obtained by erasing independently at any occurrences. -/
def erasures (x : WW L) : Set (WW L) :=
  ind (motive := fun _ => Set (WW L))
    (fun s => {base s}) (fun a l => {atom a l, base a.ι})
    (fun _ _ => Set.image2 (· * ·)) x

theorem erasures_base : (base s : WW L).erasures = {base s} := rfl

theorem erasures_atom : (atom a l).erasures = {atom a l, base a.ι} := rfl

theorem erasures_mul :
    (x * y).erasures = Set.image2 (· * ·) x.erasures y.erasures := rfl

theorem finite_erasures : x.erasures.Finite := by
  induction x with
  | base => simp [erasures_base]
  | atom => simp [erasures_atom]
  | mul x y hx hy => exact hx.image2 _ hy

theorem erase_map_mem_erasures (f : L → M) :
    (x.erase p).map f ∈ (x.map f).erasures := by
  induction x with
  | base => exact Set.mem_singleton _
  | atom => rw [erase_atom]; split <;> simp [erasures_atom]
  | mul x y hx hy => exact Set.mem_image2_of_mem hx hy

theorem erase_mem_erasures : x.erase p ∈ x.erasures := by
  simpa using erase_map_mem_erasures p x id

theorem bare_erase_mem_erasures : (x.erase p).bare ∈ x.bare.erasures :=
  erase_map_mem_erasures ..

open Wrd

variable {I J : Type}

/-- Axis-cutoff bleach predicate. -/
def Bleaching (i : I) (c : ℝ) (_a : Letter) (t : I × ℝ) : Prop :=
  t.1 = i ∧ c ≤ t.2

/-- Erase on one axis all cutoff logs ≥ c. -/
abbrev bleach (i : I) (c : ℝ) (w : Wrd I) : Wrd I := w.erase (Bleaching i c)

variable (w z : Wrd I) (i j : I) (c d : ℝ)

theorem bleach_ins :
    (ins a j d).bleach i c = if j = i ∧ c ≤ d then base a.ι else ins a j d := by
  split
  · exact erase_atom_pos _ _ _ ‹_›
  · exact erase_atom_neg _ _ _ ‹_›

theorem bleach_comm :
    (w.bleach i c).bleach j d = (w.bleach j d).bleach i c :=
  erase_comm ..

theorem bleach_bleach {c d : ℝ} (h : d ≤ c) :
    (w.bleach i c).bleach i d = w.bleach i d := by
  rw [bleach, bleach, bleach, erase_erase]
  apply erase_congr
  rintro a t _
  exact or_iff_right_of_imp fun ha => ⟨ha.1, h.trans ha.2⟩

theorem bleach_reaxis {f : I → J} (hf : Function.Injective f) :
    (w.reaxis f).bleach (f i) c = (w.bleach i c).reaxis f := by
  unfold bleach reaxis
  rw [← map_erase]
  congr 1
  apply erase_congr
  rintro a t _
  exact and_congr hf.eq_iff Iff.rfl

theorem bleach_reaxis_off (f : I → J) {j : J} (hj : j ∉ Set.range f) :
    (w.reaxis f).bleach j c = w.reaxis f := by
  apply erase_eq_self
  rw [all_reaxis]
  rintro a t _ h
  exact hj ⟨_, h.1⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WW
