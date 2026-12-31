module
public import OAI.Geometry.Langlands.EF.Identity
public import OAI.Geometry.Langlands.EF.Assembly.Slot
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Bus coding

The assembly sum over the bus variable, a certain chunk stream, will
reproduce the Page contraction sum over edge strings. These are packed
losslessly by the worker's codec; the unused tail of the bus is clamped to
zero to avoid multiplicity.
-/

@[expose] public section
noncomputable section
namespace OAI.Geometry.Langlands.EF.Assembly

/-! ## Elementary interval partition -/

namespace Strip
variable {I : Type} [Finite I] [LinearOrder I] (f : I → ℕ)

def start (i : I) : ℕ := ∑ᶠ j, if j < i then f j else 0

private lemma through (i) : start f i + f i = ∑ᶠ j, if j ≤ i then f j else 0 := by
  let := Fintype.ofFinite I
  simp only [start, finsum_eq_sum_of_fintype]
  have : f i = ∑ j, if j = i then f j else 0 := by simp
  rw [this, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rcases lt_trichotomy j i with h|rfl|h
  · simp [h,h.ne,h.le]
  · simp
  · simp [h.ne',h.not_gt,h.not_ge]

lemma bound (i) : start f i + f i ≤ ∑ᶠ j, f j := by
  let := Fintype.ofFinite I
  rw [through, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  exact Finset.sum_le_sum fun j _ => by split <;> simp

lemma step {i j} (h : i < j) : start f i + f i ≤ start f j := by
  let := Fintype.ofFinite I
  rw [through, start, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  apply Finset.sum_le_sum
  intro k _
  split
  · rename_i h'
    rw [ite_eq_left (lt_of_le_of_lt h' h)]
  · exact Nat.zero_le _

lemma unique {i j} {x y} (a : x < f i) (b : y < f j)
    (h : start f i + x = start f j + y) : i = j ∧ x = y := by
  rcases lt_trichotomy i j with l|rfl|r
  · have := step f l; omega
  · exact ⟨rfl, Nat.add_left_cancel h⟩
  · have := step f r; omega

def map (x : Σ i, Fin (f i)) : Fin (∑ᶠ j, f j) :=
  ⟨start f x.1 + x.2, lt_of_lt_of_le (Nat.add_lt_add_left x.2.isLt _) (bound f x.1)⟩

lemma bijective : Function.Bijective (map f) := by
  let := Fintype.ofFinite I
  have inj : Function.Injective (map f) := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    obtain ⟨rfl,q⟩ := unique f x.isLt y.isLt (congrArg Fin.val h)
    rw [Fin.ext q]
  apply inj.bijective_of_nat_card_le
  simp [Nat.card_eq_fintype_card, finsum_eq_sum_of_fintype, Fintype.card_sigma]


lemma cover {x} (hx : x < ∑ᶠ j, f j) : ∃ i y, y < f i ∧ x = start f i + y :=
  let ⟨⟨i,y⟩,h⟩ := (bijective f).2 ⟨x,hx⟩
  ⟨i,y,y.isLt,congrArg Fin.val h.symm⟩

end Strip

namespace Bus
open Page Slot

variable {s : Scale} {B : ℕ} (g : Desc s)

def zero (s : Scale) : Chunk s := fun _ => false

def length (e : Edge s) : ℕ :=
  if g.len e = 0 then 0 else need s (g.len e)

def total : ℕ := ∑ᶠ e, length g e
def start := Strip.start (length g)

/-- Canonical zero extension past actual bus length. -/
def get (b : Fin B → Chunk s) (i : ℕ) : Chunk s :=
  if h : i < B then b ⟨i,h⟩ else zero s

abbrev Entries (s : Scale) := Edge s → Row s → RString s

variable (c : Codec s)

def entry (b : Fin B → Chunk s) (e : Edge s) : Option (Row s → RString s) :=
  if g.len e = 0 then some (fun _ => rnil s) else
    c.decode (g.len e) (fun i => get b (start g e + i.val))

structure Rel (b : Fin B → Chunk s) (x : Entries s) : Prop where
  zero (i) (hi : total g ≤ i) : get b i = Bus.zero s
  entry (e) : entry g c b e = some (x e)

variable {g c} {b : Fin B → Chunk s} {x : Entries s}

lemma Rel.unique {y} (r : Rel g c b x) (h : Rel g c b y) : x = y :=
  funext fun e => Option.some.inj ((r.entry e).symm.trans (h.entry e))

lemma Rel.matchLens (r : Rel g c b x) : g.matchLens x := by
  intro e
  have he := r.entry e
  unfold Bus.entry at he
  split at he
  · rename_i z
    rw [← Option.some.inj he, z]
    simp [rnil]
  · exact c.lengths _ _ _ he

lemma Rel.unique_bus {b' : Fin B → Chunk s} (r : Rel g c b x) (h : Rel g c b' x) :
    b = b' := by
  funext i
  suffices get b i.val = get b' i.val by simpa [get] using this
  by_cases hi : i.val < total g
  · obtain ⟨e,j,hj,hij⟩ := Strip.cover (length g) hi
    unfold length at hj
    split at hj
    · exact (Nat.not_lt_zero _ hj).elim
    · rename_i ne
      have a := r.entry e
      have d := h.entry e
      rw [Bus.entry, ite_eq_right ne] at a d
      rw [hij]
      exact congrFun ((c.lossless _ _ (r.matchLens e)).unique a d) ⟨j,hj⟩
  · rw [r.zero _ (not_lt.mp hi), h.zero _ (not_lt.mp hi)]

lemma exists_bus (c : Codec s) (h : g.matchLens x) (bound : total g ≤ B) :
    ∃ b : Fin B → Chunk s, Rel g c b x := by
  choose table ok using fun e => (c.lossless _ _ (h e)).exists
  let inv := (Equiv.ofBijective _ (Strip.bijective (length g))).symm
  let val (p : Σ e, Fin (length g e)) := table p.1
    (Fin.castLE (show length g p.1 ≤ _ by unfold length; split <;> simp) p.2)
  let b (i : Fin B) := if h : i.val < total g then val (inv ⟨_, h⟩) else zero s
  refine ⟨b, ?_, ?_⟩
  · intro i hi
    simp [get, b, hi.not_gt]
  · intro e
    unfold entry
    split
    · rename_i z
      rw [Page.rnil_of ((h e).trans z)]
    · rename_i ne
      rw [← ok e]
      apply congrArg
      funext i
      let p : Σ e, Fin (length g e) :=
        ⟨e,⟨i.val,by rw [length, ite_eq_right ne]; exact i.isLt⟩⟩
      change get b (Strip.map (length g) p).val = val p
      rw [get, dite_eq_left (lt_of_lt_of_le (Strip.map _ p).isLt bound)]
      change (if h : (Strip.map (length g) p).val < (∑ᶠ e, length g e) then val (inv ⟨_,h⟩) else _) = _
      rw [dite_eq_left (Strip.map _ p).isLt]
      exact congrArg val (inv.apply_symm_apply p)

open scoped Classical in
lemma contract_eq (bound : total g ≤ B)
    (v : (Fin B → Chunk s) → ℤ) (u : Entries s → ℤ)
    (agree : ∀ b x, Rel g c b x → v b = u x)
    (zero : ∀ b, (¬ ∃ x, Rel g c b x) → v b = 0) :
    (∑ᶠ b, v b) = ∑ᶠ x, if g.matchLens x then u x else 0 := by
  let := Fintype.ofFinite (Entries s)
  let := Fintype.ofFinite (Fin B → Chunk s)
  simp only [finsum_eq_sum_of_fintype]
  let f (b : Fin B → Chunk s) (x) := if Rel g c b x then u x else 0
  trans ∑ b, ∑ x, f b x
  · refine Finset.sum_congr rfl fun b _ => ?_
    by_cases h : ∃ x, Rel g c b x
    · obtain ⟨x,r⟩ := h
      rw [Fintype.sum_eq_single x, agree b x r]
      · exact (ite_eq_left r).symm
      · exact fun y ne => ite_eq_right fun r' => ne (r'.unique r)
    · rw [zero b h]
      exact (Finset.sum_eq_zero fun x _ => ite_eq_right fun r => h ⟨x,r⟩).symm
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    split
    · rename_i h
      obtain ⟨b,r⟩ := exists_bus c h bound
      rw [Fintype.sum_eq_single b]
      · exact ite_eq_left r
      · exact fun b' ne => ite_eq_right fun r' => ne (r'.unique_bus r)
    · rename_i h
      exact Finset.sum_eq_zero fun _ _ => ite_eq_right fun r => h r.matchLens

end Bus
end OAI.Geometry.Langlands.EF.Assembly
