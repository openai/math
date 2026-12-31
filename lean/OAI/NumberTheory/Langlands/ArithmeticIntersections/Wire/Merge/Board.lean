module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Wire.Hot
public import OAI.NumberTheory.Langlands.Tensor.Format.Legs

/-!
# Merging occupancy counts
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open OAI.NumberTheory.Langlands.Tensor
open scoped Classical

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Wire

namespace Merge

variable {K α β ι : Type} [Field K]

/-- Board on a finite set of markers ι; each shows an occupancy number. -/
abbrev Board (ι : Type) := ι → Fin 3

/-- Place two pebbles. -/
def put (i j : ι) : Board ι := fun k =>
  (if k=i then 1 else 0) + (if k=j then 1 else 0)

lemma put_swap (i j : ι) : put i j = put j i :=
  funext (fun _ => add_comm ..)

variable [Fintype ι] [Fintype α] [Fintype β]

def atom (i j : ι) (A : Board ι) (c : K) :=
  if put i j = A then c else 0

lemma atom_swap (i j : ι) (A : Board ι) (c : K) :
    atom i j A c = atom j i A c := by unfold atom; rw [put_swap]

lemma atom_neg (i j : ι) (A : Board ι) (c : K) :
    atom i j A (-c) = -atom i j A c := by unfold atom; split <;> simp

/-- Array obtained by recording the markers selected by two hot tensors. -/
def stamp (f : α → ι) (g : β → ι) (t : α × β → Kˣ) (A : Board ι) : K :=
  ∑ a, ∑ b, atom (f a) (g b) A (t (a,b))

@[simps]
def mat (q : ι → Point) : Tape ℂ (Board ι) where
  fmt := .legs (fun i => (q i).1)
  score A := ∑ i, (A i).val * (q i).2
  valid :=
    Tape.sum_valid (A := .legs (fun i => (q i).1))
      (f := fun i (A : Board ι) => (A i).val * (q i).2)
      (fun i => .site (q i).1 (fun A B h => by rw [(Format.legs_eqAt ..).mp h i rfl]))
      _

variable (q : ι → Point)

def pair (f : α → ι) (g : β → ι) :=
  (Tape.hot (q ∘ f)).prod (Tape.hot (q ∘ g))

lemma score_put (i j) : (mat q).score (put i j) = (q i).2 + (q j).2 := by
  rw [mat_score]
  have e (k) : ((put i j k).val : ℝ) = (if k=i then 1 else 0) + (if k=j then 1 else 0) := by
    unfold put
    split_ifs <;> norm_num
  simp [e, add_mul, ite_mul, Finset.sum_add_distrib]

omit [Fintype ι] in
private lemma letter {f : α → ι} {k : ι} {a b}
    (h : (Tape.hot (q ∘ f)).fmt.eqAt (q k).1 a b) :
    k = f a ↔ k = f b := by
  rw [Tape.hot_eqAt'] at h
  constructor
  · rintro rfl; rw [h (.inl rfl)]
  · rintro rfl; rw [h (.inr rfl)]

variable (f : α → ι) (g : β → ι)

lemma put_local (x) (a b)
    (h : (pair q f g).fmt.eqAt x a b) :
    (mat q).fmt.eqAt x (put (f a.1) (g a.2)) (put (f b.1) (g b.2)) := by
  rw [mat_fmt, Format.legs_eqAt]
  rintro k rfl
  simp only [put, letter q h.1, letter q h.2]

variable (hf : Function.Injective f) (hg : Function.Injective g)
  (hd : ∀ a b, f a ≠ g b)

include hf hg hd in
lemma put_local_iff (x) (a b) :
    (mat q).fmt.eqAt x (put (f a.1) (g a.2)) (put (f b.1) (g b.2)) ↔
    (pair q f g).fmt.eqAt x a b := by
  refine ⟨?_, put_local q f g x a b⟩
  rw [mat_fmt, Format.legs_eqAt]
  intro h
  constructor
  · intro k e
    have ha := h (f k) e.symm
    simp only [put, hf.eq_iff, ite_eq_right (hd _ _), add_zero] at ha
    split_ifs at ha <;> simp_all [eq_comm]
  · intro k e
    have ha := h (g k) e.symm
    simp only [put, hg.eq_iff, ite_eq_right (Ne.symm (hd _ _)), zero_add] at ha
    split_ifs at ha <;> simp_all [eq_comm]

variable (p : Fare K) (t : α × β → Kˣ) [Nonempty α] [Nonempty β]

lemma stamp_le :
    p.price.score (mat q).fmt (stamp f g t) (mat q).score ≤
      ↑(p.toll (pair q f g) t) := by
  let k (a : α × β) := put (f a.1) (g a.2)
  have e : stamp f g t =
      fun A => ∑ᶠ i : {i // k i = A}, (t i : K) := by
    funext A
    rw [finsum_eq_sum_of_fintype, ← Finset.sum_subtype
      (Finset.univ.filter fun i => k i = A) (by simp) (fun i => (t i : K)),
      Finset.sum_filter, Fintype.sum_prod_type]
    rfl
  rw [e, p.coe_toll]
  exact p.sc.push_le rfl _ (fun i => (t i : K)) k _ (pair q f g).valid
    (fun x a b _ _ => put_local q f g x a b) (fun a _ => (score_put q (f a.1) (g a.2)).le)

include hf hg hd in
lemma stamp_eq :
    p.price.score (mat q).fmt (stamp f g t) (mat q).score =
      ↑(p.toll (pair q f g) t) := by
  let k (a : α × β) := put (f a.1) (g a.2)
  have hl := put_local_iff q f g hf hg hd
  have hi : Function.Injective k :=
    fun a b e => (pair q f g).fmt.sep (fun x => (hl x a b).mp
      (show (mat q).fmt.eqAt x (k a) (k b) from by rw [e]))
  have e (A) : stamp f g t A = ∑ i, if k i = A then ↑(t i) else 0 := by
    rw [Fintype.sum_prod_type]
    rfl
  rw [p.coe_toll]
  refine (p.sc.pad k ⟨hl, ?_, ?_⟩ (pair q f g).valid (mat q).valid
    (fun i _ => (score_put q (f i.1) (g i.2)).symm)).symm
  · intro i
    simp [e, hi.eq_iff]
  · intro A h
    exact (e A).trans (Finset.sum_eq_zero (fun i _ => ite_eq_right (fun h' => h ⟨i,h'⟩)))

end Merge
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Wire
