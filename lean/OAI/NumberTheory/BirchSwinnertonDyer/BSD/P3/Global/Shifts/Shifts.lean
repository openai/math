module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Tree.Tree
public import Mathlib.Data.ZMod.Basic


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Shifts

open Tree

variable {G : Type*} [AddCommGroup G]

/-- Doubling a bit gives zero or a later bit. -/
def Trail : List G → Prop
  | [] => True
  | u :: s => (u+u = 0 ∨ u+u ∈ s) ∧ Trail s

/-- Phase of each leaf, starting with a possibly nonzero shift. -/
def leaf : (s : List G) → G → Path s.length → G
  | [], g, _ => g
  | _ :: s, g, (false,x) => leaf s g x
  | u :: s, g, (true,x) => leaf s (g+u) x

lemma move (s : List G) (g v : G) (x) :
    leaf s (g+v) x = leaf s g x + v := by
  induction s generalizing g with
  | nil => rfl
  | cons u s ih =>
    obtain ⟨b,x⟩ := x
    cases b
    · exact ih g x
    · simp only [leaf, add_right_comm g v, ih]

variable {L : Type*} [Lattice L] (f : G → L)

def eval (s : List G) (x : Path s.length) (g : G) :=
  root (f ∘ leaf s g) x

lemma split (u) (s : List G) (b x g) :
    eval f (u :: s) (cons b x) g =
      fork b (eval f s x g) (eval f s x (g+u)) := rfl

lemma period {s : List G} (h : Trail s) (x) (g v : G) (hv : v ∈ s) :
    eval f s x (g+v) = eval f s x g := by
  induction s generalizing g v with
  | nil => simp at hv
  | cons u s ih =>
    obtain ⟨hu,hs⟩ := h
    obtain ⟨b,x⟩ := x
    change eval f (u::s) (cons b x) _ = eval f (u::s) (cons b x) _
    rw [split, split]
    rcases List.mem_cons.mp hv with rfl | hv
    · rw [add_assoc, swap]
      rcases hu with e | hv
      · rw [e,add_zero]
      · rw [ih hs x _ _ hv]
    · rw [add_right_comm g v, ih hs x _ _ hv, ih hs x _ _ hv]

lemma Trail.append {s t : List G} (h : Trail s) (k : Trail t) : Trail (s ++ t) := by
  induction s with
  | nil => exact k
  | cons _ _ ih =>
    exact ⟨h.1.imp_right (List.mem_append_left _), ih h.2⟩

def bits : ℕ → G → List G
  | 0, _ => []
  | n+1, u => u :: bits n (u+u)

lemma length_bits (n) (u : G) : (bits n u).length = n := by
  induction n generalizing u <;> simp [bits, *]

lemma seed (n) (u : G) (h : (2^n : ℕ) • u = 0) : u = 0 ∨ u ∈ bits n u := by
  cases n with
  | zero => left; simpa using h
  | succ _ => right; simp [bits]

lemma trail_bits (n) (u : G) (h : (2^n : ℕ) • u = 0) : Trail (bits n u) := by
  induction n generalizing u with
  | zero => trivial
  | succ n ih =>
    rw [pow_succ,mul_smul,two_smul] at h
    exact ⟨seed _ _ h, ih _ h⟩

lemma multiple (n) (u v : G) (h : v ∈ bits n u) : ∃ m : ℕ, v = m • u := by
  induction n generalizing u with
  | zero => simp [bits] at h
  | succ n ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨1,(one_smul ..).symm⟩
    obtain ⟨m,rfl⟩ := ih _ h
    exact ⟨m*2, by rw [mul_smul,two_smul]⟩

abbrev Grid (I J : Type) (l : ℕ) := I → J → ZMod (2^l)

open scoped Classical

variable {I J : Type} {l : ℕ}

lemma torsion (v : Grid I J l) : (2^l : ℕ) • v = 0 := by
  ext i j
  change (2^l : ℕ) • v i j = 0
  rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]

def unit (i : I) (j : J) : Grid I J l :=
  Pi.single i (Pi.single j 1)

def simple (v : Grid I J l) : Prop := ∃ i, ∀ y : I, y ≠ i → v y = 0

variable [Fintype I] [Fintype J]

variable (I J l) in
/-- Read bits least significant first within each coordinate. -/
def digits : List (Grid I J l) :=
  Finset.univ.toList.flatMap (fun k : I × J => bits l (unit k.1 k.2))

lemma depth :
    (digits I J l).length = Fintype.card I * Fintype.card J * l := by
  simp [digits,List.length_flatMap,length_bits,List.map_const']

lemma simple_digits (v) (hv : v ∈ digits I J l) : simple v := by
  obtain ⟨⟨i,j⟩,_,h⟩ := List.mem_flatMap.mp hv
  obtain ⟨m,rfl⟩ := multiple _ _ _ h
  exact ⟨i,fun y e => by simp [unit,e]⟩

lemma trail_digits : Trail (digits I J l) := by
  unfold digits
  generalize Finset.toList _ = s
  induction s with
  | nil => trivial
  | cons _ _ ih => exact (trail_bits _ _ (torsion _)).append ih

lemma generate (s : AddSubmonoid (Grid I J l)) (h : ∀ v ∈ digits I J l, v ∈ s)
    (v : Grid I J l) : v ∈ s := by
  have u (i : I) (j : J) : unit i j ∈ s := by
    rcases seed _ (unit (l := l) i j) (torsion _) with e | e
    · exact e.symm ▸ s.zero_mem
    · exact h _ (List.mem_flatMap.mpr ⟨(i,j),by simp,e⟩)
  rw [← Finset.univ_sum_single v]
  refine s.sum_mem (fun i _ => ?_)
  have e : (Pi.single i (v i) : Grid I J l) = ∑ j, (v i j).val • unit i j := by
    funext y
    by_cases e : y = i
    · subst y
      simp only [unit,Finset.sum_apply,Pi.single_eq_same, ← Pi.single_smul]
      simp [nsmul_eq_mul, Finset.univ_sum_single]
    · simp [unit,e]
  rw [e]
  exact s.sum_mem (fun j _ => s.nsmul_mem (u i j) _)

lemma invariant (f : Grid I J l → L) (x) (g) :
    eval f (digits I J l) x g = eval f (digits I J l) x 0 := by
  let e := eval f (digits I J l) x
  let s : AddSubmonoid (Grid I J l) :=
    { carrier := {u | ∀ v, e (v+u) = e v}
      zero_mem' := fun v => by rw [add_zero]
      add_mem' := fun {u u'} h k v => by rw [← add_assoc,k (v+u),h v] }
  simpa [e] using generate s (fun _ h _ => period _ trail_digits _ _ _ h) g 0

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Shifts
