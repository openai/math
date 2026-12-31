module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Film.Tray.Specialize
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Kaleid.System

/-!
# Ternary resolution boxes

Use a mesh size with denominator divisible by 2 and 3.
With shifted bins the exact kernels are localized *strictly*
within 1 step of the bin's reference point. Hence a tuple of
equal frequencies goes unambiguously in the center bin.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
namespace Film

open Zoom Kaleid Kaleid.Air Filter
open scoped Topology RealInnerProductSpace
set_option autoImplicit false
variable {D : Tube}

namespace Tray

lemma three : seats.card ≤ 3 := by simp [seats]

structure Platter (k d : ℕ) (ε : ℝ) where
  C : ℝ
  K : Device (6*k)
  image : Image 3 C d K
  big : 100 ≤ 6*k
  blur : C * h (6*k)^2 < h (6*k) / 4
  fine : 2 * h (6*k) ≤ ε

variable {k d : ℕ} {ε : ℝ}

abbrev Bin (k : ℕ) := Fin (6*k+1)
abbrev Box3 (k : ℕ) := Bin k × Bin k × Bin k

def mark (i : Bin k) := (i.val : ℝ)*h (6*k)
def Nearer (i : Bin k) (a) := |a-mark i| < h (6*k)

namespace Platter

variable (p : Platter k d ε)
include p

def entry (s : Box3 k) : Lens :=
  fun D n => cell ((p.image.exact D n).kernel three (row s.1 s.2.1 s.2.2))

lemma size : (100 : ℝ) ≤ (↑(6*k : ℕ) : ℝ) := by exact_mod_cast p.big
lemma step_pos : 0 < h (6*k) := one_div_pos.mpr (by linarith [p.size])
lemma step_le : h (6*k) ≤ 1/100 := one_div_le_one_div_of_le (by norm_num) p.size

lemma step : (↑(6*k : ℕ) : ℝ)*h (6*k) = 1 := by
  rw [h,mul_one_div,div_self]; linarith [p.size]


lemma near_of {i : Bin k} {a : ℝ}
    (ha : a ∈ Set.Icc (endpt 3 (6*k) i.val - p.C * h (6*k)^2)
      (endpt 3 (6*k) (i.val+1) + p.C * h (6*k)^2)) :
    Nearer i a := by
  have l : mark i - 3 * h (6*k) / 4 ≤ endpt 3 (6*k) i.val := by
    unfold mark endpt
    split
    · next z => rw [z,Nat.cast_zero]; linarith [p.step_pos]
    · rw [dite_eq_left (by omega)]
      unfold subdiv; dsimp only
      rw [Nat.cast_sub (by omega)]
      push_cast; exact le_of_eq (by ring)
  have r : endpt 3 (6*k) (i.val+1) ≤ mark i + h (6*k) / 4 := by
    unfold mark
    rcases lt_or_eq_of_le (show i.val ≤ 6*k by omega) with lt|eq
    · rw [show endpt 3 (6*k) (i.val+1) = subdiv 3 ⟨_,lt⟩ from endpt_cut 3 ⟨_,lt⟩]
      unfold subdiv; dsimp only; push_cast; exact le_of_eq (by ring)
    · rw [eq,endpt_one,p.step]
      linarith [p.step_pos]
  exact abs_lt.mpr ⟨by linarith [ha.1,p.blur],by linarith [ha.2,p.blur,p.step_pos]⟩

lemma snap {i j : Bin k} (h : Nearer i (mark j)) : i = j := by
  unfold Nearer mark at h
  rw [← sub_mul,abs_mul,abs_of_pos p.step_pos] at h
  have b := abs_lt.mp ((mul_lt_mul_iff_left₀ p.step_pos).mp (h.trans_eq (one_mul _).symm))
  apply Fin.ext
  have c : (i.val : ℝ) < j.val + 1 ∧ (j.val : ℝ) < i.val + 1 :=
    ⟨by linarith,by linarith⟩
  norm_cast at c
  omega


variable {n : ℕ} {u : Spot D}

lemma localize {s : Box3 k} {a b c} {x y z}
    (hx : u.Pure a x) (hy : u.Pure b y) (hz : u.Pure c z)
    (sum : a+b+c = 1) (ne : u.op (p.entry s D n x y z) ≠ 0) :
    Nearer s.1 a ∧ Nearer s.2.1 b ∧ Nearer s.2.2 c := by
  have R : Row u.val seats (row a b c) 0 (row x y z) 1 := by
    refine ⟨?_,le_rfl,?_,by simpa using Air.Pure.one (D := D),?_⟩
    · simpa [seats,row] using And.intro hx.nn (And.intro hy.nn hz.nn)
    · simpa [seats,row] using And.intro hx.mark (And.intro hy.mark hz.mark)
    · simp [seats,row]; linarith
  have nr : p.K D n seats (row s.1 s.2.1 s.2.2) (row x y z) 1 ≠ 0 := by
    intro e; apply ne
    change u.op (slot _ _ _ _ (p.K _ _ _ _ _ _)) = 0
    rw [e,map_zero,map_zero]
  have q := (p.image.exact _ _).loc three u.pos R nr
  exact ⟨p.near_of (q 0 (by simp [seats])),p.near_of (q 1 (by simp [seats])),
    p.near_of (q 2 (by simp [seats]))⟩


lemma entry_eq (s : Box3 k) (x y z : Air D) :
    p.entry s D n x y z =
    slot D .ab 1 2 (p.K D n seats (row s.1 s.2.1 s.2.2) (row x y z) 1) := rfl

lemma turn (i j l) (x y z : Air D) :
    p.entry (i,j,l) D n x y z = p.entry (j,l,i) D n y z x := by
  rw [p.entry_eq,p.entry_eq]
  refine congrArg _ (congrFun ((p.image.exact _ _).symmetry three three ?_) 1)
  simp [seats,row,bag]
  rw [Multiset.cons_swap]
  exact congrArg _ (Multiset.cons_swap _ _ 0)

lemma flip (i l) (x y z : Air D) :
    p.entry (i,i,l) D n x y z = p.entry (i,i,l) D n y x z := by
  rw [p.entry_eq,p.entry_eq]
  refine congrArg _ (congrFun ((p.image.exact _ _).symmetry three three ?_) 1)
  simp [seats,row,bag]
  exact Multiset.cons_swap ..

variable (n)

def frontCell (i : Bin k) (x y : Air D) :=
  slot D .ab 1 2 (p.K D n {0} (row i 0 0) (row x 0 0) y)

open Function (update)

lemma front_sum (i) (x y z : Air D) :
    ∑ j, ∑ l, p.entry (i,j,l) D n x y z = p.frontCell n i x (y*z) := by
  have K := p.image.exact D n
  have e (j l) : row i j l = update (update (row i 0 0) 1 j) 2 l := by
    ext m
    match m with
    | 0 | 1 | 2 => simp [row]
    | _+3 => rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega)]; rfl
  have pair : seats.erase 2 = {0,1} := by decide
  simp_rw [p.entry_eq]
  conv_lhs => enter [2,j,2,l]; rw [e]
  simp_rw [← map_sum,K.step three 2 (by simp [seats]),pair]

  rw [K.step (by simp) 1 (by simp),mul_one,
    show ({0,1} : Finset ℕ).erase 1 = {0} by decide]
  unfold frontCell
  refine congrArg _ (congrFun (K.symmetry (by simp) (by simp) ?_) (y*z))
  simp [row,bag]

lemma total (x y z : Air D) :
    ∑ s : Box3 k, p.entry s D n x y z = slot D .ab 1 2 (x*y*z) := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type,p.front_sum,frontCell,← map_sum]
  have e (i : Bin k) : row i 0 0 = update (0 : Kaleid.Label (6*k)) 0 i := by
    funext m
    match m with
    | 0 | 1 | 2 => simp [row]
    | _+3 => rw [Function.update_of_ne (by omega)]; rfl
  have K := p.image.exact D n
  simp_rw [e]
  rw [K.step (by simp) 0 (by simp), Finset.erase_singleton,K.empty,mul_assoc]

  rfl

variable (u)
lemma whole {x y z : Air D} (h : x*y*z ∈ sector) :
    ∑ s : Box3 k, u.op (p.entry s D n x y z) = u.op (x*y*z) := by
  rw [← map_sum,p.total,slot_eq,cap_full _ h.1.2,cap_zero _ (s := true) h.2.2,sub_zero,u.op_front]

lemma exact_entry {i j l : Bin k} {x y z : Air D}
    (h : x*y*z ∈ sector)
    (hx : u.Pure (mark i) x) (hy : u.Pure (mark j) y) (hz : u.Pure (mark l) z)
    (sum : mark i + mark j + mark l = 1) :
    u.op (p.entry (i,j,l) D n x y z) = u.op (x*y*z) := by
  rw [← p.whole n u h]
  symm
  apply Finset.sum_eq_single_of_mem (i,j,l) (Finset.mem_univ _)
  rintro ⟨i,j,l⟩ _ ne
  by_contra h
  obtain ⟨a,b,c⟩ := p.localize hx hy hz sum h
  exact ne (Prod.ext (p.snap a) (Prod.ext (p.snap b) (p.snap c)))

lemma close {i : Bin k} {a b : ℝ} (ha : Nearer i a) (hb : Nearer i b) :
    |a-b| ≤ ε :=
  calc
    _ ≤ |a-mark i| + |b-mark i| := by
      rw [abs_sub_comm b]
      exact abs_sub_le _ _ _
    _ ≤ _ := by unfold Nearer at *; linarith [p.fine]

lemma self (i : Bin k) : Nearer i (mark i) := by
  rw [Nearer,sub_self,abs_zero]; exact p.step_pos

lemma local_entry (i j l : Bin k) :
    Localized u (p.entry (i,j,l) D n) ε (mark i) (mark j) (mark l) := by
  intro a b c x y z hx hy hz sum ne
  obtain ⟨h,t,e⟩ := p.localize hx hy hz sum ne
  exact ⟨p.close h (p.self i),p.close t (p.self j),p.close e (p.self l)⟩

lemma central_bin {i : Bin k} (hi : mark i = 1/2) :
    Central₂ u (p.entry (i,i,0) D n) ε := by
  have z : mark (0 : Bin k) = 0 := by simp [mark]
  refine ⟨fun x y => p.flip ..,by simpa [hi,z] using p.local_entry n u i i 0,?_⟩
  intro x px hx
  rw [← hi] at px
  rw [pow_two,← mul_one (x*x)]
  apply p.exact_entry n u (by simpa using mul_mem hx hx) px px
  · rw [z]; exact u.one
  rw [hi,z]; norm_num

lemma central_tern {i : Bin k} (hi : mark i = 1/3) :
    Central₃ u (p.entry (i,i,i) D n) ε := by
  refine ⟨fun x y z => p.turn ..,by simpa [hi] using p.local_entry n u i i i,?_⟩
  intro x px hx
  rw [← hi] at px
  rw [pow_succ,pow_two]
  exact p.exact_entry n u (mul_mem (mul_mem hx hx) hx) px px px (by rw [hi]; norm_num)

lemma center {O : Type} [CommRing O] (P : Params O) :
    ∃ s, IsCenter P (p.entry s) ε := by
  rcases P.two_three with hp|hp
  · let i : Bin k := ⟨3*k,by omega⟩
    have a := p.step
    have b : mark i = 1/2 := by
      unfold mark; dsimp [i]; push_cast at a ⊢; linarith
    exact ⟨(i,i,0),fun _ u n => ⟨fun _ => p.central_bin n u b,by omega⟩⟩
  · let i : Bin k := ⟨2*k,by omega⟩
    have a := p.step
    have b : mark i = 1/3 := by
      unfold mark; dsimp [i]; push_cast at a ⊢; linarith
    exact ⟨(i,i,i),fun _ u n => ⟨by omega,fun _ => p.central_tern n u b⟩⟩

end Platter

end Tray

end Film

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
