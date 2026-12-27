module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal.Fock
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TensorDefs
public import Mathlib.Basic.Complex.Basic

/-!
# Sweeps

Algebraic syntax generating tests on finite configurations of scored points in a
plane. Each factor contributes its degree times its score to the weight of a
sweep.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal
open BSD.H BSD.Flat

abbrev Point := ℂ × ℝ

open Fock in
inductive Sweep (F : Fock) (b : Box Point) (A : Finset Point)
    : (b.I → F.M) → ℕ → ℝ → Prop
  | empty (q : ℚ) : Sweep F b A (fun _ => q • 1) 0 0
  | port {p u d} (hp : p ∈ A) (loc : b.fmt.Local p u)
      (gr : ∀ i, F.Gr d (u i)) : Sweep F b A u d (d*p.2)
  | mul {u v d e w z} : Sweep F b A u d w → Sweep F b A v e z →
      Sweep F b A (fun i => u i * v i) (d+e) (w+z)

namespace Sweep
variable {F : Fock} {b : Box Point} {A B : Finset Point}
    {u : b.I → F.M} {d : ℕ} {w : ℝ}

theorem one : Sweep F b A (fun _ => 1) 0 0 := by
  simpa only [one_smul] using empty (F:=F) (b:=b) (A:=A) 1

theorem scale (h : Sweep F b A u d w) (q : ℚ) :
    Sweep F b A (fun i => q • u i) d w := by
  simpa using (empty q).mul h

theorem grade (h : Sweep F b A u d w) (i) : F.Gr d (u i) := by
  induction h with
  | empty => exact .smul .one _
  | port _ _ g => exact g i
  | mul _ _ ih jh => exact ih.mul jh

theorem mono (h : Sweep F b A u d w) (g : A ⊆ B) : Sweep F b B u d w := by
  induction h with
  | empty => exact .empty _
  | port hp l gr => exact .port (g hp) l gr
  | mul _ _ ih jh => exact ih.mul jh

theorem of_empty (h : Sweep F b ∅ u d w) :
    d = 0 ∧ w = 0 ∧ ∃ q : ℚ, ∀ i, u i = q • 1 := by
  induction h with
  | empty q => exact ⟨rfl,rfl,q,fun _ => rfl⟩
  | port hp => simp at hp
  | mul _ _ ih jh =>
    obtain ⟨rfl,rfl,q,hq⟩ := ih
    obtain ⟨rfl,rfl,r,hr⟩ := jh
    exact ⟨rfl,zero_add _,r*q,fun i => by simp [hq,hr,mul_smul]⟩

theorem of_single {p} (h : Sweep F b {p} u d w) :
    w = d*p.2 ∧ b.fmt.Local p u := by
  induction h with
  | empty => exact ⟨by simp,fun _ _ _ => rfl⟩
  | port hp l => obtain rfl := Finset.mem_singleton.mp hp; exact ⟨rfl,l⟩
  | mul _ _ ih jh => exact ⟨by simp [ih.1,jh.1,add_mul],fun _ _ e => by dsimp; rw [ih.2 e,jh.2 e]⟩

theorem split (h : Sweep F b (A ∪ B) u d w) :
    ∃ x a k y s t, Sweep F b A x a k ∧ Sweep F b B y s t ∧
      (∀ i, u i = x i * y i) ∧ d = a+s ∧ w = k+t := by
  induction h with
  | empty q =>
    exact ⟨_,_,_,_,_,_,empty q,one,fun i => (mul_one _).symm,rfl,(zero_add _).symm⟩
  | port hp l g =>
    rcases Finset.mem_union.mp hp with h | h
    · exact ⟨_,_,_,_,_,_,.port h l g,one,fun _ => (mul_one _).symm,rfl,(add_zero _).symm⟩
    · exact ⟨_,_,_,_,_,_,one,.port h l g,fun _ => (one_mul _).symm,
        (zero_add _).symm,(zero_add _).symm⟩
  | mul _ _ ih jh =>
    obtain ⟨x,a,k,y,s,t,hx,hy,h,rfl,rfl⟩ := ih
    obtain ⟨x',a',k',y',s',t',hx',hy',g,rfl,rfl⟩ := jh
    refine ⟨_,_,_,_,_,_,(hx.mul hx').scale ((-1)^(s*a')),hy.mul hy',fun i => ?_,
      add_add_add_comm ..,add_add_add_comm ..⟩
    dsimp
    rw [h,g,mul_assoc,← mul_assoc (y i),(hy.grade i).super (hx'.grade i)]
    simp [mul_assoc]

theorem reindex (h : Sweep F b A u d w)
    (c : Box Point) (j : c.I → b.I)
    (hj : ∀ p i i', c.fmt.agrees p i i' → b.fmt.agrees p (j i) (j i')) :
    Sweep F c A (fun i => u (j i)) d w := by
  induction h with
  | empty => exact .empty _
  | port hp l g => exact .port hp (fun _ _ e => l (hj _ _ _ e)) fun _ => g _
  | mul _ _ ih jh => exact ih.mul jh

theorem fst (h : Sweep F b A u d w) (c) :
    Sweep F (b.prod c) A (fun i => u i.1) d w :=
  h.reindex _ _ fun _ _ _ e => e.1

theorem snd (h : Sweep F b A u d w) (c : Box Point) :
    Sweep F (c.prod b) A (fun i => u i.2) d w :=
  h.reindex _ _ fun _ _ _ e => e.2

theorem left (h : Sweep F b A u d w) (K) :
    Sweep (F.pair K) b A (fun i => F.L K (u i)) d w := by
  induction h with
  | empty => simp only [map_smul,Fock.L_one]; exact .empty _
  | port hp l g =>
    exact .port hp (fun _ _ e => congrArg _ (l e)) fun i => (g i).left K
  | mul _ _ ih jh => simp only [Fock.L_mul]; exact ih.mul jh

theorem right (h : Sweep F b A u d w) (K : Fock) :
    Sweep (K.pair F) b A (fun i => K.R F d (u i)) d w := by
  induction h with
  | empty => simp only [map_smul,Fock.R_one]; exact .empty _
  | port hp l g =>
    exact .port hp (fun _ _ e => congrArg _ (l e)) fun i => (g i).right K
  | mul _ _ ih jh => simp only [Fock.R_mul]; exact ih.mul jh


theorem splitPlacement (h : Sweep F b A u d w)
    {C} (a t : ℝ) (f g : Point → Point)
    (hf : ∀ p ∈ A, f p ∈ B) (hg : ∀ p ∈ A, g p ∈ C)
    (hs : ∀ p ∈ A, p.2 ≤ a * (f p).2 + t * (g p).2) :
    ∃ y z, Sweep F (b.push f) B u d y ∧ Sweep F (b.push g) C u d z ∧
      w ≤ a*y + t*z := by
  induction h with
  | empty q =>
    exact ⟨_,_,empty q,empty q,by simp⟩
  | @port p u d hp l gr =>
    refine ⟨_,_,.port (hf p hp) (l.map f) gr,.port (hg p hp) (l.map g) gr,
      le_trans (mul_le_mul_of_nonneg_left (hs p hp) (Nat.cast_nonneg (α:=ℝ) d)) ?_⟩
    exact le_of_eq (by ring)
  | mul _ _ ih jh =>
    obtain ⟨_,_,a,b,c⟩ := ih
    obtain ⟨_,_,a',b',c'⟩ := jh
    exact ⟨_,_,a.mul a',b.mul b', (add_le_add c c').trans (le_of_eq (by ring))⟩

end Sweep
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal
