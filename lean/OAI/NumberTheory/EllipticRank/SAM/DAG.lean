module
public import OAI.NumberTheory.EllipticRank.SAM.Cast
public import OAI.NumberTheory.EllipticRank.SAM.Decay

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

open Deck
open scoped Clock

theorem mid_self (X : V.Flag) : X.mid X = X := by
  ext1 t
  rw [Flag.mid,Flag.cut_scale (by norm_num)]
  apply le_antisymm
  · rw [Flag.cut_add_le]
    intro a b l
    rcases le_total a b with h|h
    · exact inf_le_right.trans (X.antitone (by linarith only [l,h]))
    · exact inf_le_left.trans (X.antitone (by linarith only [l,h]))
  · simpa using Flag.le_cut_add (X:=X) (Y:=X) (show t / (1/2) ≤ t+t by linarith)

theorem flag_const (F : ℕˢ → V.Flag) (lF : Legal F)
    {a b : ℕˢ} (h : a ≤ b) (m : G.Mod b)
    (st : ∀ i, a ≤ i → i < b → F (i+1) = F i) : F b = F a := by
  ext1 t
  have k (U : V.Sub) : ((F b).cut t ⊓ U).dim = ((F a).cut t ⊓ U).dim := by
    let f (i : ℕˢ) := ((F (a+i)).cut t ⊓ U).dim
    have l : Legal f := by legal
    have s (i : ℕˢ) (r : i < b-a) : f (i+1) = f i := by
      unfold f
      rw [← add_assoc,st _ (by standardize; omega) (by standardize with r; omega)]
    have mm : G.Mod (b-a : ℕˢ) := by
      have : b-a ≤ b := by standardize; omega
      trop [(hnatCast_le (α:=ℝ)).mpr this]
    have e := (l.descend mm (fun i r => (s i r).le)).antisymm (l.ascend mm (fun i r => (s i r).ge))
    simpa [f,show a+(b-a)=b by standardize with h; omega] using e
  trans (F b).cut t ⊓ (F a).cut t
  · symm; apply Sub.eq_of_le_of_dim_ge inf_le_left; rw [inf_comm,←k,inf_idem]
  · apply Sub.eq_of_le_of_dim_ge inf_le_right; rw [k,inf_idem]

variable {n : ℕˢ} {I J : NSA.Obj.{0}}

abbrev Op (I J : NSA.Obj.{0}) := I ⟶ᵢ J ⟶ᵢ I

/-- DAG midpoint execution, nodes scheduled by rank with randomness
per rank. No assumptions on rank assignment globally: step applies at each actual
descending gate and fresh slot in range. -/
structure DAG (c : Clock G) (r : I ⟶ᵢ fixed ℕ) (a b : Op I J)
    (X : I → V.Flag) (Y : Deck n J → I → V.Flag) : Prop where
  lic : Legal Y
  within (x i) : (Y x i).Within 0 1
  zero (x i) : r i = 0 → (Y x i).d (X i) ^ 2 ≺ₐ[c.d] 1
  fresh (x t j i) : t < n → r i ≤ t → Y (write x t j) i = Y x i
  step (x t j i) : t < n → r i = t+1 → r (a i j) ≤ t → r (b i j) ≤ t →
    Y (write x t j) i = (Y x (a i j)).mid (Y x (b i j))

@[internal] def DAG.policy (n : ℕˢ) (r : I ⟶ᵢ fixed ℕ) (a : Op I J) : Policy n I J :=
  ★(fun t _ j i => if r i = t+1 then a i j else i)

theorem DAG.run (c : Clock G) [c.Fast] [Nonempty J] (w : (n : ℝˢ) ≼ c.t)
    (r : I ⟶ᵢ fixed ℕ) (a b : Op I J) (X : I → V.Flag)
    (lX : Legal X) (bX : ∀ i, (X i).Within 0 1) (vol : V.dim ≼ₐ[c.d] 1) :
    ∃ Y : Deck n J → I → V.Flag, DAG c r a b X Y := by
  classical
  let z : J := Classical.ofNonempty
  obtain ⟨y,h⟩ := Cast.run c w z (policy n r a) (policy n r b) X lX bX vol
  have := h.lic
  have step := h.step
  have p (d : Op I J) t x j i : policy n r d t x j i = if r i = t+1 then d i j else i :=
    by standardize; congr!
  simp only [p] at step
  have fixed x t j i (tn : t < n) (l : r i ≤ t) :
      y (t+1) (write x t j) i = y t x i := by
    have : r i ≠ t+1 := by standardize with l; omega
    rw [step t tn,ite_eq_right this,ite_eq_right this,mid_self]
  have eq t x i (le : t ≤ n) (l : r i ≤ t) : y n x i = y t x i := by
    refine flag_const (fun s => y s x i) (by legal) le (by trop) ?_
    intro s ts sn
    simpa only [write_get] using fixed x s (get z x s) i sn (l.trans ts)
  refine ⟨y n,by legal,h.within n,?_,?_,?_⟩
  · intro x i e
    rw [eq 0 x i (by standardize; omega) e.le]
    exact h.zero x i

  · intro x t j i tn l
    rw [eq (t+1) _ _ (by standardize with tn; omega) (by standardize with l; omega),
      fixed x t j i tn l, eq t x i tn.le l]
  · intro x t j i tn e u v
    rw [eq (t+1) _ _ (by standardize with tn; omega) e.le,
      step t tn, ite_eq_left e, ite_eq_left e, eq t x _ tn.le u, eq t x _ tn.le v]

end OAI.NumberTheory.EllipticRank.SAM
