module

public import OAI.NumberTheory.EllipticRank.Ambient.Supply.Ensemble
public import OAI.NumberTheory.RankCircuits.Frost.Spin

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

namespace Rect

open Frost Real NumberField Module DeskTheory Usher

variable {K L J : Type} [Field K] [NumberField K] {S : Scene}
  {P : Setup K S} {α : Type}

local notation "D" => (finrank ℚ K : ℝ)
local notation "C" => (D * Nat.card L)
local notation "ΣK" => Gal(K/ℚ)

variable [Fintype J] [Fintype L] [Nonempty L] [Grading P] (k : Kit K)
  {I : Type} [Fintype I] [Nonempty I]

theorem fresh (u : J → ℝ) :
    ∃ (α : Type) (x : Desk P α) (f : α → I → J → Rod K L),
      Function.Injective f ∧ (∀ a i j, Frost.Fits k (u j) (f a i j)) ∧
      C * ∑ j, u j ≤ x.e / Nat.card I ∧ x.ht ≤ 0 := by
  choose α x f inj bd e h using fun j =>
    rod_block (P := P) (I := I) (L := L) k (u j)
  refine ⟨_,Desk.pi x,fun a i j => f j (a j) i,
    fun _ _ q => funext fun j => inj j
      (funext fun i => congrFun (congrFun q i) j),
    fun _ _ j => bd j _ _,?_,?_⟩
  · rw [Desk.e_pi,Finset.mul_sum,Finset.sum_div]
    exact Finset.sum_le_sum fun j _ => e j
  · exact (Desk.ht_pi x).trans (Finset.sum_nonpos fun j _ => h j)

variable [PrismAPI] [IsGalois ℚ K]

omit [PrismAPI] [IsGalois ℚ K] [Fintype L] [Nonempty L] [Fintype J] in
theorem coherent_zero : Coherent (0 : Cols K L J) 1 :=
  ⟨one_ne_zero,fun _ _ => by simp; exact integral_zero⟩

omit [PrismAPI] [IsGalois ℚ K] [Nonempty L] in
theorem form_zero (σ) (p : Letter K L J) (i) :
    form 0 1 σ p i = p.2 i := by
  ext
  rw [form_value σ coherent_zero]
  simp

theorem cube_walk (n : ℕ) (s : Stamp) (u : J → ℝ) (v : ℝ) :
    ∃ B : Batch P k n s (0 : Cols K L J) 1 u v,
      C * ∑ j, u j ≤ B.floor ∧ B.price ≤ 0 := by
  obtain ⟨α,x,f,inj,bd,e,h⟩ := fresh (P := P) (I := Unit) (L := L) k u
  let r (a) (i) : Letter K L J := (f a i,0)
  refine ⟨⟨Unit,α,x,r,?_,?_⟩,?_,?_⟩
  · intro i σ b
    change (hue P n s σ).check x (fun a => form 0 1 σ (r a i) b)
    simp_rw [form_zero]
    exact (hue P n s σ).zero
  · exact fun i a => ⟨bd a i,fun _ => by simp [r]; positivity⟩
  · change _ ≤ x.H r / _
    rw [x.H_inj (fun _ _ q => inj (funext fun i => congrArg Prod.fst (congrFun q i)))]
    exact e
  · exact div_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg _)

theorem direct_walk {n : ℕ} {s : Stamp} {c g v : ℝ}
    (pack : Sharp.Packets P c) (hn : 0 < s.m n) (hv : 0 ≤ v) (hg : 1 ≤ g)
    (u : J → ℝ) :
    ∃ B : Batch P k n s (0 : Cols K L J) 1 u v,
      C * ((∑ j, u j) + (v - bill s n g 1)) ≤ B.floor ∧
      B.price ≤ C * duty s n c g v 0 := by
  obtain ⟨a',sw,en,ht⟩ := all_paint pack k s hn hv hg
  let b := a'.spread (Equiv.refl (a'.I × L))
  have copy : a'.Copy b.batch := a'.copy_spread _
  have sw' (σ) := (sw σ).copy copy
  obtain ⟨α,x,l,il,bl,el,hl⟩ := fresh (P := P) (I := a'.I) (L := L) k u
  let f (t : α × b.α) (i : a'.I) : Letter K L J :=
    (l t.1 i,fun j => b.signal t.2 (i,j))
  have inj : Function.Injective f := fun _ _ h => Prod.ext
    (il (funext fun i => congrArg Prod.fst (congrFun h i)))
    (b.inj (funext fun i => congrFun (congrArg Prod.snd (congrFun h i.1)) i.2))
  refine ⟨⟨a'.I,_,x.pair b.desk,f,?_,?_⟩,?_,?_⟩
  · intro i σ j
    let m := hue P n s σ
    change m.check (x.pair b.desk) (fun t => form 0 1 σ (f t i) j)
    simp_rw [form_zero]
    exact m.carry ((sw' σ).tag (i,j))
      ((x.carry_snd b.desk).comp (fun a => b.signal a (i,j)))
  · intro i t
    exact ⟨bl _ _,fun j => ((sw' 1).mem _ (i,j.1) j.2).abs.le⟩
  · change _ ≤ (x.pair b.desk).H f / Nat.card a'.I
    rw [Desk.H_inj _ inj,Desk.e_pair,add_div,mul_add]
    refine add_le_add el ?_
    rw [batch_units L b,mul_comm D, mul_assoc]
    exact mul_le_mul_of_nonneg_left (en.trans_eq copy.e.symm) (by positivity)
  · change (x.pair b.desk).ht / Nat.card a'.I ≤ _
    apply (div_le_div_of_nonneg_right ((x.ht_pair _).trans (add_le_of_nonpos_left hl))
      (Nat.cast_nonneg _)).trans
    rw [batch_units L b,mul_comm D,mul_assoc (Nat.card L : ℝ) D]
    exact mul_le_mul_of_nonneg_left (copy.h.trans ht) (by positivity)

end Rect
end OAI.NumberTheory.EllipticRank.Casting
