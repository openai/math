module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Prim.Sweep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Covers
import Mathlib.Data.Fintype.Sort
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Lookup and segmented prefix by sweep

Packed signals; store-before-query (respectively rank by index).
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Prim

variable {Ω I J : Type} [Fintype I] [Fintype J] {α : Type} [View α] {b d : ℕ}

open Fintype

theorem lookup [View J] (wi : Thin b J) {t : Ω → J → α}
    (w : Fits b (Function.uncurry t)) (q : Ω → I → J)
    (hi : card I ≤ 2^d) (hj : card J ≤ 2^d) :
    Honors (65536*(d+2)^2*(b+1)*(card I + card J))
      (fun ω ↦ (t ω, q ω)) (fun a i ↦ a.1 (a.2 i)) := by
  classical
  obtain ⟨p,wp,hp,c⟩ := w.encode_nat
  obtain ⟨k,wk,hk,ik⟩ := wi.encode_nat_inj
  let x ω := (t ω,q ω)
  let e (a : (J → α) × (I → J)) := (fun j => p (a.1 j), fun i => k (a.2 i))
  have we : Wired e :=
    (Wired.pi fun j => wp.comp (Wired.id.fst.app j)).pair
      (Wired.pi fun i => wk.comp (Wired.id.snd.app i))
  let y ω := e (x ω)
  have yr : HasReadings y :=
    .prod (.pi (fun _ => readable (fun _ => hp _))) (.pi (fun _ => readable (fun _ => hk _)))
  let r (a : (J → ℕ) × (I → ℕ)) : I ⊕ J → Row :=
    Sum.elim (fun i => ((a.2 i,2),0)) (fun j => ((k j,1),a.1 j))
  have wr : Wired r := by
    apply Wired.pi
    rintro (i|j)
    · exact ((Wired.id.snd.app i).pair (.const 2)).pair (.const 0)
    · exact (Wired.const _).pair (Wired.id.fst.app j)
  have hr a : Ties (r a) := by
    rintro (i|i) (j|j) ne eq
    · rfl
    · rfl
    · simp [r] at eq
    · exact False.elim (ne (congrArg _ (ik (congrArg Prod.fst eq))))
  have pos a : ∀ i, (r a i).1.2 ≠ 0 := by rintro (i|i) <;> simp [r]
  have l : 2^b ≤ 2^(b+2) := Nat.pow_le_pow_right (by decide) (by omega)
  have h : 4 ≤ 2^(b+2) := Nat.pow_le_pow_right (n := 2) (by decide) (show 2 ≤ b+2 by omega)
  have sm ω : ∀ i, smallRow (b+2) (r (y ω) i) := by
    rintro (i|j)
    · exact ⟨(hk _).trans_le l,lt_of_lt_of_le (show 2 < 4 by decide) h,Nat.pow_pos (by decide)⟩
    · exact ⟨(hk _).trans_le l,lt_of_lt_of_le (show 1 < 4 by decide) h,(hp _).trans_le l⟩
  have eq a i : sweep (r (e a)) (.inl i) = p (a.1 (a.2 i)) := by
    simp [sweep, Finset.sum_filter, sum_sum_type, e, r, ik.eq_iff]
  have bd ω : ∀ i, sweep (r (y ω)) i < 2^(b+2) := by
    rintro (i|j)
    · rw [eq]; exact (hp _).trans_le l
    · simp [sweep, Finset.sum_filter, sum_sum_type, r]
  have ci : card (I ⊕ J) ≤ 2^(d+1) := by rw [card_sum, pow_succ]; omega
  have H := (Honors.pre x we (op_sweep y yr r wr hr pos sm bd ci)).map
    (Wired.pi (fun i => Wired.id.app (.inl i)))
  refine (c.pi I).honors ?_ ((H.congr (fun _ => funext (eq _))).mono ?_)
  · rintro a ⟨f,hf⟩ i
    exact PossibleRead.up _ (fun ω => (ω,a.2 i)) ⟨f,hf.map (Wired.id.fst.app _)⟩
  · rw [card_sum]
    generalize card I + card J = n
    ring_nf; omega

theorem lookup_nat
    (e : J → ℕ) (he : Function.Injective e) (wi : ∀ j, e j < 2^b)
    {t : Ω → J → α} (w : Fits b (Function.uncurry t)) (q : Ω → I → J)
    (hi : card I ≤ 2^d) (hj : card J ≤ 2^d) :
    Reads (65536*(d+2)^2*(b+1)*(card I + card J))
      (fun ω ↦ (t ω, fun i ↦ e (q ω i))) (fun ω i ↦ t ω (q ω i)) := by
  let := View.comap e he
  have u : Thin b J := Fits.of_comap _ _ (.nat wi)
  refine Tests.weaken (lookup u w q hi hj).reads ?_
  intro f h
  have k (ω : Ω) :
      f.Sees (fun v => (t v, fun i => e (q v i))) (t ω, fun i => e (q ω i)) →
      f.Sees (fun v => (t v,q v)) (t ω,q ω) := by
    simp only [Fake.sees_prod, Fake.sees_pi]
    rintro ⟨x,y⟩
    refine ⟨x,?_⟩
    rintro i _ ⟨s,hs,rfl⟩
    exact y i s hs
  exact ⟨fun ω g => h ω (k ω g),k⟩

theorem segmented [LinearOrder I] [DecidableEq α] {xs : Ω → I → α} {ys : Ω → I → ℕ}
    (wx : Fits b (Function.uncurry xs)) (hy : ∀ ω, ∑ i, ys ω i < 2^b)
    (hi : card I ≤ 2^d) :
    Honors (65536*(d+2)^2*(b+d+1)*card I)
      (fun ω ↦ (xs ω, ys ω)) (fun a j ↦ ∑ i with i < j ∧ a.1 i = a.1 j, a.2 i) := by
  obtain ⟨p,wp,hp,c⟩ := wx.encode_nat
  let x ω := (xs ω,ys ω)
  let e (a : (I → α) × (I → ℕ)) := (fun i => p (a.1 i), a.2)
  have we : Wired e :=
    (Wired.pi fun i => wp.comp (Wired.id.fst.app i)).pair Wired.id.snd
  let y ω := e (x ω)
  have v ω i : ys ω i < 2^b := lt_of_le_of_lt
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)) (hy ω)
  have yr : HasReadings y :=
    .prod (.pi (fun _ => readable (fun _ => hp _))) (.pi (fun _ => readable (fun _ => v _ _)))
  let o := (orderIsoFinOfCardEq I rfl).symm
  let rank i := (o i).val + 1
  have hr : StrictMono rank := fun _ _ h => Nat.succ_lt_succ (o.strictMono h)
  let t (a : (I → ℕ) × (I → ℕ)) (i : I) : Row := ((a.1 i,rank i),a.2 i)
  have wt : Wired t :=
    Wired.pi fun i => ((Wired.id.fst.app i).pair (.const _)).pair (Wired.id.snd.app i)
  have ht a : Ties (t a) :=
    fun _ _ ne eq => False.elim (ne (hr.injective (congrArg Prod.snd eq)))
  have pos a i : (t a i).1.2 ≠ 0 := Nat.succ_ne_zero _
  have l : 2^b ≤ 2^(b+d+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have k : 2^d < 2^(b+d+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have sm ω i : smallRow (b+d+1) (t (y ω) i) :=
    ⟨(hp _).trans_le l, lt_of_le_of_lt (Nat.succ_le_of_lt ((o i).isLt.trans_le hi)) k,
      (v _ _).trans_le l⟩
  have bd ω i : sweep (t (y ω)) i < 2^(b+d+1) :=
    lt_of_le_of_lt (Finset.sum_le_sum_of_subset (Finset.subset_univ _)) ((hy ω).trans_le l)
  have H := Honors.pre x we (op_sweep y yr t wt ht pos sm bd hi)
  refine (H.congr_sees ?_).mono ?_
  · intro f a h
    have scope i : PossibleRead (Function.uncurry xs) (a.1 i) :=
      PossibleRead.up _ (fun ω => (ω,i)) ⟨f,h.map (Wired.id.fst.app i)⟩
    funext j
    simp only [sweep, t, e, fun i => c.eq_iff (scope i) (scope j), hr.lt_iff_lt, and_comm]
  · ring_nf; omega

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Prim
