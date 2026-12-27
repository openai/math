module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Cir.Certified
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Products

Cartesian products of certified witness sets realize product tensors,
and replicating ordinary witness sets realizes replicated tensors.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Cir

open scoped Classical
open Fintype

variable {L : Type} [AddMonoid L] [Masks L] [Fintype L]
variable {α β : Type} [View α] [View β] {c d : ℕ}

section

variable {Ω Θ : Type} [Fintype Ω] [Fintype Θ]

omit [Fintype Ω] [Fintype Θ] [AddMonoid L] [Masks L] [Fintype L] in
private lemma sees_push (f : Oracle Θ L) (p : Θ → Ω) (x : Ω → L → α) (a : L → α) :
    (f.push p).Sees x a ↔ f.Sees (fun t => x (p t)) a := Iff.rfl

private lemma pair {x : Ω → L → α} {v : Ω → ℚ} {y : Θ → L → β} {w : Θ → ℚ}
    (h : Frame c x v) (k : Frame d y w) :
    Frame (c+d) (fun t : Ω × Θ => fun l => (x t.1 l, y t.2 l)) (fun t => v t.1 * w t.2) := by
  obtain ⟨_,_,a,ia,p⟩ := h.claim
  obtain ⟨_,_,b,ib,q⟩ := k.claim
  refine Frame.build ((p.pull Prod.fst).and (q.pull Prod.snd))
    (fun t l => (a t.1 l,b t.2 l)) ?_ ?_ ?_
  · intro r s e
    exact Prod.ext (ia (funext fun l => (Prod.mk.inj (congrFun e l)).1))
      (ib (funext fun l => (Prod.mk.inj (congrFun e l)).2))
  · rw [card_prod, add_mul, pow_add]
    exact Nat.mul_le_mul h.1 k.1
  simp only [sees_push]
  rintro f ⟨⟨r,hr,hx⟩,⟨s,hs,hy⟩⟩
  exact ⟨(r,s), .pair hr hs, .pair hx hy, hr,hs⟩

theorem tensor {x : (L → α) → ℚ} {y : (L → β) → ℚ}
    (h : Sim c x) (k : Sim d y) :
    Sim (c+d) (fun z : L → α × β ↦ x (fun l ↦ (z l).1) * y (fun l ↦ (z l).2)) := by
  obtain ⟨A,_,a,v,F,rfl⟩ := sim_frame.mp h
  obtain ⟨B,_,b,w,G,rfl⟩ := sim_frame.mp k
  refine sim_frame.mpr ⟨_,_,_,_,pair F G, ?_⟩
  funext z
  rw [mass, mass, Finset.sum_mul_sum, mass, sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [funext_iff, Prod.ext_iff, forall_and, ite_and]
  split_ifs <;> simp

end

section

variable {I : Type} [Fintype I] {A : I → Type} [∀ i, View (A i)]

private lemma family {Ω : I → Type} [∀ i, Fintype (Ω i)] {x : ∀ i, Ω i → L → A i}
    {v : ∀ i, Ω i → ℚ} {m : I → ℕ} (h : ∀ i, Frame (m i) (x i) (v i)) :
    Frame (∑ i, m i) (fun t : (∀ i, Ω i) => fun l i => x i (t i) l)
      (fun t => ∏ i, v i (t i)) := by
  choose K V key inj p using (fun i => (h i).claim)
  refine Frame.build (Charge.all (fun i => (p i).pull (fun t : ∀ i, Ω i => t i)))
    (fun t l i => key i (t i) l) ?_ ?_ ?_
  · intro r s e
    exact funext fun i => inj i (funext fun l => congrFun (congrFun e l) i)
  · rw [card_pi, Finset.sum_mul, ← Finset.prod_pow_eq_pow_sum]
    exact _root_.Finset.prod_le_prod fun i _ => (h i).1
  simp only [sees_push]
  intro f hf
  choose w hw hx using hf
  exact ⟨w,.pi hw,.pi hx,hw⟩

theorem pi {u : ∀ i, (L → A i) → ℚ} {m : I → ℕ}
    (h : ∀ i, Sim (m i) (u i)) :
    Sim (∑ i, m i) (fun t : L → ∀ i, A i ↦ ∏ i, u i (fun l ↦ t l i)) := by
  choose Ω f x v F eq using fun i => sim_frame.mp (h i)
  refine sim_frame.mpr ⟨_,_,_,_,family F, ?_⟩
  funext a
  simp_rw [eq,mass]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Finset.prod_ite_zero, Finset.mem_univ, forall_const, funext_iff]
  simp [forall_comm (α := I)]

end

section Replica

private def copy (g : Gate3 Unit) : Gate3 L where
  table _ := g.table (g.mask ())
  small _ := g.small _
  shift _ := 0
  mask _ := false
  allowed := Masks.no

private lemma copy_eval (g : Gate3 Unit) (x : Fin 3 → L → Bool) :
    (copy g).eval x = ∏ l, g.eval (fun i _ => x i l) := by
  simp [copy,Gate3.eval,Gate3.atLane]

variable {Ω : Type}

private def lift (x : Ω → Unit → α) (t : L → Ω) (l : L) : α := x (t l) ()

private def lane (f : Oracle (L → Ω) L) (l : L) : Oracle Ω Unit where
  run s _ := f.run (lift s) l
  const b := funext fun _ => congrFun (f.const b) l

omit [AddMonoid L] [Masks L] [Fintype L] in
private lemma lift_sees (f : Oracle (L → Ω) L) (x : Ω → Unit → α) (t : L → Ω)
    (h : ∀ l, (lane f l).Sees x (x (t l))) :
    f.Sees (lift x) (lift x t) :=
  fun s hs => funext fun l => congrFun (h l s hs) ()

private lemma replicate_charge {v : Ω → ℚ} {P : Oracle Ω Unit → Prop}
    {D : Oracle Ω Unit → Ω → Prop} (h : Charge c v P D) :
    Charge c (fun t => ∏ l : L, v (t l)) (fun f => ∀ l, P (lane f l))
      (fun f t => ∀ l, D (lane f l) (t l)) := by
  obtain ⟨s,b,rfl,k⟩ := h
  let a : Sheet (L → Ω) L :=
    { T := s.T
      gate := fun i => copy (s.gate i)
      read := fun i j => lift (s.read i j)
      actual := by
        intro i t; rw [copy_eval]
        exact Finset.prod_ne_zero_iff.mpr fun l _ => s.actual _ (t l) }
  refine ⟨a,b,?_,?_⟩
  · funext t
    simp only [a,Sheet.sign,copy_eval]
    rw [Finset.prod_comm]; rfl
  intro f hf
  have pass l : s.pass (lane f l) := by
    intro i
    have h := hf i
    simp only [a,copy_eval,Finset.prod_ne_zero_iff] at h
    exact h l (Finset.mem_univ _)
  refine ⟨fun l => (k _ (pass l)).1,?_⟩
  rintro t d _ ⟨i,j,rfl⟩
  exact funext fun l => congrFun ((k _ (pass l)).2 _ (d l) _ ⟨i,j,rfl⟩) ()

private lemma replicate [Fintype Ω] {x : Ω → Unit → α} {v : Ω → ℚ}
    (h : Frame c x v) :
    Frame c (lift x) (fun t => ∏ l : L, v (t l)) := by
  obtain ⟨_,_,k,inj,p⟩ := h.claim
  refine Frame.build (replicate_charge p) (lift k) ?_ ?_ ?_
  · intro a b he
    exact funext fun l => inj (funext fun _ => congrFun he l)
  · rw [card_fun,pow_mul]
    exact Nat.pow_le_pow_left (by simpa using h.1) _
  intro f hf
  choose t hk hx using hf
  exact ⟨t,lift_sees _ _ _ hk,lift_sees _ _ _ hx,hk⟩

theorem of_easy {z : α → ℚ} (h : Easy c z) :
    Sim c (fun a : L → α => ∏ l, z (a l)) := by
  obtain ⟨Ω',_,x,v,F,rfl⟩ := easy_frame.mp h
  refine sim_frame.mpr ⟨_,_,_,_,replicate F, ?_⟩
  funext a
  unfold mass
  rw [Fintype.prod_sum]
  simp [Finset.prod_ite_zero, funext_iff, lift]

end Replica
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Cir
