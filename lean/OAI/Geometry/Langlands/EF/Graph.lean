module

public import OAI.Geometry.Langlands.EF.XorCore
import OAI.Geometry.Langlands.EF.Fan
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Extract the XOR cover as a graph

We normalize variable reuse. One vertex per pin or hidden bit, and one per
trivalent factor. Each stub stores one of their variables (or a constant).
Take an edge permutation which cycles the instances of each variable; lane
displacements accommodate shifts.
-/

noncomputable section

namespace OAI.Geometry.Langlands.EF

open XGraph

variable {L : Type} [AddGroup L] [Finite L]

private theorem cable {I V H : Type} [Finite V] [Bits H] (pin : I ↪ V)
    (refH : pos H → V)
    (addr : V × Stub → I ⊕ pos H ⊕ Bool) (d : V × Stub → L)
    (api : ∀ i, addr (pin i,0) = .inl i) (dpi : ∀ i, d (pin i,0) = 0)
    (ah : ∀ j, addr (refH j,0) = .inr (.inl j)) (dh : ∀ j, d (refH j,0) = 0)
    (tab : V → (Stub → Bool) → ℤ) (ht : ∀ v o, (tab v o).natAbs ≤ 1) :
    ∃ G : XGraph L I, Nat.card G.V = Nat.card V ∧ ∀ x, G.eval x =
      ∑ᶠ h : L → H, ∏ᶠ l : L, ∏ᶠ v : V, tab v (fun k =>
        Sum.elim (x (l+d (v,k))) (Sum.elim (bits (h (l+d (v,k)))) id) (addr (v,k))) := by
  classical
  obtain ⟨σ,hs⟩ := exists_fiber_fan addr
  let P (v : V) (b : Bool) (o i : Stub → Bool) :=
    o = i ∧ (∀ j, pin j = v → o 0 = b) ∧
    (∀ k a, addr (v,k) = .inr (.inr a) → o k = a)
  let mask (e) := d e - d (σ e)
  let G : XGraph L I := {
    V := V
    perm := σ
    mask := mask
    pin := pin
    table v b o i := if P v b o i then tab v o else 0
    small v b o i := by split; exact ht v o; simp }
  refine ⟨G,rfl,fun x => ?_⟩
  let S (h : L → H) (l : L) (e) :=
    Sum.elim (x (l+d e)) (Sum.elim (bits (h (l+d e))) id) (addr e)
  have get h l j : S h l (refH j,0) = bits (h l) j := by simp [S,ah,dh]
  have inj : Function.Injective S := by
    intro h h' eqn
    funext l
    exact bits.injective (funext fun j => by rw [← get, ← get, eqn])
  let valid (s : L → V × Stub → Bool) l v :=
    P v (G.atPin (x l) v) (fun k => s l (v,k))
      (fun k => s (l + mask (v,k)) (σ (v,k)))
  have bp l j : G.atPin (x l) (pin j) = x l j := pin.injective.extend_apply _ _ _
  have good h l v : valid (S h) l v := by
    refine ⟨funext fun k => ?_,fun j e => ?_,fun k a ha => ?_⟩
    · have perm := (hs addr).mpr (fun _ _ he => he)
      simp [S,mask,perm,add_assoc]
    · subst v
      simp [S,dpi,api,bp]
    · simp [S,ha]
  have range s (h : ∀ l v, valid s l v) : s ∈ Set.range S := by
    refine ⟨fun l => bits.symm (fun j => s l (refH j,0)), ?_⟩
    funext l e
    let y f := s (l + d e - d f) f
    have ref (v) (eqn : addr (v,0) = addr e) (hd : d (v,0) = 0) :
        s (l + d e) (v,0) = s l e := by
      have c : ∀ f, y (σ f) = y f := by
        rintro ⟨w,k⟩
        simpa only [y,mask,← add_sub_assoc,sub_add_cancel] using
          (congrFun (h (l + d e - d (w,k)) w).1 k).symm
      simpa [y,hd] using (hs y).mp c (v,0) e eqn
    unfold S
    cases ha : addr e with
    | inl i =>
      rw [← ref (pin i) ((api i).trans ha.symm) (dpi i)]
      exact ((h _ _).2.1 i rfl |>.trans (bp _ i)).symm
    | inr a =>
      cases a with
      | inl j =>
        simpa only [Sum.elim_inr,Sum.elim_inl,Equiv.apply_symm_apply] using
          ref (refH j) ((ah j).trans ha.symm) (dh j)
      | inr b => exact ((h l e.1).2.2 e.2 b ha).symm
  let := Fintype.ofFinite V
  let := Fintype.ofFinite L
  let := Fintype.ofFinite H
  symm
  change _ = ∑ᶠ s : L → V × Stub → Bool, ∏ᶠ l, ∏ᶠ v,
    if valid s l v then tab v (fun k => s l (v,k)) else 0
  simp_rw [finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype]
  refine Fintype.sum_of_injective S inj _ _ (fun s hs => ?_) (fun h => ?_)
  · by_contra hn
    apply hs
    refine range s (fun l v => ?_)
    have hv := Finset.prod_ne_zero_iff.mp
      (Finset.prod_ne_zero_iff.mp hn l (Finset.mem_univ _)) v (Finset.mem_univ _)
    by_contra hf
    exact hv (ite_eq_right hf)
  · simp only [good, ↓reduceIte]
    rfl

/-- Realize a lane trivalent tensor formula physically on a bounded-degree
graph cover. One vertex per hidden bit, pin, or factor. -/
public theorem XV.graph {α : Type} [Bits α] {T : (L → α) → ℤ} {n : ℕ} (h : XV n T) :
    ∃ G : XGraph L (pos α), Nat.card G.V ≤ n + width α ∧
      ∀ x, T x = G.eval (fun l => bits (x l)) := by
  obtain ⟨H,_,V,_,F,c,e⟩ := h
  have read v k :
      ∃ a : pos α ⊕ pos H ⊕ Bool, ∃ l : L, ∀ x : L → α × H,
      bits ((F v).arg x) k =
        Sum.elim (bits (x l).1) (Sum.elim (bits (x l).2) id) a := by
    rcases (F v).rewire k with ⟨⟨l,i⟩,hi⟩ | ⟨b,hb⟩
    · cases i with
      | inl i => exact ⟨.inl i,l,fun x => congrFun hi x⟩
      | inr i => exact ⟨.inr (.inl i),l,fun x => congrFun hi x⟩
    · exact ⟨.inr (.inr b),0,fun x => congrFun hb x⟩
  choose a l hr using read
  let k (j : Stub) : pos Triple :=
    if j = 0 then Sum.inl () else if j = 1 then Sum.inr (.inl ()) else Sum.inr (.inr ())
  let enc (j : pos Triple) : Stub := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 2)) j
  have hk : ∀ j, k (enc j) = j := by rintro (_|_|_) <;> rfl
  let addr (p : (pos α ⊕ pos H ⊕ V) × Stub) : pos α ⊕ pos H ⊕ Bool :=
    Sum.elim Sum.inl (Sum.elim (fun i => .inr (.inl i)) (fun v => a v (k p.2))) p.1
  let d (p : (pos α ⊕ pos H ⊕ V) × Stub) : L :=
    Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun v => l v (k p.2))) p.1
  let tab (v : pos α ⊕ pos H ⊕ V) (o : Stub → Bool) : ℤ :=
    Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1)
      (fun w => (F w).tab (bits.symm (fun j => o (enc j))))) v
  have ht : ∀ v o, (tab v o).natAbs ≤ 1 := by
    rintro (_|_|w) o
    · exact Nat.le_refl _
    · exact Nat.le_refl _
    · exact (F w).small _
  obtain ⟨G,cG,eG⟩ := cable (H := H)
    ⟨Sum.inl,Sum.inl_injective⟩ (fun j => .inr (.inl j)) addr d
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) tab ht
  refine ⟨G, ?_, fun x => ?_⟩
  · rw [cG,Nat.card_sum,Nat.card_sum,add_comm n]
    exact Nat.add_le_add (Nat.le_refl _) c
  rw [e,eG]
  let := Fintype.ofFinite (pos α)
  let := Fintype.ofFinite (pos H)
  let := Fintype.ofFinite V
  refine finsum_congr fun b => finprod_congr fun t => ?_
  simp only [finprod_eq_prod_of_fintype, Fintype.prod_sum_type,
    tab,Sum.elim_inl,Sum.elim_inr,Finset.prod_const_one,one_mul]
  refine Finset.prod_congr rfl fun v _ => congrArg (F v).tab ?_
  apply bits.injective
  rw [Equiv.apply_symm_apply]
  funext j
  simp only [hr,addr,d,Sum.elim_inr,hk]

end OAI.Geometry.Langlands.EF
