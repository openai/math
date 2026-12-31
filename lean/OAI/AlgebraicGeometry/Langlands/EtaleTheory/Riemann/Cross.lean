module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann.Cover

/-! # Two-patch algebra -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann

variable {L : Type} [Field L] {A B : Subring L} {p q : Set L}

def Cross (A : Subring L) (p q : Set L) :=
  ∀ x ∈ p, ∀ y ∈ q, ∃ a ∈ A, ∃ b ∈ A, x*y = a*x + b*y

namespace Cross

lemma mono (h : Cross A p q) (k : A ≤ B) : Cross B p q := by
  intro x hx y hy
  obtain ⟨a,ma,b,mb,e⟩ := h x hx y hy
  exact ⟨_,k ma,_,k mb,e⟩

lemma symm (h : Cross A p q) : Cross A q p := by
  intro y hy x hx
  obtain ⟨a,ma,b,mb,e⟩ := h x hx y hy
  exact ⟨_,mb,_,ma,by rw [mul_comm, e, add_comm]⟩

lemma either (h : Cross A p q) {v : ValuationSubring L} (m : A ≤ v.toSubring) :
    adj A p ≤ v.toSubring ∨ adj A q ≤ v.toSubring := by
  by_cases hp : p ⊆ v.toSubring
  · exact Or.inl (adj_le m hp)
  obtain ⟨x,hx,mx⟩ := Set.not_subset.mp hp
  refine Or.inr (adj_le m (fun y hy => ?_))
  by_contra my
  have lx := not_le.mp (mt v_le.mpr mx)
  have ly := not_le.mp (mt v_le.mpr my)
  obtain ⟨a,ma,b,mb,e⟩ := h x hx y hy
  have g := v.valuation.map_add (a*x) (b*y)
  rw [← e, map_mul,map_mul,map_mul] at g
  refine g.not_gt (max_lt ?_ ?_)
  · rw [mul_comm (v.valuation x)]
    exact mul_lt_mul_of_pos_right ((v_le.mp (m ma)).trans_lt ly) (zero_lt_one.trans lx)
  · exact mul_lt_mul_of_pos_right ((v_le.mp (m mb)).trans_lt lx) (zero_lt_one.trans ly)

/-- Multipliers preserving the additive group `A*x + B`. Here use
the more direct condition: `y ∈ B` and `x*y ∈ A*x+B`. -/
private def tail (x : L) (m : A ≤ B) : Subring L where
  carrier := { y | y ∈ B ∧ ∃ a ∈ A, ∃ b ∈ B, x*y = a*x + b }
  zero_mem' := ⟨B.zero_mem,_,A.zero_mem,_,B.zero_mem,by simp⟩
  one_mem' := ⟨B.one_mem,_,A.one_mem,_,B.zero_mem,by simp⟩
  neg_mem' := fun ⟨hy,_,a,_,b,e⟩ =>
    ⟨neg_mem hy,_,neg_mem a,_,neg_mem b,by rw [mul_neg,e,neg_add,neg_mul]⟩
  add_mem' := fun ⟨hy,_,a,_,b,e⟩ ⟨hz,_,c,_,d,f⟩ =>
    ⟨add_mem hy hz,_,add_mem a c,_,add_mem b d,
      by rw [mul_add,e,f,add_mul,add_add_add_comm]⟩
  mul_mem' := fun ⟨hy,_,a,_,b,e⟩ ⟨hz,_,c,_,d,f⟩ =>
    ⟨mul_mem hy hz,_,mul_mem a c,_,add_mem (mul_mem (m a) d) (mul_mem b hz),
      by rw [← mul_assoc,e,add_mul,mul_assoc,f,mul_add,mul_assoc,add_assoc]⟩

private def stabilizer (G : AddSubgroup L) : Subring L where
  carrier := { x | ∀ y ∈ G, x*y ∈ G }
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' := fun hx y hy => by rw [neg_mul]; exact neg_mem (hx y hy)
  add_mem' := fun hx hz y hy => by rw [add_mul]; exact add_mem (hx y hy) (hz y hy)
  mul_mem' := fun hx hz y hy => by rw [mul_assoc]; exact hx _ (hz y hy)

private lemma preserves (h : Cross A p q) :
    adj A p ≤ stabilizer ((adj A p).toAddSubgroup ⊔ (adj A q).toAddSubgroup) := by
  refine adj_le (fun x hx _ hy => ?_) (fun x hx _ hy => ?_)
  · obtain ⟨a,ma,b,mb,rfl⟩ := AddSubgroup.mem_sup.mp hy
    exact AddSubgroup.mem_sup.mpr
      ⟨_,(adj A p).mul_mem (adj_base hx) ma,_,(adj A q).mul_mem (adj_base hx) mb,(mul_add ..).symm⟩
  · obtain ⟨a,ma,b,mb,rfl⟩ := AddSubgroup.mem_sup.mp hy
    have k : adj A q ≤ tail x (adj_base (R := A) (s := q)) := by
      refine adj_le (fun y m => ⟨adj_base m,_,m,_,zero_mem _,by rw [add_zero,mul_comm]⟩)
        (fun y m => ?_)
      obtain ⟨u,hu,v,hv,e⟩ := h x hx y m
      exact ⟨adj_gens m,_,hu,_,mul_mem (adj_base hv) (adj_gens m),e⟩
    obtain ⟨u,hu,v,hv,e⟩ := (k mb).2
    exact AddSubgroup.mem_sup.mpr
      ⟨_,(adj A p).add_mem (mul_mem (adj_gens hx) ma) (mul_mem (adj_base hu) (adj_gens hx)),
        _,hv,by rw [add_assoc, ← e,mul_add]⟩

lemma split (h : Cross A p q) {x} (hx : x ∈ adj A p ⊔ adj A q) :
    ∃ y ∈ adj A p, ∃ z ∈ adj A q, y+z=x := by
  have k := sup_le h.preserves (show adj A q ≤ _ by rw [sup_comm]; exact h.symm.preserves)
  have g := k hx 1 (AddSubgroup.mem_sup.mpr
    ⟨_,(adj A p).one_mem,_,zero_mem _,add_zero _⟩)
  rw [mul_one] at g
  exact AddSubgroup.mem_sup.mp g

end Cross

lemma sup_adj (h : A ≤ B) (p : Set L) : B ⊔ adj A p = adj B p := by
  rw [adj,← sup_assoc,sup_eq_left.mpr h]
  rfl

lemma Cross.split_over (h : Cross A p q) (m : A ≤ B)
    {x} (hx : x ∈ B ⊔ adj A p ⊔ adj A q) :
    ∃ y ∈ B ⊔ adj A p, ∃ z ∈ B ⊔ adj A q, y+z=x := by
  have eq : B ⊔ adj A p ⊔ adj A q = (B ⊔ adj A p) ⊔ (B ⊔ adj A q) := by
    rw [← sup_assoc (B ⊔ adj A p), sup_eq_left.mpr le_sup_left]
  rw [eq] at hx
  rw [sup_adj m, sup_adj m] at hx ⊢
  exact (h.mono m).split hx

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann
