module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
public import OAI.NumberTheory.Langlands.BlochKato.TP.DC.MV

/-!
# CRT through slots

Strict Mayer–Vietoris on any finite regular slot.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

open DC Function

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  (F : Fabric R D) {K : Set D} {a b c x y z w : D}

def inc (h : x ≤ y) : (F.w x).cx ⟶d (F.w y).cx :=
  DC.Sub.inclusion (F.mono h)

omit [AddCommGroup D] [IsOrderedAddMonoid D] in
lemma inc_val (h : x ≤ y) (p : (F.w x).space) :
    ((F.inc h).f p).val = p.val := rfl

lemma cut_up (K c) (h : x ≤ y) (p) :
    (F.cut K c y).f ((F.up K h).f p) = (F.up _ h).f ((F.cut K c x).f p) :=
  F.res_up _ h p

lemma up_sq (K) (p : x ≤ y) (q : x ≤ z) (r : y ≤ w) (s : z ≤ w) (u) :
    (F.up K r).f ((F.up K p).f u) = (F.up K s).f ((F.up K q).f u) := by
  rw [up_up, up_up]

variable {F}

namespace CRT

omit [IsOrderedAddMonoid D] in
lemma mv_inc (h : F.CRT a b) (p : x ≤ y) (q : x ≤ z) (r : y ≤ w) (s : z ≤ w)
    (e : y = x+a) (f : z = x+b) (g : w = y+b) :
    MV (F.inc p) (F.inc q) (F.inc r) (F.inc s) where
  inj hp _ := by have h := congrArg Subtype.val hp; exact Subtype.ext h
  comm _ := rfl
  glue := by
    rintro ⟨u,hu⟩ ⟨v,hv⟩ m
    obtain rfl : u = v := congrArg Subtype.val m
    exact ⟨⟨u,by rw [← h.inf x,← e,← f]; exact ⟨hu,hv⟩⟩,rfl,rfl⟩
  split := by
    rintro ⟨u,hu⟩
    have m : F.w w = F.w y ⊔ F.w z := by
      have h' := (h.symm.sup w).symm
      rw [show w-b = y by rw [g]; simp, show w-a=z by rw [g,e,f,add_right_comm]; simp] at h'
      exact h'
    have : u ∈ (F.w y).space ⊔ (F.w z).space := by rw [← DC.Sub.sup_space,← m]; exact hu
    obtain ⟨v,hv,t,ht,e'⟩ := Submodule.mem_sup.mp this
    exact ⟨⟨v,hv⟩,⟨t,ht⟩,Subtype.ext e'⟩

lemma mv (h : F.CRT a b) (hK : K.Finite) (hr : F.Reg K)
    (p : x ≤ y) (q : x ≤ z) (r : y ≤ w) (s : z ≤ w)
    (e : y = x+a) (f : z = x+b) (g : w = y+b) :
    MV (F.up K p) (F.up K q) (F.up K r) (F.up K s) := by
  induction K, hK using Set.Finite.induction_on generalizing x y z w with
  | empty =>
    exact (h.mv_inc p q r s e f g).of_bijective (F.rf_empty_bij _) (F.rf_empty_bij _)
      (F.rf_empty_bij _) (F.rf_empty_bij _)
      (F.up_rf _ p) (F.up_rf _ q) (F.up_rf _ r) (F.up_rf _ s)
  | @insert c K hc _ ih =>
    have hm := hr.monic hc
    have hk := hr.subset (Set.subset_insert ..)
    have left := ih hk (sub_le_sub_right p c) (sub_le_sub_right q c)
      (sub_le_sub_right r c) (sub_le_sub_right s c)
      (by rw [e,sub_add_eq_add_sub]) (by rw [f,sub_add_eq_add_sub]) (by rw [g,sub_add_eq_add_sub])
    refine left.quotient (ih hk p q r s e f g)
      (hm.ses _) (hm.ses _) (hm.ses _) (hm.ses _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals intro u
    · exact F.up_sq K (sub_le_self _ hm.nonneg) (sub_le_sub_right p c) p (sub_le_self _ hm.nonneg) u
    · exact F.up_sq K (sub_le_self _ hm.nonneg) (sub_le_sub_right q c) q (sub_le_self _ hm.nonneg) u
    · exact F.up_sq K (sub_le_self _ hm.nonneg) (sub_le_sub_right r c) r (sub_le_self _ hm.nonneg) u
    · exact F.up_sq K (sub_le_self _ hm.nonneg) (sub_le_sub_right s c) s (sub_le_self _ hm.nonneg) u
    all_goals rw [cut_up]


lemma square (h : F.CRT a b) (hK : K.Finite) (hr : F.Reg K) (d : D) :
    MV (F.up K (show d ≤ d+a from le_add_of_nonneg_right h.left))
      (F.up K (show d ≤ d+b from le_add_of_nonneg_right h.right))
      (F.up K (show d+a ≤ d+a+b from le_add_of_nonneg_right h.right))
      (F.up K (show d+b ≤ d+a+b from add_le_add (le_add_of_nonneg_right h.left) le_rfl)) :=
  h.mv hK hr _ _ _ _ rfl rfl rfl

lemma bijective_left (h : F.CRT a b) (hK : K.Finite) (hr : F.Reg K) (g : F.Guard K b)
    (p : x ≤ y) (e : y = x+a) : Bijective (F.up K p).f := by
  subst y
  have sq := h.square hK hr x
  refine ⟨fun u v he => sq.ext he (by rw [g.zero _ le_rfl, g.zero _ le_rfl]), fun u => ?_⟩
  obtain ⟨t,e,-⟩ := sq.glue (b := u) (c := 0) (by rw [g.zero _ le_rfl, map_zero])
  exact ⟨t,e⟩

end CRT

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
