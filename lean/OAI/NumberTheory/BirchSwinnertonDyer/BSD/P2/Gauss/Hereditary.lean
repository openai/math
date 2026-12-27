module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.Hetero

/-!
# Safety on disjoint sums of subquotients
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Opposite Preadditive

variable {C : Type*} [Category* C] [Abelian C] {X Y Z T : C}

namespace Hetero

def Split (s : SumFrame X Y Z) : Prop :=
  ∀ u : Subobject Z, u.MapsTo (s.fst ≫ s.inl) u

theorem Split.swap {s : SumFrame X Y Z} (h : Split s) : Split s.swap := by
  intro u
  have e : s.swap.fst ≫ s.swap.inl = 𝟙 Z - s.fst ≫ s.inl := by
    rw [eq_sub_iff_add_eq, add_comm]; exact s.total
  rw [e]
  exact (Subobject.MapsTo.id u).sub (h u)

private theorem corner (s : SumFrame X Y Z) (h : Split s) (i : T ⟶ Z) [Mono i] :
    ∃ A, ∃ j : A ⟶ X, Mono j ∧
      ∃ a : T ⟶ A, ∃ b : A ⟶ T, a ≫ j = i ≫ s.fst ∧ b ≫ i = j ≫ s.inl := by
  let f := i ≫ s.fst
  have k : (image.ι f ≫ s.inl) ≫ cokernel.π i = 0 := by
    have hu : imageSubobject i ≤ kernelSubobject (cokernel.π i) :=
      Subobject.image_le_kernel_iff.mpr (cokernel.condition i)
    have hk := (h _).push_le.trans hu
    rw [← Subobject.image_comp, Subobject.image_le_kernel_iff] at hk
    rw [← cancel_epi (factorThruImage f)]
    simpa [f] using hk
  exact ⟨_, image.ι f, inferInstance, factorThruImage f,
    Abelian.monoLift _ _ k, image.fac f, Abelian.monoLift_comp ..⟩


theorem via_mono (s : SumFrame X Y Z) (h : Split s) (i : T ⟶ Z) [Mono i] :
    ∃ A B, ∃ j : A ⟶ X, ∃ k : B ⟶ Y, Mono j ∧ Mono k ∧
      ∃ t : SumFrame A B T, Split t := by
  obtain ⟨A,j,_,a,b,ha,hb⟩ := corner s h i
  obtain ⟨B,k,_,c,d,hc,hd⟩ := corner s.swap h.swap i
  change c ≫ k = i ≫ s.snd at hc
  change d ≫ i = k ≫ s.inr at hd
  have hl : (a ≫ b) ≫ i = i ≫ s.fst ≫ s.inl := by
    rw [Category.assoc,hb, ← Category.assoc,ha,Category.assoc]
  have hr : (c ≫ d) ≫ i = i ≫ s.snd ≫ s.inr := by
    rw [Category.assoc,hd, ← Category.assoc,hc,Category.assoc]
  let t : SumFrame A B T := {
    fst := a
    snd := c
    inl := b
    inr := d
    inl_fst := by rw [← cancel_mono j, Category.assoc,ha, ← Category.assoc, hb]; simp
    inl_snd := by rw [← cancel_mono k, Category.assoc,hc, ← Category.assoc, hb]; simp
    inr_fst := by rw [← cancel_mono j, Category.assoc,ha, ← Category.assoc, hd]; simp
    inr_snd := by rw [← cancel_mono k, Category.assoc,hc, ← Category.assoc, hd]; simp
    total := by
      rw [← cancel_mono i, add_comp, hl, hr, ← comp_add, s.total]
      simp
  }
  refine ⟨_,_,j,k,inferInstance,inferInstance,t,fun u => ?_⟩
  change u.push (a ≫ b) ≤ u
  rw [← Subobject.push_le_push_iff i, ← Subobject.push_comp, hl, Subobject.push_comp]
  exact h _

private def dual (s : SumFrame X Y Z) : SumFrame (op X) (op Y) (op Z) where
  fst := s.inl.op
  snd := s.inr.op
  inl := s.fst.op
  inr := s.snd.op
  inl_fst := by rw [← op_comp,s.inl_fst]; rfl
  inl_snd := by rw [← op_comp,s.inr_fst]; rfl
  inr_fst := by rw [← op_comp,s.inl_snd]; rfl
  inr_snd := by rw [← op_comp,s.inr_snd]; rfl
  total := by rw [← op_comp, ← op_comp, ← op_add, s.total]; rfl

private def undual {X Y Z : Cᵒᵖ} (s : SumFrame X Y Z) : SumFrame (unop X) (unop Y) (unop Z) where
  fst := s.inl.unop
  snd := s.inr.unop
  inl := s.fst.unop
  inr := s.snd.unop
  inl_fst := by rw [← unop_comp,s.inl_fst]; rfl
  inl_snd := by rw [← unop_comp,s.inr_fst]; rfl
  inr_fst := by rw [← unop_comp,s.inl_snd]; rfl
  inr_snd := by rw [← unop_comp,s.inr_snd]; rfl
  total := by rw [← unop_comp, ← unop_comp, ← unop_add, s.total]; rfl


theorem via_epi (s : SumFrame X Y Z) (h : Split s) (i : Z ⟶ T) [Epi i] :
    ∃ A B, ∃ j : X ⟶ A, ∃ k : Y ⟶ B, Epi j ∧ Epi k ∧
      ∃ t : SumFrame A B T, Split t := by
  have hd : Split (dual s) := by
    intro u
    rw [Subobject.MapsTo, ← Subobject.unopp_le_unopp, Subobject.unopp_push,
      ← Subobject.push_le_iff_le_pull]
    exact h _
  obtain ⟨A,B,j,k,_,_,t,ht⟩ := via_mono _ hd i.op
  refine ⟨_,_,j.unop,k.unop,inferInstance,inferInstance,undual t,fun u => ?_⟩
  rw [Subobject.MapsTo, ← Subobject.opp_le_opp, Subobject.opp_push,
    ← Subobject.push_le_iff_le_pull]
  exact ht _

end Hetero

open SharedCat
variable [Linear ℚ C] [Length C] {d : Type} {p : SVal d}

def Hereditary (p : SVal d) (X : C) : Prop :=
  ∀ {T U : C} (i : T ⟶ X) (q : T ⟶ U), Mono i → Epi q → Safe p U

namespace Hereditary

theorem safe (h : Hereditary p X) : Safe p X :=
  h (𝟙 X) (𝟙 X) inferInstance inferInstance

theorem subquot (h : Hereditary p X) (i : Y ⟶ X) (q : Y ⟶ Z) [Mono i] [Epi q] :
    Hereditary p Z :=
  fun j r _ _ => h (pullback.fst q j ≫ i) (pullback.snd _ _ ≫ r) inferInstance inferInstance


theorem sum (hp : Scalar p) (s : SumFrame X Y Z) (hs : Hetero.Split s)
    (hx : Hereditary p X) (hy : Hereditary p Y) : Hereditary p Z := by
  intro T U i q _ _
  obtain ⟨A,B,a,b,ha,hb,t,ht⟩ := Hetero.via_mono s hs i
  obtain ⟨D,E,c,f,hc,hf,u,hu⟩ := Hetero.via_epi t ht q
  exact Safe.of_sum hp u hu (hx a c ha hc) (hy b f hb hf)

end Hereditary
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss
