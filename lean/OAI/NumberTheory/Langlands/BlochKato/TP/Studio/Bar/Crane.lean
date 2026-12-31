module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Cover
import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Diagram

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

namespace Bar

open DC
variable {R : Type} [Ring R]
  {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F : Fabric R D} {K : Set D} {d e a b : D}

/-- A width movement is invisible. -/
def Quiet (F : Fabric R D) (K : Set D) (d e : D) : Prop :=
  ∃ p : d ≤ e, (F.up K p).Quasi

lemma Quiet.trans {z} (h : Quiet F K d e) (k : Quiet F K e z) :
    Quiet F K d z := by
  obtain ⟨p,h⟩ := h; obtain ⟨q,k⟩ := k
  have eq : (F.up K q).comp (F.up K p) = F.up K (p.trans q) :=
    Hom.ext (LinearMap.ext (F.up_up K p q))
  exact ⟨p.trans q,eq ▸ k.comp h⟩

lemma Quiet.left_of_trans {z} (p : d ≤ e) (k : Quiet F K e z) (h : Quiet F K d z) :
    Quiet F K d e := by
  obtain ⟨_,h⟩ := h; obtain ⟨q,k⟩ := k
  have eq : (F.up K q).comp (F.up K p) = F.up K (p.trans q) :=
    Hom.ext (LinearMap.ext (F.up_up K p q))
  exact ⟨p,Hom.Quasi.of_comp_left (eq.symm ▸ h) k⟩

lemma Quiet.above (m : F.Monic K a)
    (x : Quiet F K (d-a) (e-a)) (y : Quiet F K d e) :
    Quiet F (insert a K) d e := by
  obtain ⟨p,y⟩ := y
  obtain ⟨q,x⟩ := x
  exact ⟨p,(m.short d).compare_quasi_right (m.short e) _ _ _
    (F.up_sq _ _ q p _) (fun _ => (F.cut_up K a p _).symm) x y⟩

lemma Quiet.below (m : F.Monic K a)
    (x : Quiet F K d e) (y : Quiet F (insert a K) d e) :
    Quiet F K (d-a) (e-a) := by
  obtain ⟨p,x⟩ := x
  obtain ⟨_,y⟩ := y
  have q := sub_le_sub_right p a
  exact ⟨q,(m.short d).compare_quasi_left (m.short e) _ _ _
    (F.up_sq _ _ q p _) (fun _ => (F.cut_up K a p _).symm) x y⟩

private lemma offset (h : F.CRT a b) (d : D) :
    Quiet F (insert a ∅) d (d+b) := by
  have reg := (Fabric.reg_pair h.left h.right (fun d => (h.inf d).le)).subset
    (show insert a (∅ : Set D) ⊆ {a,b} by simp)
  have g := F.guard_mem (Set.mem_insert a (∅ : Set D)) h.left
  refine ⟨le_add_of_nonneg_right h.right,
    Hom.quasi_of_bijective _ (h.symm.bijective_left (by simp) reg g _ rfl)⟩

lemma quiet_down (h : F.CRT a b)
    (x : Quiet F ∅ (d+a) (e+a)) (y : Quiet F ∅ (d+b) (e+b))
    (z : Quiet F ∅ (d+a+b) (e+a+b)) :
    Quiet F ∅ d e := by
  have m := F.monic_empty h.left
  have k := Quiet.above m (by rwa [add_sub_right_comm,add_sub_cancel_right,
    add_sub_right_comm _ b,add_sub_cancel_right]) z
  have l := Quiet.left_of_trans x.choose (offset h _) ((offset h _).trans k)
  simpa using Quiet.below m x l

omit [IsOrderedAddMonoid D] in
private lemma empty (i : ℤ) : (F.slot ∅ d).Van i ↔ (F.w d).cx.Van i :=
  ((Hom.quasi_of_bijective _ (F.rf_empty_bij d)).van_iff i).symm

lemma van_down (h : F.CRT a b) (i : ℤ)
    (x : (F.w (d+a)).cx.Van i) (y : (F.w (d+b)).cx.Van i)
    (z : (F.w (d+a+b)).cx.Van (i-1)) :
    (F.w d).cx.Van i := by
  rw [← empty] at x y z ⊢
  have m := F.monic_empty h.left
  rw [← add_sub_cancel_right d a]
  apply (m.short _).van_left i _ x
  obtain ⟨_,eq⟩ := offset h (d+a)
  rw [eq.van_iff]
  apply (m.short _).van_right _ z
  rwa [add_right_comm d a,add_sub_cancel_right,sub_add_cancel]

end Bar
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
