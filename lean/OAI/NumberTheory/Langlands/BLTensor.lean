module

public import OAI.NumberTheory.Langlands.BLSum
public import OAI.NumberTheory.Langlands.BFTensor

/-!
# Product of bounded lattices

Defined via charts. This file: algebraic laws.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
variable [SemTensor C] [TailTensor C]
variable {A B A' B' A₁ B₁ A₂ B₂ D : FB C}


namespace BF

abbrev btensor (f : Mor (bd C A) (bd C A')) (g : Mor (bd C B) (bd C B')) :
    Mor (bd C (A ⊗ₒ B)) (bd C (A' ⊗ₒ B')) :=
  tMap (X := bd C A) (X' := bd C A') (Y := bd C B) (Y' := bd C B') f g

abbrev btensorIso (a : IsoA (bd C A) (bd C A')) (b : IsoA (bd C B) (bd C B')) :
    IsoA (bd C (A ⊗ₒ B)) (bd C (A' ⊗ₒ B')) :=
  IsoA.tensor (X := bd C A) (X' := bd C A') (Y := bd C B) (Y' := bd C B') a b

@[simp] theorem btensorIso_hom (a : IsoA (bd C A) (bd C A')) (b : IsoA (bd C B) (bd C B')) :
    (btensorIso a b).hom = btensor a.hom b.hom := rfl

@[simp] theorem btensorIso_inv (a : IsoA (bd C A) (bd C A')) (b : IsoA (bd C B) (bd C B')) :
    (btensorIso a b).inv = btensor a.inv b.inv := rfl

theorem btensor_seq (f : Mor (bd C A) (bd C A')) (g : Mor (bd C B) (bd C B'))
    (f' : Mor (bd C A') (bd C A₁)) (g' : Mor (bd C B') (bd C B₁)) :
    btensor f g ≫ₐ btensor f' g' = btensor (f ≫ₐ f') (g ≫ₐ g') :=
  tMap_seq_tMap f g f' g'

theorem btensor_aid (A B : FB C) :
    btensor (aid (bd C A)) (aid (bd C B)) = aid _ := tMap_aid (bd C A) (bd C B)

theorem bd_tensor' (f : Mor A A') (g : Mor B B') :
    (bd C).map (f ⊗ₐ g) = btensor ((bd C).map f) ((bd C).map g) :=
  bd_tensor f g

open BL

theorem sends_chart_tensor {f : Mor (bd C A) (bd C A')} {g : Mor (bd C B) (bd C B')}
    (a : IsoA (bd C A₁) (bd C A)) (b : IsoA (bd C B₁) (bd C B))
    (a' : IsoA (bd C A₂) (bd C A')) (b' : IsoA (bd C B₂) (bd C B'))
    (hf : Sends f (act a (base _)) (act a' (base _)))
    (hg : Sends g (act b (base _)) (act b' (base _))) :
    Sends (btensor f g) (act (btensorIso a b) (base _))
      (act (btensorIso a' b') (base _)) := by
  rw [sends_act_cod, sends_act_dom, sends_base_iff] at hf hg ⊢
  obtain ⟨u, hu⟩ := hf
  obtain ⟨v, hv⟩ := hg
  exact ⟨u ⊗ₐ v, by rw [bd_tensor' u v, hu,hv]; simp [btensor_seq]⟩

theorem le_chart_tensor
    (a : IsoA (bd C A₁) (bd C A)) (b : IsoA (bd C B₁) (bd C B))
    (a' : IsoA (bd C A₂) (bd C A)) (b' : IsoA (bd C B₂) (bd C B))
    (h : act a (base _) ≤ act a' (base _)) (k : act b (base _) ≤ act b' (base _)) :
    act (btensorIso a b) (base _) ≤ act (btensorIso a' b') (base _) := by
  simpa only [btensor_aid, sends_aid] using sends_chart_tensor a b a' b' (sends_aid.mpr h) (sends_aid.mpr k)

end BF

open BF

def BL.tensor (L : BL A) (M : BL B) : BL (A ⊗ₒ B) :=
  act (btensorIso L.chart M.chart) (base _)

theorem BF.Sends.tensor {L : BL A} {M : BL B} {L' : BL A'} {M' : BL B'}
    {f : Mor (bd C A) (bd C A')} {g : Mor (bd C B) (bd C B')}
    (hf : Sends f L L') (hg : Sends g M M') :
    Sends (btensor f g) (L.tensor M) (L'.tensor M') :=
  sends_chart_tensor _ _ _ _ (by simpa) (by simpa)

namespace BL

theorem tensor_mono {L L' : BL A} {M M' : BL B} (h : L ≤ L') (k : M ≤ M') :
    L.tensor M ≤ L'.tensor M' := by
  simpa only [btensor_aid, sends_aid] using (sends_aid.mpr h).tensor (sends_aid.mpr k)

theorem tensor_chart (a : IsoA (bd C A) (bd C A')) (b : IsoA (bd C B) (bd C B')) :
    (act a (base _)).tensor (act b (base _)) = act (btensorIso a b) (base _) :=
  le_antisymm (le_chart_tensor _ _ _ _ (chart_act _).le (chart_act _).le)
    (le_chart_tensor _ _ _ _ (chart_act _).ge (chart_act _).ge)

@[simp] theorem tensor_base (A B : FB C) :
    (base A).tensor (base B) = base (A ⊗ₒ B) := by
  simpa [show btensorIso (IsoA.refl (bd C A)) (IsoA.refl (bd C B)) = .refl _ from
    IsoA.ext (btensor_aid A B)] using tensor_chart (.refl (bd C A)) (.refl (bd C B))

theorem tensor_act (a : IsoA (bd C A) (bd C A')) (b : IsoA (bd C B) (bd C B'))
    (L : BL A) (M : BL B) :
    (act a L).tensor (act b M) = act (btensorIso a b) (L.tensor M) := by
  rw [eq_comm, act_eq]
  exact ⟨(sends_act _ _).tensor (sends_act _ _), (sends_act_inv _ _).tensor (sends_act_inv _ _)⟩

theorem tensor_move (L : BL A) (M : BL B) (s t : ℝ) :
    (L.move s).tensor (M.move t) = (L.tensor M).move (s+t) := by
  have h : btensorIso (tauIso (-s) (bd C A)) (tauIso (-t) (bd C B)) =
      tauIso (-s + -t) _ :=
    IsoA.ext (tauIso_tensor (-s) (-t) (bd C A) (bd C B)).symm
  have k := tensor_act (tauIso (-s) _) (tauIso (-t) _) L M
  rw [h] at k
  simpa [add_comm] using k

theorem tensor_move_left (L : BL A) (M : BL B) (s : ℝ) :
    (L.move s).tensor M = (L.tensor M).move s := by simpa using tensor_move L M s 0

theorem tensor_move_right (L : BL A) (M : BL B) (t : ℝ) :
    L.tensor (M.move t) = (L.tensor M).move t := by simpa using tensor_move L M 0 t

theorem tensor_assoc (L : BL A) (M : BL B) (N : BL D) :
    act ((bd C).iso (tAssoc A B D)) ((L.tensor M).tensor N) = L.tensor (M.tensor N) := by
  obtain ⟨X,a,rfl⟩ := L.exists_chart
  obtain ⟨Y,b,rfl⟩ := M.exists_chart
  obtain ⟨Z,c,rfl⟩ := N.exists_chart
  have h : (btensorIso (btensorIso a b) c).trans ((bd C).iso (tAssoc A B D)) =
      ((bd C).iso (tAssoc X Y Z)).trans (btensorIso a (btensorIso b c)) :=
    IsoA.ext (tAssoc_nat a.hom b.hom c.hom)
  simp only [tensor_chart]
  rw [← act_trans, h]; simp

theorem tensor_braid (L : BL A) (M : BL B) :
    act ((bd C).iso (tBraid A B)) (L.tensor M) = M.tensor L := by
  obtain ⟨X,a,rfl⟩ := L.exists_chart
  obtain ⟨Y,b,rfl⟩ := M.exists_chart
  have h : (btensorIso a b).trans ((bd C).iso (tBraid A B)) =
      ((bd C).iso (tBraid X Y)).trans (btensorIso b a) :=
    IsoA.ext (tBraid_nat a.hom b.hom)
  rw [tensor_chart, tensor_chart, ← act_trans, h]; simp

theorem tensor_lunit (L : BL A) :
    act ((bd C).iso (tLUnit A)) ((base _).tensor L) = L := by
  obtain ⟨X,a,rfl⟩ := L.exists_chart
  have h : (btensorIso (.refl (bd C (tUnit _))) a).trans ((bd C).iso (tLUnit A)) =
      ((bd C).iso (tLUnit X)).trans a :=
    IsoA.ext (tLUnit_nat a.hom)
  rw [← act_refl (base (tUnit _)), tensor_chart, ← act_trans, h]; simp

theorem tensor_runit (L : BL A) :
    act ((bd C).iso (tRUnit A)) (L.tensor (base _)) = L := by
  obtain ⟨X,a,rfl⟩ := L.exists_chart
  have h : (btensorIso a (.refl (bd C (tUnit _)))).trans ((bd C).iso (tRUnit A)) =
      ((bd C).iso (tRUnit X)).trans a :=
    IsoA.ext (tRUnit_nat a.hom)
  rw [← act_refl (base (tUnit _)), tensor_chart, ← act_trans, h]; simp

section
omit [Measured C] [LocalCore C] [SemTensor C] [TailTensor C]
open bip

private theorem bfst_eq : (bfst (A := A) (B := B)) = (bd C).map fst := rfl
private theorem bsnd_eq : (bsnd (A := A) (B := B)) = (bd C).map snd := rfl
private theorem binl_eq : (binl (A := A) (B := B)) = (bd C).map inl := rfl
private theorem binr_eq : (binr (A := A) (B := B)) = (bd C).map inr := rfl

theorem act_bd_bipIso (F : AF (FB C) (FB C)) (P : BL (F (bip A B)))
    (L : BL (F A)) (M : BL (F B)) :
    act ((bd C).iso (F.bipIso A B)) P = L.sum M ↔
      (Sends ((bd C).map (F.map fst)) P L ∧ Sends ((bd C).map (F.map snd)) P M) ∧
      Sends ((bd C).map (F.map inl)) L P ∧ Sends ((bd C).map (F.map inr)) M P := by
  rw [act_eq, sends_to_sum, sends_from_sum, bfst_eq, bsnd_eq, binl_eq, binr_eq]
  simp [AF.iso, ← AF.map_seq]
end

theorem tensor_sum_left (L : BL A) (M : BL B) (N : BL D) :
    act ((bd C).iso ((tRight D).bipIso A B)) ((L.sum M).tensor N) =
      (L.tensor N).sum (M.tensor N) := by
  rw [act_bd_bipIso]
  simp only [tRight, bd_tensor']
  have h := sends_aid.mpr (le_refl N)
  exact ⟨⟨(sends_fst L M).tensor h,(sends_snd L M).tensor h⟩,
    (sends_inl L M).tensor h,(sends_inr L M).tensor h⟩

theorem tensor_sum_right (L : BL A) (M : BL B) (N : BL D) :
    act ((bd C).iso ((tLeft A).bipIso B D)) (L.tensor (M.sum N)) =
      (L.tensor M).sum (L.tensor N) := by
  rw [act_bd_bipIso]
  simp only [tLeft, bd_tensor']
  have h := sends_aid.mpr (le_refl L)
  exact ⟨⟨h.tensor (sends_fst M N), h.tensor (sends_snd M N)⟩,
    h.tensor (sends_inl M N), h.tensor (sends_inr M N)⟩

end BL
end OAI.NumberTheory.Langlands
