module

public import OAI.NumberTheory.Langlands.ArrayScale
public import OAI.CategoryTheory.Langlands.TensorScaling
public import OAI.NumberTheory.Langlands.TensorSbBasic
public import OAI.NumberTheory.Langlands.BiproData.TensorBiproMat
import OAI.NumberTheory.Langlands.BiproWhisker
import OAI.CategoryTheory.Langlands.TensorBiadditivity
import OAI.NumberTheory.Langlands.AcReassociation

/-! Array cuts with common token. Pasting transfers arrays into
spectator × array bundles. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Pasting

open CategoryTheory.Langlands

open scoped Ac
open bipro

section
variable {C : Ac} [Abel C] {X Y : C} {δ : Type}

private theorem push_join (f : Mor X Y) (s : Finset δ) (w : δ → Sb X) :
    f.push (s.sup w) = s.sup (fun i => f.push (w i)) :=
  map_finset_sup (⟨⟨f.push, f.push_sup⟩, f.push_bot⟩ : SupBotHom _ _) s w

private theorem distribute [Fintype δ] {Z : δ → C} (w : ∀ i, Sb (Z i)) :
    Sb.prodPi w = Finset.univ.sup (fun i => (incl _ i).push (w i)) := by
  apply eq_of_forall_ge_iff
  intro t
  rw [Sb.prodPi_le_iff, Finset.sup_le_iff]
  simp only [Finset.mem_univ, forall_true_left]
  exact forall_congr' fun _ => (Mor.gc ..).symm

private theorem scatter [Fintype δ] {Z : δ → C} (b : BiproData Z) :
    (⊤ : Sb b.obj) = Finset.univ.sup (fun i => (b.incl i).push ⊤) := by
  rw [← b.iso.symm.hom_epic.range, ← Mor.push_top, ← Sb.prodPi_top, distribute, push_join]
  apply Finset.sup_congr rfl
  intro i _
  rw [← Mor.seq_push, IsoA.symm_hom, b.incl_iso_inv]

private theorem join_right [Tensor C] [TensorRightExact C]
    (U : Sb X) (s : Finset δ) (w : δ → Sb Y) :
    U.tensor (s.sup w) = s.sup (fun i => U.tensor (w i)) :=
  map_finset_sup (⟨⟨_, U.tensor_sup⟩, U.tensor_bot Y⟩ : SupBotHom _ _) s w
end

variable {C : Ac} [Tensor C]
  {ι κ : Type} [Finite ι] [Finite κ]
  {A B : C}

abbrev Tray (ι : Type) [Finite ι] (A : C) :=
  BiproData (fun _ : ι => A)

variable (P : Tray ι A) (Q : Tray κ B) (H : C)

def stack : IsoA (copies ι H ⊗ₒ A) (H ⊗ₒ P.obj) :=
  ((tRight A).biproIso _).trans ((tLeft H).mapBipro P).iso.symm

theorem incl_stack (i : ι) :
    incl _ i ▷ₐ A ≫ₐ (stack P H).hom = H ◁ₐ P.incl i := by
  erw [stack, IsoA.trans_hom, raₐ% incl_wrIso_hom]
  exact ((tLeft H).mapBipro P).incl_iso_inv i

theorem stack_proj (i : ι) :
    (stack P H).hom ≫ₐ H ◁ₐ P.proj i = proj _ i ▷ₐ A := by
  erw [stack, IsoA.trans_hom, Mor.seq_assoc, ((tLeft H).mapBipro P).iso_inv_proj i]
  exact wrIso_hom_proj ..

variable [Abel C] [Measured C] [TensorMeasured C]

def paste : RankHom (Sb (copies ι H)) (Sb (H ⊗ₒ P.obj)) :=
  (stack P H).rankHom.comp ((tRight_scales A).rankHom _)

theorem paste_apply (U : Sb (copies ι H)) :
    paste P H U = (stack P H).hom.push (U.tensor ⊤) := by
  rw [U.tensor_top]; rfl

theorem paste_mat [QLinear C]
    (f : Mor P.obj Q.obj) (m : MatIso ι κ) (r : IsoA A B)
    (h : ∀ i j, P.incl i ≫ₐ f ≫ₐ Q.proj j = m.mat j i • r.hom)
    (U : Sb (copies ι H)) :
    (H ◁ₐ f).push (paste P H U) = paste Q H (m.onCut U) := by
  have eq : (stack P H).hom ≫ₐ H ◁ₐ f =
      (m.iso H).hom ⊗ₐ r.hom ≫ₐ (stack Q H).hom := by
    refine ((tLeft H).mapBipro Q).ext_in fun j => ext_out_wr fun i => ?_
    change _ ≫ₐ _ ≫ₐ H ◁ₐ Q.proj j = _ ≫ₐ _ ≫ₐ H ◁ₐ Q.proj j
    rw [Mor.seq_assoc, Mor.seq_assoc, raₐ% incl_stack, stack_proj,
      ← wl_seq, ← wl_seq, h, tMap_seq_tMap, tMap_seq_tMap, Mor.seq_aid,
      Mor.aid_seq, MatIso.iso_hom, ← entry, entry_scalar]
    rw [← tMapLeft_apply, map_rat_smul, tMapLeft_apply, ← tMapRight_apply (m.mat j i • _),
      map_rat_smul, tMapRight_apply]
  rw [paste_apply, paste_apply, ← Mor.seq_push, eq, Mor.seq_push, Sb.push_tensor,
    Mor.push_top, r.hom_epic.range]
  rfl

variable {τ : Type} [Finite τ]

omit [Tensor C] [Abel C] [Measured C] [TensorMeasured C] in
private theorem letter_in (u : τ ≃ κ × ι) (j : κ) (i : ι) :
    incl (fun _ => H) i ≫ₐ incl (fun _ => copies ι H) j ≫ₐ (copies.packProd H u).hom =
    incl (fun _ => H) (u.symm (j,i)) := by
  unfold copies.packProd copies.reindex
  rw [IsoA.trans_hom, ← Mor.seq_assoc, ← incl_flattenProd_inv (fun _ => H) j i,
    Mor.seq_assoc, raₐ% IsoA.inv_hom, incl_reindex_hom (fun _ => H) u.symm]

abbrev pair (u : τ ≃ ι × κ) : Tray τ (A ⊗ₒ B) := (P.tensor Q).reindex u

variable (u : τ ≃ ι × κ)

local notation "v" => u.trans (Equiv.prodComm ..)

omit [Abel C] [Measured C] [TensorMeasured C] in
private theorem block (j : κ) :
    (tAssoc (copies ι H) A B).hom ≫ₐ
      (incl (fun _ => copies ι H) j ≫ₐ (copies.packProd H v).hom) ▷ₐ (A ⊗ₒ B) ≫ₐ
      (stack (pair P Q u) H).hom =
    (stack P H).hom ⊗ₐ Q.incl j ≫ₐ (tAssoc H P.obj Q.obj).hom := by
  let d := (tRight A).mapBipro (biproData (fun _ : ι => H))
  refine ((tRight B).mapBipro d).ext_out fun i => ?_
  change (incl (fun _ => H) i ▷ₐ A) ▷ₐ B ≫ₐ _ = (incl (fun _ => H) i ▷ₐ A) ▷ₐ B ≫ₐ _
  erw [raₐ% tAssoc_nat, raₐ% tMap_seq_tMap, letter_in, tMap_aid, Mor.seq_aid, incl_stack,
    raₐ% tMap_seq_tMap, incl_stack, Mor.aid_seq, tAssoc_nat]
  change _ ≫ₐ H ◁ₐ (P.incl (u (u.symm (i,j))).1 ⊗ₐ Q.incl (u (u.symm (i,j))).2) = _
  rw [u.apply_symm_apply]

theorem paste_tile (U : Sb (copies ι H)) :
    paste (pair P Q u) H (U.tile v) =
    (tAssoc H P.obj Q.obj).hom.push ((paste P H U).tensor ⊤) := by
  let := Fintype.ofFinite κ
  change paste _ H ((copies.packProd _ _).hom.push (Sb.prodPi _)) = _
  rw [distribute, push_join, map_finset_sup, scatter Q, join_right, push_join]
  apply Finset.sup_congr rfl
  intro j _
  have e := congrArg (fun f => f.push ((U.tensor (⊤ : Sb A)).tensor (⊤ : Sb B)))
    (block P Q H u j)
  erw [Mor.seq_push, Mor.seq_push, Sb.assoc_push_tensor, Sb.top_tensor_top,
    Sb.push_tensor, Mor.aid_push, Mor.seq_push (incl ..),
    Mor.seq_push _ (tAssoc H P.obj Q.obj).hom, Sb.push_tensor] at e
  rw [Function.comp_apply, paste_apply, paste_apply]
  exact e

theorem paste_tile_right [QLinear C] (U : Sb (copies κ H)) :
    paste (pair P Q u) H (U.tile u) =
    (H ◁ₐ (tBraid Q.obj P.obj).hom).push
      ((tAssoc H Q.obj P.obj).hom.push ((paste Q H U).tensor ⊤)) := by
  classical
  erw [← paste_tile Q P H v,
    paste_mat (pair Q P v) (pair P Q u) H _ (.refl _) (tBraid B A), MatIso.refl_onCut,
    show (v).trans (Equiv.prodComm ..) = u by ext <;> rfl]
  intro i j
  have e : (pair Q P v).incl i ≫ₐ (tBraid ..).hom =
      (tBraid B A).hom ≫ₐ (pair P Q u).incl i :=
    tBraid_nat (Q.incl (u i).2) (P.incl (u i).1)
  erw [← Mor.seq_assoc, e, Mor.seq_assoc, MatIso.mat_refl, Matrix.one_apply]
  split
  · subst j; erw [BiproData.diag, Mor.seq_aid, one_smul]
  · rename_i h; erw [BiproData.off _ (Ne.symm h), Mor.seq_zero, zero_smul]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Pasting
