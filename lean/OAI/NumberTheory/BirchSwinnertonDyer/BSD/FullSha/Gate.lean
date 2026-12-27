module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.ArithDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorGeneric


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.MonoidalCategory
open BSD.SharedCat BSD.P2 BSD.P2.H

namespace BSD.FullSha

variable {A : Arith.{u}}

abbrev Gate (V M : A.C) := V ⊗ M ≅ V ⊗ M

namespace Gate

variable {V V' V'' M X Y : A.C}
variable {u : Gate V M} {u' : Gate V' M} {u'' : Gate V'' M}

def before (u : Gate V M) (X : A.C) : Gate (X ⊗ V) M :=
  α_ X V M ≪≫ whiskerLeftIso X u ≪≫ (α_ X V M).symm

def after (u : Gate V M) (X : A.C) : Gate V (M ⊗ X) :=
  (α_ V M X).symm ≪≫ whiskerRightIso u X ≪≫ α_ V M X

def Hom (f : V ⟶ V') (u : Gate V M) (u' : Gate V' M) : Prop :=
  u.hom ≫ f ▷ M = f ▷ M ≫ u'.hom

def Preserves (u : Gate V M) (s : Cut V) : Prop :=
  pushCut u.hom (s ⊗ₖ ⊤) = s ⊗ₖ ⊤

theorem Hom.id (u : Gate V M) : Hom (𝟙 V) u u := by simp [Hom]

theorem Hom.comp {f : V ⟶ V'} {g : V' ⟶ V''} (h : Hom f u u') (k : Hom g u' u'') :
    Hom (f ≫ g) u u'' := by
  unfold Hom at *
  rw [comp_whiskerRight, ← Category.assoc, h, Category.assoc, k, Category.assoc]

theorem Hom.symm {f : V ⟶ V'} (h : Hom f u u') : Hom f u.symm u'.symm := by
  unfold Hom at *
  rw [Iso.symm_hom, Iso.symm_hom, Iso.inv_comp_eq, ← Category.assoc, h]
  simp

theorem Hom.after (X : A.C) {f : V ⟶ V'} (h : Hom f u u') :
    Hom f (u.after X) (u'.after X) := by
  unfold Hom at *
  simpa [Gate.after] using congrArg (fun g => (α_ _ _ _).inv ≫ g ▷ X ≫ (α_ _ _ _).hom) h

theorem Hom.before (X : A.C) {f : V ⟶ V'} (h : Hom f u u') :
    Hom (X ◁ f) (u.before X) (u'.before X) := by
  unfold Hom at *
  simpa [Gate.before] using congrArg (fun g => (α_ _ _ _).hom ≫ X ◁ g ≫ (α_ _ _ _).inv) h

theorem hom_before (u : Gate V M) (f : X ⟶ Y) :
    Hom (f ▷ V) (u.before X) (u.before Y) := by
  simp [Hom, before]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc]
  congr 2
  rw [Iso.inv_comp_eq, ← associator_naturality_left_assoc]
  simp

variable {s t : Cut V}

theorem Preserves.eq (h : u.Preserves s) :
    pushCut u.hom (s ⊗ₖ ⊤) = s ⊗ₖ ⊤ := h

theorem preserves_of_le (h : pushCut u.hom (s ⊗ₖ ⊤) ≤ s ⊗ₖ ⊤) :
    u.Preserves s :=
  eq_of_le_of_size_eq h (size_pushCut_mono ..)

theorem preserves_top (u : Gate V M) : u.Preserves ⊤ :=
  preserves_of_le (by rw [tensorCut_top_top]; exact le_top)

theorem preserves_bot (u : Gate V M) : u.Preserves ⊥ := by
  rw [Preserves, bot_tensorCut, pushCut_bot]

theorem Preserves.inf (h : u.Preserves s) (k : u.Preserves t) :
    u.Preserves (s ⊓ t) := by
  rw [Preserves, inf_tensorCut, pushCut_inf, h.eq, k.eq]

theorem Preserves.sup (h : u.Preserves s) (k : u.Preserves t) :
    u.Preserves (s ⊔ t) := by
  rw [Preserves, sup_tensorCut, pushCut_sup, h.eq, k.eq]

theorem Preserves.symm (h : u.Preserves s) : Preserves u.symm s := by
  rw [Preserves, Iso.symm_hom]
  conv_lhs => rw [← h.eq]
  rw [← pushCut_comp, Iso.hom_inv_id, pushCut_id]

theorem Preserves.trans {v : Gate V M} (h : u.Preserves s) (k : v.Preserves s) :
    Preserves (u ≪≫ v) s := by
  rw [Preserves, Iso.trans_hom, pushCut_comp, h.eq, k.eq]

theorem Preserves.pull_eq (h : u.Preserves s) :
    pullCut u.hom (s ⊗ₖ ⊤) = s ⊗ₖ ⊤ :=
  (pullCut_iso ..).trans h.symm.eq

theorem Preserves.push (h : u.Preserves s) {f : V ⟶ V'} (hf : Hom f u u') :
    u'.Preserves (pushCut f s) := by
  unfold Hom at hf
  rw [Preserves, ← pushCut_whiskerRight, ← pushCut_comp, ← hf, pushCut_comp, h.eq]

theorem Preserves.pull (h : u.Preserves s) {f : V' ⟶ V} (hf : Hom f u' u) :
    u'.Preserves (pullCut f s) := by
  have hf' : u'.inv ≫ f ▷ M = f ▷ M ≫ u.inv := hf.symm
  rw [Preserves, ← pullCut_whiskerRight, pushCut_iso,
    ← pullCut_comp, hf', pullCut_comp, ← pushCut_iso, h.eq]

theorem Preserves.before (h : u.Preserves s) (a : Cut X) :
    (u.before X).Preserves (a ⊗ₖ s) := by
  change pushCut ((α_ X V M).hom ≫ X ◁ u.hom ≫ (α_ X V M).inv)
    ((a ⊗ₖ s) ⊗ₖ ⊤) = (a ⊗ₖ s) ⊗ₖ ⊤
  rw [pushCut_comp, pushCut_associator, pushCut_comp, pushCut_whiskerLeft, h.eq,
    pushCut_associator_inv]

theorem Preserves.after (h : u.Preserves s) (X : A.C) :
    (u.after X).Preserves s := by
  change pushCut ((α_ V M X).inv ≫ u.hom ▷ X ≫ (α_ V M X).hom)
    (s ⊗ₖ ⊤) = s ⊗ₖ ⊤
  rw [← tensorCut_top_top M X, pushCut_comp, pushCut_associator_inv, pushCut_comp,
    pushCut_whiskerRight, h.eq, pushCut_associator]

theorem before_trans (u v : Gate V M) (X : A.C) :
    before (u ≪≫ v) X = (u.before X ≪≫ v.before X) := by
  ext
  simp [before]

theorem after_trans (u v : Gate V M) (X : A.C) :
    after (u ≪≫ v) X = (u.after X ≪≫ v.after X) := by
  ext
  simp [after]

theorem push_before (u : Gate V M) (a : Cut X) (s : Cut V) (t : Cut M) :
    pushCut (u.before X).hom ((a ⊗ₖ s) ⊗ₖ t) =
      pushCut (α_ X V M).inv (a ⊗ₖ pushCut u.hom (s ⊗ₖ t)) := by
  change pushCut ((α_ X V M).hom ≫ X ◁ u.hom ≫ (α_ X V M).inv) _ = _
  rw [pushCut_comp, pushCut_associator, pushCut_comp, pushCut_whiskerLeft]

theorem push_after (u : Gate V M) (a : Cut X) (s : Cut V) (t : Cut M) :
    pushCut (u.after X).hom (s ⊗ₖ t ⊗ₖ a) =
      pushCut (α_ V M X).hom (pushCut u.hom (s ⊗ₖ t) ⊗ₖ a) := by
  change pushCut ((α_ V M X).inv ≫ u.hom ▷ X ≫ (α_ V M X).hom) _ = _
  rw [pushCut_comp, pushCut_associator_inv, pushCut_comp, pushCut_whiskerRight]

theorem after_before_comm (u : Gate V M) (X Y : A.C) :
    (u.after Y).before X = (u.before X).after Y := by
  ext
  simp only [after, before, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  monoidal

theorem hom_before_assoc (u : Gate V M) (X Y : A.C) :
    Hom (α_ X Y V).hom (u.before (X ⊗ Y)) ((u.before Y).before X) := by
  simp only [Hom, before, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
  monoidal

def spectator (V : A.C) (e : M ≅ M) : Gate V M := whiskerLeftIso V e

theorem before_spectator (e : M ≅ M) (X V : A.C) :
    (spectator V e).before X = spectator (X ⊗ V) e := by
  ext
  simp [spectator, before]

theorem after_spectator (e : M ≅ M) (V X : A.C) :
    (spectator V e).after X = spectator V (whiskerRightIso e X) := by
  ext
  simp [spectator, after]

theorem spectator_preserves (s : Cut V) (e : M ≅ M) :
    (spectator V e).Preserves s := by
  apply preserves_of_le
  change pushCut (V ◁ e.hom) _ ≤ _
  rw [pushCut_whiskerLeft]
  exact tensorCut_mono le_rfl le_top

end Gate
end BSD.FullSha

end OAI.NumberTheory.BirchSwinnertonDyer
