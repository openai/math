module
public import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Core

/-!
# Splitting core points into a base point and a residual
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Enlarge

open OAI.NumberTheory.HeckeWeil G AR C02 Mark Layout Exp Web Lat Loose
open scoped Classical

variable {F : Frame} [Copies F] {τ : Type} {D : τ → Slots}
  {A B C A' B' C' : F} {L M : Layout τ}
  {W : Web (Mark.frame F τ)}


namespace Cut

def bindWire (D : τ → Slots) (g : (B ▣ C) ⟶ᵍ A) (L : Layout τ) :
    ((B ▣ C ▣ F.copy (seeds D L)) ⌢ₘ L) ⟶ᵍ core D A L :=
  rowOnly ((F.assoc ..)⁻¹ᵍ ≫ᵍ g ⊠ᵍ F.id _) L

/-- Join base with residual. -/
def bind (g : (B ▣ C) ⟶ᵍ A) (x : base W B) (y : W (core D C L)) :
    W (core D A L) :=
  bindWire D g L ▷ᵍ paste x y

lemma bind_dist (g : (B ▣ C) ⟶ᵍ A) (x : base W B) (y z : W (core D C L)) :
    dist (bind g x y) (bind g x z) = dist y z := by
  rw [bind, bind, dist_act, dist_paste_l]

lemma bind_unit (y : W (core D C L)) :
    bind (unitLeft C) 0 y = y := by
  have e : bindWire D (unitLeft C) L = rowOnly (unitLeft _) L := by
    mark_chase [bindWire,unitLeft]
  rw [bind, e, paste_unit]


lemma bind_paste (g : (B ▣ C) ⟶ᵍ A)
    (x : base W B) (y : base W C) (z : W (nursery F D L)) :
    bind g x (paste y z) = paste (g ▷ᵍ (x ⊗ᵍ y)) z := by
  rw [bind, ← paste_assoc, ← act_seq]
  have e : rowOnly (F.assoc ..) L ≫ᵍ bindWire D g L =
      ((g ⊠ᵍ F.id _) ⌣ₘ .refl L) := by
    mark_chase [bindWire]
  rw [e, paste_act]
  exact congrArg (paste _) (act_id ..)

lemma gate_bind (v : A ⟶ᵍ A') (h : Hom L M) (g : (B ▣ C) ⟶ᵍ A)
    (x : base W B) (y : W (core D C L)) :
    coreGate D v h ▷ᵍ bind g x y = bind (g ≫ᵍ v) x (coreGate D (F.id C) h ▷ᵍ y) := by
  let k := F.id C ⊠ᵍ swingRow F D h
  erw [bind, bind, ← paste_act_right k h]
  rw [← act_seq, ← act_seq]
  congr 1
  mark_chase [bindWire, k, coreGate, core]

/-- New binding under tensoring. -/
def zipG (g : (B ▣ C) ⟶ᵍ A) (g' : (B' ▣ C') ⟶ᵍ A') :
    ((B ▣ B') ▣ C ▣ C') ⟶ᵍ (A ▣ A') :=
  F.shuffle .. ≫ᵍ g ⊠ᵍ g'


lemma zip_bind (g : (B ▣ C) ⟶ᵍ A) (g' : (B' ▣ C') ⟶ᵍ A')
    (x : base W B) (y : W (core D C L)) (x' : base W B') (y' : W (core D C' M)) :
    coreZip D A A' L M ▷ᵍ (bind g x y ⊗ᵍ bind g' x' y') =
      bind (zipG g g') (x ⊗ᵍ x') (coreZip D C C' L M ▷ᵍ (y ⊗ᵍ y')) := by
  let j := F.shuffle C (F.copy (seeds D L)) C' (F.copy (seeds D M)) ≫ᵍ
    F.id _ ⊠ᵍ joinRow F D L M
  unfold bind
  erw [← paste_act_right j (.refl (L ++ₗ M)), ← paste_shuffle, ← act_par]
  rw [← act_seq, ← act_seq, ← act_seq]
  congr 1
  mark_chase [bindWire, zipG, j, coreZip, core]

def stackG (I : Slots) (g : (B ▣ C) ⟶ᵍ A) :
    (B ▣ F.copy I ▣ C) ⟶ᵍ (F.copy I ▣ A) :=
  cross .. ≫ᵍ F.id _ ⊠ᵍ g


variable [Lat W] [Loose W]

lemma stack_bind (I : Slots) (g : (B ▣ C) ⟶ᵍ A)
    (x : base W B) (y : I → W (core D C L)) :
    coreStack I (fun i => bind g x (y i)) = bind (stackG I g) x (coreStack I y) := by
  unfold bind coreStack
  erw [← paste_act_right (F.assoc (F.copy I) C (F.copy (seeds D L)))⁻¹ᵍ (.refl L)]
  rw [← act_lstk, ← paste_stack]
  rw [← act_seq, ← act_seq, ← act_seq]
  congr 1
  mark_chase [bindWire,core,coreArray,stackG,behind,cross]

lemma ruffle_bind (I : Slots) (h : I → Hom L M) (g : (B ▣ C) ⟶ᵍ A)
    (x : base W B) (y : W (core D C L)) :
    ruffle I h (bind g x y) = bind (stackG I g) x (ruffle I h y) := by
  simp [ruffle,gate_bind,stack_bind]

end Cut
end OAI.NumberTheory.BSD.RADCOM.Enlarge
