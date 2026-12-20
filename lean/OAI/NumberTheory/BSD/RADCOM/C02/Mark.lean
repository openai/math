module

public import OAI.NumberTheory.BSD.RADCOM.C02.Layout
public import OAI.NumberTheory.HeckeWeil.G.Copies

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Mark
open OAI.NumberTheory.HeckeWeil.G OAI.NumberTheory.HeckeWeil.AR Layout

section Labels

/-- Extra binary labels to detect permutations faithfully. -/
abbrev Bits {τ : Type} (L : Layout τ) := L.Letters (fun _ => Bool)

variable {τ : Type} {L M : Layout τ}

abbrev bitMap (h : L.Hom M) : Bits L ≃ Bits M := h.relabel _

lemma bit_faithful (g h : L.Hom M) (he : ∀ x, bitMap g x = bitMap h x) : g = h := by
  classical
  apply Layout.Hom.ext
  intro i
  let x : Bits L := fun j => decide (j = i)
  have hx : x (g.e.symm (g.e i)) = x (h.e.symm (g.e i)) :=
    congrFun (he x) (g.e i)
  have hh : h.e.symm (g.e i) = i := by simpa [x] using hx.symm
  exact h.e.symm_apply_eq.mp hh

end Labels

/-- Product register: base plus layout, independently. -/
@[instance_reducible] def frame (F : Frame) (τ : Type) : Frame where
  Reg := F × Layout τ
  box A B := (A.1 ▣ B.1, A.2 ++ₗ B.2)
  unit := (F.unit, empty)
  Gate A B := (A.1 ⟶ᵍ B.1) × A.2.Hom B.2

  id A := (F.id _, .refl _)
  inv g := (g.1⁻¹ᵍ, g.2.symm)
  seq g h := (g.1 ≫ᵍ h.1, g.2.trans h.2)
  par g h := (g.1 ⊠ᵍ h.1, g.2.append h.2)
  swap _ _ := (F.swap .., .swap ..)
  assoc _ _ _ := (F.assoc .., .assoc ..)
  unitor _ := (F.unitor _, .right _)

  Ω := F.Ω
  L A ω := F.L A.1 ω × Bits A.2
  ne _ _ := by infer_instance
  sub ω := by change Subsingleton (_ × (Empty → Bool)); infer_instance
  pack := (Equiv.prodProdProdComm ..).trans (F.pack.prodCongr (pack ..))
  eval g ω := (F.eval g.1 ω).prodCongr (g.2.relabel _)

  faithful {A B} {g h} he := Prod.ext
    (F.faithful fun ω x => congrArg Prod.fst (he ω (x, fun _ => false)))
    (bit_faithful _ _ fun x => by
      obtain ⟨ω⟩ := F.axes
      obtain ⟨a⟩ := F.ne A.1 ω
      exact congrArg Prod.snd (he ω (a, x)))
  eval_id := by simp
  eval_inv := by simp [F.eval_inv]
  eval_seq := by simp
  eval_par := by simp
  eval_swap := by simp
  eval_assoc := by simp
  eval_unitor := by simp

variable {F : Frame} {τ : Type}

abbrev reg (A : F) (L : Layout τ) : frame F τ := (A, L)
scoped infix:69 " ⌢ₘ " => reg

abbrev gate {A B : F} {L M : Layout τ} (g : A ⟶ᵍ B) (h : L.Hom M) :
    (A ⌢ₘ L) ⟶ᵍ (B ⌢ₘ M) := (g, h)
scoped infix:69 " ⌣ₘ " => gate

variable [Copies F]
local notation "𝓡" => frame F τ

abbrev array (I : Slots) (A : 𝓡) : 𝓡 := (F.copy I ▣ A.1, A.2)
scoped infixr:67 " ▤ " => array

/-- Copy register times A = array up to the unit layout. -/
def arrayZip (I : Slots) (A : 𝓡) : ((F.copy I ⌢ₘ empty) ▣ A) ⟶ᵍ (I ▤ A) :=
  (F.id _, .left _)

/-- Associator with first register a copy spacer. -/
def arrayAssoc (I : Slots) (A B : 𝓡) : ((I ▤ A) ▣ B) ⟶ᵍ (I ▤ A ▣ B) :=
  (F.assoc .., .refl _)

/-- Repeat a gate on each copy. -/
def arrayMap (I : Slots) {A B : 𝓡} (g : A ⟶ᵍ B) :
    (I ▤ A) ⟶ᵍ (I ▤ B) :=
  (F.id _ ⊠ᵍ g.1, g.2)

/-- Permute copies. -/
def arrayPerm (I J : Slots) (A : 𝓡) (e : I ≃ J) :
    (I ▤ A) ⟶ᵍ (J ▤ A) :=
  (F.perm I J e ⊠ᵍ F.id _, .refl _)

/-- Merge nested copy registers. -/
def arrayFuse (I J : Slots) (A : 𝓡) :
    (I ▤ J ▤ A) ⟶ᵍ (I.prod J ▤ A) :=
  ((F.assoc ..)⁻¹ᵍ ≫ᵍ F.fuse I J ⊠ᵍ F.id _, .refl _)

class LooseData (W : Web 𝓡) where
  lstk (I : Slots) {A : 𝓡} : (I → W A) → W (I ▤ A)
  lmix (I : Slots) {A : 𝓡} : I.GLQ → W (I ▤ A) → W (I ▤ A)

export LooseData (lstk lmix)

section
variable {W : Web (frame F τ)} [LooseData W] {A : (frame F τ)}

abbrev lpair (x y : W A) : W (Slots.two ▤ A) :=
  lstk .two fun | false => x | true => y

scoped infixr:72 " ⊕ₘ " => lpair

abbrev lshear (x y : W A) : W (Slots.two ▤ A) :=
  lmix .two Slots.boolShear (x ⊕ₘ y)
end

/-- Array operations on equal blocks. -/
class Loose (W : Web 𝓡) [Lat W] extends LooseData W where
  lstk_inf (I : Slots) {A : 𝓡} (x y : I → W A) :
    lstk I (fun i => x i ⊓ y i) = lstk I x ⊓ lstk I y
  lstk_sup (I : Slots) {A : 𝓡} (x y : I → W A) :
    lstk I (fun i => x i ⊔ y i) = lstk I x ⊔ lstk I y
  lstk_shift (I : Slots) {A : 𝓡} (x : I → W A) (s : ℝ) :
    lstk I (fun i => shift (x i) s) = shift (lstk I x) s
  dist_lstk (I : Slots) {A : 𝓡} (x y : I → W A) :
    dist (lstk I x) (lstk I y) ^ 2 = (∑ i, dist (x i) (y i) ^ 2) / Fintype.card I
  lstk_const (I : Slots) {A : 𝓡} (x : W A) :
    lstk I (fun _ => x) = arrayZip I A ▷ᵍ (0 ⊗ᵍ x)
  lstk_ten (I : Slots) {A B : 𝓡} (x : I → W A) (y : W B) :
    arrayAssoc I A B ▷ᵍ (lstk I x ⊗ᵍ y) = lstk I (fun i => x i ⊗ᵍ y)
  ctrl_lstk (I : Slots) {A B : 𝓡} (g : I → (A.1 ⟶ᵍ B.1))
      (h : A.2.Hom B.2) (x : I → W A) :
    (F.ctrl I g ⌣ₘ h) ▷ᵍ lstk I x = lstk I (fun i => (g i ⌣ₘ h) ▷ᵍ x i)
  perm_lstk (I J : Slots) {A : 𝓡} (e : I ≃ J) (x : I → W A) :
    arrayPerm I J A e ▷ᵍ lstk I x = lstk J (fun j => x (e.symm j))
  fuse_lstk (I J : Slots) {A : 𝓡} (x : I → J → W A) :
    arrayFuse I J A ▷ᵍ lstk I (fun i => lstk J (x i)) =
      lstk (I.prod J) (fun ij => x ij.1 ij.2)

  lmix_id (I : Slots) {A : 𝓡} (x : W (I ▤ A)) :
    lmix I (.refl ..) x = x
  lmix_trans (I : Slots) {A : 𝓡} (g h : I.GLQ) (x : W (I ▤ A)) :
    lmix I (g.trans h) x = lmix I h (lmix I g x)
  lmix_inf (I : Slots) {A : 𝓡} (g : I.GLQ) (x y : W (I ▤ A)) :
    lmix I g (x ⊓ y) = lmix I g x ⊓ lmix I g y
  lmix_shift (I : Slots) {A : 𝓡} (g : I.GLQ) (x : W (I ▤ A)) (s : ℝ) :
    lmix I g (shift x s) = shift (lmix I g x) s
  dist_lmix (I : Slots) {A : 𝓡} (g : I.GLQ) (x y : W (I ▤ A)) :
    dist (lmix I g x) (lmix I g y) = dist x y
  lmix_act (I : Slots) {A B : 𝓡} (g : I.GLQ) (e : A ⟶ᵍ B) (x : W (I ▤ A)) :
    lmix I g (arrayMap I e ▷ᵍ x) = arrayMap I e ▷ᵍ lmix I g x
  lmix_ten (I : Slots) {A B : 𝓡} (g : I.GLQ) (x : W (I ▤ A)) (y : W B) :
    lmix I g (arrayAssoc I A B ▷ᵍ (x ⊗ᵍ y)) =
      arrayAssoc I A B ▷ᵍ (lmix I g x ⊗ᵍ y)
  lmix_const (I : Slots) {A : 𝓡} (g : I.GLQ) (x : W A) :
    lmix I g (lstk I (fun _ => x)) = lstk I (fun _ => x)
  lmix_only (I : Slots) {A : 𝓡} (g : I.GLQ) (i j : I) (hg : I.Single g i j)
      (x u : W A) (h : u ≤ x) :
    lmix I g (lstk I (I.only i x u)) = lstk I (I.only j x u)

  lshear_elim {A : 𝓡} (x y u v : W A) (h₁ : u ≤ x) (h₂ : u ≤ y)
      (h₃ : x ≤ v) (h₄ : y ≤ v) :
    lshear x y ⊓ (v ⊕ₘ u) = ((x ⊓ y) ⊕ₘ u) ∧
    lshear x y ⊔ (v ⊕ₘ u) = (v ⊕ₘ (x ⊔ y))


section components

omit [Copies F]

variable {A B C D : frame F τ}

@[simp] lemma box_fst (A B : 𝓡) : (A ▣ B).1 = A.1 ▣ B.1 := rfl
@[simp] lemma box_snd (A B : 𝓡) : (A ▣ B).2 = A.2 ++ₗ B.2 := rfl

@[simp] lemma id_fst (A : 𝓡) : ((frame F τ).id A).1 = F.id A.1 := rfl
@[simp] lemma id_snd (A : 𝓡) : ((frame F τ).id A).2 = .refl A.2 := rfl

@[simp] lemma inv_fst (g : A ⟶ᵍ B) : (g⁻¹ᵍ).1 = g.1⁻¹ᵍ := rfl
@[simp] lemma inv_snd (g : A ⟶ᵍ B) : (g⁻¹ᵍ).2 = g.2.symm := rfl

@[simp] lemma seq_fst (g : A ⟶ᵍ B) (h : B ⟶ᵍ C) :
    (g ≫ᵍ h).1 = g.1 ≫ᵍ h.1 := rfl
@[simp] lemma seq_snd (g : A ⟶ᵍ B) (h : B ⟶ᵍ C) :
    (g ≫ᵍ h).2 = g.2.trans h.2 := rfl

@[simp] lemma par_fst (g : A ⟶ᵍ B) (h : C ⟶ᵍ D) :
    (g ⊠ᵍ h).1 = g.1 ⊠ᵍ h.1 := rfl
@[simp] lemma par_snd (g : A ⟶ᵍ B) (h : C ⟶ᵍ D) :
    (g ⊠ᵍ h).2 = g.2.append h.2 := rfl

@[simp] lemma swap_fst (A B : 𝓡) :
    ((frame F τ).swap A B).1 = F.swap A.1 B.1 := rfl
@[simp] lemma swap_snd (A B : 𝓡) :
    ((frame F τ).swap A B).2 = .swap A.2 B.2 := rfl

@[simp] lemma assoc_fst (A B C : 𝓡) :
    ((frame F τ).assoc A B C).1 = F.assoc A.1 B.1 C.1 := rfl
@[simp] lemma assoc_snd (A B C : 𝓡) :
    ((frame F τ).assoc A B C).2 = .assoc A.2 B.2 C.2 := rfl

@[simp] lemma unitor_fst (A : 𝓡) :
    ((frame F τ).unitor A).1 = F.unitor A.1 := rfl
@[simp] lemma unitor_snd (A : 𝓡) :
    ((frame F τ).unitor A).2 = .right A.2 := rfl

lemma ext_empty_layout (g h : A ⟶ᵍ B) [IsEmpty B.2.idx] (e : g.1 = h.1) : g = h :=
  Prod.ext e (Layout.Hom.ext _ _ fun i => isEmptyElim (g.2.e i))

end components

section

omit [Copies F]

/-- Include the base frame. -/
@[instance_reducible] def includeBase (F : Frame) (τ : Type) : Recode F (frame F τ) where
  obj A := (A, empty)
  map g := (g, .refl _)
  zip _ _ := (F.id _, .left _)
  start := (frame F τ).id _
  map_id _ := rfl
  map_seq _ _ := rfl
  zip_par g h := by apply ext_empty_layout; simp
  zip_swap _ _ := by apply ext_empty_layout; simp
  zip_assoc _ _ _ := by apply ext_empty_layout; simp
  zip_unitor _ := by apply ext_empty_layout; simp

/-- Restriction to empty layout. -/
abbrev base (W : Web 𝓡) : Web F := W.pull (includeBase F τ)

end

lemma act_lstk {A B : 𝓡} {W : Web 𝓡} [Lat W] [Loose W] (I : Slots)
    (g : A ⟶ᵍ B) (x : I → W A) :
    arrayMap I g ▷ᵍ lstk I x = lstk I (fun i => g ▷ᵍ x i) := by
  have h : F.ctrl I (fun _ => g.1) = F.id _ ⊠ᵍ g.1 := by
    apply F.faithful
    intro ω; rw [F.forall_pack]
    intro i a; obtain ⟨j,rfl⟩ := (F.write I ω).surjective i
    simp only [Copies.eval_ctrl, Frame.eval_par, Frame.eval_id]
  have e := Loose.ctrl_lstk (A := A) (B := B) I (fun _ => g.1) g.2 x
  rw [h] at e
  exact e

private lemma zip_assoc_array (I : Slots) (A B : F) :
    let r := includeBase F τ
    (r.zip (F.copy I ▣ A) B ≫ᵍ r.map (F.assoc (F.copy I) A B)) =
      arrayAssoc I (r A) (r B) ≫ᵍ arrayMap I (r.zip A B) := by
  intro r
  let : IsEmpty (r (F.copy I ▣ A ▣ B)).2.idx := inferInstanceAs (IsEmpty Empty)
  apply ext_empty_layout
  change (F.id _ ≫ᵍ F.assoc ..) = (F.assoc _ _ _ ≫ᵍ F.id _ ⊠ᵍ F.id _)
  simp

open Loose Web


instance baseBlocks (W : Web 𝓡) [Lat W] [Loose W] : Blocks (base W) where
  stack I {A} := lstk I (A := includeBase F τ A) (W := W)
  mix I {A} := lmix I (A := includeBase F τ A) (W := W)
  stack_inf I {A} := lstk_inf (A := includeBase F τ A) (W := W) I
  stack_sup I {A} := lstk_sup (A := includeBase F τ A) (W := W) I
  stack_shift I {A} := lstk_shift (A := includeBase F τ A) (W := W) I
  dist_stack I {A} := dist_lstk (A := includeBase F τ A) (W := W) I
  stack_const I {A} := lstk_const (A := includeBase F τ A) (W := W) I
  stack_ten I {A B} x y := by
    let r := includeBase F τ
    change r.map (F.assoc (F.copy I) A B) ▷ᵍ r.zip (F.copy I ▣ A) B ▷ᵍ
      (W.ten (lstk I (A := r A) (W := W) x) (show W (r B) from y)) = _
    rw [← W.act_seq, zip_assoc_array, W.act_seq, lstk_ten, act_lstk]
    rfl
  ctrl_stack I {A B} g :=
    ctrl_lstk (A := includeBase F τ A) (B := includeBase F τ B) (W := W) I g (.refl _)
  perm_stack I J {A} := perm_lstk (A := includeBase F τ A) (W := W) I J
  fuse_stack I J {A} := fuse_lstk (A := includeBase F τ A) (W := W) I J
  mix_id I {A} := lmix_id (A := includeBase F τ A) (W := W) I
  mix_trans I {A} := lmix_trans (A := includeBase F τ A) (W := W) I
  mix_inf I {A} := lmix_inf (A := includeBase F τ A) (W := W) I
  mix_shift I {A} := lmix_shift (A := includeBase F τ A) (W := W) I
  dist_mix I {A} := dist_lmix (A := includeBase F τ A) (W := W) I
  mix_const I {A} := lmix_const (A := includeBase F τ A) (W := W) I
  mix_only I {A} := lmix_only (A := includeBase F τ A) (W := W) I
  mix_act I {A B} g e :=
    lmix_act (W := W) I g ((includeBase F τ).map e)
  mix_ten I {A B} g x y := by
    let r := includeBase F τ
    let f := r.map (F.assoc (F.copy I) A B)
    let z := r.zip (F.copy I ▣ A) B
    change W (I ▤ r A) at x
    change W (r B) at y
    change lmix I (A := r (A ▣ B)) g (f ▷ᵍ z ▷ᵍ (x ⊗ᵍ y)) =
      f ▷ᵍ z ▷ᵍ (lmix I g x ⊗ᵍ y)
    rw [← W.act_seq, ← W.act_seq, zip_assoc_array, W.act_seq, W.act_seq,
      lmix_act, lmix_ten]
  shear_elim {A} := lshear_elim (A := includeBase F τ A) (W := W)

end OAI.NumberTheory.BSD.RADCOM.Mark
