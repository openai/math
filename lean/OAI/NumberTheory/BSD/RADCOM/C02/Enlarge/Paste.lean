module
public import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Input
public import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Algebra
public import OAI.NumberTheory.HeckeWeil.G.Latitude

/-!
# Pasting and padding
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Enlarge

open OAI.NumberTheory.HeckeWeil G AR Mark Layout
variable {F : Frame} {τ : Type}
local notation "𝓡" => Mark.frame F τ

variable {W : Web (Mark.frame F τ)}
variable {A B C A' B' : F} {L M : Layout τ}

open Web

/-- View as a physical point. -/
def raw (x : base W A) : W (A ⌢ₘ empty) := x

lemma raw_zero : raw (0 : base W A) = 0 := rfl

lemma paste_eq (x : base W A) (y : W (B ⌢ₘ L)) :
    paste x y = bend _ (.left L) ▷ᵍ (raw x ⊗ᵍ y) := rfl

lemma pad_eq (x : base W A) :
    pad L x = rowOnly (F.unitor A) L ▷ᵍ paste x 0 := rfl

lemma raw_ten (x : base W A) (y : base W B) :
    raw (x ⊗ᵍ y) = paste x (raw y) := rfl

lemma raw_act (g : A ⟶ᵍ B) (x : base W A) :
    raw (g ▷ᵍ x) = rowOnly g empty ▷ᵍ raw x := rfl

section
open Lean

/-- Normalize to an equality with single gate on the left. -/
scoped macro "route_paste" : tactic =>
  `(tactic| (simp only [pad_eq, paste_eq, raw_zero, raw_ten, raw_act]; route))

end

lemma paste_zero :
    paste (0 : base W A) (0 : W (B ⌢ₘ L)) = 0 := by
  rw [paste_eq, raw_zero, ten_zero, act_zero]

lemma paste_act (g : A ⟶ᵍ A') (k : B ⟶ᵍ B') (h : Hom L M)
    (x : base W A) (y : W (B ⌢ₘ L)) :
    ((g ⊠ᵍ k) ⌣ₘ h) ▷ᵍ paste x y =
      paste (g ▷ᵍ x) ((k ⌣ₘ h) ▷ᵍ y) := by
  route_paste
  mark_via
  exact act_id ..

lemma paste_act_right (k : B ⟶ᵍ B') (h : Hom L M)
    (x : base W A) (y : W (B ⌢ₘ L)) :
    ((F.id A ⊠ᵍ k) ⌣ₘ h) ▷ᵍ paste x y = paste x ((k ⌣ₘ h) ▷ᵍ y) := by
  rw [paste_act, act_id]

lemma paste_assoc (x : base W A) (y : base W B) (z : W (C ⌢ₘ L)) :
    rowOnly (F.assoc ..) L ▷ᵍ paste (x ⊗ᵍ y) z = paste x (paste y z) := by
  route_paste
  mark_via ((𝓡).assoc ..)
  exact act_assoc ..

abbrev unitLeft (A : F) : (F.unit ▣ A) ⟶ᵍ A :=
  F.swap .. ≫ᵍ F.unitor _

lemma paste_unit (y : W (B ⌢ₘ L)) :
    rowOnly (unitLeft B) L ▷ᵍ paste 0 y = y := by
  route_paste
  mark_via (unitLeft (B ⌢ₘ L)) using [unitLeft]
  unfold unitLeft
  rw [act_seq, act_swap]
  exact act_unitor ..

lemma paste_shuffle (x : base W A) (x' : base W A')
    (y : W (B ⌢ₘ L)) (y' : W (B' ⌢ₘ M)) :
    rowOnly (F.shuffle ..) _ ▷ᵍ (paste x y ⊗ᵍ paste x' y') =
      paste (x ⊗ᵍ x') (y ⊗ᵍ y') := by
  route_paste
  mark_via ((𝓡).shuffle ..)
  exact act_shuffle ..

lemma dist_paste_l (x : base W A) (y y' : W (B ⌢ₘ L)) :
    dist (paste x y) (paste x y') = dist y y' := by
  rw [paste_eq, paste_eq, dist_act, dist_ten_l]

lemma dist_paste_r (x x' : base W A) (y : W (B ⌢ₘ L)) :
    dist (paste x y) (paste x' y) = dist x x' := by
  rw [paste_eq, paste_eq, dist_act, dist_ten_r]
  rfl

lemma pad_zero : pad L (0 : base W A) = 0 := by
  rw [pad_eq, paste_zero, act_zero]

lemma pad_act (g : A ⟶ᵍ A') (h : Hom L M) (x : base W A) :
    (g ⌣ₘ h) ▷ᵍ pad L x = pad M (g ▷ᵍ x) := by
  route_paste
  mark_via ((𝓡).id _ ⊠ᵍ bend _ h)
  rw [act_par, act_zero, act_id]

lemma pad_empty (x : base W A) : pad empty x = raw x := by
  route_paste
  mark_via ((𝓡).unitor _)
  exact act_unitor ..

lemma dist_pad (x y : base W A) :
    dist (pad L x) (pad L y) = dist x y := by
  rw [pad_eq, pad_eq, dist_act, dist_paste_r]

lemma pad_paste (x : base W A) (y : base W B) :
    pad L (x ⊗ᵍ y) = paste x (pad L y) := by
  route_paste
  mark_via ((𝓡).assoc ..)
  exact act_assoc ..

lemma pad_ten (x : base W A) (y : base W B) :
    pad (L ++ₗ M) (x ⊗ᵍ y) = pad L x ⊗ᵍ pad M y := by
  symm
  route_paste
  mark_via ((𝓡).shuffle .. ≫ᵍ (𝓡).id _ ⊠ᵍ rowOnly (F.unitor F.unit) _)
  rw [act_seq, act_shuffle, act_par, act_id, ten_zero, act_zero]

variable [Lat W]

lemma paste_length (x : base W A) (y : W (B ⌢ₘ L)) :
    len (paste x y) = len x + len y := by
  rw [paste_eq, len_act, len_ten]
  rfl

lemma paste_capped {x : base W A} {y : W (B ⌢ₘ L)} (hx : Capped x) (hy : Capped y) :
    Capped (paste x y) := by
  rw [paste_eq]; exact Capped.gact (Capped.gten (show Capped (raw x) from hx) hy) _

lemma paste_mono {x x' : base W A} {y y' : W (B ⌢ₘ L)}
    (hx : x ≤ x') (hy : y ≤ y') : paste x y ≤ paste x' y' := by
  rw [paste_eq, paste_eq, le_act_iff]
  exact ten_mono (show raw x ≤ raw x' from hx) hy

lemma pad_length (x : base W A) :
    len (pad L x) = len x := by
  rw [pad_eq, len_act, paste_length, len_zero, add_zero]

lemma raw_inf (x x' : base W A) : raw (x ⊓ x') = raw x ⊓ raw x' := rfl

lemma inf_paste (x x' : base W A) (y : W (B ⌢ₘ L)) :
    paste (x ⊓ x') y = paste x y ⊓ paste x' y := by
  simp [paste_eq, raw_inf, Lat.inf_ten, Lat.act_inf]

lemma paste_inf (x : base W A) (y y' : W (B ⌢ₘ L)) :
    paste x (y ⊓ y') = paste x y ⊓ paste x y' := by
  simp [paste_eq, ten_inf, Lat.act_inf]

lemma pad_inf (x x' : base W A) :
    pad L (x ⊓ x') = pad L x ⊓ pad L x' := by
  simp [pad_eq, inf_paste, Lat.act_inf]

lemma raw_sup (x x' : base W A) : raw (x ⊔ x') = raw x ⊔ raw x' := rfl

lemma sup_paste (x x' : base W A) (y : W (B ⌢ₘ L)) :
    paste (x ⊔ x') y = paste x y ⊔ paste x' y := by
  simp [paste_eq, raw_sup, Lat.sup_ten, Lat.act_sup]

lemma paste_sup (x : base W A) (y y' : W (B ⌢ₘ L)) :
    paste x (y ⊔ y') = paste x y ⊔ paste x y' := by
  simp [paste_eq, ten_sup, Lat.act_sup]

lemma pad_sup (x x' : base W A) :
    pad L (x ⊔ x') = pad L x ⊔ pad L x' := by
  simp [pad_eq, sup_paste, Lat.act_sup]

lemma raw_shift (x : base W A) (t) : raw (shift x t) = shift (raw x) t := rfl

lemma shift_paste (x : base W A) (y : W (B ⌢ₘ L)) (t) :
    paste (shift x t) y = shift (paste x y) t := by
  simp [paste_eq, raw_shift, Lat.shift_ten, Lat.act_shift]

lemma paste_shift (x : base W A) (y : W (B ⌢ₘ L)) (t) :
    paste x (shift y t) = shift (paste x y) t := by
  simp [paste_eq, ten_shift, Lat.act_shift]

lemma pad_shift (x : base W A) (t) :
    pad L (shift x t) = shift (pad L x) t := by
  simp [pad_eq, shift_paste, Lat.act_shift]

variable [Copies F]

abbrev front (I : Slots) (A B : F) (L : Layout τ) :
    (((F.copy I ▣ A) ▣ B) ⌢ₘ L) ⟶ᵍ (I ▤ ((A ▣ B) ⌢ₘ L)) :=
  rowOnly (F.assoc ..) L

abbrev behind (I : Slots) (A B : F) (L : Layout τ) :
    ((A ▣ F.copy I ▣ B) ⌢ₘ L) ⟶ᵍ (I ▤ ((A ▣ B) ⌢ₘ L)) :=
  rowOnly (cross ..) L

abbrev bendZip (A B : F) (L : Layout τ) :
    ((A ⌢ₘ empty) ▣ (B ⌢ₘ L)) ⟶ᵍ ((A ▣ B) ⌢ₘ L) :=
  bend _ (.left _)

lemma front_gate (I : Slots) :
    bendZip (F.copy I ▣ A) B L ≫ᵍ front I A B L =
      arrayAssoc I _ _ ≫ᵍ arrayMap I (bendZip A B L) := by
  mark_chase [bendZip, front]

lemma behind_gate (I : Slots) :
    bendZip A (F.copy I ▣ B) L ≫ᵍ behind I A B L =
      float I _ _ ≫ᵍ arrayMap I (bendZip A B L) := by
  mark_chase [bendZip, behind, float]

open Loose

variable [Loose W]

lemma raw_stack (I : Slots) (x : I → base W A) :
    raw (stack I x) = lstk I (fun i => raw (x i)) := rfl

lemma raw_mix (I : Slots) (g : I.GLQ) (x : base W (F.copy I ▣ A)) :
    raw (mix I g x) = lmix I (A := A ⌢ₘ empty) g (raw x) := rfl

lemma stack_paste (I : Slots) (x : I → base W A) (y : W (B ⌢ₘ L)) :
    front I A B L ▷ᵍ paste (stack I x) y = lstk I (fun i => paste (x i) y) := by
  rw [paste_eq, ← act_seq, front_gate, act_seq, raw_stack, lstk_ten, act_lstk]
  rfl

lemma paste_stack (I : Slots) (x : base W A) (y : I → W (B ⌢ₘ L)) :
    behind I A B L ▷ᵍ paste x (lstk I y) = lstk I (fun i => paste x (y i)) := by
  rw [paste_eq, ← act_seq, behind_gate, act_seq, float_stack, act_lstk]
  rfl

lemma mix_paste (I : Slots) (g : I.GLQ) (x : base W (F.copy I ▣ A)) (y : W (B ⌢ₘ L)) :
    lmix I g (front I A B L ▷ᵍ paste x y) =
      front I A B L ▷ᵍ paste (mix I g x) y := by
  rw [paste_eq, paste_eq, ← act_seq, ← act_seq, front_gate, act_seq, act_seq,
    raw_mix, lmix_act, lmix_ten]

lemma paste_mix (I : Slots) (g : I.GLQ) (x : base W A) (y : W (I ▤ (B ⌢ₘ L))) :
    lmix I g (behind I A B L ▷ᵍ paste x y) =
      behind I A B L ▷ᵍ paste x (lmix I g y) := by
  rw [paste_eq, paste_eq, ← act_seq, ← act_seq, behind_gate, act_seq, act_seq,
    lmix_act, float_mix]

lemma pad_gate (I : Slots) :
    rowOnly (F.unitor (F.copy I ▣ A)) L =
      front I A F.unit L ≫ᵍ arrayMap I (rowOnly (F.unitor A) L) := by
  mark_chase [front]

lemma pad_stack (I : Slots) (x : I → base W A) :
    pad L (stack I x) = lstk I (fun i => pad L (x i)) := by
  rw [pad_eq, pad_gate, act_seq, stack_paste, act_lstk]
  rfl

lemma pad_mix (I : Slots) (g : I.GLQ) (x : base W (F.copy I ▣ A)) :
    pad L (mix I g x) = lmix I (A := A ⌢ₘ L) g (pad L x) := by
  rw [pad_eq, pad_eq, pad_gate, act_seq, act_seq, lmix_act, mix_paste]

end OAI.NumberTheory.BSD.RADCOM.Enlarge
