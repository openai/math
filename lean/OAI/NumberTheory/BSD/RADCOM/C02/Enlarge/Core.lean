module
public import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Gray
public import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Paste

/-!
# Core coordinates and base form
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Enlarge

open OAI.NumberTheory.HeckeWeil G AR Mark Layout
variable {F : Frame} {τ : Type}
local notation "𝓡" => Mark.frame F τ
open Exp
variable [Copies F] {D : τ → Slots}
variable {X Y Z U : Exp.frame F D}
local notation "𝓔" => Exp.frame F D

variable {A B : F} {L M : Layout τ} {ω : F.Ω}

lemma swing_eval (h : Hom L M) (w : Words D L) :
    F.eval (swingRow F D h) ω (F.write (seeds D L) ω w) =
      F.write (seeds D M) ω (carry D h w) :=
  F.eval_perm ..

lemma join_eval (w : Words D L) (v : Words D M) :
    F.eval (joinRow F D L M) ω (F.pack (F.write (seeds D L) ω w, F.write (seeds D M) ω v)) =
      F.write (seeds D (L ++ₗ M)) ω (pack _ _ _ (w,v)) := by
  erw [joinRow, Frame.eval_seq, Copies.eval_fuse, Copies.eval_perm]

/-- Core row label. -/
def stem (D : τ → Slots) (a : F.L A ω) (w : Words D L) :
    F.L (core D A L).1 ω :=
  F.pack (a, F.write (seeds D L) ω w)

lemma forall_stem (p : F.L (core D A L).1 ω → Prop) :
    (∀ s, p s) ↔ ∀ a w, p (stem D a w) := by
  erw [F.forall_pack]
  simp [forallWrite, stem]

lemma fit_eval [Full F] (X : 𝓔) (a : F.L X.spine ω) (w : Words D X.lay) :
    F.eval (fit X).1 ω (stem D a w) = X.place ω (a,w) := by
  simp [fit, eval_realize, stem]

lemma coreGate_eval (g : A ⟶ᵍ B) (h : Hom L M) (a : F.L A ω) (w : Words D L) :
    F.eval (coreGate D g h).1 ω (stem D a w) =
      stem D (F.eval g ω a) (carry D h w) := by
  dsimp only [coreGate, stem]
  erw [Frame.eval_par, swing_eval]

lemma coreZip_eval (a : F.L A ω) (b : F.L B ω) (w : Words D L) (v : Words D M) :
    F.eval (coreZip D A B L M).1 ω (F.pack (stem D a w, stem D b v)) =
      stem D (F.pack (a,b)) (pack _ _ _ (w,v)) := by
  dsimp only [coreZip, stem]
  erw [Frame.eval_seq, Frame.eval_shuffle, Frame.eval_par, Frame.eval_id, join_eval]

lemma coreArray_eval (I : Slots) (i : F.L (F.copy I) ω) (a : F.L A ω) (w : Words D L) :
    F.eval (coreArray D I A L).1 ω (stem D (F.pack (i,a)) w) =
      F.pack (i, stem D a w) :=
  F.eval_assoc ..

lemma fit_array [Full F] (I : Slots) (X : 𝓔) :
    fit (plain D (F.copy I) ▣ X) =
      coreArray D I X.spine X.lay ≫ᵍ arrayMap I (fit X) := by
  apply Prod.ext
  · erw [seq_fst]
    apply F.faithful
    intro ω; erw [forall_stem, F.forall_pack]
    intro i a w
    erw [fit_eval, Frame.eval_seq, coreArray_eval, Exp.place_plain]
    dsimp only [arrayMap]
    erw [Frame.eval_par, Frame.eval_id, fit_eval]
  · rfl

def singletonUnit (F : Frame) [Copies F] [Full F] (I : Slots) [Subsingleton I] :
    F.copy I ⟶ᵍ F.unit :=
  realize _ _ (fun ω =>
    (F.write I ω).symm.trans
      ⟨fun _ => F.dot ω, fun _ => Classical.choice I.ne,
       fun _ => Subsingleton.elim .., fun _ => Subsingleton.elim ..⟩)

def nurseryUnit (F : Frame) [Copies F] [Full F] (D : τ → Slots) :
    nursery F D empty ⟶ᵍ (Mark.frame F τ).unit :=
  rowOnly (singletonUnit F (seeds D empty)) _

lemma fit_plain_gate [Full F] (D : τ → Slots) (A : F) :
    bendZip A _ empty ≫ᵍ fit (plain D A) =
      (𝓡).id _ ⊠ᵍ nurseryUnit F D ≫ᵍ (𝓡).unitor _ := by
  apply Prod.ext
  · simp only [seq_fst, par_fst, id_fst, unitor_fst, bendZip, bend]
    apply F.faithful
    intro ω; erw [F.forall_pack]
    intro a; erw [forallWrite]; intro w
    erw [Frame.eval_seq, Frame.eval_id, Frame.eval_seq, Frame.eval_par, Frame.eval_id, Frame.eval_unitor]
    exact fit_eval (plain D A) a w
  · apply Hom.ext; rintro (x|x) <;> cases x

open Web

section
variable {W : Web (Mark.frame F τ)}

lemma coreGate_paste (g : A ⟶ᵍ B) (h : Hom L M)
    (x : base W A) (y : W (nursery F D L)) :
    coreGate D g h ▷ᵍ paste x y =
      paste (g ▷ᵍ x) (swing F D h ▷ᵍ y) :=
  paste_act ..

lemma coreZip_paste (x : base W A) (y : W (nursery F D L))
    (u : base W B) (v : W (nursery F D M)) :
    coreZip D A B L M ▷ᵍ (paste x y ⊗ᵍ paste u v) =
      paste (x ⊗ᵍ u) (merge F D L M ▷ᵍ (y ⊗ᵍ v)) := by
  let s := rowOnly
    (F.shuffle A (F.copy (seeds D L)) B (F.copy (seeds D M))) (L ++ₗ M)
  let j := rowOnly
    (F.id (A ▣ B) ⊠ᵍ joinRow F D L M) (L ++ₗ M)
  change (s ≫ᵍ j) ▷ᵍ _ = _
  erw [act_seq]
  unfold s
  erw [paste_shuffle]
  exact paste_act_right ..

lemma fit_plain [Full F] (x : base W A) :
    fit (plain D A) ▷ᵍ paste x 0 = raw x := by
  erw [paste_eq, ← act_seq]
  erw [fit_plain_gate, act_seq, act_par, act_id, act_zero]
  exact act_unitor ..

end

section
variable {W : Web (Mark.frame F τ)}

def coreMix [LooseData W] (I : Slots) (g : I.GLQ)
    (x : W (core D (F.copy I ▣ A) L)) :
    W (core D (F.copy I ▣ A) L) :=
  (coreArray D I A L)⁻¹ᵍ ▷ᵍ lmix I g (coreArray D I A L ▷ᵍ x)

variable [Lat W] [Loose W]

lemma coreStack_paste (I : Slots) (x : I → base W A) (y : W (nursery F D L)) :
    coreStack I (fun i => paste (x i) y) =
      paste (stack I x) y := by
  erw [coreStack, inv_act_eq_iff]
  exact (stack_paste ..).symm

lemma coreMix_paste (I : Slots) (g : I.GLQ) (x : base W (F.copy I ▣ A)) (y : W (nursery F D L)) :
    coreMix I g (paste x y) = paste (mix I g x) y := by
  erw [coreMix, inv_act_eq_iff]
  exact mix_paste ..

lemma fit_stack [Full F] (I : Slots) (x : I → W (heart X)) :
    fit (plain D (F.copy I) ▣ X) ▷ᵍ coreStack I x =
      lstk I (fun i => fit X ▷ᵍ x i) := by
  erw [fit_array, coreStack, act_seq, act_inv, act_lstk]

lemma fit_mix [Full F] (I : Slots) (g : I.GLQ) (x : W (heart (plain D (F.copy I) ▣ X))) :
    fit (plain D (F.copy I) ▣ X) ▷ᵍ coreMix I g x =
      lmix I (A := face X) g (fit (plain D (F.copy I) ▣ X) ▷ᵍ x) := by
  erw [fit_array, coreMix, act_seq, act_inv, act_seq, Loose.lmix_act]
  rfl

end

open C02

variable {σ : Type 1} {S : Signals F} {r : σ → Meter S τ}

namespace Grove
variable (g : Grove r D) (a : σ)

/-- Base form in core coordinates. -/
def hat (L : Layout τ) (x : base (r a).W A) :
    (r a).W (core D A L) :=
  paste x (g.y L a)

lemma gate_hat (f : A ⟶ᵍ B) (h : Hom L M) (x : base (r a).W A) :
    coreGate D f h ▷ᵍ g.hat a L x = g.hat a M (f ▷ᵍ x) := by
  erw [hat, hat, coreGate_paste, g.twist]

lemma zip_hat (x : base (r a).W A) (y : base (r a).W B) :
    coreZip D A B L M ▷ᵍ (g.hat a L x ⊗ᵍ g.hat a M y) =
      g.hat a (L ++ₗ M) (x ⊗ᵍ y) := by
  unfold hat
  erw [coreZip_paste, g.join]

lemma stack_hat (I : Slots) (x : I → base (r a).W A) :
    coreStack I (fun i => g.hat a L (x i)) = g.hat a L (stack I x) :=
  coreStack_paste ..

lemma mix_hat (I : Slots) (m : I.GLQ) (x : base (r a).W (F.copy I ▣ A)) :
    coreMix I m (g.hat a L x) = g.hat a L (mix I m x) :=
  coreMix_paste ..

lemma ruffle_hat (I : Slots) (h : I → Hom L M) (x : base (r a).W A) :
    ruffle I h (g.hat a L x) = g.hat a M (stack I (fun _ => x)) := by
  simp [ruffle, gate_hat, stack_hat]

lemma hat_shift (x : base (r a).W A) (t) :
    g.hat a L (shift x t) = shift (g.hat a L x) t :=
  shift_paste ..

lemma hat_inf (x y : base (r a).W A) :
    g.hat a L (x ⊓ y) = g.hat a L x ⊓ g.hat a L y :=
  inf_paste ..

lemma hat_sup (x y : base (r a).W A) :
    g.hat a L (x ⊔ y) = g.hat a L x ⊔ g.hat a L y :=
  sup_paste ..

variable [Full F]

lemma plain_hat (x : base (r a).W A) :
    fit (plain D A) ▷ᵍ g.hat a .empty x = raw x := by
  erw [hat, g.empty]
  exact fit_plain _

lemma apex_capped (X : 𝓔) : Capped (g.apex X a) :=
  (paste_capped capped_zero (g.capped _ _)).gact _

lemma apex_inv (X : 𝓔) :
    (fit X)⁻¹ᵍ ▷ᵍ g.apex X a = g.hat a X.lay (A := X.spine) 0 :=
  inv_act ..

lemma apex_plain (A : F) :
    g.apex (plain D A) a = 0 :=
  g.plain_hat a 0

end Grove
end OAI.NumberTheory.BSD.RADCOM.Enlarge
