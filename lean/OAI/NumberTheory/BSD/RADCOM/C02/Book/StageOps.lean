module
public import OAI.NumberTheory.BSD.RADCOM.C02.Book.Stage
public import OAI.NumberTheory.BSD.RADCOM.C02.Window.RevStage
public import OAI.NumberTheory.HeckeWeil.G.ScaleStage
import OAI.NumberTheory.BSD.RADCOM.C02.Book.Transport
import OAI.NumberTheory.HeckeWeil.AR.Rescale
import OAI.NumberTheory.HeckeWeil.AR.Call
import OAI.NumberTheory.HeckeWeil.G.Latitude

/-!
# Reversing and scaling stage pages
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.BookData

open OAI.NumberTheory.HeckeWeil AR G ProbabilityTheory

variable [DisplAPI.{1}] [StrikeAPI]

lemma flipLaw {X : Type 1} [BTCone X] (x y : X) (v)
    (h : displ x y = gaussianReal 0 v) :
    displ (Rev.mk x) (Rev.mk y) = gaussianReal 0 v := by
  have e : displ (Rev.mk x) (Rev.mk y) = displ y x := by
    refine Page.displ_eq ?_
    intro t
    rw [call, Rev.gap_eq, call_left]; rfl
  rw [e, ← displ_rev, h, gaussianReal_map_neg, neg_zero]

variable {P : Type} {ν : P → ℝ} {T : Stage ν}

public lemma rev (h : T.Paged) (w : T.Windows) : (T.rev w).Paged := by
  obtain ⟨b⟩ := h
  exact ⟨{
    bit := b.bit
    perm := b.perm
    perm_refl := b.perm_refl
    perm_trans := b.perm_trans
    perm_par := b.perm_par
    perm_swap := b.perm_swap
    page n := (b.page n).map Rev.mk rfl (fun _ _ => rfl) flipLaw (fun _ hx => hx)
    perm_read g _ hf := Rev.ext (b.perm_read g hf)
    read_pad h _ hf := Rev.ext (b.read_pad h hf)
  }⟩

variable [RescaleAPI.{1}] (T) (c : ℝ) {A B : T.F}

def send (x : T.X A) : (T.scaled c).X A :=
  rescale c (dil (Rescale.factor c)⁻¹ x)

lemma send_law (x y : T.X A) :
    displ (send T c x) (send T c y) = displ x y := by
  refine Page.displ_eq (fun t => ?_)
  rw [send, send, Rescale.call_eq]
  change _ * call (dil (Rescale.factor c)⁻¹ x) (dil (Rescale.factor c)⁻¹ y) _ = _
  have hp := Rescale.factor_pos c
  rw [div_eq_inv_mul, call_dil _ _ (inv_nonneg.mpr hp.le), mul_inv_cancel_left₀ hp.ne']

section
omit [DisplAPI] [StrikeAPI]

lemma send_dist (x y : T.X A) : dist (send T c x) (send T c y) = dist x y := by
  have hp := Rescale.factor_pos c
  change Rescale.factor c * dist (dil (Rescale.factor c)⁻¹ x)
    (dil (Rescale.factor c)⁻¹ y) = _
  rw [dist_dil (inv_nonneg.mpr hp.le), mul_inv_cancel_left₀ hp.ne']

lemma send_zero : send T c (0 : T.X A) = 0 := by
  rw [send, dil_zero]; rfl

lemma send_ok (x : T.X A) (h : T.h x = 0) : (T.scaled c).h (send T c x) = 0 := by
  rw [Scaled.height]
  change _ * T.h (dil (Rescale.factor c)⁻¹ x) = _
  rw [T.arith.homog (inv_nonneg.mpr (Rescale.factor_pos c).le), h, mul_zero, mul_zero]

lemma send_act (g : A ⟶ᵍ B) (x : T.X A) :
    send T c (g ▷ᵍ x) = g ▷ᵍ send T c x := by
  rw [send, ← act_dil]; rfl

lemma send_tensor (x : T.X A) (y : T.X B) :
    send T c (x ⊗ᵍ y) = send T c x ⊗ᵍ send T c y := by
  rw [send, ← ten_dil]; rfl

end

variable {T}

public lemma scaled (h : T.Paged) : (T.scaled c).Paged := by
  obtain ⟨b⟩ := h
  exact ⟨{
    bit := b.bit
    perm := b.perm
    perm_refl := b.perm_refl
    perm_trans := b.perm_trans
    perm_par := b.perm_par
    perm_swap := b.perm_swap
    page n := (b.page n).map (send T c) (send_zero ..) (send_dist T c)
      (fun x y _ h => (send_law T c x y).trans h) (send_ok T c)
    perm_read g _ hf := by
      exact (send_act T c _ _).symm.trans (congrArg (send T c) (b.perm_read g hf))
    read_pad h _ hf := by
      have e := congrArg (send T c) (b.read_pad h hf)
      rw [send_act, send_tensor, send_zero] at e
      exact e
  }⟩

end OAI.NumberTheory.BSD.RADCOM.BookData
