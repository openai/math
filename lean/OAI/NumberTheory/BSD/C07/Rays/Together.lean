module

public import OAI.NumberTheory.BSD.C07.Rays.Spread
public import OAI.NumberTheory.BSD.C06.Lex.WidthAct
public import OAI.NumberTheory.BSD.C06.LexCut.Length
public import OAI.NumberTheory.BSD.C14.Dual.TensorFlat
import OAI.NumberTheory.BSD.C14.Dual.Cylinder

/-!
# Two-factor section spreads

One spread from width W via V to U = all dual images of product section
actions. We can transport this through comparisons at the two ends.
Used with the product burst for the split model; it sends a product
of cuts to product of the sends.
-/

attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

set_option autoImplicit false

public section
noncomputable section
namespace OAI.NumberTheory.BSD

open ShaFiniteness Stage Obj AG OrderDual HeckeWeil.AR
open scoped ComplexOrder HeckeWeil.AR.DualLen
open RankCircuits.EC (Geo)

variable {C : Stage}

namespace Burst
variable {ι κ : Type*} {L H L' H' : C.Obj} (b : Burst L H ι)

@[expose] def post (f : H ⟶ₒ H') : Burst L H' ι where
  hom i := f.comp (b.hom i)

lemma post_send [C.Full] (f : H ⟶ₒ H') (X) :
    (b.post f).send X = b.send (f.dmap X) := by
  rw [send_eq, send_eq]
  exact iSup_congr fun _ => Hom.comp_dmap ..

variable [C.Tensor] (c : Burst L' H' κ)

@[expose] def tens : Burst (L ⊗ₒ L') (H ⊗ₒ H') (ι × κ) where
  hom p := b.hom p.1 ⊗ₕ c.hom p.2

lemma tens_send [C.Full] [C.TensorVol] [C.TensorFlat] (X Y) :
    (b.tens c).send (X ⊗ᵈ Y) = b.send X ⊗ᵈ c.send Y := by
  rw [send_eq, iSup_prod, send_eq, DCut.iSup_tens]
  refine iSup_congr fun i => ?_
  rw [send_eq, DCut.tens_iSup]
  exact iSup_congr fun j => Hom.dmap_tens ..

end Burst

namespace LexMod.Cut
variable [LexLength] {E : Geo} {J : Scope} {F : LexMod (widthChart E J) C}
variable (X : F.Cut)
variable {U V W : Width}

lemma dual_mono (hu : GoodWidthIn J U) (hv : GoodWidthIn J V) (h : U ≤ V) :
    len (toDual (X.eval U)) ≤ len (toDual (X.eval V)) := by
  rw [len_toDual, len_toDual]
  simpa only [qlen, top_eval] using len_interval_mono (le_top : X ≤ ⊤) hu hv h

variable [C.Full]

lemma spread_eq (hu : GoodWidthIn J U) (hv : GoodWidthIn J V) (h : U ≤ V)
    {d} (hd : d = V - U) :
    (F.spreadBy U V d).send (toDual (X.eval V)) = toDual (X.eval U) := by
  rw [spreadBy_send, hd]
  exact congrArg toDual (X.iInf_comap_eval hu hv h)

lemma transport₂ [EncodeAPI] [stage.GradeAPI]
    (hu : GoodWidthIn J U) (hv : GoodWidthIn J V) (hw : GoodWidthIn J W)
    (huv : U ≤ V) (hvw : V ≤ W) {d e} (hd : d = V - U) (he : e = W - V)
    {L H : C.Obj} (lo : F.eval U ⟶ₒ L) (hi : F.eval W ⟶ₒ H)
    (b : Burst L H (RayKey E d × RayKey E e))
    (naturality : ∀ i j, hi.comp (F.act U W (i.val*j.val)) = (b.hom (i,j)).comp lo)
    (Z : H.DCut) (high : hi.dmap Z = toDual (X.eval W)) :
    lo.dmap (b.send Z) = toDual (X.eval U) := by
  let c := (F.spreadBy U V d).thenBurst (F.spreadBy V W e)
  rw [b.dmap_send c lo hi]
  · rw [high, Burst.then_send, X.spread_eq hv hw hvw he, X.spread_eq hu hv huv hd]
  · rintro ⟨i,j⟩
    rw [← naturality, mul_comm i.val, F.act_mul hu hv hw]
    · rfl
    · rw [← he]
      exact j.prop
    · rw [← hd]
      exact i.prop


/-- Compute dual length at low split width by spreading a cut from high.
Here `X` is on the whole Lex module, `F₁,F₂` are factors.
Assume split action compatibility and that `Z` realizes dual cut at high
via the factorwise arrows `f,g`. -/
lemma len_split [EncodeAPI] [stage.GradeAPI] [C.Tensor]
    {J₁ J₂ : Scope} (F₁ : LexMod (widthChart E J₁) C) (F₂ : LexMod (widthChart E J₂) C)
    {a b a' b' : Width} (ha : GoodWidthIn J a) (hb : GoodWidthIn J b)
    (ha' : GoodWidthIn J a') (hb' : GoodWidthIn J b')
    (le₁ : a ≤ a') (le₂ : b ≤ b')
    (lo : F.eval (a+b) ≅ₒ F₁.eval a ⊗ₒ F₂.eval b)
    (hi : F.eval (a'+b') ⟶ₒ F₁.eval a' ⊗ₒ F₂.eval b')
    (naturality : ∀ s t, s ∈ marks E (a'-a) → t ∈ marks E (b'-b) →
      hi.comp (F.act _ _ (s*t)) = (F₁.act _ _ s ⊗ₕ F₂.act _ _ t).comp lo.hom)
    {L H : C.Obj} (f : F₁.eval a' ⟶ₒ L) (g : F₂.eval b' ⟶ₒ H)
    (Z : (L ⊗ₒ H).DCut)
    (high : ((f ⊗ₕ g).comp hi).dmap Z = toDual (X.eval (a'+b'))) :
    len (toDual (X.eval (a+b))) =
      len ((((F₁.spread a a').post f).tens ((F₂.spread b b').post g)).send Z) := by
  rw [← lo.len_dmap]
  apply congrArg
  refine (X.transport₂ (ha.add hb) (ha'.add hb) (ha'.add hb')
    (add_le_add le₁ le_rfl) (add_le_add le_rfl le₂)
    ?_ ?_ lo.hom ((f ⊗ₕ g).comp hi) _ ?_ Z high).symm
  · abel
  · abel
  · intro i j
    change _ = ((f.comp _) ⊗ₕ (g.comp _)).comp lo.hom
    rw [Obj.Hom.tens_comp]
    exact congrArg ((f ⊗ₕ g).comp) (naturality _ _ i.prop j.prop)

end LexMod.Cut
end OAI.NumberTheory.BSD
