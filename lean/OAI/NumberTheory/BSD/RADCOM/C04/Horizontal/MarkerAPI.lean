module
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Core
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Marker
public import OAI.NumberTheory.BSD.RADCOM.Pencil.ProdDefs

/-!
# Horizontal pencil, pullbacks and deck translations

API for marker pencil and substitutions.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh

open LitMult Sheet CategoryTheory AG.Space

/-- Conditions on a pullback. -/
structure CanPull (A : HMat ℕ) (P : QMat ℕ ℕ) : Prop where
  integral : P.Integral True color color
  pd : ∃ s t, A.PD s ∧ (A.pull P).PD t ∧ s.card = t.card

/-- Marker API (including horizontal action API). -/
class MarkerAPI : Prop extends HorizontalAPI where
  marker_pd (W : Coh) [W.Coords] (T : OAI.NumberTheory.BSD.RADCOM.Tower) [T.Laws] [T.Levels] [T.Bridge] (s) : (W.marker T s).PD s
  marker_isOne (W : Coh) [W.Coords] (T : OAI.NumberTheory.BSD.RADCOM.Tower) [T.Laws] [T.Levels] [T.Bridge] : (W.marker T ∅).IsOne
  marker_product (W : Coh) [W.Coords] (T : OAI.NumberTheory.BSD.RADCOM.Tower) [T.Laws] [T.Levels] [T.Bridge] {s t} :
    Disjoint s t → (W.marker T (s ∪ t)).Product (W.marker T s) (W.marker T t)
  eta_mark (W : Coh) [W.Coords] (T : OAI.NumberTheory.BSD.RADCOM.Tower) [T.Laws] [T.Levels] [T.Bridge] {s A B x} :
    HMat.PD A s → HMat.PD B s → x ∈ T.H (B-A) →
    W.η.arr (W.mark T A B x) = W.act T.E A B (T.baseMult (B-A) x)
  hpull_comp (W : Coh) [W.Coords] (E : Curve) {A P Q} :
    CanPull A P → CanPull (A.pull P) Q →
    W.hpull E (A.pull P) Q ⊚ W.hpull E A P = W.hpull E A (P * Q)
  hpull_diagId (W : Coh) [W.Coords] (E : Curve) {s A} :
    HMat.PD A s → W.hpull E A (.diagId s) = (W.horiz E A).id
  hpull_tensor (W : Coh) [W.Coords] (E : Curve) {s t s' t' A B} {P : QMat ℕ ℕ} :
    HMat.PD A s → HMat.PD B t → Disjoint s t →
    P.Integral True color color →
    (A.pull P).PD s' → (B.pull P).PD t' → Disjoint s' t' →
    s.card = s'.card → t.card = t'.card →
    W.hpull E (A+B) P = W.hpull E A P * W.hpull E B P
  hpull_act (W : Coh) [W.Coords] {E : Curve} {s t A B} {P : QMat ℕ ℕ} {m : LitMult E} :
    HMat.PD A s → HMat.PD B s → Adm (B-A) m →
    P.Integral True color color → s.card = t.card →
    (A.pull P).PD t → (B.pull P).PD t →
    W.η.arr (W.hpull E B P) ⊚ W.act E A B m =
      W.act E (A.pull P) (B.pull P) (LitMult.pull (B-A) P m) ⊚ W.η.arr (W.hpull E A P)
  hpull_mark (W : Coh) [W.Coords] (T : OAI.NumberTheory.BSD.RADCOM.Tower) [T.Laws] [T.Levels] [T.Bridge]
      {s t A B} {P : QMat ℕ ℕ} {x} :
    HMat.PD A s → HMat.PD B s → x ∈ T.H (B-A) →
    P.Integral True color color → s.card = t.card →
    (A.pull P).PD t → (B.pull P).PD t →
    W.hpull T.E B P ⊚ W.mark T A B x =
      W.mark T (A.pull P) (B.pull P) (T.pull P x) ⊚ W.hpull T.E A P
  deck_zero (W : Coh) [W.Coords] (E : Curve) {s A} :
    HMat.PD A s → W.deck E A 0 = (W.horiz E A).id
  deck_add (W : Coh) [W.Coords] (E : Curve) {s A} {t u : pt KB ⟶ E.world} :
    HMat.PD A s → IsOfFinAddOrder t → IsOfFinAddOrder u →
    W.deck E A (t+u) = W.deck E A t ⊚ W.deck E A u
  deck_iso (W : Coh) [W.Coords] (E : Curve) {s A} {t : pt KB ⟶ E.world} :
    HMat.PD A s → IsOfFinAddOrder t → (W.deck E A t).Iso
  deck_hpull (W : Coh) [W.Coords] (E : Curve) {A P} {t : pt KB ⟶ E.world} :
    CanPull A P → IsOfFinAddOrder t →
    W.deck E (A.pull P) t ⊚ W.hpull E A P =
      W.hpull E A P ⊚ W.deck E A (t ≫ E.lin kbI color color P)
  deck_tensor (W : Coh) [W.Coords] (E : Curve) {s u A B} {t : pt KB ⟶ E.world} :
    HMat.PD A s → HMat.PD B u → Disjoint s u → IsOfFinAddOrder t →
    W.deck E (A+B) t = W.deck E A t * W.deck E B t
  deck_act (W : Coh) [W.Coords] {E : Curve} {s A B} {m : LitMult E} {t : pt KB ⟶ E.world} :
    HMat.PD A s → HMat.PD B s → Adm (B-A) m → IsOfFinAddOrder t →
    W.η.arr (W.deck E B t) ⊚ W.act E A B m =
      W.act E A B (LitMult.deck (B-A) t m) ⊚ W.η.arr (W.deck E A t)
  deck_mark (W : Coh) [W.Coords] (T : OAI.NumberTheory.BSD.RADCOM.Tower) [T.Laws] [T.Levels] [T.Bridge]
      {s A B x} {t : pt KB ⟶ T.E.world} :
    HMat.PD A s → HMat.PD B s → x ∈ T.H (B-A) → IsOfFinAddOrder t →
    W.deck T.E B t ⊚ W.mark T A B x = W.mark T A B x ⊚ W.deck T.E A t
  arr_mark {W V : Coh} [W.Coords] [V.Coords] (F : W.Map V) [F.Coords]
      (T : OAI.NumberTheory.BSD.RADCOM.Tower) [T.Laws] [T.Levels] [T.Bridge] {s A B x} :
    HMat.PD A s → HMat.PD B s → x ∈ T.H (B-A) →
    F.c.arr (W.mark T A B x) = V.mark T A B x
  arr_hpull {W V : Coh} [W.Coords] [V.Coords] (F : W.Map V) [F.Coords]
      (E : Curve) {A P} :
    CanPull A P → F.c.arr (W.hpull E A P) = V.hpull E A P
  arr_deck {W V : Coh} [W.Coords] [V.Coords] (F : W.Map V) [F.Coords]
      (E : Curve) {s A} {t : pt KB ⟶ E.world} :
    HMat.PD A s → IsOfFinAddOrder t → F.c.arr (W.deck E A t) = V.deck E A t

export MarkerAPI (marker_pd marker_isOne marker_product eta_mark hpull_comp hpull_diagId
  hpull_tensor hpull_act hpull_mark deck_zero deck_add deck_iso deck_hpull deck_tensor
  deck_act deck_mark)

namespace Map
export MarkerAPI (arr_mark arr_hpull arr_deck)
end Map

end OAI.NumberTheory.BSD.RADCOM.Coh
