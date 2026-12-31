module
public import OAI.NumberTheory.Langlands.LatticeModifications.Scenery
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Plate

/-!
# Retaining a sticker's tray

For applying epoch results on the mission's log, we may use any actual
record, with tray simply specified literally. No link of the cuts or the
plans is necessary for this purpose.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig

open LatticeModifications Supply Theme PIT Filter

variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {S : Theme I} {T : Theme J} {B : T.Patch} {f : Face}
variable {x : S.Records} {y : T.Records}
variable {r : V.Reindex U}

lemma keep_mark (keep : ∀ j, x.tray (r j) = y.tray j)
    {b M m} (h : OrdMark (x.station U f) b M m) :
    OrdMark (y.station V f) b (fun j => M (r j)) (fun j => m (r j)) where
  white := h.white
  width := {
    supports := h.width.supports
    current := r.tendsto.eventually h.width.current
    le := r.tendsto.eventually h.width.le
    upper c ε δ := r.tendsto.eventually (h.width.upper c ε δ)
  }
  allowed := {
    fits := r.tendsto.eventually h.allowed.fits
    valid := (r.tendsto.eventually h.allowed.valid).mono fun j a => by
      show M (r j) ⊆ (y.tray j).kit.tokens
      rw [← keep]
      exact a
  }
  marked := (r.tendsto.eventually h.marked).mono fun j a => ⟨by
    show (y.tray j).kit.Marked _ _
    rw [← keep]
    exact a.1, a.2⟩
  gate := r.tendsto.eventually h.gate
  trim := by obtain ⟨b,w,k⟩ := h.trim; exact ⟨b,w,r.tendsto.eventually k⟩
  plain := r.tendsto.eventually h.plain

def retain (x : S.Records) (p : J → I) (y : T.Records) : T.Records :=
  fun j => { y j with tray := x.tray (p j) }

lemma retain_mark {b M m} (h : OrdMark (x.station U f) b M m) (r : V.Reindex U) :
    OrdMark ((retain x r y).station V f) b (fun j => M (r j)) (fun j => m (r j)) :=
  keep_mark (r := r) (y := retain x r y) (fun _ => rfl) h

lemma retain_ok {e : Deck V} (h : B.OK e y)
    (keep : ∀ᶠ j in V.f, x.tray (r j) = e.tray j) :
    B.OK e (retain x r y) :=
  ⟨h.toOK,keep,h.scale⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
