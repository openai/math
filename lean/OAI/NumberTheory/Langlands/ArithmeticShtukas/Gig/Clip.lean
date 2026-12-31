module
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Focus
public import OAI.NumberTheory.Langlands.LatticeModifications.Scenery

/-!
# Sticker stocked at the actual buyer

A sticker ready to use can be revealed at an actual campaign, on retaining
the tray at the appointment.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig

open LatticeModifications Supply Stereo Theme Filter

variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {X : Theme I} {Y : Theme J} {x : X.Records} {y : Y.Records} {f : Face}

/-- Retain a sticker. -/
lemma clip {t : Sticker I} (z : t.Focal (x.station U f)) (r : V.Reindex U)
    (trays : ∀ᶠ j in V.f, x.tray (r j) = y.tray j) :
    (t.reindex r).Focal (y.station V f) := by
  have k : ∀ᶠ j in V.f, (x.station U f).K (r j) = (y.station V f).K j :=
    trays.mono fun _ e => congrArg Tray.kit e
  have tr : RoleSpare V (t.bag ∘ r) :=
    let ⟨_,h,g⟩ := z.roleSpare
    ⟨_,h,r.tendsto.eventually g⟩
  exact {
    white := z.white
    width := ⟨z.width.supports,r.tendsto.eventually z.width.current,r.tendsto.eventually z.width.le,
      fun _ _ h => r.tendsto.eventually (z.width.upper _ _ h)⟩
    allowed := ⟨by
      filter_upwards [r.tendsto.eventually z.allowed.valid,k] with j h e
      rwa [← e], r.tendsto.eventually z.allowed.fits⟩
    trim := tr
    gate := r.tendsto.eventually z.gate
    marked := by
      filter_upwards [r.tendsto.eventually z.marked,k] with j h e
      rwa [← e]
    plain := r.tendsto.eventually z.plain
    forMark := r.tendsto.eventually z.forMark
    strip := r.tendsto.eventually z.strip
    roleSpare := tr
    same := r.tendsto.eventually z.same
  }

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
