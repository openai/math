module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.SunPort
import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Origin.Seated

/-!
# Earning the Gown
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications

open _root_.Filter Supply Stereo Cuisine Tide Anchor

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {g : Foundry B S} {s : g.Shop}
variable {I : Type} {W : I → WireSys B.N} {U : UFrame I}
variable [GenericKit.{0}]
variable {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}

variable (L : Daylight S) (d : Oasis.Dial l a) (ρ : ℝ)
variable (deck : Deck U)
variable (r q : Mission.Run W o l (fun _ => a))
variable (K : Career s U W)
variable (x : ℕ) {D : Face} (b : Bay D)

variable [VelocityKit.{0}] [Serre.Available.{0}]
variable {good : ∀ o : Outpost B, S.Scope o.p → Prop}
variable [∀ i, (W i).Attained] [∀ i, (W i).Independent]
variable {L d ρ deck r q K x b}

private lemma Ballroom.gown
    (h : Ballroom d ρ deck r q)
    (a : SunPort L d ρ deck r K x b)
    (a' : SunPort L d ρ deck q K x b)
    (theatre : Playhouse S B good)
    (treaty : Notary.Treaty L good)
    (ok : good o l)
    (f) (hf : (origin d ρ).Valid f) :
    (origin d ρ).Gown K r q x b f := by
  intro k hv hi
  refine Origin.degree_of_showings ⟨_,U,deck.epoch.inn,deck.epoch.eventually_iff,?_⟩
    theatre treaty ok hf
  filter_upwards [h, a k.toSticker hv.focal hi, a' k.toSticker hv.focal hi]
    with i hs ha ha'
  obtain ⟨G,g,t,t',seats⟩ := hs
  obtain ⟨_,_,_,c,c',_⟩ := seats.office
  obtain ⟨A,u,m⟩ := ha
  obtain ⟨A',v,n⟩ := ha'
  obtain ⟨j,w,w'⟩ := (u.and v).exists
  obtain rfl : A = A' := by
    simpa only [Badges.forget_withZoom] using congrArg Sigils.forget (w.symm.trans w')
  exact ⟨_,_,_,seats,_,_,_, m G g t ⟨c.climate.mono g,c.fits.mono g⟩,
    n G g t' ⟨c'.climate.mono g,c'.fits.mono g⟩,u⟩

lemma Ballroom.gowns
    (h : Ballroom d ρ deck r q)
    (a : Promenade L d ρ deck r K)
    (a' : Promenade L d ρ deck q K)
    (theatre : Playhouse S B good)
    (treaty : Notary.Treaty L good)
    (ok : good o l) :
    Gowns d ρ r q K :=
  ⟨h.gown a.left a'.left theatre treaty ok, h.gown a.right a'.right theatre treaty ok⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
