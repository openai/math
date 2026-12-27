module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rigid.Fragment
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Orbit

/-!
# Replace an exact transfer by one with slight orbit
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rigid
open _root_.CategoryTheory CategoryTheory Probe RAb P3.Mask P3.Vol P3.Support P3.Precision
open scoped ENNReal
variable (R : Realization)

/-- Inclusion in the ambient lattice. -/
abbrev intoAmbient : R.W.disc ⟶ R.q.up.W ℤ := R.embed .base (.of ℤ ℤ)

local instance : Mono (intoAmbient R) := inferInstanceAs (Mono (R.embed .base (.of ℤ ℤ)))

/-- Inclusion from ambient into transferred ambient. -/
abbrev intoStar : R.q.up.W ℤ ⟶ (cs R.P).obj (R.q.W ℤ) := R.q.intoUp ℤ

local instance : Mono (intoStar R) := inferInstanceAs (Mono (R.q.intoUp ℤ))

variable {R}

/-- Exact transfer via the ambient lattice. -/
def BaseTransfer (L : R.W.disc.Part) (X : (R.q.W ℤ).Part) : Prop :=
  (L.image (intoAmbient R)).image (intoStar R) = csPart X

theorem exact_iff (L : R.W.disc.Part) :
    R.grid.a.Exact L ↔ ∃ X, BaseTransfer L X :=
  R.label_exact .base (.of ℤ ℤ) _

namespace BaseTransfer

variable {L : R.W.disc.Part} {X Y : (R.q.W ℤ).Part}

theorem image (b : BaseTransfer L X) : R.q.transfer X = L.image (intoAmbient R) := by
  change (csPart X).preimage (intoStar R) = _
  rw [← b,Part.preimage_image_of_mono]

theorem entropy (b : BaseTransfer L X) : h X ⊥ = h L ⊥ := by
  rw [← h_csPart,csPart_bot,← b,Part.bot_eq_zero,h_image_zero,h_image_zero]
  rfl

theorem restrict (b : BaseTransfer L X) (le : Y ≤ X) : ∃ L' ≤ L, BaseTransfer L' Y := by
  refine ⟨L ⊓ ((csPart Y).preimage (intoStar R)).preimage (intoAmbient R),inf_le_left,?_⟩
  rw [BaseTransfer,Part.image_inf_preimage,Part.image_inf_preimage,b,
    inf_of_le_right (csPart_le.mpr le)]

theorem translate (b : BaseTransfer L X) (g : R.Γ) :
    R.archAction.toAction.partPerm g (L.image R.W.incl) =
      ((R.q.transfer (((R.baseAction ℤ).act g).part X)).preimage
        (intoAmbient R)).image R.W.incl := by
  change (R.archAction.act g).part _ = _
  let d : (R.ρUp g).Iso R.W.disc R.W.disc := (R.modAction 0).act g
  have u : d.conj (R.archAction.act g) R.W.incl = R.W.incl := R.conj_incl g
  have v : d.conj ((R.upAction ℤ).act g) (intoAmbient R) = intoAmbient R :=
    R.conj_coeff_embed g (.of ℤ ℤ)
  rw [Relabel.Iso.part_image d,u,← R.part_transfer,b.image,
    Relabel.Iso.part_image d,v,Part.preimage_image_of_mono]

end BaseTransfer

variable (R)

theorem sub_orbit [R.World] (L : R.W.disc.Part)
    (hL : R.grid.a.Exact L) (fin : h L ⊥ ≠ ∞) :
    ∃ L' ≤ L, R.grid.a.Exact L' ∧ h L ⊥ ≤ h L' ⊥ + 1 ∧
      ∀ g : R.Γ, ∃ k ∈ R.slight,
        R.archAction.toAction.partPerm g (L'.image R.W.incl) =
          R.archAction.toAction.partPerm k (L'.image R.W.incl) := by
  obtain ⟨X,b⟩ := (exact_iff _).mp hL
  obtain ⟨Y,le,hY,h⟩ := R.base_orbit X (by rwa [b.entropy])
  obtain ⟨L',s,c⟩ := b.restrict le
  rw [b.entropy,c.entropy] at hY
  refine ⟨L',s,(exact_iff _).mpr ⟨_,c⟩,hY,fun g => ?_⟩
  obtain ⟨k,hk,e⟩ := h g
  exact ⟨k,hk,by rw [c.translate,c.translate,e]⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rigid
