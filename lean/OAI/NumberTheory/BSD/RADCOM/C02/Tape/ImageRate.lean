module
public import OAI.NumberTheory.HeckeWeil.EN.MapAPI
import OAI.NumberTheory.HeckeWeil.AR.Shift

/-!
# Image rate
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Tape

open OAI.NumberTheory.HeckeWeil Ent AR Filter Function

variable {s : Scale} {P Q : Reg s}

lemma rate_le_of_card (h : ∀ᶠ i in s.l, Nat.card (P i) ≤ Nat.card (Q i)) :
    P.rate ≤ Q.rate :=
  le_of_tendsto_of_tendsto P.tendsto_rate Q.tendsto_rate
    (h.mono (fun _ hi => Scale.cost_mono hi))

/-- Range as a register. -/
abbrev imageReg (f : RHom P Q) : Reg s where
  carrier i := (f i).range
  bd := by
    obtain ⟨C,h⟩ := Q.bd
    exact ⟨C,h.mono fun _ hi => (Scale.cost_mono
      (Nat.card_le_card_of_injective _ Subtype.val_injective)).trans hi⟩


variable [MapAPI] {G : Geo s} [GroupLaw G] [EA G]

lemma pull_anchor_monoMap {f : Value P Q} (hf : MonoMap f) {t : ℝ} (ht : 0 ≤ t) :
    pull 0 f (anchor t : Em G Q) = anchor t :=
  (hf.pull_eq_restrict (anchor_mono ht)).trans (hf.restrict_anchor t)

lemma len_pull_anchor (f : RHom P Q) {t : ℝ} (ht : 0 ≤ t) :
    len (pull 0 f.val (anchor t : Em G Q)) = (imageReg f).rate * t := by
  let g : RHom P (imageReg f) := fun i => (f i).rangeRestrict
  let j : RHom (imageReg f) Q := fun i => (f i).range.subtype
  have hg : Onto g.val := g.quasi.onto fun i => (f i).rangeRestrict_surjective
  have hj : MonoMap j.val := j.quasi.monoMap fun _ => Subtype.val_injective
  have hn : 0 ≤ (anchor t : Em G (imageReg f)) := by
    simpa using (anchor_mono (X := Em G (imageReg f)) ht)
  rw [show f.val = j.val ∘ₑ g.val from rfl, hj.quasi.pull_comp hg.quasi,
    pull_anchor_monoMap hj ht, hg.len_inflate_zero hn, len_anchor, Em.rate_eq]


lemma loss_pull (f : RHom P Q) {t : ℝ} (ht : 0 ≤ t) {y : Em G Q} (hy : y ≤ anchor t) :
    len y - len (pull 0 f.val y) ≤ (Q.rate - (imageReg f).rate) * t := by
  have h := f.quasi.gap_pull 0 (anchor t) y
  rw [gap_of_ge hy, gap_of_ge (f.quasi.pull_mono 0 hy),
    len_pull_anchor f ht, len_anchor, Em.rate_eq] at h
  linarith

end OAI.NumberTheory.BSD.RADCOM.Tape
