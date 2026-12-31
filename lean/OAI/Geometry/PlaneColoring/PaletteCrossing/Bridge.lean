module

public import OAI.Geometry.PlaneColoring.Cover.CleanArc
public import OAI.Geometry.PlaneColoring.PaletteCrossing.Schema
public import OAI.Geometry.PlaneColoring.Pipes.Trigger.Rules
public import OAI.Geometry.PlaneColoring.Regal.MeshFacts

/-! Semantics of our extension of the Regal mesh. -/

open OAI.Tactic

public section
noncomputable section
namespace OAI.Geometry.PlaneColoring.PaletteCrossing
open Pipes Fan FiniteModel Regal

def remaining (H : Cover) (x : ℂ) (p : Palette) : Prop :=
  (H.M x).card = 4 ∧ ¬ H.Crown x ∧ ∃ q, H.Blocker x q ∧ p = H.M x \ q

lemma remaining_of {H : Cover} [H.Good] {x : ℂ} {p q : Palette}
    (hp : p.card = 2) (hq : q.card = 2) (hd : Disjoint p q)
    (hc : ¬ H.Crown x) (h : ¬5 ≤ (H.M x).card)
    (hm : p ⊆ H.M x) (hg : H.Letter x q) : remaining H x p := by
  have b : H.Blocker x q := ⟨hg, hq.ge⟩
  have hs : p ⊆ H.M x \ q := Finset.subset_sdiff.mpr ⟨hm, hd⟩
  have hk := Finset.card_le_card hs
  have he := Finset.card_sdiff_of_subset b.subset
  exact ⟨by omega, hc, q, b, Finset.eq_of_subset_of_card_le hs (by omega)⟩

variable {H : Cover} [H.Good] [H.HasParity] (s : Score H) (p : Plan)

@[expose] def model : Symbols p.stage where
  toTriggerSig := Trigger.sig p s
  king i v q := remaining H (p.point i v) (palette q)
  helm _ := H.ResidualPaletteSeparation

lemma model_has (i : p.Slot) (v : V) (q : Mask) :
    has (model s p) i v q ↔ palette q ⊆ H.M (p.point i v) := by
  change (∀ c, q.has c → color c ∈ H.M (p.point i v)) ↔ _
  simp only [Mask.has_iff]
  constructor
  · intro h a ha
    simpa using h (codeC a) ⟨codeC_lt _, by simpa⟩
  · exact fun h _ hc => h hc.2

lemma model_G (i : p.Slot) (v : V) (q : Mask) :
    (model s p).G i v q ↔ H.Letter (p.point i v) (palette q) := Iff.rfl

lemma model_crown (i : p.Slot) (v : V) :
    (model s p).crown i v ↔ H.Crown (p.point i v) := Iff.rfl

lemma model_A (i : p.Slot) (v : V) (d : D) (t : Bool) (c : C) :
    (model s p).A i v d t c ↔ color c ∈ s.letter (p.point i v) (p.angle i d) t :=
  Trigger.A ..

lemma two {q : Mask} : q.card = 2 ↔ (palette q).card = 2 := by
  rw [palette_card]
  exact BitVec.toNat_inj.symm

private lemma model_rules : Rules (model s p) where
  base := Trigger.rules p s
  remaining v a b ha hb h := by
    intro i hc hm hhas hg
    exact remaining_of (two.mp ha) (two.mp hb) ((Mask.disj_iff ..).mp h)
      hc hm ((model_has ..).mp hhas) hg
  exclusive v d a hd := by
    rintro i (h : H.ResidualPaletteSeparation) ⟨h1, h2, b, h3, h4⟩ ⟨h5, h6, c, h7, h8⟩
    have dist : dist (p.point i v) (p.point i (v.step d)) = 1 := by
      rw [MeshFacts.point_step i hd]; simp
    exact Cover.ResidualPaletteSeparation.residual_off_blockers H dist h1 h5 h2 h6 h3 h7 (h4.symm.trans h8)

lemma tested (verified : Verified) : Query (model s p) :=
  verified _ (model_rules ..)

lemma point_dir {d : D} (hd : d.ok p.lot) :
    p.point p.home (X.step d) = p.base + ray (p.angle p.home d) := by
  rw [MeshFacts.point_step _ ⟨?_, hd⟩, MeshFacts.point_root]; rfl
  unfold V.safe V.safeAt SafeCoeff
  decide

lemma angle_x : p.angle p.home 0 = p.α 0 := by
  change p.α 0 + (0 : ℕ) = _
  simp

lemma point_y : p.point p.home Y = p.base + ray (p.α 0) := by
  rw [point_dir, angle_x]
  exact ⟨by decide, p.valid.lower⟩

end OAI.Geometry.PlaneColoring.PaletteCrossing
