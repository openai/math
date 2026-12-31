module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Lantern
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Tally

/-! # Tally by own voice -/

public noncomputable section

namespace OAI.NumberTheory.Langlands

lemma TFun.hc_abbey_unit (A : Ac.{0}) [Tensor A] [Abel A] [Measured A] :
    (TFun.id A).HC := by
  intro C S L h
  have ok : Law.Compatible S L := ⟨h.realizable, h.balanced⟩
  rw [← (Law.isBalanced_iff S L).mp ok.balanced]
  exact ok

end OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT DG Lab

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
  {f : Starlight} {F : Face} {m : f.records I} {c : Seal.Mode}
  [Law.Calc]

lemma Refrains.counts [TimeLaw] [AllLengths f.H] {A G p s}
    {i : (f.S.theme I).Pad U}
    {χ : (f.bare U F i.data c).C → ℂ}
    (r : Refrains (f.accel c A F G i) χ) (h : f.Bright)
    (ring : Loop.Ringing U f.y p s A F G)
    (fit : Loop.Fits A F G i) :
    Counts f U F i.data c χ := by
  intro b e k a u lens z hz ι _ dims pl band bd fits
  have tm := TimeLaw.accelerates h ring fit b k u lens hz fits
  obtain ⟨cur, beck⟩ := r b k.toCamera
  exact ⟨Venue.cap_curtain hz cur, fun hl bound =>
    tm.cquotes h.hello (TFun.hc_abbey_unit _) hl (fun _ => cur z hz) (fun _ => bound) beck⟩

lemma Refrains.closed_span
    [BookLaw] [CurtainLaw f.H] [AllLengths f.H] [DayLaw] [CoreLaw]
    {α : (f.bare U F m c).Acc} {χ : (f.bare U F m c).C → ℂ}
    (ci : U.CI) (h : f.Bright)
    {p s} (gr : (f.years I).Grown U p s F m)
    {T : Set ((f.bare U F m c).C → ℂ)} (gen : ∀ y ∈ T, Refrains α y)
    (ap : ∃ z ∈ F.cone.tube, ∀ ε : ℝ, 0 < ε → ∃ y ∈ Submodule.span ℂ T,
      (f.bare U F m c).venue.Funds z ε (χ - y)) :
    Refrains α χ := by
  intro b e k
  have le : Submodule.span ℂ T ≤ (f.bare U F m c).venue.refrain k.hostId α :=
    Submodule.span_le.mpr (fun y hy => gen y hy b k)
  obtain ⟨_, age⟩ := gr
  have day := CoreLaw.day h.inert age c
  obtain ⟨z, hz, ap⟩ := ap
  refine Venue.refrain_closed (age.lights c).staffed hz
    (k.hostId_festive (day.movie b) h) ci ?_
  intro ε he
  obtain ⟨y, hy, err⟩ := ap ε he
  exact ⟨y, le hy, err⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
