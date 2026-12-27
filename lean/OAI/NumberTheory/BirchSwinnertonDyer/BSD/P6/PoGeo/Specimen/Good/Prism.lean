module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Lotus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Record
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GlobPer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Color

/-!
# Volume class

With the spanning property for high classes given by smooth representatives,
via antisymmetrizing and form-level uniqueness.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Specimen.Good

open Plate
open scoped Common.Analytic

variable {d : ℕ} {p : Specimen d ℂ} (h : p.Good)

local notation "here" => RingHom.id ℂ

theorem volume_holds : h.stage.Holds h.volume := ⟨h.volume_good, h.volume_closed⟩

theorem high_volume : h.view.High d h.volume :=
  h.view.high_iff_forall.mpr fun x => (h.volume_both x).left.high

theorem high_sub_deck {v : h.stage.Form} (good : h.stage.Holds v)
    (deg : h.stage.Deg d v) (high : h.view.High d v) :
    ∃ c : ℂ, v - h.stage.pull h.stage (h.deck.pt here) v = c • h.volume := by
  let f := (h.deck.pt here : h.space → h.space)
  have a : h.view.Hol h.view f := h.deck.hol_pt here
  have e : (fun x => f (f x)) = (fun x => x) :=
    congrArg (fun g => (g.pt here : _ → _)) h.deck_squared
  have w := good.sub (good.pull a.smooth)
  refine h.ratio w.good w.d (deg.sub (deg.pull h.stage f))
    (h.view.high_iff_forall.mp (high.sub (high.pull a))) ?_
  rw [map_sub, a.smooth.pull_pull a.smooth, e, Stage.pull_id, neg_sub]

open Sing

private theorem read_deck {v : h.stage.Form} (good : h.stage.Holds v) :
    bPull (h.deck.pt here).hom.continuous ℂ (h.stage.per (h.stage.record v)) =
      h.stage.per (h.stage.record (h.stage.pull h.stage (h.deck.pt here) v)) :=
  have a : h.stage.Smooth h.stage (h.deck.pt here) := (h.deck.hol_pt here).smooth
  (h.stage.per_dRPull _ a _).symm.trans
    (congrArg h.stage.per (h.stage.record_pull good a).symm)

/-- Period of the volume form. -/
def volClass : Betti (h.Y.pt here) ℂ :=
  h.stage.per (h.stage.record h.volume)

theorem volClass_deg : (Betti (h.Y.pt here) ℂ).Deg d h.volClass :=
  h.stage.per.deg₀ (h.stage.record_deg h.volume_holds h.volume_deg)

theorem volClass_anti :
    bPull (h.deck.pt here).hom.continuous ℂ h.volClass = -h.volClass := by
  unfold volClass
  rw [h.read_deck h.volume_holds, h.volume_deck, map_neg, map_neg]

theorem span_volClass_of_rep {x : Betti (h.Y.pt here) ℂ}
    (anti : bPull (h.deck.pt here).hom.continuous ℂ x = -x)
    {v : h.stage.Form} (good : h.stage.Holds v)
    (deg : h.stage.Deg d v) (high : h.view.High d v)
    (rep : h.stage.per (h.stage.record v) = x) :
    ∃ c : ℂ, x = c • h.volClass := by
  obtain ⟨c, e⟩ := h.high_sub_deck good deg high
  have e' := congrArg h.stage.per (congrArg h.stage.record e)
  rw [map_sub, map_sub, map_smul, Stage.per_smul, ← h.read_deck good, rep, anti,
      sub_neg_eq_add, ← two_smul ℂ] at e'
  exact ⟨_, (inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0) x).symm.trans (by
    rw [e', smul_smul]; rfl)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Specimen.Good
