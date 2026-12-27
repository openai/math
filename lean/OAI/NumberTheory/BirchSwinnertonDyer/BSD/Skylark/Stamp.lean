module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Skylark.Stamp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.GenericAlphabet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Skylark.Patterns.Site
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Up.UpSat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.UpDefs

/-!
# Stamp the saturated realization

To identify readability directly, note the two stages of
local closure: on each base field, and after extending to
the ultrapower. The inner closure is absorbed by the outer,
since we can assemble small-loss witnesses into sequences.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Skylark

open _root_.CategoryTheory CategoryTheory Filter Topology
open scoped ENNReal
open BSDSpec.Skylark Patterns Pattern Site
open Probe Stone P3.Spec

private lemma up_loss {P : Probe} {X Y : P.up.C} (a : ∀ n, X n ⟶ Y n) :
    Tendsto (fun n => P.loss (a n)) (hyperfilter ℕ)
      (𝓝 (P.up.loss (Up.arrow a))) := by
  rw [Up.loss_arrow]
  simpa only [ENNReal.coe_one, one_mul] using
    Up.tendsto_scale (hyperfilter ℕ) (fun _ => 1) (fun n => P.loss (a n))

variable {S : Type} [SemilatticeInf S] [OrderBot S] (D : (kit S).RealDim)

private def stamp : Stamp D.δ (site (stone D).up) where
  seq := ⟨Up.val, fun x => ⟨x⟩, fun _ => rfl, fun _ => rfl⟩
  join := Up.arrow
  onto _ _ a := ⟨Up.run a, Up.arrow_run a⟩
  join_eq _ _ := Up.arrow_eq
  id := Up.arrow_id
  comp := Up.arrow_comp
  silent := Up.silent_arrow
  loss := up_loss
  point X := upPoint (B := stone D) (U := X)
  dense X := Ultra.denseRange_point _ (fun n => (stone D).X (Up.val X n))
  natural {X Y} a u := by
    let b := Up.arrow (U := X) (V := Y) a
    refine (fwd_upPoint (B := stone D) b u).trans (Ultra.point_eq ?_)
    have e : ∀ᶠ n in hyperfilter ℕ, Up.run b n = a n := Up.run_arrow a
    filter_upwards [e] with n hn
    rw [hn]
    rfl
  represent x := by
    obtain ⟨y, h⟩ := exists_rep (B := stone D) x
    exact ⟨fun n => y n, h⟩
  clopen {X} y := exists_of_finite (U := X) (fun n => label D (y n))

variable (s : S) {X : D.probe.up.C} {x : (stone D).up.L X Bool}

private theorem raw_bit (h : (stamp D).Raw s x) : ((fields D).alg s).up.bit x := by
  obtain ⟨y, hr, hy⟩ := h
  change Rep x (fun n => label D (y n)) at hr
  refine Privacy.bit_iff.mpr (hr.read_of _ ?_)
  exact hy.mono fun _ h => Channel.respects.read h

/-- Choose termwise witnesses of local closure with controlled losses.
Bad set irrelevant. -/
private theorem cheap {y : ∀ n, (stone D).L (X n) Bool} (hr : Rep x y)
    (hy : ∀ᶠ n in hyperfilter ℕ, ((fields D).alg s).read (y n))
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ (Y : D.probe.up.C) (a : Y ⟶ X), D.probe.up.loss a ≤ δ ∧
      (stamp D).Raw s ((stone D).up.pull a x) := by
  have aux (n : ℕ) :
      ∃ (V : D.probe.C) (b : V ⟶ X n), ((fields D).alg s).read (y n) →
        (reader D s).respects ((stone D).pull b (y n)) ∧ D.probe.loss b < δ := by
    by_cases h : ((fields D).alg s).read (y n)
    · obtain ⟨V, b, hb⟩ := (((reader D s).read_iff _).mp h).small hδ
      exact ⟨V, b, fun _ => hb⟩
    · exact ⟨_, 𝟙 _, fun hx => (h hx).elim⟩
  choose V b hb using aux
  let Y : D.probe.up.C := ⟨V⟩
  let a : Y ⟶ X := Up.arrow b
  refine ⟨Y, a, le_of_tendsto (up_loss _) (hy.mono fun n h => (hb n h).2.le), ?_⟩
  let z (n) := (stone D).pull (b n) (y n)
  have hz : Rep ((stone D).up.pull a x) z :=
    (hr.pull a).congr ((Up.run_arrow _).mono fun n e =>
      congrArg (fun g => (stone D).pull g (y n)) e)
  exact ⟨fun n => z n, hz, hy.mono fun n h => (hb n h).1⟩

private theorem small (hx : ((fields D).alg s).up.bit x) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (Y : D.probe.up.C) (f : Y ⟶ X), D.probe.up.loss f < ε ∧
      (stamp D).Raw s ((stone D).up.pull f x) := by
  obtain ⟨y, hr⟩ := exists_rep x
  obtain ⟨V, b, hb, hε'⟩ := ((hr.read _).mp (Privacy.bit_iff.mp hx)).small hε
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (tsub_pos_of_lt hε')
  obtain ⟨Y, a, ha, h⟩ := cheap D s (hr.pull b) hb hδ
  refine ⟨Y, a ≫ b, (D.probe.up.loss_comp ..).trans_lt
    (lt_tsub_iff_right.mp (ha.trans_lt hδ')), ?_⟩
  rwa [pull_comp]

public theorem stamped :
    ∃ m : Stamp D.δ (site (stone D).up),
      ∀ s, m.Bears s (signal ((fields D).alg s).up) := by
  refine ⟨stamp D, fun s X x => ⟨?_, ?_⟩⟩
  · intro hx Y a ε hε
    obtain ⟨Z, b, hb, h⟩ := small D s (((fields D).alg s).up.bit_pull a hx) hε
    refine ⟨Z, b, hb, ?_⟩
    rw [← pull_comp] at h
    exact h
  · intro h
    refine ((fields D).alg s).up.bit_close _ (fun _ a ε hε => ?_)
    obtain ⟨Z, b, hb, hh⟩ := h _ a ε hε
    exact ⟨Z, b, hb, raw_bit D s hh⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Skylark
