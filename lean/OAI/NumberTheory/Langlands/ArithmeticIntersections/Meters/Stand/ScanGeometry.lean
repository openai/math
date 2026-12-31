module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.Film.Results.Runner

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.ScanAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Stand.ScanPrice
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.Route

/-!
# Basic point geometry

The exponential Q formula along a curve identifies the corresponding
distances via the recovery expansion. Product and naturality are by
routes along strips over the relevant arrows, using paired patches.
This covers section naturality too: oven routes any single gate and
thus by addition any arrow.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Stand

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Measurements Patchwork Filter Epoch
open scoped Ac Topology

variable {p : ℕ} [Fact p.Prime] {N D : Type} {r : Epoch p N}
variable {C : Ac.{0}} [Tensor C] [Rows C] {L : LabelCat C (Shelf D)} [L.Law]
variable {w : Stand L r}

private lemma compare {a d v : ℝ}
    (h : Tendsto (fun J => J ^ 2 * (Real.exp (v / (2 * J ^ 2)) - 1 - a / J))
      atTop (𝓝 (d / 2))) :
    a = 0 ∧ d = v := by
  have t : Tendsto (fun J => J ^ 2 * (Real.exp (v / (2 * J ^ 2)) - 1))
      atTop (𝓝 (v / 2)) := by
    have inv : Tendsto (fun J : ℝ => (J ^ 2)⁻¹) atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(tendsto_pow_atTop (by decide)).inv_tendsto_atTop, ?_⟩
      filter_upwards [eventually_gt_atTop 0] with J hJ
      exact ne_of_gt (by positivity)
    have dv : HasDerivAt (fun t : ℝ => Real.exp (v / 2 * t)) (v / 2) 0 := by
      simpa using ((hasDerivAt_id' 0).const_mul (v / 2)).exp
    refine (dv.tendsto_slope.comp inv).congr' (.of_forall fun J => ?_)
    dsimp only
    rw [Function.comp_apply, slope_def_field, sub_zero, div_inv_eq_mul, mul_zero, Real.exp_zero,
      ← div_div, div_eq_mul_inv (v / 2), mul_comm]
  have ha : a = 0 := by
    refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds
      ((t.sub h).div_atTop tendsto_id) ?_
    filter_upwards [eventually_gt_atTop 0] with J hJ
    dsimp
    field_simp
    ring
  subst a
  simp only [zero_div, sub_zero] at h
  exact ⟨rfl, by linarith [tendsto_nhds_unique h t]⟩

variable (k : w.film.price.Recovery) (A : Row L.cat)

lemma identify {x y : w.film.charts A} {v : ℝ}
    (h : ∀ (J : ℝ), 0 < J → w.film.price.Q x y J = Real.exp (v / (2 * J ^ 2))) :
    rk (k.map x) = rk (k.map y) ∧ dist (k.map x) (k.map y) ^ 2 = v := by
  rw [← sub_eq_zero]
  refine compare ((k.expansion x y).congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with J hJ
  rw [h J hJ]

lemma identify_origin (hw : w.Valid)
    {x : r.Clip A.lLab.flat} (hx : r.Tame norming x) {v}
    (h : r.Curve norming x r.blank v) :
    rk (w.point k A x) = 0 ∧ dist (w.point k A x) 0 ^ 2 = v := by
  have out := identify k A (x := w.scan A x)
    (y := w.film.charts.origin A) (v := v) (fun J hJ => Q_eq A hJ <| by
      rw [hw.scan A hx]
      change (w.slate A x).val _ (w.film.origin A) _ = _
      rw [← blank_origin_right]
      exact hw.curve A h hJ)
  rw [k.map_origin, k.S.rk_zero] at out
  exact out

/-- Gather the hypotheses on a film price recovery for scanning clips. -/
structure Prepared [Finite D] (_ : w.film.price.Recovery) : Prop where
  tame : ∀ S : Shelf D, ∀ t : D → ℝ, 0 ≤ t → r.Tame norming (r.oven S t)
  valid : w.Valid
  lawful : w.film.Lawful
  results : w.film.Results

namespace Prepared

variable [Finite D] {k} (h : Prepared k)
include h

lemma rank {x : r.Clip A.lLab.flat} (hx : r.Tame norming x) :
    rk (w.point k A x) = 0 := by
  obtain ⟨v, -, c⟩ := hx.origin
  exact (identify_origin k A h.valid hx c).1

lemma blank : w.point k A r.blank = 0 := by
  have hx := h.tame A.lLab 0 le_rfl
  rw [oven_zero] at hx
  exact dist_eq_zero.mp (sq_eq_zero_iff.mp (identify_origin k A h.valid hx hx.self).2)

lemma dist_sq
    {x y : r.Clip A.lLab.flat} {v} (hx : r.Tame norming x) (hy : r.Tame norming y)
    (c : r.Curve norming x y v) :
    dist (w.point k A x) (w.point k A y) ^ 2 = v :=
  (identify k A (h.valid.bound A hx hy c)).2

variable {A} {B : Row L.cat}

open Patchwork.Film.Strip

lemma le {x y : w.film.charts A}
    (r : x.strip.Route (aid _) y.strip) :
    k.map x ≤ k.map y := h.results.le k r

lemma act {x : w.film.charts A} {y : w.film.charts B} {e : A.Iso B}
    (r : x.strip.Both e y.strip) :
    k.S.act e (k.map x) = k.map y := h.results.act k h.lawful r

lemma eq {x y : w.film.charts A}
    (r : x.strip.Both (.refl _) y.strip) :
    k.map x = k.map y :=
  le_antisymm (h.le r.1) (h.le r.2)

lemma route (x : r.Clip A.lLab.flat) (y : r.Clip B.lLab.flat)
    (hx : r.Tame norming x) (hy : r.Tame norming y)
    (g : GA A.lLab B.lLab) (a : Mor A.lBase.obj B.lBase.obj)
    (e : ∀ᶠ s in haze.f, (y s).pull (g.rep s) = x s) :
    (w.scan A x).strip.Route (L.single A.pure B.pure g a) (w.scan B y).strip := by
  rw [h.valid.scan A hx, h.valid.scan B hy]
  have bx := (h.valid.slate A hx).good
  have by' := (h.valid.slate B hy).good
  refine ⟨bx, by', 1, ?_⟩
  filter_upwards [h.lawful.valid, h.lawful.fits, bx, by', g.allows, e] with
    s v fit gx gy ⟨t,_,eq⟩ pull
  rw [eq] at pull
  rw [Projection.map_single, eq]
  exact Patch.Move.paired_jump v gx gy t.injective pull.symm
    (fun _ => by simp only [rebate, ← pull, Cuts.price_pull]) (fit.map A.lBase B.lBase a)

lemma through (g : GA A.lLab B.lLab) (i : A.lBase.Iso B.lBase)
    {x : r.Clip A.lLab.flat} {y : r.Clip B.lLab.flat}
    (hx : r.Tame norming x) (hy : r.Tame norming y)
    (e : ∀ᶠ s in haze.f, (y s).pull (g.rep s) = x s) :
    k.S.act (A.lIso B g i) (w.point k A x) = w.point k B y := by
  refine h.act ⟨h.route _ _ hx hy g i.hom e, h.route _ _ hy hx g.inv i.inv ?_⟩
  have ae := (g.inv.mark.seq g.mark).ae
  rw [GA.inv_seq] at ae
  filter_upwards [ae,e] with s inv eq
  have c : g.rep s ∘ g.inv.rep s = id :=
    funext fun u => (inv u).symm.trans (Specs.rep_id _ _ _)
  rw [← eq, ← State.pull_comp, c, State.pull_id]

lemma gate {S T : Shelf D} (g : GA S T) {x : r.Clip S.flat} {y : r.Clip T.flat}
      (hx : r.Tame norming x) (hy : r.Tame norming y)
      (e : ∀ᶠ s in haze.f, (y s).pull (g.rep s) = x s) :
    k.S.act (L.sensorMap g) (w.mark k S x) = w.mark k T y :=
  h.through (A := L.sensorRow S) (B := L.sensorRow T) g (.refl 1) hx hy e

lemma mul {x : r.Clip A.lLab.flat} {y : r.Clip B.lLab.flat}
    (hx : r.Tame norming x) (hy : r.Tame norming y) :
    k.S.mul (w.point k A x) (w.point k B y) = w.point k (A * B) (bothClip x y) := by
  rw [point, point, ← k.map_mul]
  apply h.eq
  change ((w.scan A x).strip.mul (w.scan B y).strip).Both _ _
  rw [h.valid.scan A hx, h.valid.scan B hy, h.valid.scan (A * B) (hx.pair hy)]
  apply both_of_along
  filter_upwards [h.lawful.valid, h.lawful.fits,
    (h.valid.slate A hx).good, (h.valid.slate B hy).good,
    (h.valid.slate (A * B) (hx.pair hy)).good] with s v fit gx gy gz
  apply (along_mul s v gx gy).of_seq v
  erw [Projection.map_aid, Mat.seq_id]
  have g := gx.tensor gy v
  erw [Patch.paired_tensor] at g ⊢
  refine Patch.Along.paired v g gz (State.pull_id _).symm (fun i => ?_) (fit.mul _ _)
  simp only [rebate, bothClip, (hx.clear s).price_twin (hy.clear s), EReal.toReal_coe]
  ring

open scoped SG

lemma prod (S T : Shelf D) {x : r.Clip S.flat} {y : r.Clip T.flat}
    (hx : r.Tame norming x) (hy : r.Tame norming y) :
    k.S.act (L.sensorMul S T) (k.S.mul (w.mark k S x) (w.mark k T y)) =
      w.mark k (S ⋄₉ T) (bothClip x y) := by
  rw [mark, mark, h.mul hx hy]
  let A := L.sensorRow S * L.sensorRow T
  let B := L.sensorRow (S ⋄₉ T)
  exact h.through (A := A) (B := B) (.id _) (.mulOne 1) (hx.pair hy) (hx.pair hy)
    (Eventually.of_forall fun s => by
      rw [funext (Specs.rep_id _ s)]
      exact State.pull_id _)

lemma hearth (t : D → ℝ) (ht : 0 ≤ t) :
    ∃ z : k.S.Section, ∀ A, z A = w.point k A (r.oven A.lLab t) := by
  let z (A : Row L.cat) := w.scan A (r.oven A.lLab t)
  have good A := (h.results.admissible (z A)).good
  have route A B f : (z A).strip.Route f (z B).strip :=
    Route.all h.lawful (good A) (good B)
      (fun g a => h.route _ _ (h.tame _ t ht) (h.tame _ t ht) g a (r.oven_gate g t)) _
  refine ⟨⟨fun A => k.map (z A), fun {A B} e => h.act ⟨route _ _ _, route _ _ _⟩,
    ?_, ?_⟩, fun A => rfl⟩
  · intro A B g
    rw [← k.map_sum]
    apply h.eq
    have p := (route g.sum A bip.fst).lift h.lawful (route g.sum B bip.snd) g
    have q := (route A g.sum bip.inl).desc h.lawful (route B g.sum bip.inr) g
    erw [bip.lift, bip.total] at p
    erw [bip.desc, bip.total] at q
    exact ⟨p, q⟩
  · intro A B
    change w.point k (A * B) (r.oven (A.lLab ⋄₉ B.lLab) t) = _
    rw [oven_prod, ← h.mul (h.tame _ t ht) (h.tame _ t ht)]
    rfl

end Prepared
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Stand
