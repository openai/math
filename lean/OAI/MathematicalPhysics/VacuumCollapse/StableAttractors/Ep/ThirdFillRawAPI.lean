module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdFillRaw
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdFillRaw -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomainAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Paint.Nook -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.SkewAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWindEpoch -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutTapesAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.Robust -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.HCones -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SecondPinnedChanges -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.JEq -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBoundary -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd

-- internal

/-!
# Template and premetric estimates (EFill.2)

Main result: `Ep.Fill.raw`.
See `Third.Fill.Raw` for spec.

Here we establish the last remaining component: cone guards for both raw metrics.
The guard criterion asks, at very small radius, for supply
coming from an exactly skew-aligned jet on the shaft. We always
use the pinned template for this role; it has exact skew by
continuity from the wedge and the exact part identities of the
uncut stage. We use the criterion in the rim gauge for the template,
and the K-gauge for the clipping, which agrees with the premetric
on the wedge. In the latter case the supply is needed only when
the point is so close to the shaft that the template agrees with
the *regular* clipping and the discrepancy cost is within allowance.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

noncomputable section
open scoped Price

-- begin internal

section
namespace Paint
open scoped Epoch VDom

open Wedge Cyl Set Filter Topology Gauge
open scoped Accelerate

open ER

epoch_bundle Seal where
  nook := Nook.usually
  tapes := tapeBook
  rate := rates_good
  aligned := station_aligned
  trim := trim_cost

attribute [local instance] Seal.nook Nook.edge Edge.site Site.regular

lemma pull_delta {P : Gauge} {s : ℋ ℝ} {g h A B : ℋ (Mat 4)}
    (hh : P.Dom h 1) (hA : P.Dom A 1) (hB : P.Dom B 1)
    (d : P.Dom (g - h) s) (j : P.Dom (A - B) s) :
    P.Dom (g.pull A - h.pull B) s := by
  -- Use symbol rule on constant fields.
  have D : P.Sym 0 ((fun _ => g) - (fun _ => h)) (0 : ℋ ℝ) 1 s := Sym.const d
  exact (D.pull_delta_bounded (.const hh) (.const hA) (.const hB) (.const j)
    (by simpa using Dom.refl)).val

variable [Epoch]

/-- Pullback matrix of an Eulerian field. -/
abbrev pin (g : ℋ TenF) : ℋ GField := pullMetric chart (tensor g)

/-- Stationary pullback. -/
abbrev static : ℋ GField := station.orbit.aligned

variable [Seal] [Ladder] {y : ℋ (X 4)}

omit [Seal] [Ladder] in
lemma sym_pin (g : ℋ TenF) (y : ℋ (X 4)) : Ev (pin g y).Symm :=
  .all ((unpack_symm _).pull _)

/-! ## Comparing aligned matrices -/

lemma jac_field (hy : Here y) :
    ζ.g.Sym quart (jac chart) y 1 1 :=
  (chart_drift hy).along_jac (by norm_cast; price only)

omit [Ladder] in
lemma jac_static (hy : Here y) :
    ζ.g.Dom (jac φ y) 1 :=
  ((φ_drift hy.room).along_jac (l := 0) le_top).val

omit [Ladder] in
lemma static_size (hy : Here y) :
    ζ.g.Dom (unpack (full y)) 1 :=
  (full_sym hy.room).val.clm unpackCLM

omit [Ladder] in
lemma template_pull : Ev (template ∘ chart = pinned) :=
  maps.left.mono fun h => by funext; simp [template, h _]

lemma template_pin (hy : Here y) :
    ζ.g.Sym quart (pin template) y 1 1 := by
  have u : ζ.g.Sym quart (template ∘ chart) y 1 1 := by
    have h := ((pinned_low hy).mono (by vdom)).add
      ((full_sym hy.room).lower (by norm_cast; price only))
    refine Sym.congr ?_ (template_pull.mono EventuallyEq.of_eq)
    simpa using! h
  exact (u.clm unpackCLM).pull_bounded (jac_field hy)

lemma jac_delta (hy : Here y) :
    K.g.Sym 0 (jac chart - jac φ) y 1 (K.val ^ accuracy) :=
  (chart_close y).drift.along_jac_sub ((φ_drift hy.room).uc.lower le_top)
    (by norm_cast; price only)

lemma template_delta (hy : Here y) :
    ζ.Bd (-5) (dist (pin template y) (static y)) := by
  simp only [dist_eq_norm]
  refine Scale.Bd.of_dom (Dom.norm ?_)
  refine pull_delta (static_size hy) (jac_field hy).val (jac_static hy) ?_ ?_
  · have h := (pinned_low hy).val
    refine (h.clm unpackCLM).congr (template_pull.mono fun eq => ?_)
    rw [← eq]; rfl
  · exact (symζ (jac_delta hy) accuracy_neg (-5)).val

lemma pre_delta (hy : Here y) (hx : Ev (chart y ∈ work 80)) :
    K.Bd accuracy (dist (pin pre y) (static y)) := by
  simp only [dist_eq_norm]
  refine Scale.Bd.of_dom (Dom.norm ?_)
  refine pull_delta (domK (static_size hy)) (domK (jac_field hy).val)
    (domK (jac_static hy)) ?_ ?_
  · have mov := (shift_home (k := 0) (by norm_cast; price only) (work80 hx)).val
    have sub : K.g.Dom (pre (chart y) - full y) (K.val ^ accuracy) := by
      refine ((close80 hx).dom.sub mov).congr ?_
      evt [maps.left] with inv
      simp [origin, inv y]; rfl
    exact sub.clm unpackCLM
  · exact (jac_delta hy).val

/-! ## Exact skew -/

abbrev shaftAt (t : ℝ) : X 4 := X.cons t focus

section Shaft
open StableAttractors.Extensions

variable (t : ℋ ℝ)

omit [Ladder] in
lemma shaft_wedge : Ev (shaftAt t ∈ (drum 95).wedge) := by
  obtain ⟨_, h⟩ := Edge.wedges.point
  exact h.mono fun g => (g.drum level95).sturdy.toSound.axis_mem_wedge t

omit [Ladder] in
lemma shaft_small : Here (shaftAt t) := by
  obtain ⟨_, h⟩ := Edge.wedges.point
  apply here
  evt [h, shaft_wedge t] with g e
  exact (g.drum level95).sturdy.bounded e.1

lemma shaft_temporal : Ev (Temporal (pin template (shaftAt t))) := by
  obtain ⟨C, b⟩ := Seal.aligned
  obtain ⟨ε, pos, stable⟩ := temporal_stable 3 C
  have s := shaft_small t
  have e : Ev (dist (pin template (shaftAt t)) (static (shaftAt t)) < ε) :=
    by vdom [template_delta s, pos]
  obtain ⟨_, h⟩ := Edge.wedges.point
  evt [h, b, s.unit, shaft_wedge t,
    sym_pin template (shaftAt t), e] with g b i w m e
  exact (stable _ _ ((g.drum level95).guard _ w.1).temporal (b _ i).1 m e).1

abbrev part : ℋ TenF := gPartOn tuned

/-- Near shaft, the pinned clip and pinned template both coincide
with the pinned part, the latter statement restricted to the wedge. -/
lemma tip_germs :
    Ev ((pin gClip =ᶠ[𝓝 (shaftAt t)] pin part) ∧
      ∀ᶠ y in 𝓝 (shaftAt t), y ∈ (drum 95).wedge → pin template y = pin part y) := by
  obtain ⟨_, h⟩ := cache
  evt [h, Edge.nom.shade.inner, nap_pos, ppos K (-1.1*p)] with g deep n k
  let D := drum 95
  have sign := (g.drum level95).sturdy.toSound
  have nb : ∀ᶠ y in 𝓝 (shaftAt t), Splice.size y < K.val ^ (-1.1*p) := by
    change ∀ᶠ y in 𝓝 (D.axis t), max (D.ρ y) |D.v y| < _
    have co : Continuous (fun y => max (D.ρ y) |D.v y|) :=
      sign.ρ_reg.continuous.max D.v_reg.continuous.abs
    exact co.continuousAt.eventually (gt_mem_nhds (by simpa using k))
  constructor
  · refine nb.mono fun y small => ?_
    simp only [pin, pullMetric, tensor, deep y small.le, part]
  · have near : ∀ᶠ y in 𝓝 (shaftAt t), gapX y < nap :=
      gapX_cts.continuousAt.eventually (gt_mem_nhds (by simpa [gapX] using n))
    filter_upwards [near, nb] with y near small w
    have m := g.clean y ⟨w, (near.trans g.swell).le⟩ (Or.inr ((le_max_left ..).trans small.le))
    simp only [pin, pullMetric, tensor, g.paint y w near.le, ← m, deep y small.le, part]

omit [Seal] in
lemma tape_order : cfg.N+1 ≤ quart := by simp only [cfg]; price only

lemma clip_tip_reg : UCAt quart (pin gClip) (shaftAt t) := by
  have mem : Ev (chartInv (chart (shaftAt t)) ∈ (drum 95).wedge) :=
    (maps.left.and (shaft_wedge t)).mono fun p => by rw [p.1 _]; exact p.2
  have s := shaft_small t
  have reg := ((Edge.nom.band.sym (by price only) _ mem).uc.lower le_top).comp (chart_drift s).uc
  intro n hn
  evt [reg n (hn.trans (by norm_cast; price only)), (jac_field s).uc n hn] with r j
  exact (r.clm unpackCLM).pull j

/-- On shaft slices, exact skew transfers from the uncut part to the template. -/
lemma shaft_skew :
    Ev (skew cfg rates (pin template ∘ X.cons t) = 0) := by
  have k : ((cfg.N+1 : ℕ) : ℕ∞) ≤ quart := Nat.cast_le.mpr tape_order
  obtain ⟨_, h⟩ := Edge.wedges.point
  evt [h, tip_germs t, shaft_temporal t, (template_pin (shaft_small t)).uc _ k,
    clip_tip_reg t _ k,
    (Seal.tapes _ legal).part.part_tracks.aligned] with g germs temporal rt rg aligned
  have d := (g.drum level95).sturdy
  have thick : shaftAt t ∈ closure (interior (drum 95).wedge) := by
    rw [((d.hCones .wedge).lip d.pos).closure_interior]
    exact subset_closure (d.toSound.axis_mem_wedge t)
  push_cast at rt rg
  have j := JEq.of_closure rt (rg.congr germs.1.symm) (thick_nhds thick germs.2)
  have slice := j.pre (p := X.cons t) (y := focus) (contDiffAt_const.xcons contDiffAt_id)
  exact (skew_eq_tape (c := cfg) slice.left slice.right (slice.tape (by simp)) temporal).trans
    (aligned t)

end Shaft

/-! ## Supplying the guard criterion -/

section Level

abbrev front (r : ℋ ℝ) : ℋ Drum := play chart r

variable {r : ℋ ℝ}

/-- Stock for the template, by Taylor in the full tube from the shaft. -/
lemma stock (hs : Ev (front r).Sound)
    (tiny : ¬ ζ.g.Dom (1 : ℋ ℝ) ‖(front r).rel y‖) :
    Drum.Stock ζ.g cfg (front r) (pin template y) y :=
  Drum.tube_stock hs tiny (shaft_skew (y 0)) fun _ hz =>
    (template_pin (here hz)).lower (Nat.cast_le.mpr tape_order)

omit [Ladder] [Seal] in
lemma allowance_sq {D : Drum} (s : D.Sound) (x : X 4) (small : ‖D.rel x‖ ≤ D.patch) :
    D.ρ x ^ 2 ≤ D.allowance cfg x := by
  rw [D.norm_rel] at small
  have l := s.ρ_nonneg x
  have u : D.ρ x < 1 := s.patch_ρ ((le_max_right ..).trans small)
  have w := s.weights 0
  unfold Drum.allowance
  apply le_add_of_nonneg_of_le (by positivity)
  have nonneg : 0 ≤ 1 + 0.3 * αs D.b 0 := by linarith only [w.1]
  calc
    _ = D.ρ x ^ (2 : ℝ) := by norm_num
    _ ≤ _ := (Real.rpow_le_rpow_of_exponent_ge' l u.le nonneg (by linarith only [w.2])).trans
      (Real.rpow_le_rpow l (le_add_of_nonneg_left (abs_nonneg _)) nonneg)

/-- For the premetric (in the wedge), use the same template jet.
Supply is required only at points very close to the shaft,
where template coincides with regular clipping and the actual clip
is within allowance. -/
lemma pre_supply (hs : Ev (front r).Sound)
    (hy : Here y)
    (edge : Ev (y ∈ (drum 95).wedge))
    (clip : Ev (pre (chart y) = gClip (chart y))) :
    Drum.Supply K.g cfg (front r) (pin pre y) y := by
  intro tiny _
  change ¬ K.g.Dom _ (gapX y) at tiny
  obtain ⟨_, h⟩ := cache
  have patch : Ev (gapX y ≤ rimPatch) := by
    vdom [tiny, Edge.wedges.patchMag, Edge.wedges.patchPos]
  have nap0 : K.Mag 0 nap := zeta_powK _
  have small : Ev (gapX y ≤ nap) := by vdom [tiny, nap0, nap_pos]
  have in_patch : Ev (y ∈ trimPatch) := by
    evt [edge, small, h]
    exact ⟨edge, small.trans h.swell.le⟩
  have diff : K.g.Dom (pre (chart y) - template (chart y))
      ((front r).allowance cfg y) := by
    have g := Seal.trim y in_patch
    have a := g.trans (show K.g.Dom _ ((front r).allowance cfg y) from Dom.of_le (by
      evt [patch, hs]
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (allowance_sq hs y patch).trans (le_abs_self _)))
    refine a.congr ?_
    evt [edge, h, small, clip]
    rw [clip, h.paint y edge small]
    rfl
  have gap : K.g.Dom (pin pre y - pin template y) ((front r).allowance cfg y) := by
    have est := (diff.clm unpackCLM).pull (domK (jac_field hy).val)
    simp only [mul_one, one_mul, map_sub, Mat.sub_pull] at est
    exact est
  obtain ⟨g, skew, bd, err⟩ := stock (y := y) hs (fun hz => tiny (domK hz))
  exact ⟨g, skew, domK bd, (gap.add (domK err)).congr (.all (by simp))⟩

/-! ## Guards -/

lemma point_guards (hr : Ev (r ∈ stages)) (w : Ev (y ∈ (front r).wedge)) :
    Ev ((front r).GuardsAt (rimDelta^2) (pin template y) y ∧
      (front r).GuardsAt (rimDelta^2) (pin pre y) y) := by
  obtain ⟨_, h⟩ := cache
  have hl := hr.mono stage
  have hs : Ev (front r).Sound := by
    evt [h, hl]
    exact (h.play h.near _ hl).sturdy.toSound
  have i := w.mono fun m => m.1
  have hy := here ((hs.and i).mono fun q => q.1.bounded q.2)
  have w80 : Ev (chart y ∈ wedge 80) := by
    evt [h, hr, hl, w]
    apply h.mono hl level80 hr.2
    rwa [(h.level _ hl).wedge_mem, h.left y]
  have hx := (h.and w80).mono fun m => (m.1.level _ level80).subset m.2
  have ht : ordinary.Dom (temporalSize (static y)) 1 := by
    obtain ⟨C, b⟩ := Seal.aligned
    apply Dom.of_const (C := C)
    evt [b, hy.unit] with b m
    have p : 0 ≤ temporalSize (static y) := by unfold temporalSize Mat.lapse; positivity
    simpa [Real.norm_of_nonneg p] using (b _ m).1
  apply Ev.and
  · refine Edge.wedges.guard Seal.rate (G := ζ.g) (by vdom [width_mag]) maps.near hl i
      (sym_pin template y) ?_ ht ?_
    · change ¬ ζ.g.Dom rimDelta (dist (pin template y) (static y))
      vdom [Ev.all delta_eq, template_delta hy]
    · exact fun tiny _ => stock hs tiny
  · refine Edge.wedges.guard Seal.rate (G := K.g) (by vdom [Edge.wedges.widthMag])
      maps.near hl i (sym_pin pre y) ?_ ht (pre_supply hs hy ?_ ?_)
    · change ¬ K.g.Dom rimDelta (dist (pin pre y) (static y))
      vdom [Edge.wedges.deltaMag, pre_delta hy hx]
    · evt [h, hr, hl, w]
      exact h.edge hl (hr.2.trans (by norm_num)) w
    · exact (h.and w80).mono fun m => m.1.eq80 m.2

end Level

lemma guards : Ev (∀ r ∈ stages,
    let D := play chart r
    D.Guards (pin template) D.wedge ∧ D.Guards (pin pre) D.wedge) := by
  refine Ev.forall_iff.mpr fun r => Ev.imp_iff.mpr fun hr => ?_
  have h : Ev (∀ y ∈ (front r).wedge, (front r).GuardsAt (rimDelta^2) (pin template y) y ∧
      (front r).GuardsAt (rimDelta^2) (pin pre y) y) :=
    Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr (point_guards hr)
  evt [h]
  have p := pow_pos rimDelta_pos 2
  exact ⟨⟨_, p, fun y i => (h y i).1⟩, ⟨_, p, fun y i => (h y i).2⟩⟩

end Paint
end

-- end internal

namespace Fill
open scoped Tactic.Generic

/-- The template and premetric meet the specifications on typical epochs. -/
public theorem raw : Usually Raw := /-impl-/ by
  generic epoch =>
    have h : Paint.Seal := demand% Paint.Seal.usually
    have : Paint.Nook := h.nook
    have : Paint.Edge := Paint.Nook.edge
    have : Ladder := demand% ladder
    obtain ⟨_, geom⟩ := Paint.cache
    exact {
      per_t := Paint.per_template
      per_g := Paint.per_pre
      band := Paint.template_band
      reg := Paint.regular
      high := View.low_of.mpr fun _ hx =>
        (Paint.template_high (Paint.work80 hx)).lower (by norm_cast; price only)
      low := View.low_of.mpr fun _ hx =>
        (Paint.template_low (Paint.work80 hx)).lower (by norm_cast; price only)
      guard := Paint.guards
      wedge_eq := geom.mono fun h => h.eq80
      punct := geom.mono fun h _ => h.punct
      match_cavity := geom.mono fun h _ hr _ hx => h.cavity_germ (Paint.stage hr) hx
      quiet := geom.mono fun h r _ y _ => h.quiet_germ r y
      cavity_low := fun _ hr => Paint.cavity_low (hr.mono Paint.stage)
      cavity_error := fun _ hr => Paint.cavity_error (hr.mono Paint.stage)
      close := Paint.close }

end Fill

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
