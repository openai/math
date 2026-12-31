module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthInteriorSlot
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketBurstListen
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdFillWedge
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthViewWork
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClocks
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcInterpolate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Sym.CalcSymbolLoss -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewBlurPower -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewExtend -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewWorkAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Rims -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeLevels -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutHostAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWorldAPI

-- internal

/-!
# Reading in the past cone

Using moment-canceling smoothing in aligned coordinates. The cone
lies strictly in the past and below center; this buys exact sampling
and linearity even though the input may be uncontrolled beyond the
wedge or a time cutoff.

Lemmas assume `[Ep.IsEar]`, a typical property of the epoch (`isEar`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false
open scoped Accelerate FastAdditive

public section
noncomputable section
open scoped Dominance Price Tactic.Generic

open Filter Set Topology

def EarReady [Epoch] : Prop := /-impl-/
  Ladder ∧ UncutBook tuned ∧ Wedges

class IsEar [Epoch] : Prop where
  ready : EarReady

theorem isEar : Usually IsEar := /-impl-/ by
  generic e =>
    exact ⟨demand% ladder, (demand% uncutBook) tuned (.all tuned_norm), demand% wedges⟩

variable [Epoch] [IsEar]

-- begin internal

private theorem mapsRead : MapBook uframe chart chartInv := IsEar.ready.2.1.raw.maps

omit [IsEar] in
private theorem lowRead {φ : ℋ (X 4 → X 4)} {x : ℋ (X 4)} (hf : MapSpeed φ x) :
    K.g.Drift (root / 5 : ℕ) φ x 1 1 :=
  (hf.low.lower (Nat.cast_le.mpr (by unfold kHost; omega))).of_ordinary

private theorem highRead {φ : ℋ (X 4 → X 4)} {x : ℋ (X 4)} (hf : MapSpeed φ x) :
    K.g.Drift ⊤ φ x (fun _ => K.val ^ z) (K.val ^ (-z)) := by
  have : Ladder := IsEar.ready.1
  exact (hf.high.raise_iso (by dominance only)).mono (by dominance only)

-- end internal

theorem chart_drift_z (x : ℋ (X 4)) :
    K.g.Drift ⊤ chart x (fun _ => K.val ^ z) (K.val ^ (-z)) := /-impl-/
  highRead (mapsRead.speed_chart x)

theorem chartInv_drift_z (x : ℋ (X 4)) :
    K.g.Drift ⊤ chartInv x (fun _ => K.val ^ z) (K.val ^ (-z)) := /-impl-/
  highRead (mapsRead.speed_inv x)

/-- Points on the axle are in the reading zone. -/
theorem readZone_axis : Ev (∀ s : ℝ, chart (X.cons s Cyl.focus) ∈ readZone) := /-impl-/ by
  evt [mapsRead.left] with h
  intro s
  change ‖_ - _‖ ≤ _
  rw [h, X.tail_cons, sub_self, norm_zero]
  exact Real.rpow_nonneg K.pos.le _

-- begin internal

private theorem wedgesRead : Wedges := IsEar.ready.2.2

omit [IsEar] in
private theorem invTime [Cur] (x : X 4) : chartInv x 0 = x 0 := rfl

omit [IsEar] in
private theorem focusBd {x : ℋ (X 4)} {s : ℋ ℝ} {c : ℝ}
    (hs : Ev (x 0 = s)) (hx : K.Bd c (X.tail (chartInv x) - Cyl.focus)) :
    K.Bd c (chartInv x - X.cons s Cyl.focus) := by
  refine hx.mono_left ?_
  evt [hs]; rw [← dist_eq_norm, ← hs]; exact (dist_focus _).le

private theorem poleBd {x : ℋ (X 4)} {s : ℋ ℝ} {c : ℝ}
    (hx : K.Bd c (chartInv x - X.cons s Cyl.focus)) :
    K.Bd c (x - poleAxis s) := by
  have h := wedgesRead.chart_dist_dom mapsRead.near (chartInv x) (X.cons s Cyl.focus)
  simp only [dist_eq_norm] at h
  refine Scale.Bd.mono_left (.of_norm (Scale.of_dom_bd h.of_ordinary hx.norm)) ?_
  evt [mapsRead.right] with e
  change _ ≤ ‖chart _ - poleAxis s‖
  rw [e]

-- end internal

theorem nearSlot_work {x : ℋ (X 4)} (hx : nearSlot x) :
    Ev (x ∈ work 20) := /-impl-/ by
  have : Ladder := IsEar.ready.1
  obtain ⟨C, hC⟩ := wedgesRead.geom
  have ha : (workV 1).has (poleAxis (x 0)) :=
    hC.mono fun hw => (hw.level 1 levOne).subset ((hw.level 1 levOne).pole _)
  exact wedgesRead.toRims.work_near levOne (levN 20) (by norm_num) ha
    (poleBd (focusBd (.all rfl) hx)) (by price only)

-- begin internal

omit [IsEar] in
private theorem sampleBall [Cur] {s : ℝ} {x : X 4} (hx : x ∈ readSamples s) :
    dist (chartInv x) (X.cons s Cyl.focus) ≤ K.val ^ (-z) := by
  conv_lhs => rw [← X.cons_tail (chartInv x), dist_eq_norm, ← X.cons_sub, X.norm_cons, invTime]
  exact max_le (by rw [Real.norm_eq_abs]; price! only [hx.1.1, hx.1.2]) hx.2.2

omit [IsEar] in
private theorem sampleBd {s : ℋ ℝ} {x : ℋ (X 4)}
    (hx : Ev (x ∈ readSamples s)) :
    K.Bd (-z) (chartInv x - X.cons s Cyl.focus) := by
  refine .of_le ?_
  evt [hx]; rw [← dist_eq_norm]; exact sampleBall hx

private theorem near_of_bd {s : ℋ ℝ} {x : ℋ (X 4)}
    (hx : K.Bd (-z) (chartInv x - X.cons s Cyl.focus)) :
    nearSlot x := by
  have : Ladder := IsEar.ready.1
  refine (hx.mono (by price only)).mono_left (.all ?_)
  intro
  simpa only [X.tail_sub, X.tail_cons] using X.norm_tail_le (chartInv x - X.cons s Cyl.focus)

private theorem contRead : Ev (Continuous chart ∧ Continuous chartInv) := by
  simp only [continuous_iff_continuousAt]
  exact Ev.and
    (Ev.forall_iff.mpr fun x => (chart_drift_z x).uc.continuous)
    (Ev.forall_iff.mpr fun x => (chartInv_drift_z x).uc.continuous)

private theorem samplesCompact : Ev (∀ s, IsCompact (readSamples s)) := by
  evt [contRead, mapsRead.right] with hc hr
  obtain ⟨hc, hi⟩ := hc
  intro s
  refine ((isCompact_closedBall (X.cons s Cyl.focus) (K.val ^ (-z))).image hc).of_isClosed_subset ?_
    (fun x hx => ⟨chartInv x, sampleBall hx, hr _⟩)
  let Y : X 4 → X 3 := fun x => X.tail (chartInv x) - Cyl.focus
  have hY : Continuous Y := by unfold Y; fun_prop
  exact (isClosed_Icc.preimage (by fun_prop : Continuous (fun x : X 4 => s - x 0))).inter
    ((isClosed_le (by fun_prop : Continuous (fun x => Y x 0)) continuous_const).inter
      (isClosed_le hY.norm continuous_const))

-- end internal

theorem readSamples_geom :
    Ev (∀ s : ℝ, IsCompact (readSamples s) ∧ readSamples s ⊆ wedge 20) := /-impl-/ by
  refine Ev.forall_iff.mpr fun s => Ev.and ?_ ?_
  · exact samplesCompact.mono fun h => h s
  refine Ev.forall_imp.mpr fun x hx => ?_
  obtain ⟨C, hC⟩ := wedgesRead.geom
  evt [hx, hC, nearSlot_work (near_of_bd (sampleBd hx))] with hx hw hm
  rw [(hw.level _ (levN 20)).wedge_mem]
  refine ⟨((hw.level _ (levN 20)).full _).mp hm, fun hp => hx.2.1.trans ?_⟩
  have h := (hw.play hw.near _ (levN 20)).sturdy.toSound
  apply le_trans (neg_nonpos.mpr (mul_nonneg (by norm_num) (Real.rpow_nonneg K.pos.le _)))
  exact h.hi_nonneg (h.patch_ρ ((Wedge.Drum.rel_θ _ _).trans hp.le)).le

theorem readSamples_near {s : ℋ ℝ} {x : ℋ (X 4)} (hx : Ev (x ∈ readSamples s)) :
    nearSlot x := /-impl-/
  near_of_bd (sampleBd hx)

-- begin internal

private theorem zoneBd {x : ℋ (X 4)} {s : ℋ ℝ}
    (hx : Ev (x ∈ readZone)) (hs : Ev (x 0 = s)) :
    K.Bd (-z) (chartInv x - X.cons s Cyl.focus) := by
  have : Ladder := IsEar.ready.1
  exact focusBd hs ((Scale.Bd.of_le hx).mono (by price only))

-- end internal

theorem readZone_near {x : ℋ (X 4)} (hx : Ev (x ∈ readZone)) : nearSlot x := /-impl-/
  near_of_bd (zoneBd hx (.all rfl))

/-- Sampling is spacetime-local even in Eulerian coordinates. -/
theorem readSamples_dist {x y : ℋ (X 4)}
    (hx : Ev (x ∈ readZone)) (hy : Ev (y ∈ readSamples (x 0))) :
    K.Bd (-z) (y - x) := /-impl-/ by
  simpa only [sub_sub_sub_cancel_right] using
    (poleBd (sampleBd hy)).sub (poleBd (zoneBd hx (Ev.all rfl)))

-- begin internal

omit [Epoch] [IsEar] in
private theorem coneSize : ‖packetCone.v‖ = 1 / 2 := by
  norm_num [packetCone, X.norm_cons]

omit [Epoch] [IsEar] in
private theorem coneValid : packetCone.Valid := by
  unfold BlurWindow.Valid; rw [coneSize]; norm_num [packetCone]

omit [Epoch] [IsEar] in
private theorem coneBlurry : K.Blurry packetCone := by
  refine ⟨.all coneValid, ?_⟩
  change K.Lo _ (1 / 8)
  dominance only

omit [IsEar] in
private theorem coneWidth [Cur] : 0 < K.val ^ (-z) :=
  Real.rpow_pos_of_pos K.pos _

omit [Epoch] [IsEar] in
private theorem coneGeometry {d : ℝ} {x y : X 4} (hd : 0 < d)
    (hx : ‖X.tail x - Cyl.focus‖ ≤ 0.05 * d) (hy : y ∈ packetCone.reads d x) :
    x 0 - y 0 ∈ Icc (0.1 * d) d ∧
      (X.tail y - Cyl.focus) 0 ≤ -(0.1 * d) ∧ ‖X.tail y - Cyl.focus‖ ≤ d := by
  obtain ⟨u, hu, rfl⟩ := hy
  have size : ‖u‖ ≤ 0.625 := (BlurWindow.stencil_norm hu).trans
    (by rw [coneSize]; change _ + 1/8 ≤ _; norm_num)
  have lo (i) (hi : packetCone.v i = -1/2) : u i ≤ -0.1875 := by
    refine (BlurWindow.stencil_below hu ?_).trans ?_ <;> rw [hi] <;> norm_num [packetCone]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, X.tail_add, X.tail_smul]
  rw [add_sub_right_comm]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · price only [lo 0 rfl, hd]
  · price only [(norm_le_pi_norm u 0).trans size, hd]
  · change _ + d * u (0 : Fin 3).succ ≤ _
    price! only [lo (0 : Fin 3).succ rfl, (norm_le_pi_norm _ 0).trans hx, hd]
  · apply (norm_add_le _ _).trans
    rw [norm_smul, Real.norm_of_nonneg hd.le]
    price! only [hx, (X.norm_tail_le u).trans size, hd]

private theorem coneSamples :
    Ev (∀ {x : X 4}, x ∈ readZone →
      MapsTo chart (packetCone.reads (K.val ^ (-z)) (chartInv x)) (readSamples (x 0))) := by
  have : Ladder := IsEar.ready.1
  have h : Ev (K.val ^ (-1.1 * z) ≤ 0.05 * K.val ^ (-z)) := by
    dominance only [show (0 : ℝ) < 0.05 by norm_num]
  evt [h, mapsRead.left] with h hl
  intro x hx y hy
  simp only [readSamples, mem_ofPred_eq, hl _]
  exact coneGeometry coneWidth (le_trans hx h) hy

-- end internal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exact sampling even as a germ. -/
theorem packetRead_congr :
    Ev (∀ {x : X 4}, x ∈ readZone → ∀ {f g : X 4 → E}, EqOn f g (readSamples (x 0)) →
      packetRead f =ᶠ[𝓝 x] packetRead g) := /-impl-/ by
  evt [coneSamples, contRead] with hm hc
  intro x hx f g he
  have he' : EqOn (f ∘ chart) (g ∘ chart) _ := fun _ hy => he (hm hx hy)
  exact (K.blur_eventuallyEq coneValid coneWidth he').comp_tendsto hc.2.continuousAt

theorem packetRead_shift :
    Ev (∀ (i : ℤ) (f : X 4 → E),
      packetRead (ER.shift (mark i) f) = ER.shift (mark i) (packetRead f)) := /-impl-/ by
  evt [mapsRead.periodic_chart, mapsRead.periodic_inv] with hc hi
  intro i f
  have sh {φ : X 4 → X 4} (hp : Cyl.Periodic (φ - id) Δ) (x : X 4) :
      φ (x + X.cons (mark i) 0) = φ x + X.cons (mark i) 0 := by
    simpa only [Pi.sub_apply, id_eq, ← add_assoc, sub_add_cancel] using!
      sub_eq_iff_eq_add.mp (hp.int_mul i x)
  funext x
  simp only [packetRead, ER.shift, Function.comp_apply]
  rw [sh hi, K.blur_translate]
  simp only [Function.comp_def, sh hc, ER.shift]

variable [CompleteSpace E]

theorem packetRead_add :
    Ev (∀ {x : X 4}, x ∈ readZone →
      ∀ {f g : X 4 → E}, ContinuousOn f (readSamples (x 0)) → ContinuousOn g (readSamples (x 0)) →
        packetRead (f + g) =ᶠ[𝓝 x] packetRead f + packetRead g) := /-impl-/ by
  evt [coneSamples, contRead] with hm hc
  intro x hx f g hf hg
  exact (K.blur_add_germ coneValid coneWidth
    (hf.comp hc.1.continuousOn (hm hx))
    (hg.comp hc.1.continuousOn (hm hx))).comp_tendsto hc.2.continuousAt

theorem packetRead_sub :
    Ev (∀ {x : X 4}, x ∈ readZone →
      ∀ {f g : X 4 → E}, ContinuousOn f (readSamples (x 0)) → ContinuousOn g (readSamples (x 0)) →
        packetRead (f - g) =ᶠ[𝓝 x] packetRead f - packetRead g) := /-impl-/ by
  evt [coneSamples, contRead] with hm hc
  intro x hx f g hf hg
  exact (K.blur_sub_germ coneValid coneWidth
    (hf.comp hc.1.continuousOn (hm hx))
    (hg.comp hc.1.continuousOn (hm hx))).comp_tendsto hc.2.continuousAt

theorem packetRead_smul :
    Ev (∀ {x : X 4}, x ∈ readZone →
      ∀ {f : X 4 → E}, ContinuousOn f (readSamples (x 0)) →
        ∀ r : ℝ, packetRead (r • f) =ᶠ[𝓝 x] r • packetRead f) := /-impl-/ by
  evt [coneSamples, contRead] with hm hc
  intro x hx f hf r
  exact (K.blur_smul_germ coneValid coneWidth
    (hf.comp hc.1.continuousOn (hm hx)) r).comp_tendsto hc.2.continuousAt

theorem packetRead_sum {ι : Type} :
    Ev (∀ {x : X 4}, x ∈ readZone →
      ∀ {u : Finset ι} {f : ι → X 4 → E},
        (∀ i ∈ u, ContinuousOn (f i) (readSamples (x 0))) →
        packetRead (∑ i ∈ u, f i) =ᶠ[𝓝 x] ∑ i ∈ u, packetRead (f i)) := /-impl-/ by
  evt [coneSamples, contRead] with hm hc
  intro x hx u f hf
  have h := (K.blur_sum_germ coneValid coneWidth u fun i hi =>
    (hf i hi).comp hc.1.continuousOn (hm hx)).comp_tendsto hc.2.continuousAt
  filter_upwards [h] with y hy
  simpa only [packetRead, Finset.sum_apply, Function.comp_def] using hy

theorem packetRead_cAt (n : ℕ) :
    Ev (∀ {x : X 4}, x ∈ readZone →
      ∀ {f : X 4 → E}, ContinuousOn f (readSamples (x 0)) →
        CAt n (packetRead f) x) := /-impl-/ by
  refine Ev.forall_iff.mpr fun x => ?_
  evt [coneSamples, contRead, (chartInv_drift_z x).uc n le_top] with hm hc hi
  intro hx f hf
  exact ((K.blur_cAt coneValid coneWidth
    (hf.comp hc.1.continuousOn (hm hx))).lower le_top).comp x hi

variable {x : ℋ (X 4)} {A : ℋ ℝ} {f g : ℋ (X 4 → E)}

theorem packetRead_sym (hx : Ev (x ∈ readZone))
    (hc : Ev (ContinuousOn f (readSamples (x 0))))
    (hb : ∀ y : ℋ (X 4), Ev (y ∈ readSamples (x 0)) → K.g.Dom (f y) A) :
    K.g.Sym ⊤ (packetRead f) x (fun _ => K.val ^ z) A := /-impl-/ by
  have h := coneBlurry.blur_sym (Ev.all coneWidth)
    (x := chartInv x) (f := f ∘ chart) (s := A)
    (by
      evt [hx, hc, coneSamples, contRead] with hx hc hm hc'
      exact hc.comp hc'.1.continuousOn (hm hx))
    (fun y hy => hb (chart y) (by evt [hx, hy, coneSamples] with hx hy hm; exact hm hx hy))
  exact h.comp ((chartInv_drift_z x).fits fun _ => by dominance only)

/-- No loss of low-order bounds. -/
theorem packetRead_low {n : ℕ} (hn : n ≤ root / 5) (hx : Ev (x ∈ readZone))
    (hf : ∀ y : ℋ (X 4), Ev (y ∈ readSamples (x 0)) → K.g.Sym n f y 1 A) :
    K.g.Sym n (packetRead f) x 1 A := /-impl-/ by
  have hl : (n : ℕ∞) ≤ (root / 5 : ℕ) := by exact_mod_cast hn
  apply Gauge.Sym.comp _ ((lowRead (mapsRead.speed_inv x)).lower hl).fits_one
  refine coneBlurry.blur_preserve (Ev.all coneWidth) fun y hy => ?_
  apply Gauge.Sym.comp _ ((lowRead (mapsRead.speed_chart y)).lower hl).fits_one
  exact hf _ (by evt [hx, hy, coneSamples] with hx hy hm; exact hm hx hy)

-- begin internal

/-- A reading of g: cap and cheap low-jet accuracy. -/
private def Clear (f g : ℋ (X 4 → E)) (x : ℋ (X 4)) (A : ℋ ℝ) :=
  K.g.Sym ⊤ f x (fun _ => K.val ^ z) A ∧
  K.g.Sym (cfg.N + 5 : ℕ) (f - g) x 1 (A * K.val ^ (-10 : ℝ))

omit [IsEar] [CompleteSpace E] in
private theorem cheap (h : K.g.Sym root f x 1 (1 * K.val ^ (0 : ℝ))) :
    K.g.Sym (root / 5 : ℕ) f x 1 1 := by
  simp only [Real.rpow_zero, one_mul] at h
  exact h.lower (Nat.cast_le.mpr (Nat.div_le_self ..))

private theorem budget : cfg.N + 5 ≤ root / 5 := by
  have : Ladder := IsEar.ready.1
  simp only [cfg]
  price only

private theorem clearBlur {w : ℋ (BlurWindow 4)} (hw : K.Blurry w)
    (hg : ∀ y : ℋ (X 4), Ev (y ∈ w.reach (K.val ^ (-z)) x) →
      K.g.Sym (root / 5 : ℕ) g y 1 A) :
    Clear (K.blur w (K.val ^ (-z)) g) g x A := by
  have h (y : ℋ (X 4)) (hy : Ev (y ∈ w.reads (K.val ^ (-z)) x)) :=
    hg y (hy.mono fun h => BlurWindow.reads_reach h)
  constructor
  · refine (hw.blur_sym (.all coneWidth) ?_ (fun y hy => (h y hy).val)).cost
      (fun _ => by dominance only)
    exact Ev.forall_imp.mpr fun y hy => (h y hy).uc.continuous.mono
      fun hc => hc.continuousWithinAt
  have hd := (hw.blur_error (.all coneWidth) hg).lower (Nat.cast_le.mpr budget)
  have : Ladder := IsEar.ready.1
  refine (hd.cash_out (by dominance only)).mono ?_
  have hn : (0.1 : ℝ) * s + ((cfg.N + 5 : ℕ) : ℝ) ≤ ((root / 5 : ℕ) : ℝ) := by
    simp only [cfg]
    price only
  dominance only [mul_le_mul_of_nonneg_left hn (show 0 ≤ z by price only)]

private theorem clearRead
    (hg : ∀ y : ℋ (X 4), Ev (y ∈ packetCone.reach (K.val ^ (-z)) (chartInv x)) →
      K.g.Sym (root / 5 : ℕ) g (chart y) 1 A) :
    Clear (packetRead g) g x A := by
  obtain ⟨hi, lo⟩ := clearBlur coneBlurry (g := g ∘ chart) (fun y hy =>
    (hg y hy).comp (lowRead (mapsRead.speed_chart y)).fits_one)
  constructor
  · exact hi.comp ((chartInv_drift_z x).fits fun _ => by dominance only)
  · have h := ((lowRead (mapsRead.speed_inv x)).lower (Nat.cast_le.mpr budget)).fits_one
    refine (lo.comp h).congr ?_
    evt [mapsRead.right] with hr
    refine .of_forall fun y => ?_
    simp only [packetRead, Pi.sub_apply, Function.comp_apply, hr _]

-- end internal

/-- If samples extend in the small sampling neighborhood with sufficient
low-order control, reading is indistinguishable up to the moment error. -/
theorem packetRead_cmp {s : ℋ ℝ} (hx : Ev (x ∈ readZone)) (hs : Ev (x 0 = s))
    (he : Ev (EqOn f g (readSamples s)))
    (hg : ∀ y : ℋ (X 4), K.Bd (-z) (chartInv y - X.cons s Cyl.focus) →
      K.g.Sym (root / 5 : ℕ) g y 1 A) :
    K.g.Sym ⊤ (packetRead f) x (fun _ => K.val ^ z) A ∧
      K.g.Sym (cfg.N + 5 : ℕ) (packetRead f - g) x 1 (A * K.val ^ (-10 : ℝ)) := /-impl-/ by
  have hc : Clear (packetRead g) g x A := by
    refine clearRead fun y hy => hg _ ?_
    have h : Ev (‖y - chartInv x‖ ≤ 2 * K.val ^ (-z)) := by
      evt [hy]
      rw [← dist_eq_norm]
      exact coneValid.reach_bound coneWidth.le hy
    have h' : K.Bd (-z) (y - chartInv x) := by dominance only [h]
    exact (h'.add (zoneBd hx hs)).congr (by
      evt [mapsRead.left] with hl
      rw [hl, sub_add_sub_cancel])
  have he' : Ev (packetRead f =ᶠ[𝓝 x] packetRead g) := by
    evt [hx, hs, he, packetRead_congr (E := E)] with hx hs he hc
    exact hc hx (by rwa [hs])
  exact ⟨hc.1.congr he', hc.2.congr (he'.mono fun e => e.sub (.refl _ _))⟩

theorem packetRead_work (hx : Ev (x ∈ readZone))
    (hf : (workV 20).Low root 0 f) :
    K.g.Sym ⊤ (packetRead f) x (fun _ => K.val ^ z) 1 ∧
      K.g.Sym (cfg.N + 5 : ℕ) (packetRead f - f) x 1 (K.val ^ (-10 : ℝ)) := /-impl-/ by
  have h := packetRead_cmp (A := 1) (f := f) (g := f) hx (.all rfl)
    (.all (fun _ => rfl)) (fun y hy => cheap (hf y (nearSlot_work (near_of_bd hy))))
  simpa only [one_mul] using h

/-- Changing reading scheme to Eulerian smoothing after working-domain
extension. On tensors this second term is `Ep.low f`. Compare both
readings of the extension; the difference is small in value (since both
approximate the extension), thus by interpolation small as a z-symbol. -/
theorem packetRead_low_compare (hx : Ev (x ∈ readZone))
    (hf : (workV 20).Low root 0 f) :
    K.g.Sym ⊤
      (packetRead f - K.blur .back (K.val ^ (-z)) ((workH 20).extend f))
      x (fun _ => K.val ^ z) (K.val ^ (-9 : ℝ)) := /-impl-/ by
  have : Ladder := IsEar.ready.1
  let g : ℋ (X 4 → E) := (workH 20).extend f
  have h := wedgesRead.toRims.work_safe (levEv 20)
  have low (y : ℋ (X 4)) : K.g.Sym (root / 5 : ℕ) g y 1 1 :=
    cheap (hf.ck_extend h work_access y trivial)
  let g₂ : ℋ (X 4 → E) := K.blur .back (K.val ^ (-z)) g
  have h₁ (y) : Clear (packetRead g) g y 1 := clearRead fun _ _ => low _
  have h₂ (y) : Clear g₂ g y 1 := clearBlur K.blurry_back fun _ _ => low _
  have d : K.g.Sym ⊤ (packetRead g - g₂) x (fun _ => K.val ^ z) (K.val ^ (-9 : ℝ)) := by
    refine Gauge.renew_box (fun _ => .all (Real.rpow_pos_of_pos K.pos _).ne')
      ⟨9, fun y _ => ((h₁ y).1.sub (h₂ y).1).mono (by dominance only)⟩ fun y _ => ?_
    have b := (h₁ y).2.val.sub (h₂ y).2.val
    simp only [Pi.sub_apply, sub_sub_sub_cancel_right] at b
    exact b.trans (by dominance only)
  refine d.congr ?_
  evt [packetRead_congr (E := E), hx, h.1, readSamples_geom, wedgesRead.ev_subset_work (levEv 20)]
    with hc hx hv hs hw
  exact (hc hx fun _ hy => (hv.extend_eq f (hw ((hs _).2 hy))).symm).sub (.refl _ _)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
