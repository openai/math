module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing.Return
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.JEq
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Inp.FourthEngineJetSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullEq
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPull
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdFillClockAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.SolverFrame
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyRel.WaveEinsteinPolyTools
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvLip
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLocality
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Local equation link at a rope

Between a chamber point reached by a rope and the master coordinates
of that rope, compare the equations *without* taper. Same clock-covector
normalization both sides. The pullback identities are exact through
the boundary since both versions are regular there and their elementary
fields agree after pullback.

* `ratio`: normalize chart equations *always* by the mixed clock for
  such comparisons.
* Exact pullbacks (`Carried`). Used on host and on host + unmasked wave
  (`Visit.base_link`, `Visit.wave_link`); hence unmasked residuals
  (`Visit.pulled_F`, `Visit.pulled_C`).
* `Clear`, `Ticketed`, `Seated`: comparison to station limit, finite
  price, full price. `Postage`: background high enough to pay for the
  nonlinear losses. This allows stability under negligible
  perturbations in all the metrics we use.
* `TrialOK.small_C`: even at terminal taper the tension is still
  reproduced to small error here, by avoiding crude Taylor losses.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped Dominance Price
open ER Ribbon Set Filter Topology Cyl
variable [Epoch]

/-- Exact chart link for mixed-clock-normalized operators.
We take the test field in the covector equation to be the literal pullback. -/
structure Carried [Cur] (s : Side) (g : TenF) (φ : VecF) (B : Ambient)
    (g₀ : TenF) (y z : X 4) : Prop where
  F : ratio s g y • (stationX s).F g y = inFrame (jac φ y) (B.F g₀ z)
  C : (stationX s).C g y = (jac φ y).tp.mv (B.frozen.C g₀ z)
  Q (v : VecF) (hv : CAt 2 v z) :
    ratio s g y • (stationX s).cF g (pullCov φ v) y =
      (jac φ y).tp.mv (B.Q g₀ v z)

section Exact
variable [Cur]

private theorem carry_eq {s : Side} {g g₀ : TenF} {φ : VecF} {y z : X 4} {B : Ambient}
    (hz : φ y = z)
    (hp : CAt 3 φ y) (hj : (jac φ y).det ≠ 0)
    (hg : CAt 2 g₀ z) (ha : CAt 1 B.a z)
    (e : JEq y 2 g (pullTen φ g₀))
    (ea : JEq y 1 (stationX s).a (pullAux φ B.a))
    (m : pullCov φ B.clock y = mix s y)
    (d : (tensor g y).det ≠ 0) (d' : byWall g y ≠ 0) :
    Carried s g φ B g₀ y z := by
  subst z
  let S := pullFrozen φ B.frozen
  let G := pullTen φ g₀
  have zf : (stationX s).f y = S.f y := congrFun (pullTen_zero φ).symm y
  have i : (stationX s).input g y = S.input G y :=
    Frozen.input_eq_of_jets e.jets (Frozen.data_eq_of_jets ea.jets rfl zf)
  have hd : (tensor g₀ (φ y)).det ≠ 0 := by
    have k : tensor g y = tensor (pullTen φ g₀) y := congrArg unpack e.value
    rw [k, tensor_pullTen, Mat.det_pull] at d
    exact (mul_ne_zero_iff.mp d).1
  have ef : (stationX s).reduce g y =
      pullTen φ (B.frozen.reduce g₀) y :=
    (by unfold Frozen.reduce; rw [i] :
      _ = S.reduce G y).trans (reduce_pull hp hj hg hd ha)
  have mixN : byMix s g y = B.normFactor g₀ (φ y) := by
    rw [byMix, e.value, pullTen_eq, ← m]
    exact inv_bil_pull hj _ _ _
  have ratioN : ratio s g y * normalizer (g y) = (B.normFactor g₀ (φ y))⁻¹ := by
    change byWall g y / byMix s g y * (byWall g y)⁻¹ = _
    rw [mixN, div_eq_inv_mul, mul_assoc, mul_inv_cancel₀ d', mul_one]
  constructor
  · rw [Frozen.F_eq_reduce, ef, smul_smul, ratioN]
    exact ((inFrame_linear _).map_smul _ (B.frozen.reduce g₀ (φ y))).symm
  · have ec : (stationX s).C g y = S.C G y := (congrArg Inp.localC i :)
    exact ec.trans (C_pull (hp.lower (by decide)) hj (hg.lower (by decide)) hd _)
  · intro v hv
    have k : (stationX s).cReduce g (pullCov φ v) y = S.cReduce G (pullCov φ v) y := by
      unfold Frozen.cReduce
      rw [i]
    have q : B.Q g₀ v (φ y) =
        (B.normFactor g₀ (φ y))⁻¹ • B.frozen.cReduce g₀ v (φ y) := by
      simp only [Ambient.Q, Frozen.cReduce, Inp.cF, one_smul]
      rfl
    rw [Frozen.cF_eq_reduce, k, smul_smul, ratioN, q, Mat.mv_smul]
    exact congrArg (_ • ·) (cReduce_pull hp hj hg hd ha hv)

omit [Epoch] [Cur] in
lemma jets_on_cyl {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : X 4 → F} {y : X 4} {k : ℕ∞}
    (hy : y ∈ tube 1) (hf : CAt k f y) (hg : CAt k g y)
    (he : ∀ᶠ z in 𝓝 y, z ∈ tube 1 → f z = g z) :
    JEq y k f g := by
  apply JEq.of_closure hf hg
  rw [mem_closure_iff_frequently]
  have h := mem_closure_iff_frequently.mp (tube_thick zero_lt_one hy)
  exact (h.and_eventually (eventually_eventually_nhds.mpr he)).mono fun z ⟨hz, e⟩ =>
    mem_interior_iff_mem_nhds.mpr (Eventually.mp (mem_interior_iff_mem_nhds.mp hz) e)

lemma focus_reg {s : Side} {y : X 4} (m : maps s y) (l : Kit.Lens) :
    CAt ⊤ (focusAt s l) y :=
  (master_reg m).sub contDiffAt_const

lemma focus_det {s : Side} {y : X 4} (m : maps s y) (l : Kit.Lens) :
    (jac (focusAt s l) y).det ≠ 0 := by
  rw [focus_jac]
  cases s
  · simp [toMaster, jac_id]
  · exact cross_det m

lemma focus_hes (s : Side) (l : Kit.Lens) :
    hes4 (focusAt s l) = hes4 (toMaster s) := by
  funext z i j
  rw [hes4, focus_pd]
  rfl

/-- Match fields in centered master. -/
lemma recenter (s : Side) (y : X 4) (l : Kit.Lens) (L : Loom)
    (B : Ambient) (e : B = (L.center (xAlbum l).center).ambient) (m : maps s y) :
    pullTen (focusAt s l) B.G y = pullTen (toMaster s) L.G y ∧
    pullAux (focusAt s l) B.a y = pullAux (toMaster s) L.a y ∧
    pullCov (focusAt s l) B.clock y = mix s y := by
  have os : focusAt s l y + X.cons (xAlbum l).center 0 = toMaster s y :=
    sub_add_cancel _ _
  subst B
  refine ⟨?_, ?_, ?_⟩
  · rw [pullTen_eq, pullTen_eq, focus_jac]
    simp only [Loom.center, Loom.ambient, os]
  · unfold pullAux pullCov pullConn pullVec
    simp only [focus_jac, focus_hes,
      Function.comp_apply, Loom.ambient, Loom.center, os]
  · rw [pullCov, focus_jac]
    change (jac (toMaster s) y).tp.mv (mix .inner (focusAt s l y)) = _
    rw [← mix_periodic .inner (xAlbum l).center (focusAt s l y), os]
    cases s
    · simp only [toMaster, jac_id, Mat.tp_one, Mat.one_mv, id_eq]
    · exact mix_cross .outer m

end Exact

/-! ## Use on site -/

variable {T : ℋ ℝ} {w : Trial} {l : ℋ Kit.Lens} {x y : ℋ (X 4)} {s : Side}

attribute [local instance] Bed.bounds

section
omit [Epoch] in
private lemma uncross {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℋ (X 4 → F)} {y : ℋ (X 4)}
    (h : UCAt ⊤ (fun z => f z.2) ((0 : X 0), y)) :
    UCAt ⊤ f y :=
  h.comp (f := fun z => (0, z)) (x := y) (fun _ _ => Ev.all
    (contDiffAt_const.prodMk contDiffAt_id))

lemma aux_sym [Bed] (cy : Ev (y ∈ tube 1)) (s : Side) :
    H.Sym 0 0 (stationX s).a y := by
  simp only [Scale.Sym, Real.rpow_zero]
  exact (StationBounds.aux s _ cy).of_ordinary

variable [WallDay]

lemma Site.base_g (r : Site T w l x) : UCAt ⊤ (cabin w l).G (pin w l x) :=
  uncross (r.geo.metric.smooth x r.inside)

lemma Site.base_a (r : Site T w l x) : UCAt ⊤ (cabin w l).a (pin w l x) :=
  uncross (r.geo.coeff.smooth x r.inside)

namespace Visit
variable (v : Visit T w s l x y) (hy : Docked y s)
include v hy

lemma aligned :
    Ev (∀ᶠ z in 𝓝 y, z ∈ tube 1 →
      w.g s z = pullTen (focusAt s l) (cabin w l).G z ∧
      (stationX s).a z = pullAux (focusAt s l) (cabin w l).a z ∧
      pullCov (focusAt s l) (cabin w l).clock z = mix s z) := by
  evt [v.toTrialOK.run.link s, hy.locality, v.maps, v.base] with g h m b
  filter_upwards [h, maps_nhds m] with z hz mz
  intro c
  obtain ⟨g₁, g₂⟩ := g z (hz.2 c) mz
  obtain ⟨g₃, g₄, g₅⟩ := recenter s z l _ _ b mz
  exact ⟨g₁.trans g₃.symm, g₂.trans g₄.symm, g₅⟩

lemma carried {g g₀ : ℋ TenF}
    (e : Ev (∀ᶠ z in 𝓝 y, z ∈ tube 1 → g z = pullTen (focusAt s l) g₀ z))
    (hg : UCAt ⊤ g y) (h₀ : UCAt ⊤ g₀ (pin w l x))
    (d : Ev ((tensor g y).det ≠ 0 ∧ byWall g y ≠ 0)) :
    Ev (Carried s g (focusAt s l) (cabin w l) g₀ y (pin w l x)) := by
  evt [v.focus, v.maps, v.cyl, v.aligned hy, e, hg 2 le_top, h₀ 2 le_top,
    v.base_a 1 le_top, (aux_sym v.cyl s).uc 1 le_top, d]
    with place m cy al e hg h₀ ha ac d
  have hp : CAt 3 (focusAt s l) y := (focus_reg m l).lower le_top
  have hj := focus_det m l
  apply carry_eq place hp hj h₀ ha _ _ (al.self_of_nhds cy).2.2 d.1 d.2
  · refine jets_on_cyl cy hg (cAt_pullTen hp ?_) e
    rwa [place]
  · refine jets_on_cyl cy ac (cAt_pullAux hp hj ?_)
      (al.mono fun _ h hz => (h hz).2.1)
    rwa [place]

end Visit
end

/-! ## Safety and ratios

Raw trials, metric with and without taper, final emission and final host
use the same limiting metric.
-/

structure Clear (y : ℋ (X 4)) (s : Side) (g : ℋ TenF) : Prop where
  cyl : Ev (y ∈ tube 1)
  cv : Cv (g y - station.g s y) 0

structure Level (p : Ten ℝ × X 4) : Prop where
  temporal : Temporal (unpack p.1)
  live : IsTime (unpack p.1) dtCov p.2

private def up (p : Ten ℝ × X 4) : Mat 4 := unpack (invTen p.1)
private def wallN (p : Ten ℝ × X 4) : ℝ := up p 0 0
private def both (p : Ten ℝ × X 4) : ℝ := (up p).bil p.2 p.2

namespace Level
variable {p : Ten ℝ × X 4} (h : Level p)
include h
omit [Epoch]

private lemma det : Mat.det (unpack p.1) ≠ 0 := h.temporal.lorentz.det

private lemma up_reg : CAt ⊤ up p := by
  unfold up
  simp only [invTen_unpack]
  exact ((Mat.smoothAt_inv h.det).comp p (CAt.unpack contDiffAt_fst))

private lemma wallN_reg : CAt ⊤ wallN p :=
  contDiffAt_pi.mp (contDiffAt_pi.mp h.up_reg 0) 0

private lemma both_reg : CAt ⊤ both p :=
  h.up_reg.bil contDiffAt_snd contDiffAt_snd

private lemma wallN_ne : wallN p ≠ 0 := by
  rw [wallN, up, invTen_unpack]
  exact h.temporal.inv_zero_neg.ne

private lemma both_ne : both p ≠ 0 := by
  rw [both, up, invTen_unpack]
  exact (h.temporal.oriented h.live).neg.ne

private lemma ratio_reg : CAt ⊤ (fun q => wallN q / both q) p :=
  h.wallN_reg.div h.both_reg h.both_ne

private lemma inv_reg : CAt ⊤ (fun q => (wallN q / both q)⁻¹) p :=
  h.ratio_reg.inv (div_ne_zero h.wallN_ne h.both_ne)

end Level

variable {g g' : ℋ TenF} {a r : ℝ}

namespace Clear

lemma via (hy : Ev (y ∈ tube 1))
    (h : H.Bd a (g y - station.g s y)) (ha : a < 0) : Clear y s g :=
  ⟨hy, h.cv_of_neg ha⟩

lemma change (h : Clear y s g) (d : H.Bd a (g' y - g y)) (ha : a < 0) :
    Clear y s g' := by
  refine ⟨h.cyl, ?_⟩
  simpa only [add_zero, sub_add_sub_cancel] using! (d.cv_of_neg ha).add h.cv

lemma both_cv (h : Clear y s g) (h' : Clear y s g') :
    Cv (g y - g' y) 0 := by
  simpa only [sub_zero, sub_sub_sub_cancel_right] using! h.cv.sub h'.cv

variable [Bed] (h : Clear y s g)
include h

lemma limit : ∃ p, Level p ∧ Cv (g y, mix s y) p := by
  obtain ⟨z, hz, _, hv, he⟩ := stat_limit h.cyl s
  have hg : Cv (g y) (flatStation.g s z) := by
    simpa only [sub_add_cancel, zero_add] using! h.cv.add hv
  exact ⟨(_, _), ⟨flat_temporal s hz, StationBounds.flat_good.mix_isTime s hz⟩,
    hg.prodMk_nhds he⟩

lemma temp : ∃ m, Temporal (unpack m) ∧ Cv (g y) m := by
  obtain ⟨_, t, v⟩ := h.limit
  exact ⟨_, t.temporal, v.post continuous_fst.continuousAt⟩

lemma denoms :
    Ev ((tensor g y).det ≠ 0 ∧ byWall g y ≠ 0) := by
  obtain ⟨p, t, v⟩ := h.limit
  have m : CAt ⊤ (fun q : Ten ℝ × X 4 => Mat.det (unpack q.1)) p :=
    (CAt.unpack contDiffAt_fst).det
  exact ((v.post m.continuousAt).ev (eventually_ne_nhds t.det)).and
    ((v.post t.wallN_reg.continuousAt).ev (eventually_ne_nhds t.wallN_ne))

lemma ratio_ne : Ev (ratio s g y ≠ 0) := by
  obtain ⟨_, t, v⟩ := h.limit
  exact ((v.post t.ratio_reg.continuousAt).ev
    (eventually_ne_nhds (div_ne_zero t.wallN_ne t.both_ne)) :)

end Clear

section
variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma smooth_first {x z : ℋ E} {u : ℋ F} {p : E × F} {f : E × F → G}
    (reg : CAt ⊤ f p) (hx : Cv (x, u) p) (hd : Cv (z - x) 0) :
    H.g.Dom (f (x, u) - f (z, u)) ‖x - z‖ := by
  have hz : Cv (z, u) p := by
    have hz : Cv z p.1 := by
      simpa only [sub_add_cancel, zero_add] using!
        hd.add (hx.post continuous_fst.continuousAt)
    exact hz.prodMk_nhds (hx.post continuous_snd.continuousAt)
  apply Gauge.Dom.of_ordinary
  simpa using! dom_post_cv (reg.lower le_top) hx hz

end

namespace Clear
variable [Bed] (h : Clear y s g)
include h

lemma ratio_change (k : Clear y s g') :
    H.g.Dom (ratio s g y - ratio s g' y) ‖g y - g' y‖ := by
  obtain ⟨_, t, v⟩ := h.limit
  exact (smooth_first t.ratio_reg v (k.both_cv h) :)

lemma inv_change (k : Clear y s g') :
    H.g.Dom ((ratio s g y)⁻¹ - (ratio s g' y)⁻¹) ‖g y - g' y‖ := by
  obtain ⟨_, t, v⟩ := h.limit
  exact (smooth_first t.inv_reg v (k.both_cv h) :)

lemma both_blot (hg : H.Sym r 0 g y) (hr : 0 ≤ r) :
    H.Sym r 0 (ratio s g) y ∧ H.Sym r 0 (ratio s g)⁻¹ y := by
  obtain ⟨_, t, v⟩ := h.limit
  simp only [Scale.Sym, Real.rpow_zero] at hg ⊢
  have m : H.g.Sym ⊤ (mix s) y (fun _ => H.val ^ r) 1 :=
    (mix_ord s y h.cyl).of_ordinary.cost (fun _ => by
      change H.g.Dom (1 : ℋ ℝ) _
      dominance only [hr])
  have d := (hg.prodMk m).drift
  exact ⟨d.along_cv t.ratio_reg v, d.along_cv t.inv_reg v⟩

end Clear

/-- Version of `H.Sym` through prescribed order. -/
abbrev Trace {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (n : ℕ∞) (r a : ℝ) (f : ℋ (X 4 → F)) (y : ℋ (X 4)) : Prop :=
  H.g.Sym n f y (fun _ => H.val ^ r) (H.val ^ a)

/-- Clear and controlled through enough orders for an equation price. -/
structure Ticketed (n : ℕ∞) (y : ℋ (X 4)) (s : Side) (r : ℝ) (g : ℋ TenF) : Prop
    extends Clear y s g where
  pay : Trace (n+2) r 0 g y
  nn : 0 ≤ r

/-- Same at all orders. -/
abbrev Seated := Ticketed ⊤

namespace Seated
variable (h : Seated y s r g)
include h

lemma blot : H.Sym r 0 g y := h.pay

lemma widen {b : ℝ} (le : r ≤ b) : Seated y s b g :=
  ⟨h.toClear, h.blot.kcost le, h.nn.trans le⟩

lemma add {z : ℋ TenF} (hz : H.Sym r a z y) (ha : a < 0) :
    Seated y s r (g + z) := by
  refine ⟨h.change ?_ ha, h.blot.add (hz.kmono ha.le), h.nn⟩
  simpa only [Pi.add_apply, add_sub_cancel_left] using! hz.kval

variable [Bed]

lemma ratio_blot : H.Sym r 0 (ratio s g) y := (h.both_blot h.blot h.nn).1

lemma inv_blot : H.Sym r 0 (ratio s g)⁻¹ y := (h.both_blot h.blot h.nn).2

end Seated

section
variable [WallDay] [Ladder]

namespace TrialOK
variable (h : TrialOK T w)
include h

lemma raw_seat (s : Side) (hy : Ev (y ∈ tube 1)) : Seated y s w.slope (w.g s) :=
  ⟨.via hy (h.near_val s _ hy) (by norm_num),
   (h.all_band s).all_sym h.slope_pos.le y, h.slope_pos.le⟩

lemma emit_seat (s : Side) (hy : Ev (y ∈ tube 1)) : Seated y s 5 (emit w s) :=
  ⟨(h.raw_seat s hy).change ((h.emit_close s).bd.of_val _ hy) (by norm_num),
   (h.emit_ok.band s).all_sym (by norm_num) y, by norm_num⟩

lemma finish_seat (s : Side) (hy : Ev (y ∈ tube 1)) : Seated y s w.slope (mellow w s) :=
  ⟨(h.raw_seat s hy).change ((h.finish.change s 0 (-1)).bd.of_val _ hy) (by norm_num),
   (h.finish.band s).all_sym h.slope_pos.le y, h.slope_pos.le⟩

lemma taper_seat (hy : Ev (y ∈ quay s)) : Seated y s 5 (w.g s + song w s) :=
  ((h.raw_seat s (hy.mono fun h => quay_tube s h)).widen (by price only [h.slope_cap])).add
    ((h.uniform hy).1.kcost (by norm_num)) (by norm_num)

end TrialOK

namespace Visit
variable (v : Visit T w s l x y)
include v

lemma hymn_blot : H.Sym 2 (-0.798) (hymn w s l) y :=
  by simpa only [zero_sub] using v.hymn_duo.blot

lemma wave_seat : Seated y s 5 (w.g s + hymn w s l) :=
  ((v.raw_seat s v.cyl).widen (by price only [v.slope_cap])).add
    (v.hymn_blot.kcost (by norm_num)) (by norm_num)

variable (hy : Docked y s)
include hy

lemma base_link :
    Ev (Carried s (w.g s) (focusAt s l) (cabin w l)
      (cabin w l).G y (pin w l x)) := by
  have a := v.raw_seat s v.cyl
  apply v.carried hy _ a.blot.uc v.base_g a.denoms
  evt [v.aligned hy] with e
  exact e.mono fun _ k h => (k h).1

lemma wave_link :
    Ev (Carried s (w.g s + hymn w s l) (focusAt s l) (cabin w l)
      ((cabin w l).G + rootWave w l) y (pin w l x)) := by
  apply v.carried hy _ v.wave_seat.blot.uc
    (v.base_g.add (v.wave_blot (.inl rfl)).uc) v.wave_seat.denoms
  evt [v.aligned hy] with e
  filter_upwards [e] with z h
  intro c
  change _ = pullTen (focusAt s l) ((cabin w l).G + rootWave w l) z
  rw [Pi.add_apply, (h c).1, pullTen_add]
  rfl

end Visit
end

/-! ## Prices through the nonlinearities

Taylor-cost estimates for fixed rational expressions. A single small fixed
stage more than covers the loss degree. We want both infinite-order
bounds (later used with interpolation at the chamber edges) and the
same estimates from finite regularity, for the cuff.
-/

/-- Taylor loss budgeted. -/
def Charged {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Inp ℝ → F) : Prop :=
  ∃ N : ℕ, (N : ℝ) < Epoch.big 0 ∧ Inp.TaylorCost (X 4) f N

@[price_unfold] def due (r : ℝ) : ℝ :=
  (2 * r) * (1 + Epoch.big 0)

class Postage : Prop where
  freq : Charged Inp.localF
  bend : Charged Inp.localC
  coeff : Charged Inp.cCoeff

omit [Epoch] in
lemma charged {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : Inp ℝ → F} (hf : Inp.VReg f) : Usually (Charged f) := by
  obtain ⟨N, h⟩ := hf.taylor (X 4)
  exact (Early.const 0 (N:ℝ)).lt_big.mono fun ht => ⟨N, ht, h⟩

omit [Epoch] in
theorem postage : Usually Postage :=
  (((charged Inp.vreg_localF).and (charged Inp.vreg_localC)).and
    (charged Inp.vreg_cCoeff)).mono fun h => ⟨h.1.1, h.1.2, h.2⟩

variable {n : ℕ∞}

lemma Seated.ticket (h : Seated y s r g) : Ticketed n y s r g :=
  ⟨h.toClear, h.blot.lower le_top, h.nn⟩

lemma data_blot [Bed] (s : Side) (hy : Ev (y ∈ tube 1)) :
    H.Sym 0 0 (stationX s).data y :=
  Frozen.data_sym4 (s := stationX s) (aux_sym hy s)
    ((grad_sym (aux_sym hy s)).kmono (add_zero _).le) .zero .zero

lemma parcel {B : ℋ Frozen} (hr : 0 ≤ r) (hg : Trace (n+2) r a g y)
    (hb : Trace n r (a+2*r) B.data y) :
    Trace n r (a+2*r) (B.input g) y := by
  apply Frozen.input_sym4 _ _ _ hb
  · exact (hg.lower le_self_add).mono (by dominance only [hr])
  · apply Gauge.Sym.pi
    intro i
    exact (hg.pd i (show n+1 ≤ n+2 by gcongr; norm_num)).mono
      (by dominance only [hr])
  · apply Gauge.Sym.pi
    intro i
    apply Gauge.Sym.pi
    intro j
    exact ((hg.pd j (show n+1+1 ≤ n+2 by rw [add_assoc]; exact le_rfl)).pd i le_rfl).mono
      (by dominance only)

namespace Ticketed
variable (h : Ticketed n y s r g)
include h

lemma packet [Bed] :
    Inp.JetSym H.g n ((stationX s).input g) y (fun _ => H.val ^ r)
      (H.val ^ (2*r)) := by
  refine ⟨by dominance only [h.nn], ?_, ?_, ?_⟩
  · rw [← zero_add (2*r)]
    exact parcel h.nn h.pay
      ((relax (data_blot s h.cyl) h.nn (by linarith only [h.nn])).lower le_top)
  · simpa only [Real.rpow_zero] using! h.pay.lower (show n ≤ _ from le_self_add)
  · obtain ⟨m, ht, hc⟩ := h.temp
    exact ⟨m, hc, ht⟩

lemma packet_change (hd : Trace (n+2) r a (g' - g) y) :
    Trace n r (a+2*r) ((stationX s).input g' - (stationX s).input g) y := by
  have t : Trace n r (a+2*r) ((0 : Frozen).input (g' - g)) y :=
    parcel h.nn hd (by rw [Frozen.data_zero]; exact .zero)
  apply t.congr
  have q : (↑(2:ℕ) : ℕ∞) ≤ n + 2 := le_add_self
  evt [h.pay.uc 2 q, hd.uc 2 q] with g₁ d₁
  filter_upwards [g₁.eventually (by decide), d₁.eventually (by decide)] with z hz dz
  have e := (stationX s).input_add hz dz
  rw [add_sub_cancel] at e
  rw [Pi.sub_apply, e, add_sub_cancel_left]

section
variable [Bed] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : Inp ℝ → F} (p : Charged f)
include p

lemma send : Trace n r (due r) (f ∘ (stationX s).input g) y := by
  obtain ⟨N, hN, c⟩ := p
  apply (c.single h.packet).mono
  have q := mul_le_mul_of_nonneg_left hN.le (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h.nn)
  unfold due
  dominance only [q, h.nn]

lemma send_change (h' : Ticketed n y s r g') (hd : Trace (n+2) r a (g'-g) y) :
    Trace n r (a + due r) (f ∘ (stationX s).input g' - f ∘ (stationX s).input g) y := by
  obtain ⟨N, hN, c⟩ := p
  apply (c.diff h.packet h'.packet (h'.both_cv h.toClear) (h.packet_change hd)).mono
  have q := mul_le_mul_of_nonneg_left hN.le (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h.nn)
  unfold due
  dominance only [q]

end

lemma residual_change [Bed] [Postage]
    (h' : Ticketed n y s r g') (hd : Trace (n+2) r a (g' - g) y) :
    Trace n r (a + due r) ((stationX s).F g' - (stationX s).F g) y ∧
    Trace n r (a + due r) ((stationX s).C g' - (stationX s).C g) y :=
  ⟨h.send_change Postage.freq h' hd, h.send_change Postage.bend h' hd⟩

end Ticketed

section
variable [Bed] [Postage]

namespace Seated
variable (h : Seated y s r g)
include h

lemma force : H.Sym r (due r) ((stationX s).F g) y :=
  h.send Postage.freq

lemma strain : H.Sym r (due r) ((stationX s).C g) y :=
  h.send Postage.bend

end Seated

end

/-- Mixed-normalization residual. -/
def strainF [Cur] (s : Side) (g : TenF) : TenF :=
  fun y => ratio s g y • (stationX s).F g y

namespace Seated
variable [Bed] (h : Seated y s r g) (h' : Seated y s r g')
  (hd : ∀ c, H.Sym r c (g' - g) y) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
include h h' hd

lemma change_output {f : Inp ℝ → F} (p : Charged f) :
    H.Negl (f ((stationX s).input g' y) - f ((stationX s).input g y)) := by
  intro c
  simpa only [sub_add_cancel] using! Gauge.Sym.kval (h.send_change p h' (hd (c - due r)))

lemma change_mixed {u v : ℋ F} (hu : H.Bd a u) (d : H.Negl (v-u)) :
    H.Negl (ratio s g' y • v - ratio s g y • u) := by
  have q : H.Negl (g' y - g y) := fun c => (hd c).kval
  have j : H.Negl (ratio s g' y • (v-u) + (ratio s g' y - ratio s g y) • u) := by
    dominance only [q, d, hu, h'.ratio_change h.toClear, h'.ratio_blot.kval]
  simpa only [smul_sub, sub_smul, sub_add_sub_cancel] using! j

variable [Postage]

lemma change_strain : H.Negl ((stationX s).C g' y - (stationX s).C g y) :=
  (h.change_output h' hd Postage.bend :)

lemma change_F : H.Negl (strainF s g' y - strainF s g y) :=
  h.change_mixed h' hd h.force.kval (h.change_output h' hd Postage.freq :)

end Seated

/-! ## Unmasked equations -/

section
variable [WallDay] [Ladder]

namespace Visit
variable (v : Visit T w s l x y)
include v

variable (hy : Docked y s)
include hy

lemma pulled_F : H.Negl
    (strainF s (w.g s + hymn w s l) y - strainF s (w.g s) y -
      pullTen (focusAt s l) (rootNoise w l) y) := by
  intro c
  apply (frame_bd v.slide_focus.jac.kval (v.residual c)).congr
  evt [v.base_link hy, v.wave_link hy, v.focus] with b g e
  rw [strainF, strainF, g.F, b.F, pullTen, e,
    (inFrame_linear _).map_sub, (inFrame_linear _).map_sub]
  rfl

lemma pulled_C : H.Bd (-0.72)
    ((stationX s).C (w.g s + hymn w s l) y - (stationX s).C (w.g s) y) := by
  apply (v.slide_focus.jac.kval.tp.mv₀ v.tension).congr
  evt [v.base_link hy, v.wave_link hy] with b g
  rw [g.C, b.C, Mat.mv_sub]

end Visit

namespace TrialOK
variable (h : TrialOK T w) (hy : Docked y s) (ho : ¬ Active T w s y)
include h hy ho

lemma off_emit (c : ℝ) : H.Sym 5 c (emit w s - w.g s) y := by
  have k := h.skin hy 5 c
  simp only [← sub_sub] at k
  exact k.along_add ((h.remote hy.quay ho c).1.kcost (by norm_num))

omit hy ho in
lemma raw_five (s : Side) (cy : Ev (y ∈ tube 1)) : Seated y s 5 (w.g s) :=
  (h.raw_seat s cy).widen (by price only [h.slope_cap])

lemma off_C [Postage] :
    H.Negl ((stationX s).C (emit w s) y - (stationX s).C (w.g s) y) :=
  (h.raw_five s hy.cyl).change_strain (h.emit_seat s hy.cyl)
    (h.off_emit hy ho)

end TrialOK
end

/-! ## Terminal taper

Tension is small even *through* this taper (where no metric residual
claim is required). Freeze its metric slot to the host: by the sharp
gradient price we can afford this. Remaining errors include the benign
one from differentiating the taper.
-/

section
open scoped ER.PolyRel.Tactic
omit [Epoch]

private abbrev Sector := Four (Ten ℝ) × Aux ℝ

private lemma extend_linear (m u : Ten ℝ) :
    IsLinearMap ℝ (fun x : Sector => Raw.C m u x.1 x.2) := by polylinear

private def lin (m : Ten ℝ) : Sector →ₗ[ℝ] X 4 :=
  (extend_linear m (invTen m)).mk'

private lemma lin_reg {m : Ten ℝ} (h : Temporal (unpack m)) :
    CAt ⊤ (fun p : Ten ℝ × Sector => lin p.1 p.2) (m, 0) := by
  change CAt ⊤ (fun z : Ten ℝ × Sector =>
    Raw.C z.1 (invTen z.1) z.2.1 z.2.2) _
  polysmooth
  exact (invTen_cAt h.lorentz.det).chain contDiffAt_fst

end

private def slots [Cur] (s : Side) (g : TenF) (y : X 4) : Sector :=
  (grad4 g y, (stationX s).a y)

section
variable [Bed]

/-- Perturbation fee by smoothness, rescaling first-order slots. -/
private lemma lin_fee {m : ℋ (Ten ℝ)} {z z' : ℋ Sector}
    (h : Clear y s g) (hz : H.Bd 0.763 z)
    (dm : H.Bd (-0.798) (m - g y)) (dz : H.Bd (-0.034) (z' - z)) :
    H.Bd (-0.034) (lin m z' - lin (g y) z) := by
  let k : ℋ ℝ := H.val ^ (-0.764:ℝ)
  have km : H.Mag (-0.764) k := by unfold k; dominance only
  have d : H.Bd (-0.798) ((m, k • z') - (g y, k • z)) :=
    (dm.prodMk ((km.bd.smul dz).mono (by price only))).congr (.all (by intro; rw [smul_sub]; rfl))
  obtain ⟨p, ht, hc⟩ := h.temp
  have v : Cv (g y, k • z) (p, 0) :=
    hc.prodMk_nhds ((km.bd.smul hz).cv_of_neg (by price only))
  have r := d.post_cv ((lin_reg ht).lower le_top) (Cv.perturb_bd v d (by price only)) v
  simp only [map_smul, ← smul_sub] at r
  dominance only [r, km]

/-- Estimate the change in tension by freezing to the host metric
and using a model of the change in the gradient. -/
private lemma lin_error {v : ℋ TenF} {p : ℋ (Four (Ten ℝ))}
    (hg : Seated y s r g) (hr : r ≤ 0.763) (hv : H.Sym 2 (-0.798) v y)
    (hp : H.Bd 0.763 p) (d : H.Bd (-0.034) (grad4 v y - p)) :
    H.Bd (-0.034)
      ((stationX s).C (g+v) y - (stationX s).C g y - lin (g y) (p, 0)) := by
  have b : H.Bd 0.763 (slots s g y) :=
    ((grad_sym hg.blot).kval.mono (by price only [hr])).prodMk
      ((aux_sym hg.cyl s).kval.mono (by norm_num))
  have f : H.Bd (-0.798) ((g+v) y - g y) :=
    hv.kval.congr (.all (add_sub_cancel_left _ _).symm)
  have e : H.Bd (-0.034) (slots s (g+v) y - (slots s g y + (p, 0))) := by
    apply (d.prodMk (show H.Bd _ (0 : ℋ (Aux ℝ)) from .zero)).congr
    evt [hg.blot.uc 1 le_top, hv.uc 1 le_top] with hg hv
    rw [slots, slots, grad4_add hg hv, Prod.mk_add_mk, add_zero, Prod.mk_sub_mk,
      add_sub_add_left_eq_sub, sub_self]
  apply (lin_fee hg.toClear (b.add (hp.prodMk .zero)) f e).congr
  evt []
  rw [map_add, sub_add_eq_sub_sub]
  rfl

end

namespace Visit
variable [WallDay] [Ladder] (v : Visit T w s l x y)
include v

private lemma curtain_grad :
    H.Bd (-0.034) (grad4 (song w s) y - veil w s l y • grad4 (hymn w s l) y) := by
  apply Scale.Bd.pi
  intro i
  have p : H.Bd (0+w.slope) (pd i (veil w s l) y) :=
    (v.veil_blot.kpd i).kval
  apply ((p.smul v.hymn_blot.kval).mono (by price only [v.slope_cap])).congr
  evt [v.song_germ, v.veil_blot.uc 1 le_top, v.hymn_blot.uc 1 le_top] with e h k
  change _ = pd i (song w s) y - veil w s l y • pd i (hymn w s l) y
  rw [pd_congr i e, pd_smul i h.diff1 k.diff1, add_sub_cancel_right]

lemma taper_C (hy : Docked y s) : H.Bd (-0.034)
    ((stationX s).C (w.g s + song w s) y - (stationX s).C (w.g s) y) := by
  have c := v.raw_seat s v.cyl
  have r : w.slope ≤ 0.763 := by price only [v.slope_cap]
  have p : H.Bd 0.763 (grad4 (hymn w s l) y) :=
    v.hymn_duo.grad_val.mono (by norm_num)
  have b : H.Bd (-0.034) (lin (w.g s y) (grad4 (hymn w s l) y, 0)) :=
    (((v.pulled_C hy).mono (by norm_num)).sub
      (lin_error c r v.hymn_blot p (by simp only [sub_self]; exact .zero))).congr
      (.all (sub_sub_cancel _ _))
  have e := v.veil_blot.kval
  have d := lin_error c r (v.uniform hy.quay).1
    ((e.smul p).mono (by norm_num)) v.curtain_grad
  apply (d.add ((e.smul b).mono (by norm_num))).congr
  evt []
  rw [← map_smul, Prod.smul_mk, smul_zero, sub_add_cancel]

end Visit

/-- Tension comparison for actual vs raw. -/
lemma TrialOK.small_C [WallDay] [Ladder] [Postage] (h : TrialOK T w)
    (hy : Docked y s) :
    H.Bd (-0.034) ((stationX s).C (emit w s) y - (stationX s).C (w.g s) y) := by
  by_cases ho : Active T w s y
  · have q := hy.quay
    obtain ⟨_, _, v⟩ := ho
    have a := (h.taper_seat q).change_strain (h.emit_seat s v.cyl) (h.skin hy 5)
    exact ((a _).add (v.taper_C hy)).congr (.all (sub_add_sub_cancel _ _ _))
  · exact h.off_C hy ho _

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing
