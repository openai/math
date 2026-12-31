module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Inp.FourthEngineJetSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochCarrier
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLocality
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Inp.TaylorCost
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Internal costs in the jet Taylor calculus

A fixed jet expression picks up a very small loss against its inputs,
for all the band tests in use. Two points for keeping track:

* We assert typicality for the *expressions* needed, not individually
  at possibly varying derivative orders.
* The band test may already have a positive tiny output budget on
  the input jet. Shift the through-reserve slope a tiny amount to
  test composition: the metric then has no overage there (interpolation),
  crucial for reciprocals.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate FastAdditive

public section
noncomputable section
section
namespace Ep.JetEst
open scoped Dominance Price Tactic.Generic

open ER ER.Inp

@[expose] section

/-- Overhead rates. -/
def inLoss [Epoch] : ℝ := Epoch.tiny 1200
def outLoss [Epoch] : ℝ := Epoch.tiny 1100

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- An expression whose formal cost is within budget for jet testing. -/
structure Rate [Epoch] (f : Inp ℝ → F) : Prop where
  vreg : VReg f
  cost : ∃ N, TaylorCost (X 4) f N ∧ N * inLoss + inLoss ≤ outLoss

end

theorem outLoss_lt {u : ℝ} (hu : 0 < u) : Usually (outLoss < u) :=
  (Early.const 1100 u).gt_tiny.mono (fun h => h hu)

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Inp ℝ → F}

theorem rate [FiniteDimensional ℝ F] (hf : VReg f) : Usually (Rate f) := by
  obtain ⟨N, hn⟩ := hf.taylor (X 4)
  generic e =>
    refine ⟨hf, N, hn, ?_⟩
    have : Ladder := demand% ladder
    have hn' := demand% (Early.const 1000 (N : ℝ)).lt_big
    calc
      _ ≤ Epoch.big 1000 * inLoss + inLoss :=
        add_le_add_left (mul_le_mul_of_nonneg_right hn'.le (by price)) _
      _ ≤ outLoss := by price

variable [Epoch]

@[expose] section

/-- Value-level hypotheses. -/
structure Value (u : ℋ (Inp ℝ)) : Prop where
  bd : K.Bd inLoss u
  cv : ∃ a, Cv u.g a ∧ Temporal (unpack a)

/-- Band hypotheses on a jet. -/
structure Ready (D : ℋ (Set (X 4))) (n : ℕ) (x : ℝ) (j : ℋ (X 4 → Inp ℝ)) : Prop where
  reg : (View.of K D).Reg 0
  band : (View.of K D).Band n x inLoss j
  cv (y : ℋ (X 4)) : Ev (y ∈ D) → ∃ a, Cv (j y).g a ∧ Temporal (unpack a)

end

theorem inLoss_pos : 0 < inLoss := Epoch.tiny_pos _
theorem outLoss_pos : 0 < outLoss := Epoch.tiny_pos _

variable {n : ℕ} {x b : ℝ} {p q : ℋ (X 4 → Inp ℝ)} {D : ℋ (Set (X 4))}
  {u v : ℋ (Inp ℝ)}

/-- Metric projection. -/
@[expose] def metricCLM : Inp ℝ →L[ℝ] Ten ℝ :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (IdI.g i)

omit [Epoch] in
theorem cv_metric (hd : K.Bd b (v - u)) (hb : b < 0) : Cv (v.g - u.g) 0 := by
  have h : Cv (v - u) 0 := cv_zero_iff.mpr (by dominance only [hd, hb])
  simpa only [map_zero] using! h.post metricCLM.continuous.continuousAt

theorem Value.good (hu : Value u) : Ev (Good u) := by
  obtain ⟨_, ha, ht⟩ := hu.cv
  exact (ha.ev (temporal_eventually ht)).mono fun h => good_of_temporal h

theorem Value.step (hu : Value u) (hd : K.Bd b (v - u)) (hb : b < 0) : Value v := by
  obtain ⟨a, ha, ht⟩ := hu.cv
  refine ⟨?_, a, ?_, ht⟩
  · simpa only [add_sub_cancel] using hu.bd.add (hd.mono (hb.trans inLoss_pos).le)
  · simpa only [add_zero, add_sub_cancel] using ha.add (cv_metric hd hb)

theorem Ready.at_point (hp : Ready D n x p) (y : ℋ (X 4)) (hy : Ev (y ∈ D)) :
    Value (p y) :=
  ⟨hp.band.bd.of_val y hy, hp.cv y hy⟩

theorem Ready.step (hp : Ready D n x p)
    (hd : (View.of K D).Band n x b (q - p)) (hb : b < 0) :
    Ready D n x q := by
  refine ⟨hp.reg, ?_, fun y hy =>
    ((hp.at_point y hy).step (v := q y) (hd.bd.of_val y hy) hb).cv⟩
  exact (hp.band.add (hd.grow (hb.trans inLoss_pos).le)).congr
    (Ev.all (funext fun _ => add_sub_cancel ..))

theorem Ready.restrict (hp : Ready D n x p) {D' : ℋ (Set (X 4))}
    (hs : (View.of K D').Sub (View.of K D)) (hr : (View.of K D').Reg 0) :
    Ready D' n x p := ⟨hr, hp.band.restrict hs, fun y hy => hp.cv y (hs y hy).1⟩

theorem Ready.mono (hp : Ready D n x p) {n' : ℕ} {x' : ℝ}
    (hn : n' ≤ n) (hx : x ≤ x') : Ready D n' x' p :=
  ⟨hp.reg, hp.band.mono hn hx le_rfl, hp.cv⟩

/-! ## Testing band estimates -/

theorem Rate.band (hf : Rate f) (hp : Ready D n x p) :
    (View.of K D).Band n x outLoss (fun z => f (p z)) := by
  obtain ⟨_, h, hc⟩ := hf.cost
  exact (h.band hp.reg hp.band inLoss_pos.le hp.cv).grow hc

theorem Rate.diff (hf : Rate f) (hp : Ready D n x p)
    (hd : (View.of K D).Band n x b (q - p)) (hb : b < 0) :
    (View.of K D).Band n x (b + outLoss) (fun z => f (q z) - f (p z)) := by
  obtain ⟨_, h, hc⟩ := hf.cost
  exact (h.band_diff hp.reg hp.band inLoss_pos.le hp.cv hd hb).grow (by price only [hc])

theorem Rate.quad (hf : Rate f) (hp : Ready D n x p)
    (hd : (View.of K D).Band n x b (q - p)) (hb : b < 0) :
    (View.of K D).Band n x (2*b + outLoss) (fun z =>
      f (q z) - f (p z) - fderiv ℝ f (p z) (q z - p z)) := by
  obtain ⟨_, h, hc⟩ := hf.cost
  exact (h.band_quad hp.reg hp.band inLoss_pos.le hp.cv hd hb).grow (by price only [hc])

theorem Rate.cubic (hf : Rate f) (hp : Ready D n x p)
    (hd : (View.of K D).Band n x b (q - p)) (hb : b < 0) :
    (View.of K D).Band n x (3*b + outLoss) (fun z =>
      f (q z) - f (p z) - fderiv ℝ f (p z) (q z - p z) -
        (2 : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ f) (p z) (q z - p z) (q z - p z)) := by
  obtain ⟨_, h, hc⟩ := hf.cost
  exact (h.band_cubic hp.reg hp.band inLoss_pos.le hp.cv hd hb).grow (by price only [hc])

private theorem Value.const (hu : Value u) : Ready Set.univ 0 0 (fun _ => u) := by
  have eq : View.of K Set.univ = View.all K (X 4) := by
    unfold View.of View.all
    congr 1
    exact funext fun _ => eq_true (Ev.all trivial)
  refine ⟨?_, ?_, fun _ _ => hu.cv⟩
  · rw [eq]; exact View.all_reg
  · rw [eq]; exact .const hu.bd

theorem Rate.bd (hf : Rate f) (hu : Value u) : K.Bd outLoss (f u) :=
  (hf.band hu.const).bd.of_val 0 (Ev.all trivial)

theorem Rate.diff_bd (hf : Rate f) (hu : Value u) (hd : K.Bd b (v - u)) (hb : b < 0) :
    K.Bd (b + outLoss) (f v - f u) :=
  (hf.diff (q := fun _ => v) hu.const
    ((View.Band.const hd).restrict View.of_sub_all) hb).bd.of_val 0 (Ev.all trivial)

theorem Rate.quad_bd (hf : Rate f) (hu : Value u) (hd : K.Bd b (v - u)) (hb : b < 0) :
    K.Bd (2*b + outLoss) (f v - f u - fderiv ℝ f u (v - u)) :=
  (hf.quad (q := fun _ => v) hu.const
    ((View.Band.const hd).restrict View.of_sub_all) hb).bd.of_val 0 (Ev.all trivial)

/-- Tame quadratic estimate. The end jet need not have the full band
budget, provided its excess growth is only in derivatives. -/
theorem Rate.quad_tame (hf : Rate f) (hp : Ready D n x p)
    (hd : (View.of K D).Band n x b (q - p))
    {b' : ℝ} (hd' : (View.of K D).Bd b' (q - p)) (hb : b' < 0) (hb' : b' ≤ b) (hx : 0 ≤ x) :
    (View.of K D).Band n x (b+b'+outLoss) (fun z =>
      f (q z) - f (p z) - fderiv ℝ f (p z) (q z - p z)) := by
  -- Tight cap renewal for the change at level zero, gives the error cap
  have h₀ := hf.quad (hp.mono n.zero_le le_rfl) ((hp.reg.mono hx).renew_bd hd.cap hd') hb
  obtain ⟨_, h, hc⟩ := hf.cost
  refine (hp.reg.mono hx).renew h₀.cap ?_
  -- Pay the through-n overage b-b' only once here
  exact (h.low_quad (B := inLoss + b - b') hp.reg
    (hp.band.low.grow (by price only [hb'])) hp.band.bd inLoss_pos.le
    (by price only [inLoss_pos, hb']) hp.cv
    (hd.low.grow (by price only [inLoss_pos])) hd' hb).grow (by price only [hc])

end Ep.JetEst
end

/-! ## Preparing input jets -/

section
namespace ER
open Filter Topology

/-- Jet from a field and an independent data field.
`withData g s.data` is `s.input g`. -/
@[expose] def withData (g : TenF) (d : X 4 → Data ℝ) (x : X 4) : Inp ℝ :=
  Inp.mk (g x) (grad4 g x) (hes4 g x) (d x)

variable {x : X 4} {g h : TenF} {d e : X 4 → Data ℝ}

lemma withData_zero : withData 0 0 = 0 := by
  rw [← Frozen.data_zero]
  exact Frozen.input_zero

lemma withData_congr (hg : g =ᶠ[𝓝 x] h) (hd : d =ᶠ[𝓝 x] e) :
    withData g d =ᶠ[𝓝 x] withData h e := by
  filter_upwards [eventually_eventually_nhds.mpr hg, hd] with y hy hyd
  rw [withData, withData, hy.self_of_nhds, grad4_congr hy, hes4_congr hy, hyd]

lemma withData_add (hg : CAt 2 g x) (hh : CAt 2 h x) (d e : X 4 → Data ℝ) :
    withData (g + h) (d + e) =ᶠ[𝓝 x] withData g d + withData h e := by
  filter_upwards [hg.ev_nat, hh.ev_nat] with y hy hz
  rw [withData, grad4_add (hy.lower (by decide)) (hz.lower (by decide)), hes4_add hy hz]
  funext i; cases i <;> rfl

lemma withData_smul (t : ℝ) (g : TenF) (d : X 4 → Data ℝ) :
    withData (t • g) (t • d) = t • withData g d := by
  funext x
  rw [withData, grad4_smul, hes4_smul]
  funext i; cases i <;> rfl

lemma withData_sub (hg : CAt 2 g x) (hh : CAt 2 h x) (d e : X 4 → Data ℝ) :
    withData (g - h) (d - e) =ᶠ[𝓝 x] withData g d - withData h e := by
  have a := withData_add (g := g-h) (hg.sub hh) hh (d - e) e
  rw [sub_add_cancel, sub_add_cancel] at a
  exact a.mono fun y hy => (sub_eq_iff_eq_add.mpr hy).symm

namespace Frozen

variable {s t : Frozen}

lemma data_congr (ha : s.a =ᶠ[𝓝 x] t.a)
    (hl : s.lam =ᶠ[𝓝 x] t.lam) (hf : s.f =ᶠ[𝓝 x] t.f) :
    s.data =ᶠ[𝓝 x] t.data := by
  filter_upwards [eventually_eventually_nhds.mpr ha, hl, hf] with y hy hyl hyf
  exact data_congr_at hy hyl hyf

lemma data_add (hs : CAt 1 s.a x) (ht : CAt 1 t.a x) :
    data ⟨s.a + t.a, s.lam + t.lam, s.f + t.f⟩ =ᶠ[𝓝 x] s.data + t.data := by
  filter_upwards [hs.ev_nat, ht.ev_nat] with y hy hz
  dsimp only [data]; rw [grad4_add hy hz]
  funext i; cases i <;> rfl

lemma data_sub (hs : CAt 1 s.a x) (ht : CAt 1 t.a x) :
    data ⟨s.a - t.a, s.lam - t.lam, s.f - t.f⟩ =ᶠ[𝓝 x] s.data - t.data := by
  have a := data_add (s := ⟨s.a-t.a, s.lam-t.lam, s.f-t.f⟩) (hs.sub ht) ht
  simp only [sub_add_cancel] at a
  exact a.mono fun _ hy => (sub_eq_iff_eq_add.mpr hy).symm

lemma data_smul (c : ℝ) (s : Frozen) :
    data ⟨c • s.a, c • s.lam, c • s.f⟩ = c • s.data := by
  funext x
  dsimp only [data]; rw [grad4_smul]
  funext i; cases i <;> rfl

end Frozen
end ER
end

namespace View
open ER

variable {K : Scale} {d : View K (X 4)} {n : ℕ} {x y : ℝ} {g : ℋ TenF}
  {s : ℋ Frozen} {r : ℋ (X 4 → Data ℝ)}

lemma Low.data (ha : d.Low (n+1) y s.a) (hl : d.Low n y s.lam)
    (hf : d.Low n y s.f) : d.Low n y s.data := by
  refine .pi (a := fun i z => s.data z i) ?_
  intro i
  cases i with
  | a j => exact (ha.lower (Nat.le_succ _)).eval j
  | da k j => exact (ha.pd k).eval j
  | lam => exact hl
  | f j => exact hf.eval j

lemma Low.withData (hg : d.Low (n+2) y g)
    (hd : d.Low n y r) : d.Low n y (ER.withData g r) := by
  refine .pi (a := fun i z => ER.withData g r z i) ?_
  intro i
  cases i with
  | g j => exact (hg.lower (by omega : n ≤ n+2)).eval j
  | p k j => exact ((hg.pd k).lower (Nat.le_succ _)).eval j
  | q k l j => exact ((hg.pd l).pd k).eval j
  | data i => exact hd.eval i

lemma Low.input (hg : d.Low (n+2) y g)
    (hd : d.Low n y s.data) : d.Low n y (s.input g) :=
  hg.withData hd

lemma Band.data (ha : d.Band (n+1) x y s.a) (hl : d.Band n x y s.lam)
    (hf : d.Band n x y s.f) : d.Band n x y s.data := by
  intro m
  exact Low.data (by simpa only [Nat.add_sub_add_right] using ha (m+1)) (hl m) (hf m)

lemma Band.withData (hg : d.Band (n+2) x y g)
    (hd : d.Band n x y r) : d.Band n x y (ER.withData g r) := by
  intro m
  exact Low.withData (by simpa only [Nat.add_sub_add_right] using hg (m+2)) (hd m)

lemma Band.input (hg : d.Band (n+2) x y g)
    (hd : d.Band n x y s.data) : d.Band n x y (s.input g) :=
  hg.withData hd

lemma Null.data (ha : d.Null s.a) (hl : d.Null s.lam)
    (hf : d.Null s.f) : d.Null s.data :=
  fun _ _ => (ha _ _).data (hl _ _) (hf _ _)

lemma Null.withData (hg : d.Null g) (hd : d.Null r) :
    d.Null (ER.withData g r) :=
  fun _ _ => (hg _ _).withData (hd _ _)

lemma Null.input (hg : d.Null g) (hd : d.Null s.data) :
    d.Null (s.input g) :=
  hg.withData hd

end View

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
