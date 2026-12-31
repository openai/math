module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Lamp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Pole -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeLevels -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWorldAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Path.Strip -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRayAdmOps -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvLip -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WKB.Tube -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthTwinAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthTwinBand -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.CoordsBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthMacroFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Region.FourthRunCut -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WKB.Solve -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.LowContact -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Chart -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.Tame.CalcEstTame -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRootPrice

-- internal

/-!
# Launch of regular WKB at the gate

Goal: a Lamp, namely an outgoing regular WKB wave responding to a
seam current near the detachment gate. It carries a phase ticking
definitely negatively in the wide charts.

* Geometry in two neighborhoods: a pad through the tip but within
  regular-extension range; an inner pier below the tip with exact
  agreement with seam coefficients.
* Build launch lot and transfer current by phase equality at pier.
* Launch WKB solve and cut off, pending geometric escape.
* Angular gap under change of chart; margin from the axial momentum.
* Positive signs: phase tick, and definite rise of the tube in v
  (when near v=0). Thus escape.

Here r is the gate parameter (inverse subpower, tiny). Auxiliary
shortness scale is 1/r.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop

set_option autoImplicit false
noncomputable section
open scoped Dominance EvRW Price VDom

-- begin internal

section

open scoped Accelerate
open Ep (K cfg rates rimTail rimWidth)
open Run Filter Topology Wedge
variable [Epoch]
local notation "I" => Region.interior

/-- Parameters at a sufficiently small gate. -/
structure Ferry (k : Shape) extends Voyage k where
  tail : Ev (r ≤ rimTail)
  clear : Path.StripClear

namespace Ferry

variable {k : Shape} (t : Ferry k) {x y : ℋ (X 4)}

theorem pos : Ev (0 < t.r) := t.margin.1.mono And.left
theorem mag : K.Mag 0 t.r := t.margin.mag

section
variable [Ground]

theorem small : Less t.r 1 := by
  dominance only [small_tail, t.tail, t.pos]

theorem rules : Ev (0 < t.r) ∧ Less t.r 1 := ⟨t.pos, t.small⟩

def R : Scale where
  val := max t.r⁻¹ 2
  one_lt := lt_of_lt_of_le (by norm_num) (le_max_right ..)
  large c := by dominance only [t.rules]

theorem R_eq : Ev (t.R.val = t.r⁻¹) := by
  apply Ev.mono (show Ev (2 ≤ t.r⁻¹) by dominance only [t.rules])
  exact fun h => max_eq_left h

end

/-! ## Geometry: the pad and the pier

We use halos of radius O(r^n) around the gate point. Two main scales:
n = 20 (pad; includes `Around`, radius r^26) and n = 100 (pier). -/

def Halo (n : ℕ) (x : ℋ (X 4)) : Prop := ordinary.Dom (dist x t.a.pt) (t.r^n)

section
variable {n m : ℕ} {t}

theorem Halo.mono [Ground] (hx : t.Halo n x) (e : m ≤ n) : t.Halo m x := by
  unfold Halo at *
  dominance only [t.rules, e, hx]

theorem Halo.spread (hx : t.Halo n x) (hy : Ev (y ∈ Metric.closedBall x (t.r^n))) :
    t.Halo n y := by
  unfold Halo at *
  vdom [hx, hy]

end

theorem germ (P : ℋ (X 4 → Prop)) (n : ℕ)
    (h : ∀ y : ℋ (X 4), Ev (y ∈ Metric.closedBall x (t.r^n)) → Ev (P y)) :
    Ev (∀ᶠ y in 𝓝 x, P y) := by
  evt [t.pos, Ev.forall_imp.mpr h] with p g
  exact mem_of_superset (Metric.closedBall_mem_nhds x (pow_pos p n)) (fun _ h => g _ h)

theorem halo (hx : t.Around x) : t.Halo 26 x := by
  unfold Voyage.Around at hx
  unfold Halo
  vdom [hx]

abbrev station : ℋ (X 4 → X 4) := Ep.station.orbit.psi

theorem low : Ev (-(t.r^90) ≤ v (station t.a.pt)) := t.gate.mono fun h => h.1.1
theorem high : Ev (v (station t.a.pt) ≤ -(t.r^90)/2) := t.gate.mono fun h => h.1.2
theorem screen : Ev (‖θ (station t.a.pt)‖ ≤ t.r^14) := t.gate.mono fun h => h.2.1

section
variable [Ground]

theorem power (n : ℕ) (x : ℋ (X 4)) : ordinary.Dom (ψ x - station x) (t.r^n) := by
  have h := (Ground.books.nice.maps.close_inv x).val
  change K.g.Dom (ψ x - station x) _ at h
  dominance only [h, t.mag]

theorem compact_chart (n : ℕ) (hx : ordinary.Dom (dist x t.a.pt) (t.r^n)) :
    ordinary.Dom (ψ x - station t.a.pt) (t.r^n) := by
  vdom [t.power n t.a.pt, ψ_lip x t.a.pt, hx]

abbrev Pad := t.Halo 20

theorem pad_screen (hx : t.Pad x) : ordinary.Dom (θ (ψ x)) (t.r^14) := by
  have h : ordinary.Dom (ψ x - station t.a.pt) (t.r^14) := by
    dominance only [t.compact_chart 20 hx, t.rules]
  vdom [h, θ_diff (ψ x) (station t.a.pt), t.screen]

theorem pad_v (hx : t.Pad x) : ordinary.Dom (v (ψ x)) (t.r^20) := by
  have h : ordinary.Dom (v (station t.a.pt)) (t.r^90) := by vdom [t.low, t.high]
  have a : ordinary.Dom (v (station t.a.pt)) (t.r^20) := by dominance only [h, t.rules]
  vdom [a, t.compact_chart 20 hx, v_diff (ψ x) (station t.a.pt)]

theorem pad_near (hx : t.Pad x) : Near x :=
  Neck.iff.mpr ⟨by dominance only [t.tail, t.pad_v hx, t.rules],
    by dominance only [t.tail, t.pad_screen hx, t.rules]⟩

theorem pad (hx : t.Around x) : t.Pad x :=
  (t.halo hx).mono (by decide)

theorem alpha [Ladder] (i : Fin 2) : αs rates i < 0.0001 := by
  have h : |αs rates i - Ep.α| < Ep.α^3 := Ground.good.near i
  price only [h]

theorem pad_thin [Ladder] (hx : t.Pad x) : Ev (bar (ψ x) ≤ t.r^20000) := by
  have h : ordinary.Dom (dep (ψ x)) (t.r^20002) := by
    refine (wts.rho_dom_coord ?_).mpr fun i => ?_
    · exact t.pos.mono fun h => pow_nonneg h.le _
    · dominance only [t.pad_screen hx, component (θ (ψ x)) i, t.rules, alpha i]
  unfold bar
  dominance only [h, width_tail, t.tail, t.rules]

abbrev Pier := t.Halo 100

theorem pier_v_gap (q : ℋ (X 4))
    (hq : ordinary.Dom (q - station t.a.pt) (t.r^100)) :
    Ev (-2*t.r^90 ≤ v q ∧ v q ≤ -0.4*t.r^90) := by
  have g : Less (t.r^100) (t.r^90) := by dominance only [t.rules]
  vdom [hq, g, v_diff q (station t.a.pt), t.low, t.high]

theorem pier_v (hx : t.Pier x) :
    Ev (-2*t.r^90 ≤ v (ψ x) ∧ v (ψ x) ≤ -0.4*t.r^90) :=
  t.pier_v_gap _ (t.compact_chart 100 hx)

theorem pier_strip (hx : t.Pier x) : Ev (x ∈ Path.strip t.r) := by
  have g : ordinary.Dom (station x - station t.a.pt) (t.r^100) := by
    vdom [t.power 100 x, t.compact_chart 100 hx]
  have a : Ev (2*t.r^90 ≤ t.r^34) := by dominance only [t.rules]
  have b : Less (t.r^100) (t.r^14) := by dominance only [t.rules]
  change Ev (v (station x) ∈ Set.Icc (-(t.r^34)) (-0.4*t.r^90) ∧
    ‖θ (station x)‖ ≤ 2*t.r^14)
  vdom [a, b, t.pier_v_gap _ g, g, θ_diff (station x) (station t.a.pt), t.screen]

theorem pier_below [Ladder] (hx : t.Pier x) : Ev (v (ψ x) < -bar (ψ x)) := by
  have g : Less (t.r^20000) (t.r^90) := by dominance only [t.rules]
  vdom [g, t.pier_v hx, t.pad_thin (hx.mono (by decide))]

theorem pier_frost [Ladder] (hx : t.Pier x) : Frost x := by
  have n := t.pad_near (hx.mono (by decide))
  have m : K.Mag 0 (t.r^90) := by dominance only [t.mag]
  have b : Below (-1) (ψ x) :=
    ⟨by vdom [t.pier_below hx], by vdom [t.pier_v hx, m, bar_nn (ψ x)]⟩
  exact ⟨n, .inl ⟨_, by norm_num, b⟩, n.wedge b ⟨by norm_num, by norm_num⟩ (by norm_num)⟩

theorem pier_away [Ladder] (hx : t.Pier x) : AwayLit x where
  lit := by
    have vneg : Ev ((X.tail (station x) - Cyl.focus) 0 ≤ -0.4*t.r^90) :=
      (t.pier_strip hx).mono fun e => e.1.2
    have off : Ep.OffAxis x := by
      rw [Ground.wedges.off_station]
      change K.Lo 0 (X.tail (station x) - Cyl.focus)
      have m : K.Mag 0 (t.r^90) := by dominance only [t.mag]
      vdom [vneg, m]
    exact Ground.wedges.margin (Ep.levN 50) (Ep.levN 58)
      (by norm_num) (t.pier_frost hx).mem off
  away := by
    have r : Ev (Ep.shutter ^ (0.8 : ℝ) ≤ t.r^92) := by
      dominance only [t.mag, shutter_mag, toll_pos, Ev.all shutter_pos]
    evt [t.pier_strip hx, t.clear t.r t.pos t.small, r] with h g r
    exact fun l hl s hs => r.trans (g x h l hl s hs)

theorem pier_eq [Ladder] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℋ (Trip E)} {c : ℝ} (hf : Cargo c f) (hx : t.Pier x) :
    Ev (f .host x = f .reg x) := by
  have a := t.pier_away hx
  evt [hf.off x a, hf.frost x (t.pier_frost hx) a.lit.not_flat] with p q
  exact p.symm.trans q

end

/-! ## The WKB lot on regular metric -/

abbrev g [Cur] := ER.tensor keel.reg

def box [Cur] (n : ℕ) : Seam.Slab :=
  ⟨g, Set.Ioo (t.a.s-t.r^(n+3)) (t.a.s+t.r^(n+3)), X.tail t.a.pt, t.r^n⟩

/-- Pad lot, with pier-sized tube. -/
def l [Cur] : WKB.Lot where
  b := t.box 20
  s := t.a.s
  p := t.a.p
  D := Metric.closedBall (X.tail t.a.pt) (t.r^100)

abbrev Φ [Cur] := t.l.φ

theorem pt [Cur] : t.a.pt 0 = t.a.s := by rfl

section
variable [Ground]

omit [Epoch] [Ground] in
theorem chop (x y : ℋ (X 4)) : Ev (dist x y =
    max |x 0 - y 0| (dist (X.tail x) (X.tail y))) :=
  Ev.all ((X.consEquiv 3).symm.isometry.dist_eq x y).symm

theorem zone (n : ℕ) (hx : Ev (x ∈ (t.box n).zone)) : t.Halo n x := by
  change Ev (x 0 ∈ Set.Ioo (t.a.pt 0 - t.r^(n+3)) (t.a.pt 0 + t.r^(n+3)) ∧
    dist (X.tail x) (X.tail t.a.pt) ≤ t.r^n) at hx
  have a : Ev (t.r^(n+3) ≤ t.r^n) := by dominance only [t.rules]
  unfold Halo
  vdom [a, hx, chop x t.a.pt]

omit [Ground] in
theorem around_center : t.Around t.a.pt := by
  unfold Voyage.Around
  vdom []

theorem center : ordinary.Dom (X.tail t.a.pt) 1 := by
  have h : Neck (ψ t.a.pt) := t.pad_near (t.pad t.around_center)
  have q : ordinary.Dom (X.tail (ψ t.a.pt)) 1 := by
    unfold Neck rel at h
    have d : ordinary.Dom (rimTail^2) 1 := by dominance only [small_tail]
    vdom [d, h]
  have d : ordinary.Dom (ψ t.a.pt - t.a.pt) 1 :=
    (Ground.books.nice.maps.low_inv _).val
  vdom [q, d, chop (ψ t.a.pt) t.a.pt]

theorem core (n : ℕ) (hx : t.Halo (n+6) x) : Seam.Core (t.box n) x := by
  unfold Halo at hx
  have a : Less (t.r^(n+6)) (t.r^(n+3)) := by dominance only [t.rules]
  have b : Less (t.r^(n+6)) (t.r^n) := by dominance only [t.rules]
  refine ⟨?_, 1/2, by norm_num, ?_⟩
  · change Ev (x 0 ∈ Set.Ioo (t.a.pt 0 - t.r^(n+3)) (t.a.pt 0 + t.r^(n+3)))
    vdom [a, hx, t.pos]
  · change Ev (dist (X.tail x) (X.tail t.a.pt) ≤ (1/2)*t.r^n)
    vdom [b, hx, t.pos, chop x t.a.pt]

theorem around_core (hx : t.Around x) : Seam.Core t.l.b x :=
  t.core 20 (t.halo hx)

end

theorem pos_M : Ev (0 < t.a.M) := by
  have h : Ev (0 ≤ t.a.M) := Ev.all (len_nonneg _)
  dominance only [t.freq, h]

theorem len_p : Ev (len t.a.p = 1) := by
  evt [t.pos_M] with h
  rw [Atom.p, len_smul, abs_of_pos (inv_pos.mpr h)]
  exact inv_mul_cancel₀ h.ne'

theorem mag_p (S : Scale) : S.Mag 0 t.a.p := by
  vdom [Pole.lengths t.a.p, t.len_p]

section
variable [Ground] [Anchored] [Ladder]

omit [Ground] in
theorem metric_low (hx : Near x) : ordinary.Sym 4 g x (fun _ => 1) 1 :=
  ((Anchored.ax.reserve _ hx).low.clm ER.unpackCLM).lower
    (by exact_mod_cast (by decide : 4 ≤ 100).trans kHost_big)

omit [Ladder] in
theorem high_all : (View.of K t.l.b.zone).Band 0 (I).soft 0 g := by
  apply View.Band.of_sym
  intro x hx
  have h := (Anchored.ax.metric.reg _ (t.pad_near (t.zone 20 hx))).high.clm ER.unpackCLM
  simp only [Real.rpow_zero, mul_one]
  exact h

theorem band : (View.of K t.l.b.zone).Band 2 (I).mesh 0 g := by
  have h1 : 2*(I).soft ≤ (I).mesh := by simp only [Region.soft]; price only [(I).mesh_pos]
  intro n
  by_cases hn : n ≤ 4
  · have low : (View.of K t.l.b.zone).Low 4 0 g := by
      intro x hx
      simp only [Real.rpow_zero, mul_one]
      exact (metric_low (t.pad_near (t.zone 20 hx))).of_ordinary
    exact low.mono hn (by price)
  · exact (t.high_all n).mono le_rfl (by price only [h1, (I).mesh_pos, hn])

theorem short_box (n : ℕ) (hn : 20 ≤ n) : Seam.Short t.R (t.box n) where
  radius := by
    change Ev (0 < t.r^n ∧ t.r^n ≤ 1)
    refine Ev.and (t.pos.mono fun p => pow_pos p _) ?_
    dominance only [t.rules, hn]
  interval := Ev.all Set.ordConnected_Ioo
  duration := by
    have h : Ev (2*t.r^(n+3)*t.R.val ≤ t.r^n) := by
      dominance only [t.R_eq, t.rules]
    evt [h]
    change ∀ u ∈ Set.Ioo (t.a.s-t.r^(n+3)) (t.a.s+t.r^(n+3)),
      ∀ v ∈ Set.Ioo (t.a.s-t.r^(n+3)) (t.a.s+t.r^(n+3)), |u-v| * t.R.val ≤ t.r^n
    intro u hu v hv
    price only [hu, hv, h, t.R.pos]
  temporal := by
    refine Ev.forall_imp.mpr fun x hx => ?_
    evt [(Anchored.ax.metric.reg _ (t.pad_near ((t.zone n hx).mono hn))).smooth,
      Anchored.ax.temporal] with h g'
    exact ⟨ER.unpackCLM.contDiff.comp_contDiffAt x h, Eventually.of_forall (g' .reg)⟩
  size x hx := by
    have h := t.pad_near ((t.zone n hx).mono hn)
    have s : ordinary.Dom (temporalSize (g x)) 1 := Anchored.ax.size x h
    have a := (metric_low h).drift
    change t.R.Bd 0 (Ray.size g x)
    unfold Ray.size
    dominance! only [s, a.d1_one (by decide), a.d2 (by decide)]

theorem rich : Seam.Rich t.R K (I).mesh t.l.b where
  toShort := t.short_box 20 le_rfl
  r_le_k := by
    dominance only [t.R_eq, t.mag]
  center := by
    change K.Bd 0 (X.tail t.a.pt)
    dominance only [t.center]
  band := t.band

theorem good : WKB.Good t.R K t.l (I).mesh where
  toRich := t.rich
  nonneg := (I).mesh_pos.le
  opened := Ev.all isOpen_Ioo
  seam := (t.around_core t.around_center).1
  mag := t.mag_p _
  compact := by evt []; exact isCompact_closedBall ..
  inside := by
    have d : Ev (t.r^100 ≤ t.r^20 / 4) := by dominance only [t.rules]
    exact d.mono (fun h => Metric.closedBall_subset_closedBall h)

theorem pilot : WKB.Pilot t.R K t.l (I).mesh (t.op .reg).diag where
  toGood := t.good
  wp := by
    evt []
    intro x _
    cases k <;> rfl
  tame x hx := by
    have h := (Anchored.ax.coef k).reg x (t.pad_near (t.zone 20 hx))
    exact h.tame.weaken (by simp only [Region.soft]; price only [(I).mesh_pos]) le_rfl
  low x hx := by
    have h : ordinary.Dom ((t.op .reg).diag x) 1 :=
      ((Anchored.ax.coef k).reg x (t.pad_near (t.zone 20 hx))).size
    dominance only [h]

end

/-! ## Source in amplitude class

The incoming current J is prescribed using the host phase. On a smaller slab
around J the regular metric and host coincide. Consequently the two phases
coincide there by local dependence of the mixed generating function.
-/

section
variable [Ground]

theorem pier_around (hx : t.Pier x) : t.Around x := by
  change ordinary.Dom (dist x t.a.pt) (t.r^100) at hx
  unfold Voyage.Around
  dominance only [t.rules, hx]

variable [Anchored] [Ladder]

theorem pier_phase (hx : t.Halo 106 x) : Ev (t.a.φ x = t.Φ x) := by
  apply (t.short_box 100 (by decide)).phase_congr
    (ER.tensor (I).host) _ _ (t.core 100 hx) t.good.p_ne
  · refine Ev.forall_imp.mpr fun y hy => ?_
    apply t.germ (fun z => ER.tensor (I).host z = g z) 100
    exact fun z hz => (t.pier_eq Anchored.ax.metric ((t.zone 100 hy).spread hz)).mono
      (congrArg ER.unpackCLM)
  · change Ev (t.a.s ∈ Set.Ioo (t.a.s-t.r^(100+3)) (t.a.s+t.r^(100+3)))
    vdom [t.pos]

end

open WKB hiding op

def strip [Cur] {ι : Type} (u : X 4 → ι → ℂ) (x : X 4) : ι → ℂ :=
  (carrier t.Φ t.a.M x)⁻¹ • u x

/-- The source, demodulated using the regular carrier. -/
def feed [Cur] := t.strip t.J

theorem costs : 0 < (I).mesh ∧ (I).soft ≤ (I).mesh ∧ 2*(I).mesh < t.m := by
  have h := t.base
  have d := (I).mesh_pos
  unfold Region.soft
  unfold Region.mesh at *
  price only [h, d]

section
variable [Ground] [Ladder] [Anchored]

theorem feed_inner (hx : t.Halo 106 x) :
    K.Tame x (I).mesh (102*t.m) t.feed := by
  have h : t.Pier x := hx.mono (by decide)
  have d := t.pier_around h
  have hp : K.Tame x (I).mesh 0 (t.op .host) :=
    (t.cargo.twin_ready.lit x (t.pier_away h).lit).1.cap t.costs.2.1
  have ha := t.works.localized.tame x (Ev.all (Set.mem_univ _))
  have hc := (I).tame_cut t.a.s x
  have hz := tame_demodComm t.good (t.around_core d) t.freq
    (by price only [t.costs]) le_rfl hp hc ha
  refine (hz.mono (by price)).congr ?_
  have he : Ev (t.a.φ =ᶠ[𝓝 x] t.Φ) :=
    t.germ (fun y => t.a.φ y = t.Φ y) 106 fun _ hy => t.pier_phase (hx.spread hy)
  evt [he]
  have hv : t.B.wave t.a =ᶠ[𝓝 x] wave t.Φ t.a.M (t.B.amp t.a) := by
    filter_upwards [he] with y hy
    simp only [Book.wave, wave, carrier, hy]
  have heq : t.J =ᶠ[𝓝 x] (t.op .host).comm ((I).cut t.a.s) (wave t.Φ t.a.M (t.B.amp t.a)) :=
    hv.eventuallyEq_nhds.mono fun _ hi => Twin.comm_congr _ .rfl hi
  filter_upwards [heq] with y hy
  rw [feed, strip, hy]

end

theorem j_core (hx : Ev (t.J x ≠ 0)) (n : ℕ) : t.Halo n x := by
  have h : Ev (dist x t.a.pt ≤ K.val ^ (-0.9 * (I).mesh)) := by
    evt [t.works.short_J, hx] with j hx
    exact (j x hx).2
  have d : Ev (0 ≤ dist x t.a.pt) := Ev.all dist_nonneg
  unfold Halo
  dominance only [h, d, t.mag, t.costs]

theorem feed_off (hx : ¬ t.Halo 106 x) : Ev (t.feed =ᶠ[𝓝 x] 0) := by
  apply t.germ (fun y => t.feed y = 0) 106
  intro y hy
  have h : Ev (t.J y = 0) := not_not.mp fun a =>
    hx ((t.j_core (Ev.not_iff.mpr a) _).spread (by simpa [dist_comm] using hy))
  evt [h]
  rw [feed, strip, h, smul_zero]

section
variable [Ground] [Anchored] [Ladder]

theorem foot (hx : Seam.Core t.l.b x) :
    t.R.g.Dom ((t.l.coords x).1 - X.tail x) (x 0 - t.a.pt 0) :=
  t.rich.foot_low t.good.seam hx t.good.p_ne

theorem short_tube (hx : t.Halo 106 x) : Ev (x ∈ t.l.tube) := by
  have hc : Seam.Core t.l.b x := t.core 20 (hx.mono (by decide))
  unfold Halo at hx
  have h : t.R.g.Dom ((t.l.coords x).1 - X.tail t.a.pt) (t.r^106) := by
    vdom [t.foot hc, chop x t.a.pt, hx]
  have g : Ev ((t.l.coords x).1 ∈ t.l.D) := by
    change Ev (dist _ _ ≤ _)
    simp only [dist_eq_norm]
    dominance only [h, t.pos, t.R_eq]
  evt [g, t.good.coords_tube hc] with g q
  exact q.mpr g

theorem feed_amp : Amp K t.l (I).mesh (102*t.m) t.feed where
  tame x _ := by
    by_cases h : t.Halo 106 x
    · exact t.feed_inner h
    · exact Scale.Tame.zero.congr (t.feed_off h)
  localize _ _ hx := t.feed_off fun h => Ev.not_iff.mp hx (t.short_tube h)

/-! ## WKB wave -/

theorem solve : ∃ b : ℋ k.Field,
    Amp K t.l (I).mesh (1000*t.m) b ∧
    Ev (∀ x ∈ t.l.all, x 0 < t.l.s → b x = 0) ∧
    ∀ x : ℋ (X 4), Ev (x ∈ t.l.all) →
      K.Negl ((t.op .reg).act (wave t.Φ t.a.M b) x - t.J x) := by
  have off (x : ℋ (X 4)) (hx : Ev (x ∈ t.l.tube)) :
      K.Tame x (I).mesh 0 (t.op .reg).off := by
    have h := t.pad_near (t.zone 20 (t.good.zone (t.good.core_tube hx)))
    exact ((t.cargo.twin_ready.reg _ h).tame.cap t.costs.2.1).off
  obtain ⟨b, hb, _, n, e⟩ := solve_twin (c := 101*t.m)
    t.pilot off t.freq t.costs.2.2 le_rfl Pack.zero (t.feed_amp.weaken (by price))
  refine ⟨b, hb.weaken (by price only [t.costs]), ?_, ?_⟩
  · evt [e, t.works.short_J] with e j
    refine e rfl fun x _ hx => ?_
    have z : t.J x = 0 := not_ne_iff.mp fun h => not_lt_of_ge (j x h).1.1 hx
    rw [feed, strip, z, smul_zero]
  · have r [Cur] : wave t.l.φ t.a.M t.feed = t.J := by
      funext x
      rw [wave, feed, strip, ← show t.Φ = t.l.φ from rfl,
        carrier, smul_smul, mul_inv_cancel₀ (Complex.exp_ne_zero _), one_smul]
    intro x hx a
    have d := n.bd a x hx
    apply Scale.Bd.of_dom
    simpa only [r, slab, View.of, one_mul] using! d

end

/-! ## Cutting off in time

Forward transition at distance r^30; there will be no error, because
by then the tube has definitely cleared the wedge.
-/

def veil [Cur] :=
  (I).cut (t.a.s-t.r^30) - (I).cut (t.a.s+t.r^30)

theorem thin_seam : Ev ((I).h < t.r^30 / 2) := by
  unfold Region.h
  dominance only [t.mag, t.pos, t.costs]

theorem veil_tame (x : ℋ (X 4)) : K.Tame x (I).mesh 0 t.veil :=
  ((I).tame_cut _ _).sub ((I).tame_cut _ _)

def Window (x : ℋ (X 4)) : Prop := Ev (|x 0 - t.a.pt 0| ≤ 2*t.r^30)
def Middle (x : ℋ (X 4)) : Prop := Ev (|x 0 - t.a.pt 0| ≤ t.r^30 / 2)

theorem away (hx : ¬ t.Window x) : Ev (t.veil =ᶠ[𝓝 x] 0) := by
  unfold Window at hx
  rw [← Ev.not_iff] at hx
  evt [hx, t.thin_seam] with hx h
  rw [pt] at hx
  unfold veil
  rcases not_and_or.mp (mt abs_le.mpr hx) with hl | hr
  · rw [← sub_self (0 : X 4 → ℝ)]
    exact ((I).cut_left (by price! only [hl])).sub ((I).cut_left (by price! only [hl]))
  · rw [← sub_self (1 : X 4 → ℝ)]
    exact ((I).cut_right (by price! only [hr, h])).sub ((I).cut_right (by price! only [hr, h]))

theorem inside (hx : t.Middle x) : Ev (t.veil =ᶠ[𝓝 x] 1) := by
  evt [hx, t.pos, t.thin_seam] with hx p h
  change |x 0 - t.a.s| ≤ t.r^30 / 2 at hx
  unfold veil
  rw [← sub_zero (1 : X 4 → ℝ)]
  exact ((I).cut_right (by price! only [h, p, hx])).sub ((I).cut_left (by price! only [p, hx]))

theorem win (hx : t.Middle x) : t.Window x := by
  unfold Window
  unfold Middle at hx
  vdom [hx]

section
variable [Ground]

theorem through (hx : t.Window x) : Ev (x ∈ t.l.all) := by
  change Ev (x 0 ∈ Set.Ioo (t.a.pt 0 - t.r^(20+3)) (t.a.pt 0 + t.r^(20+3)))
  have h : Ev (2*t.r^30 < t.r^(20+3)) := by dominance only [t.rules]
  unfold Window at hx; vdom! [h, hx]

theorem j_mid (hx : Ev (t.J x ≠ 0)) : t.Middle x := by
  have h := t.j_core hx 31
  unfold Halo at h
  have d : Less (t.r^31) (t.r^30) := by dominance only [t.rules]
  unfold Middle; vdom [h, d, t.pos]

variable [Anchored] [Ladder]

/-- Shortness of the relevant part of the launch tube, via
the foot estimate (works also on negative side). -/
theorem short (hx : t.Window x) (ht : Ev (x ∈ t.l.tube)) :
    Ev (dist x t.a.pt ≤ t.r^29) := by
  have hc := t.good.core_tube ht
  have d : Ev (dist (t.l.coords x).1 (X.tail t.a.pt) ≤ t.r^100) := by
    evt [t.good.coords_tube hc, ht] with e ht
    exact e.mp ht
  have a : Ev (t.r^100 ≤ t.r^30) := by dominance only [t.rules]
  have h : t.R.g.Dom (x-t.a.pt) (t.r^30) := by
    unfold Window at hx; vdom! [d, hx, t.foot hc, chop x t.a.pt, a]
  simp only [dist_eq_norm]
  dominance only [h, t.R_eq, t.pos]

theorem along (hx : t.Window x) (ht : Ev (x ∈ t.l.tube)) : t.Around x := by
  have a : Ev (t.r^29 ≤ t.r^26) := by dominance only [t.rules]
  unfold Voyage.Around
  vdom [t.short hx ht, a]

end

/-- Forward end of the tube clears the wedge. -/
def Escapes : Prop :=
  ∀ x : ℋ (X 4), t.Window x → Ev (t.r^30/2 ≤ x 0 - t.a.pt 0) → Ev (x ∈ t.l.tube) →
    Ev (x ∉ Ep.wedge 25)

def trim [Cur] (b : k.Field) (x : X 4) := t.veil x • b x

def osc [Cur] (b : k.Field) := wave t.Φ t.a.M b

theorem osc_eq [Cur] (b : k.Field) : Slab.osc t.a.M t.Φ b = t.osc b := by
  funext x
  simp only [Slab.osc, osc, wave, carrier, Complex.ofReal_mul, mul_assoc]

section
variable {b : ℋ k.Field}

theorem trim_away (hx : ¬ t.Window x) : Ev (t.trim b =ᶠ[𝓝 x] 0) := by
  evt [t.away hx] with h; filter_upwards [h] with y hy
  simp [trim, hy]

theorem trim_out (hz : Ev (b =ᶠ[𝓝 x] 0)) : Ev (t.trim b =ᶠ[𝓝 x] 0) := by
  evt [hz]; filter_upwards [hz] with y hy
  simp [trim, hy]

theorem trim_in (hx : t.Middle x) :
    Ev (t.osc (t.trim b) =ᶠ[𝓝 x] t.osc b) := by
  evt [t.inside hx] with h; filter_upwards [h] with y hy
  simp [osc, wave, trim, hy]

variable [Ground] [Ladder] [Anchored]

theorem trim_zero (h : t.Escapes) (hb : Amp K t.l (I).mesh (1000*t.m) b)
    (hr : Ev (∀ x ∈ t.l.all, x 0 < t.l.s → b x = 0))
    (hx : Ev (x ∈ Ep.wedge 25)) (hm : ¬ t.Middle x) : Ev (t.trim b =ᶠ[𝓝 x] 0) := by
  by_cases hw : ¬ t.Window x
  · exact t.trim_away hw
  replace hw := not_not.mp hw
  apply t.trim_out
  have ha := t.through hw
  by_cases hd : Ev (x 0 < t.l.s)
  · evt [hr, ha, hd, t.good.open_all] with hr ha hd ho
    filter_upwards [ho.mem_nhds ha,
      (continuous_apply 0).continuousAt.eventually (gt_mem_nhds hd)] with y hy e
    exact hr _ hy e
  have hf : Ev (t.r^30/2 ≤ x 0 - t.a.pt 0) := by
    unfold Middle at hm
    change ¬ Ev (x 0 < t.a.pt 0) at hd
    vdom! [hd, hm]
  exact hb.localize x ha <| Ev.not_iff.mpr fun ht =>
    Ev.not_iff.mp (h x hw hf ht) hx

theorem result (bright : t.Bright t.Φ) (h : t.Escapes) : Nonempty t.Lamp := by
  obtain ⟨b, hb, hr, he⟩ := t.solve
  refine ⟨⟨t.Φ, t.trim b, bright, ?_, ?_, ?_⟩⟩
  · intro x
    by_cases hw : t.Window x
    · exact ((t.veil_tame x).smul (hb.tame x (t.through hw))).mono (by price)
    · exact Scale.Tame.zero.congr (t.trim_away hw)

  · refine Ev.forall_imp.mpr fun x hx => ?_
    have g : ¬ Ev (t.trim b =ᶠ[𝓝 x] 0) :=
      fun e => Ev.not_iff.mp hx (e.mono fun p => p.eq_of_nhds)
    have hw := not_not.mp (mt (t.trim_away (b := b)) g)
    apply t.short hw
    by_contra ht
    exact g (t.trim_out (hb.localize x (t.through hw) (Ev.not_iff.mpr ht)))
  · intro x hx
    simp only [osc_eq]
    by_cases hm : t.Middle x
    · evrw [(t.trim_in (b := b) hm).mono fun e => Twin.act_congr (t.op .reg) e]
      exact he x (t.through (t.win hm))
    · have hj : Ev (t.J x = 0) := not_not.mp fun e => hm (t.j_mid (Ev.not_iff.mpr e))
      have u : Ev ((t.op .reg).act (t.osc (t.trim b)) x = 0) :=
        (t.trim_zero h hb hr hx hm).mono fun e => Twin.act_eq_zero _ (wave_vanish e)
      evrw [u, hj]
      dominance

end

/-! ## The launch phase -/

abbrev grad [Cur] := cov t.Φ

variable [Ground] [Ladder] [Anchored]

theorem valid (hx : t.Around x) :
    Ev (Seam.Valid g t.a.s t.a.p x) :=
  t.good.valid (t.around_core hx)

theorem low_grad (hx : t.Around x) :
    ordinary.Sym 1 t.grad x (fun _ => 1) t.r⁻¹ := by
  have h := t.rich.cov_low t.good.seam (K := t.R) (Ev.all le_rfl)
    t.good.mag x (t.around_core hx)
  simp only [Seam.region, Real.rpow_zero, mul_one] at h
  change t.R.g.Sym 1 t.grad x (fun _ => 1) 1 at h
  refine ⟨h.uc, fun w z _ => ?_⟩
  have d := h.bound w z
  simp only [List.map_const', List.prod_replicate, one_pow, mul_one] at d ⊢
  dominance only [d, t.R_eq]

theorem bright (tick : ∀ w : ℋ Win, Win.Good w → t.Around (w.event 0) →
    Ev (pd 1 (t.Φ ∘ w.event) 0 ≤ -(t.r^49))) : t.Bright t.Φ where
  near _ hx := t.pad_near (t.pad hx)
  thin _ hx := t.pad_thin (t.pad hx)
  below := Ev.forall_imp.mpr fun _ hx => t.pier_below (t.j_core hx 100)
  smooth _ hx := (t.valid hx).mono fun v => v.smooth
  low _ hx := t.low_grad hx
  high _ hx := by simpa using! (t.good.tame_cov (t.around_core hx)).sym
  eik _ hx := t.pilot.eik (t.around_core hx)
  tick := tick

theorem move (hx : t.Around x) : Ev (dist (X.tail (t.grad x)) t.a.p ≤ t.r^25) := by
  have h : t.R.g.Dom (X.tail (t.grad x) - t.a.p) ((x 0 - t.a.pt 0) * ‖t.a.p‖) :=
    t.rich.cov_move t.good.seam (t.around_core hx) t.good.p_ne
  have d : Ev (|x 0 - t.a.pt 0| ≤ t.r^26) := by unfold Voyage.Around at hx; vdom [hx]
  simp only [dist_eq_norm]
  dominance only [h, t.pos, t.R_eq, t.mag_p t.R, d]

end Ferry
end

/-! ## Compare gate gap to aligned angle

Near the gate the Eulerian spatial phase gradient barely moves. Transfer
the gate gap to the momentum in nice aligned coordinates (`p`). This
uses agreement to power accuracy of the station and nice chart Jacobians.
-/
section
namespace Ferry
open scoped Accelerate
open Ep (K cfg rates)
open Pole Gauge Filter Topology
open Wedge

variable [Epoch] [Ground]

theorem linked : Ev (Link φ ψ) := by
  evt [Ground.books.smooth_chart, Ground.books.smooth_chartInv, left, right] with a b l r
  exact ⟨fun x => (a x trivial).lower le_top,
    fun x => (b x trivial).lower le_top, fun _ => rfl, l, r⟩

theorem diff_station (x : ℋ (X 4)) : Ev (DifferentiableAt ℝ station x) := by
  evt [linked, (Ground.books.nice.maps.close_inv x).uc.diff le_top] with h g
  change DifferentiableAt ℝ (ψ - station) x at g
  simpa only [sub_sub_cancel] using ((h.back x).diff (by decide)).sub g

variable [Ladder]

omit [Ground] in
theorem two : (2 : ℕ∞) ≤ Ep.kHost := by exact_mod_cast (by decide : 2 ≤ 100).trans kHost_big

theorem lens : Lens φ ψ where
  link := linked
  drift x := (pulse_φ x).low.lower two
  back x := (pulse_ψ x).low.lower two

theorem matrix_power (x : ℋ (X 4)) : ¬ K.Lo 0 (matrix ψ x - matrix station x) := by
  have h : K.g.Dom (matrix ψ x - matrix station x) (Ep.H.val ^ (-0.55:ℝ) * Ep.RI) := by
    refine Dom.pi fun i => Dom.pi fun j => ?_
    change K.g.Dom (pd i.succ ψ x j.succ - pd i.succ station x j.succ) _
    have eq : Ev (pd i.succ ψ x j.succ - pd i.succ station x j.succ =
        pd i.succ (fun y => ψ y - station y) x j.succ) := by
      evt [linked, diff_station x] with h d
      rw [pd_sub _ ((h.back x).diff (by decide)) d]; rfl
    evrw [eq]
    exact (((Ground.books.nice.maps.close_inv x).drift.pd (l := 0) i.succ le_top).apply j.succ).val
  unfold Ep.RI Ep.σI at h
  dominance only [h]

variable {k : Shape} (t : Ferry k) {x : ℋ (X 4)}

theorem axis_close (hx : t.Around x) :
    ordinary.Dom (Pole.axis ψ x - axisDir t.a.pt) (t.r^26) := by
  have h : ordinary.Dom (matrix ψ t.a.pt - matrix station t.a.pt) (t.r^26) := by
    dominance only [matrix_power t.a.pt, t.mag]
  have d : ordinary.Dom (matrix ψ x - matrix station t.a.pt) (t.r^26) := by
    unfold Voyage.Around at hx
    vdom [h, lens.flip.matrix_lip x t.a.pt, hx]
  evrw [station_axis (diff_station t.a.pt)]
  exact (lens.flip.turn south_firm x station t.a.pt).trans d.norm

variable [Anchored]

def spa [Cur] (x : X 4) := X.tail (t.grad x)
def p [Cur] (x : X 4) := pull φ (ψ x) (t.spa x)

theorem firm_spa (hx : t.Around x) : Firm (t.spa x) := by
  have d : Less (t.r^25) 1 := by dominance only [t.rules]
  have e : Ev (dist (t.spa x) t.a.p ≤ t.r^25) := t.move hx
  obtain ⟨a, b⟩ := firm t.len_p
  constructor <;> vdom [a, b, e, d]

theorem firm_p (hx : t.Around x) : Firm (t.p x) :=
  lens.firm (t.firm_spa hx) (ψ x)

theorem gap (hx : t.Around x) : ordinary.Dom (t.r^24) (axisAngle (t.p x)) := by
  have h := lens.to_euler (ψ x) (t.spa x)
  evrw [right.mono fun e => e x] at h
  change ordinary.Dom (Pole.axis ψ x - unit (t.spa x)) (axisAngle (t.p x)) at h
  have d := unit_lip (firm t.len_p) (t.spa x)
  have e : Ev (unit t.a.p = t.a.p) := by evt [t.len_p] with m; simp [unit, m]
  evrw [e] at d

  have k : Ev (t.r^24 ≤ dist t.a.p (axisDir t.a.pt)) :=
    t.gate.mono fun z => z.2.2
  have m : Ev (dist (t.spa x) t.a.p ≤ t.r^25) := t.move hx
  have a : Less (t.r^25) (t.r^24) := by dominance only [t.rules]
  have b : Less (t.r^26) (t.r^24) := by dominance only [t.rules]
  vdom [a, b, k, h, d, m, t.axis_close hx]

end Ferry
end

/-! ## Positive signs

Use Third's low contact estimate on the raw aligned metric, negligibly
close to the regular aligned metric. Near v = 0 the aligned angular gap
gives two strict gains ≳ r^48:

* v velocity of launch ray;
* Hamiltonian minus p⋅wind, i.e., minus phase derivative along comoving time.

Read both via change of coordinates for the spacetime covector and its
raised vector. The second gain gives `tick`; the first will give escape.
-/
section
namespace Ferry
open StableAttractors.Extensions
open scoped VPrice
open scoped Accelerate
open Ep (K cfg rates)
open Pole Ray _root_.Filter Topology Cyl Wedge
variable [Epoch]

omit [Epoch] in
theorem speed_ham_close {g o : ℋ (Mat 4)} {p : ℋ (X 3)}
    (ht : Ev (Temporal g)) (hs : ordinary.Dom (temporalSize g) 1) (hc : K.Negl (g-o))
    (hp : Firm p) :
    K.Negl (speed g 0 p - speed o 0 p) ∧ K.Negl (ham g 0 p - ham o 0 p) := by
  obtain ⟨p₀, cp⟩ := hp.dom.exists_cv
  have ne : p₀ ≠ 0 := fun e => cv_zero_iff.mp (e ▸ cp) hp.lo
  obtain ⟨g₀, t₀, cg⟩ := exists_temporal_cv ht hs
  have d : Cv (g-o) 0 := cv_zero_iff.mpr (by dominance only [hc])
  have co : Cv o g₀ := by simpa using cg.sub d
  have rad := (radicand_zero_pos t₀).mpr ne
  have tail : Cv (0, p) ((0 : ℝ), p₀) := cv_const.prodMk_nhds cp
  have bd (b : ℝ) : K.Bd b ((g, (0 : ℝ), p) - (o, 0, p)) :=
    (hc b).mono_left (Ev.all (by intro; simp [Prod.norm_def]))
  exact ⟨fun b => (bd b).post_cv ((speed_reg t₀ rad).lower le_top)
      (cg.prodMk_nhds tail) (co.prodMk_nhds tail),
    fun b => (bd b).post_cv ((ham_reg t₀ rad).lower le_top)
      (cg.prodMk_nhds tail) (co.prodMk_nhds tail)⟩

def wind (q : X 4) : X 3 := X.cons rates.κ rates.b * rel q

variable [Ground] [Ladder] [Anchored] [Rigged]

omit [Ladder] in
theorem contact {q : ℋ (X 4)} {p : ℋ (X 3)} (h : Neck q) (hp : Ev (p ≠ 0)) :
    ∃ C > 0, Ev (
      axisAngle p ^ 2 / C - C * (|v q| * (|v q| + ‖θ q‖) + ‖θ q‖^(cfg.N+1)) ≤
        speed (rawAligned q) 0 p 0 - rates.κ * v q ∧
      axisAngle p ^ 2 / C - C * (|v q| + ‖θ q‖^(cfg.N+1)) ≤
        (ham (rawAligned q) 0 p - p ⬝ᵥ wind q) / len p) := by
  obtain ⟨M, m⟩ := Rigged.along h
  obtain ⟨C, pos, a⟩ := contactSegment Ground.good M
  refine ⟨C, pos, ?_⟩
  have g : Ev (‖rel q‖ ≤ 1) := by
    unfold Neck at h
    dominance only [h, small_tail]
  evt [hp, m, g, Anchored.ax.align] with hp m g f
  have e : X.cons (q 0) (focus + rel q) = q := by simp [rel]
  obtain ⟨u, w⟩ := a rawAligned (q 0) (rel q) g (by rwa [e]) (f _) p hp
  have r : Ray.Good rawAligned 0 (q 0) (focus + rel q, p) := by
    refine good_null.mpr ⟨?_, hp⟩
    rw [event, e]
    exact (m q (right_mem_segment ..)).1.of_le (by simp)
  rw [e] at w
  have l := u.lower
  rw [r.rhs_fst, event, e] at l
  exact ⟨l, w⟩

variable {k : Shape} (t : Ferry k) {x : ℋ (X 4)}

theorem signs (hx : t.Around x) (hv : ordinary.Dom (v (ψ x)) (t.r^80)) : Ev (
    t.r^49 ≤ speed (aligned (ψ x)) 0 (t.p x) 0 ∧
    t.r^49 ≤ ham (aligned (ψ x)) 0 (t.p x) - t.p x ⬝ᵥ wind (ψ x)) := by
  let q : ℋ (X 4) := ψ x
  let p : ℋ (X 3) := t.p x
  have hh := t.pad hx
  have hn : Neck q := t.pad_near hh
  have s : ordinary.Dom (θ q) (t.r^14) := t.pad_screen hh
  have g : ordinary.Dom (t.r^24) (axisAngle p) := t.gap hx
  have f : Firm p := t.firm_p hx
  change ordinary.Dom (v q) (t.r^80) at hv
  obtain ⟨C, pos, a⟩ := contact hn f.ne
  obtain ⟨ds, dh⟩ := speed_ham_close (Rigged.temporal hn) (Rigged.size hn) (Rigged.close hn) f
  let b : ℋ ℝ := t.r^49
  let A : ℋ ℝ := axisAngle p ^ 2 / C
  change Ev (b ≤ speed (aligned q) 0 p 0 ∧ b ≤ ham (aligned q) 0 p - p ⬝ᵥ wind q)
  change Ev (A - _ ≤ _ ∧ A - _ ≤ _) at a
  have lift : Ev (4*b ≤ A ∧ 4*b ≤ A * len p) := by
    unfold b A
    apply Ev.and <;> dominance only [g, pos, t.rules, f.len, f.ne.mono fun z => len_pos.mpr z]
  have errors : Ev (
      C * (|v q| * (|v q| + ‖θ q‖) + ‖θ q‖ ^ (cfg.N + 1)) ≤ b ∧
      C * (|v q| + ‖θ q‖ ^ (cfg.N + 1)) ≤ b ∧ |rates.κ * v q| ≤ b) := by
    unfold b
    refine Ev.and ?_ (Ev.and ?_ ?_) <;> dominance only [Ground.good.many, s, hv, t.rules]
  have losses : Ev (‖speed (aligned q) 0 p - speed (rawAligned q) 0 p‖ ≤ b ∧
      |ham (aligned q) 0 p - ham (rawAligned q) 0 p| ≤ b) := by
    unfold b
    apply Ev.and <;> dominance only [t.mag, t.pos, ds, dh]
  evt [a, f.ne, lift, errors, losses] with a ne lift errors losses
  have tick : (A/2) * len p ≤ ham (rawAligned q) 0 p - p ⬝ᵥ wind q := by
    rw [← le_div_iff₀ (len_pos.mpr ne)]
    price only [a.2, lift.1, errors.2]
  vprice only [a.1, lift, tick, errors, losses]

omit [Rigged] in
theorem ray (hx : t.Around x) : Ev (
    (jac φ (ψ x)).tp.mv (t.grad x) = cov (aligned (ψ x)) 0 (t.p x) ∧
    (jac ψ x).mv (Seam.vel g t.a.s t.a.p x) = vel (aligned (ψ x)) 0 (t.p x)) := by
  evt [linked, t.valid hx, Anchored.ax.temporal] with h a u
  have j : t.grad x = cov (g x) 0 (t.spa x) := by
    change Seam.cov g t.a.s t.a.p x =
      cov (g x) 0 (X.tail (Seam.cov g t.a.s t.a.p x))
    rw [a.cov_eq]; simp [cov]
  have z := h.ray (G := g) (ψ x) (t.spa x) (u .reg _)
  rw [h.right x] at z
  change _ ∧ (jac ψ x).mv ((g x).inv.mv (t.grad x)) = _
  rw [j]; exact z

omit [Ladder] [Anchored] [Rigged] in
theorem align_tick [Cur] (w : Win) :
    pd 1 w.align 0 = X.cons 1 (wind (w.align 0)) := by
  have e : pd 1 w.point 0 = axis (X 4) 0 := by
    let p (s : ℝ) : X 4 := X.cons 0 (X.cons s 0)
    have dp : HasDerivAt p (axis (X 4) 1) 0 := by
      rw [show axis (X 4) 1 = X.cons 0 (axis (X 3) 0) by funext i; fin_cases i <;> rfl]
      exact (hasDerivAt_const ..).xcons (X.hasDerivAt_time ..)
    refine (((w.point_smooth 0).diff le_top).along_path dp (by simp [p])).unique ?_
    simp only [Win.point, Win.offset, Win.tail2, p, X.tail_cons, X.cons_zero]
    rw [← X.cons_one_zero]
    exact ((hasDerivAt_id' 0).const_add w.s).xcons (hasDerivAt_const ..)
  rw [Win.align, pd, fderiv_comp _ ((com_reg _ _ _ _).diff le_top)
    ((w.point_smooth _).diff le_top), ContinuousLinearMap.comp_apply]
  unfold pd at e
  rw [e, ← pd, pd_com_time]
  suffices r : rates.κ • wt rates = X.cons rates.κ rates.b by
    rw [← smul_mul_assoc, r]
    rfl
  have h := Ground.good.pos.ne'
  funext i
  induction i using Fin.cases with
  | zero => simp
  | succ i => simpa [αs] using mul_div_cancel₀ (rates.b i) h

theorem tick (w : ℋ Win) (hx : t.Around (w.event 0)) :
    Ev (pd 1 (t.Φ ∘ w.event) 0 ≤ -(t.r^49)) := by
  have a : ordinary.Dom (v (ψ (w.event 0))) (t.r^80) := by
    have e : Ev (v (ψ (w.event 0)) = 0) := by
      evt [left] with h
      change v (ψ (φ _)) = 0
      rw [h _, w.v_align]; simp
    vdom [e]
  evt [linked, t.ray hx, (t.signs hx a).mono And.right, t.valid hx] with h r s g
  rw [show ψ (w.event 0) = w.align 0 from h.left _] at r s
  have e : pd 1 w.event 0 = (jac φ (w.align 0)).mv (X.cons 1 (wind (w.align 0))) := by
    rw [Win.event, pd, fderiv_comp _ ((h.smooth _).diff (by decide))
      ((w.align_smooth _).diff le_top), ContinuousLinearMap.comp_apply,
      ← pd, align_tick, jac_mv]
  have d : DifferentiableAt ℝ w.event 0 :=
    ((h.smooth _).diff (by decide)).comp _ ((w.align_smooth _).diff le_top)
  have g' : DifferentiableAt ℝ t.Φ (w.event 0) := g.smooth.diff le_top
  rw [Function.comp_def, pd_comp _ g' d]
  change pd 1 w.event 0 ⬝ᵥ t.grad (w.event 0) ≤ _
  rw [e, dotProduct_comm, ← Mat.dot_tp_mv, r.1, X.dot_tail]
  simp only [cov, X.cons_zero, X.tail_cons]
  rw [dotProduct_comm]
  linarith only [s]

/-! ## Escape by a straight lower fence -/

abbrev path [Cur] (y : X 3) := Seam.endpt g t.a.s (y, t.a.p)

def slope [Cur] (x : X 4) :=
  speed (aligned (ψ x)) 0 (t.p x) 0

variable {y : ℋ (X 3)} {u : ℋ ℝ}

omit [Rigged] in
theorem label (hy : Ev (y ∈ t.l.D)) : Seam.Near t.l.b y := by
  refine ⟨1/4, by norm_num, ?_⟩
  evt [hy, t.good.inside] with hy i
  rw [one_div, inv_mul_eq_div]
  exact i hy

theorem rises (hy : Ev (y ∈ t.l.D)) (hw : t.Window (t.path y u)) : Ev (
    HasDerivAt (fun s => v (ψ (t.path y s))) (t.slope (t.path y u)) u ∧
    (|v (ψ (t.path y u))| ≤ 100*t.r^80 → t.r^49 ≤ t.slope (t.path y u))) := by
  have hu : Ev (u ∈ t.l.b.I) := t.through hw
  have ht : Ev (t.path y u ∈ t.l.tube) := by
    evt [hu, hy]; exact ⟨hu, y, hy, rfl⟩
  have hx := t.along hw ht
  apply Ev.and
  swap
  · refine Ev.imp_iff.mpr fun hv => ?_
    unfold slope
    exact (t.signs hx (by vdom [hv])).mono And.left
  have d := t.rich.deriv_endpt (z := (y, t.a.p)) t.good.seam hu (t.label hy) t.good.p_ne
  evt [d, linked, t.ray hx, Rigged.temporal (t.pad_near (t.pad hx))] with d h r tm
  let l := Seam.vel g t.a.s t.a.p (t.path y u)
  change HasDerivAt (t.path y) ((l 0)⁻¹ • l) u at d
  have c := ((h.back _).diff (by decide)).hasFDerivAt.comp_hasDerivAt u d

  have e : vel (aligned (ψ (t.path y u))) 0 (t.p (t.path y u)) 0 = l 0 := by
    rw [← r.2]
    change jac ψ (t.path y u) 0 ⬝ᵥ l = l 0
    rw [(h.flip.chart _).jac_time, dtCov_dot]
  dsimp only [l] at c
  rw [map_smul, ← jac_mv, r.2] at c
  rw [slope, speed, clock_eq tm, e]
  exact (((Axes.coord (1:Fin 4) : X 4 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt u c).sub_const
    (focus 0))

omit [Rigged] in
theorem start (hy : Ev (y ∈ t.l.D)) :
    Ev (-t.r^80 ≤ v (ψ (t.path y t.a.s))) := by
  have hx : t.Pier (t.path y t.a.s) := by
    have d : Ev (X.tail (t.path y t.a.s) ∈ t.l.D) := by
      evt [hy, t.good.seam_tube, t.good.seam] with hy h s
      apply (h _).mp
      have e : X.cons t.l.s (X.tail (t.path y t.a.s)) = t.path y t.a.s :=
        X.cons_tail (t.path y t.a.s)
      rw [e]
      exact ⟨s, y, hy, rfl⟩
    change Ev (dist (X.tail (t.path y t.a.s)) (X.tail t.a.pt) ≤ t.r^100) at d
    have e : Ev (t.path y t.a.s 0 = t.a.pt 0) := Ev.all rfl
    unfold Pier Halo
    vdom [d, chop (t.path y t.a.s) t.a.pt, e]
  have a : Ev (2*t.r^90 ≤ t.r^80) := by dominance only [t.rules]
  vdom [a, t.pier_v hx]

omit [Epoch] [Ground] [Ladder] [Anchored] [Rigged] in
theorem fence {r s u : ℝ} (hr : 0 < r) (hs : 4*r^50 < r^49)
    (hu : r^30/2 ≤ u-s) (hv : u-s ≤ 2*r^30)
    {g d : ℝ → ℝ} (hg : -r^80 ≤ g s)
    (h : ∀ x ∈ Set.Icc s u, HasDerivAt g (d x) x ∧ (|g x| ≤ 100*r^80 → r^49 ≤ d x)) :
    r^80 ≤ g u := by
  let a := 4*r^50
  let f (x : ℝ) := a*(x-s) - r^80
  have hf (x) : HasDerivAt f a x := by
    simpa only [f, mul_one] using (((hasDerivAt_id' x).sub_const s).const_mul a).sub_const (r^80)
  have e : a*r^30 = 4*r^80 := by unfold a; ring

  have p : 0 ≤ a := by unfold a; positivity
  have low : r^80 ≤ f u := by unfold f; price only [hu, e, p]
  refine low.trans (image_le_of_deriv_right_lt_deriv_boundary'
    (fun x _ => (hf x).continuousAt.continuousWithinAt)
    (fun x _ => (hf x).hasDerivWithinAt) (by simpa [f] using hg)
    (fun x hx => (h x hx).1.continuousAt.continuousWithinAt)
    (fun x hx => (h x (Set.Ico_subset_Icc_self hx)).1.hasDerivWithinAt)
    ?_ ⟨by price only [hu, hr], le_rfl⟩)
  intro x hx eq
  apply hs.trans_le
  apply (h x (Set.Ico_subset_Icc_self hx)).2
  rw [← eq]
  unfold f
  price only [p, hx, hv, e]

theorem out (hx : t.Window x) (hu : Ev (t.r^30/2 ≤ x 0 - t.a.pt 0))
    (ht : Ev (x ∈ t.l.tube)) :
    Ev (t.r^80 ≤ v (ψ x)) := by
  have c := t.good.core_tube ht
  let y : ℋ (X 3) := (t.l.coords x).1
  have e : Ev (t.path y (x 0) = x) := t.good.event_coords c
  have hy : Ev (y ∈ t.l.D) := by
    evt [t.good.coords_tube c, ht] with h ht
    exact h.mp ht
  have h : Ev (∀ u ∈ Set.Icc (t.a.pt 0) (x 0),
      HasDerivAt (fun s => v (ψ (t.path y s))) (t.slope (t.path y u)) u ∧
      (|v (ψ (t.path y u))| ≤ 100*t.r^80 → t.r^49 ≤ t.slope (t.path y u))) := by
    refine Ev.forall_imp.mpr fun u hw => t.rises hy ?_
    change Ev (|u-t.a.pt 0| ≤ 2*t.r^30)
    unfold Window at hx
    vdom! [hx, hw]
  have d : Ev (4*t.r^50 < t.r^49) := by dominance only [t.rules]
  evt [t.pos, d, hu, hx, t.start hy, h, e] with p d hu hx a h e
  rw [← e]
  exact fence p d hu (abs_le.mp hx).2 (g := fun s => v (ψ (t.path y s)))
    (d := fun s => t.slope (t.path y s)) a h

theorem escapes : t.Escapes := by
  intro x hx hu ht
  have z := t.out hx hu ht
  have g : ¬ Flat (ψ x) := by
    intro q
    have d : K.Mag 0 (t.r^80) := by dominance only [t.mag]
    vdom [z, d, q.tiny_v]
  have p := t.pad (t.along hx ht)
  refine Ev.not_iff.mpr fun b => ?_
  have h := (t.pad_near p).upper ⟨by norm_num, by norm_num⟩ b g
    (by norm_num : (0.01:ℝ)*25 < 1)
  have d : Ev (t.r^20000 < t.r^80) := by dominance only [t.rules]
  vdom [z, h.1, t.pad_thin p, d]

theorem lamp : Nonempty t.Lamp :=
  t.result (t.bright (fun w _ => t.tick w)) t.escapes

end Ferry
end

-- end internal

open Ep (rimTail) -- internal

/-- Regular launch for detachment (EDrop). -/
public theorem light : Usually (Ground → Ladder → Anchored → Rigged → CanLight) := /-impl-/ by
  filter_upwards [Path.stripClear] with e h
  intro _ _ _ _
  refine ⟨rimTail, ⟨rims.tailPos.and ?_, rims.tailMag.2⟩, fun _ t ht => Ferry.lamp ⟨t, ht, h⟩⟩
  dominance only [small_tail]

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop
