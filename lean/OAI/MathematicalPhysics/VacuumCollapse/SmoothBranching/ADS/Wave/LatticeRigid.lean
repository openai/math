module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeColumns
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeClosure
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeTies
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MemWard
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.LatticeFace

/-!
# Rigidity from triangular column tests at the layout

Reflecting proof, cf. ADS imech, iprice. At solutions, symmetry Ward
identities test packet-equation columns. We show near the layout those
tests are jointly injective, even with arbitrarily small satellite
amplitudes and core tilts. Use divided phase tests; and for the rotation
row, work with a corrected generator carrying the small tilt factor.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open ZoomCalc

section
variable {E : Type} [Prices E] {x : E}

/-- A price bootstrap with optional cap. -/
theorem ratchet {r} (h : Price r x) {p} (step : ∀ q, Price q x → Price (min p (q+1)) x) :
    Price p x := by
  obtain ⟨n, hn⟩ := exists_nat_gt (p-r)
  suffices g : ∀ m : ℕ, Price (min p (r+m)) x from
    (g n).mono (le_min le_rfl (by linarith))
  intro m
  induction m with
  | zero => exact h.mono (by simp)
  | succ m hm =>
    refine (step _ hm).mono ?_
    rw [← min_add_add_right, Nat.cast_succ]
    exact le_min (min_le_left ..) (le_min ((min_le_left ..).trans (by linarith))
      ((min_le_right ..).trans (by linarith)))

end

variable [Request] [Design] [Block] [Loom]
section
variable [Loft] [LoftLaws]

namespace Rig

open Sh Degree.PairTheory
local notation "X₀" => Loft.o.X

def clock (i) := Sheaf.rTime 0 (X₀ i)

def cw (i) := Sheaf.whirl (Loft.wind i) (X₀ i)

/-- Triangularity at the layout, uniform in occupation parameters. -/
structure Triangular (x : Sh) (i : Site) : Prop where
  phase (j) : (Loft.tray i).flag j ≠ 0 →
    x.ph i j = phaseTap (x.lam i) (x.cols i) (X₀ i) j
  time : x.t i = budPair (x.lam i) (x.cols i - x.phPart i) (clock i)
  spin : Loft.tilt i ≠ 0 →
    Loft.tilt i * x.k i = budPair (x.lam i) (x.cols i - x.phPart i) (cw i)

structure Bundle (x : Sh) (i : Site) : Prop extends Triangular x i where
  plain : Sheaf.Plain (X₀ i)
  plainX : Sheaf.Plain (x.X i)
  plainCols : Sheaf.Plain (x.cols i)
  plainPart : Sheaf.Plain (x.phPart i)
  seed : Price (-c 42) (x.cols i)
  lam : Price 0 (x.lam i)
  price : Price (-c 40) (X₀ i)
  dist : Price hullSize (x.X i - X₀ i)

variable [FitTheory] {x : Sh} {p q r : ℝ} {i : Site}

theorem bundle {ext} (hx : Safe ext r x) (h : Triangular x i) : Bundle x i := by
  have px : Price (-c 40) x := by
    rw [← sub_add_cancel x Loft.o]
    exact (hx.small.mono (by price [])).add LoftLaws.regular.price
  have hb := LoftLaws.buffered hx.tier ext
  refine
    { toTriangular := h
      plain := (LoftLaws.regular.fits.X.site i).plain (LoftLaws.buffered base_mem_acres false i)
      plainX := (hx.fits.X.site i).plain (hb i)
      plainCols := ((hx.fits.cols hx.tier).site i).plain (hb i)
      plainPart := ((hx.fits.phPart hx.tier).site i).plain (hb i)
      seed := (price_cols px i).mono (by price [])
      lam := ?_
      price := eye_X.price LoftLaws.regular.price i
      dist := eye_X.price hx.small i }
  have : Price hullSize (x.lam - Loft.o.lam) := eye_lam.price hx.small
  rw [LoftLaws.lam, sub_zero] at this
  exact (this i).mono (by price [])

variable [Degree.PairTheory]
variable (h : Bundle x i)
include h

omit [LoftLaws] in
theorem ph_step (hp : Price p (x.cols i)) (hq : q ≤ p+c 49)
    (test : ∀ j, Price q (phaseTap (x.lam i) (x.cols i) (x.X i) j)) (j)
    (hj : (Loft.tray i).flag j ≠ 0) :
    Price q (x.ph i j) := by
  have pd := price_phaseTap h.plainCols (h.plainX.sub h.plain) hp h.dist h.lam j
  rw [phaseTap_bilinear.sub_right] at pd
  rw [h.phase _ hj]
  simpa only [sub_sub_self] using (test j).sub (pd.mono (by price [hq]))

/-- Pure phase specialization (no vacancy constraint on the coefficients). -/
theorem pure (ht : x.t i = 0) (hk : x.k i = 0)
    (test : ∀ j, Price q (phaseTap (x.lam i) (x.cols i) (x.X i) j)) :
    Price (q-c 49) (x.cols i) := by
  apply ratchet h.seed
  intro p hp
  let r := min (q-(c 49 : ℝ)) (p+1)
  have hr : r ≤ q-c 49 := min_le_left ..
  have hr' : r ≤ p+1 := min_le_right ..
  have step := ph_step h hp (q := r+c 40) (by price [hr'])
    (fun j => (test j).mono (by price [hr]))
  rw [cols_eq, ht, hk, zero_smul, zero_smul, zero_add, zero_add]
  simpa only [add_sub_cancel_right] using price_phPart step

omit [LoftLaws] in
theorem readout (hp : Price p (x.cols i)) (hpart : Price (p+c 48) (x.phPart i))
    {obs probe : Sheaf}
    (test : budPair (x.lam i) (x.cols i) obs = 0)
    (ho : obs.Plain) (hg : probe.Plain)
    (pg : Price (-c 42) probe) (pd : Price (c 48) (obs - probe)) :
    Price (p+c 47) (budPair (x.lam i) (x.cols i - x.phPart i) probe) := by
  have b := price_budPair h.plainCols (ho.sub hg) hp pd h.lam
  rw [budPair_bilinear.sub_right, test, zero_sub] at b
  have b := b.neg
  rw [neg_neg] at b
  rw [budPair_bilinear.sub_left]
  exact (b.mono (by price [])).sub
    ((price_budPair h.plainPart hg hpart pg h.lam).mono (by price []))

open Sheaf

omit [LoftLaws] in
theorem time_step (hp : Price p (x.cols i)) (hpart : Price (p+c 48) (x.phPart i))
    {u} (hu : Price hullSize u)
    (test : budPair (x.lam i) (x.cols i) (rTime u (x.X i)) = 0) :
    Price (p+c 47) (x.t i) := by
  rw [h.time]
  apply readout h hp hpart test (h.plainX.retain.time _) (h.plain.retain.time _)
  · exact ((h.plain.actions h.price).time .zero).mono (by price [])
  have hp := h.plainX.sub h.plain
  rw [← sub_add_cancel (x.X i) (X₀ i), (linear_rTime u).add hp h.plain, add_sub_assoc]
  exact (((hp.actions h.dist).time (hu.mono (by price []))).mono (by price [])).add
    (((h.plain.actions h.price).timeDiff hu).mono (by price []))

omit [Degree.PairTheory] h [LoftLaws] [Loft] in
theorem vibrating {a} {y : Sheaf} (hy : y.Plain) : (whirl a y).Plain :=
  (hy.retain.spin _).add (hy.retain.freq _)

omit [Degree.PairTheory] h [LoftLaws] [Loft] in
theorem shake {a} {y z : Sheaf} (hy : y.Plain) (hz : z.Plain) :
    whirl a (y-z) = whirl a y - whirl a z := by
  apply eq_sub_of_add_eq
  unfold whirl
  rw [add_add_add_comm, ← (linear_rTurn _).add (hy.sub hz) hz, ← rPhase_add,
    sub_add_cancel]

variable [KPolarAPI] [ArcTheory]

theorem spin_step (hp : Price p (x.cols i)) (hpart : Price (p+c 48) (x.phPart i))
    (hs : Loft.tilt i ≠ 0)
    (tip : Tilt hullSize (Loft.tilt i) (Loft.wind i) (x.X i - X₀ i))
    (test : budPair (x.lam i) (x.cols i) (whirl (Loft.wind i) (x.X i)) = 0) :
    Price (p+c 47) (x.k i) := by
  have hw := LoftLaws.wind_price i
  have hw' : 100 ≤ (c 40 : ℝ) := by price []
  rw [← inv_mul_cancel_left₀ hs (x.k i), h.spin hs, ← budPair_bilinear.smul_right]
  apply readout h hp hpart (obs := (Loft.tilt i)⁻¹ • whirl (Loft.wind i) (x.X i))
  · rw [budPair_bilinear.smul_right, test, mul_zero]
  · exact (vibrating h.plainX).smul _
  · exact (vibrating h.plain).smul _
  · exact ((priceTilt_iff hs).1
      ((LoftLaws.regular.tip i).whirl h.plain hw hw')).mono (by price [])
  rw [← smul_sub, cw, ← shake h.plainX h.plain]
  exact ((priceTilt_iff hs).1
    (tip.whirl (h.plainX.sub h.plain) hw hw')).mono (by price [])

theorem vanishing [HullLaw] (hx : Coast r x) {u} (hu : Price hullSize u)
    (phase : ∀ j, phaseTap (x.lam i) (x.cols i) (x.X i) j = 0)
    (time : budPair (x.lam i) (x.cols i) (rTime u (x.X i)) = 0)
    (spin : budPair (x.lam i) (x.cols i) (rTurn axisZ (x.X i)) = 0) :
    x.t i = 0 ∧ x.k i = 0 ∧ x.ph i = 0 := by
  have S : budPair (x.lam i) (x.cols i) (whirl (Loft.wind i) (x.X i)) = 0 := by
    have e : arr3 0 0 1 = axisZ := by ext j; fin_cases j <;> rfl
    rw [whirl, e, budPair_bilinear.add_right, spin, zero_add]
    exact budPair_rPhase_eq_zero phase _
  have step (p : ℝ) (hp : Price p (x.cols i)) :
      Price (p+c 47) (x.t i) ∧ Price (p+c 47) (x.k i) ∧ Price (p+c 47) (x.ph i) := by
    have pp := ph_step h hp le_rfl (fun j => by rw [phase]; exact .zero)
    have hp' : Price (p+c 48) (x.phPart i) := (price_phPart pp).mono (by price [])
    refine ⟨time_step h hp hp' hu time, ?_, ?_⟩
    · by_cases hs : Loft.tilt i = 0
      · have g := hx.self_regular.tilt i
        rw [hs, priceTilt_zero_iff] at g
        rw [g]; exact .zero
      exact spin_step h hp hp' hs (hx.regular.tip i) S
    intro j
    by_cases hj : (Loft.tray i).flag j = 0
    · rw [hx.self_regular.vacant i j hj]; exact .zero
    exact (pp j hj).mono (by price [])
  have all (p : ℝ) : Price p (x.cols i) := ratchet h.seed fun q hq =>
    let ⟨ht,hk,hph⟩ := step q hq
    (price_cols_at ht hk hph).mono ((min_le_right ..).trans (by price []))
  have g (p : ℝ) := step p (all p)
  have le (p : ℝ) : p ≤ p+c 47 := by price []
  exact ⟨zero_of_price (fun p => (g p).1.mono (le _)),
    zero_of_price (fun p => (g p).2.1.mono (le _)),
    zero_of_price (fun p => (g p).2.2.mono (le _))⟩

omit h in
theorem law [HullLaw] (g : ∀ x i, Triangular x i) : ColumnLaw where
  phase hx ht hk test i :=
    pure (bundle hx (g _ i)) (congrFun ht i) (congrFun hk i) (test i)
  rigid hx _ hu phase time spin :=
    let v i := vanishing (bundle hx.safe (g _ i)) hx (hu i) (phase i) (time i) (spin i)
    ⟨funext (fun i => (v i).1), funext (fun i => (v i).2.1), funext (fun i => (v i).2.2)⟩

end Rig

end
namespace Rig

open Mem Mem.Stem

section
variable {s : Stem} {j : Clr} {y : Sheaf}

theorem car_int (j : Clr) : IntWord (car j) := by
  intro k
  by_cases hk : k = j
  · subst k; simp [car]
  · simp only [car, Pi.single_eq_of_ne hk]; exact .zero

theorem degree (j : Clr) : satDeg (car j) = if j = 0 then 1 else 0 := by
  split
  · subst j; rw [satDeg_eq_one]; simpa [car] using not_half_int_one
  · rename_i h
    simp [car, Ne.symm h]

def One (j : Clr) (y : Sheaf) : Prop :=
  ∀ w, w ≠ car j → y w = 0

theorem geo (k) : One 1 (s.geoCol 1 k) := by
  intro w hw
  unfold Stem.geoCol
  split
  · exact Pi.single_eq_of_ne hw _
  · rfl

theorem ph : One j (s.phCol j) := by
  intro w hw
  unfold Stem.phCol
  split
  · exact Pi.single_eq_of_ne hw _
  · rfl

variable [IntegrationTheory]

theorem tap (hy : One j y) (a b z k) :
    phaseTap a y z k = phaseTap b y z k := by
  have eq (w : Word) (_ : IntWord w) (hw : w ≠ car j) : y w = 0 ∨ z w = 0 :=
    Or.inl (hy w hw)
  rw [phaseTap_single _ (car_int j) k eq, phaseTap_single _ (car_int j) k eq, degree]
  by_cases e : k = j
  · subst k; simp
  · simp [car, e]

theorem pair (hy : One 1 y) (a b z) :
    budPair a y z = budPair b y z := by
  have eq (w : Word) (_ : IntWord w) (hw : w ≠ car 1) : y w = 0 ∨ z w = 0 :=
    Or.inl (hy w hw)
  rw [budPair_single _ (car_int 1) eq, budPair_single _ (car_int 1) eq,
    degree, ite_eq_right, pow_zero, pow_zero]
  intro h
  have e := congrArg Fin.val h
  change 1 % Loom.nclr = 0 at e
  rw [Nat.mod_eq_of_lt ((by decide : 1<8).trans_le Loom.nclr_ge)] at e
  contradiction

end

open Sh WGeo

variable [Book] [Vapor] [Loft] [Through] [Prime] [Palette] [Script] [Lock.Foundry]
variable [hl : LoftLinks]
include hl

theorem triangle [IntegrationTheory] [WardLaw] (x : Sh) (i : Site) :
    Triangular x i := by
  have hr := (LoftLinks.perfect base_mem_acres i).toReady
  have h := WardLaw.tests hr (le_refl _)
  let s := Loft.stem i
  have gg (k a j) : phaseTap a (s.geoCol 1 k) s.X j = 0 :=
    (tap (geo _) a s.lam _ _).trans (h.geoCol_phase ..)
  have ec : x.cols i - x.phPart i =
      x.t i • s.geoCol 1 0 + x.k i • s.geoCol 1 2 := by
    rw [cols_eq, add_sub_cancel_right, LoftLinks.timeCol, LoftLinks.tiltCol]
  constructor
  · intro j hj
    have pp (k a) : phaseTap a (Loft.phCol i k) s.X j = if k = j then 1 else 0 := by
      rw [LoftLinks.phCol]
      by_cases hk : s.Active k
      · exact (tap ph a s.lam _ _).trans (h.phCol_phase hk j)
      change phaseTap a (s.phCol k) s.X j = _
      rw [Stem.phCol, ite_eq_right hk, phaseTap_bilinear.zero_left, ite_eq_right]
      intro e; subst k; exact hk hj
    change x.ph i j = phaseTap (x.lam i) (x.cols i) s.X j
    rw [← sub_add_cancel (x.cols i) (x.phPart i), ec]
    simp only [phaseTap_bilinear.add_left, phPart, phaseTap_bilinear.sum_left,
      phaseTap_bilinear.smul_left, gg, pp]
    simp
  · have unit (k a) : budPair a (s.geoCol 1 k) (clock i) = arr4 1 0 0 0 k :=
      (pair (geo _) a s.lam _).trans (h.time hr.pin_one k)
    rw [ec]
    simp [budPair_bilinear.add_left, budPair_bilinear.smul_left, unit]
  intro ht
  have hi : i ≠ 0 := fun e => ht (by rw [e, LoftLinks.tilt_zero])
  let v : Fin 3 → K := arr3 0 0 1
  have dot : v ⬝ᵥ s.body 0 = Loft.tilt i := by
    have e := (LoftLinks.run hi).vertical 0
    unfold s
    rw [LoftLinks.ordinary hi, LoftLinks.tilt hi]
    simpa [v, dotProduct, Fin.sum_univ_three] using e
  have unit (k a) : budPair a (s.geoCol 1 k) (cw i) =
      arr4 0 0 (v ⬝ᵥ s.body 0) (v ⬝ᵥ s.body 1) k := by
    have zz := budPair_rPhase_eq_zero (gg k a) (Loft.wind i)
    change budPair a (s.geoCol 1 k) (s.X.whirl (Loft.wind i)) = _
    rw [Sheaf.whirl, budPair_bilinear.add_right, zz, add_zero]
    exact (pair (geo _) a s.lam _).trans (h.turn hr.pin_one k v)
  rw [ec]
  simp [budPair_bilinear.add_left, budPair_bilinear.smul_left, unit, dot, mul_comm]

public theorem makeColumnLaw
    [IntegrationTheory] [WardLaw] [LoftLaws] [HullLaw] [FitTheory]
    [Degree.PairTheory] [KPolarAPI] [ArcTheory] : ColumnLaw :=
  law triangle

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Rig.makeColumnLaw

end Rig

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
