module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcJetOp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoWitnessDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts

/-!
# Scalar witness as smooth function of the metric jet

The witness readings and their coordinate Jacobian cost ≤10 and ≤11 metric
derivatives respectively. Linearized readings are given by an order-10
differential operator (`linWit_coeff`). Differentiation along paths of metrics.
Ordinary continuity, persistence at nondegenerate jets.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped Est
open Filter Topology
open scoped Accelerate FastAdditive

/-! ## Jet orders -/

local notation "Ω" d:max => Set.ofPred (fun A : Mat d => Mat.det A ≠ 0)

section Geometry

variable {d m : ℕ}

attribute [local est] CAt.matInv CAt.trace CAt.pair

theorem christ_jet : IsJetOp 1 (Ω d) christ := by
  have h : IsJetOp 0 (Ω d) (fun g : X d → Mat d => g) := .field Mat.isOpen_det
  refine h.grad.postField (fun p k i j => ∑ l, p.1.inv k l *
    (p.2 i j l + p.2 j i l - p.2 l i j) / 2) ?_
  intro p hp
  change p.1.det ≠ 0 at hp
  est

theorem curvature_jet : IsJetOp 2 (Ω d) (fun g => curvature (christ g)) := by
  refine ((christ_jet.up (by decide)).pair christ_jet.grad).post
    (fun p a b i j => p.2 i a j b - p.2 j a i b +
      ∑ c, (p.1 a i c * p.1 c j b - p.1 a j c * p.1 c i b)) ?_
  intro p
  est

theorem riem_jet : IsJetOp 2 (Ω d) riem := by
  refine curvature_jet.postField (fun p a b i j => ∑ c, p.1 a c * p.2 c b i j) ?_
  intro p _
  est

theorem ric_jet : IsJetOp 2 (Ω d) ric := by
  refine curvature_jet.post (fun p i j => ∑ k, p k i k j) ?_
  intro p
  est

theorem scal_jet : IsJetOp 2 (Ω d) scal := by
  refine ric_jet.postField (fun p => p.1.trace p.2) ?_
  intro p hp
  change p.1.det ≠ 0 at hp
  est

theorem kretsch_jet : IsJetOp 2 (Ω d) kretsch := by
  refine riem_jet.postField (fun p => p.1.pair4 p.2 p.2) ?_
  intro p hp
  change p.1.det ≠ 0 at hp
  dsimp only [Mat.pair4]
  est

theorem box_jet {S : (X d → Mat d) → X d → ℝ} (h : IsJetOp m (Ω d) S) :
    IsJetOp (m+2) (Ω d) (fun g => box g (S g)) := by
  have h2 : IsJetOp (m+2) (Ω d) (fun g x (i j : Fin d) => pd i (pd j (S g)) x) :=
    .pi h.isOpen fun i => .pi h.isOpen fun j => (h.pd j).pd i
  refine ((h2.pair (christ_jet.up (by omega))).pair (h.grad.up (Nat.le_succ _))).postField
    (fun p => p.1.trace (fun i j => p.2.1.1 i j - ∑ k, p.2.1.2 k i j * p.2.2 k)) ?_
  intro p hp
  change p.1.det ≠ 0 at hp
  est

theorem box_iterate_jet {S : (X d → Mat d) → X d → ℝ} (h : IsJetOp m (Ω d) S) (a : ℕ) :
    IsJetOp (m+2*a) (Ω d) (fun g => (box g)^[a] (S g)) := by
  induction a with
  | zero => exact h
  | succ a ih =>
    simpa only [Function.iterate_succ_apply', Nat.mul_succ, ← Nat.add_assoc] using box_jet ih

end Geometry

/-- The readings are a smooth function of the metric 10-jet. -/
theorem witScalars_jet (b : Bool) : IsJetOp 10 (Ω 4) (witScalars b) := by
  have h : IsJetOp 2 (Ω 4) (fun g => if b then kretsch g else scal g) := by
    cases b
    · exact scal_jet
    · exact kretsch_jet
  exact .pi h.isOpen (fun a => (box_iterate_jet h a.val).up (by omega))

theorem witJac_jet (b : Bool) : IsJetOp 11 (Ω 4) (witJac b) :=
  (witScalars_jet b).grad.post (fun p a i => p i a) (by intro p; est)

theorem witWeight_jet (b : Bool) : IsJetOp 10 (Ω 4) (witWeight b) :=
  (witScalars_jet b).post (fun p a => -(witPower b a : ℝ) * p a) (by intro p; est)

theorem witMat_jet : IsJetOp 11 (Ω 4) witMat :=
  (((witWeight_jet true).up (by decide)).pair (witJac_jet true)).post
    (fun p a => X.cons (p.1 a) (p.2 a)) (by intro p; est)

variable {g h k : X 4 → Mat 4} {x : X 4}

theorem witScalars_cAt (b : Bool) {n : ℕ∞} (hg : CAt (n + 10) g x) (hx : (g x).det ≠ 0) :
    CAt n (witScalars b g) x :=
  (witScalars_jet b).cAt hg hx

theorem witJac_cAt (b : Bool) {n : ℕ∞} (hg : CAt (n + 11) g x) (hx : (g x).det ≠ 0) :
    CAt n (witJac b g) x :=
  (witJac_jet b).cAt hg hx

theorem witMat_cAt {n : ℕ∞} (hg : CAt (n + 11) g x) (hx : (g x).det ≠ 0) :
    CAt n (witMat g) x :=
  witMat_jet.cAt hg hx

/-! ## First variation -/

/-- Coefficient linear map indexed by derivatives through order 10.
A smooth function of the metric jet (which also goes through order 10). -/
def witCoeff (b : Bool) (j : Tape (Fin 4) (Mat 4) 10) :
    Tape (Fin 4) (Mat 4) 10 →L[ℝ] X 5 :=
  fderiv ℝ (witScalars_jet b).lift j

theorem witCoeff_cAt (b : Bool) {j : Tape (Fin 4) (Mat 4) 10} (hj : j.value.det ≠ 0) :
    CAt ⊤ (witCoeff b) j :=
  ((witScalars_jet b).reg hj).fderiv_c le_top

theorem linWit_coeff (b : Bool) (hg : CAt 10 g x) (hx : (g x).det ≠ 0) (hh : CAt 10 h x) :
    linWit b g h x = witCoeff b (tape 10 g x) (tape 10 h x) :=
  ((witScalars_jet b).hasDeriv hg hx hh).deriv

theorem linWit_eventually_coeff (b : Bool) (hg : CAt 10 g x) (hx : (g x).det ≠ 0)
    (hh : CAt 10 h x) :
    linWit b g h =ᶠ[𝓝 x] fun y => witCoeff b (tape 10 g y) (tape 10 h y) := by
  filter_upwards [hg.ev (by decide), hh.ev (by decide),
    hg.continuousAt (Mat.isOpen_det.mem_nhds hx)]
  exact fun _ hg hh hx => linWit_coeff _ hg hx hh

theorem linWit_cAt (b : Bool) {n : ℕ∞} (hg : CAt (n + 10) g x)
    (hx : (g x).det ≠ 0) (hh : CAt (n + 10) h x) :
    CAt n (linWit b g h) x := by
  have hc := witCoeff_cAt b (j := tape 10 g x) hx
  exact (((hc.lower le_top).chain (hg.tape 10 le_rfl)).clm_apply
    (hh.tape 10 le_rfl)).congr_of_eventuallyEq
    (linWit_eventually_coeff _ (hg.lower le_add_self) hx (hh.lower le_add_self))

theorem linWit_add (b : Bool) (hg : CAt 10 g x) (hx : (g x).det ≠ 0)
    (hh : CAt 10 h x) (hk : CAt 10 k x) :
    linWit b g (h + k) x = linWit b g h x + linWit b g k x := by
  change linWit b g (fun y => h y + k y) x = _
  rw [linWit_coeff _ hg hx (hh.add hk), linWit_coeff _ hg hx hh, linWit_coeff _ hg hx hk,
    ← map_add, ← tape_add hh hk]

theorem linWit_smul (b : Bool) (hg : CAt 10 g x) (hx : (g x).det ≠ 0)
    (hh : CAt 10 h x) (c : ℝ) :
    linWit b g (c • h) x = c • linWit b g h x := by
  change linWit b g (fun y => c • h y) x = _
  have hs : CAt 10 (fun y => c • h y) x := (CAt.const c).smul hh
  rw [linWit_coeff _ hg hx hs, linWit_coeff _ hg hx hh,
    tape_smul _ hh, map_smul]

section Variation
variable {u : ℝ → X 4 → Mat 4} {s : ℝ}

/-- Differentiate along a smooth path of metrics. -/
theorem pd_witScalars (b : Bool) (hu : CAt 11 (Function.uncurry u) (s, x))
    (hx : (u s x).det ≠ 0) :
    pd () (fun t => witScalars b (u t) x) s =
      linWit b (u s) (fun y => pd () (fun t => u t y) s) x := by
  have hg : CAt 10 (u s) x := hu.right.lower (by decide)
  have hh : CAt 10 (fun y => pd () (fun t => u t y) s) x :=
    (hu.pd_fst () le_rfl).right
  rw [linWit_coeff _ hg hx hh]
  exact (witScalars_jet b).pd_family () hu hx

theorem pd_witJac (b : Bool) (hu : CAt 12 (Function.uncurry u) (s, x))
    (hx : (u s x).det ≠ 0) (a : Fin 5) (i : Fin 4) :
    pd () (fun t => witJac b (u t) x a i) s =
      pd i (linWit b (u s) (fun y => pd () (fun t => u t y) s)) x a := by
  let J (t : ℝ) := witScalars b (u t)
  have hJ : CAt 2 (Function.uncurry J) (s, x) :=
    (witScalars_jet b).cAt_family hu hx
  have hp : CAt 1 (fun t => pd i (J t) x) s := (hJ.pd_snd i le_rfl).left
  change pd () (fun t => pd i (J t) x a) _ = _
  rw [pd_apply _ hp.diff1]
  refine congrFun ((pd_interchange J hJ () i).trans (pd_congr i ?_)) a
  have h : Tendsto (fun y => (s, y)) (𝓝 x) (𝓝 (s, x)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [h.eventually (hu.ev (by decide)),
    h.eventually (hu.continuousAt (Mat.isOpen_det.mem_nhds hx))] with y hy hxy
  exact pd_witScalars b (hy.lower (by decide)) hxy

end Variation

/-! ## Rank and persistence -/

theorem HasWit.mv_injective {b : Bool} (hw : HasWit b g x) :
    Function.Injective (witJac b g x).mv := by
  obtain ⟨L, hL⟩ := hw
  intro v w h
  replace h := congrArg L.mv h
  rwa [← Mat.mm_mv, ← Mat.mm_mv, hL, Mat.one_mv, Mat.one_mv] at h

theorem hasWit_of_det (h : (witMat g x).det ≠ 0) : HasWit true g x := by
  refine ⟨fun i => (witMat g x).inv i.succ, ?_⟩
  funext i j
  have e := congrFun (congrFun (Mat.inv_mm_self h) i.succ) j.succ
  simpa [Mat.mm, witMat, Mat.one] using e

theorem HasWitness.hasWit (hw : HasWitness g x) : HasWit true g x :=
  hasWit_of_det hw.2

theorem HasWit.eventually {b : Bool} (hw : HasWit b g x)
    (hg : CAt 11 g x) (hx : (g x).det ≠ 0) :
    ∀ᶠ y in 𝓝 x, HasWit b g y := by
  obtain ⟨L, hL⟩ := hw
  have hc : CAt 0 (fun y => (L.mm (witJac b g y)).det) x :=
    ((CAt.const L).mm (witJac_cAt b (by simpa) hx)).det
  filter_upwards [hc.continuousAt.eventually_ne (show _ ≠ 0 by simp [hL])] with y hy
  exact ⟨(L.mm (witJac b g y)).inv.mm L,
    (Mat.mm_assoc ..).trans (Mat.inv_mm_self hy)⟩

theorem HasWitness.eventually (hw : HasWitness g x)
    (hg : CAt 11 g x) (hx : (g x).det ≠ 0) :
    ∀ᶠ y in 𝓝 x, HasWitness g y := by
  have hc : CAt 0 (kretsch g) x := kretsch_jet.cAt (hg.lower (by decide)) hx
  have hd : CAt 0 (witMat g) x := witMat_cAt (by simpa) hx
  exact (hc.continuousAt.eventually_ne hw.1).and (hd.det.continuousAt.eventually_ne hw.2)

/-- Gauge nondegeneracy locus on the metric jet space (doesn't ask for
nonzero Kretschmann). -/
@[expose] def witOpen : Set (Tape (Fin 4) (Mat 4) 11) :=
  {j | j.value.det ≠ 0 ∧ (witMat_jet.lift j).det ≠ 0}

theorem isOpen_witOpen : IsOpen witOpen := by
  apply isOpen_iff_mem_nhds.mpr
  intro j hj
  exact ((Tape.cAt_value (k := 0) j).det.continuousAt.eventually_ne hj.1).and
    ((witMat_jet.reg hj.1).det.continuousAt.eventually_ne hj.2)

theorem tape_mem_witOpen (hg : CAt 11 g x) (hx : (g x).det ≠ 0) :
    tape 11 g x ∈ witOpen ↔ (witMat g x).det ≠ 0 := by
  simp [witOpen, hx, witMat_jet.lift_tape hg hx]

/-! ## Witness gauge

Physical metrics. Canon.1. Use the raw witness readings to fix *both*
the chart and a scale. As the scale action is by a **constant**, use
the solved scale variation at the center. On the regular patch, the canonical
reading variation lies in the span of the scaling column; at the
center it vanishes.
-/

/-- Gauge solve, scale in coordinate zero, chart vector in the other four. -/
@[expose] def witGauge (g h : X 4 → Mat 4) (x : X 4) : X 5 :=
  -(witMat g x).inv.mv (linWit true g h x)

@[expose] def witScale (g h : X 4 → Mat 4) (x : X 4) : ℝ :=
  witGauge g h x 0

@[expose] def witChart (g h : X 4 → Mat 4) (x : X 4) : X 4 :=
  X.tail (witGauge g h x)

/-- Gauge-fixed representative at a center. -/
@[expose] def witCanonical (g h : X 4 → Mat 4) (center : X 4) : X 4 → Mat 4 :=
  h + lie (witChart g h) g + witScale g h center • g

theorem witMat_mv_cons (g : X 4 → Mat 4) (x : X 4) (s : ℝ) (v : X 4) :
    (witMat g x).mv (X.cons s v) =
      s • witWeight true g x + (witJac true g x).mv v := by
  funext i
  simp [witMat, Mat.mv, Fin.sum_univ_succ, mul_comm s]

theorem witGauge_cAt {n : ℕ∞} (hg : CAt (n + 11) g x)
    (hx : (g x).det ≠ 0) (hw : (witMat g x).det ≠ 0) (hh : CAt (n + 10) h x) :
    CAt n (witGauge g h) x :=
  (((witMat_cAt hg hx).matInv hw).mv
    (linWit_cAt _ (hg.lower (add_le_add le_rfl (by decide))) hx hh)).neg

theorem witChart_cAt {n : ℕ∞} (hg : CAt (n + 11) g x)
    (hx : (g x).det ≠ 0) (hw : (witMat g x).det ≠ 0) (hh : CAt (n + 10) h x) :
    CAt n (witChart g h) x :=
  (witGauge_cAt hg hx hw hh).clm (X.tailL _)

/-! ## Convergence -/

theorem IsJetOp.cv
    {E F G ι : Type} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {n : ℕ} {U : Set F} {P : (E → F) → E → G}
    (h : IsJetOp n U P) {f : ℋ (E → F)} {x : ℋ E} {g : E → F} {y : E}
    {k : ℕ∞} (hc : CvJet k f x g y) (hk : (n : ℕ∞) ≤ k) (hy : g y ∈ U) :
    Cv (P f x) (P g y) := by
  have ht : Cv (tape n f x) (tape n g y) :=
    tendsto_pi_nhds.mpr fun w => hc.cv _ ((Nat.cast_le.mpr w.property).trans hk)
  rw [← h.lift_tape (hc.reg.lower hk) hy]
  apply ((h.reg (j := tape n g y) hy).continuousAt.tendsto.comp ht).congr'
  change Ev (h.lift (tape n f x) = P f x)
  have hx : Ev (f x ∈ U) := hc.val (h.isOpen.mem_nhds hy)
  evt [hx, hc.uc n hk] with hx hf
  exact h.lift_tape hf hx

theorem CvJet.cv_kretsch {d : ℕ} {g : X d → Mat d} {x : X d}
    {f : ℋ (X d → Mat d)} {y : ℋ (X d)}
    (h : CvJet 2 f y g x) (hx : (g x).det ≠ 0) :
    Cv (kretsch f y) (kretsch g x) :=
  kretsch_jet.cv h le_rfl hx

theorem CvJet.hasWitness {f : ℋ (X 4 → Mat 4)} {y : ℋ (X 4)}
    (h : CvJet 11 f y g x) (hx : (g x).det ≠ 0) (hw : HasWitness g x) :
    Ev (HasWitness f y) := by
  have hK := kretsch_jet.cv h (by decide) hx
  have hM := Mat.continuous_det.continuousAt.tendsto.comp (witMat_jet.cv h le_rfl hx)
  have hKe := hK.eventually (eventually_ne_nhds hw.1)
  have hMe := hM.eventually (eventually_ne_nhds hw.2)
  dsimp only [Function.comp_apply] at hMe
  exact hKe.and hMe

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
