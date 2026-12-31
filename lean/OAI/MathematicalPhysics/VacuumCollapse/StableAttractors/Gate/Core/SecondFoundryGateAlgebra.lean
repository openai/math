module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gate.Core.SecondFoundryGateCore
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTapeFacts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCholesky
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gate.SecondFoundryGate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gate.SecondFoundryGate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Gate algebra

Core of the metric-jet variant of Foundry.2.
Normalized triangular algorithm (shared by `Strike`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gate.Core

open scoped Accelerate FastAdditive

noncomputable section

set_option autoImplicit false

open scoped TensRing

/-!
## Linear algebra of residuals

At each order of the metric jet take the Euclidean projection onto the
infinitesimal chart ambiguity (`gaugeProj` is the chart coefficient for
that projection). The remaining residual is completely measured by linear
Ricci and `sense`, and satisfies a radial condition. In particular there
is no residual at order one.

The `L`/`CL` suffixes are linear / continuous linear bundling of raw
formulas.
-/

public def idx (d : ℕ) : Fin (rank d) ≃ Coord d :=
  (Fintype.equivFin _).symm

@[expose] public section

variable {k : ℕ}

abbrev η : Mat 4 := mink 3

theorem η_symm : η.Symm := (temporal_mink 3).lorentz.symm

theorem η_det : η.det ≠ 0 := by rw [mink_det]; norm_num

theorem pair_comm (h p : H k) : pair h p = pair p h := by
  unfold pair
  tens_ring

theorem pair_add (h g p : H k) : pair (h + g) p = pair h p + pair g p := by
  simp only [pair, Pi.add_apply]
  tens_ring

theorem pair_smul (c : ℝ) (h p : H k) : pair (c • h) p = c • pair h p := by
  simp only [pair, Pi.smul_apply]
  tens_ring

def pairL (p : H k) : H k →ₗ[ℝ] ℝ where
  toFun h := pair h p
  map_add' _ _ := pair_add ..
  map_smul' _ _ := pair_smul ..

theorem pair_sub (h g p : H k) : pair (h - g) p = pair h p - pair g p :=
  (pairL p).map_sub h g

theorem zero_of_pair {h : H k} (hh : pair h h = 0) : h = 0 := by
  funext a i j
  have e : ∑ p : (Fin k → I) × I × I,
      h p.1 p.2.1 p.2.2 * h p.1 p.2.1 p.2.2 = 0 := by
    simpa only [Fintype.sum_prod_type, pair] using hh
  exact mul_self_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => mul_self_nonneg _)).mp e
      (a, i, j) (Finset.mem_univ _))

/-- Any injective field of gauge parameters admits linear orthogonal projection. -/
private theorem project_exists {V : Type} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (L : V →ₗ[ℝ] H k) (hL : ∀ v, L v = 0 → v = 0) :
    ∃ P : H k →ₗ[ℝ] V, ∀ h v, pair (h - L (P h)) (L v) = 0 := by
  let R : H k →ₗ[ℝ] Module.Dual ℝ V :=
    { toFun := fun h => (pairL h).comp L
      map_add' := fun f g => LinearMap.ext fun v => by
        change pair (L v) (f + g) = pair (L v) f + pair (L v) g
        rw [pair_comm, pair_add, pair_comm f, pair_comm g]
      map_smul' := fun c f => LinearMap.ext fun v => by
        change pair (L v) (c • f) = c • pair (L v) f
        rw [pair_comm, pair_smul, pair_comm f] }
  have hi : Function.Injective ⇑(R.comp L) := by
    exact LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun v hv =>
      hL v (zero_of_pair (LinearMap.congr_fun hv v)))
  let e := (R.comp L).linearEquivOfInjective hi Subspace.dual_finrank_eq.symm
  refine ⟨e.symm.toLinearMap.comp R, fun h v => ?_⟩
  rw [pair_sub, sub_eq_zero, pair_comm _ (L v), pair_comm _ (L v)]
  exact (LinearMap.congr_fun (e.apply_symm_apply (R h)) v).symm

def symU (k : ℕ) : Submodule ℝ (U k) where
  carrier := {u | u.Symm}
  zero_mem' := fun _ _ _ => rfl
  add_mem' hu hv := fun _ _ h => congrArg₂ (· + ·) (hu h) (hv h)
  smul_mem' c _ hu := fun _ _ h => congrArg (c • ·) (hu h)

def gaugeL : U (k+1) →ₗ[ℝ] H k where
  toFun := gaugeOp
  map_add' u v := by
    funext a i j
    simp only [gaugeOp, HTape.slice, Pi.add_apply, Mat.mv_add]
    tens_ring
  map_smul' c u := by
    funext a i j
    simp only [gaugeOp, HTape.slice, Pi.smul_apply, RingHom.id_apply, Mat.mv_smul]
    tens_ring

private theorem cyclic (T : I → I → I → ℝ)
    (hs : ∀ i j k, T i j k = T j i k)
    (ha : ∀ i j k, T i j k + T k j i = 0)
    (i j k : I) : T i j k = 0 := by
  tens_ring [hs, ha]

/-- Injectivity in positive metric orders (Euclidean Killing symbol algebra,
with the chart index lowered by `η`). -/
theorem zero_of_gauge_zero {u : U (k+2)} (hu : u.Symm)
    (he : gaugeOp u = 0) : u = 0 := by
  refine HTape.ext_slice fun i => HTape.ext_slice fun j => ?_
  funext a
  change (u.slice i).slice j a = 0
  apply Mat.mv_injective η_det
  rw [Mat.mv_zero]
  funext k
  let T : I → I → I → ℝ := fun i j => η.mv ((u.slice i).slice j a)
  exact cyclic T (fun i j k => by unfold T; rw [HTape.slice_comm hu i j])
    (fun i j k => congrArg (fun h => h (Fin.cons j a) i k) he) i j k

theorem gaugeProj_spec (h : H (k+1)) :
    (gaugeProj (k+1) h).Symm ∧ GaugePerp (h - gaugeOp (gaugeProj (k+1) h)) := by
  refine Classical.epsilon_spec (p := fun P : H (k+1) →L[ℝ] U (k+2) =>
    ∀ h, (P h).Symm ∧ GaugePerp (h - gaugeOp (P h))) ?_ h
  obtain ⟨P, hP⟩ := project_exists (gaugeL.comp (symU (k+2)).subtype)
    (fun u hu => Subtype.ext (zero_of_gauge_zero u.2 hu))
  exact ⟨((symU _).subtype.comp P).toContinuousLinearMap,
    fun h => ⟨(P h).2, fun u hu => hP h ⟨u, hu⟩⟩⟩

def residual (k : ℕ) : Submodule ℝ (H k) where
  carrier := {h | Residual h}
  zero_mem' :=
    ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun u _ => (pairL (gaugeOp u)).map_zero⟩
  add_mem' hf hg := by
    change Residual _ at hf hg
    exact ⟨fun _ _ h => congrArg₂ (· + ·) (hf.symm h) (hg.symm h),
      fun a => (hf.mat a).add (hg.mat a), fun u hu => by
        rw [pair_add, hf.gauge u hu, hg.gauge u hu, add_zero]⟩
  smul_mem' c _ hf := by
    change Residual _ at hf
    exact ⟨fun _ _ h => congrArg (c • ·) (hf.symm h),
      fun a => (hf.mat a).smul c, fun u hu => by rw [pair_smul, hf.gauge u hu, smul_zero]⟩

def linRicL : H (k+2) →ₗ[ℝ] H k where
  toFun := linRic
  map_add' f g := by
    funext a i j
    simp only [linRic, HTape.slice, Pi.add_apply]
    tens_ring
  map_smul' c f := by
    funext a i j
    simp only [linRic, HTape.slice, Pi.smul_apply, RingHom.id_apply]
    tens_ring

theorem target_iff (h : H (k+2)) :
    h ∈ target k ↔ Residual h ∧ linRic h = 0 := by
  let S := residual (k+2) ⊓ linRicL.ker
  constructor
  · have sub : target k ≤ S := Submodule.span_le.mpr (fun _ ha => ⟨ha.1, ha.2⟩)
    intro hh
    exact ⟨(sub hh).1, (sub hh).2⟩
  · exact fun hh => Submodule.subset_span hh

def senseCL : H (k+2) →L[ℝ] X (rowRank k) :=
  LinearMap.toContinuousLinearMap {
    toFun := sense
    map_add' := fun f g => by
      funext i
      simp only [sense, Pi.add_apply, pair_comm (basis k i).val, pair_add]
    map_smul' := fun c f => by
      funext i
      simp only [sense, Pi.smul_apply, RingHom.id_apply, pair_comm (basis k i).val, pair_smul]
  }

theorem sense_gauge (u : U (k+3)) (hu : u.Symm) : sense (gaugeOp u) = 0 :=
  funext fun i => ((target_iff _).mp (basis k i).2).1.gauge u hu

theorem zero_of_sense_zero {h : H (k+2)} (hh : h ∈ target k)
    (hs : sense h = 0) : h = 0 := by
  have hp : (pairL h).comp (target k).subtype = 0 :=
    (basis k).ext fun i => congrFun hs i
  exact zero_of_pair (LinearMap.congr_fun hp ⟨h, hh⟩)

/-- Total linear reconstruction from measurements. -/
theorem recovery (k : ℕ) : ∃ L : H k × X (rowRank k) →L[ℝ] H (k+2),
    ∀ h, Residual h → L (linRic h, sense h) = h := by
  let S := residual (k+2)
  let f := (linRicL.prod senseCL.toLinearMap).comp S.subtype
  have hi : f.ker = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun h hh => ?_
    exact Subtype.ext (zero_of_sense_zero ((target_iff _).mpr ⟨h.2, congrArg Prod.fst hh⟩)
      (congrArg Prod.snd hh))
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective hi
  exact ⟨(S.subtype.comp g).toContinuousLinearMap,
    fun h hh => congrArg Subtype.val (LinearMap.congr_fun hg ⟨h, hh⟩)⟩

theorem gauge_pure (k : ℕ) (x v : X 4) :
    gaugeOp (HTape.pure (k+1) x (η.inv.mv v)) =
      HTape.pure k x (fun i j => x i * v j + x j * v i) := by
  funext a i j
  simp only [gaugeOp, HTape.pure, HTape.slice, Mat.mv_smul,
    Mat.mv_inv_mv η_det, Pi.smul_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  tens_ring

theorem eval_pair (h : H k) (x : X 4) (A : Mat 4) :
    ∑ i, ∑ j, h.eval x i j * A i j =
      (k.factorial : ℝ)⁻¹ * pair h (HTape.pure k x A) := by
  simp only [HTape.eval, Pi.smul_apply, Finset.sum_apply, pair, HTape.pure]
  tens_ring

theorem Residual.eval_symm {h : H k} (hh : Residual h) (x : X 4) : (h.eval x).Symm := by
  intro i j
  simp only [HTape.eval, Pi.smul_apply, Finset.sum_apply]
  tens_ring [hh.mat]

/-- The homogeneous residual metric satisfies the radial gauge. Test gauge
orthogonality against a pure coefficient with polarization given by an
axis vector raised by `η`. -/
theorem Residual.radial {h : H k} (hh : Residual h) (x : X 4) (j : I) :
    ∑ i, x i * h.eval x i j = 0 := by
  let v : X 4 := fun i => if i = j then 1 else 0
  have e := eval_pair h x (fun i k => x i * v k + x k * v i)
  rw [← gauge_pure, hh.gauge _ (HTape.pure_symm ..), mul_zero] at e
  unfold v at e
  tens_ring [hh.eval_symm x, e]

theorem Residual.zero_of_one {h : H 1} (hh : Residual h) : h = 0 := by
  refine HTape.ext_slice fun k => ?_
  funext a i j
  refine cyclic (fun i j k => h.slice k a i j) (fun _ _ _ => hh.mat _ _ _) ?_ i j k
  intro i j k
  have aux (x : X 4) : ∑ i, ∑ k, x i * x k * h.slice k a i j = 0 := by
    have e := hh.radial x j
    simp only [h.eval_succ, HTape.eval_zero_degree _ _ a, Nat.cast_zero,
      zero_add, inv_one, one_smul, Finset.sum_apply, Pi.smul_apply] at e
    tens_ring [e]
  tens_ring [aux (fun s => if s = i then 1 else 0),
    aux (fun s => if s = k then 1 else 0),
    aux (fun s => (if s = i then 1 else 0) + (if s = k then 1 else 0))]

end

/-!
## Normalized-chart induction

This is the core algebra of the triangular algorithm, independent of the
actual identification with normalized physical Taylor coefficients.

* `chart_joint`, `read_reg`: smooth dependence on input tape.
* `row_eq`: leading linear term.
* `chart_consistent`: consistent on truncations; `high_zero`: polynomial.
* `flat_symbol`: metric change under a top-order chart change.
* `defect`: gauge-perp and sensed exactly by readings. Combined with vacuum,
  this allows us to detect the full error.
* `read_of_pull`: readings vanish for true normalized pullbacks.
-/

@[expose] public section
open scoped Est PD

open Filter Topology

variable {d k : ℕ}

/-! ### Smoothness of charts -/

theorem scale_reg (t : Data k) : CAt ⊤ scaleCorrection t := by
  let f (t : Data k) (z : X 4) := (Real.exp (-2 * z 0) - 1) • t.eval z
  have h : CAt ⊤ (Function.uncurry f) (t, 0) :=
    (show CAt ⊤ (fun x : Data k × X 4 => Real.exp (-2 * x.2 0) - 1) (t, 0)
      by est).smul (Tape.cAt_eval_joint _)
  exact (h.htape_joint (k+1) le_top).chain (f := fun y => (y, 0))
    (contDiffAt_id.prodMk contDiffAt_const)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E}

theorem pull_reg {m : ℕ∞} {F : E → Mat 4} {h : E → H k}
    (hF : CAt m F p) (hh : CAt m h p) :
    CAt m (fun y => pull (F y) (h y)) p :=
  CAt.pi_iff.mpr fun a =>
    (CAt.pi_iff.mp ((HTape.cAt_pre_joint _).chain (hh.prodMk hF)) a).pull hF

def frame (g : Mat 4) : Mat 4 := g.coframe.inv

theorem frame_reg {g : Mat 4} (hg : Temporal g) : CAt ⊤ frame g :=
  hg.coframe_reg.matInv (ne_of_gt hg.det_coframe_pos)

theorem normalized_reg {t : Data (k+1)} (ht : Temporal t.value) :
    CAt ⊤ normalized t :=
  pull_reg ((frame_reg ht).chain (Tape.cAt_value _))
    ((Tape.cAt_part _ _).add ((scale_reg _).chain (Tape.cAt_trunc _ _)))

section
variable {P : E → X 4 → X 4}

theorem flat_joint {x : X 4} (hp : CAt ⊤ (Function.uncurry P) (p, x)) :
    CAt ⊤ (Function.uncurry fun y => flat (P y)) (p, x) :=
  CAt.pull contDiffAt_const (CAt.pi_iff.mpr fun i => CAt.pi_iff.mpr fun j =>
    CAt.pi_iff.mp (hp.pds_joint [j] le_top) i)

theorem flat_htape_joint (d : ℕ) (hp : CAt ⊤ (Function.uncurry P) (p, 0)) :
    CAt ⊤ (fun y => htape d (flat (P y)) 0) p :=
  ((flat_joint hp).htape_joint d le_top).chain (f := fun y => (y, 0))
    (contDiffAt_id.prodMk contDiffAt_const)

end

/-- Chart before current correction. -/
def prev (t : Data (k+1)) := chartNorm k (t.trunc (Nat.le_succ _))

/-- Error before current correction. -/
def ink (t : Data (k+1)) := error t (prev t)

/-- The correction. -/
def fix (t : Data (k+1)) := gaugeProj (k+1) (ink t)

theorem chart_succ (t : Data (k+1)) :
    chartNorm (k+1) t = fun z => prev t z + (fix t).eval z := by
  rw [chartNorm]
  rfl

theorem chart_joint {t : Data d} (ht : Temporal t.value) (z : X 4) :
    CAt ⊤ (Function.uncurry (chartNorm d)) (t, z) := by
  induction d generalizing z with
  | zero =>
    have eq : chartNorm 0 = fun _ => id := by funext v; rw [chartNorm]
    rw [eq]
    exact contDiffAt_snd
  | succ d ih =>
    have hp (z : X 4) : CAt ⊤ (Function.uncurry prev) (t, z) :=
      CAt.chain (f := fun y => (y.1.trunc (Nat.le_succ d), y.2))
        (x := (t, z)) (ih ht z)
        (((Tape.cAt_trunc _ _).chain contDiffAt_fst).prodMk contDiffAt_snd)
    have e : CAt ⊤ ink t := (normalized_reg ht).sub (flat_htape_joint _ (hp 0))
    have u : CAt ⊤ fix t :=
      CAt.chain (g := gaugeProj _) (gaugeProj _).contDiff.contDiffAt e
    rw [funext chart_succ]
    have up : CAt ⊤ (fun y => (fix y.1, y.2)) (t, z) :=
      (u.chain (f := Prod.fst) (x := (t, z)) contDiffAt_fst).prodMk contDiffAt_snd
    have ev := (HTape.cAt_eval_joint _).chain up
    exact (hp z).add ev

/-! ### Readings -/

def rowLower (t : Data (k+1)) : X (rowRank k) :=
  sense (pull (frame t.value) (scaleCorrection t) - htape (k+2) (flat (chartNorm (k+1) t)) 0)

def pullL (F : Mat 4) : H k →ₗ[ℝ] H k where
  toFun := pull F
  map_add' h g := by
    funext a
    simp only [pull, HTape.pre, Pi.add_apply, smul_add, Finset.sum_add_distrib, Mat.add_pull]
  map_smul' r h := by
    funext a
    simp only [pull, HTape.pre, Pi.smul_apply, RingHom.id_apply,
      ← Mat.smul_pull, Finset.smul_sum]
    simp only [smul_comm r]

/-- Leading linear part on the top coefficient, with parameter metric value. -/
def probeL (g : Mat 4) : H (k+2) →L[ℝ] X (rowRank k) :=
  senseCL.comp (pullL (frame g)).toContinuousLinearMap

theorem sense_reg (h : H (k+2)) : CAt ⊤ sense h :=
  senseCL.contDiff.contDiffAt

theorem probe_reg {g : E → Mat 4} {h : E → H (k+2)}
    (hg : CAt ⊤ g p) (ht : Temporal (g p)) (hh : CAt ⊤ h p) :
    CAt ⊤ (fun y => probeL (g y) (h y)) p :=
  (sense_reg _).chain (pull_reg ((frame_reg ht).chain hg) hh)

theorem lower_reg {t : Data (k+1)} (ht : Temporal t.value) : CAt ⊤ rowLower t :=
  (sense_reg _).chain ((pull_reg ((frame_reg ht).chain (Tape.cAt_value _)) (scale_reg _)).sub
    (flat_htape_joint _ (chart_joint ht 0)))

theorem sense_add (h g : H (k+2)) : sense (h+g) = sense h + sense g :=
  senseCL.map_add h g

theorem sense_sub (h g : H (k+2)) : sense (h-g) = sense h - sense g :=
  senseCL.map_sub h g

theorem pull_add (F : Mat 4) (h g : H k) : pull F (h+g) = pull F h + pull F g :=
  (pullL F).map_add h g

theorem row_eq (t : Data (k+2)) :
    row t = probeL t.value (t.part le_rfl) + rowLower (t.trunc (Nat.le_succ _)) := by
  unfold row error normalized
  rw [pull_add, add_sub_assoc, sense_add]
  rfl

theorem row_reg {t : Data (k+2)} (ht : Temporal t.value) : CAt ⊤ row t := by
  rw [funext row_eq]
  have lo := (lower_reg (t := t.trunc (Nat.le_succ (k+1))) ht).chain (Tape.cAt_trunc t _)
  exact (probe_reg (Tape.cAt_value t) ht (Tape.cAt_part t le_rfl)).add lo

theorem read_reg {t : Data d} (ht : Temporal t.value) : CAt ⊤ (readTape d) t := by
  refine CAt.pi_iff.mpr fun i => ?_
  have h : (idx d i).1.val + 2 ≤ d := by have := (idx d i).1.isLt; omega
  exact CAt.pi_iff.mp ((row_reg (t := t.trunc h) ht).chain (Tape.cAt_trunc t h)) (idx d i).2

def subidx (h : k+2 ≤ d) (i : Fin (rowRank k)) : Fin (rank d) :=
  (idx d).symm ⟨⟨k, by omega⟩, i⟩

theorem cover (i : Fin (rank d)) :
    ∃ (k : ℕ) (h : k+2 ≤ d) (j : Fin (rowRank k)), i = subidx h j :=
  ⟨(idx d i).1.val, by have := (idx d i).1.isLt; omega, (idx d i).2,
    ((idx d).symm_apply_apply i).symm⟩

theorem idx_subidx (h : k+2 ≤ d) (i : Fin (rowRank k)) :
    idx d (subidx h i) = ⟨⟨k, by omega⟩, i⟩ :=
  (idx d).apply_symm_apply _

-- Stage the coordinate identifications to avoid expensive defeq.

theorem read_coord (t : Data d) (i : Fin (rank d)) :
    readTape d t i = atCoord t (idx d i) := Eq.refl _

theorem atCoord_mk (t : Data d) (h : k+2 ≤ d) (i : Fin (rowRank k)) :
    atCoord t ⟨⟨k, by omega⟩, i⟩ = row (t.trunc h) i := rfl

theorem read_subidx (t : Data d) (h : k+2 ≤ d) (i : Fin (rowRank k)) :
    readTape d t (subidx h i) = row (t.trunc h) i :=
  (read_coord t _).trans ((congrArg (atCoord t) (idx_subidx h i)).trans (atCoord_mk t h i))

/-! ### Jet matching and symbol of `flat` -/

section
variable {f g : X 4 → E} {x y : X 4}

theorem lower_part (he : tape d f x = tape d g y) (hk : k ≤ d) :
    htape k f x = htape k g y :=
  congrArg (fun t => Tape.part t hk) he

theorem lower_tape (he : tape d f x = tape d g y) (hk : k ≤ d) :
    tape k f x = tape k g y :=
  congrArg (fun t => Tape.trunc t hk) he

theorem stitch (he : tape k f x = tape k g y)
    (hp : htape (k+1) f x = htape (k+1) g y) :
    tape (k+1) f x = tape (k+1) g y := by
  refine Tape.ext_part fun m hm => ?_
  rcases hm.lt_or_eq with hm | rfl
  · exact lower_part he (by omega)
  · exact hp

theorem htape_apply {ι : Type} [Fintype ι] {f : X 4 → ι → E}
    (hr : CAt k f x) (a : Fin k → I) (i : ι) :
    htape k f x a i = htape k (fun y => f y i) x a :=
  (pds_apply _ (List.length_ofFn ▸ hr) i).symm

theorem htape_mat {f : X 4 → Mat 4}
    (hr : CAt k f x) (a : Fin k → I) (i j : I) :
    htape k f x a i j = htape k (fun y => f y i j) x a := by
  rw [htape_apply hr, htape_apply (CAt.pi_iff.mp hr i)]

end

variable {P Q : X 4 → X 4}

theorem jac_smooth (hp : CAt ⊤ P 0) : CAt ⊤ (jac P) 0 :=
  jac_reg (hp.lower le_top)

theorem jac_part (hp : CAt ⊤ P 0) (a : Fin k → I) (i j : I) :
    htape k (jac P) 0 a i j = (htape (k+1) P 0).slice j a i := by
  rw [htape_mat ((jac_smooth hp).lower le_top), slice_htape (hp.lower le_top),
    htape_apply (hp.pd _ le_top)]
  rfl

theorem jac_match (hp : CAt ⊤ P 0) (hq : CAt ⊤ Q 0)
    (he : tape (k+1) P 0 = tape (k+1) Q 0) :
    tape k (jac P) 0 = tape k (jac Q) 0 := by
  refine Tape.ext_part fun j hj => ?_
  funext a i b
  rw [part_tape, part_tape, jac_part hp, jac_part hq,
    lower_part he (Nat.succ_le_succ hj)]

theorem flat_smooth (hp : CAt ⊤ P 0) : CAt ⊤ (flat P) 0 :=
  CAt.pull contDiffAt_const (jac_smooth hp)

theorem η_pull_reg {m : ℕ∞} (A : Mat 4) :
    CAt m (Mat.pull η) A := CAt.pull contDiffAt_const contDiffAt_id

theorem flat_match (hp : CAt ⊤ P 0) (hq : CAt ⊤ Q 0)
    (he : tape (k+1) P 0 = tape (k+1) Q 0) :
    tape k (flat P) 0 = tape k (flat Q) 0 := by
  unfold flat
  rw [tape_comp (η_pull_reg _) ((jac_smooth hp).lower le_top),
    tape_comp (η_pull_reg _) ((jac_smooth hq).lower le_top),
    jac_match hp hq he]

theorem line_pd {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : CAt 1 f p) (v : E) :
    fderiv ℝ f p v = pd () (fun t : ℝ => f (p + t • v)) 0 := by
  have hg : CAt 1 (fun t : ℝ => p + t • v) 0 := by est
  rw [pd_chain _ (by simpa using hf.diff1) hg.diff1]
  pdiff
  simp

theorem η_pull_deriv (B : Mat 4) (i j : I) :
    fderiv ℝ (Mat.pull η) (Mat.one 4) B i j =
      (∑ r, η j r * B r i) + ∑ r, η i r * B r j := by
  rw [line_pd (η_pull_reg _)]
  unfold Mat.pull Mat.mm Mat.tp Mat.one
  simp only [Pi.add_apply, Pi.smul_apply]
  pdiff
  rw [show axis ℝ () = 1 from rfl]
  tens_ring [η_symm]

theorem flat_symbol (hp : CAt ⊤ P 0) (hq : CAt ⊤ Q 0)
    (hI : jac P 0 = Mat.one 4)
    (he : tape (k+1) P 0 = tape (k+1) Q 0) :
    htape (k+1) (flat P) 0 - htape (k+1) (flat Q) 0 =
      gaugeOp (htape (k+2) P 0 - htape (k+2) Q 0) := by
  funext a
  have e : htape (k+1) (flat P) 0 a - htape (k+1) (flat Q) 0 a =
      fderiv ℝ (Mat.pull η) (jac P 0)
        (htape (k+1) (jac P) 0 a - htape (k+1) (jac Q) 0 a) :=
    (pds_comp_sub (List.ofFn a) List.length_ofFn (η_pull_reg _)
      ((jac_smooth hp).lower le_top) ((jac_smooth hq).lower le_top) (jac_match hp hq he) :)
  rw [Pi.sub_apply, e, hI]
  funext i j
  simp only [η_pull_deriv, Pi.sub_apply, jac_part hp, jac_part hq]
  rfl

/-! ### Chart properties -/

theorem tape_one : tape 1 P 0 = tape 1 Q 0 ↔ P 0 = Q 0 ∧ jac P 0 = jac Q 0 := by
  rw [tape_eq_iff]
  constructor
  · exact fun h => ⟨h [] (by simp), funext fun i => funext fun j => congrFun (h [j] le_rfl) i⟩
  · rintro ⟨hv, hj⟩ (_ | ⟨i, _ | ⟨_, _⟩⟩) hw
    · exact hv
    · exact funext fun k => congrFun (congrFun hj k) i
    · simp at hw

theorem chart_reg {m : ℕ∞} (t : Data d) (z : X 4) :
    CAt m (chartNorm d t) z := by
  induction d with
  | zero =>
    rw [chartNorm]
    exact contDiffAt_id
  | succ d ih =>
    rw [chart_succ]
    exact (ih _).add (HTape.cAt_eval _ _)

theorem prev_reg {m : ℕ∞} (t : Data (k+1)) (z : X 4) :
    CAt m (prev t) z := chart_reg _ _

theorem fix_symm (t : Data (k+1)) : (fix t).Symm := (gaugeProj_spec _).1

theorem tape_prev (t : Data (k+1)) :
    tape (k+1) (chartNorm (k+1) t) 0 = tape (k+1) (prev t) 0 := by
  refine Tape.ext_part fun j hj => ?_
  rw [part_tape, part_tape, chart_succ, htape_add (prev_reg _ _) (HTape.cAt_eval _ _),
    HTape.htape_eval_lower (fix_symm t) (Nat.lt_succ_of_le hj), add_zero]

theorem chart_consistent (t : Data d) (h : k ≤ d) :
    tape (k+1) (chartNorm d t) 0 = tape (k+1) (chartNorm k (t.trunc h)) 0 := by
  induction d, h using Nat.le_induction with
  | base => rfl
  | succ d h ih =>
    rw [lower_tape (tape_prev t) (Nat.succ_le_succ h)]
    exact ih (t.trunc (Nat.le_succ _))

theorem chart_start (t : Data d) :
    chartNorm d t 0 = 0 ∧ jac (chartNorm d t) 0 = Mat.one 4 := by
  have e := tape_one.mp (chart_consistent t (Nat.zero_le d))
  rw [chartNorm, jac_id] at e
  exact e

theorem high_zero (t : Data d) (h : d+1 < k) (z : X 4) :
    htape k (chartNorm d t) z = 0 := by
  induction d with
  | zero =>
    rw [chartNorm]
    cases k with
    | zero => omega
    | succ k =>
      refine HTape.ext_slice fun i => ?_
      rw [slice_htape contDiffAt_id, show pd i id = fun _ => axis (X 4) i from
        funext fun _ => pd_id _, htape_const _ (by omega)]
      rfl
  | succ d ih =>
    rw [chart_succ, htape_add (prev_reg _ _) (HTape.cAt_eval _ _),
      HTape.htape_eval_higher (fix_symm t) h, add_zero]
    exact ih _ (by omega)

theorem flat_start (t : Data d) : flat (chartNorm d t) 0 = η := by
  rw [flat, (chart_start t).2, Mat.pull_one]

/-! ### Defect -/

/-- Error at a given degree using the final chart.
By consistency and the symbol formula this already results at that
degree by subtracting the projection, see `defect_eq`. -/
def defect (t : Data d) (h : k+1 ≤ d) : H (k+1) :=
  error (t.trunc h) (chartNorm d t)

theorem defect_eq (t : Data d) (h : k+1 ≤ d) :
    defect t h = ink (t.trunc h) - gaugeOp (fix (t.trunc h)) := by
  unfold defect ink error
  rw [lower_part (flat_match (chart_reg t _) (chart_reg _ _) (chart_consistent t h)) le_rfl]
  let s := t.trunc h
  have e := flat_symbol (chart_reg s 0) (prev_reg s 0) (chart_start s).2 (tape_prev s)
  have es : htape (k+2) (chartNorm (k+1) s) 0 =
      htape (k+2) (prev s) 0 + fix s := by
    rw [chart_succ, htape_add (prev_reg _ _) (HTape.cAt_eval _ _),
      HTape.htape_eval (fix_symm s)]
  rw [es, add_sub_cancel_left] at e
  rw [← e, sub_sub_sub_cancel_right]

theorem defect_gauge (t : Data d) (h : k+1 ≤ d) : GaugePerp (defect t h) := by
  rw [defect_eq]
  exact (gaugeProj_spec _).2

theorem defect_sense (t : Data d) (h : k+2 ≤ d) :
    sense (defect t h) = row (t.trunc h) := by
  rw [defect_eq, sense_sub, sense_gauge _ (fix_symm _), sub_zero]
  rfl

theorem htape_mat_symm {f : X 4 → Mat 4} {x : X 4}
    (hr : CAt k f x) (hs : ∀ᶠ y in 𝓝 x, (f y).Symm) (a : Fin k → I) :
    (htape k f x a).Symm := by
  intro i j
  rw [htape_mat hr, htape_mat hr, htape_congr (hs.mono fun _ h => h i j)]

theorem residual_defect (t : Data d) (h : k+1 ≤ d)
    {f : X 4 → Mat 4} (hf : CAt (k+1 : ℕ) f 0) (hs : ∀ᶠ y in 𝓝 0, (f y).Symm)
    (hn : htape (k+1) f 0 = normalized (t.trunc h)) :
    Residual (defect t h) := by
  have hg := (flat_smooth (chart_reg t 0)).lower (show ↑(k+1) ≤ (⊤ : ℕ∞) from le_top)
  refine ⟨?_, ?_, defect_gauge t h⟩
  · unfold defect error
    rw [← hn, ← htape_sub hf hg]
    exact htape_symm (hf.sub hg)
  · intro a
    unfold defect error
    rw [← hn]
    exact (htape_mat_symm hf hs a).sub (htape_mat_symm hg
      (Eventually.of_forall fun _ => η_symm.pull _) a)

/-- If normalized coefficients (at each positive order) come from
an actual chart `P` with identity linear part, then our chart has the
same jet, and the readings vanish.

Indeed if the charts match through the previous step, then at the
current order the defect is both gauge (by the symbol formula) and
perpendicular to gauge, so zero. By gauge injectivity the charts still
match through this step. -/
theorem read_of_pull (t : Data d)
    (hp : CAt ⊤ P 0) (hv : P 0 = 0) (hI : jac P 0 = Mat.one 4)
    (hn : ∀ k (h : k+1 ≤ d), htape (k+1) (flat P) 0 = normalized (t.trunc h)) :
    readTape d t = 0 := by
  have he (j : ℕ) (hj : j ≤ d) : tape (j+1) P 0 = tape (j+1) (chartNorm d t) 0 := by
    induction j with
    | zero =>
      apply tape_one.mpr
      exact ⟨hv.trans (chart_start t).1.symm, hI.trans (chart_start t).2.symm⟩
    | succ j ih =>
      specialize ih (by omega)
      have eu := flat_symbol hp (chart_reg t _) hI ih
      rw [hn j hj] at eu
      let u := htape (j+2) P 0 - htape (j+2) (chartNorm d t) 0
      change defect t hj = gaugeOp u at eu
      have hu : u.Symm := by
        unfold u
        rw [← htape_sub (hp.lower le_top) (chart_reg _ _)]
        exact htape_symm ((hp.lower le_top).sub (chart_reg _ _))
      refine stitch ih (sub_eq_zero.mp (zero_of_gauge_zero hu (zero_of_pair ?_)))
      exact (congrArg (fun x => pair x (gaugeOp u)) eu).symm.trans (defect_gauge t hj u hu)
  funext i
  obtain ⟨k, h, j, rfl⟩ := cover i
  have hd : defect t h = 0 := by
    unfold defect error
    rw [← hn _ h,
      lower_part (flat_match hp (chart_reg t _) (he _ h)) le_rfl, sub_self]
  rw [read_subidx, ← defect_sense, hd]
  exact congrFun senseCL.map_zero j

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gate.Core
