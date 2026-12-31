module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CF.Compression.Spec
import OAI.MathematicalPhysics.NewtonianGravity.Three.CF.Compression.Collapse
import OAI.MathematicalPhysics.NewtonianGravity.Three.Budget
import OAI.MathematicalPhysics.NewtonianGravity.NC.LateCore
import OAI.MathematicalPhysics.NewtonianGravity.Three.ProgramNC
import OAI.MathematicalPhysics.NewtonianGravity.Three.KnobTac
import OAI.MathematicalPhysics.NewtonianGravity.NC.Elementary
import OAI.MathematicalPhysics.NewtonianGravity.Three.Page
import OAI.MathematicalPhysics.NewtonianGravity.Three.Cal.Model.Scalar

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CF.Compression

open Filter Asymptotics Cal Mask PolyHam NC
open scoped Topology FastCore

variable {D : Dim} {ι : Type} {l : Filter ι}

/-! ### Projection formula (universal linear combination) -/

section

variable {K : ℕ} {E F : Type} [AddCommGroup E] [AddCommGroup F]

def mix (w : ℕ) (g : Finset (Fin K) → E) : E :=
  ∑ s : Finset (Fin K) with s.card ≤ w, mob s g

theorem mix_const (K w : ℕ) (c : E) :
    mix w (fun _ : Finset (Fin K) => c) = c :=
  (Sparse.const K 0 w c).project_eq (x := 0) (by simp)

theorem mix_map (w : ℕ) (g : Finset (Fin K) → E)
    (φ : E → F) (h : ∀ a b, φ (a + b) = φ a + φ b) :
    φ (mix w g) = mix w (fun s => φ (g s)) := by
  let f := AddMonoidHom.mk' φ h
  change f _ = mix _ (fun _ => f _)
  simp only [mix, mob, map_sum, map_zsmul]

theorem mix_apply {α : Type} (w : ℕ) (g : Finset (Fin K) → α → E) (x : α) :
    mix w g x = mix w (fun s => g s x) :=
  mix_map w g (· x) (fun _ _ => rfl)

theorem mix_quality {M : Model D l}
    {u : Finset (Fin K) → D.Z → NGerm D l ℝ} {c d}
    (h : ∀ s, Model.Quality M c d (u s)) (w : ℕ) : Model.Quality M c d (mix w u) := by
  rw [← mix_const K w c, ← mix_const K w d]
  refine .sum fun s _ => .sum fun t _ => ?_
  simpa only [Int.cast_smul_eq_zsmul] using
    (h t).const_smul (((-1 : ℤ) ^ (s.card - t.card) : ℤ) : ℝ)

theorem mix_rep {a : Finset (Fin K) → NGerm D l ℝ} {f : _ → ι → D.NB → ℝ}
    (h : ∀ s, (a s).Rep (f s)) (w : ℕ) :
    (mix w a).Rep (fun i x => mix w (fun s => f s i x)) :=
  AGerm.sum_rep fun _ _ => AGerm.sum_rep fun t _ => (h t).const_smul _

end

namespace Batch

variable (b : Batch D ι) {k : Knobs} (B : ι → Machine D k)

/-- Uniform over memory and slots. -/
abbrev joint (l : Filter ι) : Filter (Factors b.n) :=
  widenFin (calls l B) (fun i => b.n i.1)

/-- Model on joint indices. -/
abbrev jointModel (M : Model D l) : Model D (b.joint B l) :=
  b.model (M.calls B)

/-! ### Reindexings by erasing memory -/

def mem (j : Factors b.n) := j.1.2.2

def keep (s : Finset (Fin k.segments)) (j : Factors b.n) : Factors b.n :=
  b.reset j (retain (b.width B j) s (b.mem j))

theorem tendsto_base : Tendsto (fun j => j.1.1) (b.joint B l) l :=
  calls_fst.comp tendsto_widen_fst

theorem valid :
    ∀ᶠ j in b.joint B l, (B j.1.1).Valid j.1.2 :=
  tendsto_widen_fst.eventually calls_valid

theorem keep_tendsto (s) :
    Tendsto (b.keep B s) (b.joint B l) (b.joint B l) :=
  tendsto_widen_iff.mpr (tendsto_calls.mpr ⟨b.tendsto_base B,
    (b.valid B).mono fun _ hj => ⟨hj.1, size_retain ..⟩⟩)

variable (M : Model D l)

theorem keep_model (s) :
    (b.jointModel B M).reindex (b.keep_tendsto B s) = b.jointModel B M := rfl

abbrev raw : Data D (b.joint B l) :=
  b.drive.sample (b.jointModel B M)

/-- Projected samples. -/
def data (w : ℕ) : Data D (b.joint B l) :=
  fun a => mix w fun s z => (b.raw B M a z).reidx (b.keep_tendsto B s)

variable (w : ℕ)

theorem data_quality (a : ℚ) {t u : ι → ℕ}
    (h : Model.Quality (b.jointModel B M) (b.count t) (b.count u)
      (fun z => AGerm.const b.N * b.raw B M a z)) :
    Model.Quality (b.jointModel B M) (b.count t) (b.count u)
      (fun z => AGerm.const b.N * b.data B M w a z) := by
  let φ (f : D.Z → NGerm D (b.joint B l) ℝ) := fun z => AGerm.const b.N * f z
  change Model.Quality _ _ _ (φ (b.data B M w a))
  rw [data, mix_map _ _ φ (fun _ _ => funext fun _ => mul_add ..)]
  refine mix_quality (fun s => ?_) w
  have h' := h.reindex (b.keep_tendsto B s)
  simp only [keep_model, AGerm.reidx_mul, AGerm.reidx_const] at h'
  exact h'

section
variable {b B} {C : Ctx ι} {M : Model D C.l}

/-- Multiplied calibration quality of projected samples. -/
theorem Good.full (h : b.Good C B M)
    (hn : (fun i => (b.n i : ℝ)) =O[C.l] M.w 0.00001) :
    Full (M.calls B) b.len (b.data B M w) (b.cmp ∘ Prod.fst) (b.amp ∘ Prod.fst) where
  length := hn.comp_tendsto calls_fst
  designated := calls_fst.eventually h.designated
  quality a := b.data_quality B M w a (h.drive.quality a)

/-- Error scale from erasure interpolation. -/
abbrev errorWeight (b : Batch D ι) {k} (B : ι → Machine D k) (C : Ctx ι)
    (M : Model D C.l) (w : ℕ) (j : Factors b.n) :=
  (b.jointModel B M).w 1 j * b.δ C k j ^ (w + 1 - 6 * k.K)

/-- Estimate of projection perturbation. -/
theorem Good.error (h : b.Good C B M)
    (hδ : Tendsto (b.δ C k) (b.joint B C.l) (𝓝 0)) (a : ℚ) (z : D.Z) :
    GEst (b.errorWeight B C M w) (b.raw B M a z - b.data B M w a z) := by
  have hr := Drive.sample_rep (b.jointModel B M) h.drive.each_h a z
  rw [data, mix_apply]
  refine (hr.sub (mix_rep (fun s => hr.reidx (b.keep_tendsto B s)) w)).gest ?_
  intro x hx
  obtain ⟨U, hU, herr⟩ := h.locality
  have he := (herr a z x hx).estimate hδ hU w (y := b.mem) ((b.valid B).mono fun _ hj => hj.2)
  simp_rw [← mix_apply]
  exact he

end

/-! ### Locality of interpolated pieces -/

variable (p : ℕ) (ps : List (ℚ × ℚ))

theorem piece_mix (q : ℚ × ℚ) :
    piece (b.jointModel B M) p (b.data B M w) q =
      mix w (fun s => (piece (b.jointModel B M) p (b.raw B M) q).reidx (b.keep_tendsto B s)) := by
  unfold piece
  rw [data, mix_map _ _ _ (map_add _), mix_map _ _ (fun x => _ • x) (smul_add _)]
  simp only [reidx_const_smul, reidx_interpolate, keep_model]

abbrev here (D : Dim) (l : Filter ι) := (ADom.local l D.nbDom).filter

theorem pt_piece (q : ℚ × ℚ) :
    ∀ᶠ z in here D (b.joint B l),
      pt z.1 z.2 (piece (b.jointModel B M) p (b.data B M w) q) =
        project k.segments (b.width B z.1) w
          (fun m => pt (b.reset z.1 m) z.2 (piece (b.jointModel B M) p (b.raw B M) q))
          (b.mem z.1) := by
  let P := piece (b.jointModel B M) p (b.raw B M) q
  filter_upwards [eventually_all.mpr fun s => pt_reidx (b.keep_tendsto B s) P] with z hz
  rw [piece_mix, mix_map _ _ _ (map_add _), funext hz]
  rfl

-- Pass joint eventual assertions to simultaneous ones on the base.
-- For calls we use the same argument as CG.Layer.
theorem calls_uniform {B : ι → Machine D k}
    {P : (ι × State) × D.NB → Prop} (h : ∀ᶠ z in here D (calls l B), P z) :
    ∀ᶠ z in here D l, ∀ s, (B z.1).Valid s → P ((z.1, s), z.2) := by
  refine ADom.eventually_local.mpr fun x hx => ?_
  obtain ⟨_, ha, _, hb, hab⟩ := eventually_prod_iff.mp (ADom.eventually_local.mp h x hx)
  exact eventually_prod_iff.mpr ⟨_, eventually_calls.mp ha, _, hb,
    fun hi _ hy s hs => hab (hi s hs) hy⟩

theorem joint_uniform {b : Batch D ι} {B : ι → Machine D k}
    {P : Factors b.n × D.NB → Prop} (h : ∀ᶠ z in here D (b.joint B l), P z) :
    ∀ᶠ z in here D l, ∀ s, (B z.1).Valid s → ∀ j, P (⟨(z.1, s), j⟩, z.2) :=
  calls_uniform (ADom.eventually_local_widen.mp h)

/-- As CG.Local, simultaneously for all slots. -/
def slotLocal (H : NHam D (b.joint B l)) : Prop :=
  ∀ᶠ z in here D l, ∀ j : Fin (b.n z.1),
    (B z.1).Local w (fun s => pt ⟨(z.1, s), j⟩ z.2 H)

theorem piece_local (q : ℚ × ℚ) :
    b.slotLocal B w (piece (b.jointModel B M) p (b.data B M w) q) := by
  filter_upwards [joint_uniform (b.pt_piece B M w p q)] with z hz j r hr
  let P := piece (b.jointModel B M) p (b.raw B M) q
  refine (sparse_project _ _ _ (fun m => pt ⟨(z.1, r, m), j⟩ z.2 P)).congr ?_
  intro x hx
  exact (hz (r, x) ⟨hr, hx⟩ j).symm

/-! ### Locality through BCH -/

theorem tensor_pull {κ : Type} {u : Filter κ} {ρ : κ → ι} (h : Tendsto ρ u l) :
    ∀ᶠ z in here D u, (M.reindex h).tensor.pt z.1 z.2 = M.tensor.pt (ρ z.1) z.2 := by
  rw [← M.reidx_tensor]
  exact M.tensor.pt_reidx h

theorem slot_local :
    b.slotLocal B (p * w) (slotLog (b.jointModel B M) p ps (b.data B M w)) := by
  let P := piece (b.jointModel B M) p (b.data B M w)
  have hp : ∀ i, b.slotLocal B w (P (ps.get i)) := fun i => b.piece_local B M w p _
  have ht : ∀ᶠ z in here D (b.joint B l),
      (b.jointModel B M).tensor.pt z.1 z.2 = M.tensor.pt z.1.1.1 z.2 :=
    tensor_pull M (b.tendsto_base B)
  unfold slotLocal at hp
  filter_upwards [joint_uniform (pt_pbTrunc (b.jointModel B M).tensor p (ps.map P)),
    joint_uniform ht, eventually_all.mpr hp] with z he ht hp j r hr
  let := (M.tensor.pt z.1 z.2).poisson
  refine (Sparse.pbTrunc p (fun i => hp i j r hr)).congr ?_
  intro x hx
  have h := he (r, x) ⟨hr, hx⟩ j
  rw [ht (r, x) ⟨hr, hx⟩ j] at h
  refine Eq.trans ?_ h.symm
  conv_rhs => rw [← List.ofFn_get ps, List.map_ofFn, List.map_ofFn]
  rfl

/-- Exact locality, given sufficient width for both BCH steps. -/
theorem collapse_local {v : ℕ} (hv : p * (p * w) ≤ v) :
    CG.Local B v (collapse (M.calls B) p ps b.len (b.data B M w)) := by
  let H : NHam D (widenFin (calls l B) b.len) :=
    slotLog (b.jointModel B M) p ps (b.data B M w)
  have ht : ∀ᶠ z in here D (calls l B),
      (M.calls B).tensor.pt z.1 z.2 = M.tensor.pt z.1.1 z.2 :=
    tensor_pull M calls_fst
  filter_upwards [calls_uniform (pt_vtrunc (M.calls B).tensor p b.len H),
    calls_uniform ht, b.slot_local B M w p ps] with z he ht hp r hr
  let := (M.tensor.pt z.1 z.2).poisson
  refine ((Sparse.pbTrunc p (fun j => hp j r hr)).mono hv).congr ?_
  intro x hx
  have h := he (r, x) ⟨hr, hx⟩
  rw [ht (r, x) ⟨hr, hx⟩] at h
  exact h.symm

end Batch

/-! ## Rates and assembly (before prediction) -/

/-- BCH and interpolation order. -/
abbrev order (k : Knobs) := k.ord 12100
/-- Projection width. -/
abbrev radius (k : Knobs) := k.ord 28200 * k.K + 6 * k.K

def Budget (k : Knobs) : Prop :=
  200 ≤ order k ∧
  order k ^ 3 ≤ k.ord 12500 ∧
  order k * (order k * radius k) ≤ k.ord 28300 * k.K ∧
  k.A * (-0.0004 * order k) ≤ -k.tick ∧
  k.lo 31400 ≤ k.A * 0.00001 ∧
  k.A + (-(k.lo 14500 / k.K)) * (k.ord 28200 * (k.K : ℝ) + 1) ≤ -k.hi 28100 ∧
  -k.hi 28100 ≤ k.A * (-(order k : ℝ))

theorem budget : ∀ᶠ k in hierarchy, Budget k := by
  unfold Budget radius order
  knobs

/-- Bundle inputs and rate requirements. -/
structure Job (D : Dim) (ι : Type) (k : Knobs) where
  C : Ctx ι
  M : Model D C.l
  B : ι → Machine D k
  b : Batch D ι
  budget : Budget k
  accurate : M.Accurate C k
  good : b.Good C B M

namespace Job

variable {k : Knobs} (j : Job D ι k)

abbrev calls := callCtx j.C j.B
abbrev joint := j.b.ctx j.calls
abbrev cm : Model D j.calls.l := j.M.calls j.B
abbrev jm : Model D j.joint.l := j.b.model j.cm
abbrev data : Data D j.joint.l := j.b.data j.B j.M (radius k)
abbrev raw : Data D j.joint.l := j.b.raw j.B j.M

/-- Final polynomial; for fixed order p, to facilitate prediction. -/
def log (R : BCH.Results) (p : ℕ) : NHam D j.calls.l :=
  collapse j.cm p (samples R p) j.b.len j.data

/-- Standard powers in any context. -/
def P (C : Ctx ι) (r : ℝ) (i : ι) := scaleL (C.n i) ^ r

theorem norm_P (C : Ctx ι) (r : ℝ) (i : ι) :
    ‖P C r i‖ = P C r i :=
  Real.norm_of_nonneg (Real.rpow_nonneg (scaleL.pos _).le _)

theorem pow_big (C : Ctx ι) {r s : ℝ} (h : r ≤ s) : P C r =O[C.l] P C s :=
  isBigO_of_le _ fun _ => by
    rw [norm_P, norm_P]
    exact Real.rpow_le_rpow_of_exponent_le (scaleL.one_le _) h

theorem w (r) : j.M.w r = P j.C (k.A * r) := by
  funext i
  rw [P, Scale.w, j.accurate.X, Real.rpow_mul (scaleL.pos _).le]
  rfl

theorem wc (r) : j.cm.w r = P j.calls (k.A * r) :=
  funext fun i => congrFun (j.w r) i.1

theorem wj (r) : j.jm.w r = P j.joint (k.A * r) :=
  funext fun i => congrFun (j.w r) i.1.1

theorem joint_big : Tendsto j.joint.n j.joint.l atTop :=
  j.accurate.tends.comp (j.b.tendsto_base j.B)

/-- Slot count. -/
theorem count : (fun i => (j.b.n i : ℝ)) =O[j.C.l] P j.C (k.lo 31400) := by
  refine .of_bound 2 ?_
  filter_upwards [j.good.length] with i hi
  rw [Real.norm_natCast, norm_P, two_mul]
  exact hi.trans (add_le_add_left (Real.one_le_rpow (scaleL.one_le _) (k.lo_pos _).le) _)

/-- Projection errors at precision sufficient both for final accuracy
and for prediction. -/
theorem error (a : ℚ) (z : D.Z) :
    GEst (P j.joint (-k.hi 28100)) (j.raw a z - j.data a z) := by
  let d := -(k.lo 14500 / k.K)
  have hδ := (scaleL.tendsto_zero (show d < 0 from neg_neg_of_pos (by positivity))).comp j.joint_big
  refine (j.good.error (radius k) hδ a z).mono ?_
  have e : j.b.errorWeight j.B j.C j.M (radius k) =
      P j.joint (k.A + d * (k.ord 28200 * (k.K : ℝ) + 1)) := by
    funext i
    change j.jm.w 1 i * P j.joint d i ^ _ = _
    have ew : radius k + 1 - 6 * k.K = k.ord 28200 * k.K + 1 := by unfold radius; omega
    rw [ew, j.wj, mul_one, P, P, P, Real.rpow_add (scaleL.pos _),
      ← Real.rpow_mul_natCast (scaleL.pos _).le]
    push_cast
    rfl
  rw [e]
  exact pow_big j.joint j.budget.2.2.2.2.2.1

/-- Correctness modulo prediction. -/
theorem compressed (R : BCH.Results)
    (pred : ∀ v, GPred j.calls (k.lo 26000) (k.hi 26000)
      ((j.log R (order k)).coeff v)) :
    j.b.Compressed j.C j.B j.M (j.log R (order k)) := by
  obtain ⟨hp, hd, hw, ht, hn, _, he⟩ := j.budget
  have hf := j.good.full (radius k) (by rw [j.w]; exact j.count.trans (pow_big _ hn))
  obtain ⟨tick, mark⟩ := hf.calibration R (le_trans (by decide) hp)
  refine ⟨tick, mark, (totalDegree_collapse ..).trans hd,
    j.b.collapse_local j.B j.M _ _ _ hw, pred, ?_⟩
  have herr (a : ℚ) (z : D.Z) :
      Est j.jm.scale (-(order k : ℝ)) (j.raw a z - j.data a z) := by
    rw [Est, j.wj]
    exact (j.error a z).mono (pow_big j.joint he)
  refine (hf.fidelity R j.good.drive hp herr).mono ?_
  change j.cm.w _ =O[j.calls.l] _
  rw [j.wc]
  exact pow_big j.calls ht

/-! ## Prediction: raw samples -/

theorem runs_time : RunsR .nc j.joint (τ j.jm) := by
  rw [τ, j.wj]
  exact RunsR.rpow_const (by unfold scaleL; nc)
    ((Guarded.const zero_lt_one).mono (.of_forall fun _ => scaleL.one_le _))
    (by unfold Knobs.A Knobs.lo; nc)

/-- Prediction via one drive query. -/
theorem raw_pred (a : ℚ) {z : D.Z} (hz : NCConst z) :
    GPred j.joint (k.lo 26800) (k.hi 26800) (j.raw a z) := by
  intro t
  have ht : Tendsto (fun y => (a : ℝ) * τ j.jm (t.i y)) t.l (𝓝 0) :=
    mul_zero (a : ℝ) ▸ ((tendsto_τ j.jm).comp t.tends).const_mul _
  have hw : Lands (fun y => ((a : ℝ) * τ j.jm (t.i y), t.x y, z)) t.l (BCH.slow D.phaseDom) :=
    (Lands.of_tendsto ht (Set.mem_singleton _)).prodMk
      (t.lands.prodMk (.of_tendsto tendsto_const_nhds (Set.mem_univ z)))
  have h := j.good.prediction ⟨t.toExtension, _, hw,
    (RunsR.mul (by nc) (j.runs_time.lift t.ext)).pair (t.arg.pair (hz.runsR_nc t.T))⟩
  refine h.congr ?_
  have hg := Drive.germ_rep j.good.drive.each_h
  have hr := Drive.sample_rep j.jm j.good.drive.each_h a z
  filter_upwards [(hw.tendsto_local t.tends).eventually hg.rep_eq,
    (t.lands.tendsto_local t.tends).eventually hr.rep_eq] with y e f
  exact e.trans f.symm

theorem raw_gest (a : ℚ) (z : D.Z) : GEst (j.jm.w 1) (j.raw a z) :=
  (Drive.each_freeze j.jm j.good.drive.each_h a z).gest

theorem data_gest (a : ℚ) (z : D.Z) :
    GEst (j.jm.w 1) (j.data a z) := by
  have he : GEst (j.jm.w 1) (j.raw a z - j.data a z) := by
    rw [j.wj]
    exact (j.error a z).mono (pow_big j.joint
      ((neg_nonpos.mpr (by positivity)).trans (by positivity)))
  simpa only [sub_sub_cancel] using (j.raw_gest a z).sub he

theorem short {r : ℝ} (hr : k.lo 31400 < r) :
    ∀ᶠ i in j.calls.l, j.b.len i ≤ P j.calls r i := by
  have ho : P j.C (k.lo 31400) =o[j.C.l] P j.C r :=
    Scale.little ⟨_, fun _ => scaleL.pos _, scaleL.tendsto.comp j.accurate.tends⟩ hr
  suffices ∀ᶠ i in j.C.l, j.b.n i ≤ P j.C r i from calls_fst.eventually this
  filter_upwards [(j.count.trans_isLittleO ho).bound zero_lt_one] with i hi
  simpa only [Real.norm_natCast, norm_P, one_mul] using hi

def Win : Prop := ∃ H, j.b.Compressed j.C j.B j.M H

end Job

/-! ## Prediction: late parameter calculus

Split just after rank 26000 (so order fixed). Prediction of raw
samples has later rank, and analytic moderation since the scale
exponent is early. Thus they are cheap, and so are the projected
samples by the estimate of projection error (no need to actually
compute the projection).
-/

abbrev Regime (D : Dim) (ι : Type) := SplitBatch 26001 (Job D ι)

namespace Regime

variable {κ : Type} (h : Regime D ι κ)

theorem calls_budget :
    Model.OnBudget h.o (fun u => (h.t u).calls) (fun u => (h.t u).cm) := by
  have hb := Model.OnBudget.of_accurate (.of_forall fun u => (h.t u).accurate)
    h.early (fun _ => rfl) (h.high (by decide))
  exact hb.reindex (.of_ext (.of_forall fun u => callCtx_ext (h.t u).C (h.t u).B)) (fun _ => calls_fst)

theorem joint_budget :
    Model.OnBudget h.o (fun u => (h.t u).joint) (fun u => (h.t u).jm) :=
  h.calls_budget.reindex (.widen _ (fun u => Fin ∘ (h.t u).b.len) (fun _ _ i => i.val))
    (fun _ => tendsto_widen_fst)

theorem data_cheap (a : ℚ) {z : D.Z} (hz : NCConst z) :
    GCheap h.o (fun u => (h.t u).joint) (fun u => (h.t u).data a z) := by
  have b := h.joint_budget
  have hr : GCheap h.o (fun u => (h.t u).joint) (fun u => (h.t u).raw a z) :=
    cheap_of_rank (h.high (s := 26800) (by decide))
      (b.scale.moderate (.of_forall fun u => (h.t u).raw_gest a z))
      (.of_forall fun u => (h.t u).raw_pred a hz)
  refine .limit (b.scale.moderate (.of_forall fun u => (h.t u).data_gest a z)) (fun p =>
    ⟨_, hr, ?_⟩) b.big
  filter_upwards [(h.high (s := 28100) (by decide)).eventually (eventually_ge_atTop p)] with u hu
  rw [← neg_sub]
  exact (((h.t u).error a z).mono (Job.pow_big _ (neg_le_neg hu))).neg

theorem small {r : ℝ} (hr : 0 < r) (t : ℕ) (ht : 26001 ≤ t) :
    ∀ᶠ u in h.o.l, (h.k u).lo t < r :=
  (h.low ht).eventually (gt_mem_nhds hr)

theorem free :
    h.o.Free (fun u => (h.t u).calls) (fun u => (h.t u).b.len) :=
  fun _ hr => (h.small hr 26800 (by decide)).mono fun u hu =>
    (h.t u).good.runs.rate_mono hu.le

theorem short :
    h.o.Short (fun u => (h.t u).calls) (fun u => (h.t u).b.len) :=
  fun _ hr => (h.small hr 31400 (by decide)).mono fun u hu => (h.t u).short hu

theorem piece_cheap (p : ℕ) (q : ℚ × ℚ) :
    PolyCheap h.o (fun u => (h.t u).joint) (fun u => piece (h.t u).jm p (h.t u).data q) := by
  have b := h.joint_budget
  have g := b.big
  simp only [piece, interpolate_apply, Rule.pick_apply, Finsupp.sum]
  refine .const_smul (fun _ => by nc) (.sum (fun m _ => ?_) g) g
  refine .nmono b.s b.inv _ (.mul (b.inv.pow _ g) (.sum (fun z _ => ?_) g) g) g
  exact .const_smul (h.data_cheap _ (by unfold Rule.node; nc)) (fun _ => by nc) g

theorem slot_cheap (p : ℕ) (ps : List (ℚ × ℚ)) :
    PolyCheap h.o (fun u => (h.t u).joint) (fun u => slotLog (h.t u).jm p ps (h.t u).data) := by
  let P (u) := piece (h.t u).jm p (h.t u).data
  have e (u) :
      letI := (h.t u).jm.tensor.poisson
      slotLog (h.t u).jm p ps (h.t u).data =
        ∑ n ∈ Finset.range (p + 1), ∑ i : Fin n → Fin ps.length,
          BCH.coeff i • pbNest n ((P u ∘ ps.get) ∘ i) := by
    let := (h.t u).jm.tensor.poisson
    rw [slotLog, pbTrunc_def]
    apply Finset.sum_congr rfl
    intro n _
    conv_lhs => rw [← List.ofFn_get ps, List.map_ofFn]
    exact BCH.term_ofFn (L := Poisson.AsLie _) n _
  simp only [e]
  have b := h.joint_budget
  have g := b.big
  refine .sum (fun n _ => .sum (fun i _ => .rat_smul _
    (.pbNest (fun v => h.piece_cheap p _) b.tensor g) g) g) g

/-- Predictability of all coefficients in the late parameter calculus. -/
theorem log_cheap (R : BCH.Results) (p : ℕ) :
    PolyCheap h.o (fun u => (h.t u).calls) (fun u => (h.t u).log R p) :=
  .vtrunc p (h.slot_cheap p _) h.calls_budget.tensor h.free h.short h.calls_budget.big

theorem wins (R : BCH.Results) : ∀ᶠ u in h.o.l, (h.t u).Win :=
  ((h.log_cheap R (order h.early)).all_pred h.calls_budget.big
    (h.early.lo_pos 26000) (h.early.hi 26000)).mono fun u pred => ⟨_, (h.t u).compressed R pred⟩

end Regime

/-! ## Main theorem -/

/-- The finite-log compression theorem. -/
public theorem spec : BCH.Results → Spec := by
  intro R D ι
  have wins : ∀ᶠ k in hierarchy, ∀ j : Job D ι k, j.Win :=
    hierarchy_test 26001 (fun _ h => Regime.wins h R)
  filter_upwards [wins, budget] with k hk hb C M B b ha hg
  exact hk ⟨C, M, B, b, hb, ha, hg⟩

end OAI.MathematicalPhysics.NewtonianGravity.Three.CF.Compression
