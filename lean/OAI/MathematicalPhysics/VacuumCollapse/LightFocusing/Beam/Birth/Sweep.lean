module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Birth.SweepAPI
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RFTransferMask
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.PackAPI
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierSobolev
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceDataAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps

/-!
# Sweeping

We maintain the invariant that any nonzero residual in the inner disks is
covered by a box yet to be swept, in fact by its clearing region (the zone
where it can force the residual to vanish). This and other geometric
invariants are actual exact facts on simultaneous successful runs (`State`).

A single step uses `Page.erase` on its own disk, then transports. In
particular there is no convergence issue when residuals remain in regions
of overlap. All statistical assertions are propagated in the step; note
we are preserving the actual independent film models with no requirement
on how to prepare them jointly apart from a common codec.

Finally we decode and collect the fields as needed in the contract.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Birth.Sweep

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open SmoothBranching.Constraint Pack SmoothBranching.DeckStat SmoothBranching.DeckStat.Rh SmoothBranching.Micro SmoothBranching.Ultra SmoothBranching.Stat Filter
open scoped Topology
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed SmoothBranching.DeckStat.Rh.QuickFinite
sb_fix_matrix

/-!
## Supports for a sweep

Pick a finite cover of the gas support by little boxes on which
we can run the supported solver. Each comes with a positive gas
point (to feed a local rig), not necessarily anywhere in particular
in the box. Each also comes with nested masks.

We need one coherent scalar mask for preparing the trial data.
This guard must be chosen first and come with enough room for
erasing residuals: wherever it can contribute, at least one box
will get a chance to clear the residual completely. Thus we do
not need to know anything about the residuals themselves to set
up the boxes in the first place.
-/

section

open Set Function

variable {Y : Mfd 3} [Pack Y]

structure Badge (f : Folio Y) where
  i : Disk Y
  D : Set (V 3)
  hoop : Hoop f i D
  allowed {x} : x ∈ disk i 0.52 → x ∈ D → (patch i).symm x ∈ f.D
  d : V 3 → ℝ
  χ : V 3 → ℝ
  φ : V 3 → ℝ
  hd : Test i d
  hχ : Test i χ
  hφ : Test i φ
  d_supp : support d ⊆ D
  d_eq (x) : χ x ≠ 0 → d x = 1
  χ_eq (x) : φ x ≠ 0 → χ x = 1

variable {f : Folio Y} {i j k : Disk Y} {x : V 3}

namespace Badge

variable (b : Badge f)

/-- The badge gets to clear residuals here. -/
def Hits (j : Disk Y) (x : V 3) := b.χ (move j b.i x) = 1

lemma overlap (hx : x ∈ disk j 0.52) (hm : move j b.i x ∈ b.D) :
    Overlap j b.i 0.52 x :=
  ⟨disk_orbit hx, b.hoop.inside hm⟩

lemma off (hx : x ∈ disk j 0.52) (hg : (patch j).symm x ∉ f.D) :
    move j b.i x ∉ b.D := by
  intro hm
  have o := b.overlap hx hm
  exact hg ((o.crossing (by norm_num) hx).symm_eq ▸ b.allowed (o.disk₂ (by norm_num) hx) hm)

lemma hits_D (h : b.Hits j x) : move j b.i x ∈ b.D :=
  b.d_supp (ne_zero_of_eq_one (b.d_eq _ (ne_zero_of_eq_one h)))

def heart : Set Y :=
  {p | p ∈ (patch b.i).source ∧ b.φ (patch b.i p) = 1}

end Badge

/-! ## Making badges -/

def yard (x : V 3) (r : ℝ) : Set (V 3) :=
  {y | ∃ k, y + grid k ∈ Metric.closedBall x r}

lemma yard_base {r} : Metric.closedBall x r ⊆ yard x r :=
  fun _ h => ⟨0, by rw [grid_zero, add_zero]; exact h⟩

lemma exists_test {r s : ℝ} (hr : 0 < r) (hrs : r < s)
    (hs : Metric.closedBall x s ⊆ disk i 0.52) :
    ∃ d, Test i d ∧ support d ⊆ yard x s ∧ EqOn d 1 (yard x r) := by
  let g : ContDiffBump x := ⟨r, s, hr, hrs⟩
  have ht : tsupport (⇑g) ⊆ disk i 0.52 := g.tsupport_eq.subset.trans hs
  have h52 : (0.52 : ℝ) ≤ 1 := by norm_num
  have hp := tper_periodSum (⇑g)
  refine ⟨_, ⟨contDiff_periodSum (compact_disk ht) g.contDiff, hp,
    tsupport_periodSum_disk ht⟩, ?_, fun y ⟨k, hk⟩ => ?_⟩
  · intro y hy
    by_contra h
    refine hy ((tsum_congr (g := fun _ => 0) fun k => ?_).trans tsum_zero)
    exact image_eq_zero_of_notMem_tsupport (fun he => h ⟨k, g.tsupport_eq.subset he⟩)
  · rw [← hp y k, periodSum_disk_cube ht h52 (disk_cube h52
      (hs (Metric.closedBall_subset_closedBall hrs.le hk)))]
    exact g.one_of_mem_closedBall hk
variable {p : Y}

lemma exists_live (hf : f.Well) (hp : p ∈ f.support) (hs : p ∈ (patch i).source)
    (hx : patch i p ∈ disk i 0.52) {D} (hD : D ∈ 𝓝 (patch i p)) :
    ∃ x ∈ disk i 0.52, x ∈ interior D ∧ ∃ η, 0 < f.gas (x, η) := by
  have g : ∀ᶠ q in 𝓝 p, q ∈ (patch i).source ∧ patch i q ∈ disk i 0.52 ∩ interior D :=
    (eventually_mem_set.mpr ((patch i).open_source.mem_nhds hs)).and
      ((patch i).continuousAt hs (inter_mem ((disk_open i _).mem_nhds hx)
        (interior_mem_nhds.mpr hD)))
  obtain ⟨_, ⟨j, y, η, hy, rfl, hn⟩, hs, hi, hd⟩ :=
    ((mem_closure_iff_frequently.mp hp).and_eventually g).exists
  have e : cross j i y := ⟨disk_target (by norm_num) hy, hs⟩
  rw [← e.eq] at hi hd
  exact ⟨_, hi, hd, (jumpP j i (y, η)).2, show 0 < f.gas (jumpP j i (y, η)) by
    rw [hf.gas_consistent (i := j) (j := i) (z := (y, η))
      (overlap_disk hy (disk_mono (by norm_num) hi))]
    exact lt_of_le_of_ne (hf.nn _) hn.symm⟩

section
variable [Column.SolverAPI]

lemma exists_badge (hf : f.Well) (hp : p ∈ f.support) :
    ∃ b : Badge f, b.heart ∈ 𝓝 p := by
  let i := pref p
  let x := patch i p
  have hx : x ∈ disk i 0.52 := closedDisk_disk (by norm_num) (pref_closedDisk p)
  have hs : p ∈ (patch i).source := pref_mem p
  have hD : (patch i).symm x ∈ f.D := ((patch i).left_inv hs).symm ▸ hf.contained hp
  obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem ((disk_open i _).mem_nhds hx)
      ((patch i).continuousAt_symm ((patch i).map_source hs) (hf.openD.mem_nhds hD)))
  have h52 : (0.52 : ℝ) ≤ 1 := by norm_num
  have sub : Metric.closedBall x r ⊆ disk i 0.52 := h.trans inter_subset_left
  have shell : Column.Shell (yard x r) := by
    refine .inr ⟨_, _, hr, fun y hy => ?_, rfl⟩
    rw [← dist_zero_right]
    exact (Metric.mem_ball.mp (target_small (disk_target h52 (sub hy)))).le.trans (by norm_num)
  have hoop : Hoop f i (yard x r) :=
    ⟨shell, Column.SolverAPI.closed _ shell, fun _ ⟨k, hk⟩ => ⟨k, sub hk⟩,
      exists_live hf hp hs hx (mem_of_superset (Metric.closedBall_mem_nhds x hr) yard_base)⟩
  have allowed : ∀ ⦃y⦄, y ∈ disk i 0.52 → y ∈ yard x r → (patch i).symm y ∈ f.D := by
    rintro y hy ⟨k, hk⟩
    rw [grid_cube_unique (disk_cube h52 hy) (disk_cube h52 (sub hk)), grid_zero, add_zero] at hk
    exact (h hk).2
  obtain ⟨s, hs₁, hs₂⟩ := exists_between hr
  obtain ⟨t, ht₁, ht₂⟩ := exists_between hs₁
  obtain ⟨u, hu₁, hu₂⟩ := exists_between ht₁
  obtain ⟨d, hd, sd, ed⟩ := exists_test hs₁ hs₂ sub
  obtain ⟨χ, hχ, sχ, eχ⟩ := exists_test ht₁ ht₂
    ((Metric.closedBall_subset_closedBall hs₂.le).trans sub)
  obtain ⟨φ, hφ, sφ, eφ⟩ := exists_test hu₁ hu₂
    ((Metric.closedBall_subset_closedBall (ht₂.trans hs₂).le).trans sub)
  refine ⟨⟨_, _, hoop, @allowed, _, _, _, hd, hχ, hφ, sd,
    fun _ hy => ed (sχ hy), fun _ hy => eχ (sφ hy)⟩, ?_⟩
  exact mem_of_superset
    (inter_mem ((patch i).open_source.mem_nhds hs)
      ((patch i).continuousAt hs (Metric.closedBall_mem_nhds x hu₁)))
    (fun _ h => ⟨h.1, eφ (yard_base h.2)⟩)

end

/-! ## The guard -/

variable {B : Finset (Badge f)}

def Cover (B : Finset (Badge f)) := ∀ ⦃p⦄, p ∈ f.support → ∃ b ∈ B, p ∈ b.heart

lemma exists_cover [Column.SolverAPI] (hf : f.Well) : ∃ B : Finset (Badge f), Cover B := by
  have hc : IsCompact f.support := isClosed_closure.isCompact
  obtain ⟨B, h⟩ := hc.elim_finite_subcover (fun b : Badge f => interior b.heart)
    (fun _ => isOpen_interior) (fun _ hp =>
      let ⟨b, hb⟩ := exists_badge hf hp
      mem_iUnion.mpr ⟨b, mem_interior_iff_mem_nhds.mpr hb⟩)
  exact ⟨B, fun _ hp =>
    let ⟨b, hb, he⟩ := mem_iUnion₂.mp (h hp)
    ⟨b, hb, interior_subset he⟩⟩

lemma move_mem_iff (o : Overlap i j 1 x) :
    move i k x ∈ orbit k 1 ↔ move j k (move i j x) ∈ orbit k 1 :=
  ⟨fun h => (o.other ⟨o.1, h⟩ le_rfl).2, fun h => (o.trans ⟨o.2, h⟩ le_rfl).2⟩

lemma Badge.φ_zero (b : Badge f) (hx : x ∉ orbit b.i 1) : b.φ x = 0 :=
  not_ne_iff.mp fun h => hx (orbit_mono (by norm_num) (b.hφ.supp (subset_closure h)))

lemma Badge.φ_sync (b : Badge f) (o : Overlap i j 1 x) :
    b.φ (move j b.i (move i j x)) = b.φ (move i b.i x) := by
  by_cases h : move i b.i x ∈ orbit b.i 1
  · rw [o.comp ⟨o.1, h⟩ le_rfl]
  · rw [b.φ_zero ((move_mem_iff o).not.mp h), b.φ_zero h]

variable (B)

def fuse : PM Y :=
  fun i x => pad Y 0.8 1 i x * (1 - ∏ b ∈ B, (1 - b.φ (move i b.i x)))

def gate : V 3 → ℝ := joined (fuse B)

lemma fuse_ok : PMask 1 (fuse B) :=
  let p := pmask_pad Y (by norm_num : (0.8 : ℝ) < 1) le_rfl
  ⟨fun i => (p.cd i).mul (contDiff_const.sub (contDiff_prod fun b _ =>
    contDiff_const.sub (b.hφ.cd.comp (move_cd _ _)))),
    fun i x k => congrArg₂ (· * ·) (p.per i x k)
      (congrArg (1 - ·) (Finset.prod_congr rfl fun b _ => by rw [move_grid, b.hφ.per])),
    fun i => tsupport_mul_subset_left.trans (p.supp i)⟩

lemma gate_eq (hx : x ∈ orbit i 0.8) :
    gate B x = 1 - ∏ b ∈ B, (1 - b.φ (move i b.i x)) := by
  rw [gate, (fuse_ok B).joined_eq le_rfl (orbit_mono (by norm_num) hx), fuse,
    pad_eq (by norm_num) le_rfl hx, one_mul]

def Clear (i : Disk Y) (x : V 3) : Prop := ∀ b ∈ B, ¬ b.Hits i x

variable {B}

lemma gate_guard (hf : f.Well) (hB : Cover B) : Guard f (gate B) := by
  refine ⟨(fuse_ok B).joined_cd, (fuse_ok B).joined_per, ?_, ?_⟩
  · intro i j x o
    rw [gate_eq B o.2, gate_eq B o.1]
    exact congrArg _ (Finset.prod_congr rfl fun b _ => by rw [b.φ_sync (o.mono (by norm_num))])
  · intro i x η hx hg
    rw [gate_eq B hx]
    obtain ⟨k, hk⟩ := hx
    obtain ⟨b, hb, hs, h⟩ := hB (subset_closure
      ⟨i, _, η, disk_mono (by norm_num) hk, rfl, (hf.gas_per η x k).trans_ne hg⟩)
    have o : cross i b.i (x + grid k) := ⟨disk_target (by norm_num) hk, hs⟩
    rw [← o.eq, move_grid, b.hφ.per] at h
    rw [Finset.prod_eq_zero hb (sub_eq_zero.mpr h.symm), sub_zero]

lemma clear_off (hx : x ∈ disk i 0.52) (hg : (patch i).symm x ∉ f.D) :
    Clear B i x :=
  fun b _ hb => b.off hx hg (b.hits_D hb)

lemma Clear.gate_near (c : Clear B i x) (hx : x ∈ disk i 0.52) :
    gate B =ᶠ[𝓝 x] 0 := by
  have he : ∀ᶠ y in 𝓝 x, Clear B i y :=
    (eventually_all_finset B).mpr fun b hb =>
      ((b.hχ.cd.comp (move_cd i b.i)).continuous.continuousAt.eventually_ne (c b hb))
  filter_upwards [he, eventually_mem_set.mpr ((disk_open i _).mem_nhds hx)] with y cy hy
  rw [gate_eq B (disk_orbit (disk_mono (by norm_num) hy))]
  exact sub_eq_zero.mpr (Finset.prod_eq_one (fun b hb => by
    rw [not_ne_iff.mp (mt (b.χ_eq _) (cy b hb)), sub_zero])).symm

end

/-!
## Transport on overlaps during a constraint sweep

`back i j` lets us move data in cofactor variables from disk `j` to disk `i`.
This file checks the local constraint and statistical-profile aspects of
this move. For the latter we use an important linearity: a change of chart
in cofactor variables is again linear. As the atlas transitions have
determinant one, both matrices simply transform as (2,0) tensors.

The solver releases a veil increment in one chart. To update data in
other charts we can move this entire increment (including color modulation
from the nonlinear solver, and preliminary correction) through the
*extended* overlap. The result is again a veil, not just a field with
zero profiles; in particular the result is independent of the second
chart's choice of film.
-/

section
open SmoothBranching.Extensions

local notation "M" => Mat 3 3
local infixr:25 " ⟶ᵣ " => Line

variable {Y : Mfd 3} [Pack Y]

/-- How a contravariant matrix transforms. -/
def contra (A : M) : M ⟶ᵣ M :=
  LinearMap.toContinuousLinearMap {
    toFun x := pull x A⁻¹ᵀ
    map_add' _ _ := by rw [pull, mul_add, add_mul]; rfl
    map_smul' _ _ := by rw [pull, Matrix.mul_smul, Matrix.smul_mul]; rfl
  }

/-- How a pair in cofactor variables transforms. -/
def wrap (A : M) : Stack ⟶ᵣ Stack :=
  (contra A).prodMap (contra A)

lemma wrap_apply (A) (z : Stack) :
    wrap A z = (pull z.1 A⁻¹ᵀ, pull z.2 A⁻¹ᵀ) := rfl

lemma wrap_one (z) : wrap 1 z = z := by
  rw [wrap_apply, inv_one, Matrix.transpose_one, pull_one, pull_one]

lemma wrap_mul (A B z) : wrap (A*B) z = wrap B (wrap A z) := by
  simp only [wrap_apply, Matrix.mul_inv_rev, Matrix.transpose_mul, pull_mul]

lemma wrap_enc {A : M} (hA : A.det = 1) (h k : M) :
    enc (pull h A, pull k A) = wrap A (enc (h,k)) := by
  have hdet : A.det ≠ 0 := hA ▸ one_ne_zero
  have ht := congrArg Matrix.transpose (mat_mul_inv hdet)
  rw [Matrix.transpose_mul, Matrix.transpose_one] at ht
  have e : (pull h A)⁻¹ * pull k A = A⁻¹ * (h⁻¹ * k) * A := by
    rw [inv_pull, pull, mul_assoc (A⁻¹ * h⁻¹), ← mul_assoc A⁻¹ᵀ,
      ← mul_assoc A⁻¹ᵀ, ht, one_mul]
    simp only [mul_assoc]
  have tr : ((pull h A)⁻¹ * pull k A).trace = (h⁻¹ * k).trace := by
    rw [e, Matrix.trace_mul_comm, ← mul_assoc, mat_mul_inv hdet, one_mul]
  simp only [enc, wrap_apply, toH, toK, det_pull, hA, one_pow, one_mul]
  rw [tr, e, inv_pull]
  simp only [pull, Matrix.transpose_transpose, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [mul_assoc _ A, ← mul_assoc A, ← mul_assoc A, mat_mul_inv hdet, one_mul]
  simp only [mul_assoc]

lemma wrap_dec {A : M} (hA : A.det = 1) {z : Stack} (hz : z.1.PosDef) :
    dec (wrap A z) = (pull (dec z).1 A, pull (dec z).2 A) := by
  have e := wrap_enc hA (dec z).1 (dec z).2
  rw [Prod.mk.eta, Change.enc_dec hz.det_pos] at e
  rw [← e]
  apply Change.dec_enc
  rw [det_pull, hA, one_pow, one_mul]
  exact (Change.fromH_posDef hz).det_pos

def back (i j : Disk Y) (v : Pair) : Pair :=
  fun x => wrap (jmat i j x) (v (move i j x))

lemma back_self (i : Disk Y) (v) : back i i v = v := by
  funext x
  rw [back, jmat_self, move_self, wrap_one]

lemma back_symm (i j : Disk Y) {v} (hv : IsSymm v) : IsSymm (back i j v) :=
  fun _ => ⟨(hv _).1.pull _, (hv _).2.pull _⟩

lemma contra_cd (i j : Disk Y) : ContDiff ℝ ∞ (contra ∘ jmat i j) := by
  have h : ContDiff ℝ ∞ (fun x => (jmat i j x)⁻¹ᵀ) := by
    simp only [jmat_inv]
    exact ((jmat_cd j i).comp (move_cd i j)).matrix_transpose
  exact contDiff_iff_contDiffAt.mpr fun _ =>
    Plane.cd_clm fun _ => ((h.matrix_transpose.matrix_mul contDiff_const).matrix_mul h).contDiffAt

lemma back_cd (i j : Disk Y) {v} (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (back i j v) :=
  let w := hv.comp (move_cd i j)
  let h := contra_cd i j
  (h.clm_apply w.fst).prodMk (h.clm_apply w.snd)

/-! ### Moving solutions -/

public structure FieldOK (d : Pair) : Prop where
  valid : Constraint.Valid d
  cd : ContDiff ℝ ∞ d

variable {d e : Pair}

lemma FieldOK.pull_zero [CurvatureAPI] [SecondAPI] (hd : FieldOK d)
    (he : Constraint.Valid e) {φ : V 3 → V 3} (hc : ContDiff ℝ ∞ φ)
    {x} (hn : (jacmat φ x).det ≠ 0)
    (hh : fst e =ᶠ[𝓝 x] Coord.pullback φ (fst d))
    (hk : snd e =ᶠ[𝓝 x] Coord.pullback φ (snd d)) :
    Res 0 d (φ x) = 0 → Res 0 e x = 0 := by
  have h : Coord.IsMetricAt 2 (fst d) (φ x) :=
    ⟨(hd.cd.fst.of_le (by decide)).contDiffAt, .of_forall (fun _ => (hd.valid.1 _).1),
      (hd.valid.2 _).det_pos.ne'⟩
  rw [res_zero _ hd.valid, res_zero _ he, Coord.ham_congr hh hk, Coord.mom_congr hh hk,
    h.ham_pullback (hc.contDiffAt.of_le (by decide)) hn,
    (h.of_le (by decide)).mom_pullback (k := snd d) (hc.contDiffAt.of_le (by decide)) hn
      (hd.cd.snd.contDiffAt.of_le (by decide))]
  rintro ⟨a,b⟩
  exact ⟨a, by rw [b, Matrix.mulVec_zero]⟩

section
variable [Change.API]

public lemma FieldOK.encode_ok (hd : FieldOK d) : FieldOK (encode d) :=
  ⟨Change.encode_valid hd.valid, contDiff_iff_contDiffAt.mpr fun x =>
    (Change.API.enc (hd.valid.2 x).det_pos).comp x hd.cd.contDiffAt⟩

lemma FieldOK.decode_ok (hd : FieldOK d) : FieldOK (decode d) :=
  ⟨Change.decode_valid hd.valid, contDiff_iff_contDiffAt.mpr fun x =>
    (Change.API.dec (hd.valid.2 x).det_pos).comp x hd.cd.contDiffAt⟩

public lemma FieldOK.demand_encode (hd : FieldOK d) : Cof.mill.demand (encode d) = Res 0 d :=
  funext fun _ => Cof.demand_encode hd.valid (hd.cd.contDiffAt.of_le (by decide))

lemma FieldOK.demand (hd : FieldOK d) : Cof.mill.demand d = Res 0 (decode d) := by
  rw [← hd.decode_ok.demand_encode, Change.encode_decode hd.valid]

lemma FieldOK.back_zero [CurvatureAPI] [SecondAPI] (hd : FieldOK d) (he : FieldOK e)
    {i j : Disk Y} {x} (hh : ∀ᶠ y in 𝓝 x, (jmat i j y).det = 1)
    (h : e =ᶠ[𝓝 x] back i j d) :
    Cof.mill.demand d (move i j x) = 0 → Cof.mill.demand e x = 0 := by
  have g : ∀ᶠ y in 𝓝 x,
      decode e y = (pull (decode d (move i j y)).1 (jmat i j y),
        pull (decode d (move i j y)).2 (jmat i j y)) := by
    filter_upwards [hh, h] with y ha h
    rw [decode, h]
    exact wrap_dec ha (hd.valid.2 _)
  rw [hd.demand, he.demand]
  exact hd.decode_ok.pull_zero he.decode_ok.valid (move_cd i j) (jmat_det_ne i j x)
    (g.mono fun _ => congrArg Prod.fst) (g.mono fun _ => congrArg Prod.snd)
end

/-! ### Moving veil corrections -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma macro_of_cd {u : V 3 → E} (hp : TPer u) (hu : ContDiff ℝ ∞ u) : Macro u 1 :=
  fun k => ((torGauge_valid _).bound_const (tor_mem_smooth hp hu k)).mono (Budget.base_le _)

variable [Freq] {S : Session} {c : Codec S} {I J : Type} [Fintype I] [Fintype J]
  {F : Film c I J}

lemma Movable.mist (hm : Movable Y c) {y : Shot E} (h : F.Mist y) (hv : Velvet S y)
    (i j : Disk Y) : F.Mist (fun t => y t ∘ move i j) :=
  fun L => hm (h L)
    (hv.mono fun _ hc => hc.mono fun hc => L.contDiff.comp hc) i j

lemma Movable.back_veil [Later] [TorBoxAPI] [Harmony] (hm : Movable Y c)
    {z : Shot Stack} (h : F.Veil z) (hv : Velvet S z) (i j : Disk Y) :
    F.Veil (fun t => back i j (z t)) := by
  have pull := hm.mist h.mist
    (hv.mono fun _ hc => hc.mono fun hc => Repair.cd_jet hc) i j
  have low := (pull.map (.fst ℝ _ _)).map (.fst ℝ _ _)
  have high := (pull.map (.fst ℝ _ _)).map (.snd ℝ _ _)
  let B := contra ∘ jmat i j
  have Bcd := contra_cd i j
  have bm : Macro B 1 := macro_of_cd (fun _ _ => congrArg contra (jmat_per i j _ _)) Bcd
  have jm (k a) : Macro (fun x => jmat i j x k a) 1 :=
    macro_of_cd (fun _ _ => congrArg (fun m : M => m k a) (jmat_per i j _ _))
      ((jmat_cd i j).matrix_elem _ _)
  refine ((low.face bm).prod (high.face bm)).prod (Film.Mist.pi fun a => ?_)
  have chain : F.Mist (fun t => ∑ k, fun x => jmat i j x k a •
      pd k (fst (z t)) (move i j x)) :=
    .sum (fun k _ => ((pull.map (.snd ℝ _ _)).map
      (ContinuousLinearMap.proj k : (Fin 3 → M) →L[ℝ] M)).smul (jm k a))
  refine ((low.face (bm.pd a)).add (chain.face bm)).congr ?_
  filter_upwards [hv] with t hc
  filter_upwards [hc] with _ hc
  have dh : Differentiable ℝ (fst (z t)) := hc.fst.differentiable (by decide)
  funext x
  symm
  change pd a (fun y => B y ((fst (z t) ∘ move i j) y)) x = _
  rw [pd_clm_apply (f := B) (Bcd.differentiable (by decide) x)
        ((dh.comp (move_diff i j)) x),
    pd_comp (dh _) (move_diff i j x), fderiv_apply_eq_sum_pd]
  simp only [Pi.add_apply, Finset.sum_apply]
  rfl

/-! ## Running the supported solver

We explain the single-disk step here and how a correction can be added
in any other disk without disrupting the ability to run its own step:
a veil correction leaves the hypothesis on the localized constraint
residual (`Spray`) intact.
-/

set_option linter.unusedSectionVars false
attribute [local irreducible] GBound
attribute [local instance 1002] Pi.addCommGroup Pi.addCommMonoid Pi.module
open Function

variable [Later] [TorBoxAPI] [Harmony]

private lemma smooth_cut {u : Rh.Stage E} {χ : Rh.Stage ℝ}
    (h : Smooth χ) (k : Smooth u) : Smooth (χ • u) :=
  ⟨(h.per.and k.per).mono fun p x n => congrArg₂ (· • ·) (p.1 x n) (p.2 x n),
    fun n => ((h.cd n).and (k.cd n)).mono fun p => p.1.smul p.2⟩

private lemma spray_L {z : Shot Stack} (hz : F.Veil z) : F.Spray (fun t => L (z t)) :=
  (Film.Spray.sum (t := .univ) fun i _ => (hz.mist.diff i).map (flux i)).congr
    (hz.stave.smooth.mono fun _ h => (L_flux_ev h).mono fun h => h.symm)

variable [Change.API] {f : Folio Y} {i : Disk Y}

public lemma base_space (hf : f.Well) : Space (fst f.base) := by
  have hc := hf.per.isCompact_range hf.cd.continuous
  exact fun x => (Halo.of_isCompact hc (.of_forall (Set.mem_range_self x))).map
    (fun _ _ => continuous_fst.continuousAt) (by rintro _ ⟨a,rfl⟩; exact hf.valid.2 a)

public lemma enc_space (hf : f.Well) : Space (fst (encode f.base)) := (base_space hf).encode

def tune (f : Folio Y) (A : Amp J Stack) : Amp J Stack :=
  fun p => key (fst f.base p.x) (A p)

/-- Invariant of the sweep in one disk. -/
structure Page (f : Folio Y) (i : Disk Y) (F : Film c I J) (A : Amp J Stack)
    (y : Shot Stack) : Prop where
  stave : F.Stave y (encode f.base) (tune f A)
  velvet : Velvet S y
  symm : ∀ᶠ t in S.hp, Ev (IsSymm (y t))
  spray {χ} : Test i χ → F.Spray (fun t => χ • Cof.mill.demand (y t))
  rig {D} : Hoop f i D →
    ∃ (ι : Type) (_ : Fintype ι),
      ∃ W : F.Rig Cof.mill (encode f.base) (tune f A) D ι, W.Soft

variable {A : Amp J Stack} {y z : Shot Stack}

public lemma hp_ok {a : Rh.Stage Stack}
    (ha : Space (fst a)) (h : F.Stave y a A) (hv : Velvet S y)
    (hs : ∀ᶠ t in S.hp, Ev (IsSymm (y t))) : ∀ᶠ t in S.hp, Ev (FieldOK (y t)) := by
  filter_upwards [h.safe ha, hs, hv] with t hh hs hv
  filter_upwards [hh, hs, hv] with _ hh hs hv using ⟨hh hs, hv⟩

section
variable {G : Disk Y → Film c I J} {B : Disk Y → Amp J Stack}
  {u : Disk Y → Shot Stack} {m : V 3 → ℝ}

lemma Model.ok (h : Model f G B u) (hf : f.Well) (i) :
    ∀ᶠ t in S.hp, Ev (FieldOK (u i t)) :=
  hp_ok (base_space hf) (h.stave i) (h.velvet i) (h.symm i)

lemma Trial.page (h : Trial f G B m u) (hf : f.Well) (i) :
    Page f i (G i) (B i) (fun t => encode (u i t)) :=
  ⟨(h.stave i).keyed (base_space hf),
    (h.ok hf i).mono fun _ hh => hh.mono fun hh => hh.encode_ok.cd,
    (h.ok hf i).mono fun _ hh => hh.mono fun hh => hh.encode_ok.valid.1,
    h.spray i, h.rig i⟩

end

lemma Page.ok (h : Page f i F A y) (hf : f.Well) :
    ∀ᶠ t in S.hp, Ev (FieldOK (y t)) :=
  hp_ok (enc_space hf) h.stave h.velvet h.symm

private lemma demand_smooth (h : F.Stave y (encode f.base) A) (hf : f.Well) :
    ∀ᶠ t in S.hp, Smooth (Cof.mill.demand (y t)) := by
  obtain ⟨_, -, k⟩ := h.pair (enc_space hf).anchor
  exact (h.smooth.and k.active).mono fun _ p => (L_sm p.1).add p.2.smooth

lemma Page.adjust (h : Page f i F A y) (hf : f.Well)
    (hz : F.Veil z) (hv : Velvet S z)
    (hs : ∀ᶠ t in S.hp, Ev (IsSymm (z t))) :
    Page f i F A (fun t => y t + z t) := by
  have h' := h.stave.adjust hz
  refine ⟨h', h.velvet.add hv, ?_, ?_, h.rig⟩
  · filter_upwards [h.symm, hs] with t hy hz
    exact (hy.and hz).mono fun p => p.1.add p.2
  intro χ ht
  have hd : F.Spray (fun t => Cof.mill.demand (y t + z t) - Cof.mill.demand (y t)) := by
    refine ((spray_L hz).add (.of_paid (h.stave.vary (enc_space hf).anchor hz))).congr ?_
    filter_upwards [h.stave.reg, hz.reg] with t hy hz
    filter_upwards [hy, hz] with _ hy hz
    rw [Mill.demand, Mill.demand, hy.L_add hz]
    abel
  have hc : F.Spray (fun t => χ • (Cof.mill.demand (y t + z t) - Cof.mill.demand (y t))) :=
    hd.face (((demand_smooth h' hf).and (demand_smooth h.stave hf)).mono fun _ p =>
      p.1.sub p.2) ((macro_of_cd ht.per ht.cd).map (ContinuousLinearMap.lsmul ℝ ℝ))
  simpa only [smul_sub, sub_add_cancel] using hc.add (h.spray ht)

def target (χ : V 3 → ℝ) (u : Pair) : Source :=
  Cof.mill.demand u - χ • Cof.mill.demand u

variable [Repair.SolveAPI]

lemma Page.erase (h : Page f i F A y) (hf : f.Well) {D} (hD : Hoop f i D)
    {χ d} (ht : Test i χ) (hd : Test i d) (hs : support d ⊆ D)
    (he : ∀ x, χ x ≠ 0 → d x = 1) :
    ∃ z : Shot Stack, F.Veil z ∧ Velvet S z ∧
      ∀ᶠ t in S.hp, Ev (Snip D (z t) ∧
        Cof.mill.demand (y t + z t) = target χ (y t)) := by
  obtain ⟨ι,_,W,hw⟩ := h.rig hD
  have ha := (enc_space hf).anchor
  have hχ := (macro_of_cd ht.per ht.cd).smooth
  have vg : Velvet S (fun t => target χ (y t)) :=
    (h.stave.velvet_demand ha hw.op h.velvet).mono fun _ hh =>
      hh.mono fun hh => hh.sub (ht.cd.smul hh)
  obtain ⟨z, hz, hn, ht', hv⟩ := W.solve (τ := fun t => target χ (y t))
    ha h.stave (by simpa only [target, sub_sub_cancel] using h.spray ht)
    (by
      simp only [target, sub_sub_cancel]
      exact (demand_smooth h.stave hf).mono fun _ hh => smooth_cut hχ hh)
    (macro_of_cd hd.per hd.cd) (.of_forall (fun hx => hs hx)) (by
      refine always fun _ _ => ?_
      rw [target, sub_sub_cancel]
      funext x
      rw [Pi.smul_apply', Pi.smul_apply']
      by_cases hx : χ x = 0
      · rw [hx, zero_smul, smul_zero]
      · rw [he x hx, one_smul])
  exact ⟨z, hz, hv hw (.of_forall hd.cd) h.velvet vg,
    (hn.and ht').mono fun _ p => p.1.and p.2⟩

end

section
open scoped SmoothBranching.Ultra.Grow
variable {Y : Mfd 3} [Pack Y] {f : Folio Y} {B : Finset (Badge f)}

/-! ## Geometry -/

def Match (u : Disk Y → Pair) : Prop :=
  ∀ ⦃i j x⦄, Overlap i j 0.52 x → u i x = back i j (u j) x

variable {u v : Disk Y → Pair}
variable {i : Disk Y} {x : V 3}

lemma s52 : (0.52 : ℝ) ≤ 1 := by norm_num

lemma match_encode (h : MatchesLoc Y 0.52 u) : Match (encode ∘ u) := by
  intro i j x o
  have e := wrap_enc (o.det s52) (u j (move i j x)).1 (u j (move i j x)).2
  rw [(h o).1, (h o).2] at e
  exact e

lemma Match.decode_loc (h : Match u) (hu : ∀ i, FieldOK (u i)) :
    MatchesLoc Y 0.52 (decode ∘ u) := by
  intro i j x o
  have e := congrArg dec (h o)
  rw [back, wrap_dec (o.det s52) ((hu j).valid.2 _)] at e
  exact ⟨congrArg Prod.fst e.symm, congrArg Prod.snd e.symm⟩

lemma Match.add (h : Match u) (g : Match v) : Match (u + v) := by
  intro i j x o
  rw [back, Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply, map_add, h o, g o]
  rfl

namespace Badge
variable {b : Badge f} {z : Pair}

lemma back_eq_zero (hz : Snip b.D z) (hx : move i b.i x ∉ b.D) :
    back i b.i z x = 0 := by
  rw [back, not_ne_iff.mp (fun h => hx (hz.supp h)), map_zero]

lemma zero_off (hz : Snip b.D z) (hx : move i b.i x ∉ orbit b.i 1) :
    back i b.i z x = 0 :=
  back_eq_zero hz fun h => hx (orbit_mono s52 (b.hoop.inside h))

lemma match_back (hz : Snip b.D z) : Match (fun i => back i b.i z) := by
  intro i j x o
  dsimp only
  have o := o.mono s52
  by_cases h : move i b.i x ∈ orbit b.i 1
  · have g : Overlap i b.i 1 x := ⟨o.1, h⟩
    rw [back, back, back, ← wrap_mul, o.jmat_comp g le_rfl, o.comp g le_rfl]
  · rw [zero_off hz h, back, zero_off hz ((move_mem_iff o).not.mp h), map_zero]

lemma back_near (hz : Snip b.D z) (hx : move i b.i x ∉ b.D) :
    back i b.i z =ᶠ[𝓝 x] 0 :=
  ((move_cd i b.i).continuous.continuousAt.eventually
      (eventually_mem_set.mpr (b.hoop.closed.isOpen_compl.mem_nhds hx))).mono
    fun _ => back_eq_zero hz

end Badge

variable [CurvatureAPI] [SecondAPI]

set_option linter.unusedSectionVars false

lemma res_local {d e : Pair} (h : d =ᶠ[𝓝 x] e) : Res 0 d x = Res 0 e x := by
  have u : fst d =ᶠ[𝓝 x] fst e := h.mono fun _ => congrArg Prod.fst
  have v : snd d =ᶠ[𝓝 x] snd e := h.mono fun _ => congrArg Prod.snd
  rw [Res, Res, Coord.ham_congr u v, Coord.mom_congr u v, u.self_of_nhds]

variable [Change.API]

local notation "bill" => Cof.mill.demand

structure State (B : Finset (Badge f)) (u : Disk Y → Pair) : Prop where
  agree : Match u
  fixed {i : Disk Y} {x : V 3} : x ∈ disk i 0.52 → (patch i).symm x ∉ f.D →
    u i x = encode f.base x
  erased {i : Disk Y} {x : V 3} : x ∈ disk i 0.52 → Clear B i x → bill (u i) x = 0

lemma start (hd : f.Dry) (hg : Guard f (gate B)) (hu : ∀ i, FieldOK (u i))
    (ha : MatchesLoc Y 0.52 u)
    (he : ∀ i, ∀ x ∈ disk i 0.52, gate B x = 0 → u i x = f.base x) :
    State B (encode ∘ u) := by
  refine ⟨match_encode ha, ?_, ?_⟩
  · intro i x hx off
    exact congrArg enc (he i x hx
      ((clear_off (B := B) hx off).gate_near hx).self_of_nhds)
  intro i x hx c
  have g := c.gate_near hx
  have e : u i =ᶠ[𝓝 x] f.base :=
    (eventually_mem_set.mpr ((disk_open i _).mem_nhds hx) |>.and g).mono
      fun y h => he i y h.1 h.2
  rw [Function.comp_apply, (hu i).demand_encode, res_local e]
  apply hd hx
  intro η
  by_contra h
  exact one_ne_zero ((hg.one (disk_orbit (disk_mono (by norm_num) hx)) h).symm.trans
    g.self_of_nhds)

lemma Match.zero {j} (h : Match u) (hu : ∀ i, FieldOK (u i)) (o : Overlap i j 0.52 x) :
    bill (u j) (move i j x) = 0 → bill (u i) x = 0 :=
  (hu j).back_zero (hu i) (o.eventually.mono fun _ g => g.det s52)
    (o.eventually.mono fun _ g => h g)

lemma step [DecidableEq (Badge f)] {b : Badge f} (h : State (insert b B) u)
    (hu : ∀ i, FieldOK (u i))
    {z} (hz : Snip b.D z)
    (he : bill (u b.i + z) = target b.χ (u b.i))
    (e : v = u + (fun i => back i b.i z))
    (hv : ∀ i, FieldOK (v i)) :
    State B v := by
  have g : Match v := e.symm ▸ h.agree.add (Badge.match_back hz)
  have d (i) : v i = u i + back i b.i z := congrFun e i
  refine ⟨g, ?_, ?_⟩
  · intro i x hx off
    rw [d, Pi.add_apply, Badge.back_eq_zero hz (b.off hx off), add_zero]
    exact h.fixed hx off
  intro i x hx c
  have free (hn : ¬ b.Hits i x) : bill (u i) x = 0 :=
    h.erased hx fun _ hm => (Finset.mem_insert.mp hm).elim (fun e => e.symm ▸ hn) (c _)
  by_cases hm : move i b.i x ∈ b.D
  · have o := b.overlap hx hm
    apply g.zero hv o
    rw [d, back_self, he, target, Pi.sub_apply, Pi.smul_apply']
    by_cases hit : b.Hits i x
    · rw [show b.χ _ = 1 from hit, one_smul, sub_self]
    · rw [h.agree.zero hu o.rev (by rw [move_inv]; exact free hit), smul_zero, sub_self]
  · rw [← free (fun hit => hm (b.hits_D hit)), (hv i).demand, (hu i).demand]
    apply res_local
    filter_upwards [Badge.back_near hz hm] with y hy
    rw [decode, d, Pi.add_apply, hy, Pi.zero_apply, add_zero]
    rfl

/-! ## Gluing -/

def band : PM Y := pad Y 0.52 1

lemma band_ok : PMask 1 (band (Y := Y)) :=
  pmask_pad Y (by norm_num) le_rfl

def glue (f : Folio Y) (u : Disk Y → Pair) : Pair :=
  f.base + ∑ i, band i • (u i - f.base)

lemma glue_eq (hx : x ∈ orbit i 0.52) : glue f u x = u i x := by
  rw [glue, Pi.add_apply, Finset.sum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [Pi.smul_apply', band, pad_eq (by norm_num) le_rfl hx, one_smul, Pi.sub_apply,
      add_sub_cancel]
  · intro j _ hne
    rw [Pi.smul_apply', band_ok.eq_zero
      (fun hj => hne (orbit_unique hj (orbit_mono s52 hx))), zero_smul]

lemma glue_cd (hf : f.Well) (hu : ∀ i, ContDiff ℝ ∞ (u i)) :
    ContDiff ℝ ∞ (glue f u) := by
  change ContDiff ℝ ∞ (fun x => glue f u x)
  simp only [glue, Pi.add_apply, Finset.sum_apply]
  exact hf.cd.add (ContDiff.sum fun i _ => (band_ok.cd i).smul ((hu i).sub hf.cd))

lemma glue_per (hf : f.Well) (hu : ∀ i, TPer (u i)) :
    TPer (glue f u) := by
  intro x k
  simp only [glue, Pi.add_apply, Finset.sum_apply, Pi.smul_apply', Pi.sub_apply, hf.per x k,
    hu _ x k, band_ok.per _ x k]

lemma glue_symm (hf : f.Well) (hu : ∀ i, IsSymm (u i)) :
    IsSymm (glue f u) :=
  hf.valid.1.add (.sum _ fun i _ x => ((hu i).sub hf.valid.1).smul (band i x) x)

lemma State.sheet (h : State (f := f) ∅ u) (hf : f.Well)
    (hu : ∀ i, FieldOK (u i))
    (hp : ∀ i, TPer (decode (u i)))
    (hv : Constraint.Valid (glue f (decode ∘ u))) :
    Sheet f (glue f (decode ∘ u)) := by
  refine ⟨hv, glue_per hf hp, glue_cd hf (fun i => (hu i).decode_ok.cd), ?_, ?_, ?_⟩
  · intro i j x o
    rw [glue_eq o.1, glue_eq o.2]
    exact h.agree.decode_loc hu o
  · intro i x hx
    rw [res_local
      ((eventually_mem_set.mpr ((orbit_open i _).mem_nhds (disk_orbit hx))).mono
        fun _ => glue_eq), Function.comp_apply, ← (hu i).demand]
    exact h.erased hx fun _ hm => (Finset.notMem_empty _ hm).elim
  · intro i x hx off
    rw [glue_eq (disk_orbit hx), Function.comp_apply, decode, h.fixed hx off]
    exact congrFun (Change.decode_encode hf.valid) x

variable [Freq] [Later] [TorBoxAPI] [Harmony]

def Tiny (f : Folio Y) (d : Rh.Stage Stack) : Prop :=
  ∀ x : Hy (V 3), ‖fst d x - fst f.base x‖ ≺ₛ 1

lemma Tiny.safe {d : Rh.Stage Stack} (h : Tiny f d) (hf : f.Well) :
    Ev (IsSymm d → Constraint.Valid d) := by
  have s : Space (fst d) :=
    fun x => (base_space hf x).perturb_norm ((h x).antitone sharp_le)
  exact s.safe.mono fun k hd => ⟨hd, fun x => k x (hd x).1⟩

lemma tiny_glue {w : Hy (Disk Y → Pair)} (h : ∀ i, Tiny f (w i)) :
    Tiny f (glue f w) := by
  intro x
  change ‖(glue f w x).1 - (f.base x).1‖ ≺ₛ 1
  simp only [glue, Pi.add_apply, Prod.fst_add, add_sub_cancel_left, Finset.sum_apply, Prod.fst_sum,
    Pi.smul_apply', Pi.sub_apply, Prod.smul_fst, Prod.fst_sub]
  generalize (Finset.univ : Finset (Disk Y)) = s
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty, norm_zero]; ugrow []
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    refine Budget.StrictBound.norm_add ?_ ih
    simp only [norm_smul]
    have a : ‖(w i x).1 - (f.base x).1‖ ≺ₛ 1 := h i x
    have g := ((macro_of_cd (band_ok.per i) (band_ok.cd i)).bound x).mono sharp_le
    ugrow [a, g]

/-! ## Statistical invariants -/

variable {S : Session} {c : Codec S} {I J : Type} [Fintype I] [Fintype J]
  (F : Disk Y → Film c I J) (A : Disk Y → Amp J Stack)

structure Pass (B : Finset (Badge f)) (y : Disk Y → Shot Stack) : Prop where
  page (i : Disk Y) : Page f i (F i) (A i) (y i)
  state : ∀ᶠ t in S.hp, Ev (State B (fun i => y i t))
  ok : ∀ᶠ t in S.hp, Ev (∀ i, FieldOK (y i t))

variable {F A} {y : Disk Y → Shot Stack}

lemma hp_all {p : Toss → Hy (Disk Y → Prop)}
    (h : ∀ i, ∀ᶠ t in S.hp, Ev (p t i)) :
    ∀ᶠ t in S.hp, Ev (∀ i, p t i) :=
  (eventually_all.mpr h).mono fun _ => eventually_all.mpr

lemma ok_all (hf : f.Well) (h : ∀ i, Page f i (F i) (A i) (y i)) :
    ∀ᶠ t in S.hp, Ev (∀ i, FieldOK (y i t)) :=
  hp_all fun i => (h i).ok hf

lemma Trial.pass (h : Trial f F A (gate B) y) (hf : f.Well) (hd : f.Dry) (hb : Cover B) :
    Pass F A B (fun i t => encode (y i t)) := by
  refine ⟨h.page hf, ?_, ok_all hf (h.page hf)⟩
  filter_upwards [hp_all (h.ok hf), h.matches_loc, hp_all h.fixed] with t ho hm he
  filter_upwards [ho, hm, he] with _ ho hm he
  exact start hd (gate_guard hf hb) ho hm he

lemma Pass.model (p : Pass F A B y) (hf : f.Well) :
    Model f F A (fun i t => decode (y i t)) := by
  refine ⟨fun i => (p.page i).stave.unkey (base_space hf) (.of_forall hf.valid),
    fun i => p.ok.mono fun _ h => h.mono fun h => (h i).decode_ok.cd,
    fun i => p.ok.mono fun _ h => h.mono fun h => (h i).decode_ok.valid.1, ?_⟩
  filter_upwards [p.state, p.ok] with t hs ho
  filter_upwards [hs, ho] with _ hs ho
  exact hs.agree.decode_loc ho

lemma Pass.finish (p : Pass (f := f) F A ∅ y) (hf : f.Well) :
    ∃ d, Made f F A d := by
  let d : Shot Stack := fun t => glue f (fun i => decode (y i t))
  have m := p.model hf
  have ht : ∀ᶠ t in S.hp, Tiny f (d t) :=
    (eventually_all.mpr (fun i => (m.stave i).low.faint)).mono fun _ => tiny_glue
  refine ⟨d, ?_, ht, _, m, fun _ => .of_forall fun t => .of_forall fun hx =>
    glue_eq (u := fun i => decode (y i t)) hx⟩
  have hp : ∀ᶠ t in S.hp, Ev (∀ i, TPer (decode (y i t))) :=
    hp_all fun i => (m.stave i).smooth.mono fun _ h => h.per
  filter_upwards [ht, p.state, p.ok, hp] with t ht hs ho hp
  filter_upwards [Tiny.safe (d := d t) ht hf, hs, ho, hp] with _ ha hs ho hp
  have k := glue_symm (u := decode ∘ (fun i => y i t)) hf (fun i => (ho i).decode_ok.valid.1)
  exact hs.sheet hf ho hp (ha k)

variable [Repair.SolveAPI]

lemma Pass.erase [DecidableEq (Badge f)] {b : Badge f}
    (p : Pass F A (insert b B) y) (hf : f.Well) (hm : Movable Y c) :
    ∃ w, Pass F A B w := by
  obtain ⟨z,hz,hv,he⟩ := (p.page b.i).erase hf b.hoop b.hχ b.hd b.d_supp b.d_eq
  let w : Disk Y → Shot Stack := fun i t => y i t + back i b.i (z t)
  have hw (i) : Page f i (F i) (A i) (w i) :=
    (p.page i).adjust hf (hm.back_veil hz hv i b.i)
      (hv.mono fun _ h => h.mono fun h => back_cd _ _ h)
      (he.mono fun _ h => h.mono fun h => back_symm _ _ h.1.symm)
  have ok := ok_all hf hw
  refine ⟨w, hw, ?_, ok⟩
  filter_upwards [p.state, p.ok, ok, he] with t hs ho ok he
  filter_upwards [hs, ho, ok, he] with _ hs ho ok he
  exact step hs ho he.1 he.2 rfl ok

lemma Pass.run (hf : f.Well) (hm : Movable Y c) (p : Pass F A B y) :
    ∃ d, Made f F A d := by
  classical
  induction B using Finset.induction generalizing y with
  | empty => exact p.finish hf
  | @insert b s _ ih =>
    obtain ⟨_, h⟩ := p.erase hf hm
    exact ih h
end

public theorem sweepAPI [Column.SolverAPI] [Repair.SolveAPI] [CurvatureAPI] [SecondAPI]
    [TorBoxAPI] [Harmony] : API where
  solve hf hd := by
    obtain ⟨B,hb⟩ := exists_cover hf
    refine ⟨_, gate_guard hf hb, ?_⟩
    intro _ _ _ _ _ _ _ _ _ _ _ _ hm h
    exact Pass.run hf hm (h.pass hf hd hb)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Assembly] attribute [instance] LightFocusing.Beam.Birth.Sweep.sweepAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Birth.Sweep
