module
public import OAI.NumberTheory.BSD.RADCOM.C05.Cult.Region
import OAI.NumberTheory.BSD.RADCOM.Region.Tangent
import OAI.NumberTheory.BSD.RADCOM.HMat.Tactic
import OAI.NumberTheory.BSD.RADCOM.C05.Post.BorderBasic
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.KindsBasic

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Post

namespace Cult

/-- On probe axes, capacity at cost zero (i.e. truncated determinant). -/
def vol (p : Finset ℕ) := (HMat.diagId p).capacity 0

/-- On probe axes, tangent inverse at cost zero (i.e. pseudoinverse). -/
def invert (p : Finset ℕ) := (HMat.diagId p).tinv 0

/-- Positive definite on probe axes. -/
structure PD (p : Finset ℕ) (R : HMat ℕ) : Prop where
  on : R.On p
  vol_pos : 0 < vol p R

/-- Partial-inverse coordinates for borders. -/
@[ext] structure Chart where
  P : HMat ℕ
  U : QMat ℕ ℕ
  R : HMat ℕ
  scale : ℝ

def Chart.decode (H : Chart) (p : Finset ℕ) : Border where
  A := H.P + (invert p H.R).push H.U
  C := H.U * (invert p H.R).mat
  D := invert p H.R
  μ := H.scale * vol p H.R

def Chart.move (H : Chart) (X : HMat ℕ) : Chart :=
  { H with R := H.R + X }

/-- Minimal conditions to roundtrip on the probe axes. -/
structure Chart.Regular (H : Chart) (p : Finset ℕ) : Prop where
  cols : H.U.Cols p
  pd : PD p H.R

end Cult

open Cult

def Border.chart (B : Border) (p : Finset ℕ) : Chart :=
  let R := invert p B.D
  let U := B.C * R.mat
  { P := B.A - B.D.push U
    U := U
    R := R
    scale := B.μ / vol p R }

/-- Minimal conditions to roundtrip on the probe axes. -/
structure Border.Flowable (B : Border) (p : Finset ℕ) : Prop where
  cols : B.C.Cols p
  pd : PD p B.D

/-- The flow of a border: shift by a PSD matrix on the probe axes. -/
@[irreducible] def Border.flow (B : Border) (p : Finset ℕ) (X : HMat ℕ) : Border :=
  ((B.chart p).move X).decode p

/-- A PSD shift supported on probe axes. -/
structure Cult.Input (p : Finset ℕ) (X : HMat ℕ) : Prop where
  on : X.On p
  nonneg : 0 ≤ X

variable {p : Finset ℕ} {R X Y : HMat ℕ} {H : Chart} {B : Border}

namespace Cult

theorem Input.zero (p : Finset ℕ) : Input p 0 :=
  ⟨by simp, le_rfl⟩

@[simp] theorem Chart.move_zero (H : Chart) : H.move 0 = H := by simp [move]

theorem probeCost (p : Finset ℕ) : (HMat.diagId p).IsCost 0 :=
  HMat.isCost_zero (HMat.diagId_nonneg p)

theorem invert_on (p : Finset ℕ) (R : HMat ℕ) : (invert p R).On p :=
  ⟨QMat.colLE_diagId.mp ((probeCost p).tinv_colLE R), QMat.rowLE_diagId.mp ((probeCost p).tinv_rowLE R)⟩

theorem invert_invert (hon : R.On p) : invert p (invert p R) = R :=
  ((probeCost p).tinv_tinv R).trans
    (HMat.tcompress_zero_cost (QMat.rowLE_diagId.mpr hon.cols))

end Cult

variable [HMat.RegionTheory]

namespace Cult
namespace PD

theorem of_strict (hon : R.On p) (hr : (HMat.diagId p).Strict R) : PD p R :=
  ⟨hon, (probeCost p).capacity_pos_of_tstrict (hr.tstrict 0)⟩

theorem strict (h : PD p R) : (HMat.diagId p).Strict R :=
  HMat.tstrict_zero.mp (((probeCost p).capacity_pos
    (QMat.rowLE_diagId.mpr h.on.cols)).mp h.vol_pos)

theorem nonneg (h : PD p R) : 0 ≤ R :=
  h.strict.nonneg (HMat.diagId_nonneg p)

theorem inv (h : PD p R) : PD p (invert p R) :=
  ⟨invert_on p R, (probeCost p).capacity_tinv_pos h.vol_pos⟩

theorem add (h : PD p R) (hx : Input p X) : PD p (R + X) :=
  of_strict (h.on.add hx.on) (h.strict.mono (le_add_of_nonneg_right hx.nonneg))

theorem mul {ι : Type} (h : PD p R) {M : QMat ℕ ι} (hm : M.Rows p) :
    (invert p R).mat * R.mat * M = M :=
  (probeCost p).tinv_mul_apply h.vol_pos (QMat.colLE_diagId.mpr hm) (by simp)

theorem mul' {ι : Type} (h : PD p R) {M : QMat ℕ ι} (hm : M.Rows p) :
    R.mat * (invert p R).mat * M = M := by
  simpa only [invert_invert h.on] using h.inv.mul hm

end PD

namespace Chart.Regular

theorem move (h : H.Regular p) (hx : Input p X) : (H.move X).Regular p :=
  ⟨h.cols, h.pd.add hx⟩

theorem decode (h : H.Regular p) : (H.decode p).Flowable p :=
  ⟨h.pd.inv.on.cols.mul _, h.pd.inv⟩

theorem chart_decode (h : H.Regular p) : (H.decode p).chart p = H := by
  have e : H.U * (invert p H.R).mat * H.R.mat = H.U := by
    qmat [h.pd.mul' h.cols.adj]
  simp only [Border.chart, Chart.decode, invert_invert h.pd.on, e,
    add_sub_cancel_right, mul_div_cancel_right₀ _ h.pd.vol_pos.ne']

theorem flow_decode (h : H.Regular p) (X : HMat ℕ) :
    (H.decode p).flow p X = (H.move X).decode p := by
  rw [Border.flow, h.chart_decode]

end Chart.Regular
end Cult

namespace Border.Flowable

theorem chart (h : B.Flowable p) : (B.chart p).Regular p :=
  ⟨h.pd.inv.on.cols.mul _, h.pd.inv⟩

theorem decode_chart (h : B.Flowable p) : (B.chart p).decode p = B := by
  have e : B.C * (invert p B.D).mat * B.D.mat = B.C := by
    qmat [h.pd.mul' h.cols.adj]
  simp only [Chart.decode, Border.chart, invert_invert h.pd.on, e,
    sub_add_cancel, div_mul_cancel₀ _ h.pd.inv.vol_pos.ne']

theorem flow (h : B.Flowable p) (hx : Input p X) : (B.flow p X).Flowable p := by
  rw [Border.flow]
  exact (h.chart.move hx).decode

theorem flow_zero (h : B.Flowable p) : B.flow p 0 = B := by
  rw [Border.flow, Chart.move_zero, h.decode_chart]

theorem μ_pos (h : B.Flowable p) (hpos : 0 < B.μ) (hx : Input p X) :
    0 < (B.flow p X).μ := by
  rw [Border.flow]
  exact mul_pos (div_pos hpos h.pd.inv.vol_pos) (h.chart.pd.add hx).vol_pos

end Border.Flowable

namespace Border

section
omit [HMat.RegionTheory]
variable (B p X)

theorem flow_D :
    (B.flow p X).D = invert p ((B.chart p).R + X) := by
  rw [flow]
  rfl

theorem flow_C :
    (B.flow p X).C = (B.chart p).U * (B.flow p X).D.mat := by
  rw [flow]
  rfl

theorem flow_A :
    (B.flow p X).A = (B.chart p).P + (B.flow p X).D.push (B.chart p).U := by
  rw [flow]
  rfl

theorem flow_μ :
    (B.flow p X).μ = (B.chart p).scale * vol p ((B.chart p).R + X) := by
  rw [flow]
  rfl
end

namespace Flowable

theorem D_anti (h : B.Flowable p) (hx : Input p X) (le : X ≤ Y) :
    (B.flow p Y).D ≤ (B.flow p X).D := by
  rw [flow_D, flow_D]
  exact (probeCost p).tinv_antitone (h.chart.pd.add hx).vol_pos (.of_le (by gcongr))

theorem A_anti (h : B.Flowable p) (hx : Input p X) (le : X ≤ Y) :
    (B.flow p Y).A ≤ (B.flow p X).A := by
  rw [flow_A, flow_A]
  exact add_le_add le_rfl (HMat.push_mono _ (h.D_anti hx le))

theorem D_res (h : B.Flowable p) (hx : Input p X) (hy : Input p Y) :
    (B.flow p X).D.mat - (B.flow p Y).D.mat =
      (B.flow p X).D.mat * (Y.mat - X.mat) * (B.flow p Y).D.mat := by
  rw [flow_D, flow_D]
  have e := (probeCost p).tinv_resolvent (h.chart.pd.add hx).vol_pos (h.chart.pd.add hy).vol_pos
  rwa [HMat.mat_add, HMat.mat_add, add_sub_add_left_eq_sub] at e

theorem C_res (h : B.Flowable p) (hx : Input p X) (hy : Input p Y) :
    (B.flow p X).C - (B.flow p Y).C =
      (B.flow p X).C * (Y.mat - X.mat) * (B.flow p Y).D.mat := by
  rw [flow_C, flow_C]
  qmat [h.D_res hx hy]

theorem A_res (h : B.Flowable p) (hx : Input p X) (hy : Input p Y) :
    (B.flow p X).A.mat - (B.flow p Y).A.mat =
      (B.flow p X).C * (Y.mat - X.mat) * (B.flow p Y).C.adj := by
  rw [flow_A, flow_A, flow_C, flow_C]
  hmat [h.D_res hx hy]

end Flowable

/-- Rank-one update. -/
structure Update (b c : Border) (q : QCol ℕ) (t : ℝ) : Prop where
  pos : 0 < 1 + t * b.D.quad q
  μ : c.μ = b.μ * (1 + t * b.D.quad q)
  A : c.A = b.A - (t / (1 + t * b.D.quad q)) • (b.C * q).cov
  Cq : (1 + t * b.D.quad q) • (c.C * q) = b.C * q
  Dq : (1 + t * b.D.quad q) * c.D.quad q = b.D.quad q

omit [HMat.RegionTheory] in
private theorem mkUpdate (b c : Border) (q : QCol ℕ) (t : ℝ)
    (pos : 0 < 1 + t * b.D.quad q)
    (hm : c.μ = b.μ * (1 + t * b.D.quad q))
    (hd : c.D.mat - b.D.mat = c.D.mat * (-(t • q.cov).mat) * b.D.mat)
    (hc : c.C - b.C = c.C * (-(t • q.cov).mat) * b.D.mat)
    (ha : c.A.mat - b.A.mat = c.C * (-(t • q.cov).mat) * b.C.adj) :
    b.Update c q t := by
  have d : (1 + t * b.D.quad q) • (c.D.mat * q) = b.D.mat * q := by
    hmat [hd, b.D.pull_col q]
  have c' : (1 + t * b.D.quad q) • (c.C * q) = b.C * q := by
    hmat [hc, b.D.pull_col q]
  refine ⟨pos, hm, ?_, c', ?_⟩
  · hmat [ha, pos, c']
  · hmat [d]

theorem Flowable.update (h : B.Flowable p) (hx : Input p X) (hy : Input p Y)
    {q : QCol ℕ} (hq : q.Rows p) {t : ℝ} (e : Y = X + t • q.cov) :
    (B.flow p X).Update (B.flow p Y) q t := by
  have de : X.mat - Y.mat = -(t • q.cov).mat := by
    rw [e, HMat.mat_add]
    abel
  have qle : q.ColLE (HMat.diagId p).mat := QMat.colLE_diagId.mpr hq
  have vx := (h.chart.pd.add hx).vol_pos
  have vy := (h.chart.pd.add hy).vol_pos
  rw [e, ← add_assoc] at vy
  apply mkUpdate
  · rw [flow_D]
    exact ((probeCost p).capacity_cov_pos_iff vx qle).mp vy
  · rw [flow_μ, flow_μ, flow_D, e, ← add_assoc]
    unfold vol
    rw [(probeCost p).capacity_cov_of_pos vx qle vy, ← mul_assoc]
    rfl
  · rw [h.D_res hy hx, de]
  · rw [h.C_res hy hx, de]
  · rw [h.A_res hy hx, de]

namespace Flowable

open Filter Topology

theorem continuousAt_D (h : B.Flowable p) (hx : Input p X) :
    ContinuousAt (fun Y => (B.flow p Y).D) X := by
  simp only [flow_D]
  exact ContinuousAt.comp
    ((probeCost p).continuousAt_tinv (h.chart.pd.add hx).vol_pos)
    (continuousAt_const.add continuousAt_id)

theorem continuousAt_A (h : B.Flowable p) (hx : Input p X) :
    ContinuousAt (fun Y => (B.flow p Y).A) X := by
  have hd := h.continuousAt_D hx
  simp only [flow_A]
  fun_prop

theorem continuousAt_C (h : B.Flowable p) (hx : Input p X) :
    ContinuousAt (fun Y => (B.flow p Y).C) X := by
  have hd := h.continuousAt_D hx
  simp only [flow_C]
  fun_prop

theorem μ_expansion (h : B.Flowable p)
    {α : Type*} {l : Filter α} {t : α → ℝ} {Z : α → HMat ℕ}
    (ht : Tendsto t l (𝓝[>] 0)) (hz : Tendsto Z l (𝓝 X)) :
    Tendsto (fun a => ((B.flow p (t a • Z a)).μ - B.μ) / t a) l
      (𝓝 (B.μ * (X.mat * B.D.mat).tr)) := by
  have e := (B.flow_μ p 0)
  have d := (B.flow_D p 0)
  rw [h.flow_zero, add_zero] at e d
  simp only [flow_μ]
  rw [e, d, QMat.tr_mul_comm, mul_assoc]
  have r := (probeCost p).tendsto_capacity_joint h.chart.pd.vol_pos ht hz
  apply (r.const_mul (B.chart p).scale).congr
  intro a
  rw [← mul_sub, mul_div_assoc]
  rfl

end Flowable

theorem continuous_μ (B : Border) (p : Finset ℕ) :
    Continuous (fun Y => (B.flow p Y).μ) := by
  simp only [flow_μ]
  exact continuous_const.mul ((probeCost p).continuous_capacity.comp
    (continuous_const.add continuous_id))

end Border

variable {k : Kinds} {s : Finset ℕ} {work : Set ℕ}

structure Cult.Push (k : Kinds) (p : Finset ℕ) (X : HMat ℕ) : Prop where
  valid : k.Valid p true X
  nonneg : 0 ≤ X

section
omit [HMat.RegionTheory]

theorem Cult.Push.input (hx : Push k p X) : Input p X :=
  ⟨hx.valid.on, hx.nonneg⟩

theorem Border.Valid.flow (h : B.Valid k s p) (hx : k.Valid p true X) :
    (B.flow p X).Valid k s p := by
  have r : k.Valid p true (B.chart p).R := h.D.tinv .zero (probeCost p)
  have u : k.Cross s p (B.chart p).U := h.C.mul r.cross
  have a : k.Valid s true (B.chart p).P := h.A.sub (u.push h.D)
  have d : k.Valid p true (B.flow p X).D := by
    rw [Border.flow_D]
    exact (r.add hx).tinv .zero (probeCost p)
  refine ⟨?_, ?_, d⟩
  · rw [Border.flow_A]
    exact a.add (u.push d)
  · rw [Border.flow_C]
    exact u.mul d.cross
end

namespace Stage

variable {I : Stage}

def flow (I : Stage) (p : Finset ℕ) (X : HMat ℕ) : Stage :=
  ⟨I.axes, I.border.flow p X⟩

omit [HMat.RegionTheory] in
@[simp] theorem flow_axes : (I.flow p X).axes = I.axes := rfl
omit [HMat.RegionTheory] in
@[simp] theorem flow_border : (I.flow p X).border = I.border.flow p X := rfl

namespace Valid

theorem flowable (h : I.Valid k work p) : I.border.Flowable p :=
  ⟨h.border.C.cols, PD.of_strict h.border.D.on h.strict⟩

theorem flow (h : I.Valid k work p) (hx : Push k p X) :
    (I.flow p X).Valid k work p :=
  ⟨h.sub, h.border.flow hx.valid, h.flowable.μ_pos h.pos hx.input,
    (h.flowable.flow hx.input).pd.strict⟩

theorem flow_zero (h : I.Valid k work p) : I.flow p 0 = I :=
  Stage.ext rfl h.flowable.flow_zero

end Valid
end Stage
end OAI.NumberTheory.BSD.RADCOM.C05.Post
