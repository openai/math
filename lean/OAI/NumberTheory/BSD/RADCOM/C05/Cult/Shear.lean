module
public import OAI.NumberTheory.BSD.RADCOM.C05.Cult.Flow
import OAI.NumberTheory.BSD.RADCOM.QMat.Rank.Space
import OAI.NumberTheory.BSD.RADCOM.HMat.Tactic
import OAI.NumberTheory.BSD.RADCOM.C05.Post.BorderBasic
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.KindsBasic

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Post.Cult

/-- Parameters of a stabilization; also use this for chart parameters. -/
@[ext] structure Dial where
  z : QCol ℕ
  k : ℝ

namespace Dial

variable (d : Dial)

def K (B : Border) : ℝ := d.k - B.D.quad d.z

/-- Shearing rule. -/
def move (a : QCol ℕ) (X : HMat ℕ) : Dial :=
  ⟨d.z + X.mat * a, d.k + X.quad a⟩

/-- Extended border; a is shear, g a fixed perturbation. -/
def border (B : Border) (e : ℕ) (a g : QCol ℕ) : Border :=
  B.extend e (g - B.C * d.z) (a - B.D.mat * d.z) (d.K B)⁻¹

def extStage (i : Stage) (e : ℕ) (a g : QCol ℕ) : Stage :=
  ⟨insert e i.axes, d.border i.border e a g⟩

def stage (i : Stage) (e : ℕ) (a : QCol ℕ) : Stage :=
  d.extStage i e a 0

theorem move_z (a : QCol ℕ) (X : HMat ℕ) : (d.move a X).z = d.z + X.mat * a := rfl

theorem move_k (a : QCol ℕ) (X : HMat ℕ) : (d.move a X).k = d.k + X.quad a := rfl

@[simp] theorem move_zero_left (X : HMat ℕ) : d.move 0 X = d := by
  simp [move]

theorem axes (i : Stage) (e a) : (d.stage i e a).axes = insert e i.axes := rfl

theorem stage_A (i : Stage) (e a) :
    (d.stage i e a).border.A = i.border.A +
      (d.K i.border)⁻¹ • (-(i.border.C * d.z) + QMat.unitCol e).cov := by
  rw [← zero_sub]
  rfl

theorem stage_μ (i : Stage) (e a) :
    (d.stage i e a).border.μ = i.border.μ * d.K i.border :=
  div_inv_eq_mul ..

variable {p : Finset ℕ} {H : Chart} {a : QCol ℕ}

/-!
In chart coordinates, freezing a dial during flow is simple.
First undo the shear. -/

private def reset (H : Chart) (a : QCol ℕ) : Dial where
  z := d.z - H.R.mat * a
  k := d.k - 2 * (d.z.adj * a).tr + H.R.quad a

private theorem reset_move (H : Chart) (X : HMat ℕ) (a : QCol ℕ) :
    (d.move a X).reset (H.move X) a = d.reset H a := by
  unfold move reset Chart.move
  dsimp only
  apply Dial.ext <;> dsimp only <;> hmat

variable [HMat.RegionTheory]

private theorem reset_K (h : H.Regular p) (ha : a.Rows p) :
    (d.reset H a).K (H.decode p) = d.K (H.decode p) := by
  simp only [reset, K, Chart.decode]
  hmat [h.pd.mul ha]

private theorem reset_border (h : H.Regular p) (ha : a.Rows p) (e : ℕ) (g : QCol ℕ) :
    (d.reset H a).border (H.decode p) e 0 (g - H.U * a) =
      d.border (H.decode p) e a g := by
  rw [border, border, d.reset_K h ha]
  congr 1 <;> simp only [reset, Chart.decode] <;> qmat [h.pd.mul ha]

/-- Chart formula (for shear zero). -/
private def newChart (H : Chart) (e : ℕ) (g : QCol ℕ) : Chart where
  R := H.R + (-d.k⁻¹) • d.z.cov
  U := H.U - d.k⁻¹ • ((g + QMat.unitCol e) * d.z.adj)
  P := H.P + d.k⁻¹ • (g + QMat.unitCol e).cov
  scale := H.scale * d.k

omit [HMat.RegionTheory] in
private theorem newChart_move (X : HMat ℕ) (H : Chart) (e g) :
    (d.newChart H e g).move X = d.newChart (H.move X) e g := by
  simp only [newChart, Chart.move]
  rw [add_right_comm]

omit [HMat.RegionTheory] in
private theorem fields (U U' : QMat ℕ ℕ) (D D' : HMat ℕ) (q u : QCol ℕ) (c K : ℝ)
    (hc : 0 < c) (hk : 0 < K) (eqk : K = c - D.quad q)
    (eu : U' = U - c⁻¹ • (u * q.adj))
    (ed : D' = D + K⁻¹ • (D.mat * q).cov) :
    U' * D'.mat = U * D.mat +
      K⁻¹ • ((u - U * D.mat * q) * (-(D.mat * q)).adj) ∧
    c⁻¹ • u.cov + D'.push U' =
      D.push U + K⁻¹ • (u - U * D.mat * q).cov := by
  have dq : c⁻¹ • (D'.mat * q) = K⁻¹ • (D.mat * q) := by
    hmat [ed, D.pull_col q, eqk, hc, hk]
  have newC : U' * D'.mat = U * D.mat +
      K⁻¹ • ((u - U * D.mat * q) * (-(D.mat * q)).adj) := by
    hmat [eu, ed, dq]
  refine ⟨newC, ?_⟩
  have res : c⁻¹ • (u - U' * D'.mat * q) = K⁻¹ • (u - U * D.mat * q) := by
    hmat [newC, D.pull_col q, eqk, hc, hk]
  hmat [eu, newC, res]

private theorem newChart_spec (h : H.Regular p) (hq : d.z.Rows p)
    (pos : 0 < d.K (H.decode p)) (e : ℕ) (g : QCol ℕ) :
    (d.newChart H e g).Regular p ∧
    (d.newChart H e g).decode p = d.border (H.decode p) e 0 g := by
  let D := invert p H.R
  let K := d.K (H.decode p)
  let N := d.newChart H e g
  have eqk : K = d.k - D.quad d.z := rfl
  have hc : 0 < d.k :=
    lt_of_le_of_lt (HMat.quad_nonneg h.pd.inv.nonneg _) (sub_pos.mp pos)
  have factor : 1 + (-d.k⁻¹) * D.quad d.z = K / d.k := by
    qmat [eqk, hc]
  have qle : d.z.ColLE (HMat.diagId p).mat := QMat.colLE_diagId.mpr hq
  have volume : vol p N.R = vol p H.R * (K / d.k) := by
    have h1 := (probeCost p).capacity_cov h.pd.vol_pos qle (-d.k⁻¹)
    rwa [show (HMat.diagId p).tinv 0 H.R = D from rfl,
      factor, max_eq_left (div_pos pos hc).le] at h1
  have vn : 0 < vol p N.R := volume ▸ mul_pos h.pd.vol_pos (div_pos pos hc)
  constructor
  · exact ⟨h.cols.sub ((hq.adj.mul _).smul _),
      ⟨h.pd.on.add (hq.cov.smul _), vn⟩⟩
  have ed : invert p N.R = D + K⁻¹ • (D.mat * d.z).cov := by
    have h1 := (probeCost p).tinv_cov h.pd.vol_pos qle (t := -d.k⁻¹) vn
    rwa [show (HMat.diagId p).tinv 0 H.R = D from rfl, factor,
      show -d.k⁻¹ / (K / d.k) = -K⁻¹ by qmat [hc],
      neg_smul K⁻¹, sub_neg_eq_add] at h1
  have ef := fields H.U N.U D (invert p N.R) d.z
    (g + QMat.unitCol e) d.k K hc pos eqk rfl ed
  rw [border, zero_sub, Border.extend]
  rw [sub_add_eq_add_sub] -- move e
  apply Border.ext
  · change H.P + d.k⁻¹ • (g + QMat.unitCol e).cov + (invert p N.R).push N.U = _
    rw [add_assoc, ef.2, ← add_assoc]
    rfl
  · exact ef.1
  · change invert p N.R = D + K⁻¹ • (-(D.mat * d.z)).cov
    rw [QMat.cov_neg]
    exact ed
  · change H.scale * d.k * vol p N.R = (H.scale * vol p H.R) / K⁻¹
    qmat [volume, hc]

variable {X : HMat ℕ}

private theorem flow_zeroShear (h : H.Regular p) (hx : Input p X)
    (hq : d.z.Rows p) (pos : 0 < d.K (H.decode p)) (e : ℕ) (g : QCol ℕ) :
    0 < d.K ((H.move X).decode p) ∧
    (d.border (H.decode p) e 0 g).flow p X =
      d.border ((H.move X).decode p) e 0 g := by
  have hd := h.decode.D_anti (Input.zero p) hx.nonneg
  rw [h.decode.flow_zero, h.flow_decode] at hd
  have pos' : 0 < d.K ((H.move X).decode p) :=
    pos.trans_le (sub_le_sub_left (HMat.quad_le hd _) _)
  obtain ⟨hn, en⟩ := d.newChart_spec h hq pos e g
  obtain ⟨_, en'⟩ := d.newChart_spec (h.move hx) hq pos' e g
  refine ⟨pos', ?_⟩
  rw [← en, ← en', hn.flow_decode, newChart_move]

private theorem flow_shear (h : H.Regular p) (hx : Input p X)
    (hz : d.z.Rows p) (pos : 0 < d.K (H.decode p))
    (ha : a.Rows p) (e : ℕ) (g : QCol ℕ) :
    0 < (d.move a X).K ((H.move X).decode p) ∧
    (d.border (H.decode p) e a g).flow p X =
      (d.move a X).border ((H.move X).decode p) e a g := by
  rw [← reset_K _ (h.move hx) ha, ← reset_border _ h ha, ← reset_border (d.move ..) (h.move hx) ha,
    reset_move]
  exact flow_zeroShear _ h hx (hz.sub (h.pd.on.rows.mul _))
    ((d.reset_K h ha).symm ▸ pos) e _

variable {i : Stage}

private theorem flow_extStage (hi : i.border.Flowable p) (hx : Input p X)
    (hz : d.z.Rows p) (pos : 0 < d.K i.border)
    (ha : a.Rows p) (e : ℕ) (g : QCol ℕ) :
    0 < (d.move a X).K (i.flow p X).border ∧
    (d.extStage i e a g).flow p X = (d.move a X).extStage (i.flow p X) e a g := by
  have h := d.flow_shear hi.chart hx hz (by rwa [hi.decode_chart]) ha e g
  rw [← hi.chart.flow_decode, hi.decode_chart] at h
  exact ⟨h.1, Stage.ext rfl h.2⟩

/-- Shearing rule for the flow. -/
theorem flow (hi : i.border.Flowable p) (hx : Input p X)
    (hz : d.z.Rows p) (pos : 0 < d.K i.border)
    (ha : a.Rows p) (e : ℕ) :
    (d.stage i e a).flow p X = (d.move a X).stage (i.flow p X) e a :=
  (d.flow_extStage hi hx hz pos ha e 0).2

variable {k : Kinds} {work : Set ℕ} {e : ℕ}

section
omit [HMat.RegionTheory]

private theorem to_extStage (hi : i.Valid k work p) (mem : e ∈ work) (hne : e ∉ i.axes)
    (hz : k.Pin p (k e) d.z) (pos : 0 < d.K i.border)
    (ha : k.Pin p (k e) a) {g} (hg : k.Pin i.axes (k e) g) :
    i.To k work p (d.extStage i e a g) :=
  Stage.Step.to ⟨mem, hne, hg.sub (hi.border.C.mul_pin hz),
    ha.sub (hi.border.D.cross.mul_pin hz), inv_pos_of_pos pos⟩

theorem to_stage (hi : i.Valid k work p) (mem : e ∈ work) (hne : e ∉ i.axes)
    (hz : k.Pin p (k e) d.z) (pos : 0 < d.K i.border)
    (ha : k.Pin p (k e) a) :
    i.To k work p (d.stage i e a) :=
  d.to_extStage hi mem hne hz pos ha .zero

end

private theorem to_flow_aux (hi : i.Valid k work p) (hx : Push k p X)
    {x y t} (h : i.Step k work p e x y t) :
    (i.flow p X).To k work p ((i.extend e x y t).flow p X) := by
  let z : Dial := ⟨0, t⁻¹⟩
  have ek : z.K i.border = t⁻¹ := by simp [z, K]
  have ee : i.extend e x y t = z.extStage i e y x := by
    rw [extStage, border, ek]
    simp [z, Stage.extend]
  obtain ⟨hp, he⟩ := z.flow_extStage hi.flowable hx.input
    (by simp [z]) (by rw [ek]; exact inv_pos_of_pos h.pos) h.right.rows e x
  rw [ee, he]
  exact to_extStage _ (hi.flow hx) h.mem h.fresh
    (Kinds.Pin.zero.add (hx.valid.cross.mul_pin h.right)) hp h.right h.left

end Dial
end OAI.NumberTheory.BSD.RADCOM.C05.Post.Cult

namespace OAI.NumberTheory.BSD.RADCOM.C05.Post.Stage
open Cult

theorem To.flow [HMat.RegionTheory]
    {i j : Stage} {k : Kinds} {work : Set ℕ} {p : Finset ℕ} {X : HMat ℕ}
    (h : i.To k work p j) (hi : i.Valid k work p) (hx : Push k p X) :
    (i.flow p X).To k work p (j.flow p X) := by
  induction h with
  | refl => exact .refl
  | tail h g ih => exact ih.trans (Dial.to_flow_aux (h.valid hi) hx g)

end OAI.NumberTheory.BSD.RADCOM.C05.Post.Stage
