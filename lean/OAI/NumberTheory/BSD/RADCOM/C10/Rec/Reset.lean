module

public import OAI.NumberTheory.BSD.RADCOM.C10.Rec.Dock
public import OAI.NumberTheory.BSD.RADCOM.C10.Rec.FreezeLaw
import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Rank
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.InstallLink
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Cost
import OAI.NumberTheory.BSD.RADCOM.C10.Geo.Append
import OAI.NumberTheory.BSD.RADCOM.HMat.Tactic
import OAI.NumberTheory.BSD.RADCOM.HMat.LDL
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Positive return

A clear dock has residual exactly on target; sees a specified covariance
increment on installation; and is neutral on probe links. We use it to
revert positive shifts, preserving rank functions, inclusions, reached
bounds, and strength.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Stage
open Filter Topology

variable {s : Kit} {Ω : Samples} {D C : Type} {a : D → C}
  {S : Stage s Ω a}

structure Dock.Clear (d : S.Dock) (L : HMat S.I) : Prop where
  res (Z ω) : d.R.res (d.G.cov Z ω) = d.target
  select {Z} (h : Z ∈ d.G.dom) (ω) :
    (d.R.after (d.G.cov Z ω)).select d.e.pe.anc = S.cov Z ω + L
  dark : d.R.mat.adj * d.G.B = 0


private lemma exists_unit_res [Finite D] {c : ℝ} (hc : 0 < c)
    {Y : HMat D} (hY : Y.PosDef) :
    ∃ K H : QMat D D, K * H = 1 ∧ (1 - c • H.sq).PosDef ∧
      (1 - c • H.sq)⁻¹.push H = Y := by
  let M := Y⁻¹ + c • 1
  have hM : M.PosDef :=
    hY.inv.of_le (le_add_of_nonneg_right (HMat.posDef_one.smul hc).nonneg)
  obtain ⟨K, hK⟩ := HMat.exists_sq hM.nonneg
  let H := M⁻¹.mat * K.adj
  have hHK : H * K = 1 := by
    dsimp only [H]
    hmat [hM.mul_inv, hK]
  have hH : H.IsFullCol := QMat.isUnit_iff_isFullCol.mp (QMat.isUnit_of_mul_eq_one hHK)
  have hKH : K * H = 1 := (QMat.isUnit_of_mul_eq_one hHK).mul_right_inj.mp (by qmat [hHK])
  refine ⟨K, H, hKH, ?_⟩
  dsimp only [M] at hK
  have he : 1 - c • H.sq = Y⁻¹.pull H := by hmat [hK, hKH]
  rw [he]
  have hp : (Y⁻¹.pull H).PosDef := hY.inv.pull hH
  refine ⟨hp, ?_⟩
  have aux : Y⁻¹.mat * H * (Y⁻¹.pull H)⁻¹.mat = K.adj := by
    hmat [hp.mul_inv, hHK]
  hmat [aux, hHK, hY.mul_inv]


theorem exists_clear [Finite D] (S : Stage s Ω a)
    {A : QMat S.I D} (hA : A.Colored S.c a) {Y : HMat D} (hY : Y.PosDef) :
    ∃ d : S.Dock, d.Clear (Y.push A) := by
  let := Fintype.ofFinite D
  obtain ⟨c,hc,h⟩ := ((eventually_gt_atTop 0).and (S.eventually_enlarge A 0)).exists
  rw [zero_add] at h
  let g : S.toGeo.Append a := {
    cross := A
    bot := c • 1
    B := 0
    cross_color := hA
    bot_color := Geo.colored_smul _ QMat.Graded.one
    B_color := QMat.Graded.zero
    legal := h }
  obtain ⟨K,H,hK,hU,hY'⟩ := exists_unit_res hc hY
  let U := 1 - c • H.sq
  let R : Pins (S.I ⊕ D) := ⟨D, QMat.vcat 0 H⟩
  let d : S.Dock := {
    G := g.geo
    e := g.extension
    R := R
    free := S.P.free_addEmb_inl R K hK
    target := U
    pos := hU
    le := sub_le_self _ (smul_nonneg hc.le H.sq_nonneg) }
  have hcov (Z ω) : d.G.cov Z ω = (S.cov Z ω).block A (c • 1) := by
    change g.geo.cov Z ω = _
    rw [g.geo_cov]
    change (S.cov Z ω).block (A + S.B * Z.mat * QMat.adj 0)
      (c • 1 + Z.push 0) = _
    simp

  have hr (Z ω) : d.R.res (d.G.cov Z ω) = d.target := by
    rw [hcov]
    change 1 - ((S.cov Z ω).block A (c • 1)).pull (QMat.vcat 0 H) = 1 - c • H.sq
    hmat
  refine ⟨d, hr, ?_, ?_⟩
  · intro Z hZ ω
    have hp : (d.R.res (d.G.cov Z ω)).PosDef := by rw [hr]; exact d.pos
    rw [d.R.after_eq (d.G.cov_legal hZ ω).pos hp, hr, hcov]
    let M := (S.cov Z ω).block A (c • 1)
    change (M + U⁻¹.push (M.mat * (QMat.vcat 0 H))).select Sum.inl = _
    change U⁻¹.push H = Y at hY'
    rw [← hY']
    dsimp only [M]
    hmat
  · change (QMat.vcat 0 H).adj * (S.B.vcat 0) = (0 : QMat D D)
    hmat


namespace Dock.Clear

variable [s.Law] {d : S.Dock} {Z : HMat D}

lemma ρ {L} (h : d.Clear L) (hZ : Z ∈ d.G.dom) (U : S.Tpl) :
    d.T.ρ Z (d.descend U) = S.avg (fun ω => U.rk (S.cov Z ω + L)) := by
  refine d.extn.avg_eq (fun ω => ?_)
  change (d.descend U).rk (d.G.cov Z ω) = _
  rw [d.rk_descend_target U (d.G.cov_legal hZ ω) (h.res Z ω), h.select hZ, d.extn_W]

variable {Y : HMat D} (h : d.Clear (Y.push S.B))
include h

omit [s.Law] in
lemma select_pos (hZ : Z ∈ d.G.dom) (ω) :
    (d.R.after (d.G.cov Z ω)).select d.e.pe.anc = S.cov (Y + Z) ω := by
  rw [h.select hZ]
  unfold Geo.cov Geo.base
  hmat

lemma ρ_pos (hZ : Z ∈ d.G.dom) (U : S.Tpl) :
    d.T.ρ Z (d.descend U) = S.ρ (Y + Z) U := by
  rw [h.ρ hZ]
  exact congrArg S.avg (funext fun ω => by
    rw [← h.select hZ, h.select_pos hZ])

lemma reached (hZ : Z ∈ d.G.dom) {U : S.Tpl} {x : QCol D} {ω c}
    (hu : U.BReached (S.cov (Y + Z) ω) (S.B * x) c) :
    (d.descend U).BReached (d.G.cov Z ω) (d.G.B * x) (c * d.W.rk) := by
  have hr : (d.R.res (d.G.cov Z ω)).PosDef := by rw [h.res]; exact d.pos
  have hd : d.R.mat.adj * (d.G.B * x) = 0 := by
    rw [← QMat.mul_assoc, h.dark, QMat.zero_mul]
  refine (d.reached_descend (c := c) ?_ hr (le_refl 0)).weaken ?_
  · rw [h.select_pos hZ, d.R.afterLink_eq_self hd, ← QMat.mul_assoc, d.e.B_eq]
    exact hu
  rw [hd, Kit.M, HMat.quad_zero, mul_zero, zero_mul, sub_zero, d.rk_W, mul_comm c]
  conv => lhs; rw [← h.res Z ω]
  refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ?_) (pow_nonneg hr.det_pos.le _)
  exact Term.F_nonneg (d.split.legal_after (d.G.cov_legal hZ ω) hr) _ _ le_rfl le_rfl

lemma bare (hZ : Z ∈ d.G.dom) {U : S.Tpl} {x : QCol D} {g}
    (hu : S.Bare (Y + Z) U x g) :
    d.T.Bare Z (d.descend U) x g := by
  intro b hb
  obtain ⟨f,hf,hr,ha⟩ := hu b hb
  refine ⟨_, hf.mul continuous_const, fun ω => h.reached hZ (hr ω), ?_⟩
  exact ha.trans_eq (d.extn.avg_eq (fun _ => rfl)).symm


lemma strong [Finite D] (hZ : Z ∈ d.G.dom) {U : S.Tpl} {Q}
    (hu : S.Strong (Y + Z) U Q) :
    d.T.Strong Z (d.descend U) Q := by
  refine ⟨hu.nonpos, fun x => h.bare hZ (hu.bare x), ?_⟩
  intro V hV c hc
  let f := (S.ρ · U)
  have he : (d.T.ρ · (d.descend U)) =ᶠ[𝓝 Z] (fun w => f (Y + w)) :=
    (d.G.isOpen_dom.eventually_mem hZ).mono fun _ hw => h.ρ_pos hw U
  have ht : Tendsto (Y + ·) (𝓝 Z) (𝓝 (Y + Z)) := continuousAt_const.add continuousAt_id
  filter_upwards [ht.eventually (hu.lower hV c hc), he.eventuallyEq_nhds] with w hl he
  intro hw
  rw [he.differentiableAt_iff, he.fderiv_eq, fderiv_comp_add_left,
    differentiableAt_comp_add_left]
  exact hl (by simpa using hw)

end Dock.Clear

theorem posReturn (s : Kit) [s.Law] : s.PosReturn where
  reset S _ hZ :=
    let ⟨d, h⟩ := S.exists_clear S.B_color hZ
    ⟨d.T, d.extn, d.descend, d.descend_mono, d.descend_le,
      fun _ hV => h.ρ_pos (d.G.mem_dom hV)⟩

end OAI.NumberTheory.BSD.RADCOM.C10.Stage
