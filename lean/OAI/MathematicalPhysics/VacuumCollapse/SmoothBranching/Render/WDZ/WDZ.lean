module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.WDZ.WDZAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GravityBounds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSignatureTopology
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix

/-!
# Weighted gauge operator facts

Actual variables (`Log`), relation to unweighted gauge operators,
dilation and regularity facts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.WDZ

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open EAlg Cyl Ultra _root_.Set _root_.Matrix Gravity
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "T" => V 4
local notation "U" => Mat 4 10

/-- The coefficient as linear map. -/
def lumpL : T →L[ℝ] U :=
  LinearMap.toContinuousLinearMap
    { toFun := lump
      map_add' := by
        intro a b
        simp [lump, add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro c a
        simp [lump, mul_smul, Finset.smul_sum] }

def pack : T →L[ℝ] Block := ContinuousLinearMap.prod 0 (.prod 0 lumpL)

theorem lumpL_apply (a) : lumpL a = lump a := rfl

variable {g : Tensor} {b : BlockField} {w : VField} {Ω : T → ℝ} {x : T} {a : ℝ}

@[simp] theorem tilt_zero (b) : tilt 0 b = b := by
  ext1 x
  change b x + pack 0 = _
  rw [map_zero, add_zero]

theorem tilt_tilt (w w' b) :
    tilt w (tilt w' b) = tilt (w+w') b := by
  ext1 x
  change b x + pack (w' x) + pack (w x) = b x + pack (w x + w' x)
  rw [map_add, add_comm (pack (w x)), add_assoc]

theorem tilt_A (w b x) : (tilt w b x).A = (b x).A := by simp [tilt, Block.A]

theorem tilt_B (w b x) : (tilt w b x).B = (b x).B := by simp [tilt, Block.B]

theorem tilt_gamma (w b x) : (tilt w b x).gamma = (b x).gamma + lump (w x) := rfl

theorem tilt_pos (w) (h : b.Pos) : (tilt w b).Pos := by
  intro x hx
  rw [Block.Pos, tilt_A, tilt_B]
  exact h hx

@[simp] theorem block_zero (g) : block g 0 = canonical g := by simp [block]

theorem block_pos (g w) : (block g w).Pos := by
  rw [block]
  exact tilt_pos _ (canonical_pos g)

theorem Z_eq (g w u) : Z (block g w) w u = gaugeZ (tilt w (canonical g)) u := by
  rw [Z, block, tilt_tilt, two_smul, neg_add_cancel_left]

@[simp] theorem D_zero (g s) : D g 0 s = divert g s := by
  simp [D, ← lumpL_apply, puncture]; rfl

@[simp] theorem Z_zero (b u) : Z b 0 u = gaugeZ b u := by simp [Z]

@[simp] theorem D_at_zero (g w s) : D g w s 0 = 0 := by simp [D]

@[simp] theorem Z_at_zero (b w u) : Z b w u 0 = 0 := by simp [Z]

theorem block_dilate (ha : 0 < a) (g w) :
    block (dilate a g) (dilate a w) = dilate a (block g w) := by
  rw [block, canonical_dilate ha, block]
  rfl

theorem block_scroll (g w j) :
    block (scroll j g) (scroll j w) = scroll j (block g w) := block_dilate (by positivity) _ _

theorem D_dilate (ha : 0 < a) (g w s) :
    D (dilate a g) (dilate a w) (dilate a s) = dilate a (D g w s) := by
  rw [D, D, divert_dilate ha, map_add]
  congr 1
  funext x
  rw [dilate_apply]
  by_cases hx : x = 0
  · simp [hx]
  rw [puncture_eq _ hx, puncture_eq _ (smul_ne_zero ha.ne' hx)]
  rfl

theorem Z_dilate (ha : 0 < a) (b w u) :
    Z (dilate a b) (dilate a w) (dilate a u) = dilate a (Z b w u) := by
  rw [Z, Z, ← gaugeZ_dilate ha]
  rfl

theorem D_linear (g w) : Linear 1 (D g w) where
  add hs ht := by
    funext x
    by_cases hx : x = 0
    · simp [hx]
    simp only [D, Pi.add_apply, (divert_linear g).add hs ht, puncture_eq _ hx, mulVec_add]
    abel
  smul c s := by
    funext x
    by_cases hx : x = 0
    · simp [hx]
    simp only [D, Pi.add_apply, Pi.smul_apply, (divert_linear g).smul, puncture_eq _ hx,
      mulVec_smul, smul_add]

theorem Z_linear (b w) : Linear 1 (Z b w) := by
  unfold Z
  exact gaugeZ_linear _

namespace Log

theorem dlog (hp : ∀ x, x ≠ 0 → 0 < Ω x)
    (hd : ∀ x, x ≠ 0 → DifferentiableAt ℝ Ω x) : Log Ω (WDZ.dlog Ω) :=
  ⟨hp, hd, fun x hx i => by rw [WDZ.dlog, puncture_eq _ hx, mul_div_cancel₀ _ (hp x hx).ne']⟩

variable (h : Log Ω w)
include h

private theorem jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : T → E}
    (hx : x ≠ 0) (hf : IsCd 1 f) (i) :
    (rj1 (Ω • f) x).2 i = Ω x • (w x i • f x + (rj1 f x).2 i) := by
  change rad x • pd i (Ω • f) x = _
  rw [pd_smul (h.diff x hx) ((hf.contDiffAt hx).differentiableAt one_ne_zero),
    smul_add, smul_smul, h.eq x hx, mul_smul, smul_comm (rad x), smul_add]
  rfl

theorem divert_eq (g) {s : Tensor} (hs : IsCd 1 s) : divert g (Ω • s) = Ω • D g w s := by
  funext x
  by_cases hx : x = 0
  · simp [hx]
  simp only [D, Pi.smul_apply', Pi.add_apply, divert, puncture_eq _ hx, dJet, dvg, h.jet hx hs,
    rj1_fst, mulVec_smul, mulVec_add, lump, sum_mulVec, smul_mulVec]

  simp only [smul_comm (dir x _) (Ω x), ← Finset.smul_sum, Finset.sum_add_distrib]
  module

theorem gaugeZ_eq (b) {u : VField} (hu : IsCd 1 u) :
    gaugeZ b (Ω • u) = Ω • Z b w u := by
  funext x
  by_cases hx : x = 0
  · simp [hx]
  simp only [Z, gaugeZ, zJet, puncture_eq _ hx, tilt_B, tilt_gamma, Pi.neg_apply,
    h.jet hx hu, rj1_fst, Pi.smul_apply']
  rw [← mulVec_smul]
  congr 1
  simp only [mulVec_sub, mulVec_add, mulVec_smul, transpose_add, add_mulVec, lump,
    transpose_sum, transpose_smul, sum_mulVec, smul_mulVec, Pi.neg_apply]
  simp only [smul_comm (dir x _) (Ω x), Finset.sum_sub_distrib, ← Finset.smul_sum,
    Finset.sum_add_distrib, neg_smul, Finset.sum_neg_distrib]
  module

end Log

variable {u : VField} {k : ℕ}

theorem tilt_isCd {n : WithTop ℕ∞} (cw : IsCd n w) (cb : IsCd n b) :
    IsCd n (tilt w b) :=
  cb.add (cw.clm_comp pack)

theorem Z_isCd {n : WithTop ℕ∞} (cb : IsCd n b) (cw : IsCd n w) (cu : IsCd (n+1) u) :
    IsCd n (Z b w u) := by
  rw [Z]
  exact gaugeZ_isCd (tilt_isCd cw.neg cb) cu

theorem tilt_mem (cw : (cdGauge k).mem w) (cb : (cdGauge k).mem b) :
    (cdGauge k).mem (tilt w b) :=
  (cdGauge_valid _).add_mem cb (let ⟨_, cw⟩ := cw; ⟨_, CdBall.clm_comp cw pack⟩)

theorem block_eq (g w) :
    block g w = canonical g + (2:ℝ) • (pack ∘ w) := by
  rw [block]
  exact funext fun x => congr_arg (_ + ·) (map_smul pack _ _)

theorem Robust.good (h : Robust g) : Good g :=
  let ⟨_, _, hr, h⟩ := h
  fun _ hx => h _ (hr hx)

theorem Robust.det (h : Robust g) :
    ∃ N > 0, ∀ x : T, x ≠ 0 → 1 ≤ N * |(mat (g x)).det| := by
  obtain ⟨K, hK, hr, h⟩ := h
  have ne : K.Nonempty := by
    obtain ⟨x, hx⟩ := exists_ne (0:T)
    exact ⟨_, hr hx⟩
  obtain ⟨a, ha, hm⟩ := hK.exists_isMinOn ne mat.continuous.matrix_det.abs.continuousOn

  have hp := abs_pos.mpr (h a ha).det_ne
  exact ⟨_, inv_pos.mpr hp, fun x hx => (le_inv_mul_iff₀ hp).mpr (by rw [mul_one]; exact hm (hr hx))⟩

theorem block_mem (hg : Robust g) (cg : (cdGauge (k+1)).mem g) (cw : (cdGauge k).mem w) :
    (cdGauge k).mem (block g w) := by
  rw [block]
  refine tilt_mem ((cdGauge_valid _).smul_mem _ cw) ?_
  obtain ⟨M, cg⟩ := cg
  obtain ⟨N, _, h⟩ := hg.det
  obtain ⟨_, _, hb⟩ := (canonical_controls k).bound M N
  exact ⟨_, hb cg h⟩

private theorem safe {A C E : Type} [AddCommGroup A] [AddCommGroup C] [Module ℝ A] [Module ℝ C]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Source A} {t : Source C}
    {f : A × C → T → E} (h : Controls (s.withRight t) k f)
    {a : A} {c : C} (ha : s.space.mem a) (hc : t.space.mem c)
    (hs : ∃ N, ∀ x : T, x ≠ 0 → s.safe x N a) :
    (cdGauge k).mem (f (a, c)) := by
  obtain ⟨N, hs⟩ := hs
  obtain ⟨M, ha⟩ := ha
  obtain ⟨L, hc⟩ := hc
  obtain ⟨_, _, hb⟩ := h.bound (max M L) N
  exact ⟨_, hb ⟨s.valid.mono ha (le_max_left ..), t.valid.mono hc (le_max_right ..)⟩ hs⟩

theorem Z_mem (cb : (cdGauge k).mem b) (cw : (cdGauge k).mem w)
    (cu : (cdGauge (k+1)).mem u) :
    (cdGauge k).mem (Z b w u) := by
  rw [Z]
  exact safe (gaugeZ_controls k)
    (tilt_mem ((cdGauge_valid _).neg_mem cw) cb) cu ⟨0, fun _ _ => trivial⟩

theorem D_mem (hg : Robust g) (cg : (cdGauge (k+1)).mem g) (cw : (cdGauge k).mem w)
    {s : Tensor} (cs : (cdGauge (k+1)).mem s) :
    (cdGauge k).mem (D g w s) := by
  rw [D]
  apply (cdGauge_valid _).add_mem
  · obtain ⟨_, _, h⟩ := hg.det
    exact safe (divert_controls k) cg cs ⟨_, h⟩
  let hu := ((Controls.fieldFst (E := T) k _).pair
    (Controls.fieldSnd (E := Ten ℝ) _ k)).post_all (fun y => lumpL y.1 *ᵥ y.2)
    (fun y => (lumpL.contDiff.comp_contDiffAt y contDiffAt_fst).matrix_mulVec contDiffAt_snd)
  obtain ⟨_, cs⟩ := cs
  exact safe hu cw ⟨_, CdBall.lower cs (Nat.le_succ ..)⟩ ⟨0, fun _ _ => trivial⟩

theorem Trivial.kill (ht : Trivial g w b)
    (h : Log Ω w) (cw : IsCd 1 w) (cb : IsCd 1 b)
    (cu : (cdGauge 3).mem u)
    (hd : divert g (gaugeZ b (Ω • u)) = 0) : u = 0 := by
  have hc : IsCd 2 u :=
    let ⟨_, h⟩ := cu; (CdBall.isCd h).of_le (by decide)
  apply ht cu
  rw [h.gaugeZ_eq b (hc.of_le (by decide)), h.divert_eq g (Z_isCd cb cw hc)] at hd
  funext x
  by_cases hx : x = 0
  · simp [hx]
  exact (smul_eq_zero.mp (congrFun hd x)).resolve_left (h.pos x hx).ne'

theorem Projects.actual {F R : Tensor} (hp : Projects k g w F u R)
    (h : Log Ω w) (hk : 1 ≤ k) :
    Ω • F = Ω • R + gaugeZ (block g w) (Ω • u) ∧ divert g (Ω • R) = 0 := by
  obtain ⟨⟨_, cu⟩, ⟨_, cr⟩, he, hd⟩ := hp
  rw [h.gaugeZ_eq _ ((CdBall.lower cu hk).isCd), he, smul_add,
    h.divert_eq _ ((CdBall.lower cr hk).isCd), hd, smul_zero]
  trivial

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.WDZ
