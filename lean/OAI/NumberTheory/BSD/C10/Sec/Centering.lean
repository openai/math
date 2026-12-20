module

public import OAI.NumberTheory.BSD.C10.Sec.Raw
public import OAI.NumberTheory.BSD.C09.Spread.Transfer
public import OAI.NumberTheory.BSD.C09.Center.API
import OAI.NumberTheory.BSD.C09.Quaternion.Basic

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10

open Filter Topology Real
open scoped Quaternion

theorem tendsto_indFilter {X : Type*} [TopologicalSpace X]
    {f : Ind → X} {g : ℕ → X} {x : X}
    (hf : ∀ n, Tendsto (fun w => f (n,w)) free (𝓝 (g n))) (hg : Tendsto g free (𝓝 x)) :
    Tendsto f indFilter (𝓝 x) := by
  rw [(nhds_basis_opens x).tendsto_right_iff]
  intro s hs
  rw [eventually_indFilter]
  exact (hg.eventually (show ∀ᶠ y in 𝓝 x, y ∈ s from hs.2.mem_nhds hs.1)).mono
    fun n hn => hf n (hs.2.mem_nhds hn)

theorem tendsto_indFilter_iff {X : Type*} [TopologicalSpace X] [RegularSpace X]
    {f : Ind → X} {g : ℕ → X} {x : X}
    (hf : ∀ n, Tendsto (fun w => f (n,w)) free (𝓝 (g n))) :
    Tendsto f indFilter (𝓝 x) ↔ Tendsto g free (𝓝 x) := by
  refine ⟨fun h => ?_, tendsto_indFilter hf⟩
  rw [(closed_nhds_basis x).tendsto_right_iff]
  intro s hs
  have hx : ∀ᶠ i in indFilter, f i ∈ s := h hs.1
  exact (eventually_indFilter.mp hx).mono fun n hn => hs.2.mem_of_tendsto (hf n) hn

theorem tendsto_spanN : Tendsto (fun n : ℕ => n+1) free atTop :=
  tendsto_atTop_mono (fun n => Nat.le_succ n) (tendsto_id.mono_left free_le)

theorem tendsto_win (n : ℕ) : Tendsto (fun w => win (n,w)) free atTop :=
  tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.mono_left free_le)

theorem window_width (i : Ind) (d : ℝ) :
    2 * win i + d - (win i + d) = win i := by ring

/-- Wave limits for converging target mixed degree. -/
theorem tendsto_windowWave (n : ℕ) {q : ℕ → ℍ} {d : ℕ → ℝ} {z : ℍ}
    (hq : Tendsto q free (𝓝 z)) (hd : ∃ C, ∀ w, C ≤ d w) :
    Tendsto (fun w => (windowWave (n,w) (d w) (q w)).q) free (𝓝 z) ∧
    Tendsto (fun w => (windowWave (n,w) (d w) (q w)).err) free (𝓝 0) ∧
    Tendsto (fun w => (windowWave (n,w) (d w) (q w)).mass) free (𝓝 0) := by
  have hw := tendsto_win n
  have hl : ∀ᶠ w in free, 1 < 2 * win (n,w) + d w - (win (n,w) + d w) := by
    simp only [window_width]
    exact hw.eventually (eventually_gt_atTop 1)
  unfold windowWave
  refine ⟨hq.congr' ?_, ?_, ?_⟩
  · exact hl.mono fun w h => (WaveSum.q_single _ h).symm
  · refine ((hq.norm.const_mul 8).div_atTop (tendsto_sqrt_atTop.comp hw)).congr' ?_
    filter_upwards [hl] with w h
    rw [WaveSum.err_single _ h, window_width]
    rfl
  · obtain ⟨C,hC⟩ := hd
    have ha : Tendsto (fun w => win (n,w) + d w) free atTop :=
      tendsto_atTop_mono (fun w => add_le_add le_rfl (hC w))
        (tendsto_atTop_add_const_right _ C hw)
    have hb : Tendsto (fun w => 2 * win (n,w) + d w) free atTop := by
      simp only [two_mul, add_assoc]
      exact hw.atTop_add_atTop ha
    have he {f : ℕ → ℝ} (h : Tendsto f free atTop) :
        Tendsto (fun w => exp (-f w / 2)) free (𝓝 0) :=
      tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp h).atBot_div_const (by norm_num))
    rw [← zero_mul (2 * (0 - 0) : ℝ)]
    refine (((hq.norm.const_mul 8).div_atTop hw).mul
      (((he ha).sub (he hb)).const_mul 2)).congr' ?_
    filter_upwards [hl] with w h
    rw [WaveSum.mass_single _ h, window_width]

namespace QAtom
variable (u : QAtom)

/-- Inner-limit query (expansion count n+1). -/
def fixQ (n : ℕ) : ℍ := limUnder free (fun w => u.actual (n,w))

theorem tendsto_actual (n : ℕ) :
    Tendsto (fun w => u.actual (n,w)) free (𝓝 (u.fixQ n)) := by
  obtain ⟨C,hC⟩ := u.actual_bound
  let l := free.map (fun w => u.actual (n,w))
  have hl : (l : Filter ℍ) ≤ 𝓟 (Metric.closedBall 0 C) := by
    rw [le_principal_iff]
    change ∀ᶠ w in free, u.actual (n,w) ∈ Metric.closedBall 0 C
    simp only [Metric.mem_closedBall, dist_zero_right]
    exact Eventually.of_forall fun _ => hC _
  obtain ⟨z,-,hz⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds l hl
  change Tendsto (fun w => u.actual (n,w)) free (𝓝 z) at hz
  rwa [fixQ, hz.limUnder_eq]

theorem tendsto_fixQ : Tendsto u.fixQ free (𝓝 u.q) :=
  (tendsto_indFilter_iff u.tendsto_actual).mp u.lim

@[simp] theorem fixQ_const (q : ℍ) (n : ℕ) : (const q).fixQ n = q :=
  tendsto_nhds_unique ((const q).tendsto_actual n) tendsto_const_nhds

@[simp] theorem fixQ_zero (n : ℕ) : (0 : QAtom).fixQ n = 0 := fixQ_const _ _

theorem tendsto_wave (n : ℕ) :
    Tendsto (fun w => (u.wave (n,w)).q) free
      (𝓝 ((1 / √((n+1 : ℕ) : ℝ)) • u.fixQ n)) ∧
    Tendsto (fun w => (u.wave (n,w)).err) free (𝓝 0) ∧
    Tendsto (fun w => (u.wave (n,w)).mass) free (𝓝 0) := by
  obtain ⟨C,hC⟩ := u.offset_bound
  exact tendsto_windowWave n ((u.tendsto_actual n).const_smul _) ⟨C,fun _ => hC _⟩

end QAtom

namespace AuxClone

theorem tendsto_wave (a n : ℕ) (d : ℝ) (k : ℕ) (q : ℍ) :
    Tendsto (fun w => (wave a (n,w) d k q).q) free (𝓝 (deg a (n+1) d k q)) ∧
    Tendsto (fun w => (wave a (n,w) d k q).err) free (𝓝 0) ∧
    Tendsto (fun w => (wave a (n,w) d k q).mass) free (𝓝 0) :=
  tendsto_windowWave n tendsto_const_nhds ⟨0,fun _ => le_rfl⟩

end AuxClone

end OAI.NumberTheory.BSD.C10

namespace OAI.NumberTheory.BSD.C10.Config

open Real
open scoped Quaternion

variable (c : Cfg) (a : ℕ)

def spreadFactor : c.Spd → ℝ :=
  Sum.elim 1 (fun j => (√(c.auxDiag j))⁻¹)

def preFactor : c.Axis → ℝ := Sum.elim 1 c.spreadFactor

def postFactor {n : ℕ} : c.NodeAll n → ℝ :=
  viaElim
    (Sum.elim 1 (fun x => √(AuxClone.baseLen a (c.auxDiag x.1) x.2)))
    1

def expanded (n : ℕ) (D : QHerm c.Axis) : QHerm (c.NodeAll n) :=
  ((D.weight c.preFactor).expand a n).weight (c.postFactor a)

variable {n : ℕ}

/-- Which collapsed axis gave rise to this vertex? -/
def axisOfNode : c.NodeAll n → c.Axis :=
  Sum.map _root_.id Prod.fst

def expandFactor : c.NodeAll n → ℝ :=
  ((c.preFactor ∘ c.axisOfNode) *
    Sum.elim (1 : c.Vert → ℝ) (fun _ => 1 / √n)) * c.postFactor a

def expandCol (n : ℕ) (x : QCol c.Axis) : QCol (c.NodeAll n) :=
  Matrix.of fun z i => c.expandFactor a z • x (c.axisOfNode z) i

theorem expandCol_apply (x : QCol c.Axis) (z : c.NodeAll n) (i) :
    c.expandCol a n x z i = c.expandFactor a z • x (c.axisOfNode z) i := rfl

@[simp] theorem spreadFactor_anc (b : c.A) : c.spreadFactor (.inl b) = 1 := rfl

@[simp] theorem spreadFactor_aux (j : c.aux.ix) :
    c.spreadFactor (.inr j) = (√(c.auxDiag j))⁻¹ := rfl

theorem spreadFactor_pos (j : c.Spd) : 0 < c.spreadFactor j := by
  cases j with
  | inl _ => exact one_pos
  | inr j => exact inv_pos.mpr (sqrt_pos.mpr (c.auxDiag_pos j))

@[simp] theorem preFactor_inl (v : c.Vert) : c.preFactor (.inl v) = 1 := rfl

@[simp] theorem preFactor_inr (j : c.Spd) :
    c.preFactor (.inr j) = c.spreadFactor j := rfl

theorem preFactor_pos (i : c.Axis) : 0 < c.preFactor i := by
  cases i with
  | inl _ => exact one_pos
  | inr j => exact c.spreadFactor_pos j

@[simp] theorem postFactor_ord (v : c.Vert) :
    c.postFactor a (n := n) (.inl v) = 1 := rfl

@[simp] theorem postFactor_anc (b : c.A) (k : Fin n) :
    c.postFactor a (.inr (.inl b,k)) = 1 := rfl

@[simp] theorem postFactor_aux (j : c.aux.ix) (k : Fin n) :
    c.postFactor a (.inr (.inr j,k)) =
      √(AuxClone.baseLen a (c.auxDiag j) k) := rfl

theorem postFactor_pos (z : c.NodeAll n) : 0 < c.postFactor a z := by
  rcases z with v | ⟨b | j, k⟩
  · exact one_pos
  · exact one_pos
  · exact sqrt_pos.mpr (AuxClone.baseLen_pos a (c.auxDiag_pos j) k)

@[simp] theorem axisOfNode_inl (v : c.Vert) :
    c.axisOfNode (n := n) (.inl v) = .inl v := rfl

@[simp] theorem axisOfNode_inr (x : c.Spd × Fin n) :
    c.axisOfNode (.inr x) = .inr x.1 := rfl

@[simp] theorem expandFactor_ord (v : c.Vert) :
    c.expandFactor a (n := n) (.inl v) = 1 := by simp [expandFactor]

@[simp] theorem expandFactor_anc (b : c.A) (k : Fin n) :
    c.expandFactor a (.inr (.inl b,k)) = 1 / √n := by simp [expandFactor]

@[simp] theorem expandFactor_aux (j : c.aux.ix) (k : Fin n) :
    c.expandFactor a (.inr (.inr j,k)) =
      (√(c.auxDiag j))⁻¹ * (1 / √n) * √(AuxClone.baseLen a (c.auxDiag j) k) := rfl

variable (n)

private theorem add_weight {ι : Type} (A B : QHerm ι) (w : ι → ℝ) :
    (A + B).weight w = A.weight w + B.weight w := by
  refine QHerm.ext (Matrix.ext fun i j => ?_)
  simp [smul_add]

theorem expanded_affine (D F : QHerm c.Axis) :
    c.expanded a n (D + F) =
      c.expanded a n D + (F.submatrix c.axisOfNode).weight (c.expandFactor a) := by
  unfold expanded QHerm.expand QHerm.transfer
  rw [add_weight D F, add_sub_right_comm, QHerm.submatrix_add,
    add_weight _ (QHerm.submatrix _ _), add_right_comm, add_weight, QHerm.submatrix_weight F,
    QHerm.weight_weight (F.submatrix _), QHerm.weight_weight (F.submatrix _)]
  rfl

theorem expanded_add_rankOne (D : QHerm c.Axis) (s : ℝ) (x : QCol c.Axis) :
    c.expanded a n (D + s • .rankOne x) =
      c.expanded a n D + s • .rankOne (c.expandCol a n x) := by
  rw [expanded_affine]
  refine congrArg (c.expanded a n D + ·) (QHerm.ext (Matrix.ext fun i j => ?_))
  simp only [QHerm.weight_apply, QHerm.submatrix_m, QHerm.smul_m, Matrix.submatrix_apply,
    Matrix.smul_apply, QHerm.rankOne_apply, expandCol_apply, star_smul, star_trivial]
  rw [smul_mul_assoc, mul_smul_comm, smul_comm _ s, ← smul_smul]

@[simp] theorem expandCol_e_inl (v : c.Vert) :
    c.expandCol a n (QCol.e (.inl v)) = QCol.e (.inl v) := by
  refine Matrix.ext ?_
  rintro (_ | _) _
  · simp [expandCol_apply]
  · simp [expandCol_apply]

theorem expanded_sub_ord (D : QHerm c.Axis) (v : c.Vert) (t : ℝ) :
    c.expanded a n (D - .spike (.inl v) t) =
      c.expanded a n D - .spike (.inl v) t := by
  simp only [QHerm.spike_eq, QHerm.diagonal_single, sub_eq_add_neg, ← neg_smul,
    expanded_add_rankOne, expandCol_e_inl]

variable {n}

theorem expanded_ll (D : QHerm c.Axis) (v w : c.Vert) :
    c.expanded a n D (.inl v) (.inl w) = D (.inl v) (.inl w) := by
  simp [expanded, QHerm.expand_ll]

theorem expanded_lr (D : QHerm c.Axis) (v : c.Vert) (x : c.Spd × Fin n) :
    c.expanded a n D (.inl v) (.inr x) =
      c.expandFactor a (.inr x) • D (.inl v) (.inr x.1) := by
  simp only [expanded, QHerm.weight_apply, QHerm.expand_lr, preFactor_inl, preFactor_inr,
    postFactor_ord, one_mul, expandFactor, Pi.mul_apply, Function.comp_apply, axisOfNode_inr,
    Sum.elim_inr, smul_smul]
  rw [mul_comm (1 / _), mul_comm (c.postFactor a _)]

theorem expanded_rl (D : QHerm c.Axis) (x : c.Spd × Fin n) (v : c.Vert) :
    c.expanded a n D (.inr x) (.inl v) =
      c.expandFactor a (.inr x) • D (.inr x.1) (.inl v) := by
  rw [← QHerm.star_apply, expanded_lr, star_smul, star_trivial, QHerm.star_apply]

theorem expanded_rr (D : QHerm c.Axis) (x y : c.Spd × Fin n) :
    c.expanded a n D (.inr x) (.inr y) =
      (c.postFactor a (.inr x) * c.postFactor a (.inr y)) •
        ((n : ℝ)⁻¹ •
          ((c.spreadFactor x.1 * c.spreadFactor y.1) • D (.inr x.1) (.inr y.1)
            - if x.1 = y.1 then 1 else 0)
          + if x = y then (((a : ℝ)⁻¹ : ℝ) : ℍ) else 0) := by
  simp only [expanded, QHerm.weight_apply, QHerm.expand_rr, preFactor_inr]

end OAI.NumberTheory.BSD.C10.Config

namespace OAI.NumberTheory.BSD.C10.Config.Hom
variable {c d : Cfg} (f : c.Hom d) (a : ℕ) {n : ℕ}

@[simp] theorem spreadFactor_spd (i : c.Spd) :
    d.spreadFactor (f.spd i) = c.spreadFactor i := by cases i <;> simp

@[simp] theorem preFactor_axis (i : c.Axis) :
    d.preFactor (f.axis i) = c.preFactor i := by cases i <;> simp

@[simp] theorem postFactor_nodeAll (z : c.NodeAll n) :
    d.postFactor a (f.nodeAll z) = c.postFactor a z := by
  rcases z with v | ⟨b | j,k⟩ <;> simp

@[simp] theorem axisOfNode_nodeAll (z : c.NodeAll n) :
    d.axisOfNode (f.nodeAll z) = f.axis (c.axisOfNode z) := by cases z <;> rfl

@[simp] theorem expandFactor_nodeAll (z : c.NodeAll n) :
    d.expandFactor a (f.nodeAll z) = c.expandFactor a z := by
  rcases z with v | ⟨b | j,k⟩ <;> simp

theorem expandCol_submatrix (n : ℕ) (x : QCol d.Axis) :
    (d.expandCol a n x).submatrix f.nodeAll _root_.id =
      c.expandCol a n (x.submatrix f.axis _root_.id) := by
  exact Matrix.ext fun i j => by simp [expandCol_apply]

theorem pre_submatrix (D : QHerm d.Axis) :
    (D.weight d.preFactor).submatrix f.axis =
      (D.submatrix f.axis).weight c.preFactor := by
  rw [QHerm.submatrix_weight, show d.preFactor ∘ f.axis = c.preFactor from
    funext f.preFactor_axis]

theorem expanded_submatrix (n : ℕ) (D : QHerm d.Axis) :
    (d.expanded a n D).submatrix f.nodeAll =
      c.expanded a n (D.submatrix f.axis) := by
  have he (B : QHerm d.Axis) : (B.expand a n).submatrix f.nodeAll =
      (B.submatrix f.axis).expand a n :=
    (B.expand_submatrix a n f.vert f.spd.injective).symm
  rw [expanded, expanded, QHerm.submatrix_weight, he, pre_submatrix,
    show d.postFactor a ∘ f.nodeAll (n := n) = _ from funext (f.postFactor_nodeAll a)]

end OAI.NumberTheory.BSD.C10.Config.Hom

namespace OAI.NumberTheory.BSD.C10

open C09 Real Filter Topology
open scoped Quaternion Matrix

theorem tendsto_qherm_iff {ι α : Type*} [Fintype ι] {D : α → QHerm ι}
    {B : QHerm ι} {l : Filter α} :
    Tendsto D l (𝓝 B) ↔ ∀ i j, Tendsto (fun k => D k i j) l (𝓝 (B i j)) := by
  rw [show 𝓝 B = comap QHerm.m (𝓝 B.m) from nhds_induced QHerm.m B, tendsto_comap_iff]
  exact tendsto_pi_nhds.trans (forall_congr' (fun _ => tendsto_pi_nhds))

namespace Config
variable (c : Cfg) (n : ℕ)

/-- Ordinary query matrix at expansion count n+1, after centering. -/
def QFix : Matrix c.A c.Vert ℍ := Matrix.of fun i v => (c.atom i v).fixQ n

/-- Collapsed matrix at expansion count n+1, after centering. -/
def matFix : QHerm c.Axis :=
  .block (.diagonal c.ordDiag) (Matrix.fromCols (c.QFix n)ᴴ 0) c.spread

@[simp] theorem matFix_ll (v w : c.Vert) :
    c.matFix n (.inl v) (.inl w) = if v = w then (c.ordDiag v : ℍ) else 0 := by
  simp [matFix, Matrix.diagonal_apply]

@[simp] theorem matFix_lr_anc (v : c.Vert) (i : c.A) :
    c.matFix n (.inl v) (.inr (.inl i)) = star (c.QFix n i v) := rfl
@[simp] theorem matFix_lr_aux (v : c.Vert) (j : c.aux.ix) :
    c.matFix n (.inl v) (.inr (.inr j)) = 0 := rfl

@[simp] theorem matFix_rl_anc (i : c.A) (v : c.Vert) :
    c.matFix n (.inr (.inl i)) (.inl v) = c.QFix n i v := star_star _
@[simp] theorem matFix_rl_aux (j : c.aux.ix) (v : c.Vert) :
    c.matFix n (.inr (.inr j)) (.inl v) = 0 := star_zero _

@[simp] theorem matFix_rr (i j : c.Spd) :
    c.matFix n (.inr i) (.inr j) = c.spread i j := rfl

theorem matFix_pure (h : c.Pure) : c.matFix n = c.mat := by
  refine QHerm.ext (Matrix.ext ?_)
  rintro (v | _) y
  · exact (h.false v.1).elim
  rcases y with v | _
  · exact (h.false v.1).elim
  · rw [matFix_rr, mat_rr]

theorem tendsto_QFix (i : c.A) (v : c.Vert) :
    Tendsto (fun n => c.QFix n i v) free (𝓝 (c.Q i v)) :=
  (c.atom i v).tendsto_fixQ

theorem tendsto_matFix : Tendsto c.matFix free (𝓝 c.mat) := by
  rw [tendsto_qherm_iff]
  rintro (v | j) (w | k)
  · simp
  · rcases k with b | k
    · simp only [matFix_lr_anc, mat_lr_anc]
      exact (c.tendsto_QFix b v).star
    · simp
  · rcases j with b | j
    · simp only [matFix_rl_anc, mat_rl_anc]
      exact c.tendsto_QFix b w
    · simp
  · simp

theorem Hom.matFix_submatrix {c d : Cfg} (f : c.Hom d) (n : ℕ) :
    (d.matFix n).submatrix f.axis = c.matFix n := by
  refine QHerm.ext (Matrix.ext ?_)
  rintro (_ | _ | _) (_ | _ | _) <;> simp [QFix]

end Config

namespace Config
variable (c : Cfg) (a n : ℕ)

/-- Matrix for centering at expansion count n+1. -/
def centered : QHerm (c.NodeAll (n+1)) :=
  c.expanded a (n+1) (c.matFix n)

theorem Hom.centered_submatrix {c d : Cfg} (f : c.Hom d) (a n : ℕ) :
    (d.centered a n).submatrix f.nodeAll = c.centered a n := by
  rw [centered, centered, f.expanded_submatrix, f.matFix_submatrix]

@[simp] theorem centered_anc (y z : c.A × Fin (n+1)) :
    c.centered a n (c.viaAnc y) (c.viaAnc z) =
      if y = z then (((a : ℝ)⁻¹ : ℝ) : ℍ) else 0 := by
  rcases y with ⟨b,k⟩
  rcases z with ⟨b',k'⟩
  rw [centered, viaAnc_apply, viaAnc_apply, expanded_rr]
  simp

private theorem rescale_diag {d : ℝ} (hd : 0 < d) :
    ((√d)⁻¹ * (√d)⁻¹) • (d : ℍ) = 1 := by
  rw [← mul_inv, ← sq, sq_sqrt hd.le]
  rw [Quaternion.smul_coe, inv_mul_cancel₀ hd.ne', Quaternion.coe_one]

private theorem unit_aux (j j' : c.aux.ix) :
    (c.spreadFactor (.inr j) * c.spreadFactor (.inr j')) •
      c.matFix n (.inr (.inr j)) (.inr (.inr j')) = if j = j' then 1 else 0 := by
  by_cases h : j = j'
  · subst j'
    rw [spreadFactor_aux, matFix_rr, spread_rr, Pack.D_apply, ite_eq_left rfl, ite_eq_left rfl]
    exact rescale_diag (c.auxDiag_pos j)
  · simp [h]

private theorem centered_aux (x x' : c.aux.ix × Fin (n+1)) :
    c.centered a n (.inr (.inr x.1,x.2)) (.inr (.inr x'.1,x'.2)) =
      if x = x' then ((AuxClone.baseLen a (c.auxDiag x.1) x.2 / a : ℝ) : ℍ) else 0 := by
  rcases x with ⟨j,k⟩
  rcases x' with ⟨j',k'⟩
  simp only [centered, expanded_rr, unit_aux, Sum.inr.injEq, sub_self, smul_zero,
    zero_add, Prod.mk.injEq]
  split
  next h =>
    rcases h with ⟨rfl,rfl⟩
    rw [postFactor_aux, ← sq, sq_sqrt (AuxClone.baseLen_pos _ (c.auxDiag_pos _) _).le,
      Quaternion.smul_coe, div_eq_mul_inv]
  next => exact smul_zero _

@[simp] theorem centered_node (x x' : c.Node (n+1)) :
    c.centered a n (c.viaNode x) (c.viaNode x') =
      if x = x' then ((Sum.elim c.ordDiag
        (fun j => AuxClone.baseLen a (c.auxDiag j.1) j.2 / a) x : ℝ) : ℍ) else 0 := by
  rcases x with v | j <;> rcases x' with w | j'
  · simp [viaNode_inl, centered, expanded_ll]
  · simp [viaNode_inl, viaNode_inr, centered, expanded_lr]
  · simp [viaNode_inl, viaNode_inr, centered, expanded_rl]
  · simp only [viaNode_inr, centered_aux, Sum.inr.injEq, Sum.elim_inr]

@[simp] theorem centered_anc_ord (y : c.A × Fin (n+1)) (v : c.Vert) :
    c.centered a n (c.viaAnc y) (c.viaNode (.inl v)) =
      (1 / √((n+1 : ℕ) : ℝ)) • c.QFix n y.1 v := by
  rw [centered, viaAnc_apply, viaNode_inl, expanded_rl, expandFactor_anc, matFix_rl_anc]

@[simp] theorem centered_anc_aux (y : c.A × Fin (n+1)) (x : c.aux.ix × Fin (n+1)) :
    c.centered a n (c.viaAnc y) (c.viaNode (.inr x)) =
      AuxClone.deg a (n+1) (c.auxDiag x.1) x.2 (c.R y.1 x.1) := by
  rw [centered, viaAnc_apply, viaNode_inr, expanded_rr]
  simp [AuxClone.deg]

theorem tendsto_beam_q (y : c.A × Fin (n+1)) (x : c.Node (n+1)) :
    Tendsto (fun w => (c.beam a (n,w) y.1 x).q) free
      (𝓝 (c.centered a n (c.viaAnc y) (c.viaNode x))) := by
  cases x with
  | inl v =>
      rw [centered_anc_ord]
      exact ((c.atom y.1 v).tendsto_wave n).1
  | inr j =>
      rw [centered_anc_aux]
      exact (AuxClone.tendsto_wave a n (c.auxDiag j.1) j.2 (c.R y.1 j.1)).1

theorem tendsto_beam_err (b : c.A) (x : c.Node (n+1)) :
    Tendsto (fun w => (c.beam a (n,w) b x).err) free (𝓝 0) := by
  cases x with
  | inl v => exact ((c.atom b v).tendsto_wave n).2.1
  | inr j => exact (AuxClone.tendsto_wave a n (c.auxDiag j.1) j.2 (c.R b j.1)).2.1

theorem tendsto_beam_mass (b : c.A) (x : c.Node (n+1)) :
    Tendsto (fun w => (c.beam a (n,w) b x).mass) free (𝓝 0) := by
  cases x with
  | inl v => exact ((c.atom b v).tendsto_wave n).2.2
  | inr j => exact (AuxClone.tendsto_wave a n (c.auxDiag j.1) j.2 (c.R b j.1)).2.2

theorem tendsto_eff_anc (y : c.A × Fin (n+1)) :
    Tendsto (fun w => c.eff a (n,w) (c.viaAnc y)) free (𝓝 1) := by
  simp only [eff_anc]
  have h : Tendsto (fun w => ∑ x : c.Node (n+1), (c.beam a (n,w) y.1 x).mass)
      free (𝓝 (∑ _x : c.Node (n+1), (0 : ℝ))) :=
    tendsto_finsetSum _ fun x _ => c.tendsto_beam_mass a n y.1 x
  simpa only [Finset.sum_const_zero, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h

end Config

namespace Config
variable (c : Cfg) (N : Numerics) (n : ℕ)

theorem width_centered_node (w : ℕ) (x : c.Node (n+1)) :
    N.width (c.centered N.a n) (c.viaNode x) =
      c.eff N.a (n,w) (c.viaNode x) := by
  rw [Numerics.width, QHerm.diag, centered_node, ite_eq_left rfl, Quaternion.re_coe]
  cases x with
  | inl _ => rw [Sum.elim_inl, eff_node_ord]
  | inr _ => rw [Sum.elim_inr, eff_node_aux, mul_div_cancel₀ _ N.a_pos.ne']

@[simp] theorem width_centered_anc (y : c.A × Fin (n+1)) :
    N.width (c.centered N.a n) (c.viaAnc y) = 1 := by
  rw [Numerics.width, QHerm.diag, centered_anc, ite_eq_left rfl, Quaternion.re_coe,
    mul_inv_cancel₀ N.a_pos.ne']

/-- Centering at each expansion count n+1. -/
theorem centering : N.Centering free (c.level (n := n+1))
    (fun w => c.rays N.a (n,w)) (fun w => c.eff N.a (n,w)) (c.centered N.a n) where
  width z := by
    cases z using viaRec with
    | viaNode x =>
        exact tendsto_const_nhds.congr (fun w => c.width_centered_node N n w x)
    | viaAnc y =>
        rw [width_centered_anc]
        exact c.tendsto_eff_anc N.a n y
  q {z z'} hz := by
    cases z using viaRec <;> cases z' using viaRec
    · rename_i x y
      have h : y ≠ x := fun he => hz (congrArg _ he.symm)
      simp [h]
    · rename_i x y
      simp only [rays_node_anc]
      exact c.tendsto_beam_q N.a n y x
    · rename_i y x
      simp only [rays_anc_node, WaveSum.q_star]
      rw [← QHerm.star_apply]
      exact (c.tendsto_beam_q N.a n y x).star
    · rename_i x y
      have h : y ≠ x := fun he => hz (congrArg _ he.symm)
      simp [h]
  err z z' := by
    cases z using viaRec <;> cases z' using viaRec <;>
      simp [tendsto_beam_err]
  forward {z z'} hz := by
    cases z using viaRec <;> cases z' using viaRec
    · simp
    · simp at hz
    · simp [tendsto_beam_mass]
    · simp

end Config
end OAI.NumberTheory.BSD.C10
