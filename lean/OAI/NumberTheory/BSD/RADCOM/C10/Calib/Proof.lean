module

public import OAI.NumberTheory.BSD.RADCOM.C10.Calib.Service
public import OAI.NumberTheory.BSD.RADCOM.C10.Sweep.Service
import OAI.NumberTheory.BSD.RADCOM.C09.Center.Centering
import OAI.NumberTheory.BSD.RADCOM.HMat.BlockBasic
import OAI.NumberTheory.BSD.RADCOM.HMat.HBlock
import OAI.NumberTheory.BSD.RADCOM.C10.Actual.RoomRep
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Calib

open C09 Filter Topology
open scoped Quaternion

def inner (s : Signal) (n : ℕ) : ℍ := limUnder NW.f fun w => (s.val (n,w)).q

theorem wave_limit (s : Signal) (n : ℕ) :
    Tendsto (fun w => (s.val (n,w)).q) NW.f (𝓝 (inner s n)) := by
  obtain ⟨C, h⟩ := s.norm_bdd
  let g := fun w => (s.val (n,w)).q
  have hb : Metric.closedBall (0 : ℍ) C ∈ NW.f.map g :=
    show ∀ᶠ w in (NW.f : Filter ℕ), _ from
    .of_forall fun _ => Metric.mem_closedBall.mpr (by simpa using h _)
  obtain ⟨r, -, hr⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds
    (NW.f.map g) (le_principal_iff.mpr hb)
  have ht : Tendsto g NW.f (𝓝 r) := (Ultrafilter.coe_map ..) ▸ hr
  rw [show inner s n = r from ht.limUnder_eq]
  exact ht

theorem inner_limit (s : Signal) :
    Tendsto (inner s) NW.f (𝓝 s.q) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [fubiniUl.eventually.mp (Metric.tendsto_nhds.mp s.tendsto_q (ε/2) (half_pos hε))]
    with n h
  exact (le_of_tendsto ((wave_limit s n).dist tendsto_const_nhds) (h.mono fun _ => le_of_lt)).trans_lt
    (half_lt_self hε)

theorem n_limit : Tendsto (· + 1) NW.f atTop :=
  (tendsto_add_atTop_nat 1).mono_left NW.f_le

variable {I J K : Type} (a : ℕ) [Finite I] (A : Atom I)

/-- Inner-limit raw matrix. -/
def mat (n : ℕ) : HMat ((I ⊕ A.spr.J) ⊕ A.K) :=
  A.rawWith a (.ofMatrix (Matrix.of fun i k => inner ((A.ind k).ask i) n))

/-- Centered matrix at size `n+1`. -/
def expanded (n : ℕ) : HMat (((I ⊕ A.spr.J) × Fin (n+1)) ⊕ A.K) :=
  expandMat a Prod.fst (mat a A n)

theorem mat_limit :
    Tendsto (mat a A) NW.f (𝓝 (A.raw a)) := by
  have ht : Tendsto
      (fun n => QMat.ofMatrix (Matrix.of fun i k => inner ((A.ind k).ask i) n))
      NW.f (𝓝 A.asks) := QMat.tendsto_iff_apply.mpr fun _ _ => inner_limit _
  exact ((show Continuous (A.rawWith a) by unfold Atom.rawWith; fun_prop).tendsto _).comp ht

/-- Inner-limit query column before expansion. -/
def col (σ : I → Signal) (n : ℕ) : QCol I :=
  .ofMatrix (Matrix.of fun i _ => inner (σ i) n)

theorem col_limit {σ : I → Signal} {q : QCol I} (hq : ∀ i, q i () = (σ i).q) :
    Tendsto (col σ) NW.f (𝓝 q) :=
  QMat.tendsto_iff_apply.mpr fun i () => by rw [hq]; exact inner_limit _

variable [Finite J]

/-- Expanded query column. -/
def xcol (σ : I → Signal) (n : ℕ) :
    QCol (((I ⊕ A.spr.J) × Fin (n+1)) ⊕ A.K) :=
  .vcat (sprMap (Prod.fst : (I ⊕ A.spr.J) × Fin (n+1) → _) *
    ((col σ n).vcat 0 : QCol (I ⊕ A.spr.J))) 0

/-- Secant shift on the anchor block. -/
def addend (s : ℝ) (q : QCol I) : HMat ((I ⊕ A.spr.J) ⊕ A.K) :=
  .block (.block (s • q.cov) 0 0) 0 0

omit [Finite I] in
theorem continuous_addend (s : ℝ) : Continuous (addend A s) := by
  unfold addend
  fun_prop

omit [Finite I] [Finite J] in
theorem cov_vcat_zero (q : QCol I) :
    (q.vcat 0).cov = (q.cov.block 0 0 : HMat (I ⊕ J)) := by hblock

theorem expanded_secant (s : ℝ) (σ : I → Signal) (n : ℕ) :
    expanded a A n + s • (xcol A σ n).cov =
      expandMat a Prod.fst (mat a A n + addend A s (col σ n)) := by
  rw [xcol, cov_vcat_zero, QMat.cov_mul, cov_vcat_zero]
  rw [expanded, addend, ← HMat.block_parts (mat a A n), HMat.add_block]
  simp only [expandMat, sprBlock, HMat.ul_block, HMat.ur_block, HMat.lr_block,
    HMat.smul_block, HMat.add_block, smul_zero, add_zero]
  rw [← HMat.smul_push, HMat.smul_block, smul_zero, smul_zero,
    add_sub_right_comm, HMat.add_push, add_assoc]

omit [Finite J] in
theorem diagId_right (k : K) :
    HMat.diagId {(Sum.inr k : J ⊕ K)} = HMat.block 0 0 (HMat.diagId {k}) := by
  classical
  apply HMat.ext_apply
  rintro (j|k) (j'|k') <;> simp [QMat.diagId_apply]

theorem expand_ind (D : HMat (J ⊕ K)) (n : ℕ) (k : K) (s : ℝ) :
    expandMat a (Prod.fst : J × Fin n → _) D - s • HMat.diagId {Sum.inr k} =
      expandMat a Prod.fst (D - s • HMat.diagId {Sum.inr k}) := by
  rw [← HMat.block_parts D]
  simp only [diagId_right, HMat.smul_block, HMat.sub_block, smul_zero, sub_zero, expandMat,
    HMat.ul_block, HMat.ur_block, HMat.lr_block]

end OAI.NumberTheory.BSD.RADCOM.C10.Calib
end

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C10.Calib
open C09 Filter Topology
open scoped Quaternion

theorem late_mass (C c : ℝ) (x : NW) (p : Pulse) (hb : ‖p.q‖ ≤ C)
    {t : ℝ} (ht : p ≠ 0 → t ≤ x.w + p.offset) :
    (p.packet x c).mass ≤ Real.exp (-t / 2) * (16 * (‖c‖ * C)) := by
  have : 0 ≤ C := (norm_nonneg _).trans hb
  by_cases h : p = 0
  · rw [h, Pulse.packet_zero, Packet.mass_zero]; positivity
  refine (p.packet_mass_le x c).trans ?_
  rw [norm_smul]
  gcongr
  exact ht h

theorem late_bound (C c : ℝ) :
    Tendsto (fun t => Real.exp (-t / 2) * (16 * (‖c‖ * C))) atTop (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => -t / 2) atTop atBot :=
    tendsto_neg_atTop_atBot.atBot_div_const (by norm_num)
  simpa only [zero_mul, Function.comp_def] using (Real.tendsto_exp_atBot.comp ht).mul_const (16 * (‖c‖ * C))

/-- Annotated index to avoid field ambiguity. -/
abbrev ix (n w : ℕ) : NW := (n,w)

theorem tendsto_w (n : ℕ) :
    Tendsto (fun w => (ix n w).w) NW.f atTop :=
  tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.mono_left NW.f_le)

theorem mass_limit (s : Signal) (n : ℕ) (c : ℝ) :
    Tendsto (fun w => ((s.val (ix n w)).packet (ix n w) c).mass) NW.f (𝓝 0) := by
  obtain ⟨C, hb⟩ := s.norm_bdd
  obtain ⟨t, ht⟩ := s.offset_bdd
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((late_bound C c).comp (tendsto_atTop_add_const_right _ t (tendsto_w n)))
    (fun _ => Packet.mass_nonneg _)
    (fun _ => late_mass _ _ _ _ (hb _) (fun _ => by exact add_le_add le_rfl (ht _)))

theorem delta_limit (s : Signal) (n : ℕ) (c : ℝ) :
    Tendsto (fun w => ((s.val (ix n w)).packet (ix n w) c).δ) NW.f (𝓝 0) := by
  simp only [Pulse.packet_δ]
  exact ((tendsto_const_nhds.smul (wave_limit s n)).norm.const_mul _).div_atTop
    (Real.tendsto_sqrt_atTop.comp (tendsto_w n))

variable {I : Type} (a : ℕ) (A : Atom I) (σ : I → Signal) (n : ℕ)

/-- Pulse family at an index. -/
def signals (σ : I → Signal) (x : NW) : I → Pulse := fun i => (σ i).val x

/-- Centering order. -/
def level : A.Leaf (n+1) → ℕ
 | .inl (.inl _, _) => 0
 | _ => 1

theorem wave_comass (i j : A.Leaf (n+1)) (h : level A n i ≤ level A n j) :
    Tendsto (fun w => (A.waves (ix n w) i j).comass) NW.f (𝓝 0) := by
  rcases i with (⟨(i|i),_⟩ | i) <;> rcases j with (⟨(j|j),_⟩ | j) <;>
    simp [level] at h <;> simp [Atom.waves]
  · exact mass_limit (.const (Pulse.make (A.spr.mat i j) 0)) n (↑(n+1 : ℕ) : ℝ)⁻¹
  · exact mass_limit ((A.ind j).ask i) n (Real.sqrt (n+1 : ℕ))⁻¹

theorem wave_delta (i j : A.Leaf (n+1)) :
    Tendsto (fun w => (A.waves (ix n w) i j).δ) NW.f (𝓝 0) := by
  rcases i with (⟨(i|i),_⟩ | i) <;> rcases j with (⟨(j|j),_⟩ | j) <;>
    simp [Atom.waves]
  · exact delta_limit (.const (Pulse.make (A.spr.mat i j) 0)) n (↑(n+1 : ℕ) : ℝ)⁻¹
  · exact delta_limit ((A.ind j).ask i) n (Real.sqrt (n+1 : ℕ))⁻¹
  · exact delta_limit (.const (Pulse.make (A.spr.mat j i) 0)) n (↑(n+1 : ℕ) : ℝ)⁻¹
  · exact delta_limit ((A.ind i).ask j) n (Real.sqrt (n+1 : ℕ))⁻¹

theorem probe_delta (i : A.Leaf (n+1)) :
    Tendsto (fun w => (A.probe (ix n w) (signals σ (ix n w)) i).δ) NW.f (𝓝 0) := by
  rcases i with (⟨(i|i),_⟩ | i) <;> simp [Atom.probe]
  exact delta_limit (σ i) n (Real.sqrt (n+1 : ℕ))⁻¹

variable [Fintype I]

theorem probe_col (i : A.Leaf (n+1)) :
    Tendsto (fun w => star (A.probe (ix n w) (signals σ (ix n w)) i).q)
      NW.f (𝓝 (xcol A σ n i ())) := by
  rcases i with (⟨(i|i),_⟩ | i) <;>
    simp [Atom.probe, NW.indPacket, NW.n, ix, xcol, sprMap_mul_apply]
  exact tendsto_const_nhds.smul (wave_limit (σ i) n)

theorem expanded_diag (i : A.Leaf (n+1)) :
    expanded a A n i i = ((A.leafCap (n+1) i / a : ℝ) : ℍ) := by
  classical
  rcases i with (⟨(i|i),_⟩ | i) <;>
    simp [expanded, expandMat_inl_inl, expandMat_inr_inr, mat, Atom.rawWith,
      Atom.leafCap, Atom.indD, QMat.one_apply, QMat.diag_apply, ← Quaternion.coe_mul_eq_smul]

theorem wave_col (i j : A.Leaf (n+1)) (h : i ≠ j) :
    Tendsto (fun w => (A.waves (ix n w) i j).q) NW.f (𝓝 (expanded a A n j i)) := by
  classical
  have hsq : (Real.sqrt (n + 1))⁻¹ * (Real.sqrt (n + 1))⁻¹ = (n + 1 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  rcases i with (⟨(i|i),_⟩ | i) <;> rcases j with (⟨(j|j),_⟩ | j) <;>
    replace h := Ne.symm h <;> simp at h <;>
    simp [expanded, expandMat_inl_inl, expandMat_inl_inr, expandMat_inr_inl, expandMat_inr_inr,
      mat, Atom.rawWith, Atom.indD, QMat.one_apply, QMat.diag_apply, h, hsq, Atom.waves,
      NW.sprPacket, NW.indPacket, NW.n, ix]
  · exact fun e e' => (h e e').elim
  · exact tendsto_const_nhds.smul (wave_limit _ _).star
  · exact fun e e' => (h e e').elim
  · exact tendsto_const_nhds.smul (wave_limit _ _)

theorem anchor_fee (i : A.Leaf (n+1)) (hi : level A n i = 0) :
    Tendsto (fun w => (A.waves (ix n w)).fee i) NW.f (𝓝 0) := by
  simp only [Edges.fee_eq_comass]
  simpa only [Finset.sum_const_zero] using! tendsto_finsetSum Finset.univ
    (fun j _ => wave_comass A n i j (by rw [hi]; exact Nat.zero_le _))

theorem leaf_width (i : A.Leaf (n+1)) :
    Tendsto (fun w => A.leafWidths (ix n w) (signals σ (ix n w)) i)
      NW.f (𝓝 (A.leafCap (n+1) i)) := by
  rcases i with (⟨(i|j),l⟩ | k)
  · simp only [Atom.leafWidths, Atom.probe, Packet.comass_star, Atom.leafCap, Sum.elim_inl]
    nth_rw 2 [show (1 : ℝ) = 1 - 0 - 0 by simp]
    apply Tendsto.sub (tendsto_const_nhds.sub (anchor_fee A n (.inl (.inl i, l)) rfl))
    exact mass_limit (σ i) n (Real.sqrt (n+1 : ℕ))⁻¹
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds

theorem centering {k : ℕ → A.Leaf (n+1) → ℝ}
    (h : ∀ i, Tendsto (fun w => k w i) NW.f (𝓝 (A.leafCap (n+1) i))) :
    Centering a NW.f (level A n) (fun w => A.waves (ix n w)) k (expanded a A n) := by
  refine .of_entries' ?_ (wave_col a A n) (wave_delta A n) (wave_comass A n)
  intro i
  rw [expanded_diag]
  exact (Quaternion.continuous_coe.tendsto _).comp ((h i).div_const _)

theorem centering_query :
    Centering a NW.f (level A n) (fun w => A.waves (ix n w))
      (fun w => A.leafWidths (ix n w) (signals σ (ix n w))) (expanded a A n) :=
  centering a A n (leaf_width A σ n)

end OAI.NumberTheory.BSD.RADCOM.C10.Calib
end

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Calib
open C09 Filter Topology
open scoped Quaternion

variable {a : ℕ} {G : QGroup} (S : Sky G a) [S.MatrixLaw]
variable {I : Type} [Fintype I] (A : Atom I) (σ : I → Signal)

/-- Center at fixed spread size. -/
def middle (n : ℕ) (D : HMat ((I ⊕ A.spr.J) ⊕ A.K)) : ℝ :=
  S.center (Edges.block 0 A.bg 0)
    (expandMat a (Prod.fst : (I ⊕ A.spr.J) × Fin (n+1) → _) D)

theorem middle_limit {D : ℕ → HMat ((I ⊕ A.spr.J) ⊕ A.K)} {D₀}
    (ht : Tendsto D NW.f (𝓝 D₀)) :
    Tendsto (fun n => middle S A n (D n)) NW.f (𝓝 (S.spreadVol A.bg D₀)) :=
  S.tendsto_center_expand_fst _ ht n_limit

theorem query_limit :
    Tendsto (fun x : NW => S.v (A.leafEdges x) (A.leafWidths x (signals σ x)))
      NW.ul (𝓝 (S.spreadVol A.bg (A.raw a))) := by
  refine fubiniUl.tendsto ?_ (middle_limit S A (mat_limit a A))
  exact .of_forall fun n => (centering_query a A σ n).vol S (Edges.block 0 A.bg 0)

private theorem shorten {J : Type} [Finite J] {D : HMat J} {r B k}
    (h : Centering a (NW.f : Filter ℕ) r B k D) (j : J) (s : ℝ) :
    Centering a (NW.f : Filter ℕ) r B (fun n => k n - atOne j s)
      (D - (s / a) • HMat.diagId {j}) := by
  simpa only [wdiag_sub, wdiag_zero, wdiag_atOne, HMat.diagId_eq_sum, Finset.sum_singleton,
    ← add_sub_assoc, add_zero] using h.shift_const (0 - atOne j s)

theorem ind_limit (j : A.K) (s : ℝ) :
    Tendsto (fun x : NW => S.v (A.leafEdges x) (A.leafWidths x 0 - atOne (.inr j) s))
      NW.ul (𝓝 (S.spreadVol A.bg (A.raw a - (s / a) • HMat.diagId {Sum.inr j}))) := by
  refine fubiniUl.tendsto ?_ (middle_limit S A ((mat_limit a A).sub_const _))
  refine .of_forall fun n => ?_
  rw [middle, ← expand_ind]
  exact (shorten (centering_query a A 0 n) (.inr j) s).vol S (Edges.block 0 A.bg 0)

/-- Secant control survives both limits, retaining slack. -/
theorem probe_bound {q : QCol I} (hq : ∀ i, q i () = (σ i).q)
    {s c : ℝ} (hs : 0 < s)
    (hc : (S.spreadVol A.bg (A.raw a + addend A s q) -
      S.spreadVol A.bg (A.raw a)) / s < c) :
    ∀ᶠ x in (NW.ul : Filter NW), ∃ b, b < c ∧ ∀ u, 0 ≤ u →
      S.probeLoss (A.leafEdges x) (A.leafWidths x (signals σ x))
        (A.probe x (signals σ x)) u ≤ b := by
  have ht := ((middle_limit S A ((mat_limit a A).add
    (((continuous_addend A s).tendsto q).comp (col_limit hq)))).sub
    (middle_limit S A (mat_limit a A))).div_const s
  apply fubiniUl.eventually.mpr
  filter_upwards [ht.eventually (gt_mem_nhds hc)] with n hn
  change (middle S A n (mat a A n + addend A s (col σ n)) - _) / s < c at hn
  unfold middle at hn
  rw [← expanded_secant] at hn
  have slack {z : ℝ} (hz : z < c) : ∃ ε, 0 < ε ∧ z + ε < c :=
    ⟨(c-z)/2, half_pos (sub_pos.mpr hz), by linarith only [hz]⟩
  obtain ⟨ε, hε, hc'⟩ := slack hn
  filter_upwards [S.eventually_probeLoss_le (Edges.block 0 A.bg 0) (xcol A σ n)
    (p := fun w => A.probe (ix n w) (signals σ (ix n w)))
    (centering_query a A σ n) (probe_col A σ n) (probe_delta A σ n) hs hε]
    with w hw using ⟨_, hc', hw⟩

/-- Unspread center volume with no background. -/
def bare : Sweep.Vol := fun D => S.center 0 D

variable (j : A.spr.J) (u : ℝ)

/-- Limit step volume for the sweep. -/
def step (n : ℕ) (i : Fin (n+1)) : ℝ :=
  S.center 0 ((expanded a A n).select Subtype.val -
    (Sweep.length a u i / a) • HMat.diagId {A.lastLeaf j i})

/-- Sweep bound term at the wave system. -/
def stepHere (x : NW) (i : Fin x.n) : ℝ :=
  S.v ((A.leafEdges x).submatrix Subtype.val)
    (A.leafCap x.n ∘ Subtype.val - atOne (A.lastLeaf j i) (Sweep.length a u i))

theorem step_limit (hbg : A.bg = 0) (n : ℕ) (i : Fin (n+1)) :
    Tendsto (fun w => stepHere S A j u (ix n w) i) NW.f (𝓝 (step S A j u n i)) := by
  have h := centering a A n (k := fun _ => A.leafCap (n+1)) (fun _ => tendsto_const_nhds)
  have h' := shorten (h.submatrix _ Subtype.val_injective)
    (A.lastLeaf j i) (Sweep.length a u i)
  simpa [stepHere, step, Atom.leafEdges, hbg] using! h'.vol S 0

omit [S.MatrixLaw] in
theorem step_sum_le {n : ℕ} {b : ℝ}
    (h : Sweep.StepLE (bare S) a (n+1) (mat a A n) (.inr j) u b) :
    ∑ i, step S A j u n i ≤ b := by
  classical
  calc
    _ ≤ ∑ _i : Fin (n+1), b / (n+1 : ℕ) := by
      refine Finset.sum_le_sum fun i _ => h i ⟨_, Subtype.val_injective⟩ (A.lastLeaf j i) rfl ?_
      intro x
      change x ∈ Set.range Subtype.val ↔ _
      simp [Atom.remain]
    _ = b := by simp; field_simp

theorem sweep_bound (law : Sweep.Law (bare S) a) (hbg : A.bg = 0) (hu : 0 < u)
    {m c : ℝ} {b : QCol A.K} {C : HMat A.K}
    (h : Sweep.Peel (A.raw a) (.inr j) m c b C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in (NW.ul : Filter NW), (∑ i, stepHere S A j u x i) ≤
      m ^ a * Sweep.bill (bare S) a u c b C + ε := by
  apply fubiniUl.eventually.mpr
  filter_upwards [law.eventually_step hu h n_limit (mat_limit a A) (half_pos hε)] with n hn
  have lt := (step_sum_le S A j u hn).trans_lt
    (add_lt_add_right (half_lt_self hε) _)
  exact (tendsto_finsetSum _ (fun i _ => step_limit S A j u hbg n i)).eventually
    (ge_mem_nhds lt)

/-- At a fixed wave index, late pulses incur arbitrarily little rank loss. -/
theorem late_loss (x : NW) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∀ p : I → Pulse, (∀ i, ‖(p i).q‖ ≤ C) →
      (∀ i, p i ≠ 0 → K ≤ (p i).offset) →
      S.v (A.leafEdges x) (A.leafWidths x 0) -
        S.v (A.leafEdges x) (A.leafWidths x p) < ε := by
  by_contra! h
  choose p hb ho hp using h
  have ht : Tendsto (fun K => A.leafWidths x (p K)) atTop (𝓝 (A.leafWidths x 0)) := by
    apply tendsto_pi_nhds.mpr
    rintro (⟨(i|j),l⟩|k)
    · simp only [Atom.leafWidths, Atom.probe, Packet.comass_star,
        Pi.zero_apply, NW.indPacket_zero, Packet.mass_zero]
      refine tendsto_const_nhds.sub (tendsto_of_tendsto_of_tendsto_of_le_of_le
        tendsto_const_nhds (late_bound C (Real.sqrt x.n)⁻¹) (fun _ => Packet.mass_nonneg _) ?_)
      intro K
      exact late_mass C _ x _ (hb K i) (fun he => (ho K i he).trans
        (le_add_of_nonneg_left (zero_lt_one.trans x.one_lt_w).le))
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
  have hv : Continuous (S.v (A.leafEdges x)) := by
    simp only [show S.v (A.leafEdges x) =
          S.center (A.leafEdges x) ∘ wdiag a from funext fun k => (S.center_wdiag _ k).symm]
    exact (S.continuous_center _).comp (continuous_wdiag _)
  have := ge_of_tendsto (tendsto_const_nhds.sub ((hv.tendsto _).comp ht))
    (.of_forall hp)
  rw [sub_self] at this
  exact hε.not_ge this

end OAI.NumberTheory.BSD.RADCOM.C10.Calib
end

namespace OAI.NumberTheory.BSD.RADCOM.C10.Calib
open Sheet OAI.NumberTheory.HeckeWeil.AR Filter Topology

variable {W : Coh} [W.Core] {G : QGroup} {a : ℕ}
variable (r : Room W G a) [r.QueryLaw] [r.Rounded]
variable {I : Type} [Fintype I] (t : I ↪ ℕ) (A : Atom I)

private theorem atom_volume (x : NW) :
    len ((r.kit x).atom t A) = r.sky.v (A.leafEdges x) (A.leafWidths x 0) := by
  rw [← r.query_volume x t A 0, r.query_zero]
  exact (W.νη.len_cut (W.νη.dom_all _) ((r.kit x).atom_le t A)).symm

variable [UPTheory] [r.sky.MatrixLaw]

private theorem atom_eq :
    len (r.limit.atom t A) = r.sky.spreadVol A.bg (A.raw a) :=
  tendsto_nhds_unique (r.rep_atom t A).len
    ((query_limit r.sky A 0).congr' (.of_forall fun x => (atom_volume r t A x).symm))

private theorem secants : r.Secants where
  query_loss x t A C _ hε := by
    obtain ⟨K, h⟩ := late_loss r.sky A x C hε
    refine ⟨K, fun p hb ho => ?_⟩
    rw [atom_volume, r.query_volume]
    exact h p hb ho
  query_len t A σ := by
    rw [atom_eq]
    exact (query_limit r.sky A σ).congr' (.of_forall fun x =>
      (r.query_volume x t A (signals σ x)).symm)
  query_secant t A σ q hq s c hs hc := by
    have flip {a b : ℝ} (h : a < -b) : b < -a := by linarith only [h]
    filter_upwards [probe_bound r.sky A σ hq hs (flip hc)] with x hx
    obtain ⟨b, hb, h⟩ := hx
    exact (flip hb).trans_le (r.query_deg x t A (signals σ x) h)

omit [r.QueryLaw] [r.Rounded] in
private theorem bare_eq : @bare _ _ r.sky = @Kit.bareVol r.limit := by
  funext K _ D
  change _ = r.sky.spreadVol (J := Empty) 0 (.block 1 0 D)
  rw [r.sky.spreadVol_no_spread]
  rfl

private theorem calibration [Sweep.Service] : r.limit.Calib where
  len_atom t A := atom_eq r t A
  len_ker_exitInd t A k l u hl hlu hu :=
    tendsto_nhds_unique ((r.rep_atom t A).inf (r.rep_exitInd t A k l u).ker).len
      ((ind_limit r.sky A k (u-l)).congr'
        (.of_forall fun x => (r.ker_volume x t A k hl hlu hu).symm))
  len_ker_exitSpr_le t A j u _ _ _ _ hu hbg peel := by
    rw [← bare_eq r]
    apply le_of_forall_pos_le_add
    intro ε hε
    apply le_of_tendsto ((r.rep_atom t A).inf (r.rep_exitSpr t A j u).ker).len
    exact (sweep_bound r.sky A j u (Sweep.Service.of_sky r.sky) hbg hu.1 peel hε).mono
      fun x hx => (r.ker_sweep x t A j hu).trans hx

omit [UPTheory] in
public theorem provide [Sweep.Service] : Service where
  finish r := ⟨secants r, calibration r⟩

end OAI.NumberTheory.BSD.RADCOM.C10.Calib
