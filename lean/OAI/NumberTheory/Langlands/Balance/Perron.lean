module

public import OAI.NumberTheory.Langlands.Balance.Transform
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
## Fixed point for the nested mean
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Balance

open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

open Topology Filter

attribute [local instance] PD.cstar

variable {G : Type*} {n : Type} [Fintype n] [DecidableEq n]

variable {f : G → GLm n} {l : List G}

private def S (f : G → GLm n) (l : List G) (b : ℝ) : Set (ℝ × Mat n) :=
  {p | b ≤ p.1 ∧ ‖p.2‖ = 1 ∧ ∃ h : p.2.PosDef, p.1 • p.2 ≤ (T f l ⟨p.2, h⟩).m}

/-- At a limit point, scalar estimates force positive definiteness. -/
private theorem boundary (h : Trans f l) {M : Mat n} (hn : M ≠ 0) (hm : 0 ≤ M)
    {t : ℝ} (ht : 0 < t) (hb : ∀ y, q y (t • M) ≤ bnd f y l M) : M.PosDef := by
  refine posDef hm (fun x hx => h x M hn (fun g hg => kern hm ?_))
  apply le_antisymm _ (q_nonneg hm)
  apply le_of_mul_le_mul_left _ ht
  rw [mul_zero, ← q_smul]
  exact (hb _).trans_eq (bnd_zero hx hg)

private theorem closed (h : Trans f l) {b} (hb : 0 < b) : IsClosed (S f l b) := by
  apply IsSeqClosed.isClosed
  intro p a hp ht
  have lower : b ≤ a.1 := ge_of_tendsto' ht.fst_nhds (fun i => (hp i).1)
  have norm : ‖a.2‖ = 1 :=
    isClosed_singleton.mem_of_tendsto ht.snd_nhds.norm (Eventually.of_forall fun i => (hp i).2.1)
  have pd (i) : (p i).2.PosDef := (hp i).2.2.choose
  let g i : PD n := ⟨_, pd i⟩
  have k (i) : (p i).1 • (p i).2 ≤ (T f l (g i)).m := (hp i).2.2.choose_spec
  have lim := ht.fst_nhds.smul ht.snd_nhds
  have na : a.2 ≠ 0 := norm_ne_zero_iff.mp (norm.symm ▸ one_ne_zero)
  have pa : a.2.PosDef := by
    refine boundary h na (ge_of_tendsto' ht.snd_nhds (fun i => (g i).nonneg))
      (hb.trans_le lower) (fun y => ?_)
    exact le_of_tendsto_of_tendsto' ((continuous_q y).continuousAt.tendsto.comp lim)
      ((continuous_bnd f l y).continuousAt.tendsto.comp ht.snd_nhds)
      (fun i => (q_mono (k i)).trans (le_bnd f l y _))
  refine ⟨lower, norm, pa, ?_⟩
  have tg : Tendsto g atTop (𝓝 (⟨a.2, pa⟩ : PD n)) := tendsto_subtype_rng.mpr ht.snd_nhds
  exact le_of_tendsto_of_tendsto' lim
    ((PD.continuous_m.comp (continuous_T f l)).continuousAt.tendsto.comp tg) k

variable [Nonempty n]

private theorem dominate (A B : PD n) : ∃ t : ℝ, 0 < t ∧ t • A.m ≤ B.m := by
  let C := B.pull A.sqrt.u⁻¹
  obtain ⟨r, hr, he⟩ := (CFC.exists_pos_algebraMap_le_iff C.m C.pos.isSelfAdjoint).mpr
    (fun x hx => C.pos.spectrum_pos hx)
  rw [Algebra.algebraMap_eq_smul_one] at he
  have e := PD.pull_mono A.sqrt.u (show PD.scale 1 hr ≤ C from he)
  unfold C at e
  rw [PD.pull_scale, PD.pull_sqrt, ← PD.pull_mul, inv_mul_cancel, PD.pull_one] at e
  exact ⟨r, hr, e⟩

private theorem compact (h : Trans f l) {b} (hb : 0 < b) : IsCompact (S f l b) := by
  apply ((isCompact_Icc (a := b) (b := 1)).prod (isCompact_sphere (0 : Mat n) 1)).of_isClosed_subset
    (closed h hb)
  rintro p ⟨lower, norm, pd, k⟩
  refine ⟨⟨lower, ?_⟩, by simpa using norm⟩
  let A : PD n := ⟨_, pd⟩
  have ht := hb.trans_le lower
  have v := PD.strictMono_vol.monotone (show A.scale ht ≤ T f l A from k)
  rw [PD.vol_scale, vol_T] at v
  apply (pow_le_pow_iff_left₀ ht.le zero_le_one (Fintype.card_pos (α := n)).ne').mp
  apply le_of_mul_le_mul_right _ A.vol_pos
  simpa only [one_pow, one_mul] using v

private theorem feasible (A : PD n) {t b : ℝ} (lower : b ≤ t)
    (k : t • A.m ≤ (T f l A).m) : ∃ M, (t, M) ∈ S f l b := by
  have hn := norm_pos_iff.mpr A.pd.isUnit.ne_zero
  have hr := inv_pos.mpr hn
  let C := A.scale hr
  refine ⟨C.m, lower, ?_, C.pd, ?_⟩
  · change ‖‖A.m‖⁻¹ • A.m‖ = 1
    rw [norm_smul, Real.norm_of_nonneg hr.le, inv_mul_cancel₀ hn.ne']
  · change t • (A.scale hr).m ≤ (T f l (A.scale hr)).m
    rw [T_scale, PD.m_scale, PD.m_scale, smul_comm]
    exact smul_le_smul_of_nonneg_left k hr.le

omit [Nonempty n] in
/-- The balancing fixed point. -/
theorem fixed (h : Trans f l) : ∃ A, T f l A = A := by
  cases isEmpty_or_nonempty n
  · exact ⟨1, PD.ext (Subsingleton.elim ..)⟩
  obtain ⟨b, hb, elo⟩ := dominate 1 (T f l 1)
  obtain ⟨M, hM⟩ := feasible 1 le_rfl elo
  obtain ⟨⟨t, P⟩, ⟨lower, norm, pd, k⟩, top⟩ :=
    (compact h hb).exists_isMaxOn ⟨_, hM⟩ continuous_fst.continuousOn
  let A : PD n := ⟨P, pd⟩
  let B := T f l A
  have ht : 0 < t := hb.trans_le lower
  have e : A.scale ht = B := by
    by_contra ne
    have diff := strong h (lt_of_le_of_ne (show A.scale ht ≤ B from k) ne)
    rw [T_scale] at diff
    obtain ⟨s, hs, improve⟩ := dominate B ⟨_, diff⟩
    change s • B.m ≤ (T f l B).m - t • B.m at improve
    rw [le_sub_iff_add_le, ← add_smul] at improve
    have gt : t < s + t := lt_add_of_pos_left _ hs
    obtain ⟨N, hN⟩ := feasible B (le_trans lower gt.le) improve
    exact gt.not_ge (top hN)
  change A.scale ht = T f l A at e
  have v := congrArg PD.vol e
  rw [PD.vol_scale, vol_T] at v
  have eq : t = 1 := by
    apply (pow_left_inj₀ ht.le zero_le_one (Fintype.card_pos (α := n)).ne').mp
    apply mul_right_cancel₀ A.vol_pos.ne'
    simpa only [one_pow, one_mul] using v
  subst t
  refine ⟨A, ?_⟩
  rw [← e]
  exact PD.ext (one_smul ℝ A.m)

omit [Nonempty n] in
private theorem conj (p : GLm n) (A) :
    T (fun g => p * f g * p⁻¹) l (PD.pull A p⁻¹) = (T f l A).pull p⁻¹ := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    rw [T, T, PD.pull_gm, ih, pair, pair, PD.pull_gm]
    simp only [← PD.pull_mul, _root_.mul_inv_rev, inv_inv, _root_.mul_assoc, inv_mul_cancel_left]

omit [Nonempty n] in
theorem balance (h : Trans f l) :
    ∃ p : GLm n, T (fun g => p * f g * p⁻¹) l 1 = 1 := by
  obtain ⟨A, e⟩ := fixed h
  refine ⟨A.sqrt.u, ?_⟩
  rw [← A.normalize, conj, e]

end OAI.NumberTheory.Langlands.Balance
