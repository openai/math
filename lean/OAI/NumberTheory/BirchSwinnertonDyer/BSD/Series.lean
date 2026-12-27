module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Grading.StretchedSum

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound

universe v u₀

namespace BSD.Depth

open RankCat Filter
open scoped ENNReal Topology

/-! ## Graded rank series -/

variable {C : Type u₀} [Category.{v} C] [Preadditive C] [RankCat C]
  {I : Type} {u w : I → ℝ}

theorem RankCat.rk_chain_le {n : ℕ} {X : Fin (n+1) → C}
    (f : ∀ k : Fin n, X (src k) ⟶ X (tgt k)) (k : Fin n) :
    rk (chain f) ≤ rk (f k) := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    rw [chain_cons]; cases k using casesV
    · exact rk_comp_le_left ..
    · rename_i k; exact (rk_comp_le_right ..).trans (ih _ k)

theorem Charged.chain {n : I → ℕ} {X : ∀ i, Fin (n i+1) → C}
    {a : ∀ i, Fin (n i) → ℝ}
    {f : ∀ i (k : Fin (n i)), X i (src k) ⟶ X i (tgt k)}
    (hn : Poly u (fun i => n i))
    (hf : Charged (fun z : Σ i, Fin (n i) => u z.1)
      (fun z => a z.1 z.2) (fun z => f z.1 z.2)) :
    Charged u (fun i => ∑ k, a i k) (fun i => BSD.chain (f i)) := by
  obtain ⟨q,hq⟩ := hn
  obtain ⟨p,hp⟩ := hf
  refine ⟨q * p, fun i t ht h => ?_⟩
  rw [← Finset.sum_neg_distrib, Growth.mul_apply]
  refine (Finset.sum_le_card_nsmul _ _ (p (|u i| + t)) (fun k _ =>
    hp ⟨i,k⟩ t ht (h.trans_le (rk_chain_le _ k)))).trans ?_
  rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans ((hq i).trans (q.mono (by linarith)))) (p.nonneg _)

theorem charged_iff_stretched {X Y : I → C} {f : ∀ i, X i ⟶ Y i} :
    Charged u w f ↔ Stretched u (fun i => -w i) (fun i => ‖f i‖ₑ) := by
  simp only [← ofReal_norm, norm_eq_rk, Stretched,
    ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le]
  constructor
  · rintro ⟨p,hp⟩
    refine ⟨p.comp (Growth.id + Growth.id) + 1, fun i t ht hu hw => ?_⟩
    by_contra! h
    simp [zero_le_one.trans ht] at hw
    linarith [(hp i t ht h).trans (p.mono (add_le_add_left hu t))]
  · rintro ⟨p,hp⟩
    refine ⟨p, fun i t ht h => le_of_not_gt fun hw => ?_⟩
    refine (not_lt_of_ge (hp i _ (by linarith [abs_nonneg (u i)]) (by linarith) hw.le)) ?_
    exact lt_of_le_of_lt (Real.exp_le_exp.mpr (neg_le_neg (le_add_of_nonneg_left
      (abs_nonneg _)))) h

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Grading.stretched_tsum
    {I : Type*} {u w : I → ℝ} {J : I → Type*}
    (g : Grading u J) {f : Sigma J → ℝ≥0∞}
    (hf : Stretched (fun z => |u z.1| + ell (g.deg z.1 z.2))
      (fun z => max (w z.1) (g.deg z.1 z.2)) f) :
    Stretched u w (fun i => ∑' j, f ⟨i,j⟩) := by
  simp only [← g.tsum_layer]
  apply Stretched.tsum_nat (g := fun p => ∑ j ∈ g.layer p.1 p.2, f ⟨p.1,j⟩)
  let s : I × ℕ → ℝ≥0∞ := fun p => (g.layer p.1 p.2).sup fun j => f ⟨p.1,j⟩
  have hs : Stretched (fun p => |u p.1| + ell p.2)
      (fun p => max (w p.1) p.2) s := by
    obtain ⟨q,hq⟩ := hf
    refine ⟨q, fun p t ht hu hw => Finset.sup_le fun j hj => hq ⟨p.1,j⟩ t ht ?_ ?_⟩ <;>
      simpa only [(g.mem_layer).mp hj]
  apply Stretched.unpad
  refine Stretched.mono (u := fun p => |u p.1| + ell p.2) ?_ ?_
  · refine (hs.mul_base g.moderate_layer).of_le fun p => ?_
    rw [ENNReal.ofReal_natCast, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun j hj => Finset.le_sup (f := fun j => f ⟨p.1,j⟩) hj
  · refine (Poly.refl _).of_le' fun p => ?_
    rw [abs_of_nonneg (by positivity)]
    apply add_le_add le_rfl; rw [ell_le_iff,Nat.abs_cast]
    exact (le_max_right ..).trans (le_abs_self _)

variable {X Y : I → C} {J : I → Type} {f : ∀ i, J i → (X i ⟶ Y i)}

theorem Charged.series (g : Grading u J)
    (hf : Charged (fun z : Sigma J => |u z.1| + ell (g.deg z.1 z.2))
      (fun z => w z.1 - g.deg z.1 z.2) (fun z => f z.1 z.2)) :
    Charged u w (fun i => ∑' j, f i j) := by
  apply Charged.glue (fun i => w i ≤ 0)
  · rw [charged_iff_stretched]
    let G := g.reindex (Subtype.val : {i // w i ≤ 0} → I)
    refine (G.stretched_tsum (f := fun z => ‖f z.1.val z.2‖ₑ) ?_).of_le
      (fun _ => enorm_tsum_le_tsum_enorm)
    refine ((charged_iff_stretched.mp hf).reindex
      (fun z : Σ i : {i // w i ≤ 0}, J i.val => ⟨z.1.val,z.2⟩)).lower ?_
    intro z
    change max (-(w z.1.val)) (g.deg z.1.val z.2) ≤ -(w z.1.val - g.deg z.1.val z.2)
    exact max_le (by linarith) (by linarith [z.1.property])
  · exact Charged.of_literal (.const _ 0) fun i _ => neg_nonpos.mpr (not_le.mp i.property).le

variable {T : TameSys C} [T.Law] [T.RankComplete]

/-- Tame completeness, with stretched decay. -/
theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.TameSys.RankComplete.stretched
    {a : ∀ i, ℕ → (X i ⟶ Y i)}
    (hx : T.GoodObj u X) (hy : T.GoodObj u Y)
    (ha : T.GoodMap (fun p : I × ℕ => |u p.1| + p.2) (fun p => a p.1 p.2))
    (hd : StretchedSeq u (fun p => ‖a p.1 (p.2+1) - a p.1 p.2‖ₑ)) :
    ∃ b, T.GoodMap u b ∧ ∀ i, Tendsto (a i) atTop (𝓝 (b i)) := by
  obtain ⟨q,hq⟩ := hd.tail
  let r (i : I) (n : ℕ) := |u i| + n + 1
  let t (i : I) (n : ℕ) := n + ⌈q (r i n)⌉₊
  have inc (i : I) (n : ℕ) : t i n ≤ t i (n+1) := by
    apply Nat.add_le_add (by omega)
    exact Nat.ceil_mono (q.mono (by dsimp [r]; gcongr; omega))
  have ht : Poly (fun p : I × ℕ => |u p.1| + p.2)
      (fun p => |u p.1| + t p.1 p.2) := by
    refine ((Poly.refl _).add ((((Poly.refl _).add (.const _ 1)).growth q).add
      (.const _ 1))).of_le' fun p => ?_
    rw [abs_of_nonneg (by positivity)]
    unfold t r; rw [Nat.cast_add, ← add_assoc]
    exact add_le_add le_rfl (Nat.ceil_lt_add_one (q.nonneg _)).le
  have d (i : I) (n : ℕ) :
      rk (a i (t i (n+1)) - a i (t i n)) ≤ Real.exp (-n : ℝ) := by
    refine (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp ?_
    refine le_trans ?_ ((hq (i,t i n) (r i n)
      (le_add_of_nonneg_left (by positivity))
      (by dsimp [r]; linarith)
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_left ..)))).trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (by unfold r; linarith [abs_nonneg (u i)]))))
    obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le (inc i n)
    have E := Finset.sum_range_sub (fun j => a i (t i n + j)) k
    simp only [← Nat.add_assoc, Nat.add_zero] at E
    rw [e, ← norm_eq_rk, ofReal_norm, ← E]
    exact (enorm_sum_le ..).trans (ENNReal.sum_le_tsum _)
  obtain ⟨b,hb,h⟩ := TameSys.RankComplete.complete hx hy
    (f := fun i n => a i (t i n))
    ((ha.reindex (fun p : I × ℕ => (p.1,t p.1 p.2))).mono ht) d
  refine ⟨b,hb,fun i => tendsto_nhds_of_cauchySeq_of_subseq ?_
    (tendsto_atTop_mono (g := t i) (fun n => Nat.le_add_right ..) tendsto_id) (h i)⟩
  refine cauchySeq_of_summable_dist ?_
  simp_rw [dist_eq_norm_sub']
  exact tsum_enorm_ne_top_iff_summable_norm.mp (hd.tsum_ne_top i fun _ => enorm_ne_top)

/-- Absolute rank convergence and tame sums for graded families. -/
theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.TameSys.RankComplete.series
    (g : Grading u J) (hx : T.GoodObj u X) (hy : T.GoodObj u Y)
    (hf : T.GoodMap g.cost (fun z => f z.1 z.2))
    (hd : g.Decays (fun z => ‖f z.1 z.2‖ₑ)) :
    T.GoodMap u (fun i => ∑' j, f i j) ∧
      ∀ i, Summable (f i) ∧ Summable (fun j => rk (f i j)) := by
  let a i n := ∑ j ∈ g.cut i n, f i j
  have ha : T.GoodMap (fun p : I × ℕ => |u p.1| + p.2) (fun p => a p.1 p.2) := by
    have e i n : a i n = ∑ j : g.cut i n, f i j := by
      exact (Finset.sum_attach ..).symm
    simp only [e]
    refine TameSys.GoodMap.sum ?_ ?_
    · exact g.moderate_cut'.congr fun p => by simp
    · refine (hf.reindex (fun z : Σ p : I × ℕ, g.cut p.1 p.2 =>
        ⟨z.1.1,z.2.val⟩)).mono ((Poly.refl _).of_le' fun z => ?_)
      dsimp only [Grading.cost]
      rw [abs_of_nonneg (by positivity)]
      exact add_le_add le_rfl (Nat.cast_le.mpr ((g.mem_cut).mp z.2.property).le)
  have dd : StretchedSeq u (fun p => ‖a p.1 (p.2+1) - a p.1 p.2‖ₑ) := by
    refine hd.layer.of_le fun p => ?_
    unfold a; rw [g.sum_cut_succ, add_sub_cancel_left]
    exact enorm_sum_le ..
  obtain ⟨b,hb,h⟩ := TameSys.RankComplete.stretched (a := a) hx hy ha dd
  have sm i : Summable (fun j => ‖f i j‖) :=
    tsum_enorm_ne_top_iff_summable_norm.mp (hd.tsum_ne_top i fun _ => enorm_ne_top)
  have hs i : HasSum (f i) (b i) :=
    tendsto_nhds_of_cauchySeq_of_subseq
      (cauchySeq_finset_of_summable_norm (sm i)) (g.tendsto_cut i) (h i)
  simp only [fun i => (hs i).tsum_eq]
  exact ⟨hb,fun i => ⟨(hs i).summable,sm i⟩⟩

end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
