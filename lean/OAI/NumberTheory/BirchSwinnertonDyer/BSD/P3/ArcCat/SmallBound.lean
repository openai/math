module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.ArcCat.Nuclear
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.ArcCat.Model
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det.Nuclear
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.Soft


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory


namespace BSD.P3.ArcCat
open TopologicalSpace Vol Germ Germ.Impl Det _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
open scoped ENNReal Topology

variable {S : Probe} [S.Saturated] {U : Opens ℂ} {A B : ArcCat U S}

variable {f : A ⟶ B} {W : Ban ℂ S} {g : W ⟶ A.base}

/-- In this ball, uniform norm bound for coefficients on every disk. -/
def Fitted (f : A ⟶ B) (g : W ⟶ A.base) :=
  ∀ (D : Disk) (h : D.set ⊆ U), ∃ t, ∀ k, ocost (g ≫ (expands D h).map f k) t = 0

lemma fitted_iff (hf : Column f) :
    Fitted f g ↔ ∀ (D : Disk) (h : D.set ⊆ U), ∃ t, ocost (g ≫ hf.col D h) t = 0 := by
  simp only [Fitted,← hf.seq_col,seq,box_ocost,Category.assoc]

theorem Column.exists_fitted (hf : Column f) :
    ∃ W, ∃ g : W ≅ A.base, ocost g.hom 0 = 0 ∧ Fitted f g.hom := by
  obtain ⟨m,b⟩ := hf.covered.model
  refine ⟨_,m.e,b,?_⟩
  have : Fitted m.arc m.e.hom := (fitted_iff m.column).mpr m.bound_col
  exact (congrArg (fun x => Fitted x m.e.hom) (hf.eq_arc m)).mpr this

lemma Fitted.small (hg : Fitted f g) (hf : NColumn f) (D : Disk) (h : D.set ⊆ U) :
    ∃ a M : ℝ, 0 < a ∧
      (∀ k : ℕ, ocost (g ≫ (expands D h).map f k) (-a*k+M) = 0) ∧
      ∃ p : Growth, ∀ (k : ℕ) (t : ℝ), 0 ≤ t →
        ocost (g ≫ (expands D h).map f k) (-a*k-t) ≤ ENNReal.ofReal (p t) := by
  obtain ⟨r,hr,h'⟩ := enlarge_radius h
  have hp := D.nonneg.trans_lt hr
  obtain ⟨b,hb,hb'⟩ := exists_between ((div_lt_one hp).mpr hr)
  have bp : 0 < b := (div_nonneg D.nonneg hp.le).trans_lt hb
  let a := -Real.log b
  let c := hf.column.col ⟨D.c,r,hp.le⟩ h'
  obtain ⟨M,hc⟩ := (fitted_iff hf.column).mp hg ⟨D.c,r,hp.le⟩ h'
  have bound (k : ℕ) (t : ℝ) :
      ocost (g ≫ (expands D h).map f k) (-a*k-t) ≤ ocost (g ≫ c) (-t) := by
    rw [expands_concentric f D h hp h', ← hf.column.seq_col, seq,
      Linear.comp_smul, ← Category.assoc]
    refine le_trans (ocost_smul _ _ (s := -t) ?_) ?_
    · rw [Real.exp_sub,Real.exp_neg,← div_eq_mul_inv]
      gcongr
      rw [show -a*k = k * Real.log b by unfold a; ring,
        Real.exp_nat_mul,Real.exp_log bp]
      rw [norm_pow,norm_div,Complex.norm_real,Complex.norm_real,
        Real.norm_of_nonneg D.nonneg,Real.norm_of_nonneg hp.le]
      exact pow_le_pow_left₀ (div_nonneg D.nonneg hp.le) hb.le _
    · simpa using ocost_comp (g ≫ c) (coeff B.base k) (-t) 0
  obtain ⟨p,hp'⟩ : Nuclear (g ≫ c) := (hf.nuclear _ _).precomp _
  refine ⟨a,M,neg_pos.mpr (Real.log_neg bp hb'),?_,p,
    fun k t ht => (bound _ _).trans (hp' t ht)⟩
  intro k
  simpa [c,hc] using bound k (-M)

private lemma log_bound {a : ℝ} (ha : 0 < a) :
    ∃ c, 0 ≤ c ∧ ∀ k : ℕ, 2 * Real.log (k+1) ≤ (a/2)*k + c := by
  refine ⟨a + 2 * |Real.log (a/4)|, by positivity, fun k => ?_⟩
  have h := Real.log_le_sub_one_of_pos (show 0 < (a/4)*(k+1) by positivity)
  rw [Real.log_mul (by positivity) (by positivity)] at h
  linarith [neg_le_abs (Real.log (a/4))]

/-- The recurrence bound (with marker), in this ball, on all disks. -/
theorem Fitted.recurrence (hg : Fitted f g) (hf : NColumn f) (D : Disk) (h : D.set ⊆ U) :
    ∃ p : Growth, ∀ t : ℝ, 0 ≤ t →
      ∑' k : ℕ, ((k:ℝ≥0∞)+1) *
        ocost (g ≫ (expands D h).map f k) (-t - 2 * Real.log (k+1))
      ≤ ENNReal.ofReal (p t) := by
  obtain ⟨a,M,ha,h0,p,hp⟩ := hg.small hf D h
  obtain ⟨d,hd,hlog⟩ := log_bound ha
  let c := d + |M|
  have hc : 0 ≤ c := by unfold c; positivity
  have hcd : d ≤ c := by unfold c; simp
  have hdM : d + M ≤ c := by unfold c; simpa using le_abs_self M
  let q := Growth.id + Growth.const c
  let r := q * Growth.const (a/2)⁻¹
  refine ⟨(r+1) * p.comp q * intFee.comp r,
    fun t ht => Jensen.nat_sum_fee fun k => ?_⟩
  have qt : q t = t+c := by simp [q, ht,hc]
  by_cases hk : (a/2)*k ≤ t+c
  · have hk' : (k:ℝ) ≤ r t := by
      rw [Growth.mul_apply,qt,Growth.const_apply,abs_of_nonneg (by positivity),← div_eq_mul_inv]
      exact (le_div_iff₀' (by positivity)).mpr hk
    rw [Growth.mul_apply,ENNReal.ofReal_mul (Growth.nonneg ..),
      Growth.mul_apply,ENNReal.ofReal_mul (Growth.nonneg ..),
      Growth.add_apply,Growth.one_apply,Growth.comp_apply,Growth.comp_apply]
    refine mul_le_mul' (mul_le_mul' ?_ ?_)
      (ENNReal.ofReal_le_ofReal (intFee.mono hk'))
    · simpa [ENNReal.ofReal_add (show 0 ≤ (k:ℝ) by positivity) zero_le_one] using
        ENNReal.ofReal_le_ofReal (add_le_add_left hk' 1)
    · refine le_trans (ocost_mono _ ?_) (hp k _ (q.nonneg t))
      nlinarith [hlog k, show (0:ℝ) ≤ k by positivity]
  · have : ocost (g ≫ (expands D h).map f k) (-t - 2 * Real.log (k+1)) = 0 :=
      nonpos_iff_eq_zero.mp ((ocost_mono _ (by linarith [hlog k])).trans_eq (h0 k))
    simp [this]

theorem NColumn.smallBound (hf : NColumn f) (D : Disk) (h : D.set ⊆ U) :
    ∃ W, ∃ g : W ⟶ A.base, IsIso g ∧ ocost g 0 = 0 ∧
      ∃ p : Growth, ∀ t : ℝ, 0 ≤ t →
        ∑' k : ℕ, ((k:ℝ≥0∞)+1) *
          ocost (g ≫ (expands D h).map f k) (-t - 2 * Real.log (k+1))
        ≤ ENNReal.ofReal (p t) := by
  obtain ⟨_,g,b,hg⟩ := hf.column.exists_fitted
  exact ⟨_,g.hom,inferInstance,b,hg.recurrence hf D h⟩

end BSD.P3.ArcCat

end OAI.NumberTheory.BirchSwinnertonDyer
