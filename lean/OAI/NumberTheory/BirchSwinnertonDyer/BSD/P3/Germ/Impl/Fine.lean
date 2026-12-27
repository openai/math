module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Impl.Match
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Riesz


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Impl

open _root_.CategoryTheory CategoryTheory Filter Real
open Vol Vol.Ban Probe
open scoped ENNReal Topology

variable {S : Probe} [S.Saturated] {X Y : Ban ℂ S}

open TopologicalSpace ArcCat
variable {U : Opens ℂ} {A B : ArcCat U S}
    {f : A ⟶ B} {P Q : Idx} (r : Reg f P) (s : Reg f Q)
open Potential MeasureTheory Metric

/-- Hypotheses on a pivot after changing source ball. -/
structure Fine (f : A ⟶ B) extends Ready f where
  d : ℂ → EReal
  w : Measure ℂ
  mass : Potential.Local.Riesz d U w
  reg_iff {P : Idx} (hp : P.disk.set ⊆ U) : Reg f P ↔ d P.disk.c ≠ ⊥
  iter {P : Idx} (r : Reg f P) : r.At (increment d P.disk.c P.disk.r)

lemma rank_anti (f : A ⟶ B) (h : Into P Q) :
    (M Q f).rank ≤ (M P f).rank := by
  simpa [Ban.rk, dense_mmove] using Ban.rk_le_source (mmove f h)

lemma rel_opp (h : P.relR Q < 1) : 1 < Q.relR P := by
  rw [← Con.rel_inv]; exact (one_lt_inv₀ (P.relR_pos Q)).mpr h

namespace Fine
variable {r s} (m : Fine f)
include m

lemma fin (r : Reg f P) : (M P f).Finite := by
  obtain ⟨Q,i,h,l⟩ := enlarge_idx r.subset
  let t := r.transfer h.center.symm i
  exact (t.outer r h (rel_opp l) (m.mult t.guard) (m.iter t)).1

lemma rate_one (r : Reg f P) :
    r.G 1 = increment m.d P.disk.c P.disk.r := by
  have h := (m.mass.continuousAt_increment P.pos r.subset).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Iio P.disk.r))
  apply le_antisymm
  · simpa using r.inner r (.self P) (m.mult r.guard) (m.iter r) (m.fin r)
  refine le_of_tendsto h ?_
  filter_upwards [Ioo_mem_nhdsLT P.pos] with t ht
  obtain ⟨h,hL⟩ := bigger (P := P) (Q := resize P t ht.1) rfl ht.2
  let r' := r.smaller h
  exact r.lower r' h hL (m.mult r.guard) (m.mult r'.guard) (m.iter r) (m.iter r') (m.fin r)

lemma support_left (r : Reg f P) {a : ℝ} (ha : 0 < a) (h : a < P.disk.r) :
    increment m.d P.disk.c P.disk.r - increment m.d P.disk.c a ≤
      (M P f).dim * (log P.disk.r - log a) := by
  obtain ⟨c,l⟩ := bigger (P := P) (Q := resize P a ha) rfl h
  have u := (rate_lip (m.fin r) (r.back 1) (P.relR_pos _) l.le).2
  rw [← m.rate_one r,sub_le_iff_le_add',← log_div P.pos.ne' ha.ne']
  refine u.trans (add_le_add (r.inner _ c (m.mult r.guard) (m.iter (r.smaller c)) (m.fin r)) ?_)
  rw [log_one,zero_sub,← log_inv,Con.rel_inv]; exact le_rfl

lemma support_right (r : Reg f P) {a : ℝ} (h : P.disk.r < a)
    (i : closedBall P.disk.c a ⊆ U) :
    (M P f).dim * (log a - log P.disk.r) ≤
      increment m.d P.disk.c a - increment m.d P.disk.c P.disk.r := by
  have ha := P.pos.trans h
  obtain ⟨c,l⟩ := bigger (P := resize P a ha) (Q := P) rfl h
  let r' := r.transfer c.center.symm i
  rw [← m.rate_one r,← log_div ha.ne' P.pos.ne',le_sub_iff_add_le]
  exact (r'.outer r c (rel_opp l) (m.mult r'.guard) (m.iter r')).2

lemma rank_lower_open (r : Reg f P) :
    m.w (ball P.disk.c P.disk.r) ≤ (M P f).rank := by
  have e := exp_log P.pos
  have i : closedBall P.disk.c (exp (log P.disk.r)) ⊆ U := e.symm ▸ r.subset
  have g := m.mass.deriv_left i
  rw [e,hasDerivWithinAt_iff_tendsto_slope' (by simp)] at g
  have fin := (measure_mono ball_subset_closedBall).trans_lt
    (m.mass.finite (isCompact_closedBall ..) r.subset)
  rw [← (m.fin r).ofReal_dim,← ENNReal.ofReal_toReal fin.ne]
  refine ENNReal.ofReal_le_ofReal (le_of_tendsto g ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [slope_comm,slope_def_field,e,div_le_iff₀ (sub_pos.mpr ht)]
  simpa using m.support_left r (exp_pos t) ((exp_lt_exp.mpr ht).trans_eq e)

lemma rank_upper_closed (r : Reg f P) :
    (M P f).rank ≤ m.w P.disk.set := by
  obtain ⟨t,h,ht⟩ := enlarge_radius r.subset
  have e := exp_log P.pos
  have i : closedBall P.disk.c (exp (log P.disk.r)) ⊆ U := e.symm ▸ r.subset
  have g := m.mass.deriv_right i
  rw [e,hasDerivWithinAt_iff_tendsto_slope' (by simp)] at g
  rw [← (m.fin r).ofReal_dim]
  refine (ENNReal.ofReal_le_ofReal (ge_of_tendsto g ?_)).trans ENNReal.ofReal_toReal_le
  filter_upwards [self_mem_nhdsWithin,continuous_exp.continuousWithinAt.eventually
    (ge_mem_nhds (e.trans_lt h))] with x hx hx'
  rw [slope_def_field,e,le_div_iff₀ (sub_pos.mpr hx)]
  simpa using m.support_right r (e.symm.trans_lt (exp_lt_exp.mpr hx))
    ((closedBall_subset_closedBall hx').trans ht)

end Fine

/-!
## Formulas for G
-/

lemma Con.cost_mmove (h : Con P Q) (f : A ⟶ B) : ocost (mmove f h.into) 0 = 0 :=
  Space.ocost_quotMap_eq_zero _ _ (h.ocost_move _)

/-- Intertwine backward shifts. -/
@[reassoc] lemma Reg.back_move (h : Con P Q) :
    (P.relR Q • r.back 1) ≫ mmove f h.into = mmove f h.into ≫ s.back 1 := by
  rw [← cancel_epi (K P f).π]
  simp [π_back_assoc,π_back,π_mmove_assoc,π_mmove,
    r.move_err_assoc s h]

namespace Fine

variable {r s} (m : Fine f)
include m

lemma rate_smaller (r : Reg f P) (h : Con P Q) :
    r.G (P.relR Q) = increment m.d Q.disk.c Q.disk.r := by
  let s := r.smaller h
  apply le_antisymm (r.inner s h (m.mult r.guard) (m.iter s) (m.fin r))
  rw [← m.rate_one s,Reg.G,one_smul]
  exact rate_pass (m.fin r) (m.fin s) _ (h.cost_mmove f) (dense_mmove ..)
    _ _ (r.back_move s h)

lemma rate_inner (r : Reg f P) {a : ℝ} (ha : 0 < a) (hle : a ≤ P.disk.r) :
    r.G (a/P.disk.r) = increment m.d P.disk.c a := by
  rcases hle.eq_or_lt with rfl | h
  · rw [div_self ha.ne']; exact m.rate_one r
  let Q := resize P a ha
  have heq : a/P.disk.r = P.relR Q := rfl
  have hJ : increment m.d Q.disk.c Q.disk.r = increment m.d P.disk.c a :=
    congrArg₂ _ (show Q.disk.c = _ from rfl) (show Q.disk.r = _ from rfl)
  rw [heq,← hJ]
  exact m.rate_smaller r (bigger (P := P) (Q := Q) rfl h).1

lemma log_back (r : Reg f P) :
    logDet (r.back 1).hom = increment m.d P.disk.c P.disk.r := by
  rw [← m.rate_one r,Reg.G,one_smul,
    rate_expansive (m.fin r) (r.expansive_back _)]

lemma rate_outer (r : Reg f P) {b : ℝ} (hb : 1 ≤ b) :
    r.G b = increment m.d P.disk.c P.disk.r + (M P f).dim * log b := by
  rw [Reg.G,rate_expansive_smul (m.fin r) (r.expansive_back _) hb,m.log_back]

/-! ## Cofinality of regular disks -/

variable {C' D : Disk}

lemma exists_regular (h : C'.Inside D) (hd : D.set ⊆ U) (k : ℕ) :
    ∃ P : Idx, Reg f P ∧ P.Over C' ∧ P.disk.Inside D ∧ k ≤ P.k := by
  have hb := hd ((Disk.le_iff_subset.mp h.le) C'.center_mem)
  unfold Disk.Inside at h
  let ε := (D.r - (dist C'.c D.c + C'.r)) / 2
  have he : 0 < ε := half_pos (sub_pos.mpr h)
  obtain ⟨z,hr,hz⟩ := ((m.mass.frequently hb).and_eventually (ball_mem_nhds C'.c he)).exists
  let C : Disk := ⟨z,C'.r + ε,add_nonneg C'.nonneg he.le⟩
  obtain ⟨P,hp,e,hk⟩ := Idx.exists_disk (show C'.Inside C from by
    simpa [Disk.Inside, C, dist_comm C'.c, add_comm C'.r] using hz) k
  suffices hi : P.disk.Inside D from
    ⟨P,(m.reg_iff ((Disk.le_iff_subset.mp hi.le).trans hd)).mpr (by simpa [e,C]),hp,hi,hk⟩
  rw [e]; change dist z D.c + (C'.r + ε) < D.r
  dsimp only [ε] at *; linarith [dist_triangle z C'.c D.c]

lemma regular_after (h : P.Over C') (hp : P.disk.set ⊆ U) :
    ∃ Q, Reg f Q ∧ Q.Over C' ∧ P.Steps Q := by
  obtain ⟨R,a,s,-⟩ := Idx.exists_concentric h
  obtain ⟨Q,r,b,hi,k⟩ := m.exists_regular a.inside ((into_of_le s.le).subset.trans hp) P.k
  exact ⟨Q,r,b,s.1.mono hi.le,k⟩

lemma finite (hp : P.disk.set ⊆ U) : (M P f).Finite := by
  obtain ⟨t,ht,he⟩ := enlarge_radius hp
  obtain ⟨Q,r,a,-⟩ := m.exists_regular
    (show P.disk.Inside ⟨P.disk.c,t,(P.pos.trans ht).le⟩ by simpa [Disk.Inside]) he 0
  exact finite_of_rank_le (m.fin r) (rank_anti f (into_of_over a))


end Fine
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Impl
