module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.ArcCat.Nuclear
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.WeightSum
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det.Nuclear


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory


namespace BSD.P3.ArcCat
open TopologicalSpace Vol Germ Germ.Impl Det Filter _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
open scoped ENNReal Topology

variable {S : Probe} [S.Saturated] {U : Opens ℂ} {A B : ArcCat U S}

variable {X Y : Ban ℂ S}

/-- The coefficient cost bound, even without linear marker. -/
def Recurrence (a : Series X Y) : Prop :=
  ∃ p : Growth, ∀ t : ℝ, 0 ≤ t →
    ∑' k : ℕ, ocost (a k) (-t - 2 * Real.log (k+1)) ≤ ENNReal.ofReal (p t)

/-- Allow the bound after changing source. -/
def Thin (a : Series X Y) : Prop :=
  ∃ (W : Ban ℂ S) (e : W ≅ X), Recurrence (fun k => e.hom ≫ a k)

structure Compatible (t : Raw U X Y) : Prop where
  bound (D : Disk) (h : D.set ⊆ U) (hp : 0 < D.r) : Thin (scale t D h)
  agrees (D : Disk) (h : D.set ⊆ U) (hp : 0 < D.r) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k => z^k • scale t D h k)
      (t ⟨_,h (mem_disk D hz.le)⟩ 0)

variable {a : Series X Y}

lemma recurrence_budget (x : ℝ) (s : Finset ℕ) :
    ∑ k ∈ s, Real.exp (x - 2 * Real.log (k+1)) ≤ Real.exp (x+1) := by
  let n := s.sup id + 1
  have hs : s ⊆ Finset.range n := fun k hk =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
  apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg hs (by intros; positivity))
  let b (k : ℕ) := Real.exp (x+1) / (k+1)
  calc
    _ ≤ ∑ k ∈ Finset.range n, (b k - b (k+1)) := Finset.sum_le_sum fun k _ => by
      dsimp [b]
      push_cast
      rw [Real.exp_sub,Real.exp_add,two_mul,Real.exp_add,Real.exp_log (by positivity)]
      field_simp
      nlinarith [Real.add_one_le_exp 1]
    _ ≤ _ := by
      rw [Finset.sum_range_sub']
      apply le_trans (sub_le_self _ (show 0 ≤ b n by unfold b; positivity))
      simp [b]

lemma Recurrence.mono {X' Y' : Ban ℂ S} {b : Series X' Y'} (h : Recurrence a)
    (hb : ∀ k t, ocost (b k) t ≤ ocost (a k) t) :
    Recurrence b :=
  ⟨h.choose,fun _ ht => (ENNReal.tsum_le_tsum fun k => hb k _).trans (h.choose_spec _ ht)⟩

private lemma Recurrence.majorant (h : Recurrence a) :
    ∃ b : ℕ → ℝ, (∀ k, 0 ≤ b k) ∧ Summable b ∧
      ∀ k, CostCat.gauge (a k) ≤ ENNReal.ofReal (b k) := by
  obtain ⟨p,hp⟩ := h
  let w (k : ℕ) := -(0:ℝ) - 2 * Real.log (k+1)
  have hc : ∑' k, ocost (a k) (w k) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hp 0 le_rfl)
  have hw : Summable fun k => Real.exp (w k) :=
    summable_of_sum_le (by intro; positivity) (recurrence_budget _)
  refine ⟨_, ?_, hw.add (ENNReal.summable_toReal hc), ?_⟩
  · intro; positivity
  · intro k
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_toReal (ENNReal.lt_top_of_tsum_ne_top hc k).ne]
    exact (CostCat.gauge_le _ (w k)).trans (max_le le_self_add le_add_self)

lemma Recurrence.summable (h : Recurrence a) : Summable a := by
  obtain ⟨_,h₀,hb,hle⟩ := h.majorant
  exact summable_of_gauge_le h₀ hb hle

lemma Recurrence.nuclear (h : Recurrence a) : Nuclear (∑' k, a k) := by
  have hs := h.summable.hasSum
  obtain ⟨p,hp⟩ := h
  refine ⟨p.comp (Growth.id + 2), fun t ht => ?_⟩
  simp only [Growth.comp_apply,Growth.add_apply,Growth.id_apply,Growth.two_apply,max_eq_right ht]
  refine le_trans ?_ (hp (t+2) (by positivity))
  refine ocost_le_of_tendsto hs (show -(t+2)+1 < -t by linarith)
    (Eventually.of_forall fun s => ?_)
  exact (ocost_sum _ _ _ (recurrence_budget _ _)).trans (ENNReal.sum_le_tsum s)

lemma Recurrence.exists_col (h : Recurrence a) :
    ∃ c, Nuclear c ∧ Impl.seq c = a := by
  have hr : Recurrence (fun k => a k ≫ unit Y k) :=
    h.mono (fun k t => by simpa using ocost_comp (a k) (unit Y k) t 0)
  refine ⟨_,hr.nuclear,Formal.ext fun m => ?_⟩
  rw [Impl.seq, ← (hr.summable.hasSum.post (coeff Y m)).tsum_eq]
  simp [unit_coeff,CategoryTheory.comp_ite]

private lemma twist_le {z : ℂ} (hz : ‖z‖ ≤ 1) (k : ℕ) (t : ℝ) :
    ocost (z^k • a k) t ≤ ocost (a k) t := by
  apply ocost_smul
  rw [norm_pow]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (pow_le_one₀ (norm_nonneg _) hz)

lemma Recurrence.scale (ha : Recurrence a) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Recurrence (fun k => z^k • a k) :=
  ha.mono (twist_le hz)

open CostCat in
private lemma gauge_bound {ι : Type} {f : ι → (X ⟶ Y)} {b : ι → ℝ≥0∞}
    (hf : Summable f) (hle : ∀ i, gauge (f i) ≤ b i) :
    gauge (∑' i, f i) ≤ ∑' i, b i := by
  classical
  have e (x : X ⟶ Y) : gauge x = edist x 0 := by change _ = CostCat.gauge (x - 0); simp
  rw [e]
  refine le_of_tendsto_of_tendsto (hf.hasSum.edist tendsto_const_nhds)
    ENNReal.summable.hasSum (Eventually.of_forall fun s ↦ ?_)
  simp only [← e]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (gauge_add ..).trans (add_le_add (hle i) ih)

lemma Recurrence.continuousOn (ha : Recurrence a) :
    ContinuousOn (fun z : ℂ => ∑' k, z^k • a k) {z | ‖z‖ ≤ 1} := by
  obtain ⟨b,hb,hs,hle⟩ := ha.majorant
  have he : ∑' k, ENNReal.ofReal (b k) ≠ ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hb hs]
    exact ENNReal.ofReal_ne_top
  refine TendstoUniformlyOn.continuousOn (p := atTop)
    (F := fun (s : Finset ℕ) z => ∑ k ∈ s, z^k • a k)
    ?_ (Eventually.frequently (Eventually.of_forall fun _ => by fun_prop))
  refine EMetric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [(ENNReal.tendsto_tsum_compl_atTop_zero he).eventually
    (gt_mem_nhds hε)] with s h z (hz : ‖z‖ ≤ 1)
  change CostCat.gauge ((∑' k, z^k • a k) - ∑ k ∈ s, z^k • a k) < _
  have sm := (ha.scale hz).summable
  rw [← sm.sum_add_tsum_compl (s := s), add_sub_cancel_left]
  refine (gauge_bound (sm.subtype _) ?_).trans_lt h
  intro k
  refine le_trans ?_ (hle k)
  exact iInf_mono fun _ => max_le_max le_rfl (twist_le hz _ _)

lemma Recurrence.thin (ha : Recurrence a) : Thin a := by
  exact ⟨X, Iso.refl _, by simpa⟩

namespace Thin

lemma exists_col (ha : Thin a) :
    ∃ c, Nuclear c ∧ Impl.seq c = a := by
  obtain ⟨W,e,h⟩ := ha
  obtain ⟨c,hc,eq⟩ := h.exists_col
  refine ⟨_,hc.precomp e.inv,Formal.ext fun n => ?_⟩
  rw [seq_pre,eq,Formal.const_comp_apply]
  exact e.inv_hom_id_assoc _

lemma summable (ha : Thin a) : Summable a := by
  obtain ⟨W,e,h⟩ := ha
  simpa using (h.summable.hasSum.pre e.inv).summable

lemma scale (ha : Thin a) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Thin (fun k => z^k • a k) := by
  obtain ⟨W,e,h⟩ := ha
  exact ⟨W,e,by simpa using h.scale hz⟩

lemma continuousOn (ha : Thin a) :
    ContinuousOn (fun z : ℂ => ∑' k, z^k • a k) {z | ‖z‖ ≤ 1} := by
  obtain ⟨W,e,h⟩ := ha
  refine ContinuousOn.congr
    ((continuous_cost_comp (f := fun _ => e.inv) continuous_const continuous_id).comp_continuousOn
      h.continuousOn) (fun z hz => ?_)
  simpa using ((h.scale hz).summable.hasSum.pre e.inv).tsum_eq

end Thin

variable {t : Raw U X Y}

lemma Compatible.thin (ht : Compatible t) (D : Disk) (h : D.set ⊆ U) :
    Thin (scale t D h) := by
  rcases lt_or_eq_of_le D.nonneg with hr|hr
  · exact ht.bound _ _ hr
  · obtain ⟨r,hp,h'⟩ := enlarge_radius h
    rw [← hr] at hp
    obtain ⟨W,e,he⟩ := ht.bound ⟨D.c,r,hp.le⟩ h' hp
    refine ⟨W,e,he.mono fun k x => ?_⟩
    cases k <;> simp [scale,← hr]

lemma Compatible.fits (ht : Compatible t) : Fits t where
  column D h := by
    obtain ⟨c,_,e⟩ := (ht.thin D h).exists_col
    exact ⟨c,e⟩
  agrees D h z hz := by
    rcases lt_or_eq_of_le D.nonneg with hr|hr
    · exact ht.agrees _ _ hr hz
    · simp only [← hr,Complex.ofReal_zero,zero_mul,add_zero]
      refine (hasSum_ite_eq' (0 : ℕ) _).congr_fun ?_
      intro k; cases k <;> simp [scale,← hr]

lemma Compatible.nColumn (ht : Compatible t) : NColumn ht.fits.hom :=
  nColumn_of _ (fun D h => (ht.thin D h).exists_col) ht.fits.agrees

end BSD.P3.ArcCat

end OAI.NumberTheory.BirchSwinnertonDyer
