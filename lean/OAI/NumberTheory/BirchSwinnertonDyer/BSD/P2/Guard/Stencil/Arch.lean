module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Guard.Stencil
import Mathlib.Analysis.SpecialFunctions.NonIntegrable

/-!
# Mask generators at infinity
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open Set Filter Topology

namespace Guard

open scoped ENNReal Classical

variable {F : Level} {G : Fence}

namespace Stencil

open MeasureTheory Real

-- Attainment of minimum and divergence.

section

variable (w : IPlace F) (g : F.G) (P : Rx)

private lemma continuous_quot (a : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous fun z => ENNReal.ofReal a / ENNReal.ofReal |f z| :=
  (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp
    ((ENNReal.continuous_ofReal.comp hf.abs).inv)

lemma ray_lsc : LowerSemicontinuous fun z => ∫⁻ t, ray g P z t := by
  rw [lowerSemicontinuous_iff_le_liminf]
  intro z
  refine le_trans (lintegral_mono fun t => ?_) (lintegral_liminf_le (measurable_ray g))
  have : Continuous fun u => ray g P u t := continuous_quot _ (continuous_const.sub continuous_id)
  exact (this.tendsto z).liminf_eq.ge

lemma archEval_lsc : LowerSemicontinuous (archEval w g P) := by
  unfold archEval
  apply (continuous_quot _ continuous_id).lowerSemicontinuous.add
  exact (ENNReal.continuous_div_const 2 (by simp)).comp_lowerSemicontinuous
    ((ray_lsc g P).add ((ray_lsc _ P).comp continuous_neg)) (fun _ _ h => ENNReal.div_le_div_right h _)

lemma closed_separator (x y : Point F) :
    ∃ z ∈ uIcc (coord g x) (coord g y), archEval w g P z ≤ archTest w g P x y := by
  obtain ⟨z,hz,h⟩ := ((archEval_lsc w g P).lowerSemicontinuousOn
    (uIcc (coord g x) (coord g y))).exists_isMinOn nonempty_uIcc isCompact_uIcc
  exact ⟨z,hz, le_iInf₂ (fun _ ht => h (Ioo_subset_Icc_self ht))⟩

end

private lemma avoids {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {a b z : ℝ} (hab : a < b)
    (h : (∫⁻ t in Icc a b, (ENNReal.ofReal |f t - z|)⁻¹) < ⊤)
    (s : ℝ) (hs : s ∈ Icc a b) : f s ≠ z := by
  rintro rfl
  suffices IntervalIntegrable (fun t => (t-s)⁻¹) volume a b by
    rw [intervalIntegrable_sub_inv_iff, uIcc_of_le hab.le] at this
    exact this.elim hab.ne (· hs)
  obtain ⟨K,hK⟩ := hf.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_Icc a b) isCompact_Icc
  have hk : (0:ℝ) < K+1 := by positivity
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab.le]
  refine ⟨by fun_prop, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (a := ENNReal.ofReal ((K:ℝ)+1)) ENNReal.ofReal_lt_top h)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Icc (fun t ht => ?_)
  rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (.inr (ENNReal.ofReal_pos.mpr hk).ne')
    (.inl ENNReal.ofReal_ne_top), ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  by_cases e : t = s
  · simp [e,hk.le]
  rw [norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr e)), mul_comm]
  exact (hK.dist_le_mul t ht s hs).trans (by rw [dist_eq_norm]; gcongr; linarith)

variable {w : IPlace F} {g h : F.G} {z : ℝ}

/-- In an oriented archimedean fiber a choice of label automorphism is
one of the two signed rays. -/
lemma ray_cases (e : h • Place.infinite w = g • Place.infinite w) :
    h = g ∨ h = g * w.conjOver ℚ := by
  have : (⟨0,h⟩ : F.Time) ∈ chart w g := (mem_chart w g).mpr (Place.infinite.inj e)
  exact this


private abbrev oriented (g : F.G) (k : F.G) (t : ℝ) := coord g (some (⟨t,k⟩ : F.Time))

private lemma smooth (g k : F.G) : ContDiff ℝ 1 (oriented g k) := by
  unfold oriented
  by_cases e : k = g <;> simp only [coord,e,↓reduceIte] <;> fun_prop

lemma avoids_active {P : Rx} (hl : LowerSemicontinuous (P.seam.down F))
    (hf : archEval w g P z < ⊤) {x} (hx : x ∈ archPts w g P) : coord g x ≠ z := by
  let f (u : ℝ) := z - u
  rw [← archCharge_eval] at hf
  rcases x with (_|⟨t,k⟩)
  · rintro rfl
    have := lt_of_le_of_lt le_self_add hf
    beta_reduce at this
    rw [coord_none,sub_zero,abs_zero,ENNReal.ofReal_zero,
      ← depth_none,ENNReal.div_zero (ENNReal.ofReal_pos.mpr hx.2).ne'] at this
    exact lt_irrefl _ this
  have h : (∫⁻ t, meter g f P k t) < ⊤ := by
    have := lt_of_le_of_lt le_add_self hf
    have both : (∫⁻ t, meter g f P g t) + (∫⁻ t, meter g f P (g*w.conjOver ℚ) t) < ⊤ := by
      change _ / 2 < ⊤ at this
      by_contra! hh
      change ((∫⁻ t, meter g f P g t)+(∫⁻ t, meter g f P (g*w.conjOver ℚ) t))/2 < ⊤ at this
      rw [top_unique hh,ENNReal.top_div_of_ne_top (by simp)] at this
      exact lt_irrefl _ this
    rcases show k = g ∨ k = g * w.conjOver ℚ from some_mem_points.mp hx.1 with e|e <;> subst k
    · exact lt_of_le_of_lt le_self_add both
    · exact lt_of_le_of_lt le_add_self both
  obtain ⟨c,hc,hc'⟩ := exists_between hx.2
  have nb : ∀ᶠ s in 𝓝 t, c < P.seam.down F ⟨s,k⟩ :=
    ((by fun_prop : Continuous (fun s => (⟨s,k⟩ : F.Time))).tendsto t).eventually (hl _ _ hc')
  obtain ⟨b,hb,lo⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (nhdsWithin_le_nhds nb)
  refine avoids (smooth g k) hb ?_ t ⟨le_rfl,hb.le⟩
  by_contra! e
  have : ⊤ ≤ ∫⁻ s, meter g f P k s := by
    rw [← ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne']
    refine (mul_le_mul' le_rfl e).trans (le_trans ?_ (setLIntegral_le_lintegral (Icc t b) _))

    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Icc fun s hs => ?_
    rw [abs_sub_comm,meter,div_eq_mul_inv]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (lo hs).le) le_rfl
  exact h.not_ge this

private abbrev Local (w : IPlace F) (g : F.G) (i : Pane F G) :=
  i.loc (.infinite w) = g • Place.infinite w

variable (m : Stencil F G)

private lemma here {i : m.Tiles} (hi : Local w g i.val) {a} (ha : i ∈ a) {x}
    (hx : i.val.Occupies (g • Place.infinite w) x) : x ∈ archPts w g (m.ink a) := by
  refine ⟨?_,m.pos_iff.mpr ⟨_,ha,hx⟩⟩
  cases i; rename_i i _
  change Local w g i at hi
  change i.Occupies _ x at hx
  cases x
  · simp
  rw [some_mem_points,mem_chart]
  cases i
  · contradiction
  rw [hx.2]
  exact Place.infinite.inj hi

private lemma here_rep {i : m.Tiles} (hi : Local w g i.val) {a} (ha : i ∈ a) :
    i.val.rep ∈ archPts w g (m.ink a) :=
  m.here hi ha (by rw [← hi]; exact Pane.occupies_rep ..)

private def seg (w : IPlace F) (g : F.G) (z : ℝ) : Set m.Tiles :=
  {i | Local w g i.val ∧ coord g i.val.rep < z}

private lemma miss (hf : archEval w g (m.ink univ) z < ⊤) {x}
    (hx : x ∈ archPts w g (m.ink univ)) : coord g x ≠ z :=
  avoids_active ((m.steps _).reg.lsc.lsc.comp F.continuous_liftTime) hf hx

private lemma sides (hf : archEval w g (m.ink univ) z < ⊤) {i : m.Tiles} {x}
    (hx : i.val.Occupies (g • Place.infinite w) x) (px : x ∈ points (chart w g)) :
    i ∈ m.seg w g z ∧ coord g x < z ∨ i ∉ m.seg w g z ∧ z < coord g x := by
  have hi : Local w g i.val := hx.arch px
  simp only [seg, _root_.Set.mem_ofPred_eq]
  suffices z ∉ uIcc (coord g i.val.rep) (coord g x) by
    rw [uIcc,mem_Icc] at this
    grind
  intro hz
  suffices ∃ y, i.val.Occupies (g • Place.infinite w) y ∧ coord g y = z by
    obtain ⟨_,hy,e⟩ := this
    exact m.miss hf (m.here hi (mem_univ _) hy) e
  generalize i.val = j at *
  cases j <;> cases x <;> try contradiction
  · exact ⟨none,hx,by simpa [Pane.rep,eq_comm] using hz⟩
  rename_i I slit x
  rcases x with ⟨t,k⟩
  have e : k = I.g := hx.2
  subst k
  have h₀ : I.mid.t ∈ Ioo I.a I.b := (I.mid_core slit.lt).1
  obtain ⟨s,hs,e⟩ := intermediate_value_uIcc (a := I.mid.t) (b := t)
    (smooth g I.g).continuous.continuousOn hz
  exact ⟨some ⟨s,I.g⟩,⟨ordConnected_Ioo.uIcc_subset h₀ hx.1 hs,rfl⟩,e⟩

private lemma lip (x : ℝ) : LipschitzWith 1 (fun u => x - u) :=
  .of_dist_le_mul (fun y z => by simp only [dist_sub_left]; simp)

private lemma seg_splits (hf : archEval w g (m.ink univ) z < ⊤) :
    Splits w g (m.ink (m.seg w g z)) (m.ink (m.seg w g z)ᶜ) (fun u => z-u) := by
  refine ⟨lip _,?_,?_⟩
  · rintro x ⟨hx,px⟩
    obtain ⟨i,hi,h⟩ := m.pos_iff.mp px
    exact sub_pos.mpr ((m.sides hf h hx).resolve_right fun e => e.1 hi).2
  · rintro x ⟨hx,px⟩
    obtain ⟨i,hi,h⟩ := m.pos_iff.mp px
    exact sub_neg.mpr ((m.sides hf h hx).resolve_left fun e => hi e.1).2

private lemma seg_funded {c} (hc : c < ⊤) (hb : archEval w g (m.ink univ) z ≤ c) :
    m.seg w g z ∈ m.funds (.infinite w) c := by
  let a := m.seg w g z
  refine ⟨archEval w g (m.ink a) z,archEval w g (m.ink aᶜ) z,?_,?_⟩
  swap
  · rwa [← archEval_add _ _ (m.steps _).nonneg (m.steps _).nonneg,m.ink_total]
  rintro h ⟨x,hx,px⟩ -
  obtain ⟨i,hi,ox⟩ := m.pos_iff.mp px
  have he : h • Place.infinite w = g • Place.infinite w := (ox.arch hx).symm.trans hi.1
  have s := m.seg_splits (hb.trans_lt hc)
  rcases ray_cases he with e|e <;> subst h
  · exact ⟨_,s,(archCharge_eval ..).le,(archCharge_eval ..).le⟩
  have eq (P) : archPts w (g * w.conjOver ℚ) P = archPts w g P := by
    rw [archPts, he, chart_mul_conj]
  have b (P) : archCharge w (g * w.conjOver ℚ) (-(fun u => -z-u)) P = archEval w g P z := by
    rw [archCharge_neg, archCharge_eval, archEval_flip,neg_neg]
  refine ⟨_, ⟨(lip (-z)).neg, ?_,?_⟩,(b _).le,(b _).le⟩
  · intro y hy
    rw [eq] at hy
    simpa [coord_mul_conj w g hy.1, neg_add_rev, sub_eq_add_neg,add_comm] using s.left hy
  · intro y hy
    rw [eq] at hy
    simpa [coord_mul_conj w g hy.1, neg_add_rev, sub_eq_add_neg,add_comm] using s.right hy

lemma spans_arch {c} (hc : c < ⊤) (a)
    (hb : cost F (.infinite w) (m.ink a) (m.ink aᶜ) ≤ c) :
    Spans (m.funds (.infinite w) c) a := by
  apply m.spans_loc
  intro v
  by_cases he : ∃ g : F.G, v = g • Place.infinite w
  swap
  · have only (k : Pane F G) (h : k.loc (.infinite w) = v) : k = .pin v := by
      cases k with
      | pin => exact congrArg Pane.pin h
      | seam I _ => exact (he ⟨I.g,h.symm⟩).elim
    refine ⟨∅,fun _ h => h.elim, ?_⟩
    intro i hi hi' j hj hj'
    have : i = j := Subtype.ext ((only _ hi').trans (only _ hj').symm)
    subst j
    contradiction
  obtain ⟨g,rfl⟩ := he
  refine ⟨range (m.seg w g), ?_, ?_⟩
  · have mono : Monotone (m.seg w g) := fun _ _ h _ hi => ⟨hi.1,hi.2.trans_le h⟩
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ -
    exact (le_total x y).imp (fun h => mono h) (fun h => mono h)
  intro i hi hi' j hj hj'
  obtain ⟨z,hz,hmin⟩ := closed_separator w g (m.ink univ) i.val.rep j.val.rep
  have low : archEval w g (m.ink univ) z ≤ c := by
    have ai := m.here_rep (w := w) (g := g) hi' hi
    have aj := m.here_rep (w := w) (g := g) hj' (show j ∈ aᶜ from hj)
    refine hmin.trans (le_trans ?_ hb)
    rw [← m.ink_total a]
    exact archTest_le_cost _ _ ai.1 aj.1 ai.2 aj.2
  refine ⟨_,⟨z,rfl⟩,fun _ hk => hk.1, ?_,m.seg_funded hc low⟩
  have ne₁ := m.miss (low.trans_lt hc) (m.here_rep hi' (mem_univ i))
  have ne₂ := m.miss (low.trans_lt hc) (m.here_rep hj' (mem_univ j))
  simp only [seg,Local,_root_.Set.mem_ofPred_eq,hi',hj',true_and]
  rw [uIcc,mem_Icc,min_le_iff,le_max_iff] at hz
  grind only

end Stencil

end Guard
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
