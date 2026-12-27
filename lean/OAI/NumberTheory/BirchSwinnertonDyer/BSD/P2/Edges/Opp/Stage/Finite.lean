module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Opp.Stage.Tame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TimeCell.Cell
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.BV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Opp.Layer


namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Set Filter Topology MeasureTheory
open scoped Classical

noncomputable section

namespace BSD.P2.Edges.Opp.Stage

open SharedCat

open P1

variable {O : H.Arith}
variable (S : Stage O) [S.Laws]

private def band (g : S.F.G) (x y : ℝ) (h : x < y) : Profile :=
  TimeCell.profile ⟨S.F,g,x,y,h⟩

omit [S.Laws] in
private theorem band_phase (g : S.F.G) (x y : ℝ) (h : x < y) :
    (band S g x y h).Phase S.F :=
  ⟨TimeCell.profile_nonneg _, TimeCell.compact_profile _,
    TimeCell.atLevel_profile _, TimeCell.bv_profile _⟩

omit [S.Laws] in
private theorem band_apply (g : S.F.G) (x y : ℝ) (h : x < y) (z : TimeAxis) :
    band S g x y h z = if z.t ∈ Ico x y ∧ S.F.res z.g = g then 1 else 0 := by
  rw [band, TimeCell.profile_apply, indicator]
  exact if_congr Iff.rfl rfl rfl

private def BandBound (a b R D : ℝ) : Prop :=
  ∀ g x y h, a ≤ x → y ≤ b → y-x ≤ R → S.Upper (band S g x y h) D

variable {a b D : ℝ}

private theorem single (k : BandBound S a b (b-a) D) (d : 0 ≤ D)
    (g : S.F.G) (G : StairGrid) (ha : a ≤ G.pt 0) (hb : G.pt G.n ≤ b)
    (f : ℝ → ℝ) (hf : 0 ≤ f) (hs : Function.support f ⊆ G.span)
    {C : ℝ} (hv : VariationBound f univ C) :
    ∃ q : Profile, q.Phase S.F ∧ S.Upper q ((C*C + C*C)*D) ∧
      ∀ z, q z = if S.F.res z.g = g then G.step (fun i => f (G.pt i)) z.t else 0 := by
  let P (r : ℝ → ℝ) (w : ℝ) : Prop :=
    ∃ q : Profile, q.Phase S.F ∧ S.Upper q (w*D) ∧
      ∀ z, q z = if S.F.res z.g = g then r z.t else 0
  have hz : P 0 0 := ⟨0, .zero, by simpa using S.upper_zero, by simp⟩
  have vh := G.variationBound_step_sample hv hs G.pt
    (fun i hi => Ico_subset_Icc_self (G.pt_mem hi))
  have vb (x) (_ : x ∈ univ) : ‖G.step (fun i => f (G.pt i)) x‖ ≤ C :=
    vh.norm_le_of_compact (G.compact_step _) x
  have vs : VariationBound (fun x => (G.step (fun i => f (G.pt i)) x)^2) univ (C*C+C*C) :=
    by simpa only [sq] using vh.mul vh hv.nonneg hv.nonneg vb vb
  suffices hstep : ∃ w ≤ C*C+C*C, P (G.step (fun i => f (G.pt i))) w by
    obtain ⟨_,hw,q,hq,hU,he⟩ := hstep
    exact ⟨q,hq,hU.mono (mul_le_mul_of_nonneg_right hw d),he⟩
  refine ⟨_, G.ascent_le _ vs, G.layers _ (fun _ _ => hf _) P hz ?_⟩
  rintro r w ⟨q,hq,hU,he⟩ i j hij hj s t ht hst h
  have hia := ha.trans (G.pt_le (Nat.zero_le i) (hij.le.trans hj))
  have hjb := (G.pt_le hj le_rfl).trans hb
  have bq := band_phase S g _ _ (G.pt_lt hij hj)
  have bu := k g _ _ (G.pt_lt hij hj) hia hjb (sub_le_sub hjb hia)
  unfold P
  rw [add_mul]
  refine ⟨_, hq.sup (bq.smul (ht.trans hst)), hU.raise bu hq bq ht hst ?_, ?_⟩
  · ext z
    by_cases hz : z.t ∈ Ico (G.pt i) (G.pt j) ∧ S.F.res z.g = g
    · simp only [Profile.inf_apply, Profile.smul_apply, he, band_apply, _root_.ite_eq_left hz,
        _root_.ite_eq_left hz.2, h _ hz.1, mul_one, min_eq_left hst]
    · simp only [Profile.inf_apply, Profile.smul_apply, band_apply, _root_.ite_eq_right hz, mul_zero]
      exact min_eq_right (show 0 ≤ q z from hq.nonneg z)
  · intro z
    simp [band_apply, he, indicator]
    grind

variable {p : Profile}


private theorem one (hp : p.Phase S.F) {a b : ℝ} (hab : a < b) (g : S.F.G)
    (hs : ∀ z, p z ≠ 0 → z.t ∈ Ico a b ∧ S.F.res z.g = g)
    (k : BandBound S a b (b-a) D) (d : 0 ≤ D) :
    ∃ C, S.Upper p C := by
  obtain ⟨M,hM⟩ := p.bounded
  obtain ⟨y,hy⟩ := S.F.surjective_res g
  let f (x : ℝ) := p ⟨x,y⟩
  let G := StairGrid.uniform hab
  let H := M • band S g a b hab
  have hH := (band_phase S g a b hab).smul (show 0 ≤ M from (abs_nonneg _).trans (hM 1))
  obtain ⟨C,hC⟩ := (hp.bv.raw hp.compact y).exists_variationBound
  have hsup (n) : Function.support f ⊆ (G n).span := by
    rw [StairGrid.span_uniform]
    exact fun _ h => (hs _ h).1
  choose q hq hu he using fun n => single S k d g (G n)
    (by simp [G]) (by simp [G]) f (fun x => hp.nonneg _) (hsup n) hC
  have focus (n) (z : TimeAxis) :
      q n z = 0 ∧ p z = 0 ∨
      ∃ r : ℝ, dist r z.t ≤ (b-a)/(n+1:ℝ) ∧ q n z = p ⟨r,z.g⟩ ∧ H z = M := by
    rw [he]
    split_ifs with hz
    · by_cases j : z.t ∈ (G n).span
      · obtain ⟨i,l,c⟩ := (G n).exists_cell j
        rw [(G n).step_eq _ l c]
        rw [StairGrid.span_uniform] at j
        refine .inr ⟨_,?_,hp.level (TimeType.ext rfl (hy.trans hz.symm)),?_⟩
        · rw [← StairGrid.mesh_uniform hab n i,dist_comm,Real.dist_eq,
            abs_of_nonneg (sub_nonneg.mpr c.1)]
          exact sub_le_sub_right c.2.le _
        · simp [H,band_apply,j,hz]
      · refine .inl ⟨(G n).step_eq_zero _ j,?_⟩
        rw [StairGrid.span_uniform] at j
        exact by_contra fun h => j (hs _ h).1
    · exact .inl ⟨rfl,by_contra fun h => hz (hs _ h).2⟩
  have ht : ∀ᵐ z, Tendsto (fun n => q n z) atTop (𝓝 (p z)) := by
    filter_upwards [hp.bv.ae_continuousAt] with z hz
    have h := (p.continuousAt_iff_slice z).mp hz
    intro X hX
    obtain ⟨r,hr,g⟩ := Metric.eventually_nhds_iff.mp (h.eventually hX)
    rw [mem_map]
    filter_upwards [(StairGrid.tendsto_mesh_uniform a b).eventually (gt_mem_nhds hr)] with n hn
    change q n z ∈ X
    rcases focus n z with ⟨e,d⟩ | ⟨_,i,e,_⟩
    · rw [e,← d]; exact mem_of_mem_nhds hX
    · rw [e]; exact g (i.trans_lt hn)
  have hi n z : |q n z| ≤ H z := by
    rcases focus n z with ⟨e,_⟩ | ⟨_,_,e,l⟩
    · rw [e,abs_zero]; exact hH.nonneg z
    · rw [e,l]; exact hM _
  refine ⟨_, S.upper_closed (l := atTop) hp.nonneg (Eventually.of_forall fun n => (hq n).nonneg) ?_ ?_
    tendsto_const_nhds (Eventually.of_forall hu).frequently⟩
  · rw [← Profile.mu_zero]
    refine tendsto_integral_of_dominated_convergence _
      (fun _ => (Profile.measurable _).aestronglyMeasurable) (H.integrable.add p.integrable.abs)
      (fun n => Eventually.of_forall fun z => ?_) ?_
    · rw [Profile.abs_apply,Profile.sub_apply,Real.norm_eq_abs,abs_abs]
      exact (abs_sub _ _).trans (add_le_add_left (hi n z) _)
    · filter_upwards [ht] with z hz
      simpa using (hz.sub_const (p z)).abs
  · refine tendsto_integral_of_dominated_convergence _
      (fun n => (q n).integrable_R.aestronglyMeasurable) H.integrable_R
      (fun n => Eventually.of_forall fun z => ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos z.R_pos]
      exact mul_le_mul_of_nonneg_left (hi n z) z.R_pos.le
    · filter_upwards [ht] with z hz
      exact hz.const_mul z.R

private def Paid (p : Profile) (s : Set TimeAxis) :=
  ∃ q : Profile, q.Phase S.F ∧ (∃ C, S.Upper q C) ∧ (q : TimeAxis → ℝ) = s.indicator p

private lemma paid_union {ι : Type*} (s : ι → Set TimeAxis)
    (hd : Pairwise (Function.onFun Disjoint s)) (h : ∀ i, S.Paid p (s i)) [Finite ι] :
    S.Paid p (⋃ i, s i) := by
  let := Fintype.ofFinite ι
  suffices ∀ t : Finset ι, S.Paid p (⋃ i ∈ t, s i) by simpa using this Finset.univ
  intro t
  induction t using Finset.induction with
  | empty =>
    refine ⟨0,.zero,⟨_,S.upper_zero⟩,?_⟩
    ext z
    simp
  | @insert i t hn ih =>
    obtain ⟨q,hq,⟨_,a⟩,e⟩ := h i
    obtain ⟨r,hr,⟨_,b⟩,f⟩ := ih
    have d : Disjoint (s i) (⋃ j ∈ t, s j) :=
      disjoint_iUnion_right.mpr fun j => disjoint_iUnion_right.mpr fun hj =>
        hd (fun he => hn (he.symm ▸ hj))
    simp only [Finset.set_biUnion_insert]
    refine ⟨_, hq.sup hr, ⟨_, a.sup b hq hr ?_⟩, ?_⟩
    · ext z
      rw [Profile.inf_apply, Profile.zero_apply]
      by_cases hz : z ∈ s i
      · rw [f,indicator_of_notMem (disjoint_left.mp d hz)]
        exact min_eq_right (hq.nonneg z)
      · rw [e,indicator_of_notMem hz]; exact min_eq_left (hr.nonneg z)
    · ext z
      rw [Profile.sup_apply]
      by_cases hz : z ∈ s i
      · rw [f,indicator_of_notMem (disjoint_left.mp d hz),
          max_eq_left (show 0 ≤ q z from hq.nonneg z),e,
          indicator_of_mem hz,indicator_of_mem (mem_union_left _ hz)]
      · rw [e,indicator_of_notMem hz,max_eq_right (show 0 ≤ r z from hr.nonneg z),f]
        simp [indicator,hz]

/-- Finiteness reduces to the uniform bound for a unit short interval in
one colour (cost=A(x,y) ≤ D, lengths ≤0.54, compact range). -/
public theorem tame_of_short
    (hshort : ∀ a b : ℝ, ∃ D ≥ 0, ∀ g x y (h : x < y), a ≤ x → y ≤ b → y-x ≤ 0.54 →
      S.Upper (TimeCell.profile ⟨S.F,g,x,y,h⟩) D) :
    S.Tame where
  upper {p} hp := by
    obtain ⟨L,hL⟩ := hp.compact
    have h : -|L| < |L| + 1 := by linarith [abs_nonneg L]
    obtain ⟨n,hn⟩ := ((StairGrid.tendsto_mesh_uniform (-|L|) (|L|+1)).eventually
      (ge_mem_nhds (by norm_num : (0:ℝ)<0.54))).exists
    let G := StairGrid.uniform h n
    let s (j : Fin G.n × S.F.G) : Set TimeAxis :=
      {z | z.t ∈ G.cell j.1 ∧ S.F.res z.g = j.2}
    have cov : Function.support (p : TimeAxis → ℝ) ⊆ ⋃ j, s j := by
      intro z hz
      obtain ⟨h1,h2⟩ := abs_le.mp ((hL z hz).trans (le_abs_self L))
      have m : z.t ∈ G.span := by
        rw [StairGrid.span_uniform]
        exact ⟨h1,h2.trans_lt (lt_add_one _)⟩
      obtain ⟨i,hi,g⟩ := G.exists_cell m
      exact mem_iUnion.mpr ⟨⟨⟨i,hi⟩,_⟩,g,rfl⟩
    suffices S.Paid p (⋃ j, s j) by
      obtain ⟨q,-,u,e⟩ := this
      have : q = p := by ext; rw [e,indicator_eq_self.mpr cov]
      rwa [← this]
    apply S.paid_union
    · intro i j ne
      refine disjoint_left.mpr fun z a b => ne (Prod.ext (Fin.ext ?_) (a.2.symm.trans b.2))
      by_contra g
      exact disjoint_left.mp (G.disjoint_cell i.1.2 j.1.2 g) a.1 b.1
    rintro ⟨⟨i,hi⟩,g⟩
    obtain ⟨M,hM⟩ := p.bounded
    have hi' := G.pt_lt (Nat.lt_succ_self i) hi
    let q := p ⊓ M • band S g _ _ hi'
    have hq : q.Phase S.F := hp.inf ((band_phase S g _ _ hi').smul
      ((abs_nonneg _).trans (hM 1)))
    have eq : (q : TimeAxis → ℝ) = (s (⟨i,hi⟩,g)).indicator p := by
      ext z
      unfold q
      rw [Profile.inf_apply,Profile.smul_apply,band_apply]
      split
      · rename_i hz
        rw [indicator_of_mem (show z ∈ s (⟨i,hi⟩,g) from hz),mul_one,
          min_eq_left ((le_abs_self _).trans (hM z))]
      · rename_i hz
        rw [indicator_of_notMem (show z ∉ s (⟨i,hi⟩,g) from hz),mul_zero]
        exact min_eq_right (hp.nonneg z)
    obtain ⟨_,d,k⟩ := hshort (G.pt i) (G.pt (i+1))
    refine ⟨q,hq,S.one hq hi' g ?_ ?_ d,eq⟩
    · intro z hz
      by_contra h
      exact hz (by rw [eq,indicator_of_notMem (show z ∉ s (⟨i,hi⟩,g) from h)])
    · intro _ _ _ _ l r b
      rw [StairGrid.mesh_uniform] at b
      exact k _ _ _ _ l r (b.trans hn)

end BSD.P2.Edges.Opp.Stage

end
end OAI.NumberTheory.BirchSwinnertonDyer
