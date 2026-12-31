module

public import OAI.NumberTheory.Langlands.BlochKato.TP.AlarmProof.Ringing
import OAI.Topology.Langlands.LatticeFiniteLimit
import OAI.NumberTheory.Langlands.Sb.BoxPlusPull

/-!
# Detection by readings

At one Lie quotient, the rectangular tests for a compact continuous interaction
are generated in rank topology by reading pairs.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.AlarmProof

open CategoryTheory.Langlands Topology.Langlands
open _root_.Filter ArithmeticIntersections FundamentalCurve
open scoped Ac NNReal _root_.Topology

section Algebra

private structure Even {A B : Type*} [Lattice A] [Lattice B]
    [TopologicalSpace A] [TopologicalSpace B] (f : A → B) : Prop where
  mono : Monotone f
  meet (x y) : f (x ⊓ y) = f x ⊓ f y
  cont : Continuous f

private lemma even {A B : Type*} [Lattice A] [Lattice B] [Ranked A] [Ranked B]
    [MetricSpace A] [MetricSpace B] [RankMetric A] [RankMetric B]
    {f : A → B} (h : ∀ x y, f (x ⊔ y) = f x ⊔ f y)
    (a b : ℝ) (k : ∀ x, rk (f x) = a + b * rk x) : Even f := by
  have m : Monotone f := fun x y l ↦ by rw [← sup_eq_right, ← h, sup_eq_right.mpr l]
  have i x y : f (x ⊓ y) = f x ⊓ f y := by
    apply eq_of_le_of_rk_ge (le_inf (m inf_le_left) (m inf_le_right))
    apply le_of_eq
    apply add_left_cancel (a := rk (f x ⊔ f y))
    rw [Ranked.rk_sup_add_rk_inf, ← h]
    simp only [k]
    linear_combination -b * Ranked.rk_sup_add_rk_inf x y
  refine ⟨m, i, LipschitzWith.continuous (K := Real.toNNReal b)
    (LipschitzWith.of_dist_le_mul fun x y ↦ ?_)⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal b) dist_nonneg)
  simp only [RankMetric.dist_eq_rdist, rdist_eq, ← h, ← i, k]
  exact le_of_eq (by ring)

variable {C : Ac} [Abel C] [Tensor C] [Measured C] [TensorMeasured C] {X Y : C}

private lemma cost (U : Sb X) (V : Sb Y) :
    rk (U.boxPlus V) = len C X * len C Y - (len C X - rk U) * (len C Y - rk V) := by
  rw [U.boxPlus_eq_ker]
  simp only [Sb.rk_eq]
  rw [eq_sub_iff_add_eq, ← (len C).sb_add_quot U, ← (len C).sb_add_quot V,
    add_sub_cancel_left, add_sub_cancel_left,
    (len C).sb_add_quot, (len C).sb_add_quot, ← len_tObj, ← len_tObj,
    ← (len C).rk_epic (U.proj_epic.tensor V.proj_epic), (len C).ker_add_rk]

private lemma evenL (V : Sb Y) : Even (fun U : Sb X ↦ U.boxPlus V) := by
  apply even _ (len C X * rk V) (len C Y - rk V)
  · intro U; rw [cost]; ring
  · intro U W
    simp only [Sb.boxPlus, (tRight_exact Y).sub_sup]
    exact (sup_sup_sup_comm _ _ _ _ |>.trans (by rw [sup_idem])).symm

private lemma evenR (U : Sb X) : Even (fun V : Sb Y ↦ U.boxPlus V) := by
  apply even _ (len C Y * rk U) (len C X - rk U)
  · intro V; rw [cost]; ring
  · intro V W
    simp only [Sb.boxPlus, (tLeft_exact X).sub_sup]
    exact (sup_sup_sup_comm _ _ _ _ |>.trans (by rw [sup_idem])).symm

end Algebra

open Function TimeGroup
section Layers
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

private def Layer (a g : Profile G) :=
  ∃ t s : ℝ, 0 < t ∧ t < s ∧ ∀ x ∈ support g, g x * scale x ≤ t ∧ s ≤ a x * scale x

/-- Sup- and limit-closed induction on tilted strict layers. -/
private lemma layer (a : Profile G) (P : Profile G → Prop) (hc : IsClosed {g | P g})
    (hs : ∀ g h, P g → P h → P (g ⊔ h)) (hp : ∀ g, Layer a g → P g) : P a := by
  let I := {z : ℚ × ℚ // 0 < (z.1 : ℝ) ∧ (z.1 : ℝ) < z.2}
  have ex (i : I) :
      ∃ g ≤ a, P g ∧ ∀ x, ↑i.val.2 ≤ a x * scale x → (i.val.1 : ℝ) = g x * scale x := by
    let t : ℝ := i.val.1
    let s : ℝ := i.val.2
    have ht : 0 < t := i.property.1
    have hts : t < s := i.property.2
    let U := {x | s ≤ a x * scale x}
    have hU : MeasurableSet U := measurableSet_le measurable_const
      (a.measurable.mul continuous_scale.measurable)
    have sub : U ⊆ support a := by
      intro x hx hx'
      exact (ht.trans hts).not_ge ((show s ≤ a x * scale x from hx).trans (by rw [hx', zero_mul]))
    have compact := a.hasCompactSupport.of_isClosed_subset isClosed_closure (closure_mono sub)
    let g := (Profile.strip hU compact ⟨t, ht.le⟩).weight (-1)
    have eq x : g x * scale x = U.indicator (fun _ ↦ t) x := by
      rw [show g x = Real.exp (-1 * x.1.toAdd) * U.indicator (fun _ ↦ t) x from rfl,
        neg_one_mul, Real.exp_neg, scale, mul_right_comm,
        inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul]
    have vals x (hx : x ∈ support g) : g x * scale x ≤ t ∧ s ≤ a x * scale x := by
      by_cases h : x ∈ U
      · exact ⟨by rw [eq, Set.indicator_of_mem h], h⟩
      · exact (mul_ne_zero hx (scale_pos x).ne'
          ((eq x).trans (Set.indicator_of_notMem h _))).elim
    refine ⟨g, fun x ↦ ?_, hp g ⟨t, s, ht, hts, vals⟩,
      fun x hx ↦ ((eq x).trans (Set.indicator_of_mem (show x ∈ U from hx) _)).symm⟩
    by_cases h : g x = 0
    · rw [h]; exact a.nonneg x
    exact le_of_mul_le_mul_right ((vals x h).1.trans (hts.le.trans (vals x h).2)) (scale_pos x)
  choose g h k val using ex
  have bound (u : Finset I) : u.sup g ≤ a := Finset.sup_le fun i _ ↦ h i
  refine hc.mem_of_tendsto (Profile.tendsto_of_dominated (l := atTop) a
    (MeasureTheory.ae_of_all _ fun x ↦ ?_) (Eventually.of_forall bound))
    (Eventually.of_forall fun u ↦ show P (u.sup g) from ?_)
  swap
  · classical
    induction u using Finset.induction_on with
    | empty => exact hp 0 ⟨1, 2, by norm_num, by norm_num, by simp⟩
    | @insert i u _ ih => rw [Finset.sup_insert]; exact hs _ _ (k i) ih
  · refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun _ hc ↦ Eventually.of_forall fun u ↦
      (bound u x).trans_lt hc⟩
    rcases lt_or_ge b 0 with hneg|hpos
    · exact Eventually.of_forall fun u ↦ hneg.trans_le ((u.sup g).nonneg x)
    obtain ⟨t, h1, ht⟩ := exists_rat_btwn (mul_lt_mul_of_pos_right hb (scale_pos x))
    obtain ⟨s, hs, h2⟩ := exists_rat_btwn ht
    let i : I := ⟨(t, s), (mul_nonneg hpos (scale_pos x).le).trans_lt h1, hs⟩
    filter_upwards [eventually_finset_mem_atTop i] with u hi
    have cmp : g i ≤ u.sup g := Finset.le_sup hi
    exact ((mul_lt_mul_iff_left₀ (scale_pos x)).mp (h1.trans_eq (val i x h2.le))).trans_le (cmp x)

end Layers

section Sound
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K] {q : LieQuotient K} {F : Profile K}

/-- A continuous anchor bounded and saturated in tilted height on the layer. -/
private lemma beacon {g : Profile q.G} {U} (hU : IsOpen U) (h : tsupport g ⊆ U)
    {c : ℝ} (hc : 0 < c) (α : ℝ≥0) (hα : ∀ x ∈ support g, g x * scale x ≤ α * c) :
    ∃ (A : Anchor K) (_ : 0 ≤ A) (hA : 0 ≤ α • A),
      OnLevel q (α • A).toFun ∧
      g ≤ drop q (Anchor.profile hA) ∧
      ∀ x, 0 < A x → TimeGroup.map q.proj x ∈ U ∧ A x * scale x ≤ c := by
  obtain ⟨f, one, zero, k, b⟩ := exists_continuous_one_zero_of_isCompact g.hasCompactSupport
    hU.isClosed_compl (Set.disjoint_left.mpr fun _ hx hy ↦ hy (h hx))
  let m (x : TimeGroup q.G) := f x * (c / scale x)
  have mp : Continuous m := f.continuous.mul
    (continuous_const.div continuous_scale fun x ↦ (scale_pos x).ne')
  let P : Profile q.G := ⟨m, .of_continuous mp k.mul_right, fun x ↦
    mul_nonneg (b x).1 (div_nonneg hc.le (scale_pos x).le)⟩
  let A : Anchor K := Anchor.ofProfile (P.pull q.proj)
    (by rw [jordan_pull]; exact .of_forall fun x ↦ mp.continuousAt)
    (pull_onLevel P).cylindrical
  have ha : 0 ≤ A := fun _ ↦ P.nonneg _
  refine ⟨A, ha, fun x ↦ mul_nonneg α.coe_nonneg (ha x), pull_onLevel (α • P), ?_, ?_⟩
  · change g ≤ drop q ((α • P).pull q.proj)
    rw [drop_pull]
    intro x
    by_cases hx : g x = 0
    · rw [hx]; exact Profile.nonneg ..
    have hv : f x = 1 := one (subset_tsupport _ hx)
    change _ ≤ (α : ℝ) * (f x * _)
    rw [hv, one_mul, ← mul_div_assoc]
    exact (le_div_iff₀ (scale_pos x)).mpr (hα x hx)
  · intro x hx
    let y := TimeGroup.map q.proj x
    change 0 < f y * (c / scale y) at hx
    constructor
    · by_contra h
      rw [show f y = 0 from zero h, zero_mul] at hx
      exact hx.false
    · change f y * (c / scale y) * scale y ≤ c
      rw [mul_assoc, div_mul_cancel₀ _ (scale_pos y).ne']
      exact mul_le_of_le_one_left hc.le (b y).2

omit [TopologicalSpace K] [GalCompact K] [MeasurableSpace K] [BorelSpace K] in
private lemma tilt (a : ℝ) (x y : TimeGroup K) :
    (a / scale (x * y⁻¹)) * scale x = a * scale y := by
  rw [scale_mul, scale_inv]
  field_simp [(scale_pos x).ne', (scale_pos y).ne']

private lemma dual (F : Profile K) (x y : TimeGroup K) :
    F.dual (y * x⁻¹) * scale y = F (x * y⁻¹) * scale x := by
  rw [Profile.dual_apply, mul_inv_rev, inv_inv, tilt]

private lemma anchor_smul (a : Anchor K) (α : ℝ≥0) :
    α • Pole.anchor a = Pole.anchor (α • a) :=
  (Pole.anchor.map_smul (α : ℝ) _).symm

private lemma bongs [SecondCountableTopology K] (hf : GentleAt q F) {a b g h : Profile q.G}
    (hab : (drop q F).Rect a b) (hg : Layer a g) (hh : Layer b h) :
    ∃ (A B : Anchor K) (ha : 0 ≤ A) (hb : 0 ≤ B),
      (Reads F (Pole.anchor A) (Pole.anchor B) ∧
        Pole.Valid q (Pole.anchor A) ∧ Pole.Valid q (Pole.anchor B)) ∧
      g ≤ drop q (Anchor.profile ha) ∧ h ≤ drop q (Anchor.profile hb) := by
  obtain ⟨s, S, hs, hS, as⟩ := hg
  obtain ⟨t, T, ht, hT, bt⟩ := hh
  obtain ⟨c, hc, top⟩ := exists_between (add_lt_add hS hT)
  have pos := (add_pos hs ht).trans hc
  let v (p : TimeGroup q.G × TimeGroup q.G) :=
    drop q F (p.1 * p.2⁻¹) * scale p.1
  have cv : Continuous v :=
    ((hf.onLevel.continuous_drop.mpr hf.continuous).comp
      (continuous_fst.mul continuous_snd.inv)).mul (continuous_scale.comp continuous_fst)
  have high : tsupport g ×ˢ tsupport h ⊆ {p | S + T ≤ v p} := by
    rw [tsupport, tsupport, ← closure_prod_eq]
    apply closure_minimal _ (isClosed_le continuous_const cv)
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    have l := (as x hx).2
    have r := (bt y hy).2
    apply (add_le_add l r).trans
    rw [← tilt (b y) x y, ← add_mul]
    exact mul_le_mul_of_nonneg_right (hab
      (pos_of_mul_pos_left (hs.trans (hS.trans_le l)) (scale_pos x).le)
      (pos_of_mul_pos_left (ht.trans (hT.trans_le r)) (scale_pos y).le)) (scale_pos x).le
  obtain ⟨U, V, o, p, i, j, k⟩ := generalized_tube_lemma g.hasCompactSupport h.hasCompactSupport
    (isOpen_lt (f := fun _ ↦ c) continuous_const cv)
    (fun _ hp ↦ top.trans_le (high hp))
  let α : ℝ≥0 := ⟨s / c, div_nonneg hs.le pos.le⟩
  let β : ℝ≥0 := ⟨t / c, div_nonneg ht.le pos.le⟩
  obtain ⟨A, ha, hA, u, l, m⟩ := beacon o i pos α (fun x hx ↦ (as x hx).1.trans_eq
    (div_mul_cancel₀ _ pos.ne').symm)
  obtain ⟨B, hb, hB, w, r, n⟩ := beacon p j pos β (fun y hy ↦ (bt y hy).1.trans_eq
    (div_mul_cancel₀ _ pos.ne').symm)
  refine ⟨_, _, hA, hB, ⟨?_, (Pole.valid_anchor _).mpr ⟨u, hA⟩,
    (Pole.valid_anchor _).mpr ⟨w, hB⟩⟩, l, r⟩
  exact ⟨_, _, α, β, Tests.pairTest ⟨ha, hb, by
    intro x y hx hy
    obtain ⟨ix, l⟩ := m x hx
    obtain ⟨iy, r⟩ := n y hy
    have bot : c ≤ F (x * y⁻¹) * scale x := by
      rw [← hf.onLevel.drop_apply, map_mul, map_inv]
      exact le_of_lt (@k (TimeGroup.map q.proj x, TimeGroup.map q.proj y) ⟨ix, iy⟩)
    exact ⟨le_of_mul_le_mul_right (l.trans bot) (scale_pos x),
      le_of_mul_le_mul_right ((r.trans bot).trans_eq (dual F x y).symm) (scale_pos y)⟩⟩,
    by change s / c + t / c < 1; rwa [← add_div, div_lt_one pos],
    (anchor_smul ..).symm, (anchor_smul ..).symm⟩

private lemma rect {p r} (h : Reads F p r) :
    ∃ (A B : Anchor K) (ha : 0 ≤ A) (hb : 0 ≤ B),
      p = Pole.anchor A ∧ r = Pole.anchor B ∧
      F.Rect (Anchor.profile ha) (Anchor.profile hb) := by
  obtain ⟨_, _, α, β, ⟨A, B, h, rfl, rfl⟩, lt, rfl, rfl⟩ := h
  refine ⟨α • A, β • B, fun x ↦ mul_nonneg α.coe_nonneg (h.left x),
    fun x ↦ mul_nonneg β.coe_nonneg (h.right x), anchor_smul .., anchor_smul .., ?_⟩
  intro x y hx hy
  obtain ⟨l, r⟩ := h.bound x y
    (pos_of_mul_pos_right hx α.coe_nonneg)
    (pos_of_mul_pos_right hy β.coe_nonneg)
  apply le_of_mul_le_mul_right _ (scale_pos x)
  rw [add_mul, tilt]
  change α * A x * _ + β * B y * _ ≤ _
  rw [mul_assoc, mul_assoc (β : ℝ)]
  have a := mul_le_mul_of_nonneg_right l (scale_pos x).le
  have b := (mul_le_mul_of_nonneg_right r (scale_pos y).le).trans_eq (dual F x y)
  apply (add_le_add (mul_le_mul_of_nonneg_left a α.coe_nonneg)
    (mul_le_mul_of_nonneg_left b β.coe_nonneg)).trans
  rw [← add_mul]
  exact mul_le_of_le_one_left (mul_nonneg (F.nonneg _) (scale_pos _).le) lt.le

end Sound

attribute [local instance] MasterAPI.ambient
attribute [local instance] RankMetric.orderClosedTopology RankMetric.infConvergenceClass
variable {B : Base} [B.Valid] {T : Tower B} [T.Valid] [PriorAPI] [SecondCountableTopology T.K]
  {q : LieQuotient T.K} (X Y : Deck q) (hx : 0 ≤ X.w) (hy : 0 ≤ Y.w)

include hx hy in
private lemma tone {a b : Anchor T.K} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ear X Y (Pole.anchor a, Pole.anchor b) =
      Sb.boxPlus (X.ker (Anchor.profile ha)) (Y.ker (Anchor.profile hb)) := by
  simp only [ear, Deck.box, X.prior_zero hx, Y.prior_zero hy, X.prior_anchor hx ha,
    Y.prior_anchor hy hb, Sb.tensor_top, Sb.top_tensor, Sb.boxPlus]

include hx in
private lemma stretch {L : Type} [Lattice L] [TopologicalSpace L] [OrderClosedTopology L]
    {f : Sb X.space → L} (h : Even f) (r : L) (a : Profile q.G)
    (hp : ∀ g, Layer a g → r ≤ f (X.k.ker X.w g)) : r ≤ f (X.k.ker X.w a) := by
  refine layer a (fun g ↦ r ≤ f (X.k.ker X.w g))
    (isClosed_le continuous_const (h.cont.comp (X.good.toRankLaws.continuous_ker hx))) ?_ hp
  intro g j u v
  rw [X.good.ker_sup hx, h.meet]
  exact le_inf u v

include hx hy in
private lemma hear {F} (hf : GentleAt q F) :
    (⨅ p : {p // tuned q F p}, ear X Y p.val) = X.J Y F := by
  apply le_antisymm
  · apply (X.le_J Y).mpr
    intro a b hab
    apply stretch X hx (evenL _) _ a
    intro g hg
    apply stretch Y hy (evenR _) _ b
    intro h hh
    obtain ⟨A, B, ha, hb, t, left, right⟩ := bongs hf hab hg hh
    apply iInf_le_of_le (⟨(_, _), t⟩ : {p // tuned q F p})
    apply le_trans (tone X Y hx hy ha hb).le
    exact ((evenL _).mono (X.good.toRankLaws.ker_antitone hx left)).trans
      ((evenR _).mono (Y.good.toRankLaws.ker_antitone hy right))
  · apply le_iInf
    rintro ⟨⟨p, r⟩, read, v, w⟩
    obtain ⟨A, B, ha, hb, rfl, rfl, hab⟩ := rect (p := p) (r := r) read
    apply le_trans _ (tone X Y hx hy ha hb).ge
    exact X.le_ker_box Y hf.onLevel
      ((Pole.valid_anchor _).mp v).1 ((Pole.valid_anchor _).mp w).1 hab

public lemma hearing : Hearing T := by
  classical
  intro q X Y hx hy F hf
  rw [← hear X Y hx hy hf]
  refine ⟨fun p hp ↦ iInf_le_of_le (⟨p, hp⟩ : {p // tuned q F p}) le_rfl, ?_⟩
  intro ε he
  obtain ⟨s, hs⟩ := ((tendsto_finset_inf (fun p : {p // tuned q F p} ↦
    ear X Y p.val)).eventually (Metric.ball_mem_nhds _ he)).exists
  refine ⟨s.image Subtype.val, fun p hp ↦ ?_, ?_⟩
  · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hp
    exact p.property
  · rw [Finset.inf_image]
    apply le_trans (gap_le_rdist ..)
    rw [← RankMetric.dist_eq_rdist]
    exact (Metric.mem_ball.mp hs).le

end OAI.NumberTheory.Langlands.BlochKato.TP.AlarmProof
