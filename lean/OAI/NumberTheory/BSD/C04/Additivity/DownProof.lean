module
public import OAI.NumberTheory.BSD.C04.Additivity.Down
import OAI.NumberTheory.BSD.C04.Down.Measure
public import OAI.NumberTheory.BSD.C04.Additivity.RegularPages
import OAI.NumberTheory.BSD.C02.Tape.Price
import Mathlib.MeasureTheory.Order.UpperLower
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
namespace OAI.NumberTheory.BSD.C02.Hub

open C04 Filter Topology MeasureTheory HeckeWeil.AR Matrix

variable {s : Scale}

private abbrev Mask (X : Coord s) := ∀ n, Set (X n)

variable {X : Coord s}

private def ann (J : Tbl X X ℂ) (p : Mask X) : Ann X :=
  fun n x => ∀ i ∈ p n, (J n *ᵥ x) i = 0

open Classical in
@[implicit_reducible] private def pick (p : Mask X) : Coord s where
  ix n := p n
  bound := by
    apply Asymptotics.IsBigO.trans _ X.bound
    refine Asymptotics.isBigO_of_le _ (fun n => ?_)
    simp only [Real.norm_natCast, Nat.cast_le]
    exact Fintype.card_subtype_le _

private def part (J : Tbl X X ℂ) (p : Mask X) : Tbl (pick p) X ℂ :=
  fun n => (J n).submatrix Subtype.val id

private abbrev Inj (J : Tbl X X ℂ) := ∀ᶠ n in divF, Function.Injective (J n).mulVec

private theorem out_dim {J : Tbl X X ℂ} (hj : Inj J) (p : Mask X) :
    X.outDim (ann J p) = (pick p).mult := by
  have e : ann J p = fun n x => part J p n *ᵥ x = 0 := by
    ext n x
    exact ⟨fun h => funext (fun i => h i.val i.property),
      fun h i hi => congrFun h ⟨i,hi⟩⟩
  rw [e]
  refine tendsto_nhds_unique (X.tendsto_outDim_rank _) ((pick p).tendsto_mult.congr' ?_)
  filter_upwards [hj] with n hn
  have surj : Function.Surjective (part J p n).mulVecLin := by
    intro y
    have hs : Function.Surjective (J n).mulVecLin :=
      LinearMap.injective_iff_surjective.mp hn
    obtain ⟨x,hx⟩ := hs (Function.extend Subtype.val y 0)
    exact ⟨x, funext fun i => (congrFun hx i.val).trans
      (Subtype.val_injective.extend_apply _ _ _)⟩
  rw [Matrix.rank, LinearMap.range_eq_top.mpr surj]
  simp

private theorem tendsto_pick (p : Mask X) :
    Tendsto (fun n => ((p n).ncard : ℝ) / s.M n) divF (𝓝 (pick p).mult) := by
  refine (pick p).tendsto_mult.congr fun n => ?_
  rw [← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
  rfl

private theorem pick_add (p q : Mask X) (h : ∀ n, Disjoint (p n) (q n)) :
    (pick (p ⊔ q)).mult = (pick p).mult + (pick q).mult := by
  refine tendsto_nhds_unique (tendsto_pick _) ((tendsto_pick p |>.add (tendsto_pick q)).congr
    fun n => ?_)
  rw [Pi.sup_apply, show p n ⊔ q n = p n ∪ q n from rfl, Set.ncard_union_eq (h n), Nat.cast_add, add_div]

variable {C : ℝ} {K : NF} {H : Hub C s K} {w : ℝ} {B : Box} {c : Tint}
  {J : Tbl X X ℂ} {U V : (H.T X w).Cut}

private abbrev Sheet (B : Box) (c : Tint) (J : Tbl X X ℂ)
    (U : (H.T X w).Cut) (f : ℝ → Mask X) :=
  H.Represents B c U (fun v => ann J (f v))

variable {f g : ℝ → Mask X} [RepAPI]

private theorem Sheet.length (hj : Inj J) (r : Sheet B c J U f) :
    len U = (K.deg : ℝ) / c.F.deg * B.band.ell *
      ∫ v in Set.Ioo 0 B.h, (pick (f v)).mult := by
  simpa only [out_dim hj] using r.len_eq

private theorem Sheet.len_const (hj : Inj J) {p : Mask X}
    (r : Sheet B c J U (fun _ => p)) : len U = (pick p).mass K B c := by
  rw [r.length hj, setIntegral_const, Real.volume_real_Ioo_of_le B.pos.le]
  unfold Coord.mass Coord.vol Box.m
  rw [smul_eq_mul]
  ring

private theorem Sheet.join (r : Sheet B c J U f) (r' : Sheet B c J V g) :
    Sheet B c J (U ⊔ V) (f ⊔ g) :=
  (r.sup r').congr (fun _ _ => .of_forall fun _ _ =>
    ⟨fun h i hi => hi.elim (h.1 i) (h.2 i),
      fun h => ⟨fun i hi => h i (.inl hi), fun i hi => h i (.inr hi)⟩⟩)

omit [RepAPI] in
private theorem int_mult {h : ℝ} (hf : Antitone f) :
    IntegrableOn (fun v => (pick (f v)).mult) (Set.Ioo 0 h) := by
  refine IntegrableOn.mono_set
    (AntitoneOn.integrableOn_isCompact isCompact_Icc ?_) Set.Ioo_subset_Icc_self
  intro x _ y _ hxy
  exact le_of_tendsto_of_tendsto' (tendsto_pick _) (tendsto_pick _) fun n =>
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Set.ncard_le_ncard (hf hxy n))) (by positivity)

private theorem Sheet.add_length (hj : Inj J) (r : Sheet B c J U f) (r' : Sheet B c J V g)
    (hf : Antitone f) (hg : Antitone g) (hd : ∀ v n, Disjoint (f v n) (g v n)) :
    len (U ⊔ V) = len U + len V := by
  rw [(r.join r').length hj, r.length hj, r'.length hj, ← mul_add,
    ← integral_add (int_mult hf) (int_mult hg)]
  simp_rw [Pi.sup_apply, pick_add _ _ (hd _)]

variable [CellAPI]

private theorem slice (H : Hub C s K) {M : Tbl X X ℂ} {t : ℝ}
    (hw : B.m ≤ w) (hc : c.F ≤ K) (hj : Inj J)
    (hm : M.Price K t) (p : Mask X)
    (hp : ∀ᶠ n in divF, ∀ i ∈ p n, ∀ j, M n i j = J n i j) :
    ∃ U : (H.T X w).Cut, Sheet B c J U (fun _ => p) ∧
      H.cost U ≤ ↑(len U * B.band.avg * (w + t + B.tax C c.F) : ℝ) := by
  let Y := pick p
  let A : Tbl Y X ℂ := part M p
  have price : A.Price K (w + t - w) := by
    rw [add_sub_cancel_left]
    exact hm.submatrix (Z:=Y) (fun _ => Subtype.val) (fun _ => id)
  have hwt := hw.trans (le_add_of_nonneg_right hm.nonneg)
  let U := (H.act (w+t) w A).map (H.cell Y (w+t) B c)
  have rep : Sheet B c J U (fun _ => p) := by
    refine ((H.represents_cell Y hc hwt).map hw price).congr (fun _ _ => ?_)
    filter_upwards [hp] with n hn x
    have e (i : Y n) : (A n *ᵥ x) i = (J n *ᵥ x) i.val := by
      simp [A, part, mulVec, dotProduct, hn i.val i.property]
    exact ⟨fun h i hi => (e ⟨i,hi⟩).symm.trans (congrFun h _),
      fun h => funext fun i => (e i).trans (h _ i.property)⟩
  refine ⟨U, rep, ?_⟩
  rw [rep.len_const hj]
  exact (H.cost_map_le ..).trans (H.cost_cell Y hc hwt)

private abbrev Ages (B : Box) := Set.Ioo 0 B.h

private def pre (u : ℝ) (p : Mask X) (v : ℝ) : Mask X :=
  fun n => {i | v < u ∧ i ∈ p n}

private def sampled (f : ℝ → Mask X) (S : Finset (Ages B)) (v : ℝ) : Mask X :=
  fun n => {i | ∃ u ∈ S, v < (u : ℝ) ∧ i ∈ f u n}

private def extra (f : ℝ → Mask X) (x : Ages B) (S : Finset (Ages B)) : Mask X :=
  fun n => {i | i ∈ f x n ∧ ∀ u ∈ S, i ∉ f u n}

omit [CellAPI] [RepAPI] in
private theorem sampled_split (x : Ages B) (S : Finset (Ages B))
    (hx : ∀ u ∈ S, x < u) :
    sampled f (insert x S) = pre x (extra f x S) ⊔ sampled f S := by
  ext v n i
  simp only [sampled, pre, extra, Pi.sup_apply, Set.mem_ofPred_eq, Finset.exists_mem_insert]
  change _ ↔ (v < (x:ℝ) ∧ i ∈ f x n ∧ ∀ u ∈ S, i ∉ f u n) ∨ _
  refine or_congr_left' ?_
  intro h
  refine ⟨fun ⟨hv, hi⟩ => ⟨hv, hi, ?_⟩, fun ⟨a,b,_⟩ => ⟨a,b⟩⟩
  exact fun u hu he => h ⟨u, hu, hv.trans (hx u hu), he⟩

private structure Stable (B : Box) (c : Tint) (J : Tbl X X ℂ)
    (ok : (H.T X w).Cut → Prop) : Prop where
  bot : ok ⊥
  join {U V : _} {f g : _} : Sheet B c J U f → Sheet B c J V g →
    Antitone f → Antitone g → (∀ v n, Disjoint (f v n) (g v n)) →
    ok U → ok V → ok (U ⊔ V)
  closed : IsClosed {U | ok U}

variable {ok : (H.T X w).Cut → Prop}

omit [CellAPI] in
private theorem finite_sheets (hw : B.m ≤ w) (hc : c.F ≤ K) (st : Stable B c J ok)
    (make : ∀ u : Ages B, ∀ p ≤ f u, ∃ U, Sheet B c J U (pre u p) ∧ ok U)
    (S : Finset (Ages B)) :
    ∃ U, Sheet B c J U (sampled f S) ∧ ok U := by
  induction S using Finset.induction_on_min with
  | empty =>
    refine ⟨⊥, (H.represents_bot X hc hw).congr ?_, st.bot⟩
    simp [ann, sampled]
  | insert x S hx ih =>
    obtain ⟨V,r',c'⟩ := ih
    obtain ⟨U,r,cb⟩ := make x (extra f x S) (fun _ _ h => h.1)
    rw [sampled_split x S hx]
    refine ⟨_, r.join r', st.join r r' ?_ ?_ ?_ cb c'⟩
    · exact fun _ _ huv _ _ h => ⟨huv.trans_lt h.1, h.2⟩
    · rintro _ _ huv _ _ ⟨v,hv,h,hi⟩
      exact ⟨v,hv,huv.trans_lt h,hi⟩
    · intro v n; apply Set.disjoint_left.mpr
      rintro i hi ⟨u,hu,_,h⟩
      exact hi.2.2 u hu h

private abbrev cyl {B : Box} (u : Ages B) : Box := ⟨B.band, u.val, u.property.1⟩

omit [CellAPI] in
private theorem from_slices (hw : B.m ≤ w) (hc : c.F ≤ K) (st : Stable B c J ok)
    (hf : Antitone f)
    (make : ∀ u : Ages B, ∀ p ≤ f u, ∃ U, Sheet (cyl u) c J U (fun _ => p) ∧ ok U) :
    ∃ U, Sheet B c J U f ∧ ok U := by
  choose U hu _ using fun u => make u (f u) le_rfl
  refine ⟨⨆ u, U u, H.represents_strip hc hw ?_ hu, ?_⟩
  · exact fun _ _ _ _ huv => .of_forall fun _ _ h i hi => h i (hf huv _ hi)
  let V (S : Finset (Ages B)) := ⨆ u ∈ S, U u
  have tv : Tendsto V atTop (𝓝 (⨆ u, U u)) := by
    rw [iSup_eq_iSup_finset]
    exact tendsto_atTop_iSup (fun _ _ h => iSup_le fun u =>
      iSup_le fun hu => le_iSup₂_of_le u (h hu) le_rfl)
  refine st.closed.mem_of_tendsto tv (.of_forall (fun S => ?_))
  change ok (V S)
  have extend {u} {p} {Y : (H.T X w).Cut}
      (r : Sheet (cyl (B:=B) u) c J Y (fun _ => p)) : Sheet B c J Y (pre u p) :=
    (r.extend (B':=B) rfl u.property.2.le hw).congr (fun _ _ => .of_forall fun _ _ =>
      ⟨fun h i hi => h hi.1 i hi.2, fun h e i hi => h i ⟨e,hi⟩⟩)
  obtain ⟨X,r,hX⟩ := finite_sheets (f:=f) hw hc st (fun u p hp =>
    (make u p hp).imp fun _ h => ⟨extend h.1, h.2⟩) S
  have eq : X = V S :=
    r.eq ((H.represents_biSup hc hw S (fun u _ => extend (hu u))).congr
      fun _ _ => .of_forall fun _ _ =>
        ⟨fun h i ⟨u,hu,hi⟩ => h u hu i hi, fun h u hu i hi => h i ⟨u,hu,hi⟩⟩)
  exact eq ▸ hX

omit [CellAPI] in
private theorem stable_upper (hj : Inj J) (L : ℝ) :
    Stable B c J (fun U : (H.T X w).Cut => H.cost U ≤ ↑(len U * L : ℝ)) where
  bot := by simp [H.cost_bot]
  join r r' hf hg hd cb c' := by
    rw [r.add_length hj r' hf hg hd, add_mul, WithTop.coe_add]
    exact (H.cost_sup_le ..).trans (add_le_add cb c')
  closed := (H.cost_lsc _).isClosed_epigraph.preimage
    (continuous_id.prodMk (WithTop.continuous_coe.comp (continuous_len.mul_const L)))

variable {α : Type} [Fintype α] {a : α → ℝ} (l : Layout X a)

private def sample (D : LowerSet (Age α)) (u : ℝ) : Mask X :=
  fun n => {i | (u, l.y n i) ∈ D}

omit [Fintype α] in
private theorem from_rows (hw : B.m ≤ w) (hc : c.F ≤ K) (hj : Inj J)
    {u t : ℝ} (hu : 0 < u) (D : LowerSet (Age α))
    (hd : ∀ x ∈ D, x ∈ ageBox B.h a → x.1 ≤ u)
    (hm : ∃ M : Tbl X X ℂ, M.Price K t ∧
      ∀ v ∈ Set.Ioo 0 B.h, ∀ᶠ n in divF, ∀ i, (v, l.y n i) ∈ D → ∀ j, M n i j = J n i j) :
    ∃ U : (H.T X w).Cut, Sheet B c J U (sample l D) ∧
      H.cost U ≤ ↑(len U * (B.band.avg *
        (w + t + Box.tax ⟨B.band, u, hu⟩ (max C 0) c.F)) : ℝ) := by
  obtain ⟨M,hM,he⟩ := hm
  refine from_slices hw hc (stable_upper hj _) (fun _ _ hv _ _ => D.lower ⟨hv,le_rfl⟩) ?_
  intro v p hp
  have hv : (cyl v).m ≤ w := (Box.m_mono (B:=cyl v) (C:=B) ⟨le_rfl, v.property.2.le⟩).trans hw
  rcases le_or_gt (v:ℝ) u with vu | vu
  · obtain ⟨V,r,hV⟩ := slice H hv hc hj hM p
      ((he v v.property).mono fun n hn i hi => hn i (hp n hi))
    refine ⟨V,r,hV.trans (WithTop.coe_le_coe.mpr ?_)⟩
    rw [← mul_assoc]
    have hn := add_nonneg c.F.R_nonneg B.band.log_pos.le
    exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (le_max_left C 0) hn) v.property.1.le |>.trans
            (mul_le_mul_of_nonneg_right vu (mul_nonneg (le_max_right C 0) hn))))
      (mul_nonneg (len_nonneg _) B.band.avg_pos.le)
  · refine ⟨⊥, (H.represents_bot X hc hv).congr ?_, by simp [H.cost_bot]⟩
    exact fun _ _ => .of_forall fun n _ => ⟨fun _ i hi => False.elim (vu.not_ge
      (hd _ (hp n hi) (mem_ageBox.mpr ⟨v.property,l.y_mem _ _⟩))), fun _ => trivial⟩

/-! ### Midpoint counting -/

section Mid

omit [CellAPI] [RepAPI]

private def bin (a : ℝ) {d : ℕ} (j : Fin d) :=
  Set.Ioo (a * j.val / d) (a * (j.val + 1) / d)

private theorem bin_disj {a : ℝ} (ha : 0 < a) {d} {j k : Fin d} (e : j ≠ k) :
    Disjoint (bin a j) (bin a k) := by
  have step : ∀ {j k : Fin d}, j < k → Disjoint (bin a j) (bin a k) := by
    intro j k h
    have le : (j.val : ℝ)+1 ≤ k.val := by exact_mod_cast h
    apply Set.disjoint_left.mpr
    intro x hx hx'
    exact (hx'.1.trans hx.2).not_ge (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left le ha.le) (by positivity))
  exact (lt_or_gt_of_ne e).elim step fun h => (step h).symm

private theorem bin_vol {a : ℝ} (ha : 0 < a) {d} (j : Fin d) :
    ((axisMeasure a) (bin a j)).toReal = (d : ℝ)⁻¹ := by
  have le : (j.val : ℝ)+1 ≤ d := by exact_mod_cast j.isLt
  have hd : (0 : ℝ) < d := by linarith
  have sub : bin a j ⊆ Set.Ioo 0 a :=
    Set.Ioo_subset_Ioo (by positivity)
      ((div_le_iff₀ hd).mpr (mul_le_mul_of_nonneg_left le ha.le))
  unfold bin at sub ⊢
  rw [axisMeasure, Measure.smul_apply, Measure.restrict_apply measurableSet_Ioo,
    Set.inter_eq_self_of_subset_left sub, smul_eq_mul, Real.volume_Ioo]
  rw [← sub_div, ← mul_sub, add_sub_cancel_left, mul_one,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity),
    ← mul_div_assoc, inv_mul_cancel₀ ha.ne', one_div]

private abbrev law (a : α → ℝ) := Measure.pi fun i => axisMeasure (a i)

private def maskY (S : Set (α → ℝ)) : Mask X :=
  fun n => (l.y n) ⁻¹' S

private theorem count (S : Set (α → ℝ)) (n : ℕ+) (hd : ∀ i, 0 < l.d n i)
    {ε : ℝ} (he : 0 < ε) (mesh : ∀ i, a i / l.d n i < ε) :
    ((maskY l S n).ncard : ℝ) ≤
      Fintype.card (X n) * (law a).real (Metric.thickening ε S) := by
  classical
  let G := (i : α) → Fin (l.d n i)
  let pos (z : G) (i : α) := a i * ((z i).val + 1/2) / l.d n i
  let A : Set G := pos ⁻¹' S
  let cell (z : A) := Set.univ.pi fun i => bin (a i) (z.val i)
  have dis : Pairwise (Function.onFun Disjoint cell) := by
    intro z z' e
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (show z.val ≠ z'.val from fun h => e (Subtype.ext h))
    apply Set.disjoint_left.mpr
    intro x hx hx'
    exact Set.disjoint_left.mp (bin_disj (l.pos i) hi) (hx i trivial) (hx' i trivial)
  have meas z : MeasurableSet (cell z) := .univ_pi fun _ => measurableSet_Ioo
  have vol z : (law a).real (cell z) = (Fintype.card G : ℝ)⁻¹ := by
    simp only [measureReal_def, law, cell, Measure.pi_pi, ENNReal.toReal_prod, G,
      Fintype.card_pi, Fintype.card_fin, Nat.cast_prod, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun i _ => bin_vol (l.pos i) _
  have sub : (⋃ z, cell z) ⊆ Metric.thickening ε S := by
    refine Set.iUnion_subset fun z x hx => Metric.mem_thickening_iff.mpr
      ⟨pos z, z.property, (dist_pi_lt_iff he).mpr (fun i => ?_)⟩
    rw [Real.dist_eq, abs_lt]
    obtain ⟨lo,hi⟩ := hx i trivial
    unfold pos
    constructor
    · linear_combination lo + mesh i / 2 + he / 2
    · linear_combination hi + mesh i / 2 + he / 2
  have eq : maskY l S n = (l.idx n).symm '' (Set.univ ×ˢ A) := by
    rw [Equiv.image_eq_preimage_symm]
    ext x; exact (and_iff_right trivial).symm
  have : Nonempty G := ⟨fun i => ⟨0,hd i⟩⟩
  calc _ = Fintype.card (X n) * (law a).real (⋃ z, cell z) := by
           rw [eq, Set.ncard_image_of_injective _ (l.idx n).symm.injective, Set.ncard_prod,
             Set.ncard_univ, ← Nat.card_coe_set_eq,
             measureReal_iUnion_fintype dis meas, Fintype.card_congr (l.idx n)]
           simp only [vol, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
             Nat.card_eq_fintype_card, Fintype.card_prod, Nat.cast_mul]
           field_simp
           rfl
       _ ≤ _ := mul_le_mul_of_nonneg_left (measureReal_mono sub) (by positivity)

private theorem count_lim (S : Set (α → ℝ)) (hs : law a (frontier S) = 0) :
    (pick (maskY l S)).mult = X.mult * (law a).real S := by
  have dt i : Tendsto (fun n => (l.d n i : ℝ)) divF atTop := by
    refine ((l.tendsto i).pos_mul_atTop (l.pos i) tendsto_real).congr fun n => ?_
    exact div_mul_cancel₀ _ (by positivity)
  have hd : ∀ᶠ n in divF, ∀ i, 0 < l.d n i := eventually_all.mpr fun i =>
    ((dt i).eventually (eventually_gt_atTop _)).mono fun _ h => Nat.cast_pos.mp h
  have upper (S : Set (α → ℝ)) (h : law a (frontier S) = 0) :
      (pick (maskY l S)).mult ≤ X.mult * (law a).real S := by
    have t := tendsto_measure_thickening (μ := law a) (s := S) ⟨1, by norm_num, measure_ne_top _ _⟩
    rw [measure_closure_of_null_frontier h] at t
    refine ge_of_tendsto (((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp t).const_mul X.mult) ?_
    filter_upwards [self_mem_nhdsWithin] with ε (he : 0 < ε)
    refine le_of_tendsto_of_tendsto (tendsto_pick _) (X.tendsto_mult.mul_const _) ?_
    have hm : ∀ᶠ n in divF, ∀ i, a i / l.d n i < ε := eventually_all.mpr fun i =>
      (tendsto_const_nhds.div_atTop (dt i)).eventually (gt_mem_nhds he)
    filter_upwards [hd, hm] with n hn hmesh
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (count l S n hn he hmesh) (by positivity)
  refine le_antisymm (upper S hs) ?_
  have := fun i => axisMeasure_prob (l.pos i)
  have hc := upper Sᶜ (by rwa [frontier_compl])
  rw [measureReal_compl₀ (nullMeasurableSet_of_null_frontier hs), probReal_univ] at hc
  have he : (pick (maskY l S)).mult + (pick (maskY l Sᶜ)).mult = X.mult := by
    rw [← pick_add (maskY l S) (maskY l Sᶜ) (fun n => disjoint_compl_right)]
    refine tendsto_nhds_unique (tendsto_pick _) (X.tendsto_mult.congr fun n => ?_)
    rw [Pi.sup_apply, show maskY l S n ⊔ maskY l Sᶜ n = Set.univ from sup_compl_eq_top,
      Set.ncard_univ, Nat.card_eq_fintype_card]
  linarith only [hc,he]

private theorem integral_sample (D : LowerSet (Age α)) {h : ℝ} (hh : 0 < h) :
    (∫ u in Set.Ioo 0 h, (pick (sample l D u)).mult) =
      X.mult * h * (ageMeasure h a).real D := by
  let f := (D : Set (Age α)).indicator fun _ => (1 : ℝ)
  have hm := age_lower_nullMeasurableSet (h:=h) (a:=a) D
  have step (u) : (pick (sample l D u)).mult = X.mult * ∫ y, f (u,y) ∂(law a) := by
    let S := (Prod.mk u ⁻¹' D.carrier)
    have hl : IsLowerSet S := fun _ _ e => D.lower ⟨le_rfl,e⟩
    have hs := pi_axisMeasure_absolutelyContinuous a hl.null_frontier
    have e : (fun y => f (u,y)) = S.indicator (fun _ => 1) := rfl
    rw [e, integral_indicator₀ (nullMeasurableSet_of_null_frontier hs), setIntegral_const,
      smul_eq_mul, mul_one]
    exact count_lim l S hs
  have vol : (ageMeasure h a).real D = ∫ z, f z ∂(ageMeasure h a) := by
    unfold f
    rw [integral_indicator₀ hm, setIntegral_const, smul_eq_mul, mul_one]
  have hi : Integrable f ((axisMeasure h).prod (law a)) :=
    (integrable_const _).indicator₀ hm
  simp_rw [step]
  rw [integral_const_mul, vol, ageMeasure, integral_prod f hi, axisMeasure,
    integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (by positivity)]
  field_simp

end Mid

/-! ### Conclusion -/

private theorem down_spec (H : Hub C s K) (hw : B.m ≤ w) (hc : c.F ≤ K) (hj : Inj J)
    (hp : ∃ t, J.Price K t) :
    ∀ D, Sheet B c J ((H.down l w B c J).cut D) (sample l D) := by
  obtain ⟨t,ht⟩ := hp
  choose cut rep _ using fun D =>
    from_rows l (H:=H) hw hc hj B.pos D (fun _ _ h => h.1.2.le)
      ⟨J, ht, fun _ _ => .of_forall fun _ _ _ _ => rfl⟩
  have sup (D E) : cut (D ⊔ E) = cut D ⊔ cut E :=
    (rep _).eq ((rep D).join (rep E))
  have length (D) : len (cut D) = X.mass K B c * (ageMeasure B.h a).real D := by
    rw [(rep D).length hj, integral_sample l D B.pos]
    unfold Coord.mass Coord.vol Box.m
    ring
  have mono : Monotone cut := fun D E h =>
    sup_eq_right.mp (by rw [← sup, sup_eq_right.mpr h])
  have inf (D E) : cut (D ⊓ E) = cut D ⊓ cut E := by
    apply eq_of_len_eq (le_inf (mono inf_le_left) (mono inf_le_right))
    apply add_right_cancel (b := len (cut D ⊔ cut E))
    rw [len_val, ← sup, length, length, length, length, ← mul_add, ← mul_add]
    congr 1
    rw [add_comm]
    exact measureReal_union_add_inter₀ (age_lower_nullMeasurableSet E)
  have := ageMeasure_prob B.pos l.pos
  let D : DownRep B.h a (H.T X w).Cut := ⟨cut, sup, inf, by simp [length]⟩
  exact Classical.epsilon_spec (p := fun D => ∀ t, Sheet B c J (D.cut t) (sample l t)) ⟨D,rep⟩

public theorem downProof : DownAPI where
  down_repr H _ _ _ _ l _ _ _ _ hw hc hj hp := down_spec l H hw hc hj hp
  cost_down H _ _ _ _ l _ _ _ _ hw hc hj hp hC _ _ hu D hd hm := by
    obtain ⟨U,r,h⟩ := from_rows l (H:=H) hw hc hj hu D hd hm
    rw [max_eq_left hC, r.eq (down_spec l H hw hc hj hp D)] at h
    exact h

/-! ### Regularized costs, identity table -/

variable (k : ℕ)

omit [CellAPI] [RepAPI] in
public theorem ident_inj (X : Coord s) :
    ∀ᶠ n in divF, Function.Injective (Tbl.ident X ℂ n).mulVec := by
  classical
  exact .of_forall fun n _ _ h => by simpa [Tbl.ident_apply] using h

omit [CellAPI] in
private theorem Sheet.modular (hw : B.m ≤ w)
    (r : Sheet B c (Tbl.ident X ℂ) U f) (r' : Sheet B c (Tbl.ident X ℂ) V g)
    (hf : Antitone f) (hg : Antitone g) :
    H.reg k (U ⊓ V) + H.reg k (U ⊔ V) = H.reg k U + H.reg k V := by
  classical
  let P n i := ∀ v, i ∈ g v n → i ∈ f v n
  have dich n i (h : ¬ P n i) (v) (hi : i ∈ f v n) : i ∈ g v n := by
    unfold P at h
    push Not at h
    obtain ⟨u,hy,hn⟩ := h
    exact hg (le_of_not_ge fun e => hn (hf e n hi)) n hy
  let A : Tbl X X ℂ := fun n => diagonal fun i => if P n i then 1 else 0
  have ha : A.Price K (w-w) := by
    rw [sub_self]
    refine Tbl.price_of_zero_one _ (.of_forall fun n i j => ?_)
    simp only [A,diagonal_apply]; split_ifs <;> simp
  have hb := ((Tbl.price_ident K X).mono (sub_self w).ge).sub ha
  refine H.reg_modular k _ _ _ (((r.join r').map hw ha).le r ?_) ?_
  · intro v _
    refine .of_forall fun n x hx i hi => ?_
    rw [Tbl.ident_apply, one_mulVec]
    unfold A
    rw [mulVec_diagonal]
    split
    · rename_i h
      simpa only [one_mul, Tbl.ident_apply, one_mulVec] using hx i (hi.elim id (h v))
    · rw [zero_mul]
  · have e := H.act_add w w hb.intg ha.intg
    rw [sub_add_cancel, H.act_ident, ← sub_eq_iff_eq_add] at e
    change ((H.T X w).id - H.act w w A).map (U ⊔ V) ≤ V
    rw [e]
    refine ((r.join r').map hw hb).le r' (fun v _ => .of_forall fun n x hx i hi => ?_)
    rw [Pi.sub_apply, Tbl.ident_apply, one_mulVec, sub_mulVec, one_mulVec, Pi.sub_apply]
    unfold A
    rw [mulVec_diagonal]
    split
    · rw [one_mul, sub_self]
    · rename_i h
      rw [zero_mul, sub_zero]
      simpa only [Tbl.ident_apply, one_mulVec] using hx i (hi.elim (dich n i h v) id)

public theorem reg_coord_modular (H : Hub C s K) (k : ℕ) (l : Layout X a)
    (hw : B.m ≤ w) (hc : c.F ≤ K) (D E : LowerSet (Age α)) :
    let r := H.down l w B c (Tbl.ident X ℂ)
    H.reg k (r.cut (D ⊔ E)) + H.reg k (r.cut (D ⊓ E)) =
      H.reg k (r.cut D) + H.reg k (r.cut E) := by
  dsimp only
  rw [DownRep.cut_sup, DownRep.cut_inf, add_comm]
  have h := down_spec l H hw hc (ident_inj X) ⟨_,Tbl.price_ident ..⟩
  exact Sheet.modular k hw (h D) (h E)
    (fun _ _ hu _ _ => D.lower ⟨hu, le_rfl⟩) (fun _ _ hu _ _ => E.lower ⟨hu, le_rfl⟩)

omit [CellAPI] in
private theorem stable_lower (hw : B.m ≤ w) (L : ℝ) :
    Stable B c (Tbl.ident X ℂ) (fun U : (H.T X w).Cut => len U * L ≤ H.reg k U) where
  bot := by simp [H.reg_bot]
  join {U V _ _} r r' hf hg hd b b' := by
    have e := r.add_length (ident_inj X) r' hf hg hd
    have eq := r.modular k hw r' hf hg
    have t := len_val U V
    rw [← e, add_eq_right, len_eq_zero] at t
    rw [t, H.reg_bot, zero_add] at eq
    rw [e, add_mul, eq]
    exact add_le_add b b'
  closed := isClosed_le (continuous_len.mul_const L) ((H.basic _).reg_lip k).continuous

private theorem lower_slice (hw : B.m ≤ w) (hc : c.F ≤ K) (L : ℝ)
    (h : ∀ (Y : Coord s), Y.mass K B c * L ≤ H.reg k (H.cell Y w B c))
    (p : Mask X) :
    ∃ U : (H.T X w).Cut, Sheet B c (Tbl.ident X ℂ) U (fun _ => p) ∧
      len U * L ≤ H.reg k U := by
  classical
  obtain ⟨U,r,-⟩ := slice H hw hc (ident_inj X) (Tbl.price_ident ..) p
    (.of_forall fun _ _ _ _ => rfl)
  let A : Tbl X (pick p) ℂ :=
    (Tbl.ident X ℂ).submatrix (fun _ => id) (fun _ => Subtype.val)
  have ha : A.Price K (w-w) := by
    rw [sub_self]
    exact (Tbl.price_ident K X).submatrix _ _
  have eq : (H.act w w A).map U = H.cell (pick p) w B c := by
    refine (H.represents_cell (pick p) hc hw).eq
      ((r.map hw ha).congr (fun _ _ => .of_forall fun n x => ?_)) |>.symm
    constructor
    · intro hx
      ext i
      specialize hx i.val i.property
      rw [Tbl.ident_apply, one_mulVec] at hx
      rw [mulVec, dotProduct, Finset.sum_eq_single i] at hx
      · simpa [A, Tbl.submatrix_apply, Tbl.ident_apply, one_apply] using hx
      · intro j _ hj
        simp [A, Tbl.submatrix_apply, Tbl.ident_apply, one_apply,
          show i.val ≠ j.val from mt Subtype.ext (Ne.symm hj)]
      · simp
    · rintro rfl i _
      simp
  refine ⟨U,r,?_⟩
  rw [r.len_const (ident_inj X)]
  refine (h _).trans ?_
  rw [← eq]
  apply Pages.reg_map_le

public theorem reg_coord_lower (H : Hub C s K) (k : ℕ) (l : Layout X a)
    (hw : B.m ≤ w) (hc : c.F ≤ K) (L : ℝ)
    (h : ∀ Y : Coord s, ∀ B' : Box, B'.band = B.band → B'.h ≤ B.h →
      Y.mass K B' c * L ≤ H.reg k (H.cell Y w B' c))
    (D : LowerSet (Age α)) :
    let U := (H.down l w B c (Tbl.ident X ℂ)).cut D
    len U * L ≤ H.reg k U := by
  have r := down_spec l H hw hc (ident_inj X) ⟨_,Tbl.price_ident ..⟩ D
  have hm : Antitone (sample l D) := fun _ _ hu _ _ => D.lower ⟨hu, le_rfl⟩
  obtain ⟨U,b,d⟩ := from_slices (H:=H) hw hc (stable_lower k hw L) hm
    (fun v p _ => lower_slice k
      ((Box.m_mono (B:=cyl v) (C:=B) ⟨le_rfl, v.property.2.le⟩).trans hw)
      hc L (fun Y => h Y _ rfl v.property.2.le) p)
  dsimp only
  rwa [r.eq b]

end OAI.NumberTheory.BSD.C02.Hub
