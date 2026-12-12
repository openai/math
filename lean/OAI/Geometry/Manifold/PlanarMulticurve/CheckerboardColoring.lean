import OAI.Geometry.Manifold.PlanarMulticurve.DisjointAnnuli

/-!
Crossing a component reverses a locally constant coloring of the complement of a planar multicurve.
-/

namespace OAI.Geometry.Manifold.PlanarMulticurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Set Function Filter
open Skein.FramedFamily PlanarIsotopy ExoticSphere.Pages.PlanarCurves Skein.FramedCurve
open scoped _root_.Topology

variable {n m : ℕ} {γ η U : Set ℂ} {x y : ℂ} {f g : ℂ → ZMod 2}

structure ParityFunction (γ U : Set ℂ) (f : ℂ → ZMod 2) : Prop where
  off : ∀ x ∈ U, x ∉ γ → ∀ᶠ y in 𝓝 x, f y = f x
  both : ∀ x ∈ U, x ∈ γ → ∀ z, ∃ᶠ y in 𝓝 x, y ∉ γ ∧ f y = z

lemma bit_alt (a b : ZMod 2) : a = b ∨ a = 1 + b := by
  fin_cases a <;> fin_cases b
  · left; rfl
  · right; rfl
  · right; rfl
  · left; rfl

lemma bit_ne (a : ZMod 2) : 1+a ≠ a := by fin_cases a <;> decide

lemma Multicurve.insideParity_local (p : Multicurve n γ) (h : x ∉ γ) :
    ∀ᶠ y in 𝓝 x, insideParity γ y = insideParity γ x := by
  have t : ∀ᶠ y in 𝓝 x, ∀ c ∈ components γ, y ∈ innerRegion c ↔ x ∈ innerRegion c := by
    rw [eventually_all_finite p.finite_components]
    intro c hc
    by_cases i : x ∈ closedRegion c
    · have l : x ∈ innerRegion c := ⟨i, fun z => h (component_sub hc z)⟩
      filter_upwards [(p.smoothJordanCurve hc).open_innerRegion.mem_nhds l] with y
        hy using iff_of_true hy l
    · filter_upwards [(p.smoothJordanCurve hc).open_outerRegion.mem_nhds i] with y hy using
        iff_of_false (fun z => hy z.1) (fun z => i z.1)
  filter_upwards [t] with y e
  unfold insideParity
  classical
  apply finsum_mem_congr rfl
  intro c hc; exact if_congr (e c hc) rfl rfl

lemma Multicurve.insideParity_far (p : Multicurve n γ) :
    ∀ᶠ y in cocompact ℂ, insideParity γ y = 0 := by
  have t : ∀ᶠ y in cocompact ℂ, ∀ c ∈ components γ, y ∉ innerRegion c := by
    rw [eventually_all_finite p.finite_components]
    intro c hc
    filter_upwards [(p.smoothJordanCurve hc).compact_closedRegion.compl_mem_cocompact]
      with y hy using fun z => hy z.1
  filter_upwards [t] with y e
  unfold insideParity
  rw [finsum_mem_eq_finite_toFinset_sum _ p.finite_components]
  exact Finset.sum_eq_zero fun c hc => ite_eq_right (e c (p.finite_components.mem_toFinset.mp hc))

lemma Multicurve.parityFunction (p : Multicurve n γ) : ParityFunction γ univ (insideParity γ) := by
  refine ⟨fun _ _ => p.insideParity_local, ?_⟩
  intro x _ hx z
  obtain ⟨c, hc, xc⟩ := component_exists hx
  have near : ∀ᶠ y in 𝓝 x, y ∉ γ \ c :=
    (p.erase hc).closed.isOpen_compl.mem_nhds (fun g => g.2 xc)
  have eq (y) : insideParity γ y = insideParity c y + insideParity (γ \ c) y := by
    simpa only [union_sdiff_cancel (component_sub hc)] using
      (p.component_multicurve hc).insideParity_union (p.erase hc) disjoint_sdiff_right y
  have event := near.and ((p.erase hc).insideParity_local near.self_of_nhds)
  have HH := p.smoothJordanCurve hc
  rcases bit_alt z (insideParity (γ \ c) x) with e|e
  · have f := mem_closure_iff_frequently.mp (HH.subset_closure_outerRegion xc)
    refine (f.and_eventually event).mono ?_
    rintro y ⟨dy, n, q⟩
    refine ⟨fun hy => n ⟨hy, HH.avoids dy⟩, ?_⟩
    rw [eq, q, e, insideParity_single HH.connected, ite_eq_right (fun z => dy z.1), zero_add]
  · have f : ∃ᶠ y in 𝓝 x, y ∈ innerRegion c :=
      mem_closure_iff_frequently.mp (by rw [HH.closure_innerRegion]; exact HH.subset_closedRegion xc)
    refine (f.and_eventually event).mono ?_
    rintro y ⟨ly, n, q⟩
    refine ⟨fun hy => n ⟨hy, ly.2⟩, ?_⟩
    rw [eq, q, e, insideParity_single HH.connected, ite_eq_left ly]

lemma ParityFunction.mono {V} (h : ParityFunction γ U f) (s : V ⊆ U) :
    ParityFunction γ V f :=
  ⟨fun _ x => h.off _ (s x), fun _ x => h.both _ (s x)⟩

lemma ParityFunction.const (h : ParityFunction γ U f) {L : Set ℂ}
    (c : IsPreconnected L) (s : L ⊆ U \ γ) (hx : x ∈ L) (hy : y ∈ L) :
    f x = f y :=
  germ_const c (fun _ z =>
    (h.off _ (s z).1 (s z).2).filter_mono nhdsWithin_le_nhds) hx hy

lemma ParityFunction.toggle (h : ParityFunction γ U f) {L R : Set ℂ}
    (l : IsPreconnected L) (r : IsPreconnected R)
    (sl : L ⊆ U \ γ) (sr : R ⊆ U \ γ)
    {p : ℂ} (pu : p ∈ U) (pg : p ∈ γ)
    (near : ∀ᶠ q in 𝓝 p, q ∉ γ → q ∈ L ∪ R)
    (hx : x ∈ L) (hy : y ∈ R) :
    f y = 1 + f x := by
  obtain ⟨q, ⟨qg, e⟩, k⟩ := ((h.both _ pu pg (1+f x)).and_eventually near).exists
  rcases k qg with m|m
  · exact (bit_ne _ (e.symm.trans (h.const l sl m hx))).elim
  · exact (h.const r sr hy m).trans e

open Classical in

lemma ParityFunction.chart (h : ParityFunction γ U f)
    {A : Type*} [TopologicalSpace A] [LocallyConnectedSpace A]
    {p : A × ℝ} {F : A × ℝ → ℂ}
    (ct : ∀ᶠ q in 𝓝 p, ContinuousAt F q)
    (op : map F (𝓝 p) = 𝓝 (F p))
    (u : U ∈ 𝓝 (F p))
    (wall : ∀ᶠ q in 𝓝 p, F q ∈ γ ↔ q.2 = p.2) :
    ∃ z : ZMod 2, ∀ᶠ q in 𝓝 p, q.2 ≠ p.2 →
      f (F q) = if q.2 < p.2 then z else 1+z := by
  have ev : ∀ᶠ q in 𝓝 p, F q ∈ U := by rwa [←op] at u
  obtain ⟨S, s, T, t, b⟩ := mem_nhds_prod_iff.mp ((ct.and ev).and wall)
  obtain ⟨V, ⟨o, pv, c⟩, v⟩ := (LocallyConnectedSpace.open_connected_basis _).mem_iff.mp s
  obtain ⟨a, d, ⟨l, r⟩, w⟩ := mem_nhds_iff_exists_Ioo_subset.mp t
  let L := V ×ˢ Ioo a p.2
  let R := V ×ˢ Ioo p.2 d
  have sl : L ⊆ S ×ˢ T := fun _ i =>
    ⟨v i.1, w ⟨i.2.1, i.2.2.trans r⟩⟩
  have sr : R ⊆ S ×ˢ T := fun _ i =>
    ⟨v i.1, w ⟨l.trans i.2.1, i.2.2⟩⟩
  have cl : IsPreconnected (F '' L) :=
    (c.isPreconnected.prod isPreconnected_Ioo).image _ fun _ i =>
      (b (sl i)).1.1.continuousWithinAt
  have cr : IsPreconnected (F '' R) :=
    (c.isPreconnected.prod isPreconnected_Ioo).image _ fun _ i =>
      (b (sr i)).1.1.continuousWithinAt
  have ul : F '' L ⊆ U \ γ := by
    rintro _ ⟨q, i, rfl⟩
    exact ⟨(b (sl i)).1.2, mt (b (sl i)).2.mp i.2.2.ne⟩
  have ur : F '' R ⊆ U \ γ := by
    rintro _ ⟨q, i, rfl⟩
    exact ⟨(b (sr i)).1.2, mt (b (sr i)).2.mp i.2.1.ne'⟩
  have near : V ×ˢ Ioo a d ∈ 𝓝 p :=
    prod_mem_nhds (o.mem_nhds pv) (Ioo_mem_nhds l r)
  have m : ∀ᶠ y in 𝓝 (F p), y ∉ γ → y ∈ F '' L ∪ F '' R := by
    rw [←op, eventually_map]
    filter_upwards [near, wall] with q i e
    intro g
    rcases lt_or_gt_of_ne (mt e.mpr g) with h|h
    · exact .inl ⟨q, ⟨i.1, i.2.1, h⟩, rfl⟩
    · exact .inr ⟨q, ⟨i.1, h, i.2.2⟩, rfl⟩
  obtain ⟨x, hx⟩ : (F '' L).Nonempty := (c.nonempty.prod (nonempty_Ioo.mpr l)).image _
  refine ⟨f x, ?_⟩
  filter_upwards [near] with q i
  intro ne
  split
  · exact h.const cl ul ⟨q, ⟨i.1, i.2.1,‹_›⟩, rfl⟩ hx
  · exact h.toggle cl cr ul ur ev.self_of_nhds (wall.self_of_nhds.mpr rfl)
      m hx ⟨q, ⟨i.1, lt_of_le_of_ne (le_of_not_gt ‹_›) ne.symm, i.2.2⟩, rfl⟩

lemma Multicurve.wall_chart (p : Multicurve n γ) (hx : x ∈ γ) :
    ∃ F : ℝ × ℝ → ℂ, ∃ q, Skein.FramedFamily.LocalDiffeoAt (R.prod R) ComplexPlane F q ∧ F q = x ∧
      (∀ᶠ t in 𝓝 q, F t ∈ γ ↔ t.2 = q.2) := by
  obtain ⟨c, hc, xc⟩ := component_exists hx
  obtain ⟨B, e, -, -⟩ :=
    smoothJordanCurve_annularChart (p.smoothJordanCurve hc) ((component_sub hc).trans p.sub)
      univ_mem
  obtain ⟨θ, eq⟩ := (e.symm ▸ xc : x ∈ B.levelCircle 0)
  obtain ⟨r, rfl⟩ := Circle.exp_surjective θ
  let F : ℝ × ℝ → ℂ := fun t => B (Circle.exp t.1, t.2)
  have he : Skein.FramedFamily.LocalDiffeoAt (R.prod R) ComplexPlane F (r, 0) :=
    (B.localDiffeoAt _).comp (((Orientation.positive_circ.prod (Orientation.PreservesOrientation.identity Orientation.realOrientation)).pointwise _).regular)
  refine ⟨F, _, he, eq, ?_⟩
  have eq' : F (r, 0) = x := eq
  have g := p.germ hc xc
  rw [←e, ←eq'] at g
  filter_upwards [he.continuous.eventually g] with t ht
  exact (iff_of_eq ht).trans B.levelCircle_iff

lemma Multicurve.parityFunction_diff_local (p : Multicurve n γ)
    (h : ParityFunction γ U f) (k : ParityFunction γ U g)
    (u : U ∈ 𝓝 x) :
    ∃ z, ∀ᶠ y in 𝓝 x, y ∉ γ → f y - g y = z := by
  by_cases hx : x ∈ γ
  · obtain ⟨F, q, he, rfl, w⟩ := p.wall_chart hx
    have ct : ∀ᶠ t in 𝓝 q, ContinuousAt F t :=
      he.near.mono fun _ l => l.continuous
    obtain ⟨a, ha⟩ := h.chart ct he.map u w
    obtain ⟨b, hb⟩ := k.chart ct he.map u w
    refine ⟨a-b, he.lift ?_⟩
    filter_upwards [ha, hb, w] with t A B W
    intro i
    rw [A (mt W.mpr i), B (mt W.mpr i)]
    split
    · rfl
    · abel
  · have ux := mem_of_mem_nhds u
    refine ⟨f x - g x, ?_⟩
    filter_upwards [h.off x ux hx, k.off x ux hx] with y l r
    intro _; rw [l, r]

lemma Multicurve.off_frequently (p : Multicurve n γ) (x) :
    ∃ᶠ y in 𝓝 x, y ∉ γ := by
  by_cases hx : x ∈ γ
  · exact (p.parityFunction.both x trivial hx 0).mono fun _ h => h.1
  · exact fun e => e.self_of_nhds hx

lemma Multicurve.parityFunction_diff (p : Multicurve n γ)
    (h : ParityFunction γ U f) (k : ParityFunction γ U g)
    (o : IsOpen U) (c : IsPreconnected U)
    (hx : x ∈ U \ γ) (hy : y ∈ U \ γ) :
    f x - g x = f y - g y := by
  classical
  have aux (z) : ∃ a, z ∈ U → ∀ᶠ t in 𝓝 z, t ∉ γ → f t - g t = a := by
    by_cases hz : z ∈ U
    · obtain ⟨a, w⟩ := p.parityFunction_diff_local h k (o.mem_nhds hz)
      exact ⟨a, fun _ => w⟩
    · exact ⟨0, fun i => (hz i).elim⟩
  choose v w using aux
  have loc (z) (hz : z ∈ U) : ∀ᶠ t in 𝓝[U] z, v t = v z := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [(w z hz).eventually_nhds] with t e
    intro ht
    obtain ⟨_, i, l, r⟩ := ((p.off_frequently t).and_eventually
      ((w t ht).and e)).exists
    exact (l i).symm.trans (r i)
  rw [(w x hx.1).self_of_nhds hx.2, (w y hy.1).self_of_nhds hy.2]
  exact germ_const c loc hx.1 hy.1

lemma Multicurve.parityFunction_unique (p : Multicurve n γ)
    (h : ParityFunction γ U f) (o : IsOpen U) (c : IsPreconnected U)
    (base : ∃ᶠ z in cocompact ℂ, z ∈ U ∧ f z = 0)
    (hx : x ∈ U \ γ) :
    insideParity γ x = f x := by
  have off : ∀ᶠ z in cocompact ℂ, z ∉ γ := p.compact.compl_mem_cocompact
  obtain ⟨y, ⟨yu, e⟩, i, d⟩ := (base.and_eventually (off.and p.insideParity_far)).exists
  have w := p.parityFunction_diff (p.parityFunction.mono (subset_univ U)) h o c hx ⟨yu, i⟩
  rwa [d, e, sub_self, sub_eq_zero] at w

lemma Multicurve.parityFunction_global (p : Multicurve n γ)
    (h : ParityFunction γ univ f) (base : ∀ᶠ z in cocompact ℂ, f z = 0)
    (hx : x ∉ γ) :
    insideParity γ x = f x :=
  p.parityFunction_unique h isOpen_univ isPreconnected_univ
    ((base.mono fun _ e => ⟨trivial, e⟩).frequently) ⟨trivial, hx⟩

/-- Black region together with its boundary. -/
def oddRegion (γ : Set ℂ) := γ ∪ {x | insideParity γ x ≠ 0}

lemma Multicurve.oddRegion_compact (p : Multicurve n γ) : IsCompact (oddRegion γ) := by
  have c : IsClosed (oddRegion γ) := by
    rw [←isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    have i : x ∉ γ := fun g => hx (.inl g)
    filter_upwards [p.closed.isOpen_compl.mem_nhds i, p.insideParity_local i]
      with y g e
    rintro (l|r)
    · exact g l
    · exact hx (.inr (fun z => r (e.trans z)))
  have u : (oddRegion γ)ᶜ ∈ cocompact ℂ := by
    filter_upwards [p.compact.compl_mem_cocompact, p.insideParity_far] with y g e
    rintro (l|r)
    · exact g l
    · exact r e
  obtain ⟨K, k, s⟩ := mem_cocompact.mp u
  exact k.of_isClosed_subset c (compl_subset_compl.mp s)

lemma Multicurve.oddRegion_puncturedPlane (p : Multicurve n γ) :
    oddRegion γ ⊆ puncturedPlane n ↔ EvenAtPunctures n (label n γ) := by
  rw [p.evenAtPunctures_iff]
  constructor
  · intro s x hx
    exact by_contra fun g => s (.inr g) hx
  · intro h; exact union_subset p.sub fun x g i => g (h x i)

/-- Invariance under any chart containing the entire colored region. Colors agree off the walls. -/
lemma Multicurve.oddRegion_image (p : Multicurve n γ) (o : IsOpen U) (s : oddRegion γ ⊆ U)
    {F : ℂ → ℂ} (h : ∀ x ∈ U, Skein.FramedFamily.LocalDiffeoAt ComplexPlane ComplexPlane F x)
      (i : InjOn F U) :
    (∀ x ∈ U \ γ, insideParity (F '' γ) (F x) = insideParity γ x) ∧
      oddRegion (F '' γ) = F '' oddRegion γ := by
  classical
  let G := F '' γ
  let L := F '' oddRegion γ
  have gs : γ ⊆ U := subset_union_left.trans s
  have gl : G ⊆ L := image_mono subset_union_left
  have cp : IsCompact L := p.oddRegion_compact.image_of_continuousOn
    (fun x hx => (h x (s hx)).continuous.continuousWithinAt)
  have pl : Multicurve 0 G := p.image o h i gs (by simp [puncturedPlane, punctures])
  let col y := if y ∈ F '' U then insideParity γ (invFunOn F U y) else 0
  have eq (x) (xu : x ∈ U) : col (F x) = insideParity γ x := by
    unfold col; rw [ite_eq_left (mem_image_of_mem _ xu), i.leftInvOn_invFunOn xu]
  have far (y) (hy : y ∉ L) : col y = 0 := by
    by_cases t : y ∈ F '' U
    · obtain ⟨x, xu, rfl⟩ := t
      rw [eq _ xu]
      exact by_contra fun g => hy ⟨x, .inr g, rfl⟩
    exact ite_eq_right t
  have off {x} (xu : x ∈ U) (xg : x ∉ γ) : F x ∉ G := by
    rintro ⟨_, z, e⟩
    exact xg ((i (gs z) xu e) ▸ z)
  have checker : ParityFunction G univ col := by
    constructor
    · intro y _ ng
      by_cases l : y ∈ L
      · obtain ⟨x, f, rfl⟩ := l
        have xu := s f
        apply (h _ xu).lift
        filter_upwards [p.insideParity_local (fun g => ng (mem_image_of_mem F g)),
          o.mem_nhds xu] with t e tu
        rw [eq _ tu, eq _ xu, e]
      · filter_upwards [cp.isClosed.isOpen_compl.mem_nhds l] with t lt
        rw [far _ lt, far _ l]
    · rintro _ _ ⟨x, g, rfl⟩ z
      rw [←(h _ (gs g)).map, frequently_map]
      exact ((p.parityFunction.both _ trivial g z).and_eventually
        (show ∀ᶠ t in 𝓝 x, t ∈ U from o.mem_nhds (gs g))).mono
        fun _ ⟨⟨ng, e⟩, tu⟩ => ⟨off tu ng, (eq _ tu).trans e⟩
  have col_far : ∀ᶠ y in cocompact ℂ, col y = 0 := by
    filter_upwards [cp.compl_mem_cocompact] with y hy using far y hy
  have match' (x) (hx : x ∈ U \ γ) : insideParity G (F x) = insideParity γ x :=
    (pl.parityFunction_global checker col_far (off hx.1 hx.2)).trans (eq _ hx.1)
  refine ⟨match',Subset.antisymm ?_ ?_⟩
  · rintro y (g|b)
    · exact gl g
    · by_contra l
      exact b ((pl.parityFunction_global checker col_far (fun g => l (gl g))).trans (far y l))
  · rintro _ ⟨x, hx, rfl⟩
    by_cases g : x ∈ γ
    · exact .inl (mem_image_of_mem F g)
    · exact .inr (fun e => (hx.resolve_left g)
        ((match' x ⟨s hx,g⟩).symm.trans e))

namespace PageMap

variable {F : ℂ → ℂ} (H : PageMap n m F)
include H

lemma evenAtPunctures (p : Multicurve n γ) (h : EvenAtPunctures n (label n γ)) :
    EvenAtPunctures m (label m (F '' γ)) := by
  have s := p.oddRegion_puncturedPlane.mpr h
  rw [←(H.multicurve p).oddRegion_puncturedPlane,
    (p.oddRegion_image (open_puncturedPlane n) s H.localDiffeoAt H.inj).2]
  exact (image_mono s).trans H.maps.image_subset

end PageMap

/-- Global preferred positive belt on the twice-ended page, core the ∞ leg. -/
def whole : AnnularChart 1 :=
  AnnularChart.build (collarMap (none : Option (Fin 1))) (Ioi 0)
    (fun _ h => positiveAt_collarMap _ h)
    (fun _ h _ g => collarMap_inj _ h.2 g.2)
    (by
      rintro ⟨θ, d⟩ ⟨-, p⟩
      rw [puncturedPlane_iff]
      intro i
      rw [show i = 0 from Subsingleton.elim _ _, collarMap_none]
      have : 0 < d := p
      simp [this.ne'])
    ⟨Real.exp, Orientation.positive_real Real.contDiff_exp (fun _ => by simp [Real.exp_pos]),
      Real.exp_strictMono⟩
    Real.exp_pos

lemma whole_apply (θ : Circle) (r : ℝ) :
    whole (θ, r) = collarMap (none : Option (Fin 1)) (θ, Real.exp r) := rfl

lemma whole_core :
    whole.levelCircle 0 = endCircle (none : Option (Fin 1)) 1 := by
  simp only [AnnularChart.levelCircle, whole_apply, Real.exp_zero, endCircle]

lemma whole_curveClass :
    whole.curveClass = boundaryClass (none : Option (Fin 1)) := congrArg (isotopyClass 1) whole_core

lemma whole_essentialClass : EssentialClass 1 whole.curveClass :=
  whole_curveClass ▸ peripheral_essentialClass ⟨le_rfl, by decide⟩ _

lemma whole_preferred : whole.Preferred := by
  have t : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  rw [AnnularChart.Preferred, AnnularChart.PointsOutward, whole_core, whole_curveClass,
      innerRegion_none _ leg_one, whole_apply,
      depth_collarMap _ (by exact ⟨Real.exp_pos _, t.le.trans (by norm_num)⟩)]
  simp [t.not_gt]

lemma whole_range : range whole = puncturedPlane 1 := by
  apply Subset.antisymm whole.range_sub
  intro x hx
  have nz : x ≠ 0 := by simpa using (puncturedPlane_iff 1).mp hx 0
  let d := 32 / ‖x‖
  have p : 0 < d := div_pos (by norm_num) (norm_pos_iff.mpr nz)
  have l : x ∈ endCircle (none : Option (Fin 1)) d := by
    rw [endCircle_none _ p, Metric.mem_sphere, dist_zero_right]
    unfold d
    field_simp
  obtain ⟨θ, e⟩ := l
  exact ⟨(θ, d.log), by rwa [whole_apply, Real.exp_log p]⟩

end

end OAI.Geometry.Manifold.PlanarMulticurve

/-! `BoundaryClassification` of curves on a small page. -/

namespace OAI.Geometry.Manifold.PlanarMulticurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Set Function Filter
open Skein.FramedFamily PlanarIsotopy ExoticSphere.Pages.PlanarCurves Skein.FramedCurve
open scoped _root_.Topology

open Classical in

def initialClassParity (n : ℕ) (b : ClassMultiplicity) (k : CurveClass) : ZMod 2 :=
  if NonperipheralClass n k then b k + b (boundaryClass (none : Option (Fin n))) else 0

class BoundaryClassification : Prop where
  perimeter {n : ℕ} (brief : OneToThree n) {k : CurveClass} (t : EssentialClass n k)
      (i : Option (Fin n)) : enclosedPunctures n k = enclosedPunctures n (boundaryClass i) → k = boundaryClass i

  label_ok {n : ℕ} (brief : OneToThree n) {γ} :
      Multicurve n γ → CompatibleClasses n (label n γ)

  isotopic_of_equal_class {n : ℕ} (brief : OneToThree n) {γ η} :
      EssentialMulticurve n γ → EssentialMulticurve n η → label n γ = label n η →
      IsotopicWithin ComplexPlane (puncturedPlane n) γ η

  realizeTogether {n : ℕ} (brief : OneToThree n) {γ η U} :
      Multicurve n γ → EssentialMulticurve n η → label n γ = label n η →
      IsOpen U → (puncturedPlane n ∩ U).Nonempty → η ⊆ U →
      ∃ t, IsotopicWithin ComplexPlane (puncturedPlane n) γ t ∧ t ⊆ U

  align {n : ℕ} (brief : OneToThree n)
      {ι : Type} [Finite ι] (C D : DisjointAnnuli n ι)
      (same : ∀ i, (C i).curveClass = (D i).curveClass)
      (a b : ℝ) :
      ∃ r : CompactIsotopy ComplexPlane, r.Within (puncturedPlane n) ∧
        ∀ i, ∀ t ∈ Icc a b, ∀ θ, r.f 1 (C i (θ, t)) = D i (θ, t)

  parityFormula {n : ℕ} (brief : OneToThree n) :
      ∀ {ι : Type} [Finite ι] (C : DisjointAnnuli n ι) (D : ι → Set ℝ),
        (∀ i, (D i).Finite) →
        let b := C.classMultiplicity (fun i => (D i).ncard)
        EvenAtPunctures n b → ∀ i θ t, t ∉ D i →
        insideParity (C.union D) (C i (θ, t)) =
          initialClassParity n b (C i).curveClass + (D i ∩ Iio t).ncard

variable {n : ℕ} {k : CurveClass} {a : ClassMultiplicity}

lemma enclosedPunctures_sub (n : ℕ) (k : CurveClass) : enclosedPunctures n k ⊆ punctures n :=
  fun _ h => h.1

lemma enclosedPunctures_finite (n : ℕ) (k : CurveClass) : (enclosedPunctures n k).Finite :=
  (finite_punctures n).subset (enclosedPunctures_sub n k)

lemma EssentialClass.enclosedPunctures_nonempty (t : EssentialClass n k) :
    (enclosedPunctures n k).Nonempty := by
  obtain ⟨c, p, rfl⟩ := t
  rw [enclosedPunctures_isotopyClass, inter_comm]
  exact p.inside

lemma nonperipheralClass_of_two (t : EssentialClass 3 k) (c : (enclosedPunctures 3 k).ncard = 2) :
    NonperipheralClass 3 k := by
  refine ⟨t, ?_⟩
  rintro (_|i) rfl
  · rw [enclosedPunctures_none le_rfl, hole_ncard] at c; contradiction
  · rw [enclosedPunctures_some le_rfl, ncard_singleton] at c; contradiction

lemma two_of_nonperipheralClass
    (b : OneToThree n)
    (h : NonperipheralClass n k)
    (per : ∀ i : Option (Fin n), enclosedPunctures n k = enclosedPunctures n (boundaryClass i) → k =
        boundaryClass i) :
    n = 3 ∧ (enclosedPunctures n k).ncard = 2 := by
  have pos :=
    (ncard_pos (enclosedPunctures_finite n k)).mpr h.essentialClass.enclosedPunctures_nonempty
  have less : (enclosedPunctures n k).ncard < n := by
    by_contra! c
    apply h.notPeripheral none (per none _)
    rw [enclosedPunctures_none b.2]
    exact eq_of_subset_of_ncard_le (enclosedPunctures_sub n k) ((hole_ncard n).trans_le c)
      (finite_punctures n)
  have ne : (enclosedPunctures n k).ncard ≠ 1 := by
    intro c
    obtain ⟨x, e⟩ := ncard_eq_one.mp c
    obtain ⟨i, rfl⟩ := enclosedPunctures_sub n k (e.symm.subset rfl)
    exact h.notPeripheral (some i) (per (some i) (e.trans (enclosedPunctures_some b.2 i).symm))
  have := b.2
  omega

lemma oneToThree_one : OneToThree 1 := ⟨le_rfl, by decide⟩

lemma twoOrThree_two : TwoOrThree 2 := ⟨le_rfl, by decide⟩

lemma twoOrThree_three : TwoOrThree 3 := ⟨by decide, le_rfl⟩

lemma oneToThree_two : OneToThree 2 := twoOrThree_two.oneToThree

lemma oneToThree_three : OneToThree 3 := twoOrThree_three.oneToThree

variable [BoundaryClassification]

lemma EssentialClass.peripheral_iff (t : EssentialClass n k) (b : OneToThree n)
    (i : Option (Fin n)) :
    k = boundaryClass i ↔ enclosedPunctures n k = enclosedPunctures n (boundaryClass i) :=
  ⟨congrArg _, BoundaryClassification.perimeter b t i⟩

lemma EssentialClass.none_iff (t : EssentialClass n k) (b : OneToThree n) :
    k = boundaryClass (none : Option (Fin n)) ↔ enclosedPunctures n k = punctures n := by
  rw [t.peripheral_iff b, enclosedPunctures_none b.2]

lemma NonperipheralClass.size (h : NonperipheralClass n k) (b : OneToThree n) :
    n = 3 ∧ (enclosedPunctures n k).ncard = 2 :=
  two_of_nonperipheralClass b h (BoundaryClassification.perimeter b h.essentialClass)

lemma no_nonperipheralClass_two : ¬ NonperipheralClass 2 k := fun h => by
  have := (h.size oneToThree_two).1
  contradiction

lemma EssentialClass.peripheral_two (t : EssentialClass 2 k) :
    ∃ i : Option (Fin 2), k = boundaryClass i :=
  t.cases.resolve_right no_nonperipheralClass_two

lemma EssentialClass.one (t : EssentialClass 1 k) :
    k = boundaryClass (none : Option (Fin 1)) :=
  (t.none_iff oneToThree_one).mpr (eq_of_subset_of_ncard_le (enclosedPunctures_sub _ _)
    ((hole_ncard 1).trans_le ((ncard_pos (enclosedPunctures_finite _ _)).mpr
          t.enclosedPunctures_nonempty))
    (finite_punctures 1))

lemma CompatibleClasses.single_one (g : CompatibleClasses 1 a) :
    let k := boundaryClass (none : Option (Fin 1))
    a = Finsupp.single k (a k) := by
  classical
  intro k
  ext l
  by_cases h : l = k
  · subst l; simp
  rw [Finsupp.single_eq_of_ne h]
  by_contra m
  exact h (g.essentialClass (Finsupp.mem_support_iff.mpr m)).one

variable {γ η : Set ℂ}

lemma Multicurve.compatibleClasses (p : Multicurve n γ) (b : OneToThree n) :
    CompatibleClasses n (label n γ) :=
  BoundaryClassification.label_ok b p

lemma EssentialMulticurve.equiv (p : EssentialMulticurve n γ) (b : OneToThree n)
    (q : EssentialMulticurve n η) :
    label n γ = label n η ↔ IsotopicWithin ComplexPlane (puncturedPlane n) γ η :=
  ⟨BoundaryClassification.isotopic_of_equal_class b p q, p.toMulticurve.label_isotopicWithin⟩

lemma DisjointAnnuli.compatibleClasses {ι : Type} [Finite ι] (C : DisjointAnnuli n ι)
    (b : OneToThree n) (r : ι → ℕ) :
    CompatibleClasses n (C.classMultiplicity r) := by
  obtain ⟨γ, p, e, -⟩ := C.fill r (D := fun _ => univ) fun _ => infinite_univ
  exact e ▸ p.toMulticurve.compatibleClasses b

lemma DisjointAnnuli.one_nonperipheralClass {ι : Type} [Finite ι] (C : DisjointAnnuli n ι)
    (b : OneToThree n)
    {i j : ι} (h : NonperipheralClass n (C i).curveClass) (g : NonperipheralClass n
        (C j).curveClass) : i = j :=
  C.inj ((C.compatibleClasses b (fun _ => 1)).uniq
    (C.support_iff.mpr ⟨_, rfl, one_ne_zero⟩)
    (C.support_iff.mpr ⟨_, rfl, one_ne_zero⟩) h g)

lemma Multicurve.realizeTogether_avoid (p : Multicurve n γ) (b : OneToThree n)
    {K : Set ℂ} (cp : IsCompact K) (sub : K ⊆ puncturedPlane n)
    (seed : ∀ k ∈ (label n γ).support, NonperipheralClass n k → ∃ c ∈ k, Disjoint c K) :
    ∃ t, IsotopicWithin ComplexPlane (puncturedPlane n) γ t ∧ Disjoint t K := by
  obtain ⟨η, q, e, d⟩ := (p.compatibleClasses b).essentialMulticurve_avoid b cp sub seed
  obtain ⟨r, h, s⟩ := in_compactCore n cp sub
  obtain ⟨j, m⟩ := RadialEmbedding.small h
  have u := mem_range_self (f := j.annularChart b.2 none) (1, 0)
  obtain ⟨t, w, d⟩ := BoundaryClassification.realizeTogether b p q e.symm cp.isClosed.isOpen_compl
    ⟨_, (j.annularChart b.2 none).range_sub u,
      fun g => disjoint_left.mp (j.avoid_body b.2 none m) u (s g)⟩
    (disjoint_left.mp d)
  exact ⟨_, w, disjoint_left.mpr d⟩

lemma Multicurve.realizeTogether_ends (p : Multicurve n γ) (b : OneToThree n)
    (per : ∀ k ∈ (label n γ).support, ¬ NonperipheralClass n k)
    {d : ℝ} (h : 0 < d) :
    ∃ t, IsotopicWithin ComplexPlane (puncturedPlane n) γ t ∧
      ∀ x ∈ t, ∃ i : Option (Fin n), depth i x < d := by
  obtain ⟨t, w, v⟩ := p.realizeTogether_avoid b (compactCore_compact n h) (compactCore_mem n h)
    (fun _ hk g => (per _ hk g).elim)
  exact ⟨_, w, fun x hx => by
    by_contra! k
    exact disjoint_left.mp v hx k⟩

lemma Multicurve.realizeTogether_two (p : Multicurve 2 γ) {d : ℝ} (h : 0 < d) :
    ∃ t, IsotopicWithin ComplexPlane (puncturedPlane 2) γ t ∧
      ∀ x ∈ t, ∃ i : Option (Fin 2), depth i x < d :=
  p.realizeTogether_ends oneToThree_two (fun _ _ => no_nonperipheralClass_two) h

end

end OAI.Geometry.Manifold.PlanarMulticurve
