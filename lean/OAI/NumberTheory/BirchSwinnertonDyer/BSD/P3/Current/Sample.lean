module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current.Quadrature
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.EdgeProfile.DensityStrict

/-!
# Quadrature construction

Countably many tests suffice for diagonal sampling. Build a
simple range with one chart throughout and sample slightly
above target; may impose a late excess-sample condition.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current
open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Common.Hodge MeasureTheory Filter
open scoped SharedCat.Cut

attribute [local irreducible] QSlot

open Topology Cyc Layer
open scoped RankMetric

variable {p : Nat.Primes}

attribute [local instance] Cyc.weil_second

open TopologicalSpace

private structure Card (A : Cyc.Chart p) where
  s : Set (WeilGroup p)
  compact : IsCompact s
  clopen : IsClopen s
  stable : A.Stable (· ∈ s)

variable {A : Cyc.Chart p}

private instance : Countable (Card A) := by
  let b := countableBasis (WeilGroup p)
  have hb := isBasis_countableBasis (WeilGroup p)
  have aux (i : Card A) : ∃ t : Finset b, i.s = ⋃ j ∈ t, j.val := by
    obtain ⟨t,sub,ft,h⟩ := i.compact.elim_finite_subcover_image
      (b := {j : b | j.val ⊆ i.s}) (c := Subtype.val)
      (fun j _ => hb.isOpen j.2) (by
        intro x m
        obtain ⟨s,hs,u,e⟩ := hb.mem_nhds_iff.mp (i.clopen.isOpen.mem_nhds m)
        exact Set.mem_iUnion₂.mpr ⟨⟨s,hs⟩,e,u⟩)
    refine ⟨ft.toFinset,?_⟩
    simp only [Set.Finite.mem_toFinset]
    exact h.antisymm (Set.iUnion₂_subset fun j hj => sub hj)
  choose t ht using aux
  apply Function.Injective.countable (f := t)
  intro i j e
  have h : i.s = j.s := by rw [ht i, ht j, e]
  cases i; cases j; congr

private def Card.fn (i : Card A) := i.s.indicator (fun _ => (1 : ℝ))

private lemma Card.good (i : Card A) : A.GoodTest i.fn :=
  ⟨EdgeProfile.loc_indicator (.const _) i.clopen,
    fun g hg x => by
      have e : (x*g ∈ i.s) = (x ∈ i.s) := i.stable g hg x
      simp only [Card.fn, Set.indicator]
      split_ifs <;> grind⟩

variable {h : EdgeProfile p}

private lemma ms_sum_right {α β : Type*} (s : Multiset α) (t : Finset β) (f : α → β → ℝ) :
    ms s (fun x => ∑ y ∈ t, f x y) = ∑ y ∈ t, ms s (fun x => f x y) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih,Finset.sum_add_distrib]

private lemma cards_suffice {u : ℕ → Sample p} (ha : A.Stable h)
    (mesh : Tendsto (fun j => (u j).n) atTop atTop)
    (support : ∀ j, (u j).On h)
    (tests : ∀ i : Card A, Tendsto (fun j => A.emp (u j) i.fn) atTop (𝓝 (moment h i.fn))) :
    Tendsto u atTop (A.sampling h) := by
  classical
  refine A.sample _ mesh (.of_forall support) ?_
  intro f hf
  let i (v : ℝ) : Card A :=
    ⟨h.support ∩ f ⁻¹' {v}, h.compact.inter_right (hf.1.isClopen_fiber _).isClosed,
      h.clopen.inter (hf.1.isClopen_fiber _),
      fun g hg x => by
        change (_ ∧ f (x*g) = v) = (_ ∧ _)
        rw [hf.2 g hg x]
        exact congrArg (· ∧ f x = v) (ha.support g hg x)⟩
  let r := (image_finite h.compact hf.1).toFinset
  have e x (hx : x ∈ h.support) : f x = ∑ v ∈ r, (i v).fn x * v := by
    have : f x ∈ r := (Set.Finite.mem_toFinset _).mpr ⟨_,hx,rfl⟩
    simp [Card.fn, i, Set.indicator, hx, this]
  have m : moment h f = ∑ v ∈ r, moment h (i v).fn * v := by
    simp only [moment,←integral_mul_const]
    rw [← integral_finsetSum]
    · congr 1
      ext x
      simp only [mul_assoc, ←Finset.mul_sum]
      by_cases hx : x ∈ h.support
      · rw [e x hx]
      · simp [rho,h.notMem_support.mp hx]
    exact fun v _ => (integrable_rho_mul h (i v).good.1).mul_const _
  rw [m]
  refine (tendsto_finsetSum r fun v _ => (tests (i v)).mul_const v).congr ?_
  intro j
  symm
  rw [Chart.emp, ms_congr (fun x hx => e x (support j x hx)), ms_sum_right, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun v _ => by rw [ms_mul_const,Chart.emp,mul_assoc])

private lemma diagonal (A : Cyc.Chart p) :
    ∃ D : ℕ → EdgeProfile p → Sample p → Prop,
      (∀ j h, ∀ᶠ s in A.sampling h, D j h s) ∧
      (∀ j h s, D j h s → s.On h ∧ A.emp s (fun _ => 1) ≤ moment h (fun _ => 1) + 1) ∧
      ∀ (h : EdgeProfile p) (k : ℕ → EdgeProfile p) (u : ℕ → Sample p), A.Stable h →
        (∀ j, (k j).support ⊆ h.support) →
        (∀ f, IsLocallyConstant f → Tendsto (fun j => moment (k j) f) atTop (𝓝 (moment h f))) →
        (∀ j, D j (k j) (u j)) → Tendsto u atTop (A.sampling h) := by
  obtain ⟨δ, _, pos, lim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  obtain ⟨t, inc⟩ := exists_seq_tendsto (atTop (α := Finset (Card A)))
  refine ⟨fun j h s =>
    (s.On h ∧ A.emp s (fun _ => 1) ≤ moment h (fun _ => 1) + 1) ∧ j ≤ s.n ∧
      ∀ i ∈ t j, |A.emp s i.fn - moment h i.fn| < δ j, ?_, fun _ _ _ hs => hs.1, ?_⟩
  · intro j h
    simp only [eventually_and, eventually_all_finset]
    exact ⟨⟨A.eventually_on h, (A.test h ⟨.const _,fun _ _ _ => rfl⟩).eventually
      (ge_mem_nhds (lt_add_one _))⟩, (A.mesh h).eventually (eventually_ge_atTop _),
      fun i _ => Metric.tendsto_nhds.mp (A.test h i.good) _ (pos _)⟩
  · intro h k u ha sub conv d
    apply cards_suffice ha (tendsto_atTop_mono (fun j => (d j).2.1) tendsto_natCast_atTop_atTop)
      (fun j x hx => sub j ((d j).1.1 x hx))
    intro i
    refine (conv _ i.good.1).congr_dist (squeeze_zero' (.of_forall fun _ =>
      dist_nonneg) ?_ lim)
    filter_upwards [inc.eventually (eventually_ge_atTop {i})] with j hj
    rw [dist_comm]
    exact ((d j).2.2 i (hj (Finset.mem_singleton_self i))).le

lemma exists_seq_sample (ha : A.Stable h) : ∃ u : ℕ → Sample p, Tendsto u atTop (A.sampling h) := by
  obtain ⟨D,d,-,lim⟩ := diagonal A
  choose u hu using fun j => (d j h).exists
  exact ⟨u, lim h _ u ha (fun _ => Set.Subset.rfl) (fun _ _ => tendsto_const_nhds) hu⟩

variable {E : Cut Seam} (hE : E.val.Compact)

def plate (p : Nat.Primes) (d : Finset ℤ) : EdgeProfile p where
  toFun g := if g.deg ∈ d then 1 else 0
  nonneg' _ := by split <;> simp
  loc' := loc_deg.comp (fun i => if i ∈ d then 1 else 0)
  compact' := by
    convert WeilGroup.proper_deg.isCompact_preimage d.finite_toSet.isCompact
    ext; simp

lemma plate_apply (d) (g : WeilGroup p) : plate p d g = if g.deg ∈ d then 1 else 0 := rfl

lemma target_stable : ∃ A : Cyc.Chart p, ∀ z : Pair p, A.Stable (target hE z) := by
  let f := fun w : WeilGroup p => (E.val.density · w)
  obtain ⟨K,c,h⟩ := E.val.density_on_compact p hE
  have hf : IsLocallyConstant f := E.val.density_loc_all
  have s : IsCompact {w | f w ≠ 0} := c.of_isClosed_subset (hf {0}).isClosed_compl (by
    intro w ne
    by_contra no
    exact ne (funext fun z => by_contra fun r => no (h z r)))
  obtain ⟨A,h⟩ := (Cyc.Chart.eventually_stable hf s).exists
  exact ⟨A,fun z g hg x => congrFun (h g hg x) z⟩

/-- Finite upper round. -/
def mapTile {r : ℝ} (hr : 0 < r) : SimpleFunc (Pair p) (EdgeProfile p) where
  toFun z := EdgeProfile.round r hr (target hE z)
  finite_range' := EdgeProfile.finite_round _ _ _ _ _ _
  measurableSet_fiber' h := by
    let f := fun t : ℝ => (⌈t / r⌉₊:ℝ) * r
    have mf : Measurable f := Monotone.measurable fun _ _ le =>
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.ceil_mono
        (div_le_div_of_nonneg_right le hr.le))) hr.le
    simp only [Set.preimage,Set.mem_singleton_iff,DFunLike.ext_iff]
    refine EdgeProfile.measurableSet_all_loc (P := fun z w => f (E.val.density z w) = h w)
      ((E.val.density_loc_all.prodMk h.loc).comp (fun i z => f (i.1 z) = i.2))
      (fun _ => measurableSet_eq_fun (mf.comp (by fun_prop)) measurable_const)

variable {hE}

lemma tile_lo {r} (hr : 0 < r) (z : Pair p) : target hE z ≤ mapTile hE hr z :=
  EdgeProfile.le_round r hr _

lemma tile_hi {r} (hr : 0 < r) (z : Pair p) (g) : mapTile hE hr z g ≤ target hE z g + r :=
  EdgeProfile.round_le r hr _ _

lemma tile_support {r} (hr : 0 < r) (z : Pair p) :
    (mapTile hE hr z).support ⊆ (target hE z).support :=
  fun x nz e => nz (by change (⌈target hE z x / r⌉₊:ℝ)*r = 0; rw [e]; simp)

variable (hE)

/-- A simple MS-style quadrature: one chart, finite range at each step,
keeping even the degrees at positive thickness only. -/
structure Fine where
  chart : Cyc.Chart p
  stable : ∀ z, chart.Stable (target hE z)
  u : ℕ → SimpleFunc (Pair p) (Sample p)
  on : ∀ j z, (u j z).On (target hE z)
  bound : ∃ C, ∀ j z, chart.emp (u j z) (fun _ => 1) ≤ C
  conv : ∀ z, Tendsto (fun j => u j z) atTop (chart.sampling (target hE z))

variable {hE}

abbrev Fine.salvo (F : Fine (p := p) hE) (j : ℕ) := (F.u j).map (F.chart.fleet false)

lemma Fine.quadrature (F : Fine (p := p) hE) :
    Quadrature hE (fun j => F.salvo j) where
  measurable j := ((fleck_simple (F.salvo j)).map _).low
  limit := .of_forall fun z => (Cyc.Chart.teems (F.stable z) false).comp (F.conv z)
  degrees := by
    obtain ⟨d,h⟩ := E.val.density_degrees p hE
    exact ⟨d,.of_forall fun z => .of_forall fun j =>
      Flotilla.in_mono _ (Cyc.Chart.fleet_in (F.stable z) (F.on j z) false)
        (fun g => h z g)⟩

variable (hE)

private lemma moment_lim {k : ℕ → EdgeProfile p} {G : EdgeProfile p}
    (bd : ∀ j, k j ≤ G) (lim : ∀ g, Tendsto (fun j => k j g) atTop (𝓝 (h g)))
    {f} (hf : IsLocallyConstant f) :
    Tendsto (fun j => moment (k j) f) atTop (𝓝 (moment h f)) := by
  apply tendsto_integral_of_dominated_convergence _ (fun _ =>
    (integrable_rho_mul _ hf).aestronglyMeasurable) (integrable_rho_mul G hf).norm
  · exact fun j => .of_forall fun g => by
      simp only [norm_mul,Real.norm_of_nonneg (rho_nonneg _ _)]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (bd j g) (scale_pos _).le) (norm_nonneg _)
  · exact .of_forall fun g => ((lim g).div_const _).mul_const _

private lemma moment_mono {k : EdgeProfile p} (le : h ≤ k) :
    moment h (fun _ => 1) ≤ moment k (fun _ => 1) := by
  simp only [moment,mul_one]
  exact integral_mono (integrable_rho _) (integrable_rho _) fun g =>
    div_le_div_of_nonneg_right (le g) (scale_pos _).le

def cell {V : Type*} (f : Pair p → V) (z) := {x | f x = f z}

lemma exists_fine (P : Set (Pair p) → Bi p → Prop)
    (test : ∀ {s} (_ : MeasurableSet s) {h k : EdgeProfile p}, h.Covers E.val s → Strict h k →
      ∀ (A : Cyc.Chart p), A.Stable k → ∀ᶠ u in A.sampling k, P s (A.P false u)) :
    ∃ F : Fine hE, ∀ j, ∃ t : SimpleFunc (Pair p) (EdgeProfile p),
      ∀ z, P (cell t z) (opus (F.salvo j z)) := by
  obtain ⟨A,ha⟩ := target_stable (p := p) hE
  obtain ⟨D,diag,spec,lim⟩ := diagonal A
  obtain ⟨r,anti,pos,zero⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have lp j : 0 < 1+r j := add_pos zero_lt_one (pos j)
  let t j := mapTile (p := p) hE (pos j)
  let k j (h : EdgeProfile p) := h.scale (1+r j)
  have sub j z : (k j (t j z)).support ⊆ (target hE z).support := by
    rw [EdgeProfile.support_scale _ (lp _)]
    exact tile_support _ _
  have pick (j) (h : EdgeProfile p) :
      ∃ u, ∀ z, t j z = h → D j (k j h) u ∧ P (cell (t j) z) (A.P false u) := by
    by_cases ex : ∃ z, t j z = h
    swap
    · exact ⟨⟨0,0⟩,fun z eq => (ex ⟨z,eq⟩).elim⟩
    have stable : A.Stable h := by
      obtain ⟨z,rfl⟩ := ex
      exact fun g hg x => congrArg (fun y => (⌈y / r j⌉₊:ℝ)*_) (ha z g hg x)
    have cov : h.Covers E.val {z | t j z = h} :=
      .of_forall fun z (e : t j z = h) => e ▸ tile_lo (pos j) z
    have st : Strict h (k j h) := by
      intro g hg
      rw [h.scale_apply (lp _).le]
      exact lt_mul_of_one_lt_left (h.mem_support.mp hg) (lt_add_of_pos_right _ (pos j))
    obtain ⟨u,d,p⟩ := ((diag j (k j h)).and
      (test ((t j).measurableSet_fiber h) cov st A (stable.scale _))).exists
    exact ⟨u,fun z eq => ⟨d,by unfold cell; rw [eq]; exact p⟩⟩
  choose w pick using pick
  let u j := (t j).map (w j)
  have diag j z : D j (k j (t j z)) (u j z) := (pick j _ z rfl).1
  obtain ⟨C,c⟩ := EdgeProfile.bounded_density E.val p
  obtain ⟨d,hd⟩ := E.val.density_degrees p hE
  let G := k 0 ((plate p d).scale (C+r 0))
  have bd j z : k j (t j z) ≤ G := by
    have rj := anti.antitone (Nat.zero_le j)
    refine EdgeProfile.scale_mono (fun g => ?_) (by gcongr)
    by_cases h : t j z g = 0
    · simp [h]
    have hg : g.deg ∈ d := hd z g (tile_support (pos j) z h)
    refine (tile_hi (pos j) z g).trans ((add_le_add (c z g) rj).trans ?_)
    change _ ≤ max (C+r 0) 0 * plate p d g
    rw [plate_apply,_root_.ite_eq_left hg,mul_one]
    exact le_max_left ..
  have cv z g : Tendsto (fun j => k j (t j z) g) atTop (𝓝 (target hE z g)) := by
    have h : Tendsto (fun j => t j z g) atTop (𝓝 (target hE z g)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using zero.const_add (target hE z g))
        (fun j => tile_lo (pos j) z g) (fun j => tile_hi (pos j) z g)
    simp only [k, EdgeProfile.scale_apply _ (lp _).le]
    simpa using (zero.const_add 1).mul h
  refine ⟨⟨A,ha,u,?_,?_,?_⟩,fun j => ⟨t j,fun z => ?_⟩⟩
  · exact fun j z g hg => sub j z ((spec _ _ _ (diag j z)).1 g hg)
  · exact ⟨moment G (fun _ => 1) + 1,fun j z =>
      (spec _ _ _ (diag j z)).2.trans (add_le_add_left (moment_mono (bd j z)) _)⟩
  · exact fun z => lim _ _ _ (ha z) (fun j => sub j z)
      (fun _ hf => moment_lim (fun j => bd j z) (cv z) hf) (fun j => diag j z)
  · change P _ ((A.fleet false (u j z)).product (amb p))
    rw [Cyc.Chart.product_fleet]
    exact (pick j _ z rfl).2

lemma fine : Nonempty (Fine (p := p) hE) :=
  by
    obtain ⟨F,_⟩ := exists_fine (p := p) hE (fun _ _ => True)
      (by intros; exact .of_forall fun _ => trivial)
    exact ⟨F⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current
