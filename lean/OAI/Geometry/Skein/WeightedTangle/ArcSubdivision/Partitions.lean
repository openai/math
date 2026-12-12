import OAI.Geometry.Skein.WeightedTangle.ChartTransitions

/-!
An arc locus admits local oriented coordinates. Finite partitions by these charts separate the ends
and cover the intervening arcs.
-/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)

namespace ArcSubdivision

variable {P : Topology.Prism} {X : Manifold.Collars.OrientedManifold 3} {p : P}

structure ArcLocus (P : Topology.Prism) (X : Manifold.Collars.OrientedManifold 3) where
  support : Set (P × X.X)
  admissibleRegion : Set (P × X.X)
  profile : P → ℝ → Frame X.toOpenManifold

def side : Bool → Set ℝ
  | false => Ioi 0
  | true => Iio 0

theorem side_ne {b : Bool} {t : ℝ} (h : t ∈ side b) : t ≠ 0 := by
  cases b
  · exact ne_of_gt h
  · exact ne_of_lt h

theorem side_open (b : Bool) : IsOpen (side b) := by
  cases b
  · exact isOpen_Ioi
  · exact isOpen_Iio

theorem side_unique {b d : Bool} {t : ℝ} (h : t ∈ side b) (k : t ∈ side d) : b = d := by
  cases b <;> cases d
  · rfl
  · exact ((show 0 < t from h).not_gt k).elim
  · exact ((show 0 < t from k).not_gt h).elim
  rfl

theorem side_hit {t : ℝ} (h : t ≠ 0) : ∃ b : Bool, t ∈ side b :=
  h.lt_or_gt.elim (fun e => ⟨true, e⟩) (fun e => ⟨false, e⟩)

structure ArcGerm (P : Topology.Prism) (X : Manifold.Collars.OrientedManifold 3) where
  weight : ℝ
  chart : ChartFamily P X
  sides : Set Bool

def ArcGerm.center (k : ArcGerm P X) (p : P) := k.chart p 0

def ArcGerm.owns (k : ArcGerm P X) (t : ℝ) := ∃ b ∈ k.sides, t ∈ side b

def mark (S : Set (ArcGerm P X)) (p : P) := (fun k => k.center p) '' S

namespace ArcLocus
variable (A : ArcLocus P X)

/-- `IsAdapted` chart point. -/
def IsAdapted (c : ℝ) (f : ChartFamily P X) (z : P × PortCoordinates) :=
  (z.1, f z.1 z.2) ∈ A.admissibleRegion ∧ MatchesAxis A.profile c f z ∧
  ((z.1, f z.1 z.2) ∈ A.support ↔ z.2.1 = 0)

structure Clear (c : ℝ) (f : ChartFamily P X) (p : P) (t : ℝ) : Prop where
  orientedChart : OrientedChart X f p (axisPoint t)
  isAdapted : ∀ᶠ z in 𝓝 (p, axisPoint t), A.IsAdapted c f z

structure Good (k : ArcGerm P X) (p : P) : Prop where
  nz : k.weight ≠ 0
  orientedChart : OrientedChart X k.chart p 0
  chart : ∀ᶠ z in 𝓝 (p, (0 : PortCoordinates)),
    ((z.1, k.chart z.1 z.2) ∈ A.support ↔ z.2.1 = 0 ∧ (z.2.2 = 0 ∨ k.owns z.2.2))
  isAdapted : ∀ᶠ z in 𝓝 (p, (0 : PortCoordinates)), k.owns z.2.2 → A.IsAdapted k.weight k.chart z

/-- No boundary effect at center. -/
structure ResolvedTangle (k : ArcGerm P X) (p : P) : Prop where
  nz : k.weight ≠ 0
  clear : A.Clear k.weight k.chart p 0
  sides : k.sides = univ

structure AdmissibleCover (S : Set (ArcGerm P X)) (p : P) : Prop where
  compact : IsCompact A.support
  finite : S.Finite
  sep : InjOn (fun k => k.center p) S
  good : ∀ k ∈ S, A.Good k p
  other : ∀ x, (p, x) ∈ A.support → x ∉ mark S p →
    ∃ k, A.ResolvedTangle k p ∧ k.center p = x

variable {A} {k : ArcGerm P X} {c t : ℝ} {f : ChartFamily P X}
  {S T : Set (ArcGerm P X)} {bad : Set X.X}

lemma Clear.mem (h : A.Clear c f p t) : (p, f p (axisPoint t)) ∈ A.support :=
  h.isAdapted.self_of_nhds.2.2.mpr rfl

lemma ResolvedTangle.owns (h : A.ResolvedTangle k p) (t : ℝ) : t = 0 ∨ k.owns t := by
  by_cases ht : t = 0
  · exact Or.inl ht
  obtain ⟨b, hb⟩ := side_hit ht
  exact Or.inr ⟨b, h.sides ▸ mem_univ _, hb⟩

lemma ResolvedTangle.good (h : A.ResolvedTangle k p) : A.Good k p where
  nz := h.nz
  orientedChart := h.clear.orientedChart
  chart := h.clear.isAdapted.mono fun _ hz => hz.2.2.trans (and_iff_left (h.owns _)).symm
  isAdapted := h.clear.isAdapted.mono fun _ e _ => e

lemma Good.near_owns (h : A.Good k p) :
    ∀ᶠ z in 𝓝 (p, (0 : ℝ)), k.owns z.2 → A.Clear k.weight k.chart z.1 z.2 := by
  filter_upwards [(core_near p 0).eventually
    (h.orientedChart.near.and (eventually_eventually_nhds.mpr h.isAdapted))]
    with ⟨q, t⟩ e ⟨b, hb, bt⟩
  refine ⟨e.1, ?_⟩
  filter_upwards [e.2, (continuous_snd.snd.continuousAt
    (x := (q, axisPoint t))).eventually ((side_open _).mem_nhds bt)]
    with _ g a
  exact g ⟨b, hb, a⟩

lemma AdmissibleCover.cp (h : A.AdmissibleCover S p) : IsCompact {x | (p,x) ∈ A.support} := by

  refine (h.compact.image continuous_snd).of_isClosed_subset
    (h.compact.isClosed.preimage (continuous_const.prodMk continuous_id)) ?_
  exact fun x hx => ⟨(p, x), hx, rfl⟩

def path (f : ChartFamily P X) (p : P) (t : ℝ) := f p (axisPoint t)

structure Window (A : ArcLocus P X) (S : Set (ArcGerm P X)) (p : P) (bad : Set X.X) where
  germ : ArcGerm P X
  radius : ℝ
  pos : 0 < radius
  good : A.Good germ p
  resolvedTangle : germ ∉ S → A.ResolvedTangle germ p ∧ germ.center p ∉ mark S p
  inj : InjOn (path germ.chart p) (Icc (-radius) radius)
  avoids : ∀ t ∈ Icc (-radius) radius, t ≠ 0 → path germ.chart p t ∉ bad ∪ mark S p
  clear : ∀ t ∈ Icc (-radius) radius, germ.owns t → A.Clear germ.weight germ.chart p t

def Window.Hit (w : A.Window S p bad) (x : X.X) :=
  ∃ t ∈ Ioo (-w.radius) w.radius, (t = 0 ∨ w.germ.owns t) ∧ path w.germ.chart p t = x

lemma Window.near (w : A.Window S p bad) :
    ∀ᶠ x in 𝓝 (w.germ.center p), (p, x) ∈ A.support → w.Hit x := by
  have i := w.good.orientedChart
  have m := Ioo_mem_nhds (neg_lt_zero.mpr w.pos) w.pos
  have e : ∀ᶠ z in 𝓝 (p, w.germ.center p), z ∈ A.support → z.1 = p → w.Hit z.2 := by
    apply i.plot.lift i.localDiffeoAt
    filter_upwards [w.good.chart, continuous_snd.snd.continuousAt.eventually m]
      with ⟨q, u, t⟩ g mt hy (rfl : q = p)
    obtain ⟨(rfl : u = 0), b⟩ := g.mp hy
    exact ⟨t, mt, b, rfl⟩
  exact ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually e).mono fun _ j h => j h rfl

lemma AdmissibleCover.windows (h : A.AdmissibleCover S p) (hb : bad.Finite)
    {x} (hx : (p, x) ∈ A.support) :
    ∃ w : A.Window S p bad, w.germ.center p = x := by
  obtain ⟨k, g, a, rfl⟩ :
      ∃ k, A.Good k p ∧ (k ∉ S → A.ResolvedTangle k p ∧ k.center p ∉ mark S p) ∧ k.center p = x := by
    by_cases m : x ∈ mark S p
    · obtain ⟨k, hk, rfl⟩ := m
      exact ⟨k, h.good _ hk, fun e => (e hk).elim, rfl⟩
    obtain ⟨k, g, rfl⟩ := h.other x hx m
    exact ⟨k, g.good, fun _ => ⟨g, m⟩, rfl⟩
  obtain ⟨u, hu, i⟩ := g.orientedChart.plot.inj_near g.orientedChart.localDiffeoAt
  let F := bad ∪ mark S p
  have e : ∀ᶠ x in 𝓝 (k.center p), x ∈ F → x = k.center p := by
    have cl : IsClosed (F \ {k.center p}) :=
      ((hb.union (h.finite.image _)).sdiff).isClosed
    exact (cl.isOpen_compl.eventually_mem (by simp)).mono fun _ t m =>
      by_contradiction fun r => t ⟨m, r⟩
  have s : Tendsto axisPoint (𝓝 0) (𝓝 (0 : PortCoordinates)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have t : Tendsto (path k.chart p) (𝓝 0) (𝓝 (k.center p)) :=
    g.orientedChart.plot.tendsto.comp (tendsto_const_nhds.prodMk_nhds s)
  obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    (((s.eventually hu).and (t.eventually e)).and
      ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually g.near_owns))
  rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at h
  exact ⟨⟨k, r, hr, g, a,
      fun _ hx _ hy eq => congrArg Prod.snd (i.self_of_nhds (h hx).1.1 (h hy).1.1 eq),
      fun _ hx ne m => ne (congrArg Prod.snd (i.self_of_nhds
        (h hx).1.1 (mem_of_mem_nhds hu) ((h hx).1.2 m))),
      fun _ hx => (h hx).2⟩, rfl⟩

def Window.ends (w : A.Window S p bad) :=
  path w.germ.chart p '' ({-w.radius,w.radius} ∩ {t | w.germ.owns t})

lemma Window.finite (w : A.Window S p bad) : w.ends.Finite :=
  (((finite_singleton _).insert _).inter_of_left _).image _

lemma Window.ends_prop (w : A.Window S p bad) {x} (hx : x ∈ w.ends) :
    (p, x) ∈ A.support ∧ x ∉ bad ∧ x ∉ mark S p := by
  obtain ⟨t, ⟨ht, o⟩, rfl⟩ := hx
  have l := (neg_lt_zero.mpr w.pos).trans w.pos
  have h : t ∈ Icc (-w.radius) w.radius := by
    rcases ht with (rfl|rfl)
    · exact left_mem_Icc.mpr l.le
    · exact right_mem_Icc.mpr l.le
  exact ⟨(w.clear t h o).mem, not_or.mp (w.avoids t h (side_ne o.choose_spec.2))⟩

structure Extends (A : ArcLocus P X) (S T : Set (ArcGerm P X)) (p : P) (bad : Set X.X) : Prop where
  sub : S ⊆ T
  admissible : A.AdmissibleCover T p
  new : ∀ k ∈ T, k ∉ S → A.ResolvedTangle k p ∧ k.center p ∉ bad

lemma mark_mono (sub : S ⊆ T) : mark S p ⊆ mark T p := image_mono sub

lemma mark_finite (h : S.Finite) : (mark S p).Finite := h.image _

lemma AdmissibleCover.extend (h : A.AdmissibleCover S p) {F : Set X.X} (hf : F.Finite)
    (a : ∀ x ∈ F, (p, x) ∈ A.support ∧ x ∉ bad ∧ x ∉ mark S p) :
    ∃ T, A.Extends S T p bad ∧ F ⊆ mark T p := by
  choose k g e using show ∀ x : F, ∃ k, A.ResolvedTangle k p ∧ k.center p = x.1 from
    fun x => h.other _ (a _ x.2).1 (a _ x.2).2.2
  have := hf.to_subtype
  have sub : S ⊆ S ∪ range k := subset_union_left
  refine ⟨_, ⟨sub, ⟨h.compact, h.finite.union (finite_range _), ?_, ?_,
    fun x hx mx => h.other x hx (fun u => mx (mark_mono sub u))⟩, ?_⟩,
    fun x hx => ⟨_, Or.inr (mem_range_self _), e ⟨x, hx⟩⟩⟩
  · rintro _ (hc|⟨x,rfl⟩) _ (hd|⟨y,rfl⟩) eq
    · exact h.sep hc hd eq
    · exact ((a _ y.property).2.2 ⟨_, hc, eq.trans (e y)⟩).elim
    · exact ((a _ x.property).2.2 ⟨_, hd, eq.symm.trans (e x)⟩).elim
    · exact congrArg _ (Subtype.ext ((e x).symm.trans (eq.trans (e y))))
  · rintro _ (hc|⟨x,rfl⟩)
    · exact h.good _ hc
    exact (g _).good
  rintro _ (hc|⟨x,rfl⟩) hout
  · exact (hout hc).elim
  rw [e]
  exact ⟨g x, (a _ x.property).2.1⟩

def Frames (A : ArcLocus P X) (S T : Set (ArcGerm P X)) (p : P) (bad : Set X.X) : Prop :=
  ∀ x, (p, x) ∈ A.support → ∃ w : A.Window S p bad, w.Hit x ∧ w.ends ⊆ mark T p

lemma AdmissibleCover.frames (h : A.AdmissibleCover S p) (hb : bad.Finite) :
    ∃ T, A.Extends S T p bad ∧ A.Frames S T p bad := by
  let U (w : A.Window S p bad) := {x | (p,x) ∈ A.support → w.Hit x}
  obtain ⟨l, c⟩ := h.cp.elim_finite_subcover (fun w => interior (U w))
    (fun _ => isOpen_interior) (by
      intro x hx
      obtain ⟨w, rfl⟩ := h.windows hb hx
      exact mem_iUnion.mpr ⟨w, mem_interior_iff_mem_nhds.mpr w.near⟩)
  obtain ⟨T, a, b⟩ := h.extend (bad := bad) (l.finite_toSet.biUnion fun w _ => w.finite)
    (by
      intro x hx
      obtain ⟨w, _, he⟩ := mem_iUnion₂.mp hx
      exact w.ends_prop he)
  refine ⟨T, a, fun x hx => ?_⟩
  obtain ⟨w, m, e⟩ := mem_iUnion₂.mp (c hx)
  have v : x ∈ U w := interior_subset e
  exact ⟨w, v hx, fun _ e => b (mem_iUnion₂.mpr ⟨w, m, e⟩)⟩

def MatchesEnd (A : ArcLocus P X) (T : Set (ArcGerm P X)) (p : P) (c : ℝ) (f : ChartFamily P X)
    (b : Bool) (u : ℝ) :=
  ∃ k ∈ T, b ∈ k.sides ∧ k.center p = path f p u ∧
    ((u = 0 ∧ f = k.chart ∧ c = k.weight) ∨ (A.Clear c f p u ∧ A.ResolvedTangle k p))

lemma MatchesEnd.marked {b : Bool} {u : ℝ} (h : A.MatchesEnd T p c f b u) :
    path f p u ∈ mark T p :=
  let ⟨k, m, _, e, _⟩ := h
  ⟨k, m, e⟩

lemma Extends.matchesEnd (h : A.Extends S T p bad)
    {u : ℝ} (g : A.Clear c f p u) (m : path f p u ∈ mark T p)
    (n : path f p u ∉ mark S p) (b : Bool) : A.MatchesEnd T p c f b u := by
  obtain ⟨k, m, e⟩ := m
  have v := (h.new k m (fun i => n ⟨k, i, e⟩)).1
  exact ⟨k, m, v.sides ▸ mem_univ b, e, Or.inr ⟨g, v⟩⟩

structure OpenArc (A : ArcLocus P X) (T : Set (ArcGerm P X)) (p : P) (x : X.X) where
  weight : ℝ
  chart : ChartFamily P X
  l : ℝ
  r : ℝ
  hit : x ∈ path chart p '' Ioo l r
  inj : InjOn (path chart p) (Icc l r)
  left : A.MatchesEnd T p weight chart false l
  right : A.MatchesEnd T p weight chart true r
  clear : ∀ u ∈ Ioo l r, A.Clear weight chart p u
  avoids : ∀ u ∈ Ioo l r, path chart p u ∉ mark T p

private lemma shrink {F : Set ℝ} (h : F.Finite) {l r t : ℝ}
    (hl : l ∈ F) (hr : r ∈ F) (ht : t ∈ Ioo l r) (n : t ∉ F) :
    ∃ a ∈ F, ∃ b ∈ F, l ≤ a ∧ b ≤ r ∧ t ∈ Ioo a b ∧ ∀ u ∈ Ioo a b, u ∉ F := by
  obtain ⟨a, ⟨ma, la⟩, ka⟩ := (h.inter_of_left (Iio t)).isCompact.exists_isGreatest ⟨l, hl, ht.1⟩
  obtain ⟨b, ⟨mb, lb⟩, kb⟩ := (h.inter_of_left (Ioi t)).isCompact.exists_isLeast ⟨r, hr, ht.2⟩
  refine ⟨a, ma, b, mb, ka ⟨hl, ht.1⟩, kb ⟨hr, ht.2⟩, ⟨la, lb⟩, fun u hu m => ?_⟩
  rcases lt_trichotomy u t with e|rfl|e
  · exact (ka ⟨m, e⟩).not_gt hu.1
  · exact n m
  · exact (kb ⟨m, e⟩).not_gt hu.2

lemma Frames.openArc (fr : A.Frames S T p bad) (h : A.Extends S T p bad)
    {x} (hx : (p, x) ∈ A.support) (nx : x ∉ mark T p) : Nonempty (A.OpenArc T p x) := by
  obtain ⟨w, ⟨t, ht, ot, rfl⟩, ends⟩ := fr _ hx
  let path' := path w.germ.chart p
  have make {l r} (ll : -w.radius ≤ l) (rr : r ≤ w.radius) (ht : t ∈ Ioo l r)
      (left : A.MatchesEnd T p w.germ.weight w.germ.chart false l)
      (right : A.MatchesEnd T p w.germ.weight w.germ.chart true r)
      (mid : ∀ u ∈ Ioo l r, A.Clear w.germ.weight w.germ.chart p u ∧ path' u ∉ mark S p) :
      Nonempty (A.OpenArc T p (path' t)) := by
    let F := Icc l r ∩ (path' ⁻¹' mark T p)
    have inj := w.inj.mono (Icc_subset_Icc ll rr)
    have hf : F.Finite :=
      .of_finite_image ((mark_finite h.admissible.finite).subset
          (image_subset_iff.mpr inter_subset_right))
        (inj.mono inter_subset_left)
    have lr := (ht.1.trans ht.2).le
    obtain ⟨a, ⟨_, ma⟩, b, ⟨_, mb⟩, la, br, ht, n⟩ := shrink hf
      ⟨left_mem_Icc.mpr lr, left.marked⟩ ⟨right_mem_Icc.mpr lr, right.marked⟩ ht (fun e => nx e.2)
    refine ⟨⟨w.germ.weight, _, a, b, ⟨t, ht, rfl⟩, inj.mono (Icc_subset_Icc la br), ?_, ?_, ?_, ?_⟩⟩
    · rcases la.eq_or_lt with rfl|d
      · exact left
      obtain ⟨g, n⟩ := mid a ⟨d, (ht.1.trans ht.2).trans_le br⟩
      exact h.matchesEnd g ma n _
    · rcases br.eq_or_lt with rfl|d
      · exact right
      obtain ⟨g, n⟩ := mid b ⟨la.trans_lt (ht.1.trans ht.2), d⟩
      exact h.matchesEnd g mb n _
    · exact fun u hu => (mid _ (Ioo_subset_Ioo la br hu)).1
    · exact fun u hu m => n _ hu ⟨Ioo_subset_Icc_self (Ioo_subset_Ioo la br hu), m⟩
  have mid {u} (hu : u ∈ Icc (-w.radius) w.radius) (o : w.germ.owns u) :
      A.Clear w.germ.weight w.germ.chart p u ∧ path' u ∉ mark S p :=
    ⟨w.clear u hu o, fun m => w.avoids u hu (side_ne o.choose_spec.2) (Or.inr m)⟩
  have l := neg_lt_zero.mpr w.pos
  have d := (l.trans w.pos).le
  have left (m : true ∈ w.germ.sides) :
      A.MatchesEnd T p w.germ.weight w.germ.chart false (-w.radius) :=
    let o : w.germ.owns (-w.radius) := ⟨_, m, l⟩
    let a := mid (left_mem_Icc.mpr d) o
    h.matchesEnd a.1 (ends ⟨_, ⟨by simp, o⟩, rfl⟩) a.2 _
  have right (m : false ∈ w.germ.sides) :
      A.MatchesEnd T p w.germ.weight w.germ.chart true w.radius :=
    let o : w.germ.owns w.radius := ⟨_, m, w.pos⟩
    let a := mid (right_mem_Icc.mpr d) o
    h.matchesEnd a.1 (ends ⟨_, ⟨by simp, o⟩, rfl⟩) a.2 _
  by_cases hw : w.germ ∈ S
  · have hook {b} (m : b ∈ w.germ.sides) : A.MatchesEnd T p w.germ.weight w.germ.chart b 0 :=
      ⟨w.germ, h.sub hw, m, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
    rcases ot with rfl|⟨b,m,bx⟩
    · exact (nx ⟨w.germ, h.sub hw, rfl⟩).elim
    cases b
    · exact make l.le le_rfl ⟨bx, ht.2⟩ (hook m) (right m) fun u hu =>
        mid ⟨(l.trans hu.1).le, hu.2.le⟩ ⟨_, m, hu.1⟩
    · exact make le_rfl w.pos.le ⟨ht.1, bx⟩ (left m) (hook m) fun u hu =>
        mid ⟨hu.1.le, (hu.2.trans w.pos).le⟩ ⟨_, m, hu.2⟩
  obtain ⟨f, n⟩ := w.resolvedTangle hw
  apply make le_rfl le_rfl ht (left (f.sides ▸ mem_univ _)) (right (f.sides ▸ mem_univ _))
  intro u hu
  rcases f.owns u with rfl|o
  · exact ⟨f.clear, n⟩
  exact mid (Ioo_subset_Icc_self hu) o

lemma Clear.pre {u} {g : ChartChange P} (h : A.Clear c f p u) (j : RegularTransition g p t)
    (e : g p (axisPoint t) = axisPoint u) :
    A.Clear c (fun q => f q ∘ g q) p t where
  orientedChart := (e.symm ▸ h.orientedChart : OrientedChart X f p (g p (axisPoint t))).pre j
  isAdapted := by
    have l := j.plot.tendsto_graph
    rw [e] at l
    filter_upwards [l.eventually (h.orientedChart.near.and h.isAdapted), j.matchesAxis, j.on_axis]
      with y h r a
    exact ⟨h.2.1, r h.1 h.2.2.1, h.2.2.2.trans a⟩

lemma Clear.matchesAxis (h : A.Clear c f p t) :
    ∀ᶠ y in 𝓝 (p, axisPoint t), MatchesAxis A.profile c f y :=
  h.isAdapted.mono fun _ e => e.2.1

lemma translateHeight_foot (t) : translateHeight (-t) (axisPoint t) = axisPoint 0 :=
  Prod.ext rfl (add_neg_cancel t)

lemma MatchesEnd.fit {u} {b} (h : A.MatchesEnd T p c f b u) (t : ℝ) :
    ∃ k ∈ T, b ∈ k.sides ∧ k.weight = c ∧
      ∃ g : ChartChange P, RegularTransition g p t ∧ along g p t = u ∧
        (∀ᶠ z in 𝓝 (p, axisPoint t), f z.1 (g z.1 z.2) = k.chart z.1
            (translateHeight (-t) z.2)) := by
  obtain ⟨k,m,s,e,⟨rfl,rfl,rfl⟩|⟨h,j⟩⟩ := h
  · exact ⟨k, m, s, rfl, _, regularTransition_translateHeight (-t), congrArg Prod.snd
        (translateHeight_foot t), .of_forall fun _ => rfl⟩
  obtain rfl :=
    sameGerm_matchesAxis h.orientedChart j.clear.orientedChart h.matchesAxis.self_of_nhds
    j.clear.matchesAxis.self_of_nhds e.symm
  have a := j.clear.pre (regularTransition_translateHeight (-t)) (translateHeight_foot t)
  obtain ⟨g, hg, eq, fit⟩ := a.orientedChart.into h.orientedChart a.matchesAxis h.matchesAxis
    (e.symm.trans (congrArg _ (translateHeight_foot t).symm))
  exact ⟨k, m, s, rfl, g, hg, congrArg Prod.snd eq, fit⟩

def endpoint : Bool → ℝ
  | false => -1
  | true => 1

structure Piece (A : ArcLocus P X) (T : Set (ArcGerm P X)) (p : P) where
  weight : ℝ
  chart : ChartFamily P X
  clear : ∀ t ∈ Band, A.Clear weight chart p t
  inj : InjOn (path chart p) ClosedBand
  avoids : ∀ t ∈ Band, path chart p t ∉ mark T p
  tag : Bool → ArcGerm P X
  mem : ∀ b, tag b ∈ T
  color : ∀ b, (tag b).weight = weight
  side_mem : ∀ b, b ∈ (tag b).sides
  cusp : ∀ b, ∀ᶠ z in 𝓝 (p, axisPoint (endpoint b)),
    chart z.1 z.2 = (tag b).chart z.1 (translateHeight (-endpoint b) z.2)

def Piece.image (s : A.Piece T p) := path s.chart p '' Band

lemma band_pos : (-1 : ℝ) < 1 := by norm_num

lemma endpoint_in (b : Bool) : endpoint b ∈ ClosedBand := by
  cases b <;> constructor <;> norm_num [endpoint]

lemma OpenArc.piece {x} (s : A.OpenArc T p x) : ∃ e : A.Piece T p, x ∈ e.image := by
  obtain ⟨k, m, a, col, g, hg, left, cl⟩ := s.left.fit (-1)
  obtain ⟨k', m', a', col', g', hg', right, cr⟩ := s.right.fit 1
  obtain ⟨u, hu, eu⟩ := s.hit
  obtain ⟨z, hz, hl, hr⟩ := regularTransition_between band_pos hg hg' (by
    rw [left, right]; exact hu.1.trans hu.2)
  have hl' : along z p (-1) = s.l := (congrArg Prod.snd hl.eq_of_nhds).trans left
  have hr' : along z p 1 = s.r := (congrArg Prod.snd hr.eq_of_nhds).trans right
  have mono := regularTransition_mono hz
  let f (q : P) := s.chart q ∘ z q
  have bed {t} (ht : t ∈ ClosedBand) : path f p t = path s.chart p (along z p t) :=
    congrArg (s.chart p) (hz _ ht).center
  have closed : MapsTo (along z p) ClosedBand (Icc s.l s.r) := fun _ ht => by
    rw [← hl', ← hr']
    exact ⟨mono.monotoneOn (endpoint_in false) ht ht.1,
      mono.monotoneOn ht (endpoint_in true) ht.2⟩
  have op : MapsTo (along z p) Band (Ioo s.l s.r) := fun _ ht => by
    rw [← hl', ← hr']
    have h := Ioo_subset_Icc_self ht
    exact ⟨mono (endpoint_in false) h ht.1, mono h (endpoint_in true) ht.2⟩
  refine ⟨⟨s.weight, f, ?_, ?_, ?_, fun b => cond b k' k, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro t ht
    have g := hz t (Ioo_subset_Icc_self ht)
    exact (s.clear _ (op ht)).pre g g.center
  · intro t ht v hv e
    rw [bed ht, bed hv] at e
    exact mono.injOn ht hv (s.inj (closed ht) (closed hv) e)
  · intro t ht
    rw [bed (Ioo_subset_Icc_self ht)]
    exact s.avoids _ (op ht)
  · rintro (_|_)
    · exact m
    exact m'
  · rintro (_|_)
    · exact col
    exact col'
  · rintro (_|_)
    · exact a
    exact a'
  · rintro (_|_)
    · exact (hl.and cl).mono fun _ h => (congrArg (s.chart _) h.1).trans h.2
    exact (hr.and cr).mono fun _ h => (congrArg (s.chart _) h.1).trans h.2
  obtain ⟨t, ht, et⟩ := intermediate_value_Ioo band_pos.le
    (show ContinuousOn (along z p) ClosedBand from fun t ht =>
      (hz t ht).diffAlong.continuousAt.continuousWithinAt)
    (show u ∈ Ioo _ _ from by rwa [hl', hr'])
  subst u
  exact ⟨t, ht, (bed (Ioo_subset_Icc_self ht)).trans eu⟩

def Covers (A : ArcLocus P X) (T : Set (ArcGerm P X)) (p : P) : Prop :=
  ∀ x, (p, x) ∈ A.support → x ∉ mark T p → ∃ e : A.Piece T p, x ∈ e.image

lemma AdmissibleCover.covers (h : A.AdmissibleCover S p) (hb : bad.Finite) :
    ∃ T, A.Extends S T p bad ∧ A.Covers T p :=
  let ⟨T, a, b⟩ := h.frames hb
  ⟨T, a, fun _ hx nx => (b.openArc a hx nx).some.piece⟩

lemma interval_cases {t : ℝ} (h : t ∈ ClosedBand) : t ∈ Band ∨ ∃ b, t = endpoint b := by
  rcases h.1.eq_or_lt with e|l
  · exact Or.inr ⟨false, e.symm⟩
  rcases h.2.eq_or_lt with e|r
  · exact Or.inr ⟨true, e⟩
  exact Or.inl ⟨l, r⟩

lemma endpoint_side (b : Bool) {t : ℝ} (h : t ∈ Band) : t + -endpoint b ∈ side b := by
  cases b
  · exact sub_pos.mpr h.1
  · exact sub_neg.mpr h.2

lemma side_endpoint (b : Bool) :
    ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ side b → t + endpoint b ∈ Band := by
  filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one]
    with t ⟨l, r⟩ h
  cases b
  · change 0 < t at h
    constructor <;> simp only [endpoint] <;> linarith
  change t < 0 at h
  constructor <;> simp only [endpoint] <;> linarith

lemma side_freq (b : Bool) : ∃ᶠ t in 𝓝 (0 : ℝ), t ∈ side b := by
  rw [← mem_closure_iff_frequently]
  cases b <;> simp [side]

namespace Piece

variable (s : A.Piece T p) {b : Bool}

theorem tip (b) : path s.chart p (endpoint b) = (s.tag b).center p :=
  (s.cusp b).self_of_nhds.trans (congrArg _ (translateHeight_foot _))

lemma near_tip (b) :
    ∀ᶠ z in 𝓝 (p, (0 : ℝ)), path s.chart z.1 (z.2 + endpoint b) =
      path (s.tag b).chart z.1 z.2 := by
  have t : Tendsto (fun z => z.2 + endpoint b) (𝓝 (p, (0 : ℝ))) (𝓝 (endpoint b)) := by
    simpa using! (continuous_snd.add (continuous_const (y := endpoint b))).continuousAt
      (x := (p, (0 : ℝ))) |>.tendsto
  filter_upwards [((core_near _ _).comp
    (continuous_fst.continuousAt.tendsto.prodMk_nhds t)).eventually (s.cusp b)]
    with ⟨q, u⟩ e
  exact e.trans (congrArg ((s.tag b).chart q)
    ((translateHeight_axisPoint _ _).trans (congrArg axisPoint (add_neg_cancel_right _ _))))

lemma image_tip (b) :
    ∀ᶠ u in 𝓝 (0 : ℝ), u ∈ side b → path (s.tag b).chart p u ∈ s.image :=
  (((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (s.near_tip b)).and
    (side_endpoint b)).mono fun _ e hu => ⟨_, e.2 hu, e.1⟩

lemma image_meet (t : A.Piece T p) (e : s.tag b = t.tag b) :
    (s.image ∩ t.image).Nonempty := by
  obtain ⟨u, hu, hs, ht⟩ :=
    ((side_freq b).and_eventually ((s.image_tip b).and (t.image_tip b))).exists
  rw [e] at hs
  exact ⟨_, hs hu, ht hu⟩

lemma orientedChart (h : A.AdmissibleCover T p) {u} (hu : u ∈ ClosedBand) :
    OrientedChart X s.chart p (axisPoint u) := by
  rcases interval_cases hu with a|⟨b,rfl⟩
  · exact (s.clear _ a).orientedChart
  let k := s.tag b
  have g : OrientedChart X k.chart p (translateHeight (-endpoint b) (axisPoint (endpoint b))) :=
    (translateHeight_foot _).symm ▸ (h.good _ (s.mem b)).orientedChart
  exact (g.pre (regularTransition_translateHeight _)).congr
    (EventuallyEq.symm (s.cusp b))

lemma path_continuous (h : A.AdmissibleCover T p) : ContinuousOn (path s.chart p) ClosedBand :=
  fun _ hu => ((s.orientedChart h hu).plot.tendsto.comp
    (tendsto_const_nhds.prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds tendsto_id))).mono_left nhdsWithin_le_nhds

lemma near_image {x} (hx : x ∈ s.image) :
    ∀ᶠ z in 𝓝 (p, x), z ∈ A.support → z.2 ∈ path s.chart z.1 '' Band := by
  obtain ⟨t, ht, rfl⟩ := hx
  have g := s.clear _ ht
  apply g.orientedChart.plot.lift g.orientedChart.localDiffeoAt
  filter_upwards [g.isAdapted, continuous_snd.snd.continuousAt.eventually
    (isOpen_Ioo.mem_nhds ht)] with ⟨q, u, v⟩ w hv hk
  obtain rfl : u = 0 := w.2.2.mp hk
  exact ⟨_, hv, rfl⟩

lemma image_mem {x} (hx : x ∈ s.image) : (p, x) ∈ A.support ∧ x ∉ mark T p :=
  let ⟨_, hu, e⟩ := hx
  e ▸ And.intro (s.clear _ hu).mem (s.avoids _ hu)

lemma image_sub (t : A.Piece T p) (h : A.AdmissibleCover T p)
    (e : (s.image ∩ t.image).Nonempty) : s.image ⊆ t.image := by
  obtain ⟨x, hx, tx⟩ := e
  have pr : IsPreconnected s.image :=
    isPreconnected_Ioo.image _ ((s.path_continuous h).mono Ioo_subset_Icc_self)
  have cl : IsClosed (path t.chart p '' ClosedBand) :=
    (isCompact_Icc.image_of_continuousOn (t.path_continuous h)).isClosed
  intro y hy
  refine (pr.induction₂ (fun x y => x ∈ t.image ↔ y ∈ t.image) ?_
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) hx hy).mp tx
  intro z hz
  by_cases m : z ∈ path t.chart p '' ClosedBand
  · have tm : z ∈ t.image := by
      obtain ⟨u, hu, rfl⟩ := m
      rcases interval_cases hu with bu|⟨b,rfl⟩
      · exact ⟨_, bu, rfl⟩
      exact ((s.image_mem hz).2 ⟨_, t.mem b, (t.tip b).symm⟩).elim
    filter_upwards [((tendsto_const_nhds.prodMk_nhds
      (tendsto_id.mono_left nhdsWithin_le_nhds)).eventually (t.near_image tm)),
      self_mem_nhdsWithin] with x e hx
    exact iff_of_true tm (e (s.image_mem hx).1)
  · have sub : t.image ⊆ path t.chart p '' ClosedBand := image_mono Ioo_subset_Icc_self
    filter_upwards [mem_nhdsWithin_of_mem_nhds (cl.isOpen_compl.mem_nhds m)]
      with x mx
    exact iff_of_false (fun e => m (sub e)) (fun e => mx (sub e))

lemma image_eq (t : A.Piece T p) (h : A.AdmissibleCover T p)
    (e : (s.image ∩ t.image).Nonempty) : s.image = t.image :=
  Subset.antisymm (s.image_sub t h e) (t.image_sub s h (inter_comm _ _ ▸ e))

end Piece

structure ArcPartition (A : ArcLocus P X) (T : Set (ArcGerm P X)) (p : P) where
  admissible : A.AdmissibleCover T p
  net : Set (A.Piece T p)
  unique : ∀ s ∈ net, ∀ t ∈ net, (s.image ∩ t.image).Nonempty → s = t
  hits : ∀ x, (p, x) ∈ A.support → x ∉ mark T p → ∃ s ∈ net, x ∈ s.image

lemma Covers.arcPartition (h : A.Covers T p) (r : A.AdmissibleCover T p) :
    Nonempty (A.ArcPartition T p) := by
  choose e pe using show ∀ b : range (Piece.image (A := A) (T := T) (p := p)),
    ∃ s : A.Piece T p, s.image = b.1
    from fun b => b.property
  refine ⟨⟨r, range e, ?_, ?_⟩⟩
  · rintro _ ⟨b, rfl⟩ _ ⟨d, rfl⟩ m
    exact congrArg e (Subtype.ext ((pe b).symm.trans
      (((e b).image_eq (e d) r m).trans (pe d))))
  intro x hx nx
  obtain ⟨s, hs⟩ := h x hx nx
  exact ⟨_, mem_range_self ⟨_, s, rfl⟩, by rw [pe]; exact hs⟩

namespace ArcPartition

variable (N : A.ArcPartition T p)

lemma tag_inj (b : Bool) : InjOn (fun s => s.tag b) N.net :=
  fun s hs t ht e => N.unique s hs t ht (s.image_meet t e)

lemma finite : N.net.Finite :=
  Set.Finite.of_finite_image
    (N.admissible.finite.subset (image_subset_iff.mpr fun s _ => s.mem false))
    (N.tag_inj false)

include N in
lemma arcGerm_collision {s : A.Piece T p} {t} (hu : t ∈ ClosedBand)
    (m : k ∈ T)
    {B : Type*} {l : Filter B} {q : B → P} {z w : B → PortCoordinates}
    (hq : Tendsto q l (𝓝 p)) (hz : Tendsto z l (𝓝 (axisPoint t))) (hw : Tendsto w l (𝓝 0)) :
    ∀ᶠ i in l, (z i).2 ∈ Band → s.chart (q i) (z i) = k.chart (q i) (w i) →
      ∃ b, s.tag b = k ∧ (w i).2 ∈ side b := by
  have g := (N.admissible.good k m).orientedChart
  by_cases e : path s.chart p t = k.center p
  case neg =>
    have hs := s.orientedChart N.admissible hu
    by_contra! he
    exact e (tendsto_nhds_unique_of_frequently_eq (hs.plot.tendsto.comp (hq.prodMk_nhds hz))
      (g.plot.tendsto.comp (hq.prodMk_nhds hw)) (he.mono fun i a => a.2.1))
  rcases interval_cases hu with a|⟨b,rfl⟩
  · exact (s.avoids t a ⟨k, m, e.symm⟩).elim
  obtain rfl := N.admissible.sep (s.mem b) m ((s.tip b).symm.trans e)
  have t :=
    ((regularTransition_translateHeight (-endpoint b) (p := p) (t := endpoint b)).plot.tendsto.comp
    (hq.prodMk_nhds hz))
  rw [translateHeight_foot] at t
  filter_upwards [(hq.prodMk_nhds hz).eventually (s.cusp b),
    g.plot.eventually_inj g.localDiffeoAt hq hw t] with i a c hi e
  refine ⟨b, rfl, ?_⟩
  rw [c (e.symm.trans a)]
  exact endpoint_side _ hi

lemma uniform {C D : Type*} [TopologicalSpace C] [TopologicalSpace D]
    {c : C} {s : Set D} (ks : IsCompact s) {F : C → D → Prop}
    (h : ∀ d ∈ s, ∀ᶠ z in 𝓝 (c, d), F z.1 z.2) :
    ∀ᶠ y in 𝓝 c, ∀ d ∈ s, F y d := by
  let U := {z : C × D | F z.1 z.2}
  obtain ⟨u, v, ou, _, cu, sv, e⟩ := generalized_tube_lemma
    (isCompact_singleton (x := c)) ks (isOpen_interior (s := U)) (by
      rintro ⟨x, d⟩ ⟨(rfl : x = c), hd⟩
      exact mem_interior_iff_mem_nhds.mpr (h _ hd))
  exact (ou.eventually_mem (cu (mem_singleton c))).mono
    fun x a y b => show (x, y) ∈ U from interior_subset (e ⟨a, sv b⟩)

lemma incident (m : k ∈ T) {b : Bool} (hb : b ∈ k.sides) :
    ∃ s ∈ N.net, s.tag b = k := by
  have g := N.admissible.good k m
  have e : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ s ∈ N.net, ∀ t ∈ ClosedBand, t ∈ Band →
      path s.chart p t = path k.chart p u → ∃ d, s.tag d = k ∧ u ∈ side d :=
    (eventually_all_finite N.finite).mpr fun s _ =>
      uniform isCompact_Icc fun t ht => N.arcGerm_collision (s := s) (l := 𝓝 ((0 : ℝ), t)) ht m tendsto_const_nhds
        (tendsto_const_nhds.prodMk_nhds continuous_snd.continuousAt)
        (tendsto_const_nhds.prodMk_nhds continuous_fst.continuousAt)
  have su : Tendsto axisPoint (𝓝 0) (𝓝 0) := tendsto_const_nhds.prodMk_nhds tendsto_id
  have cp : Tendsto (path k.chart p) (𝓝 0) (𝓝 (k.center p)) :=
    g.orientedChart.plot.tendsto.comp (tendsto_const_nhds.prodMk_nhds su)
  have w :
      ∀ᶠ u in 𝓝 (0 : ℝ), u ∈ side b → (p, path k.chart p u) ∈ A.support ∧ path k.chart p u ∉
        mark T p := by
    have f : IsClosed (mark T p \ {k.center p}) := (mark_finite N.admissible.finite).sdiff.isClosed
    filter_upwards [(tendsto_const_nhds.prodMk_nhds su).eventually g.chart,
      cp.eventually (f.isOpen_compl.eventually_mem (by simp)),
      g.orientedChart.plot.eventually_inj g.orientedChart.localDiffeoAt tendsto_const_nhds su tendsto_const_nhds]
      with u hu h f bu
    exact ⟨hu.mpr ⟨rfl, Or.inr ⟨_, hb, bu⟩⟩, fun a =>
      h ⟨a, fun e => side_ne bu (congrArg Prod.snd (f e))⟩⟩
  obtain ⟨u, bu, hu, eu⟩ := ((side_freq b).and_eventually (w.and e)).exists
  obtain ⟨s, ns, t, bt, f⟩ := N.hits _ (hu bu).1 (hu bu).2
  obtain ⟨d, r, j⟩ := eu s ns t (Ioo_subset_Icc_self bt) bt f
  exact ⟨s, ns, side_unique j bu ▸ r⟩

def Covered (N : A.ArcPartition T p) (z : P × X.X) :=
  z.2 ∈ mark T z.1 ∨ ∃ s ∈ N.net, z.2 ∈ path s.chart z.1 '' Band

lemma cover_near {x} (hx : (p, x) ∈ A.support) :
    ∀ᶠ z in 𝓝 (p, x), z ∈ A.support → N.Covered z := by
  by_cases m : x ∈ mark T p
  case neg =>
    obtain ⟨s, ms, a⟩ := N.hits x hx m
    exact (s.near_image a).mono fun _ e hk => Or.inr ⟨s, ms, e hk⟩
  obtain ⟨k, m, rfl⟩ := m
  have i : ∀ᶠ z in 𝓝 (p, (0 : ℝ)), ∀ b ∈ k.sides, z.2 ∈ side b →
      N.Covered (z.1, path k.chart z.1 z.2) := by
    refine (eventually_all_finite (toFinite _)).mpr fun b hb => ?_
    obtain ⟨s, ms, rfl⟩ := N.incident m hb
    filter_upwards [continuous_snd.continuousAt.eventually (side_endpoint b), s.near_tip b]
      with z a e hz
    exact Or.inr ⟨s, ms, _, a hz, e⟩
  have g := N.admissible.good k m
  apply g.orientedChart.plot.lift g.orientedChart.localDiffeoAt
  filter_upwards [(flat_near p 0).eventually i, g.chart]
    with ⟨q, u, t⟩ e c hk
  obtain ⟨(rfl : u = 0),(rfl : t = 0)|⟨b,hb,bt⟩⟩ := c.mp hk
  · exact Or.inl ⟨k, m, rfl⟩
  exact e b hb bt

lemma cover : ∀ᶠ q in 𝓝 p, ∀ x, (q, x) ∈ A.support → N.Covered (q, x) := by
  have h : ∀ᶠ q in 𝓝 p, ∀ x ∈ Prod.snd '' A.support, (q, x) ∈ A.support → N.Covered (q, x) :=
    uniform (N.admissible.compact.image continuous_snd) fun x _ => by
      by_cases hx : (p, x) ∈ A.support
      · exact N.cover_near hx
      exact (N.admissible.compact.isClosed.isOpen_compl.eventually_mem hx).mono
        fun _ a b => (a b).elim
  exact h.mono fun _ e x hx => e x ⟨_, hx, rfl⟩ hx

lemma collision {s r} (ms : s ∈ N.net) (mr : r ∈ N.net)
    {t u} (ht : t ∈ ClosedBand) (hu : u ∈ ClosedBand)
    {B : Type*} {l : Filter B} {q : B → P} {z w : B → PortCoordinates}
    (hq : Tendsto q l (𝓝 p)) (hz : Tendsto z l (𝓝 (axisPoint t)))
    (hw : Tendsto w l (𝓝 (axisPoint u))) :
    ∀ᶠ i in l, (z i).2 ∈ Band → (w i).2 ∈ Band →
      s.chart (q i) (z i) = r.chart (q i) (w i) → s = r ∧ z i = w i := by
  by_contra! he
  have g := s.orientedChart N.admissible ht
  have eq : path s.chart p t = path r.chart p u :=
    tendsto_nhds_unique_of_frequently_eq (g.plot.tendsto.comp (hq.prodMk_nhds hz))
      ((r.orientedChart N.admissible hu).plot.tendsto.comp (hq.prodMk_nhds hw))
      (he.mono fun i a => a.2.2.1)
  obtain rfl : s = r := by
    rcases interval_cases ht with a|⟨b,rfl⟩
    · rcases interval_cases hu with d|⟨b,rfl⟩
      · exact N.unique _ ms _ mr ⟨_, ⟨_, a, eq⟩, _, d, rfl⟩
      exact (s.avoids t a ⟨_, r.mem b, (eq.trans (r.tip b)).symm⟩).elim
    have t :=
      ((regularTransition_translateHeight (-endpoint b) (p := p)
            (t := endpoint b)).plot.tendsto.comp
      (hq.prodMk_nhds hz))
    rw [translateHeight_foot] at t
    have col := N.arcGerm_collision (s := r) hu (s.mem b) hq hw t
    obtain ⟨i, ⟨bz, bw, e, _⟩, a, c⟩ := (he.and_eventually (col.and
      ((hq.prodMk_nhds hz).eventually (s.cusp b)))).exists
    obtain ⟨d, ed, td⟩ := a bw (e.symm.trans c)
    obtain rfl := side_unique (endpoint_side b bz) td
    exact N.tag_inj b ms mr ed.symm
  obtain rfl := s.inj ht hu eq
  obtain ⟨i, ⟨_, _, e, n⟩, j⟩ :=
    (he.and_eventually (g.plot.eventually_inj g.localDiffeoAt hq hz hw)).exists
  exact n rfl (j e)

lemma eventually_oriented {s} (_ms : s ∈ N.net) {t} (ht : t ∈ ClosedBand) :
    ∀ᶠ z in 𝓝 (p, axisPoint t), OrientedChart X s.chart z.1 z.2 ∧
      (z.2.2 ∈ Band → A.IsAdapted s.weight s.chart z) := by
  have g := s.orientedChart N.admissible ht
  apply g.near.and
  rcases interval_cases ht with a|⟨b,rfl⟩
  · exact (s.clear t a).isAdapted.mono fun _ j _ => j
  have h := N.admissible.good _ (s.mem b)
  have j := regularTransition_translateHeight (-endpoint b) (p := p) (t := endpoint b)
  have t := j.plot.tendsto_graph
  rw [translateHeight_foot] at t
  rw [← s.color b]
  filter_upwards [eventually_eventually_nhds.mpr (s.cusp b),
    t.eventually (h.orientedChart.near.and h.isAdapted), j.matchesAxis] with ⟨q, v⟩ e ⟨g, u⟩ r hv
  obtain ⟨m, w, l⟩ := u ⟨_, s.side_mem b, endpoint_side b hv⟩
  unfold IsAdapted
  rw [e.self_of_nhds]
  exact ⟨m, matchesAxis_congr (f := fun q => (s.tag b).chart q ∘ translateHeight (-endpoint b))
      (EventuallyEq.symm e) (r g w), l⟩

structure Sleeves (N : A.ArcPartition T p) (U : Set Plane) (q : P) : Prop where
  isAdapted : ∀ s ∈ N.net, ∀ z ∈ U ×ˢ Band, OrientedChart X s.chart q z ∧ A.IsAdapted s.weight s.chart (q, z)
  pair : ∀ s ∈ N.net, ∀ r ∈ N.net, ∀ z ∈ U ×ˢ Band, ∀ w ∈ U ×ˢ Band,
    s.chart q z = r.chart q w → s = r ∧ z = w
  cover : ∀ x, (q, x) ∈ A.support → N.Covered (q, x)

lemma sleeves : ∃ U ∈ 𝓝 (0 : Plane), ∀ᶠ q in 𝓝 p, N.Sleeves U q := by
  have wet : ∀ᶠ z in 𝓝 (p, (0 : Plane)), ∀ s ∈ N.net, ∀ t ∈ ClosedBand,
      OrientedChart X s.chart z.1 (z.2, t) ∧ (t ∈ Band → A.IsAdapted s.weight s.chart (z.1, z.2, t)) :=
    (eventually_all_finite N.finite).mpr fun s m =>
      uniform isCompact_Icc fun t ht =>
        ((continuous_fst.fst.prodMk (continuous_fst.snd.prodMk
          continuous_snd)).continuousAt (x := ((p, (0 : Plane)), t))).eventually (N.eventually_oriented m ht)
  have pair : ∀ᶠ z in 𝓝 (p, (0 : Plane), (0 : Plane)), ∀ s ∈ N.net, ∀ r ∈ N.net,
      ∀ t ∈ ClosedBand ×ˢ ClosedBand, t.1 ∈ Band → t.2 ∈ Band →
      s.chart z.1 (z.2.1, t.1) = r.chart z.1 (z.2.2, t.2) →
      s = r ∧ (z.2.1, t.1) = (z.2.2, t.2) :=
    (eventually_all_finite N.finite).mpr fun s m =>
    (eventually_all_finite N.finite).mpr fun r n =>
      uniform (isCompact_Icc.prod isCompact_Icc) fun t ht =>
        N.collision (l := 𝓝 ((p, (0 : Plane), (0 : Plane)), t)) m n ht.1 ht.2 continuous_fst.fst.continuousAt
          (continuous_fst.snd.fst.prodMk continuous_snd.fst).continuousAt
          (continuous_fst.snd.snd.prodMk continuous_snd.snd).continuousAt
  obtain ⟨v, hv, u, hu, e⟩ := mem_nhds_prod_iff.mp wet
  obtain ⟨w, hw, b, hb, f⟩ := mem_nhds_prod_iff.mp pair
  obtain ⟨i, hi, j, hj, k⟩ := mem_nhds_prod_iff.mp hb
  refine ⟨_, inter_mem hu (inter_mem hi hj), ?_⟩
  filter_upwards [hv, hw, N.cover] with q vq wq cq
  refine ⟨?_, ?_, cq⟩
  · intro s m z hz
    obtain ⟨a, d⟩ := e (a := (q, z.1)) ⟨vq, hz.1.1⟩ _ m z.2 (Ioo_subset_Icc_self hz.2)
    exact ⟨a, d hz.2⟩
  intro s m r n x hx y hy
  exact f (a := (q, x.1, y.1)) ⟨wq, k ⟨hx.1.2.1, hy.1.2.2⟩⟩ _ m _ n (x.2, y.2)
    ⟨Ioo_subset_Icc_self hx.2, Ioo_subset_Icc_self hy.2⟩ hx.2 hy.2

end ArcPartition

lemma AdmissibleCover.tile (h : A.AdmissibleCover S p) (hb : bad.Finite) :
    ∃ T, A.Extends S T p bad ∧ Nonempty (A.ArcPartition T p) :=
  let ⟨T, e, r⟩ := h.covers hb
  ⟨T, e, r.arcPartition e.admissible⟩

end ArcLocus
end ArcSubdivision

end

end OAI.Geometry.Skein.WeightedTangle
