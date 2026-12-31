module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryCausalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryFace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall.BoundaryCausalShort
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.InnerEndWallGeoAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.InnerEndWallGeo
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyGeoAngle
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall.BoundaryRim

/-!
# Future and past in a development

The argument `Cauchy.gh` of `Lor.Global.API` applies also in the
presence of a timelike boundary. We give the remaining details for
this case.

The other main ingredient here is lifting causal geodesics of the wall
(the marked Einstein cylinder). Even without global injectivity of
the marking, there is a unique maximal continuous lift through any
marked point; and it has no endpoint. Thus on a development
it hits the initial disk, specifically at the rim of that disk.
From here we get global injectivity by the vertical lifts, and
causal convexity in the cylinder by the slanted ones.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall

set_option autoImplicit false

@[expose] public section

section

open Lor Set Filter
open scoped Topology

variable {M : Mfd 4}

/-- The hypotheses needed below for a Cauchy set with boundary. -/
structure Split (g : Lor M) (U S : Set M) : Prop where
  reg : g.GoodOn U
  loc : IsLocallyClosed U
  cauchy : g.Cauchy U S
  left {x y} : g.Chron U x y → ∀ᶠ z in 𝓝[U] x, g.Chron U z y
  right {x y} : g.Chron U x y → ∀ᶠ z in 𝓝[U] y, g.Chron U x z
  line {x} : x ∈ U → ∃ p, g.Line U p ∧ p 0 = x ∧ ∀ ⦃a b⦄, a < b → g.Chron U (p a) (p b)

variable {g : Lor M} {U S K V : Set M} {x y : M}

namespace Split

variable (h : Split g U S)
include h

lemma tri (hx : x ∈ U) : x ∈ S ∨ x ∈ g.chronPast U S ∨ x ∈ g.chronFuture U S := by
  obtain ⟨p, hp, rfl, c⟩ := h.line hx
  obtain ⟨t, ht⟩ := h.cauchy.meets hp
  rcases lt_trichotomy 0 t with i | rfl | i
  · exact .inr (.inl ⟨_, ht, c i⟩)
  · exact .inl ht
  · exact .inr (.inr ⟨_, ht, c i⟩)

variable [PathTheory]

lemma pf (hx : x ∈ U) : x ∈ g.past U S ∨ x ∈ g.future U S :=
  (h.tri hx).elim (fun e => .inl (subset_past h.cauchy.subset e))
    fun q => q.imp (fun i => h.reg.chronPast_subset_past i) fun i => h.reg.chronFuture_subset_future i

lemma past_diff : g.past U S = U \ g.chronFuture U S := by
  ext x
  refine ⟨fun xp => ⟨past_subset xp, h.cauchy.acausal.not_mem_chronFuture h.reg xp⟩, ?_⟩
  rintro ⟨hx, n⟩
  rcases h.tri hx with i | i | i
  · exact subset_past h.cauchy.subset i
  · exact h.reg.chronPast_subset_past i
  · exact (n i).elim

lemma past_union : g.past U S = S ∪ g.chronPast U S := by
  refine Subset.antisymm ?_ (union_subset (subset_past h.cauchy.subset)
    h.reg.chronPast_subset_past)
  rw [h.past_diff]
  exact fun _ xp => (h.tri xp.1).imp id fun i => i.resolve_right xp.2

lemma past_closed : closure (g.past U S) ∩ U ⊆ g.past U S := by
  rintro x ⟨cl, hx⟩
  rw [h.past_diff]
  refine ⟨hx, ?_⟩
  rintro ⟨y, hy, yx⟩
  have := mem_closure_iff_nhdsWithin_neBot.mp cl
  obtain ⟨z, yz, zp⟩ :=
    (((h.right yx).filter_mono (nhdsWithin_mono x (past_subset (g := g) (S := S)))).and
      self_mem_nhdsWithin).exists
  exact h.cauchy.acausal.not_mem_chronFuture h.reg zp ⟨_, hy, yz⟩

lemma compact_past (ck : IsCompact K) (ku : K ⊆ U) : IsCompact (K ∩ g.past U S) := by
  have e : K ∩ g.past U S = K ∩ closure (g.past U S) :=
    Subset.antisymm (inter_subset_inter_right _ subset_closure)
      fun _ i => ⟨i.1, h.past_closed ⟨i.2, ku i.1⟩⟩
  rw [e]
  exact ck.inter_right isClosed_closure

lemma loc_past : IsLocallyClosed (g.past U S) := by
  obtain ⟨A, B, ha, hb, e⟩ := h.loc
  refine ⟨_, _, ha, hb.inter (isClosed_closure (s := g.past U S)), ?_⟩
  rw [← inter_assoc, ← e, inter_comm]
  exact Subset.antisymm (subset_inter subset_closure past_subset) h.past_closed

omit [PathTheory] in
lemma conn_past (cs : IsConnected S) : IsConnected (g.past U S) := by
  have sub := subset_past h.cauchy.subset (g := g)
  obtain ⟨x, hx⟩ := cs.nonempty
  refine ⟨⟨x, sub hx⟩, isPreconnected_of_forall x ?_⟩
  rintro y ⟨z, hz, p, hp, m, rfl, rfl⟩
  have f := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have l := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  refine ⟨S ∪ p '' Icc 0 1, union_subset sub ?_, .inl hx, .inr ⟨_, f, rfl⟩,
    cs.isPreconnected.union' ⟨_, hz, _, l, rfl⟩ (isPreconnected_Icc.image p hp.continuousOn)⟩
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨_, hz, hp.causal_of_le m ht.2 (Icc_subset_Icc ht.1 le_rfl)⟩

variable [LimitAPI]

lemma reverse : Split g.reverse U S where
  reg := PathTheory.good_reverse h.reg
  loc := h.loc
  cauchy := h.cauchy.reverse
  left c := (h.right c.of_reverse).mono fun _ k => k.reverse
  right c := (h.left c.of_reverse).mono fun _ k => k.reverse
  line hx := by
    obtain ⟨p, hp, e, c⟩ := h.line hx
    exact ⟨_, hp.reverse, by simpa only [neg_zero], fun _ _ i => (c (neg_lt_neg i)).reverse⟩

lemma future_diff : g.future U S = U \ g.chronPast U S := by
  simpa only [reverse_past, reverse_chronFuture] using h.reverse.past_diff

lemma future_union : g.future U S = S ∪ g.chronFuture U S := by
  simpa only [reverse_past, reverse_chronPast] using h.reverse.past_union

lemma conn_future (cs : IsConnected S) : IsConnected (g.future U S) := by
  rw [← reverse_past]; exact h.reverse.conn_past cs

lemma conn (cs : IsConnected S) : IsConnected U := by
  have e : g.past U S ∪ g.future U S = U :=
    Subset.antisymm (union_subset past_subset future_subset) fun _ hx => h.pf hx
  obtain ⟨x, hx⟩ := cs.nonempty
  rw [← e]
  exact IsConnected.union
    ⟨x, subset_past h.cauchy.subset hx, subset_future h.cauchy.subset hx⟩
    (h.conn_past cs) (h.conn_future cs)

lemma extend {p} (hp : g.Ray U p) :
    ∃ q, g.Line U q ∧ EqOn q p (Ici 0) := by
  obtain ⟨r, hr, e, -⟩ := h.reverse.line hp.zero_mem
  obtain ⟨q, hq, eq, -⟩ := hp.glue hr.ray e.symm
  exact ⟨q, hq, eq⟩

lemma out {p} (hp : g.Ray U p) : ∀ᶠ t in atTop, p t ∉ g.past U S := by
  obtain ⟨q, hq, eq⟩ := h.extend hp
  filter_upwards [eventually_ge_atTop 0,
    h.cauchy.acausal.eventually_chronFuture_line h.future_union.subset hq (h.cauchy.meets hq)]
    with t ht hf
  rw [← eq ht, h.past_diff]
  exact fun e => e.2 hf

lemma no_ray {p} : ¬ g.Ray (g.past U S) p := by
  intro hp
  have o := h.out (hp.of_closed past_subset h.past_closed)
  obtain ⟨t, hn, ht⟩ := (o.and (eventually_ge_atTop 0)).exists
  exact hn (hp.mapsTo ht)

lemma strong : g.StronglyCausal (g.past U S) :=
  fun _ hx => (h.reg.mono past_subset).strongAt_of_no_ray h.loc_past hx
    fun _ hp _ => h.no_ray hp

lemma shadow (ck : IsCompact K) (ku : K ⊆ U) :
    IsCompact (g.future U K ∩ g.past U S) := by
  rw [pastSet_past.future_inter past_subset]
  exact (h.reg.mono past_subset).isCompact_future_of_no_ray h.loc_past (h.compact_past ck ku)
    inter_subset_right fun _ hp _ => h.no_ray hp

lemma gh_compact (ck : IsCompact K) (ku : K ⊆ U) : g.GH K := by
  have reg := h.reg.mono ku
  refine StronglyCausal.gh_of_compact (fun _ hx => ?_) reg ck
  refine reg.strongAt_of_no_ray ck.isClosed.isLocallyClosed hx ?_
  intro p hp _
  have hu := hp.of_closed ku (fun _ i => ck.isClosed.closure_subset i.1)
  obtain ⟨a, ha⟩ := eventually_atTop.mp ((h.out hu).and (eventually_ge_atTop 0))
  have hc := h.reverse.compact_past ck ku
  have hs := h.reverse.strong.reverse
  rw [Lor.reverse_reverse] at hs
  refine (hs.mono inter_subset_right).not_ray hc
    ((hp.shift (ha a le_rfl).2).mono inter_subset_left ?_)
  intro t ht
  obtain ⟨hn, ge⟩ := ha (t + a) (le_add_of_nonneg_left ht)
  exact ⟨hp.mapsTo ge, reverse_past.symm.subset ((h.pf (hu.mapsTo ge)).resolve_left hn)⟩

lemma gh : g.GH U := by
  refine gh_of_subregions fun K ck ku => ?_
  have c := h.reverse.shadow ck ku
  rw [reverse_future, reverse_past] at c
  have d := (h.shadow ck ku).union c
  refine ⟨_, ?sub, h.gh_compact d ?sub, ?_⟩
  case sub =>
    exact union_subset (inter_subset_left.trans future_subset)
      (inter_subset_left.trans past_subset)
  rintro x ⟨xf, xp⟩
  exact (h.pf (future_subset xf)).imp (fun i => ⟨xf, i⟩) fun i => ⟨xp, i⟩

lemma line_through (c : g.Causal U x y) : ∃ p, g.Line U p ∧ p 0 = x ∧ p 1 = y := by
  obtain ⟨q, hq, rfl, -⟩ := h.line c.right_mem
  obtain ⟨r, hr, e, e'⟩ := hq.ray.prepend_causal c
  obtain ⟨p, hp, eq⟩ := h.extend hr
  refine ⟨p, hp, (eq self_mem_Ici).trans e, (eq (show 0 ≤ (1 : ℝ) from zero_le_one)).trans ?_⟩
  simpa only [sub_self] using e' self_mem_Ici

/-- Future of initial surface: if a causal pair ends in a smaller development
then so does it begin there. Restrict an endless line through both points
to the smaller development, and use that this restriction is forced to hit
the initial surface as well. -/
lemma smaller (c : g.Cauchy V S) (vu : V ⊆ U) (op : ∀ z ∈ V, V ∈ 𝓝[U] z)
    (xf : x ∈ g.future U S) (hy : y ∈ V) (xy : g.Causal U x y) : x ∈ V := by
  obtain ⟨p, hp, rfl, rfl⟩ := h.line_through xy
  obtain ⟨f, hf, e, ct, m⟩ := hp.restrict_line vu op hy
  obtain ⟨t, ht⟩ := c.meets hf
  change p (f t) ∈ S at ht
  rcases le_total 0 (f t) with a | a
  · exact c.subset (h.cauchy.acausal.mem_of_future_of_past xf ⟨_, ht, hp.causal a⟩)
  · have b : 0 ≤ f 0 := e.symm ▸ zero_le_one
    obtain ⟨u, -, he⟩ := intermediate_value_Icc (m.le_iff_le.mp (a.trans b))
      ct.continuousOn ⟨a, b⟩
    rw [← he]
    exact hf.mem u

/-- Near the initial surface the future is detected by any local clock.
Use GH to ensure passage from initial to a nearby future point is local. -/
lemma clock_pos {t : M → ℝ} (ht : g.TemporalAt t x)
    (cs : IsCompact S) (xs : x ∈ S) (hz : ∀ᶠ z in 𝓝[S] x, t z = 0) :
    ∀ᶠ y in 𝓝 x, y ∈ g.chronFuture U S → 0 < t y := by
  have su := h.cauchy.subset
  have xu := su xs
  obtain ⟨Z, zn, zero⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hz
  obtain ⟨T, tn, temp⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (ht.eventually h.reg xu)
  obtain ⟨D, dn, strong⟩ := h.gh.strong xu T tn
  obtain ⟨A, sub, op, xa⟩ := mem_nhds_iff.mp (inter_mem zn dn)
  have n : x ∉ closure (g.future U (S \ A)) := by
    intro cl
    obtain ⟨z, ⟨zs, zn⟩, c⟩ := h.gh.relClosed_future (cs.diff op) (sdiff_subset.trans su) ⟨xu, cl⟩
    exact zn ((h.cauchy.acausal.eq zs xs c).symm ▸ xa)
  filter_upwards [dn, isClosed_closure.isOpen_compl.mem_nhds n] with y yd yn
  rintro ⟨z, zs, c⟩
  have b := c.causal h.reg
  have za : z ∈ A := by
    by_contra hn
    exact yn (subset_closure ⟨z, ⟨zs, hn⟩, b⟩)
  have tz : t z = 0 := zero ⟨(sub za).1, zs⟩
  have by' : g.Causal (T ∩ U) z y :=
    b.restrict fun _ a b => ⟨strong (sub za).2 yd a b, b.left_mem⟩
  rw [← tz]
  refine by'.temporal_lt (h.reg.mono inter_subset_right) (fun _ i => temp i) fun e => ?_
  exact h.cauchy.acausal.not_chron h.reg zs (e ▸ zs) c

end Split

namespace Side

variable [PathTheory] {W : Wall M} {σ : SmoothBranching.V 3 → M} (h : Split W.h U (σ '' disk)) {t c : ℝ}
include h

lemma of_future (xf : x ∈ W.h.chronFuture U (σ '' disk)) (i : c < t) : W.Side U σ x t c := by
  have np := fun xp => h.cauchy.acausal.not_mem_chronFuture h.reg xp xf
  exact ⟨iff_of_true (h.reg.chronFuture_subset_future xf) i.le, iff_of_false np i.not_ge,
    iff_of_true xf i, iff_of_false (fun p => np (h.reg.chronPast_subset_past p)) (not_lt.mpr i.le),
    iff_of_false (fun m => np (subset_past h.cauchy.subset m)) i.ne'⟩

lemma of_past (xp : x ∈ W.h.chronPast U (σ '' disk)) (i : t < c) : W.Side U σ x t c := by
  have nf := fun xf => h.cauchy.acausal.not_mem_chronPast h.reg xf xp
  exact ⟨iff_of_false nf i.not_ge, iff_of_true (h.reg.chronPast_subset_past xp) i.le,
    iff_of_false (fun f => nf (h.reg.chronFuture_subset_future f)) (not_lt.mpr i.le),
    iff_of_true xp i, iff_of_false (fun m => nf (subset_future h.cauchy.subset m)) i.ne⟩

lemma of_mem (m : x ∈ σ '' disk) (i : t = c) : W.Side U σ x t c := by
  have p := subset_past h.cauchy.subset (g := W.h) m
  have f := subset_future h.cauchy.subset (g := W.h) m
  exact ⟨iff_of_true f i.ge, iff_of_true p i.le,
    iff_of_false (h.cauchy.acausal.not_mem_chronFuture h.reg p) (not_lt.mpr i.le),
    iff_of_false (h.cauchy.acausal.not_mem_chronPast h.reg f) (not_lt.mpr i.ge),
    iff_of_true m i⟩

lemma clock [LimitAPI] (s : W.Span σ) (ct : ContinuousOn σ disk) {q u}
    (hq : q ∈ disk) (k : W.Clock σ q u) :
    ∀ᶠ y in 𝓝[U] (σ q), W.Side U σ y (u y) 0 := by
  have m : σ q ∈ σ '' disk := ⟨_, hq, rfl⟩
  suffices ev : ∀ᶠ y in 𝓝 (σ q), y ∈ σ '' disk → u y = 0 by
    have ez : ∀ᶠ y in 𝓝[σ '' disk] (σ q), u y = 0 :=
      eventually_nhdsWithin_iff.mpr ev
    have c := s.compact.image_of_continuousOn ct
    have neg := h.reverse.clock_pos k.1.reverse c m
      (ez.mono fun _ e => neg_eq_zero.mpr e)
    rw [reverse_chronFuture] at neg
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [ev, h.clock_pos k.1 c m ez, neg] with y z p n hy
    rcases h.tri hy with i | i | i
    · exact of_mem h i (z i)
    · exact of_past h i (neg_pos.mp (n i))
    · exact of_future h i (p i)
  obtain ⟨A, sub, op, qa⟩ := mem_nhds_iff.mp k.2
  have ck := (s.compact.diff op).image_of_continuousOn (ct.mono sdiff_subset)
  have n : σ q ∉ σ '' (disk \ A) := by
    rintro ⟨v, ⟨hv, hn⟩, e⟩
    exact hn ((s.injOn hv hq e).symm ▸ qa)
  filter_upwards [ck.isClosed.isOpen_compl.mem_nhds n] with y yn
  rintro ⟨v, hv, rfl⟩
  apply sub
  by_contra hn
  exact yn ⟨_, ⟨hv, hn⟩, rfl⟩

end Side

end

section
open Lor Set Filter
open scoped ContDiff Topology

/-! ## Lifting cylinder curves -/

variable {M : Mfd 4}

structure CylLift (W : Wall M) (U : Set M) (c : ℝ → cyl)
    (p : ℝ → M) (I : Set ℝ) : Prop where
  op : IsOpen I
  ord : I.OrdConnected
  mem : MapsTo p I (W.face U)
  cont : ∀ t ∈ I, ContinuousAt p t
  mark : ∀ t ∈ I, W.mark (p t) = c t

variable {W : Wall M} {U : Set M} {k : ℕ∞ω} {c : ℝ → cyl}
variable {p q : ℝ → M} {I J : Set ℝ} {a : ℝ}

namespace CylLift

lemma lim (h : W.CylLift U c p I) (ha : a ∈ I) :
    Tendsto p (𝓝 a) (𝓝[W.face U] (p a)) :=
  tendsto_nhdsWithin_iff.mpr ⟨h.cont a ha,
    eventually_of_mem (h.op.mem_nhds ha) fun _ ht => h.mem ht⟩

lemma unique (hp : W.CylLift U c p I) (hq : W.CylLift U c q J)
    (w : W.Dirichlet k U) (ha : a ∈ I ∩ J) (e : p a = q a) :
    EqOn p q (I ∩ J) := by
  intro t ht
  refine ((hp.ord.inter hq.ord).isPreconnected.induction₂ (fun s t => p s = q s ↔ p t = q t)
    ?_ (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) ha ht).mp e
  intro s hs
  by_cases e : p s = q s
  · obtain ⟨A, ah, i⟩ := w.locally_inj (hp.mem hs.1)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hp.lim hs.1 ah),
      nhdsWithin_le_nhds (hq.lim hs.2 (e ▸ ah))] with u hu pu qu
    exact iff_of_true e (i pu qu ((hp.mark _ hu.1).trans (hq.mark _ hu.2).symm))
  · have ev : ∀ᶠ u in 𝓝 s, p u ≠ q u :=
      ((hp.cont _ hs.1).prodMk_nhds (hq.cont _ hs.2))
        (isClosed_diagonal.isOpen_compl.mem_nhds e)
    exact (ev.filter_mono nhdsWithin_le_nhds).mono fun _ hn => iff_of_false e hn

private lemma glue (ord : I.OrdConnected)
    (h : ∀ t ∈ I, ∃ q J, W.CylLift U c q J ∧ t ∈ J ∧ J ⊆ I ∧ EqOn p q J) :
    W.CylLift U c p I where
  op := isOpen_iff_mem_nhds.mpr fun t ht => by
    obtain ⟨_, _, s, hm, i, -⟩ := h t ht
    exact mem_of_superset (s.op.mem_nhds hm) i
  ord := ord
  mem := by
    intro t ht
    obtain ⟨_, _, s, hm, -, e⟩ := h t ht
    rw [e hm]
    exact s.mem hm
  cont t ht := by
    obtain ⟨_, _, s, hm, -, e⟩ := h t ht
    exact (s.cont _ hm).congr (eventually_of_mem (s.op.mem_nhds hm) fun _ hu => (e hu).symm)
  mark t ht := by
    obtain ⟨_, _, s, hm, -, e⟩ := h t ht
    rw [e hm]
    exact s.mark t hm

private lemma union (hp : W.CylLift U c p I) (hq : W.CylLift U c q J)
    (w : W.Dirichlet k U) (ha : a ∈ I ∩ J) (e : p a = q a) :
    ∃ r, W.CylLift U c r (I ∪ J) ∧ EqOn r p I := by
  classical
  let r t := if t ∈ I then p t else q t
  have rp : EqOn r p I := fun _ ht => ite_eq_left ht
  have rq : EqOn r q J := by
    intro t ht
    by_cases hi : t ∈ I
    · exact (rp hi).trans (hp.unique hq w ha e ⟨hi, ht⟩)
    exact ite_eq_right hi
  have pc := hp.ord.isPreconnected.union' ⟨_, ha⟩ hq.ord.isPreconnected
  refine ⟨_, glue pc.ordConnected ?_, rp⟩
  rintro t (hi | hj)
  · exact ⟨_, _, hp, hi, subset_union_left, rp⟩
  · exact ⟨_, _, hq, hj, subset_union_right, rq⟩

private lemma start (w : W.Dirichlet k U) (ct : Continuous c)
    {x : M} (hx : x ∈ W.face U) (ex : W.mark x = c a) :
    ∃ p I, W.CylLift U c p I ∧ a ∈ I ∧ p a = x := by
  obtain ⟨D, f, s, hm, e⟩ := w.through hx
  rw [ex] at hm e
  obtain ⟨l, r, mem, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((ct.continuousAt (x := a)) (s.isOpen.mem_nhds hm))
  exact ⟨f ∘ c, _, ⟨isOpen_Ioo, ordConnected_Ioo, fun _ ht => s.maps (sub ht),
    fun _ ht => ((s.cdAt (sub ht)).continuousAt).comp ct.continuousAt,
    fun _ ht => s.mark _ (sub ht)⟩, mem, e⟩

private lemma longest (w : W.Dirichlet k U) (ct : Continuous c)
    {x : M} (hx : x ∈ W.face U) (ex : W.mark x = c a) :
    ∃ p I, W.CylLift U c p I ∧ a ∈ I ∧ p a = x ∧
      ∀ q J, W.CylLift U c q J → a ∈ J → q a = x → J ⊆ I := by
  classical
  let D := {t | ∃ p I, W.CylLift U c p I ∧ a ∈ I ∧ p a = x ∧ t ∈ I}
  have h (t) (ht : t ∈ D) := (show ∃ p I, _ from ht)
  let r (t) := if ht : t ∈ D then (h t ht).choose t else x
  have sub p I (hp : W.CylLift U c p I) (ai : a ∈ I) (pa : p a = x) :
      I ⊆ D := fun _ ht => ⟨_, _, hp, ai, pa, ht⟩
  have eq p I (hp : W.CylLift U c p I) (ai : a ∈ I) (pa : p a = x) :
      EqOn r p I := by
    intro t ht
    have td := sub _ _ hp ai pa ht
    obtain ⟨_, hq, aj, qa, tj⟩ := (h t td).choose_spec
    exact (dite_eq_left td).trans (hq.unique hp w ⟨aj, ai⟩ (qa.trans pa.symm) ⟨tj, ht⟩)
  obtain ⟨_, _, hp, ai, pa⟩ := start w ct hx ex
  refine ⟨r, D, glue ?_ ?_, sub _ _ hp ai pa ai, (eq _ _ hp ai pa ai).trans pa, sub⟩
  · apply ordConnected_of_uIcc_subset_left (x := a)
    rintro t ⟨_, _, hp, ai, pa, ht⟩
    exact (hp.ord.uIcc_subset ai ht).trans (sub _ _ hp ai pa)
  · rintro t ⟨_, _, hp, ai, pa, ht⟩
    exact ⟨_, _, hp, ht, sub _ _ hp ai pa, eq _ _ hp ai pa⟩

/-- Lift maximally. A putative end would have to be on the wall,
and then a local lift extends through that point by uniqueness. -/
lemma endless (w : W.Dirichlet k U) (ct : Continuous c) (time : ∀ t, (c t).1 = t)
    {x : M} (hx : x ∈ W.face U) (ex : W.mark x = c a) :
    ∃ p I, W.CylLift U c p I ∧ a ∈ I ∧ p a = x ∧
      (∀ y ∈ U, ¬ Tendsto p (upperEnd I) (𝓝 y)) ∧
      (∀ y ∈ U, ¬ Tendsto p (lowerEnd I) (𝓝 y)) := by
  obtain ⟨p, I, hp, ai, rfl, max⟩ := longest w ct hx ex
  have ne : I.Nonempty := ⟨_, ai⟩
  have no_end {l : Filter ℝ} (hl : l = upperEnd I ∨ l = lowerEnd I)
      (y) (hy : y ∈ U) (lim : Tendsto p l (𝓝 y)) : False := by
    obtain ⟨nb, mem⟩ : l.NeBot ∧ ∀ᶠ t in l, t ∈ I := by
      rcases hl with rfl | rfl
      · exact ⟨upperEnd_neBot ne, upperEnd_mem I⟩
      · exact ⟨lowerEnd_neBot ne, lowerEnd_mem I⟩
    have yf : y ∈ W.face U := by
      have hz := (w.cdNear.cdAt hy).continuousAt.tendsto.comp lim
      exact ⟨hy, tendsto_nhds_unique hz (tendsto_const_nhds.congr'
        (mem.mono fun _ ht => (hp.mem ht).2.symm))⟩
    have lf : Tendsto p l (𝓝[W.face U] y) :=
      tendsto_nhdsWithin_iff.mpr ⟨lim, mem.mono fun _ h => hp.mem h⟩
    have lc : Tendsto c l (𝓝 (W.mark y)) :=
      ((w.cd_mark _ yf).1.tendsto.comp lf).congr' (mem.mono hp.mark)
    let b : ℝ := (W.mark y).1
    have lb : Tendsto id l (𝓝 b) := lc.fst_nhds.congr time
    obtain ⟨q, J, hq, bj, e⟩ :=
      start w ct yf (tendsto_nhds_unique lc (ct.continuousAt.tendsto.comp lb))
    obtain ⟨A, ah, hi⟩ := w.locally_inj yf
    obtain ⟨t, ⟨ti, tj⟩, ta, tb⟩ := ((mem.and (lb.eventually_mem (hq.op.mem_nhds bj))).and
      ((lf.eventually_mem ah).and
      (lb.eventually_mem ((hq.lim bj) (e.symm ▸ ah))))).exists
    obtain ⟨r, hr, e⟩ := hp.union hq w ⟨ti, tj⟩
      (hi ta tb ((hp.mark _ ti).trans (hq.mark _ tj).symm))
    have bi := max _ _ hr (.inl ai) (e ai) (.inr bj)
    obtain ⟨d, f, ⟨db, bf⟩, s⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hp.op.mem_nhds bi)
    rcases hl with rfl | rfl
    · obtain ⟨t, bt, tf⟩ := exists_between bf
      exact bt.not_ge (ge_of_tendsto lb (upperEnd_ge (s ⟨db.trans bt, tf⟩)))
    · obtain ⟨t, dt, tb⟩ := exists_between db
      exact tb.not_ge (le_of_tendsto lb (lowerEnd_ge (s ⟨dt, tb.trans bf⟩)))
  exact ⟨_, _, hp, ai, rfl, no_end (.inl rfl), no_end (.inr rfl)⟩

lemma velocity (hp : W.CylLift U c p I) (w : W.Dirichlet k U) (ha : a ∈ I)
    (hc : CdAt line cyl 1 c a) :
    CdAt line M 1 p a ∧
      (W.h.causal (p a) (vel M p a) ↔
        (Cone.ofSlice (cylMetric (c a))).causal (vel cyl c a)) ∧
      (W.h.time (p a) (vel M p a) ↔
        (Cone.ofSlice (cylMetric (c a))).time (vel cyl c a)) := by
  obtain ⟨D, f, s, mem⟩ := w.param_exists _ (hp.mem ha)
  have e : p =ᶠ[𝓝 a] f ∘ c := by
    filter_upwards [hp.lim ha ((s.relOpen w.toBasic).mem _ mem), hp.op.mem_nhds ha] with t mt ht
    rw [Function.comp_apply, ← hp.mark _ ht]
    exact (s.inv mt).2.symm
  have m : c a ∈ D := hp.mark _ ha ▸ (s.inv mem).1
  have hf := (s.cdAt m).of_le (le_trans (by decide : (1 : ℕ∞ω) ≤ 2) w.low)
  refine ⟨(hf.comp _ hc).congr_of_eventuallyEq e, ?_⟩
  rw [vel_congr e, e.self_of_nhds, vel_comp _ hf hc]
  exact ⟨s.causal_iff w.toBasic m _, s.time_iff w.toBasic m _⟩

end CylLift

/-- A causal path on the marked cylinder, using its own time as parameter. -/
structure Trail (c : ℝ → cyl) : Prop where
  cd : ∀ t, CdAt line cyl 1 c t
  causal : ∀ t, (Cone.ofSlice (cylMetric (c t))).causal (vel cyl c t)
  time : ∀ t, (c t).1 = t

def Trail.Fast (c : ℝ → cyl) : Prop :=
  ∀ t, (Cone.ofSlice (cylMetric (c t))).time (vel cyl c t)

lemma Trail.cont (h : Trail c) : Continuous c :=
  continuous_iff_continuousAt.mpr fun t => (h.cd t).continuousAt

variable [PathCalc]

lemma CylLift.causalOn (l : W.CylLift U c p I) (w : W.Dirichlet k U) (h : Trail c) :
    W.h.CausalOn p I :=
  .of_vel (fun _ ht => (l.velocity w ht (h.cd _)).1)
    fun _ ht => (l.velocity w ht (h.cd _)).2.1.mpr (h.causal _)

omit [PathCalc] in
lemma CylLift.timelikeOn (l : W.CylLift U c p I) (w : W.Dirichlet k U) (h : Trail c)
    (f : Trail.Fast c) : W.h.TimelikeOn p I :=
  .of_vel (fun _ ht => (l.velocity w ht (h.cd _)).1)
    fun _ ht => (l.velocity w ht (h.cd _)).2.2.mpr (f _)

variable {x y : M}

lemma Trail.pair (h : Trail c) (w : W.Good k U) (hx : x ∈ W.face U) (hy : y ∈ W.face U)
    {b : ℝ} (ex : W.mark x = c a) (ey : W.mark y = c b)
    (m : MapsTo c (Icc a b) (W.dom U)) :
    (a ≤ b → W.h.Causal (W.face U) x y) ∧
    (a < b → Trail.Fast c → W.h.Chron (W.face U) x y) := by
  have : Nonempty M := ⟨x⟩
  let f := W.param U
  have hf (t : ℝ) (ht : t ∈ Icc a b) : CdAt cyl M 1 f (c t) :=
    (w.isParam.cdAt (m ht)).of_le (le_trans (by decide) w.low)
  have ct : ∀ t ∈ Icc a b, CdAt line M 1 (f ∘ c) t := fun _ ht => (hf _ ht).comp _ (h.cd _)
  rw [← w.param_mark hx, ← w.param_mark hy, ex, ey]
  constructor
  · intro hab
    refine (CausalOn.of_vel ct ?_).causal hab (w.isParam.maps.comp m)
    intro t ht
    rw [vel_comp _ (hf _ ht) (h.cd t)]
    exact (w.isParam.causal_iff w.toBasic (m ht) _).mpr (h.causal t)
  · intro hab fast
    refine (TimelikeOn.of_vel ct ?_).chron hab (w.isParam.maps.comp m)
    intro t ht
    rw [vel_comp _ (hf _ ht) (h.cd t)]
    exact (w.isParam.time_iff w.toBasic (m ht) _).mpr (fast t)

variable [LimitAPI]

lemma Trail.hit (h : Trail c) (w : W.Dirichlet k U) {S}
    (s : W.h.Cauchy U S) (hx : x ∈ W.face U) (ex : W.mark x = c a) :
    ∃ p I, W.CylLift U c p I ∧ a ∈ I ∧ p a = x ∧ ∃ t ∈ I, p t ∈ S := by
  obtain ⟨p, I, l, ai, e, f, b⟩ := CylLift.endless w h.cont h.time hx ex
  obtain ⟨r, hr, -, m, -⟩ :=
    (l.causalOn w h).reparam_line l.ord (fun _ ht => (l.mem ht).1) ai f b
  obtain ⟨t, ht⟩ := s.meets hr
  exact ⟨_, _, l, ai, e, _, m.subset (mem_range_self t), ht⟩

lemma Trail.toLine (h : Trail c) (fast : Trail.Fast c) (w : W.Dirichlet k U)
    (hx : x ∈ W.face U) (ex : W.mark x = c a) :
    ∃ p, W.h.Line U p ∧ p 0 = x ∧ ∀ ⦃a b⦄, a < b → W.h.Chron U (p a) (p b) := by
  obtain ⟨p, I, l, ai, e, f, b⟩ := CylLift.endless w h.cont h.time hx ex
  have mem : MapsTo p I U := fun _ ht => (l.mem ht).1
  obtain ⟨r, hr, r0, m, -, mono⟩ := (l.causalOn w h).reparam_line l.ord mem ai f b
  have mi (t) : r t ∈ I := m.subset (mem_range_self t)
  refine ⟨_, hr, (congrArg p r0).trans e, fun _ _ lt => ?_⟩
  exact (l.timelikeOn w h fast).chron_of_lt mem (mono lt) (l.ord.out (mi _) (mi _))

end

section
open Lor Set Filter
open scoped Topology ContDiff

variable {M : Mfd 4} {W : Wall M} {k : ℕ∞ω} {U : Set M} {x y : M}
variable {c : ℝ → cyl} {a b : ℝ}

namespace Trail

private lemma fst (h : CdAt line cyl 1 c a) :
    HasDerivAt (fun t => (c t).1) (vel cyl c a 0) a := by
  have p := hasVelAt_line_iff.mp (h.hasVelAt le_rfl).fst
  rw [vprod_symm_fst] at p
  exact p

private lemma snd (h : CdAt line cyl 1 c a) :
    vel (sph 2) (fun t => (c t).2) a = sp (vel cyl c a) := by
  rw [(h.hasVelAt le_rfl).snd.vel]
  funext i
  rw [vprod_symm_snd]
  fin_cases i <;> rfl

lemma cyl_of_vel (hab : a ≤ b) (ct : ContinuousOn c (Icc a b))
    (v : ∀ t ∈ Ioo a b, CdAt line cyl 1 c t ∧
      (Cone.ofSlice (cylMetric (c t))).causal (vel cyl c t)) : cylLE (c a) (c b) := by
  refine sph.angle_le (γ := fun t => (c t).2) (τ := fun t => (c t).1) hab ct.snd ct.fst
    (fun t ht => (v t ht).1.snd) (fun t ht => (fst (v t ht).1).differentiableAt) ?_
  intro t ht
  dsimp only
  obtain ⟨d, ca⟩ := v t ht
  obtain ⟨n, p⟩ := (sliced_cylMetric _).causal_iff.mp ca
  rw [snd d, (fst d).deriv]
  rw [bil_cylMetric] at n
  exact Real.sqrt_le_iff.mpr ⟨p, by rw [sq]; exact sub_nonpos.mp (by rw [sub_eq_neg_add]; exact n)⟩

lemma le (h : Trail c) (hab : a ≤ b) : cylLE (c a) (c b) :=
  cyl_of_vel hab h.cont.continuousOn fun t _ => ⟨h.cd t, h.causal t⟩

private lemma of_speed {γ : ℝ → sph 2} (d : Cd line (sph 2) 1 γ)
    {s : ℝ} (hs : s ≤ 1) (speed : ∀ t,
      bil (sph.round (γ t)) (vel (sph 2) γ t) (vel (sph 2) γ t) = s) :
    Trail (fun t => (t, γ t)) ∧ (s < 1 → Trail.Fast (fun t => (t, γ t))) := by
  let c := fun t => (t, γ t)
  have cd (t) : CdAt line cyl 1 c t := (reg_line t).prodMk (d t)
  have e (t) : vel cyl c t 0 = 1 := (fst (cd t)).unique (hasDerivAt_id t)
  have b (t) : bil (cylMetric (c t)) (vel cyl c t) (vel cyl c t) = s - 1 := by
    rw [bil_cylMetric, ← snd (cd t), e, one_mul]
    exact congrArg (-1 + ·) (speed t) |>.trans (sub_eq_neg_add _ _).symm
  exact ⟨⟨cd, fun t => (sliced_cylMetric (c t)).causal_iff.mpr
    ⟨(b t).trans_le (sub_nonpos.mpr hs), (e t).ge.trans' zero_le_one⟩, fun _ => rfl⟩,
    fun h t => ⟨(b t).trans_lt (sub_neg.mpr h), zero_lt_one.trans_eq (e t).symm⟩⟩

lemma vert (q : sph 2) : Trail (fun t => (t, q)) ∧ Trail.Fast (fun t => (t, q)) := by
  obtain ⟨h, f⟩ := of_speed (γ := fun _ => q) cd_const zero_le_one (fun t => by
    rw [hasVelAt_const.vel, bil_zero_left])
  exact ⟨h, f zero_lt_one⟩

/-- Join any cylindrically causal pair by an arc of constant angular speed. -/
lemma between {z w : cyl} (hle : cylLE z w) :
    z.1 ≤ w.1 ∧ ∃ c, Trail c ∧ c z.1 = z ∧ c w.1 = w ∧
      (cylLT z w → z.1 < w.1 ∧ Trail.Fast c) := by
  let d := sph.angle z.2 w.2
  have d0 : 0 ≤ d := sph.angle_nonneg _ _
  change d ≤ _ at hle
  refine ⟨sub_nonneg.mp (d0.trans hle), ?_⟩
  rcases (d0.trans hle).eq_or_lt with e | pos
  · have zd := (hle.trans e.ge).antisymm d0
    have f := sph.angle_eq_zero.mp zd
    exact ⟨_, (vert z.2).1, rfl, Prod.ext rfl f, fun lt =>
      (not_lt.mpr (e.ge.trans d0) lt).elim⟩
  let r := d / (w.1 - z.1)
  let u := fun t => (t - z.1) * r
  have r0 : 0 ≤ r := div_nonneg d0 pos.le
  have r1 : r ≤ 1 := (div_le_one pos).mpr hle
  have cd (t) : CdAt line line 1 u t := ((reg_line t).sub cdAt_const).mul cdAt_const
  have du (t) : HasDerivAt u r t := by
    simpa only [one_mul] using ((hasDerivAt_id' t).sub_const z.1).mul_const r
  obtain ⟨v, hv, last⟩ := sph.exists_great z.2 w.2
  have gd : Cd line (sph 2) 1 (sph.great z.2 v) := hv.cd.of_le (by decide)
  obtain ⟨h, f⟩ := of_speed (gd.comp cd) ((sq_le_one_iff₀ r0).mpr r1) (fun t => by
    rw [(((gd _).hasVelAt le_rfl).scomp t (du t)).vel, bil_smul_smul]
    exact (congrArg (r^2 * ·) (hv.unit_speed _)).trans (mul_one _))
  refine ⟨_, h, Prod.ext rfl ?_, Prod.ext rfl ?_, fun lt => ⟨sub_pos.mp pos,
    f ((sq_lt_one_iff₀ r0).mpr ((div_lt_one pos).mpr lt))⟩⟩
  · simp only [Function.comp_apply, u, sub_self, zero_mul, hv.zero]
  · simp only [Function.comp_apply, u, r, mul_div_cancel₀ _ pos.ne', d, last]

end Trail

lemma Good.pair [PathCalc] (w : W.Good k U)
    (hx : x ∈ W.face U) (hy : y ∈ W.face U)
    (hle : cylLE (W.mark x) (W.mark y))
    (dom : ∀ z, cylLE (W.mark x) z → cylLE z (W.mark y) → z ∈ W.dom U) :
    W.h.Causal (W.face U) x y ∧
      (cylLT (W.mark x) (W.mark y) → W.h.Chron (W.face U) x y) := by
  obtain ⟨i, c, h, l, r, f⟩ := Trail.between hle
  obtain ⟨ca, ti⟩ := h.pair w hx hy l.symm r.symm (fun t ht =>
    dom _ (l ▸ h.le ht.1) (r ▸ h.le ht.2))
  exact ⟨ca i, fun k => ti (f k).1 (f k).2⟩

lemma NullSegment.le [GeoCore] (w : W.Dirichlet k U)
    {p} (hp : W.NullSegment U p)
    (m : ∀ t ∈ Icc (0 : ℝ) 1, (p t).base ∈ W.face U) :
    cylLE (W.mark (p 0).base) (W.mark (p 1).base) := by
  let f := fun t => (p t).base
  obtain ⟨B, sub, reg⟩ := w.regularNear
  have r := reg.of_le w.low
  have cd : CdOn line M 1 f (Icc 0 1) := by
    have d : CdOn line M 1 (W.h.pos B (p 0)) (Icc 0 1) :=
      fun _ ht => ((hp.eval r sub ht).1.cdAt_path_one r).cdWithinAt
    exact d.congr (fun _ ht => congrArg Tangent.base (hp.eval r sub ht).2.symm)
  have c := (w.cd_mark.of_le w.one_le).comp cd (fun _ ht => m _ ht)
  have l : W.CylLift U (W.mark ∘ f) f (Ioo 0 1) :=
    ⟨isOpen_Ioo, ordConnected_Ioo, fun _ ht => m _ (Ioo_subset_Icc_self ht),
      fun _ ht => (cd.cdAt (Icc_mem_nhds ht.1 ht.2)).continuousAt, fun _ _ => rfl⟩
  refine Trail.cyl_of_vel (c := W.mark ∘ f) (a := 0) (b := 1) zero_le_one c.continuousOn (fun t ht => ?_)
  have mn := Icc_mem_nhds ht.1 ht.2
  refine ⟨c.cdAt mn, (l.velocity w ht (c.cdAt mn)).2.1.mp ?_⟩
  have i := Ioo_subset_Icc_self ht
  rw [show vel M f t = _ from ((hp.geo.hasVelWithinAt i).hasVelAt mn).vel]
  exact hp.causal _ i

/-- In the interior use a physical timelike geodesic; it cannot end at the wall.
On the face use the verticals. -/
lemma Dirichlet.toLine [PathTheory] [LimitAPI] [GeoAPI] [WallGeoAPI]
    (w : W.Dirichlet k U) (hx : x ∈ U) :
    ∃ p, W.h.Line U p ∧ p 0 = x ∧ ∀ ⦃a b⦄, a < b → W.h.Chron U (p a) (p b) := by
  rcases w.dichotomy hx with i | f
  · have reg := w.phys.of_le w.low
    obtain ⟨v, hv⟩ := (reg.good _ i).exists_time
    let z : Tangent M := ⟨x, v⟩
    have ti := reg.timelikeOn_pos (p := z) hv
    have ca := reg.causalOn_pos (p := z) ((reg.good _ i).causal_of_time hv)
    have m : MapsTo (W.g.pos (interior U) z) (W.g.life (interior U) z) U :=
      mapsTo_pos.mono_right interior_subset
    have ord := W.g.life_ordConnected (interior U) z
    obtain ⟨r, line, e, s, -, mono⟩ := ca.reparam_line ord m (reg.lives_zero i)
      (WallGeo.no_end w i hv (.inl rfl)) (WallGeo.no_end w i hv (.inr rfl))
    have mi (t) := s.subset (mem_range_self t)
    have same : W.g.SameCones W.h := ⟨rfl, W.g_causal⟩
    rw [← same.line, ← same.chron]
    exact ⟨_, line, by rw [Function.comp_apply, e, pos_zero],
      fun _ _ lt => ti.chron_of_lt m (mono lt) (ord.out (mi _) (mi _))⟩
  · obtain ⟨h, t⟩ := Trail.vert (W.mark x).2
    exact h.toLine t w f (a := (W.mark x).1) rfl

lemma Basic.isLocallyClosed_causal (h : W.Basic k U) : IsLocallyClosed U := by
  let A := {x | x ∈ _root_.closure U → x ∈ U}
  refine ⟨interior A, _root_.closure U, isOpen_interior, isClosed_closure,
    Subset.antisymm (subset_inter ?_ subset_closure) (fun _ i => interior_subset i.1 i.2)⟩
  intro x hx
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [h.eventually hx, h.cdNear.eventually hx] with y e d cl
  have := mem_closure_iff_nhdsWithin_neBot.mp cl
  exact e.mpr (ge_of_tendsto (d.continuousAt.continuousWithinAt (s := U))
    (eventually_of_mem self_mem_nhdsWithin fun _ => h.nonneg))

variable {σ τ : V 3 → M}

private lemma conn_image (s : W.Span σ) : IsConnected (σ '' disk) :=
  (convex_disk.isConnected ⟨_, interior_subset zero_mem_interior_disk⟩).image
    σ s.cd.continuousOn

section Cylinder

private lemma cut_at (s : W.Span σ) (m : x ∈ σ '' disk) (z : W.Ω x = 0) :
    (W.mark x).1 = W.cut σ (W.mark x).2 := by
  rw [← s.mem_range_rim, ← s.dom]
  exact ⟨x, ⟨m, z⟩, rfl⟩

/-- Cylinder time-minus-cut is strictly increasing on a trail. -/
private lemma trail_cut (s : W.Span σ) (t : Trail c) :
    StrictMono fun a => a - W.cut σ (c a).2 := by
  intro i j hij
  dsimp only
  by_cases e : (c i).2 = (c j).2
  · rw [e]; exact sub_lt_sub_right hij _
  have k : sph.angle (c i).2 (c j).2 ≤ (c j).1 - (c i).1 := t.le hij.le
  rw [t.time, t.time] at k
  linarith only [((abs_lt.mp (s.cut_lt e)).2.trans_le k)]

variable [PathTheory] [LimitAPI] (w : W.Whole U σ)

include w

/-- Vertical continuation hits the rim, at time given by the cut. -/
private lemma vertical (hx : x ∈ W.face U) {q : sph 2} (ex : W.mark x = (a, q)) :
    ∃ p I, W.CylLift U (fun t => (t, q)) p I ∧ a ∈ I ∧ p a = x ∧
      W.cut σ q ∈ I ∧ p (W.cut σ q) ∈ σ '' disk := by
  obtain ⟨p, I, l, ai, e, b, bi, m⟩ :=
    (Trail.vert q).1.hit w.toDirichlet w.cauchy hx ex
  have k := cut_at w.span m (l.mem bi).2
  rw [l.mark _ bi] at k
  change b = W.cut σ q at k
  subst b
  exact ⟨_, _, l, ai, e, bi, m⟩

/-- If marks agree, continue vertically to the common point on the rim;
uniqueness propagates the equality. -/
private lemma good : W.Good ∞ U := by
  refine ⟨w.toLocal, fun x hx y hy e => ?_⟩
  obtain ⟨⟨a, q⟩, ex⟩ : ∃ z : cyl, W.mark x = z := ⟨_, rfl⟩
  obtain ⟨p, I, l, ai, px, bi, m⟩ := vertical w hx ex
  obtain ⟨r, J, k, aj, ry, bj, n⟩ := vertical w hy (e.symm.trans ex)
  rw [← px, ← ry]
  refine l.unique k w.toDirichlet ⟨bi, bj⟩ ?_ ⟨ai, aj⟩
  refine w.span.injOn_mark ⟨m, (l.mem bi).2⟩ ⟨n, (k.mem bj).2⟩ ?_
  rw [l.mark _ bi, k.mark _ bj]

private lemma stamp (s : Split W.h U (σ '' disk)) (hx : x ∈ W.face U) :
    W.Side U σ x (W.mark x).1 (W.cut σ (W.mark x).2) := by
  generalize e : W.mark x = z
  obtain ⟨a, q⟩ := z
  obtain ⟨p, I, l, ai, px, bi, m⟩ := vertical w hx e
  rw [← px]
  have v := Trail.vert q
  have ti := l.timelikeOn w.toDirichlet v.1 v.2
  have mu := l.mem.mono_right face_subset
  rcases lt_trichotomy a (W.cut σ q) with i | i | i
  · exact Side.of_past s ⟨_, m, ti.chron_of_lt mu i (l.ord.out ai bi)⟩ i
  · subst a; exact Side.of_mem s m rfl
  · exact Side.of_future s ⟨_, m, ti.chron_of_lt mu i (l.ord.out bi ai)⟩ i

/-- A trail through a point of the domain stays in it up/down to the cut. -/
private lemma along (t : Trail c) (hx : c a ∈ W.dom U)
    (h : (a ≤ b ∧ b ≤ W.cut σ (c b).2) ∨ (b ≤ a ∧ W.cut σ (c b).2 ≤ b)) :
    c b ∈ W.dom U := by
  obtain ⟨x, xf, e⟩ := hx
  obtain ⟨p, I, l, ai, -, d, di, m⟩ := t.hit w.toDirichlet w.cauchy xf e
  have k := cut_at w.span m (l.mem di).2
  rw [l.mark _ di, t.time] at k
  have mo := trail_cut w.span t
  suffices bi : b ∈ I from ⟨_, l.mem bi, l.mark _ bi⟩
  rcases h with ⟨i, j⟩ | ⟨i, j⟩
  · exact l.ord.out ai di ⟨i, mo.le_iff_le.mp
      ((sub_nonpos.mpr j).trans (sub_nonneg.mpr k.ge))⟩
  · exact l.ord.out di ai ⟨mo.le_iff_le.mp
      ((sub_nonpos.mpr k.le).trans (sub_nonneg.mpr j)), i⟩

private lemma convex_dom {u v z : cyl}
    (hu : u ∈ W.dom U) (hv : v ∈ W.dom U)
    (uz : cylLE u z) (zv : cylLE z v) : z ∈ W.dom U := by
  rcases le_total z.1 (W.cut σ z.2) with h | h
  · obtain ⟨i, c, t, l, r, -⟩ := Trail.between uz
    exact (congrArg (· ∈ W.dom U) r).mp (along w t (a := u.1) (by rwa [l])
      (.inl ⟨i, by rwa [r]⟩))
  · obtain ⟨i, c, t, l, r, -⟩ := Trail.between zv
    exact (congrArg (· ∈ W.dom U) l).mp (along w t (a := v.1) (by rwa [r])
      (.inr ⟨i, by rwa [l]⟩))

private lemma after (s : Split W.h U (σ '' disk))
    (t : W.Span τ) (m : MapsTo τ disk U) (d : Disjoint (σ '' disk) (τ '' disk))
    {q} (h : W.cut σ q < W.cut τ q) : τ '' disk ⊆ W.h.chronFuture U (σ '' disk) := by
  let F := W.h.chronFuture U (σ '' disk)
  have sub := m.image_subset
  have k : (W.cut τ q, q) ∈ W.dom (τ '' disk) := by rw [t.dom, t.mem_range_rim]
  obtain ⟨u, ⟨ut, z⟩, e⟩ := k
  have f := (stamp w s ⟨sub ut, z⟩).chronFuture
  rw [e] at f
  intro y yt
  refine ((conn_image t).isPreconnected.induction₂ (fun a b => a ∈ F ↔ b ∈ F) ?_
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) ut yt).mp (f.mpr h)
  intro x xt
  refine Eventually.filter_mono (nhdsWithin_mono x sub) ?_
  rcases s.tri (sub xt) with i | ⟨z, zs, c⟩ | ⟨z, zs, c⟩
  · exact (disjoint_left.mp d i xt).elim
  · have no {u} (p : W.h.Chron U u z) : u ∉ F := by
      have xp : u ∈ W.h.past U (σ '' disk) := ⟨z, zs, p.causal s.reg⟩
      rw [s.past_diff] at xp
      exact xp.2
    exact (s.left c).mono fun _ p => iff_of_false (no c) (no p)
  · exact (s.right c).mono fun _ p => iff_of_true ⟨_, zs, c⟩ ⟨_, zs, p⟩

end Cylinder

variable [CurvatureAPI] [ConformalAPI] [GeoAPI] [NormalAPI] [PathTheory]

private lemma Local.brief (h : W.Local k U) : W.Short U := (h.of_le le_rfl h.low).short

variable [LimitAPI] [WallGeoAPI]

private lemma Whole.split (w : W.Whole U σ) : Split W.h U (σ '' disk) :=
  ⟨w.goodOn, w.isLocallyClosed_causal, w.cauchy, w.brief.eventually_left, w.brief.eventually_right,
    w.toLine⟩

theorem causalAPI [PushAPI] : CausalAPI where
  pushUp h _ := h.brief.push
  eventually_chron_left h _ := h.brief.eventually_left
  eventually_chron_right h _ := h.brief.eventually_right
  exists_line h _ := h.toLine
  exists_nullSegment h _ := by
    obtain ⟨_, s, r⟩ := h.regularNear
    exact h.brief.segment (r.of_le h.low) s
  nullSegment_cases h _ _ hp :=
    (hp.dichotomy (h.of_le le_rfl h.low)).imp_left fun m => ⟨m, hp.le h.toDirichlet m⟩
  face_causal h _ _ hx hy i m := (h.pair hx hy i m).1
  face_chron h _ _ hx hy i m := (h.pair hx hy (le_of_lt i) m).2 i
  toGood := good
  gh w := w.split.gh
  trichotomy w := w.split.tri
  past_or_future w := w.split.pf
  past_eq_diff w := w.split.past_diff
  future_eq_diff w := w.split.future_diff
  past_eq_union w := w.split.past_union
  future_eq_union w := w.split.future_union
  not_ray_past w := w.split.no_ray
  not_reverse_ray_future w := by
    rw [← reverse_past]
    exact w.split.reverse.no_ray
  connected w := w.split.conn (conn_image w.span)
  connected_past w := w.split.conn_past (conn_image w.span)
  connected_future w := w.split.conn_future (conn_image w.span)
  clock_side w := Side.clock w.split w.span w.span.cd.continuousOn
  stamp w := stamp w w.split
  dom_between := convex_dom
  mem_smaller w _ _ _ _ v sub e := by
    refine w.split.smaller (e ▸ v.cauchy) sub (fun z hz => ?_)
    apply eventually_nhdsWithin_iff.mpr
    exact (v.eventually hz).mono fun _ i m => i.mpr (w.nonneg m)
  span_after w _ _ t m d h := after w w.split t m d h

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wall.causalAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall
