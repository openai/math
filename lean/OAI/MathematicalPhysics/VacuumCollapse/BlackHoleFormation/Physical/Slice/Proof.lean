module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Slice.API
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Split.RecutSplit
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ConstraintRadial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorCone
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorVacuumIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManInverse
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJac
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Setup.Fronts
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Setup.Proof

/-!
# The asymptotically flat slice

Escape and causal control of the incoming spatial end; chart comparison
and cutting out the spatial tail; its Cauchy completion and verification
of end coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
noncomputable section

section
namespace Physical.Slice
open SmoothBranching SmoothBranching.Extensions

/-!
## The spatial filter in incoming coordinates
-/

section
open Kerr Pulse _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix

variable {a : Hearth} {beacon : Law.Beacon} {b : Ferry} {u : Setup a beacon b}
variable {f : News} {m : V 4 → Mat 4 4} {p : Place u.scene.N}

/-- Approaching spatial infinity on a constant-Schwarzschild-time slice
or similarly. -/
def endFilter : Filter (V 4) :=
  comap x (𝓝[>] 0) ⊓ comap (fun z : V 4 => z 0 * x z) (𝓝 1)

/-- Domain in incoming coordinates of the map to the early retained piece. -/
def domain (u : Setup a beacon b) := u.foot.pp.source ∩ u.foot.pp ⁻¹' u.scene.dawn

section
variable (h : u.Ready f m) (room : b.Room)
include room

lemma endcone (T : ℝ) :
    ∀ᶠ z in endFilter, z ∈ b.earlyP ∧ 0 < x z ∧ T < z 0 ∧ b.toF z 0 < -T ∧
      0 < b.lag z ∧ b.hP.causal z (Ferry.inward z) := by
  obtain ⟨δ, pos, s⟩ := room.endcone T
  have k : ∀ᶠ z in endFilter, z ∈ Ferry.nook δ :=
    Ferry.eventually_nook (f := id)
      (tendsto_iff_comap.mpr inf_le_left) (tendsto_iff_comap.mpr inf_le_right) pos
  exact k.mono fun _ hz => ⟨(s _ hz).1, hz.1.1, (s _ hz).2⟩

include h

lemma in_S : ∀ᶠ z in endFilter, u.foot.pp z ∈ u.foot.S :=
  (endcone room 0).mono fun _ hz => h.pp_S hz.1

lemma in_domain : ∀ᶠ z in endFilter, z ∈ domain u := by
  refine (endcone room 0).mono ?_
  rintro z ⟨p, pos, _, neg, lag, _⟩
  rw [neg_zero] at neg
  exact ⟨h.pp_src p, ⟨(h.incidence.pulse p pos).mpr lag,
      (h.incidence.at_top p pos).not.mpr (fun top => neg.ne top.2.1)⟩,
    (h.incidence.pulseE p pos).2⟩

/-- The spatial end escapes compact sets of S. Use the time coordinates
of both charts; looking only in one wouldn't suffice. -/
lemma escapes {K} (c : IsCompact K) (s : K ⊆ u.foot.S) :
    ∀ᶠ z in endFilter, u.foot.pp z ∉ K := by
  suffices e : ∀ᶠ z in endFilter, ∀ y ∈ K, u.foot.pp z ≠ y from
    e.mono fun _ hz k => hz _ k rfl
  refine c.eventually_all fun y hy => ?_
  have t : y ∈ u.foot.pp.target ∨ y ∈ u.foot.ff.target := by
    rcases s hy with ⟨_, p, rfl⟩ | ⟨_, p, rfl⟩
    · exact .inl (u.foot.pp.map_source (h.pp_src p))
    · exact .inr (u.foot.ff.map_source (h.foot.srcF (.inl p)))
  rcases t with p | p
  · obtain ⟨T, lt⟩ := exists_gt (u.foot.pp.symm y 0)
    have ct := (continuous_apply 0).continuousAt.comp (u.foot.pp.symm.continuousAt p)
    refine eventually_prod_iff.mpr ⟨_, endcone room T, _,
      ct.eventually (gt_mem_nhds lt), ?_⟩
    rintro z ⟨q, _, hi, _⟩ _ lo (rfl : u.foot.pp z = _)
    rw [Function.comp_apply, u.foot.pp.left_inv (h.pp_src q)] at lo
    exact hi.not_gt lo
  · obtain ⟨T, lt⟩ := exists_lt (u.foot.ff.symm y 0)
    have ct := (continuous_apply 0).continuousAt.comp (u.foot.ff.symm.continuousAt p)
    refine eventually_prod_iff.mpr ⟨_, endcone room (-T), _,
      (ct.eventually (lt_mem_nhds lt)).and (u.foot.ff.open_target.eventually_mem p), ?_⟩
    rintro z ⟨q, _, _, lo, _⟩ _ ⟨hi, k⟩ (rfl : u.foot.pp z = _)
    rw [neg_neg, ((h.foot.overlap (h.pp_src q) (u.foot.ff.map_target k)).mp
      (u.foot.ff.right_inv k).symm).2] at lo
    exact hi.not_gt lo

lemma not_old : ∀ᶠ z in endFilter, u.foot.pp z ∉ u.old :=
  ((in_S h room).and (escapes h room h.foot.compactB h.foot.subB)).mono fun _ hz o =>
    hz.2 (h.old_inter_S ▸ (show _ ∈ u.old ∩ u.foot.S from ⟨o, hz.1⟩))

variable [Lor.PathTheory] [Lor.PushAPI] [Lor.LimitAPI]
variable {y z : u.X.N}

/-- No fixed point of dawn can send to the spatial end. Use the trap
in the pulse stage for futures; this already accounts for paths coming
from any of the other stages. -/
lemma no_send (hy : y ∈ u.scene.dawn) :
    ∀ᶠ q in endFilter, ¬ u.X.h.Causal u.scene.dawn y (u.foot.pp q) := by
  obtain ⟨V, vs, cv, cov⟩ := h.future_cover hy.1.1
  filter_upwards [not_old h room, escapes h room cv (vs.trans sdiff_subset)] with _ no e c
  exact e ((cov ⟨_, rfl, c.mono (fun _ k => k.1.1)⟩).resolve_left no)

omit room [Lor.LimitAPI] in
lemma stays (c : u.X.h.Causal u.scene.dawn y z) (no : y ∉ u.old) :
    z ∈ u.foot.S \ u.foot.M := by
  have n : z ∉ u.old := fun o =>
    no (h.past_old (c.mono (fun _ k => k.1.1.1.2)) o)
  have w := c.right_mem.1.1.1
  have s := Or.resolve_left w.1 n
  exact ⟨s, (h.S_minus s).not.mp w.2⟩

/-- Nor can any fixed point of dawn receive. Here it is important
that the path begins in the pulse stage and thus stays there:
we can use the past trap. -/
lemma no_receive (hy : y ∈ u.scene.dawn) :
    ∀ᶠ q in endFilter, ¬ u.X.h.Causal u.scene.dawn (u.foot.pp q) y := by
  by_cases k : y ∈ u.foot.S
  · have c := (h.tab.good.reverse.mono (subset_univ _)).isCompact_future_of_no_ray
      h.foot.closedS.isLocallyClosed isCompact_singleton (singleton_subset_iff.mpr k)
      (by rintro p hp rfl; exact h.foot.receive p hp hy.2)
    filter_upwards [not_old h room, escapes h room c u.X.h.reverse.future_subset] with _ no e cy
    exact e ⟨_, rfl, (cy.restrict fun _ c _ => (stays h c no).1).reverse⟩
  · exact (not_old h room).mono fun _ no cy => k (stays h cy no).1

omit room [Lor.PathTheory] [Lor.PushAPI] [Lor.LimitAPI] in
lemma represented (hy : y ∈ u.foot.S) (pos : 0 < u.X.Ω y) :
    ∃ q ∈ b.earlyP, u.foot.pp q = y := by
  rcases hy with p | ⟨z, k, rfl⟩
  · exact p
  have d := h.foot.srcF (.inl k)
  obtain e | ⟨s, p⟩ := k.2
  · rw [h.foot.omegaF d, e, zero_div] at pos
    exact (lt_irrefl _ pos).elim
  exact ⟨_, p, (h.foot.overlap (h.pp_src p) d).mpr
    ⟨show x _ ∈ Ioo 0 0.6 by rw [h.foot.shape.toP_x s]; exact s, h.foot.shape.toF_toP s⟩⟩

/-- Any causal relation within dawn on endpoints sufficiently near the spatial end
is seen entirely in the incoming patch at arbitrarily small depth.
We don't require the relation to remain in the thin cone itself. -/
lemma deep {δ : ℝ} (pos : 0 < δ) :
    let U := {q ∈ domain u | x q ∈ Ioo 0 δ}
    ∃ V ∈ endFilter, ∀ q ∈ V, ∀ q' ∈ V,
      u.X.h.Causal u.scene.dawn (u.foot.pp q) (u.foot.pp q') →
      u.X.h.Causal (u.foot.pp '' U) (u.foot.pp q) (u.foot.pp q') := by
  intro U
  -- The bad set, compact inside the pulse tile (not necessarily dawn).
  let S := u.foot.S \ u.foot.M
  let B := u.foot.pp '' {q ∈ b.earlyP | δ ≤ x q}
  have cl : IsLocallyClosed S :=
    ⟨_, _, h.foot.closedM.isOpen_compl, h.foot.closedS, inter_comm ..⟩
  have cb : IsCompact B :=
    (room.compact pos).image_of_continuousOn
      (u.foot.pp.continuousOn.mono (fun _ k => h.pp_src k.1))
  have bs : B ⊆ S := by
    rintro _ ⟨q, k, rfl⟩
    refine ⟨h.pp_S k.1, fun e => ?_⟩
    exact (div_pos (pos.trans_le k.2) h.foot.shape.Rpos).ne
      ((h.foot.omegaM e).symm.trans (h.foot.omegaP (h.pp_src k.1)))
  have cf := (h.tab.good.mono (subset_univ _)).isCompact_future_of_no_ray cl cb bs
    (fun _ hp => (h.foot.future _ hp).elim)
  have e := escapes h room cf (u.X.h.future_subset.trans sdiff_subset)
  refine ⟨_, (not_old h room).and e, fun q hq q' hq' c => c.restrict fun _ cy cy' => ?_⟩
  -- A point in the diamond lies in P and can't be bad.
  have w := cy.right_mem.2
  obtain ⟨z, hz, rfl⟩ := represented h (stays h cy hq.1).1 w
  refine ⟨z, ⟨⟨h.pp_src hz, cy.right_mem⟩, ?_, ?_⟩, rfl⟩
  · rw [← div_pos_iff_of_pos_right h.foot.shape.Rpos, ← h.foot.omegaP (h.pp_src hz)]
    exact w
  · exact lt_of_not_ge fun hi =>
      hq'.2 ⟨_, ⟨z, ⟨hz, hi⟩, rfl⟩, cy'.restrict fun _ t _ => stays h (cy.trans t) hq.1⟩

end

/-!
## Spatial escape propagates from a neighborhood of a Cauchy surface
-/

section

variable {M : Mfd 4} {g : Lor M} {x y : M}

def related (g : Lor M) (x y : M) := g.Causal univ x y ∨ g.Causal univ y x

/-- Escapes compact sets causally. -/
def Spatial (g : Lor M) (l : Filter M) : Prop :=
  ∀ K : Set M, IsCompact K → ∀ᶠ z in l, ∀ y ∈ K, ¬ related g z y

variable [Lor.LimitAPI]

lemma share_line (hg : g.GoodOn univ) (c : related g x y) :
    ∃ q, g.Line univ q ∧ x ∈ range q ∧ y ∈ range q := by
  suffices h : ∀ x y, g.Causal univ x y →
      ∃ q, g.Line univ q ∧ x ∈ range q ∧ y ∈ range q by
    rcases c with c | c
    · exact h _ _ c
    · obtain ⟨q, line, r, s⟩ := h _ _ c
      exact ⟨_, line, s, r⟩
  rintro x y ⟨p, hp, m, rfl, rfl⟩
  obtain ⟨_, hr, e⟩ := hg.exists_ray isOpen_univ (mem_univ (p 1))
  obtain ⟨_, hr', e', _⟩ := hr.prepend zero_le_one hp m e.symm
  obtain ⟨q, line, eq⟩ := hr'.extend hg isOpen_univ
  exact ⟨_, line, ⟨_, (eq self_mem_Ici).trans (e' ⟨le_rfl, zero_le_one⟩)⟩,
    ⟨_, (eq (mem_Ici.mpr zero_le_one)).trans (e' ⟨zero_le_one, le_rfl⟩)⟩⟩

/-- To exclude causal relations with all points (eventually uniformly
on compact sets), it is enough to exclude them with fixed points in an
open neighborhood of a Cauchy set. -/
lemma spatial_of_local [Lor.PathTheory] {C V : Set M} {l : Filter M}
    (hg : g.GoodOn univ) (ca : g.Cauchy univ C) (o : IsOpen V) (cv : C ⊆ V)
    (avoid : ∀ y ∈ V, ∀ᶠ z in l, ¬ related g z y) :
    Spatial g l := by
  intro K c
  -- Compact shadow
  have c' : IsCompact ((g.future univ K ∩ C) ∪ (g.past univ K ∩ C)) :=
    (ca.isCompact_future_inter hg isOpen_univ c (subset_univ _)).union
      (ca.isCompact_past_inter hg isOpen_univ c (subset_univ _))
  -- Avoid the shadow uniformly by chronological openness
  have a : ∀ᶠ z in l, ∀ w ∈ ((g.future univ K ∩ C) ∪ (g.past univ K ∩ C)),
      ¬ related g z w := by
    refine c'.eventually_all fun w hw => ?_
    have n := o.eventually_mem (cv (hw.elim And.right And.right))
    have ch := hg.frequent_chron (x := w) univ_mem
    obtain ⟨_, lo, lv⟩ := (ch.2.and_eventually n).exists
    obtain ⟨_, hi, hv⟩ := (ch.1.and_eventually n).exists
    exact eventually_prod_iff.mpr ⟨_, (avoid _ lv).and (avoid _ hv), _,
      (lo.eventually_right hg isOpen_univ).and (hi.eventually_left hg isOpen_univ),
      fun {_} e {_} p h => h.elim
        (fun f => e.2 (.inl (f.trans (p.2.causal hg))))
        (fun b => e.1 (.inr ((p.1.causal hg).trans b)))⟩
  -- Any relation meets the shadow on its full line
  refine a.mono fun z hz y hy h => ?_
  obtain ⟨q, line, ⟨t, rfl⟩, ⟨s, rfl⟩⟩ := share_line hg h
  obtain ⟨u, hu⟩ := ca.meets line
  exact hz (q u)
    ((le_total s u).imp (fun k => ⟨⟨_, hy, line.causal k⟩, hu⟩)
      (fun k => ⟨⟨_, hy, line.causal k⟩, hu⟩))
    ((le_total t u).imp (fun k => line.causal k) (fun k => line.causal k))

end

/-!
## Passing to the whole spacetime
-/

def carry (u : Setup a beacon b) (p : Place u.scene.N) := p.e ∘ u.foot.pp

variable [Lor.PathTheory]

lemma cutback {S : Scene} {p : Place S.N} (r : S.Restored p f)
    {x y : S.N} (hx : x ∈ S.dawn) (hy : y ∈ S.dawn)
    (c : p.g.Causal univ (p.e x) (p.e y)) :
    S.h.Causal S.dawn x y := by
  have : Nonempty S.N := ⟨x⟩
  have d := r.iso.invFunOn.map_causal (r.past.causal c ⟨_, S.dawnR hy, rfl⟩)
  rw [r.iso.injOn.leftInvOn_invFunOn (S.dawnR hx),
      r.iso.injOn.leftInvOn_invFunOn (S.dawnR hy), ← r.same.causal_rel] at d
  refine d.restrict fun _ _ b =>
    have a := b.mono r.RA
    ⟨⟨r.pastE0A a hy.1.1, fun l => hy.1.2 (r.futureL a.reverse l)⟩, b.left_mem.2⟩

lemma carry_spatial [Lor.LimitAPI] [Lor.PushAPI]
    (h : u.Ready f m) (r : u.scene.Restored p f) (room : b.Room) :
    Spatial p.g (endFilter.map (carry u p)) := by
  obtain ⟨C, cvs, cau⟩ := r.canvas
  refine spatial_of_local r.goodM cau
    (r.iso.restrict r.openDawn u.scene.dawnR).isOpen_image cvs ?_
  rintro _ ⟨y, hy, rfl⟩
  refine eventually_map.mpr ?_
  filter_upwards [in_domain h room, no_send h room hy, no_receive h room hy]
    with q d ns nr c
  rcases c with c | c
  · exact nr (cutback r d.2 hy c)
  · exact ns (cutback r hy d.2 c)

end

/-!
## Physical metric near the spatial end

Metric comparison; upgrade the finite-order isometry to smoothness.
-/

section
open Kerr Pulse _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix

variable {a : Hearth} {beacon : Law.Beacon} {b : Ferry} {u : Setup a beacon b}
variable {f : News} {m : V 4 → Mat 4 4} {p : Place u.scene.N}

open ScaleMeter
open scoped Matrix.Norms.Elementwise

abbrev metric (b : Ferry) := physical b.R b.hP

section

variable (h : u.Ready f m) (r : u.scene.Restored p f)
include h r

lemma chart :
    (metric b).IsoEmb u.X.g 40 (domain u) u.scene.R u.foot.pp := by
  have o : IsOpen (domain u) :=
    u.foot.pp.continuousOn.isOpen_inter_preimage u.foot.pp.open_source r.openDawn
  refine ((u.X.g.isoEmb_chart_symm (k := 40) h.foot.chartP).mono o
    inter_subset_left (fun _ k => u.scene.dawnR k.2)).congr_cone ?_ (fun _ _ => rfl)
  intro z hz
  change (b.hP.cone z).scale _ = (u.X.g.cone (u.foot.pp z)).pull _
  have pos : 0 < u.X.Ω (u.foot.pp z) := hz.2.2
  rw [Glue.Tab.g_cone, ite_eq_left pos, Cone.pull_scale, h.foot.omegaP hz.1,
    ← inv_pow, inv_div, ← h.foot.metricP hz.1]
  rfl

lemma carry_iso : (metric b).IsoEmb p.g 40 (domain u) univ (carry u p) :=
  r.iso.comp (chart h r)

lemma regular : (metric b).Regular 40 (domain u) :=
  (carry_iso h r).regular (r.regularM.of_le (by decide)) reg_flat

omit h r in
lemma open_basis {V} (v : V ∈ endFilter) :
    ∃ U ∈ endFilter, IsOpen U ∧ U ⊆ V := by
  have basis := ((nhdsGT_basis 0).comap x).inf
    ((nhds_basis_opens 1).comap (fun z : SmoothBranching.V 4 => z 0 * x z))
  obtain ⟨i, k, s⟩ := basis.mem_iff.mp v
  exact ⟨_, basis.mem_iff.mpr ⟨i, k, subset_rfl⟩,
    (isOpen_Ioo.preimage continuous_x).inter
      (k.2.2.preimage ((continuous_apply 0).mul continuous_x)), s⟩

variable {P : V 4} {zeroTT : Prop}

lemma smooth_iso [CurvatureAPI] (comes : b.Comes P zeroTT) :
    ∃ U ∈ endFilter, (metric b).IsoEmb p.g ∞ U univ (carry u p) := by
  have dx : Tendsto x endFilter (𝓝[>] 0) :=
    tendsto_iff_comap.mpr inf_le_left
  obtain ⟨U, big, o, sub⟩ := open_basis
    (((in_domain h comes.1).and comes.2.1).and
      (dx.eventually (Ioo_mem_nhdsGT zero_lt_two)))
  have s : U ⊆ domain u := fun _ hz => (sub hz).1.1
  refine ⟨U, big, (((carry_iso h r).restrict o s).of_le (by decide)).upgrade
    (by decide) (Lor.regular_flat.mpr
      ⟨(regular h r).toGoodOn.mono s, o, ?_⟩) r.regularM⟩
  intro z hz
  obtain ⟨⟨_, cd⟩, pos, lt⟩ := sub hz
  exact ((((contDiffAt_const (c := b.R)).div (contDiffAt_x lt) pos.ne').pow 2).smul
    cd).contDiffWithinAt

omit h r in
lemma emb_tendsto {m L : ℝ} (facts : ChartFacts m L) :
    Tendsto (emb m L) (cocompact _) endFilter :=
  le_inf (tendsto_comap_iff.mpr facts.limit) (tendsto_comap_iff.mpr facts.product)

/-- Read off the four-momentum from the expansion at the spatial end.
Use the eventually fixed time orientation in the compatible meter. -/
lemma readout [ScaleMeter.API] (comes : b.Comes P zeroTT) :
    ∃ m, ChartFacts m b.R ∧ Reads m b.R (metric b) P zeroTT := by
  obtain ⟨room, _, E, V, c, compat, smooth, fits, rfl, sch⟩ := comes
  obtain ⟨m, k⟩ := compat c smooth
  have rp := h.foot.shape.Rpos
  have facts := ScaleMeter.API.coords m rp
  have inward : ∀ᶠ z in endFilter, (metric b).causal z (Ferry.inward z) :=
    (endcone room 0).mono fun _ s =>
      (Cone.scale_causal _ (pow_pos (div_pos rp s.2.1) 2)).mpr s.2.2.2.2.2
  have w := k b.R rp b.hP fits
    (((emb_tendsto facts).eventually (inward.and (in_domain h room))).mono (fun _ s =>
      ⟨s.1, _, s.2, (regular h r).of_le (by decide)⟩))
  exact ⟨_, facts, w.spacelike, w.temporal, fun d e =>
    let ⟨asymp, adm, fine⟩ := w.data d e
    ⟨asymp, adm, fine ∘ sch⟩⟩

/-!
## Cutting by a zero level
-/

variable [Lor.PathTheory]

omit h r in
/-- A zero level with increasing time orientations is acausal.
Work with a transitive sign relation to allow for paths with pauses. -/
lemma eq_of_zero {M : Mfd 4} {g : Lor M} {U : Set M} {t : M → ℝ}
    (hg : g.GoodOn U)
    (ct : ContinuousOn t U)
    (tem : ∀ z ∈ U, t z = 0 → g.TemporalAt t z)
    {y z} (c : g.Causal U y z) (ty : t y = 0) (tz : t z = 0) :
    y = z := by
  let R (a b : M) := 0 ≤ t a → a = b ∨ 0 < t b
  refine (c.of_local R ?_ ?_ ty.ge).resolve_right (not_lt.mpr tz.le)
  · intro a b d h k s
    rcases h s with rfl | lt
    · exact k s
    rcases k lt.le with rfl | p
    · exact .inr lt
    · exact .inr p
  · intro v hv
    rcases lt_trichotomy (t v) 0 with n | e | p
    · exact ⟨_, eventually_nhdsWithin_iff.mp ((ct v hv).eventually (gt_mem_nhds n)),
        fun _ _ w s => (s.not_gt (w.left_mem.2 w.left_mem.1)).elim⟩
    · refine ⟨_, eventually_nhdsWithin_iff.mp ((tem v hv e).eventually hg hv),
        fun _ _ w s => or_iff_not_imp_left.mpr fun ne =>
          s.trans_lt (w.temporal_lt (hg.mono inter_subset_left)
            (fun _ hz => hz.2 hz.1) ne)⟩
    · exact ⟨_, eventually_nhdsWithin_iff.mp ((ct v hv).eventually (lt_mem_nhds p)),
        fun _ _ w _ => .inr (w.right_mem.2 w.right_mem.1)⟩

variable {d : ℝ}
variable (cf : ChartFacts d b.R) (rd : Reads d b.R (metric b) P zeroTT)
include cf rd

omit h r [Lor.PathTheory] in
lemma rising : ∀ᶠ z in comap x (𝓝[>] 0), CdAt (flat 4) line ∞ (rise d) z ∧
    (rise d z = 0 → (metric b).TemporalAt (rise d) z) := by
  filter_upwards [cf.right, cf.proper.eventually rd.temporal]
    with z hz pos
  have k := (cdAt_iff_contDiffAt (flat 4) line).mpr hz.1
  refine ⟨k, fun e => ⟨k.of_le (by decide), fun v => ?_⟩⟩
  rw [jac_mulVec]
  rw [hz.2.2 e] at pos
  exact pos v

variable [Lor.LimitAPI] [Lor.PushAPI]

/-- Two level points sufficiently close to the spatial end
admit no nontrivial causal relation, even in the full spacetime. -/
lemma acausal (room : b.Room) :
    ∃ W ∈ endFilter, ∀ y ∈ W, ∀ z ∈ W, rise d y = 0 → rise d z = 0 →
      p.g.Causal univ (carry u p y) (carry u p z) → y = z := by
  obtain ⟨δ, pos, ris⟩ := ((nhdsGT_basis 0).comap x).eventually_iff.mp (rising cf rd)
  obtain ⟨V, v, prop⟩ := deep h room pos
  let U := {q ∈ domain u | x q ∈ Ioo 0 δ}
  have i : U ⊆ domain u := fun _ k => k.1
  have iso := chart h r

  refine ⟨_, inter_mem v (in_domain h room), fun y hy z hz ty tz c => ?_⟩
  have cd := prop y hy.1 z hz.1 (cutback r hy.2.2 hz.2.2 c)
  have ph : u.X.g.Causal (u.foot.pp '' U) (u.foot.pp y) (u.foot.pp z) := by
    change u.scene.g.Causal ..
    rw [← r.same.causal_rel]
    exact cd
  have m : MapsTo (Function.invFunOn u.foot.pp (domain u)) (u.foot.pp '' U) U := by
    rintro _ ⟨_, k, rfl⟩
    rwa [iso.injOn.leftInvOn_invFunOn (i k)]
  have path := iso.invFunOn.map_causal' (image_mono i) m ph
  rw [iso.injOn.leftInvOn_invFunOn hy.2,
      iso.injOn.leftInvOn_invFunOn hz.2] at path
  exact eq_of_zero ((regular h r).toGoodOn.mono i)
    (fun _ k => (ris k.2).1.continuousAt.continuousWithinAt)
    (fun _ k => (ris k.2).2) path ty tz

end

/-!
## Collected tail
-/

structure Tail {M : Mfd 4} (g : Lor M) (T : V 3 → M) (P : V 4) (zeroTT : Prop) : Prop where
  smooth : ∀ᶠ y in cocompact _, CdAt (flat 3) M ∞ T y
  coords : ∃ H, ∀ᶠ y in cocompact _, H (T y) = y ∧ CdAt M (flat 3) ∞ H (T y)
  spatial : Spatial g ((cocompact _).map T)
  acausal : ∃ W ∈ cocompact _, ∀ y ∈ W, ∀ z ∈ W, g.Causal univ (T y) (T z) → T y = T z
  barrier : ∃ t, ∀ᶠ y in cocompact _, t (T y) = 0 ∧ g.TemporalAt t (T y) ∧
    (∀ᶠ z in 𝓝 (T y), CdAt M line ∞ t z)
  data (d : Data) : d =ᶠ[cocompact _] g.data T →
    Asymp d ∧ d.HasADM P ∧ (zeroTT → d.Fine (P 0))

lemma tail [Lor.PathTheory] [Lor.PushAPI] [Lor.LimitAPI]
    [CurvatureAPI] [SurfaceAPI] [ScaleMeter.API]
    (h : u.Ready f m) (r : u.scene.Restored p f) {P zeroTT} (comes : b.Comes P zeroTT) :
    ∃ T, Tail p.g T P zeroTT := by
  obtain ⟨d, cf, rd⟩ := readout h r comes
  obtain ⟨U, uBig, iso⟩ := smooth_iso h r comes
  let ξ := emb d b.R
  let T := carry u p ∘ ξ
  have xe : Tendsto ξ (cocompact _) endFilter := emb_tendsto cf
  have xe' := xe.mono_right (show endFilter ≤ comap x (𝓝[>] 0) from inf_le_left)
  have xu : ∀ᶠ y in cocompact _, ξ y ∈ U := xe uBig
  have cd : ∀ᶠ y in cocompact _, CdAt (flat 3) (flat 4) ∞ ξ y :=
    cf.left.mono fun _ k => cdAt_flat_iff.mpr k.1

  let G := Function.invFunOn (carry u p) U
  have inv : p.g.IsoEmb (metric b) ∞ _ _ G := iso.invFunOn
  have inv_ev : ∀ᶠ y in cocompact _, G (T y) = ξ y ∧ T y ∈ carry u p '' U :=
    xu.mono fun _ k => ⟨iso.injOn.leftInvOn_invFunOn k, mem_image_of_mem _ k⟩

  refine ⟨T, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (cd.and xu).mono fun _ k => ((iso.cdAt k.2).of_le (by decide)).comp _ k.1
  · refine ⟨space d b.R ∘ G, ?_⟩
    filter_upwards [inv_ev, cf.left, xe'.eventually cf.right] with y i l w
    refine ⟨(congrArg _ i.1).trans l.2.2, CdAt.comp _ ?_
      ((inv.cdAt i.2).of_le (by decide))⟩
    rw [i.1]
    exact cdAt_flat_iff.mpr w.2.1
  · intro K c
    exact eventually_map.mpr (xe.eventually (eventually_map.mp (carry_spatial h r comes.1 K c)))
  · obtain ⟨W, w, a⟩ := acausal h r cf rd comes.1
    exact ⟨_, inter_mem (xe w) cf.left, fun _ l _ k c =>
      congrArg (carry u p) (a _ l.1 _ k.1 l.2.2.1 k.2.2.1 c)⟩
  · refine ⟨rise d ∘ G, ?_⟩
    obtain ⟨J, j, o, sub⟩ := open_basis ((rising cf rd).filter_mono inf_le_left)
    filter_upwards [inv_ev, cf.left, xe j] with y i l jy
    have g : G (T y) ∈ J := i.1.symm ▸ jy
    have e : rise d (G (T y)) = 0 := (congrArg _ i.1).trans l.2.1
    refine ⟨e, inv.pull_temporalAt i.2 ((sub g).2 e), ?_⟩
    filter_upwards [inv.isOpen.eventually_mem i.2,
      (inv.continuousAt i.2).eventually (o.eventually_mem g)] with _ hz gz
    exact (sub gz).1.comp _ ((inv.cdAt hz).of_le (by decide))
  · intro d' data
    apply rd.data _ (data.trans ?_)
    filter_upwards [cd, xu, rd.spacelike] with y dc k pos
    have hp : ((metric b).first (flat 3) ξ y).PosDef := pos
    have ef := iso.first_comp (dc.of_le (by decide)) k
    have ek := (iso.toLocalIso.of_le (by decide)).dataK_comp (r.regularM.of_le (by decide))
      (dc.of_le (by decide)) k hp
    exact Prod.ext ef ek

end

/-!
## Asymptotic charts

A smooth proper embedding at infinity in three-space gives an end chart.
-/

open _root_.Set _root_.Filter Topology
open scoped _root_.ContDiff

lemma image_closed {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] [CompactlyCoherentSpace Y]
    {s : Set X} {f : X → Y} (cl : IsClosed s) (ct : ContinuousOn f s)
    (t : Tendsto f (cocompact _) (cocompact _)) : IsClosed (f '' s) := by
  have p : IsProperMap (s.domRestrict f) := isProperMap_iff_tendsto_cocompact.mpr
    ⟨ct.domRestrict, t.comp cl.isClosedEmbedding_subtypeVal.tendsto_cocompact⟩
  rw [← range_domRestrict]
  exact p.isClosedMap.isClosed_range

lemma beyond {P : V 3 → Prop} (h : ∀ᶠ x in cocompact _, P x) :
    ∃ R > (0 : ℝ), ∀ x, R ≤ rad x → P x := by
  obtain ⟨_, c, s⟩ := mem_cocompact.mp h
  obtain ⟨M, m⟩ := c.bddAbove_image continuous_rad.continuousOn
  obtain ⟨R, gt⟩ := exists_gt (max 0 M)
  obtain ⟨pos, r⟩ := max_lt_iff.mp gt
  exact ⟨R, pos, fun x hx => s (fun k => r.not_ge (hx.trans (m (mem_image_of_mem _ k))))⟩

lemma far (r : ℝ) : ∀ᶠ x : V 3 in cocompact _, r < rad x :=
  mem_of_superset (isCompact_rad_le r).compl_mem_cocompact fun x h =>
    show r < rad x from lt_of_not_ge h

variable {F G : V 3 → V 3}

lemma image_large {r : ℝ} (ct : ContinuousOn F {y | r ≤ rad y})
    (t : Tendsto F (cocompact _) (cocompact _)) (o : IsOpen (F '' {y | r < rad y})) :
    IsCompact (F '' {y | r < rad y})ᶜ := by
  have c := image_closed (isClosed_le continuous_const continuous_rad) ct t
  have sphere := (isCompact_rad_eq r).image_of_continuousOn
    (ct.mono (fun _ e => le_of_eq (Eq.symm e)))
  obtain ⟨R, hr⟩ := sphere.bddAbove_image continuous_rad.continuousOn
  obtain ⟨x, rx, rx'⟩ := ((far r).and (t.eventually (far R))).exists
  refine (isCompact_rad_le R).of_isClosed_subset o.isClosed_compl fun y hy => ?_
  by_contra n
  obtain ⟨_, high, ⟨z, hz, rfl⟩, no⟩ := isPreconnected_closed_iff.mp
    (show IsPreconnected {y : V 3 | R < rad y} from isPreconnected_Ioi.preimage_rad (by decide))
    _ _ c o.isClosed_compl
    (by
      intro w _
      refine or_iff_not_imp_right.mpr fun a => ?_
      obtain ⟨q, hq, rfl⟩ := not_not.mp a
      exact ⟨q, (show r < rad q from hq).le, rfl⟩)
    ⟨_, rx', x, rx.le, rfl⟩ ⟨y, show R < rad y from lt_of_not_ge n, hy⟩
  obtain lt | eq := lt_or_eq_of_le (show r ≤ rad z from hz)
  · exact no ⟨z, lt, rfl⟩
  · exact not_lt.mpr (hr ⟨_, ⟨z, eq.symm, rfl⟩, rfl⟩) high

/-- A smooth coordinate pair at infinity. -/
lemma endChart (t : Tendsto F (cocompact _) (cocompact _))
    (h : ∀ᶠ y in cocompact _, CdAt (flat 3) (flat 3) ∞ F y ∧
      CdAt (flat 3) (flat 3) ∞ G (F y) ∧ G (F y) = y) :
    ∃ e, EndChart e ∧ ⇑e = F := by
  obtain ⟨r, pos, p⟩ := beyond h
  let U := {y : V 3 | r < rad y}
  have o : IsOpen U := isOpen_lt continuous_const continuous_rad
  have cd : CdOn (flat 3) (flat 3) ∞ F U :=
    fun _ hy => (p _ (le_of_lt hy)).1.cdWithinAt
  have inv : CdOn (flat 3) (flat 3) ∞ G (F '' U) := by
    rintro _ ⟨_, hy, rfl⟩
    exact (p _ (le_of_lt hy)).2.1.cdWithinAt
  have left : LeftInvOn G F U := fun _ hy => (p _ (le_of_lt hy)).2.2
  have target : IsOpen (F '' U) := by
    refine cd.isOpen_image (by decide) o fun y hy => ?_
    have eq : G ∘ F =ᶠ[𝓝 y] id := (o.eventually_mem hy).mono fun _ k => left k
    obtain ⟨f, g, _⟩ := p y (le_of_lt hy)
    exact Matrix.det_ne_zero_of_left_inverse <|
      (jac_comp y (g.of_le (by decide)) (f.of_le (by decide))).symm.trans
        ((jac_congr eq).trans jac_id)
  have ct : ContinuousOn F {y | r ≤ rad y} :=
    fun _ hy => (p _ hy).1.continuousAt.continuousWithinAt
  have large := image_large ct t target
  have tg : Tendsto G (cocompact _) (cocompact _) := by
    intro _ v
    obtain ⟨K, c, s⟩ := mem_cocompact.mp v
    have d := (c.inter_right (isClosed_le continuous_const continuous_rad)).image_of_continuousOn
      (ct.mono inter_subset_right)
    rw [mem_map]
    refine mem_of_superset (large.union d).compl_mem_cocompact fun y hy => ?_
    obtain ⟨x, k, rfl⟩ := not_not.mp (fun n => hy (.inl n))
    exact s (fun a => hy (.inr ⟨_, ⟨left k ▸ a, (show r < rad x from k).le⟩, rfl⟩))

  let e : OpenPartialHomeomorph (V 3) (V 3) :=
    { toFun := F
      invFun := G
      source := U
      target := F '' U
      map_source' := fun _ hy => mem_image_of_mem _ hy
      map_target' := by rintro _ ⟨_, hy, rfl⟩; rwa [left hy]
      left_inv' := left
      right_inv' := by rintro _ ⟨_, hy, rfl⟩; exact congrArg F (left hy)
      continuousOn_toFun := cd.continuousOn
      continuousOn_invFun := inv.continuousOn
      open_source := o
      open_target := target }
  exact ⟨e, ⟨⟨r, pos, rfl⟩, large, cdOn_flat_iff.mp cd, cdOn_flat_iff.mp inv, t, tg⟩, rfl⟩

/-!
## Completing to a Cauchy surface and identifying coordinates
-/

open Joint

namespace Tail

variable {M : Mfd 4} {g : Lor M} {T σ : V 3 → M} {P : V 4} {zeroTT : Prop}
    (s : Tail g T P zeroTT)
include s

lemma proper : Tendsto T (cocompact _) (cocompact _) := by
  intro _ v
  obtain ⟨K, c, k⟩ := mem_cocompact.mp v
  exact mem_of_superset (s.spatial K c)
    (fun _ a => k (fun hy => a _ hy (.inl (.refl (mem_univ _)))))

omit s in
private lemma compact_inter {U : Set (V 3)} (u : IsClosed U) (ct : ContinuousOn T U)
    {V : Set M} (v : IsClosed V) (avoid : ∀ᶠ y in cocompact _, T y ∉ V) :
    IsCompact (V ∩ T '' U) := by
  obtain ⟨K, c, k⟩ := mem_cocompact.mp avoid
  have e : V ∩ T '' U = V ∩ T '' (K ∩ U) :=
    Subset.antisymm
      (by
        rintro _ ⟨w, y, h, rfl⟩
        exact ⟨w, y, ⟨not_not.mp (fun n => k n w), h⟩, rfl⟩)
      (inter_subset_inter_right _ (image_mono inter_subset_right))
  rw [e]
  exact ((c.inter_right u).image_of_continuousOn (ct.mono inter_subset_right)).inter_left v

lemma patch (gh : g.GH univ) :
    ∃ S, Split.Piece g univ S ∧ (∀ᶠ y in cocompact _, T y ∈ S) := by
  obtain ⟨W, w, a⟩ := s.acausal
  obtain ⟨t, b⟩ := s.barrier
  obtain ⟨K, _, k⟩ := beyond (s.smooth.and ((eventually_mem_set.mpr w).and b))
  let U := {y : V 3 | K ≤ rad y}
  have u : IsClosed U := isClosed_le continuous_const continuous_rad
  have ct : ContinuousOn T U :=
    fun _ h => (k _ h).1.continuousAt.continuousWithinAt
  refine ⟨T '' U, ⟨subset_univ _, isOpen_univ.sdiff (image_closed u ct s.proper),
     ?_, ?_, ?_, ?_⟩, (far K).mono fun _ h => mem_image_of_mem _ h.le⟩
  · rintro _ ⟨_, hy, rfl⟩ _ ⟨_, hz, rfl⟩ _ l r
    exact gh.strong.antisymm l ((a _ (k _ hy).2.1 _ (k _ hz).2.1 (l.trans r)).symm ▸ r)
  · intro L d v
    exact compact_inter u ct (isClosed_of_closure_subset
      (by simpa only [univ_inter] using gh.relClosed_future d v))
      ((eventually_map.mp (s.spatial L d)).mono fun _ e ⟨_, h, f⟩ => e _ h (.inr f))
  · intro L d v
    exact compact_inter u ct (isClosed_of_closure_subset
      (by simpa only [univ_inter] using gh.relClosed_past d v))
      ((eventually_map.mp (s.spatial L d)).mono fun _ e ⟨_, h, f⟩ => e _ h (.inl f))
  · rintro _ ⟨_, hy, rfl⟩
    obtain ⟨_, ht, ct⟩ := (k _ hy).2.2
    exact ⟨t, ht, ct.mono (fun _ cd => ⟨cd, by rintro ⟨_, hz, rfl⟩; exact (k _ hz).2.2.1⟩)⟩

/-- End coordinates on any full slice containing the spatial tail. -/
lemma marking [Split.API] (mg : g.MG univ σ) (w : ∀ᶠ y in cocompact _, T y ∈ range σ) :
    ∃ e, EndChart e ∧ σ ∘ e =ᶠ[cocompact _] T := by
  obtain ⟨spacetime⟩ := Split.split mg.toDev
  let π : M → V 3 := sp ∘ spacetime.e.symm
  have proj (y) : π (σ y) = y := by
    rw [← spacetime.mark]; exact (congrArg sp (spacetime.left _)).trans (sp_tx ..)
  have cd (x) : CdAt M (flat 3) ∞ π x :=
    (cdAt_flat_iff.mpr contDiff_sp.contDiffAt).comp x (spacetime.cd_symm.cdAt univ_mem)

  let F := π ∘ T
  have eq : σ ∘ F =ᶠ[cocompact _] T := by
    filter_upwards [w] with y hy
    obtain ⟨z, hz⟩ := hy
    change σ (π (T y)) = _
    rw [← hz, proj]
  have t : Tendsto F (cocompact _) (cocompact _) := by
    intro _ v
    obtain ⟨L, c, k⟩ := mem_cocompact.mp v
    rw [mem_map]
    have cut := s.proper ((c.image mg.embedding.continuous).compl_mem_cocompact)
    exact mem_of_superset (inter_mem eq cut) fun _ hy => k (fun n => hy.2 ⟨_, n, hy.1⟩)
  obtain ⟨H, h⟩ := s.coords
  obtain ⟨e, chart, ef⟩ := endChart (G := H ∘ σ) t (by
    filter_upwards [h, s.smooth, eq] with y k smooth eqy
    have e : σ (F y) = T y := eqy
    exact ⟨(cd _).comp _ smooth,
      (show CdAt _ _ ∞ H (σ (F y)) from e.symm ▸ k.2).comp _ (mg.cd.cdAt univ_mem),
      (congrArg H e).trans k.1⟩)
  exact ⟨e, chart, ef.symm ▸ eq⟩

lemma adm [Split.API] [SurfaceAPI] (gh : g.GH univ) (mg : g.MG univ σ) :
    HasADM g univ P zeroTT := by
  obtain ⟨_, piece, w⟩ := s.patch gh
  obtain ⟨τ, mg', sub⟩ := Split.recut_large mg piece
  obtain ⟨e, chart, eq⟩ := s.marking mg' (w.mono fun _ h => sub h)
  refine ⟨τ, mg', e, chart, s.data _ ?_⟩
  obtain ⟨R, _, k⟩ := beyond eq
  filter_upwards [far R] with y hy
  have nh : τ ∘ e =ᶠ[𝓝 y] T :=
    (continuous_rad.continuousAt.eventually (lt_mem_nhds hy)).mono fun _ h => k _ h.le
  have g' : g.cone =ᶠ[𝓝 ((τ ∘ e) y)] g.cone := EventuallyEq.rfl
  have i := SurfaceAPI.first_congr (M := flat 3) g' nh
  have j := SurfaceAPI.dataK_congr (M := flat 3) g' nh
  exact Prod.ext i j

end Tail

public theorem provider [Lor.PathTheory] [Lor.PushAPI] [Lor.LimitAPI]
    [CurvatureAPI] [SurfaceAPI] [Split.API] [ScaleMeter.API] : API where
  read h r comes :=
    let ⟨_, t⟩ := tail h r comes
    t.adm r.ghM r.mg.choose_spec

end Physical.Slice
end

public section
namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.Physical.Slice.provider
end Assembly.Main

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
