module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryCausalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall.BoundaryVerticalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundarySection
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectWallBoundaryExtension
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall.BoundaryRim
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTangentBasic

/-!
# Maximal common part and countable reduction

Cf. ABV §15, SB ADf3.
We follow the usual CBG argument with past sets down to the slice,
initial common part by `adhere`, and exclusion of bad pairs by
`vertical`. We use Zorn on compact posets in place of minimizing
temporal functions. Once the common-part relation is closed, we
use chains of geodesics and the cylindrical marking to find a
countable subfamily covering all developments.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology ContDiff

/-- A reflecting development with variable cut marking as in `Whole`. -/
structure World where
  M : Mfd 4
  W : Wall M
  U : Set M
  σ : V 3 → M
  whole : W.Whole U σ

namespace World

variable (A B : World)

scoped instance : Nonempty A.M := A.whole.nonempty.to_subtype.map Subtype.val

abbrev bed := A.σ '' disk
abbrev F := A.W.h.future A.U A.bed
abbrev P := A.W.h.past A.U A.bed
abbrev causal := A.W.h.Causal A.U
abbrev chron := A.W.h.Chron A.U

def key : IData × (sph 2 → cyl) := ⟨A.W.data A.σ, A.W.rim A.σ⟩

/-- A domain extending down to the slice. -/
structure Stable (D : Set A.M) : Prop where
  ro : RelOpen D A.U
  bed : A.bed ⊆ D
  down : ∀ ⦃x y⦄, x ∈ A.F → A.causal x y → y ∈ D → x ∈ D
  up : ∀ ⦃x y⦄, x ∈ A.P → A.causal y x → y ∈ D → x ∈ D

/-- Identification on a common part. -/
structure Link (D : Set A.M) (f : A.M → B.M) : Prop where
  stable : A.Stable D
  emb : A.W.Emb B.W ∞ D B.U f
  base : EqOn (f ∘ A.σ) B.σ disk

def Mate (x : A.M) (y : B.M) : Prop := ∃ D f, A.Link B D f ∧ x ∈ D ∧ f x = y

def overlap : Set A.M := {x | ∃ y, A.Mate B x y}

lemma clip : A.bed ⊆ A.U := A.whole.cauchy.subset
lemma compact : IsCompact A.bed := A.whole.span.isCompact_image

abbrev rev [Lor.PathTheory] [Lor.LimitAPI] : World :=
  ⟨A.M, A.W.reverse, A.U, A.σ, A.whole.reverse⟩

/-! ## Stable domains and restriction -/

-- Group background hypotheses on internal lemmas.

set_option linter.unusedSectionVars false

variable {A B} {C : World} {D D' : Set A.M} {f f' : A.M → B.M} {x x' : A.M} {y : B.M}
variable [Lor.PathTheory] [Lor.LimitAPI] [CausalAPI]

lemma rev_F (A : World) : A.rev.F = A.P := Lor.reverse_future
lemma rev_P (A : World) : A.rev.P = A.F := Lor.reverse_past
lemma rev_causal : A.rev.causal x x' ↔ A.causal x' x := Lor.reverse_Causal

lemma cl_F (hx : x ∈ A.U) (hc : x ∈ closure A.F) : x ∈ A.F :=
  A.whole.gh.relClosed_future A.compact A.clip ⟨hx, hc⟩

lemma both (hf : x ∈ A.F) (hp : x ∈ A.P) : x ∈ A.bed :=
  A.whole.cauchy.acausal.mem_of_future_of_past hf hp

namespace Stable

lemma top (A : World) : A.Stable A.U :=
  ⟨.refl _, A.clip, fun _ _ hf _ _ => Lor.future_subset hf, fun _ _ hp _ _ => Lor.past_subset hp⟩

lemma inter (d : A.Stable D) (d' : A.Stable D') : A.Stable (D ∩ D') :=
  ⟨d.ro.inter d'.ro, subset_inter d.bed d'.bed,
    fun _ _ hf h hy => ⟨d.down hf h hy.1, d'.down hf h hy.2⟩,
    fun _ _ hp h hy => ⟨d.up hp h hy.1, d'.up hp h hy.2⟩⟩

lemma rev (d : A.Stable D) : A.rev.Stable D := by
  refine ⟨d.ro, d.bed, ?_, ?_⟩
  · rw [rev_F]
    exact fun _ _ hp h => d.up hp (rev_causal.mp h)
  · rw [rev_P]
    exact fun _ _ hf h => d.down hf (rev_causal.mp h)

lemma hit_F {p} (d : A.Stable D) (hp : A.W.h.Line D p) : ∃ t, p t ∈ A.F := by
  by_contra! hn
  refine A.whole.not_ray_past ⟨hp.ray.causalOn, ?_, ?_⟩
  · exact fun t _ => (A.whole.past_or_future (d.ro.subset (hp.mem t))).resolve_right (hn t)
  · intro x hx ht
    have hc := A.whole.gh.causal_of_tendsto (d.ro.subset (hp.mem 0)) (Lor.past_subset hx)
      tendsto_const_nhds ht
      ((eventually_ge_atTop _).mono fun _ hi => (hp.causal hi).mono d.ro.subset)
    exact hp.future x (d.up hx hc (hp.mem 0)) ht

lemma whole (d : A.Stable D) : A.W.Whole D A.σ := by
  refine ⟨A.whole.mono d.ro, A.whole.span, d.bed,
    A.whole.cauchy.acausal.mono d.ro.subset, ?_⟩
  intro p hp
  obtain ⟨t, ht⟩ := d.hit_F hp
  obtain ⟨s, hs⟩ := d.rev.hit_F hp.reverse
  rw [rev_F] at hs
  have hm (t) := d.ro.subset (hp.mem t)
  obtain ⟨_, ⟨v, rfl⟩, hf, hg⟩ := isPreconnected_closed_iff.mp
    (isPreconnected_range hp.continuous) _ _ isClosed_closure isClosed_closure (by
      rintro _ ⟨v, rfl⟩
      exact (A.whole.past_or_future (hm v)).symm.imp
        (fun h => subset_closure h) (fun h => subset_closure h))
    ⟨_, mem_range_self t, subset_closure ht⟩ ⟨_, mem_range_self (-s), subset_closure hs⟩
  exact ⟨v, both (cl_F (hm v) hf)
    (A.whole.gh.relClosed_past A.compact A.clip ⟨hm v, hg⟩)⟩

lemma basic (d : A.Stable D) : A.W.Basic ∞ D := d.whole.toBasic

lemma of_whole {τ} (w : A.W.Whole D τ) (hs : D ⊆ A.U) (he : τ '' disk = A.bed) :
    A.Stable D := by
  refine ⟨w.isOpen.mono hs A.whole.isOpen.subset, he ▸ w.cauchy.subset,
    fun _ _ hf h hy => A.whole.mem_smaller w hs he hf hy h, ?_⟩
  rw [← rev_F]
  exact fun _ _ hp h hy => A.rev.whole.mem_smaller w.reverse hs he hp hy (rev_causal.mpr h)

lemma restrict (d : A.Stable D) (hf : x ∈ A.F) (h : A.causal x x') (hx : x' ∈ D) :
    A.W.h.Causal D x x' :=
  h.restrict fun _ hc ht => d.down (hc.mem_future hf) ht hx

lemma future (d : A.Stable D) (hx : x ∈ D) (hf : x ∈ A.F) : x ∈ A.W.h.future D A.bed := by
  obtain ⟨z, hz, h⟩ := hf
  exact ⟨z, hz, d.restrict (Lor.subset_future A.clip hz) h hx⟩

end Stable

/-! ## Links -/

namespace Link

variable (l : A.Link B D f)
include l

lemma maps : MapsTo f D B.U := l.emb.maps l.stable.basic

lemma mate (hx : x ∈ D) : A.Mate B x (f x) := ⟨D, f, l, hx, rfl⟩

lemma bed : f '' A.bed = B.bed :=
  (image_image ..).trans l.base.image_eq

lemma image : B.Stable (f '' D) :=
  .of_whole (l.stable.whole.image B.whole.toLocal l.emb)
    l.maps.image_subset l.base.image_eq

lemma inverse : ∃ g, B.Link A (f '' D) g ∧ LeftInvOn g f D := by
  obtain ⟨g, hg, hi⟩ := l.emb.exists_inverse l.stable.basic B.whole.toBasic
  refine ⟨g, ⟨l.image, hg.restrict subset_rfl l.stable.ro.subset, ?_⟩, hi⟩
  intro z hz
  rw [Function.comp_apply, ← l.base hz]
  exact hi (l.stable.whole.maps hz)

lemma restrict (d : A.Stable D') (hs : D' ⊆ D) : A.Link B D' f :=
  ⟨d, l.emb.restrict hs subset_rfl, l.base⟩

lemma rev : A.rev.Link B.rev D f :=
  ⟨l.stable.rev, l.emb.reverse, l.base⟩

lemma causal (hf : x ∈ A.F) (h : A.causal x x') (hx : x' ∈ D) : B.causal (f x) (f x') :=
  l.emb.map_causal l.stable.basic B.whole.toBasic (l.stable.restrict hf h hx)

lemma future (hx : x ∈ D) (hf : x ∈ A.F) : f x ∈ B.F := by
  obtain ⟨z, hz, h⟩ := hf
  exact ⟨f z, l.bed ▸ mem_image_of_mem _ hz, l.causal (Lor.subset_future A.clip hz) h hx⟩

lemma pull {E} (e : B.Stable E) : A.Stable (D ∩ f ⁻¹' E) := by
  obtain ⟨g, hg, hi⟩ := l.inverse
  have he : g '' (f '' D ∩ E) = D ∩ f ⁻¹' E := by
    rw [← image_inter_preimage, image_image]
    have h : EqOn (g ∘ f) id (D ∩ f ⁻¹' E) := fun _ hx => hi hx.1
    exact h.image_eq.trans (image_id _)
  exact he ▸ (hg.restrict (l.image.inter e) inter_subset_left).image

lemma trans {E g} (m : B.Link C E g) : A.Link C (D ∩ f ⁻¹' E) (g ∘ f) :=
  ⟨l.pull m.stable, m.emb.comp (l.emb.mono inter_subset_left (fun _ h => h.2))
    (l.pull m.stable).basic, l.base.comp_left.trans m.base⟩

lemma eqOn [SurfaceAPI] [Lor.GeoAPI] (l' : A.Link B D' f') : EqOn f f' (D ∩ D') := by
  have w := (l.stable.inter l'.stable).whole
  exact (l.emb.restrict inter_subset_left subset_rfl).eqOn_of_span
    (l'.emb.restrict inter_subset_right subset_rfl).toImm w.toBasic B.whole.toBasic
    w.connected.2 w.span w.maps (l.base.trans l'.base.symm)

end Link

namespace Mate

lemma left_mem (h : A.Mate B x y) : x ∈ A.U := by
  obtain ⟨_, _, l, hx, _⟩ := h; exact l.stable.ro.subset hx

lemma mem (h : A.Mate B x y) : x ∈ A.overlap B := ⟨_, h⟩

lemma refl (hx : x ∈ A.U) : A.Mate A x x :=
  ⟨_, _, ⟨.top _, A.whole.emb_id, fun _ _ => rfl⟩, hx, rfl⟩

lemma symm (h : A.Mate B x y) : B.Mate A y x := by
  obtain ⟨_, _, l, hx, rfl⟩ := h
  obtain ⟨g, hg, hi⟩ := l.inverse
  exact ⟨_, g, hg, mem_image_of_mem _ hx, hi hx⟩

lemma right_mem (h : A.Mate B x y) : y ∈ B.U := h.symm.left_mem

lemma trans {z} (h : A.Mate B x y) (g : B.Mate C y z) : A.Mate C x z := by
  obtain ⟨_, _, l, hx, rfl⟩ := h
  obtain ⟨_, _, m, hy, rfl⟩ := g
  exact (l.trans m).mate ⟨hx, hy⟩

lemma unique [Lor.GeoAPI] [SurfaceAPI] {z} (h : A.Mate B x y) (g : A.Mate B x z) : y = z := by
  obtain ⟨_, _, l, hx, rfl⟩ := h
  obtain ⟨_, _, m, hx', rfl⟩ := g
  exact l.eqOn m ⟨hx, hx'⟩

end Mate

/-! ## Trimming and initial link -/

def Safe (A : World) (D : Set A.M) (x : A.M) : Prop :=
  ∀ ⦃z⦄, z ∈ A.F → A.causal z x → z ∈ D

def trim (A : World) (D : Set A.M) : Set A.M :=
  {x ∈ A.U | A.Safe D x ∧ A.rev.Safe D x}

lemma safe_of_past (hb : A.bed ⊆ D) (hp : x ∈ A.P) : A.Safe D x :=
  fun _ hf h => hb (both hf (h.mem_past hp))

lemma rev_safe (hb : A.bed ⊆ D) (hf : x ∈ A.F) : A.rev.Safe D x :=
  safe_of_past hb (by rw [rev_P]; exact hf)

lemma trim_sub : A.trim D ⊆ D := by
  rintro x ⟨hx, hf, hp⟩
  rcases A.whole.past_or_future hx with h | h
  · exact hp (by rw [rev_F]; exact h) (.refl hx)
  · exact hf h (.refl hx)

def cone (A : World) (x : A.M) : Set A.M := {z ∈ A.F | A.causal z x}

lemma cone_sub : A.cone x ⊆ A.U := fun _ h => Lor.future_subset h.1

lemma cone_compact (hx : x ∈ A.U) : IsCompact (A.cone x) := by
  convert A.whole.gh.diamond A.compact A.clip isCompact_singleton (singleton_subset_iff.mpr hx)
    using 1
  ext z
  exact (and_congr_right (fun _ => Lor.mem_past_singleton.symm))

lemma Safe.eventually (h : A.Safe D x) (hx : x ∈ A.U) (ho : RelOpen D A.U) :
    ∀ᶠ z in 𝓝[A.U] x, A.Safe D z := by
  obtain ⟨p, hp, rfl, ch⟩ := A.whole.exists_line (by decide) hx
  obtain ⟨O, hop, rfl⟩ := ho.exists_open
  let K := A.cone (p 1) \ O
  have sub : K ⊆ A.U := sdiff_subset.trans cone_sub
  have hn : p 0 ∉ closure (A.W.h.future A.U K) := by
    intro he
    obtain ⟨z, hz, hc⟩ := A.whole.gh.relClosed_future
      ((cone_compact (hp.mem 1)).diff hop) sub ⟨hx, he⟩
    exact hz.2 (h hz.1.1 hc).2
  filter_upwards [mem_nhdsWithin_of_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hn),
    A.whole.eventually_chron_left (by decide) (ch zero_lt_one)] with z hn hc
  intro w hf hw
  refine ⟨hw.left_mem, ?_⟩
  by_contra hh
  exact hn (subset_closure ⟨w, ⟨⟨hf, hw.trans (hc.causal A.whole.goodOn)⟩, hh⟩, hw⟩)

lemma stable_trim (ho : RelOpen D A.U) (hb : A.bed ⊆ D) : A.Stable (A.trim D) := by
  refine ⟨⟨fun _ h => h.1, ?_⟩, ?_, ?_, ?_⟩
  · rintro x ⟨hx, hf, hp⟩
    exact inter_mem self_mem_nhdsWithin (inter_mem (hf.eventually hx ho) (hp.eventually hx ho))
  · exact fun _ h => ⟨A.clip h, safe_of_past hb (Lor.subset_past A.clip h),
      rev_safe hb (Lor.subset_future A.clip h)⟩
  · intro x y hf hc hy
    exact ⟨hc.left_mem, fun _ hg g => hy.2.1 hg (g.trans hc), rev_safe hb hf⟩
  · intro x y hp hc hy
    exact ⟨hc.right_mem, safe_of_past hb hp,
      fun _ hg g => hy.2.2 hg (g.trans (rev_causal.mpr hc))⟩

lemma link_of_key [AdhereAPI] (hk : A.key = B.key) : ∃ D f, A.Link B D f := by
  obtain ⟨f, hc, he⟩ := A.whole.span.adhere B.whole.span
    (congrArg Prod.fst hk) (congrArg Prod.snd hk)
  have hm : MapsTo f A.bed B.U := by
    rintro _ ⟨z, hz, rfl⟩
    exact show (f ∘ A.σ) z ∈ _ from he hz ▸ B.whole.maps hz
  obtain ⟨D, w, hb, i⟩ := hc.restrict B.whole.isOpen hm
  have ro := (A.whole.isOpen.inter w.isOpen).mono inter_subset_left A.whole.isOpen.subset
  exact ⟨_, f, stable_trim ro (subset_inter A.clip hb),
    i.restrict (trim_sub.trans inter_subset_right) subset_rfl, he⟩

/-! ## Maximal link -/

lemma Link.sub (l : A.Link B D f) : D ⊆ A.overlap B := fun _ hx => (l.mate hx).mem

lemma overlap_open (A B : World) : RelOpen (A.overlap B) A.U := by
  refine ⟨?_, ?_⟩
  · rintro x ⟨_, h⟩
    exact h.left_mem
  · rintro x ⟨_, _, _, l, hx, _⟩
    exact mem_of_superset (l.stable.ro.mem _ hx) l.sub

lemma link_exists (d : A.Stable D) (hi : InjOn f D) (hb : EqOn (f ∘ A.σ) B.σ disk)
    (loc : ∀ x ∈ D, ∃ E g, RelOpen E A.U ∧ x ∈ E ∧ A.W.Emb B.W ∞ E B.U g ∧ EqOn g f E) :
    ∃ g, A.Link B D g := by
  obtain ⟨g, i, he⟩ := globalize_imm (f := f) d.basic B.whole.toBasic (by
    intro x hx
    obtain ⟨E, g, ro, he, e, eq⟩ := loc x hx
    refine ⟨g, ⟨_, (d.ro.inter ro).mono inter_subset_left d.ro.subset, ⟨hx, he⟩,
      e.toImm.restrict inter_subset_right subset_rfl⟩, ?_⟩
    rw [d.ro.nhds_eq hx]
    exact mem_of_superset (ro.mem _ he) (fun _ hy => eq hy))
  exact ⟨g, d, ⟨i, hi.congr he.symm⟩, fun _ hz => (he (d.whole.maps hz)).trans (hb hz)⟩

variable [SurfaceAPI] [Lor.GeoAPI]

lemma overlap_exists (a : A.Link B D f) : ∃ g, A.Link B (A.overlap B) g := by
  have d : A.Stable (A.overlap B) := by
    refine ⟨A.overlap_open _, a.stable.bed.trans a.sub, ?_, ?_⟩
    · rintro x y hx h ⟨_, _, _, l, hy, _⟩
      exact l.sub (l.stable.down hx h hy)
    · rintro x y hx h ⟨_, _, _, l, hy, _⟩
      exact l.sub (l.stable.up hx h hy)
  choose! g hg using (show ∀ x ∈ A.overlap B, ∃ y, A.Mate B x y from fun _ hx => hx)
  apply link_exists (f := g) d
  · intro x hx y hy e
    exact (hg x hx).symm.unique (by rw [e]; exact (hg y hy).symm)
  · intro z hz
    exact ((hg _ (d.whole.maps hz)).unique (a.mate (a.stable.whole.maps hz))).trans (a.base hz)
  · rintro x ⟨_, _, _, l, hx, _⟩
    exact ⟨_, _, l.stable.ro, hx, l.emb, fun _ hz => (l.mate hz).unique (hg _ (l.sub hz))⟩

lemma overlap_link [AdhereAPI] (hk : A.key = B.key) : ∃ f, A.Link B (A.overlap B) f := by
  obtain ⟨_, _, l⟩ := link_of_key hk
  exact overlap_exists l

lemma Link.graph (l : A.Link B (A.overlap B) f) :
    A.Mate B x y ↔ x ∈ A.overlap B ∧ f x = y :=
  ⟨fun h => ⟨h.mem, (l.mate h.mem).unique h⟩,
   fun ⟨hx, he⟩ => he ▸ l.mate hx⟩

lemma rev_mate : A.rev.Mate B.rev x y ↔ A.Mate B x y := by
  constructor
  · rintro ⟨D, f, l, hx, rfl⟩
    have w : A.W.reverse.reverse.Whole D A.σ := l.stable.whole.reverse
    have e : A.W.reverse.reverse.Emb B.W.reverse.reverse ∞ D B.U f := l.emb.reverse
    rw [reverse_reverse] at w
    rw [reverse_reverse, reverse_reverse] at e
    exact ⟨D, f, ⟨.of_whole w l.stable.ro.subset rfl, e, l.base⟩, hx, rfl⟩
  · rintro ⟨_, _, l, hx, rfl⟩
    exact l.rev.mate hx

/-! ## Bad pairs -/

def graph (A B : World) : Set (A.M × B.M) := {p | A.Mate B p.1 p.2}

lemma graph_mem (hx : x ∈ A.overlap B) (hc : (x, y) ∈ closure (graph A B)) :
    A.Mate B x y := by
  obtain ⟨_, D, f, l, hx, _⟩ := hx
  suffices f x = y by exact this ▸ l.mate hx
  obtain ⟨s, hs, ht⟩ := mem_closure_iff_seq_limit.mp hc
  change ∀ n : ℕ, A.Mate B (s n).1 (s n).2 at hs
  have ht' := tendsto_nhdsWithin_iff.mpr ⟨ht.fst_nhds, Eventually.of_forall fun n => (hs n).left_mem⟩
  refine tendsto_nhds_unique_of_eventuallyEq
    ((l.emb.cdNear.cdAt hx).continuousAt.tendsto.comp ht.fst_nhds) ht.snd_nhds ?_
  filter_upwards [ht' (l.stable.ro.mem _ hx)] with n hn
  exact (l.mate hn).unique (hs n)

private lemma min_compact {X : Type} [TopologicalSpace X] [T2Space X] {S : Set X}
    (hne : S.Nonempty) (r : X → X → Prop) (refl : ∀ x ∈ S, r x x)
    (tr : ∀ ⦃x y z⦄, r x y → r y z → r x z)
    (hc : ∀ x ∈ S, IsCompact {y ∈ S | r y x}) :
    ∃ x ∈ S, ∀ y ∈ S, r y x → r x y := by
  let R (x y : S) := r y x
  have : Std.Refl R := ⟨fun x => refl x x.2⟩
  have ub (c) (h : IsChain R c) : ∃ x, ∀ y ∈ c, R y x := by
    rcases c.eq_empty_or_nonempty with rfl|hn
    · exact ⟨hne.to_subtype.some, fun _ hy => hy.elim⟩
    have := hn.to_subtype
    let K (a : c) := {y ∈ S | r y a.val}
    have dir : Directed (· ⊇ ·) K := by
      intro i j
      obtain ⟨k, hk, hi, hj⟩ := h.directedOn _ i.2 _ j.2
      exact ⟨⟨k, hk⟩, fun _ e => ⟨e.1, tr e.2 hi⟩, fun _ e => ⟨e.1, tr e.2 hj⟩⟩
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed K dir
      (fun i => ⟨_, i.val.2, refl _ i.val.2⟩)
      (fun i => hc _ i.val.2) (fun i => (hc _ i.val.2).isClosed)
    rw [mem_iInter] at hx
    exact ⟨⟨_, (hx Classical.ofNonempty).1⟩, fun y hy => (hx ⟨y, hy⟩).2⟩
  obtain ⟨m, hm⟩ := exists_maximal_of_chains_bounded ub (fun a b => tr b a)
  exact ⟨_, m.2, fun y hy => hm ⟨y, hy⟩⟩

structure Bad (A B : World) (x : A.M) (y : B.M) : Prop where
  left : x ∈ A.F
  right : y ∈ B.F
  cl : (x, y) ∈ closure (graph A B)
  miss : x ∉ A.overlap B

structure First (A B : World) (x : A.M) (y : B.M) : Prop extends Bad A B x y where
  min : ∀ ⦃z w⦄, A.Bad B z w → A.causal z x → B.causal w y → z = x ∧ w = y

lemma Bad.symm (b : A.Bad B x y) : B.Bad A y x := by
  have hc := MapsTo.closure (show MapsTo Prod.swap (graph A B) (graph B A)
    from fun _ h => Mate.symm h) continuous_swap b.cl
  exact ⟨b.right, b.left, hc, fun h => b.miss (graph_mem h hc).symm.mem⟩

lemma Bad.first (b : A.Bad B x y) : ∃ z w, A.First B z w := by
  let S := {p : A.M × B.M | A.Bad B p.1 p.2}
  let r (p q : A.M × B.M) := A.causal p.1 q.1 ∧ B.causal p.2 q.2
  have hc (p) (hp : p ∈ S) : IsCompact {q ∈ S | r q p} := by
    obtain ⟨O, ho, he⟩ := (A.overlap_open B).exists_open
    change A.Bad B _ _ at hp
    have eq : {q ∈ S | r q p} =
        ((A.cone p.1 ×ˢ B.cone p.2) ∩ closure (graph A B)) \ (Prod.fst ⁻¹' O) := by
      ext ⟨z, w⟩
      constructor
      · rintro ⟨⟨zl, wr, c, m⟩, az, aw⟩
        rw [he] at m
        exact ⟨⟨⟨⟨zl, az⟩, wr, aw⟩, c⟩, fun h => m ⟨az.left_mem, h⟩⟩
      · rintro ⟨⟨⟨⟨zl, az⟩, wr, aw⟩, c⟩, n⟩
        refine ⟨⟨zl, wr, c, ?_⟩, az, aw⟩
        rw [he]
        exact fun h => n h.2
    rw [eq]
    exact (((cone_compact (Lor.future_subset hp.left)).prod
      (cone_compact (Lor.future_subset hp.right))).inter_right isClosed_closure).diff
      (ho.preimage continuous_fst)
  obtain ⟨⟨z, w⟩, hz, hm⟩ := min_compact (show S.Nonempty from ⟨(x, y), b⟩) r
    (fun _ h => ⟨.refl (Lor.future_subset (Bad.left h)), .refl (Lor.future_subset (Bad.right h))⟩)
    (fun _ _ _ h k => ⟨h.1.trans k.1, h.2.trans k.2⟩) hc
  refine ⟨z, w, hz, ?_⟩
  intro z' w' h a c
  have g := hm (z', w') h ⟨a, c⟩
  exact ⟨A.whole.gh.strong.antisymm a g.1, B.whole.gh.strong.antisymm c g.2⟩

/-! ## Predecessors of a bad pair -/

abbrev high (A : World) := A.F \ A.bed

lemma high_mem (hx : x ∈ A.high) : A.high ∈ 𝓝[A.U] x := by
  obtain ⟨hf, hn⟩ := hx
  rw [show A.F = _ from A.whole.future_eq_union] at hf
  obtain ⟨z, hz, c⟩ := hf.resolve_left hn
  filter_upwards [A.whole.eventually_chron_right (by decide) c, mem_nhdsWithin_of_mem_nhds
    (A.compact.isClosed.isOpen_compl.mem_nhds hn)] with _ g k
  exact ⟨⟨_, hz, g.causal A.whole.goodOn⟩, k⟩

lemma high_closure (hx : x ∈ A.high) (c : A.causal x x') :
    x ∈ closure {z ∈ A.high | A.chron z x'} := by
  obtain ⟨p, hp, rfl, g⟩ := A.whole.exists_line (by decide) c.left_mem
  have ht : Tendsto p (𝓝[<] 0) (𝓝 (p 0)) := hp.continuous.continuousWithinAt
  apply mem_closure_of_tendsto ht
  have ht' := tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall hp.mem⟩
  filter_upwards [ht' (high_mem hx), self_mem_nhdsWithin] with z hz hn
  exact ⟨hz, (A.whole.pushUp (by decide)).left (g hn) c⟩

namespace First

variable (b : A.First B x y) (l : A.Link B (A.overlap B) f)
include b

lemma left_mem : x ∈ A.U := Lor.future_subset b.left
lemma right_mem : y ∈ B.U := Lor.future_subset b.right

lemma closed_cone {K : Set B.M} (hc : IsCompact K) :
    IsClosed {z ∈ A.cone x | ∃ w ∈ K, (z, w) ∈ closure (graph A B)} := by
  convert ((((cone_compact b.left_mem).prod hc).inter_right
    (isClosed_closure (s := graph A B))).image continuous_fst).isClosed using 1
  ext z
  constructor
  · rintro ⟨hz, w, hw, h⟩
    exact ⟨(z, w), ⟨⟨hz, hw⟩, h⟩, rfl⟩
  · rintro ⟨p, ⟨⟨hz, hw⟩, h⟩, rfl⟩
    exact ⟨hz, p.2, hw, h⟩

include l

lemma pred_chron (hf : x' ∈ A.F) (hc : A.chron x' x) :
    x' ∈ A.overlap B ∧ f x' ∈ B.cone y := by
  obtain ⟨s, hs, ht⟩ := mem_closure_iff_seq_limit.mp b.cl
  have sm n := l.graph.mp (hs n)
  have hu := tendsto_nhdsWithin_iff.mpr ⟨ht.fst_nhds, Eventually.of_forall
    fun n => l.stable.ro.subset (sm n).1⟩
  have hc' : ∀ᶠ n in atTop, A.causal x' (s n).1 :=
    (hu.eventually (A.whole.eventually_chron_right (by decide) hc)).mono fun _ h =>
      h.causal A.whole.goodOn
  obtain ⟨n, hn⟩ := hc'.exists
  have hx := l.stable.down hf hn (sm n).1
  refine ⟨hx, l.future hx hf, B.whole.gh.causal_of_tendsto
    (l.maps hx) b.right_mem tendsto_const_nhds ht.snd_nhds ?_⟩
  filter_upwards [hc'] with k hk
  rw [← (sm k).2]
  exact l.causal hf hk (sm k).1

lemma pred_high (hf : x' ∈ A.high) (hc : A.causal x' x) (hne : x' ≠ x) :
    x' ∈ A.overlap B ∧ f x' ∈ B.cone y := by
  have H := closure_minimal (s := {z ∈ A.high | A.chron z x}) (by
      rintro z ⟨hz, g⟩
      obtain ⟨hd, hw⟩ := b.pred_chron l hz.1 g
      exact ⟨⟨hz.1, g.causal A.whole.goodOn⟩, f z, hw, subset_closure (l.mate hd)⟩)
    (b.closed_cone (cone_compact b.right_mem)) (high_closure hf hc)
  obtain ⟨-, w, hw, h⟩ := H
  have hx : x' ∈ A.overlap B := by
    by_contra hn
    exact hne (b.min ⟨hf.1, hw.1, h, hn⟩ hc hw.2).1
  exact ⟨hx, (l.graph.mp (graph_mem hx h)).2.symm ▸ hw⟩

lemma pred (hf : x' ∈ A.F) (hc : A.causal x' x) (hne : x' ≠ x) :
    x' ∈ A.overlap B := by
  by_cases h : x' ∈ A.bed
  · exact l.stable.bed h
  · exact (b.pred_high l ⟨hf, h⟩ hc hne).1

lemma lim : Tendsto f (𝓝[{z ∈ A.high | A.causal z x ∧ z ≠ x}] x) (𝓝 y) := by
  apply tendsto_nhds.mpr
  intro O ho hy
  have hn : x ∉ {z ∈ A.cone x | ∃ w ∈ B.cone y \ O, (z, w) ∈ closure (graph A B)} := by
    rintro ⟨hz, w, ⟨hw, n⟩, g⟩
    have e := (b.min ⟨hz.1, hw.1, g, b.miss⟩ hz.2 hw.2).2
    exact n (e.symm ▸ hy)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    ((b.closed_cone ((cone_compact b.right_mem).diff ho)).isOpen_compl.mem_nhds hn)]
  rintro z ⟨hz, c, n⟩ hg
  obtain ⟨h, w⟩ := b.pred_high l hz c n
  by_contra he
  exact hg ⟨⟨hz.1, c⟩, f z, ⟨w, he⟩, subset_closure (l.mate h)⟩

end First

/-! ## Enlarging the common part -/

lemma high_sub (A : World) : A.high ⊆ A.U := sdiff_subset.trans Lor.future_subset

lemma Stable.past (d : A.Stable D) : A.W.h.PastSet A.high D :=
  fun _ _ hc => d.down hc.left_mem.1 (hc.mono A.high_sub)

lemma Link.extend (l : A.Link B D f) {S g} (ro : RelOpen S A.U)
    (e : A.W.Emb B.W ∞ S B.U g) (eq : EqOn g f (S ∩ D))
    (inv : ∀ z ∈ S, g z ∈ f '' D ↔ z ∈ D) :
    ∃ h, A.Link B (A.trim (D ∪ S)) h := by
  classical
  have d := l.stable.ro
  have u : RelOpen (D ∪ S) A.U := by
    refine ⟨union_subset d.subset ro.subset, ?_⟩
    rintro z (h | h)
    · exact mem_of_superset (d.mem _ h) subset_union_left
    · exact mem_of_superset (ro.mem _ h) subset_union_right
  let h := D.piecewise f g
  have hf : EqOn h f D := fun _ hz => ite_eq_left hz
  have hg : EqOn h g S := by
    intro z hz
    by_cases h : z ∈ D
    · exact (hf h).trans (eq ⟨hz, h⟩).symm
    · exact ite_eq_right h
  have cross {z w} (hz : z ∈ D) (hw : w ∈ S) (he : h z = h w) : z = w := by
    rw [hf hz, hg hw] at he
    have hd := (inv w hw).mp ⟨z, hz, he⟩
    exact l.emb.injOn hz hd (he.trans (eq ⟨hw, hd⟩))
  have hi : InjOn h (D ∪ S) := by
    rintro z (hz|hz) w (hw|hw) he
    · exact (l.emb.injOn.congr hf.symm) hz hw he
    · exact cross hz hw he
    · exact (cross hw hz he.symm).symm
    · exact (e.injOn.congr hg.symm) hz hw he
  refine link_exists (stable_trim u (l.stable.bed.trans subset_union_left)) (hi.mono trim_sub)
    (fun _ hz => (hf (l.stable.whole.maps hz)).trans (l.base hz)) ?_
  intro z hz
  rcases trim_sub hz with h | h
  · exact ⟨_, _, d, h, l.emb, hf.symm⟩
  · exact ⟨_, _, ro, h, e, hg.symm⟩

variable [VerticalAPI]

lemma First.false (b : A.First B x y) (l : A.Link B (A.overlap B) f) : False := by
  have hx : x ∈ A.high := ⟨b.left, fun h => b.miss (l.stable.bed h)⟩
  obtain ⟨_, i, -⟩ := l.inverse
  have hy : y ∈ B.high := ⟨b.right, fun h => b.symm.miss (i.sub (i.stable.bed h))⟩
  obtain ⟨S, g, hs, ro, e, -, eq, inv⟩ := VerticalAPI.vertical A.whole.toLocal B.whole.toLocal
    l.stable.ro l.emb b.left_mem b.right_mem (high_mem hx) (high_mem hy)
    l.stable.past l.image.past
    (fun _ ⟨c, n⟩ => b.pred l c.left_mem.1 (c.mono A.high_sub) n)
    ((b.lim l).mono_left (nhdsWithin_mono x fun _ ⟨c, n⟩ =>
      ⟨c.left_mem, c.mono A.high_sub, n⟩))
  obtain ⟨_, a⟩ := l.extend ro e eq inv
  refine b.miss (a.sub ⟨b.left_mem, ?_, rev_safe (l.stable.bed.trans subset_union_left) b.left⟩)
  intro z hz c
  by_cases h : z = x
  · exact .inr (h ▸ hs)
  · exact .inl (b.pred l hz c h)

def futureGraph (A B : World) : Set (A.M × B.M) := (A.F ×ˢ B.F) ∩ A.graph B

lemma futureGraph_mem (hx : x ∈ A.U) (hy : y ∈ B.U) (h : (x, y) ∈ closure (A.futureGraph B)) :
    A.Mate B x y := by
  obtain ⟨_, -, _, _, l₀, -⟩ := closure_nonempty_iff.mp ⟨_, h⟩
  have hc : (x, y) ∈ closure (A.graph B) := closure_mono inter_subset_right h
  apply fun g => graph_mem g hc
  by_contra hn
  have hf := closure_mono (show A.futureGraph B ⊆ A.F ×ˢ B.F from inter_subset_left) h
  rw [closure_prod_eq] at hf
  obtain ⟨z, w, b⟩ := Bad.first ⟨cl_F hx hf.1, cl_F hy hf.2, hc, hn⟩
  obtain ⟨_, l⟩ := overlap_exists l₀
  exact b.false l

/-- The maximal common part has relatively closed graph (Hausdorff property). -/
theorem mate_closure (hx : x ∈ A.U) (hy : y ∈ B.U) (h : (x, y) ∈ closure (A.graph B)) :
    A.Mate B x y := by
  have hs : A.graph B ⊆ A.futureGraph B ∪ A.rev.futureGraph B.rev := by
    rintro ⟨z, w⟩ m
    change A.Mate B z w at m
    obtain ⟨_, _, l, hz, rfl⟩ := m
    rcases A.whole.past_or_future (l.stable.ro.subset hz) with t|t
    · have t : z ∈ A.rev.F := by rw [rev_F]; exact t
      exact .inr ⟨⟨t, l.rev.future hz t⟩, l.rev.mate hz⟩
    · exact .inl ⟨⟨t, l.future hz t⟩, l.mate hz⟩
  have hc := closure_mono hs h
  rw [closure_union] at hc
  rcases hc with t|t
  · exact futureGraph_mem hx hy t
  · exact rev_mate.mp (futureGraph_mem hx hy t)

/-! ## Following geodesics and face markings -/

lemma follow {p : ℝ → A.M} {q : ℝ → B.M}
    (cp : ContinuousOn p (Icc 0 1)) (cq : ContinuousOn q (Icc 0 1))
    (pu : MapsTo p (Icc 0 1) A.U) (qu : MapsTo q (Icc 0 1) B.U)
    (start : p 0 ∈ A.overlap B)
    (lift : ∀ t ∈ Icc 0 1, MapsTo p (Icc 0 t) (A.overlap B) → A.Mate B (p t) (q t)) :
    A.Mate B (p 1) (q 1) := by
  let S := {t | A.Mate B (p t) (q t)}
  have hc : IsClosed (S ∩ Icc 0 1) := by
    have h := (cp.prodMk cq).preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_closure (s := A.graph B))
    convert h using 1
    ext t
    exact ⟨fun ht => ⟨ht.2, subset_closure ht.1⟩,
      fun ht => ⟨mate_closure (pu ht.1) (qu ht.1) ht.2, ht.1⟩⟩
  refine hc.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset ?_ ?_
    (right_mem_Icc.mpr zero_le_one)
  · refine lift 0 (left_mem_Icc.mpr zero_le_one) ?_
    simpa only [Icc_self, mapsTo_singleton] using start
  · intro t ht m
    have hm : MapsTo p (Icc 0 t) (A.overlap B) := fun _ hs => Mate.mem (m hs)
    have hu := Icc_mem_nhdsGT_of_mem ht
    have he := (cp t (Ico_subset_Icc_self ht)).tendsto_nhdsWithin pu
      ((A.overlap_open B).mem _ (hm (right_mem_Icc.mpr ht.1)))
    obtain ⟨v, hv, g⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (nhdsWithin_le_of_mem hu he)
    filter_upwards [hu, Icc_mem_nhdsGT hv] with s hs sv
    apply lift s hs
    intro w hw
    rcases le_or_gt w t with h | h
    · exact hm ⟨hw.1, h⟩
    · exact g ⟨h, hw.2.trans sv.2⟩

def Fellow (A B : World) (p : Tangent A.M) (q : Tangent B.M) : Prop :=
  ∃ D f, A.Link B D f ∧ p.base ∈ interior D ∧ tangentMap A.M B.M f p = q

variable {p : Tangent A.M} {q : Tangent B.M} {r : Tangent C.M}

lemma Fellow.trans (h : A.Fellow B p q) (h' : B.Fellow C q r) : A.Fellow C p r := by
  obtain ⟨D, f, l, hx, rfl⟩ := h
  obtain ⟨E, g, m, hy, rfl⟩ := h'
  have hf := l.emb.cdAt_one (interior_subset hx)
  refine ⟨_, _, l.trans m, mem_interior_iff_mem_nhds.mpr ?_, tangentMap_comp _
    (m.emb.cdAt_one (interior_subset hy)) hf⟩
  exact inter_mem (mem_interior_iff_mem_nhds.mp hx)
    (hf.continuousAt (mem_interior_iff_mem_nhds.mp hy))

lemma Link.tangent_eq (l : A.Link B D f) (l' : A.Link B D' f')
    (hx : p.base ∈ interior D) (hx' : p.base ∈ interior D') :
    tangentMap A.M B.M f p = tangentMap A.M B.M f' p := by
  have e := l.eqOn l' |>.eventuallyEq_of_mem
    (inter_mem (mem_interior_iff_mem_nhds.mp hx) (mem_interior_iff_mem_nhds.mp hx'))
  unfold tangentMap
  rw [jac_congr e, e.self_of_nhds]

lemma Fellow.unique {q'} (h : A.Fellow B p q) (h' : A.Fellow B p q') : q = q' := by
  obtain ⟨_, _, l, hx, rfl⟩ := h
  obtain ⟨_, _, l', hx', rfl⟩ := h'
  exact l.tangent_eq l' hx hx'

lemma Fellow.refl (hp : p.base ∈ interior A.U) : A.Fellow A p p :=
  ⟨_, _, ⟨.top _, A.whole.emb_id, fun _ _ => rfl⟩, hp, by rw [tangentMap_id]; rfl⟩

lemma fellow_exists (hp : p.base ∈ interior A.U) (hx : p.base ∈ A.overlap B) :
    ∃ q, A.Fellow B p q := by
  obtain ⟨_, D, f, l, hx, -⟩ := hx
  exact ⟨_, D, f, l, by rw [l.stable.ro.interior_eq]; exact ⟨hx, hp⟩, rfl⟩

lemma Fellow.symm (h : A.Fellow B p q) : B.Fellow A q p := by
  obtain ⟨_, f, l, hx, rfl⟩ := id h
  have hp := interior_mono l.stable.ro.subset hx
  obtain ⟨w, g⟩ := fellow_exists (p := tangentMap A.M B.M f p)
    (l.emb.phys.mapsTo hx) (l.mate (interior_subset hx)).symm.mem
  exact (h.trans g).unique (.refl hp) ▸ g

abbrev life (A : World) := A.W.g.Lives (interior A.U)
abbrev exp (A : World) := A.W.g.exp (interior A.U)
abbrev pos (A : World) := A.W.g.pos (interior A.U)

lemma reg (A : World) : A.W.g.Regular 2 (interior A.U) := A.whole.phys.of_le (by decide)

lemma path (h : A.life p 1) :
    (∀ t ∈ Icc (0:ℝ) 1, A.life p t) ∧ ContinuousOn (A.pos p) (Icc 0 1) ∧
    MapsTo (A.pos p) (Icc 0 1) A.U := by
  have l (t) (ht : t ∈ Icc (0:ℝ) 1) := h.of_mem (Icc_subset_uIcc ht)
  exact ⟨l, fun _ ht => ((l _ ht).continuousAt_path A.reg).continuousWithinAt,
    fun _ ht => interior_subset (l _ ht).pos_mem⟩

lemma Fellow.exp (h : A.Fellow B p q) (hp : A.life p 1) (hq : B.life q 1) :
    A.Mate B (A.exp p) (B.exp q) := by
  obtain ⟨D, f, k, hx, eq⟩ := h
  obtain ⟨g, l⟩ := overlap_exists k
  have hx' := interior_mono k.sub hx
  rw [k.tangent_eq l hx hx'] at eq
  subst q
  obtain ⟨hl, cp, pu⟩ := path hp
  refine follow cp (path hq).2.1 pu (path hq).2.2 ?_ ?_
  · rw [Lor.pos_zero]
    exact interior_subset hx'
  intro t ht m
  have L : A.W.g.Lives (interior (A.overlap B)) p t := by
    apply (hl t ht).restrict A.reg
    rw [uIcc_of_le ht.1, l.stable.ro.interior_eq]
    exact fun s hs => ⟨m hs, (hl _ ⟨hs.1, hs.2.trans ht.2⟩).pos_mem⟩
  apply l.graph.mpr
  refine ⟨m (right_mem_Icc.mpr ht.1), ?_⟩
  rw [L.pos_mono A.reg (interior_mono l.stable.ro.subset)]
  exact (l.emb.phys.of_le (by decide)).map_pos (l.stable.whole.phys.of_le (by decide)) B.reg L

lemma vertical_segment {u v : ℝ} {θ : sph 2} (hu : (u, θ) ∈ A.W.dom A.U)
    (hv : (v, θ) ∈ A.W.dom A.U) :
    MapsTo (fun t : ℝ => (AffineMap.lineMap u v t, θ)) (Icc 0 1) (A.W.dom A.U) := by
  have ch {s t : ℝ} (h : s ≤ t) : cylLE (s, θ) (t, θ) := by
    change Real.arccos _ ≤ t - s
    rw [θ.2, Real.arccos_one]
    exact sub_nonneg.mpr h
  intro t ht
  have e := lineMap_mem_segment ℝ u v ht
  rw [segment_eq_uIcc, mem_uIcc] at e
  rcases e with h | h
  · exact A.whole.dom_between hu hv (ch h.1) (ch h.2)
  · exact A.whole.dom_between hv hu (ch h.1) (ch h.2)

variable [AdhereAPI]

lemma mate_param (hk : A.key = B.key) {z : cyl}
    (ha : z ∈ A.W.dom A.U) (hb : z ∈ B.W.dom B.U) :
    A.Mate B (A.W.param A.U z) (B.W.param B.U z) := by
  obtain ⟨v, θ⟩ := z
  obtain ⟨w, hw⟩ := A.whole.span.angle.2 θ
  let u : ℝ := (A.W.rim A.σ w).1
  have he : A.W.rim A.σ w = (u, θ) := Prod.ext rfl hw
  let r (t : ℝ) : cyl := (AffineMap.lineMap u v t, θ)
  have cr : Continuous r := AffineMap.lineMap_continuous.prodMk continuous_const
  have ra : MapsTo r (Icc 0 1) (A.W.dom A.U) := vertical_segment
    ⟨_, A.whole.boundary w, he⟩ ha
  have hb' : B.W.rim B.σ w = _ := (congrFun (congrArg Prod.snd hk.symm) w).trans he
  have rb : MapsTo r (Icc 0 1) (B.W.dom B.U) := vertical_segment
    ⟨_, B.whole.boundary w, hb'⟩ hb
  obtain ⟨f, l⟩ := overlap_link hk
  have p := A.whole.toGood.isParam
  have q := B.whole.toGood.isParam
  rw [show ((v, θ) : cyl) = r 1 by simp [r]]
  refine follow (p.cd.continuousOn.comp cr.continuousOn ra)
    (q.cd.continuousOn.comp cr.continuousOn rb)
    (fun _ ht => (p.maps (ra ht)).1) (fun _ ht => (q.maps (rb ht)).1) ?_ ?_
  · rw [Function.comp_apply, show r 0 = (u, θ) by simp [r], ← he, rim,
      A.whole.toGood.param_mark (A.whole.boundary w)]
    exact l.stable.whole.maps (sphere_mem_disk w)
  intro t ht m
  have hx := m (right_mem_Icc.mpr ht.1)
  have hf : (A.W.param A.U ∘ r) t ∈ A.W.face (A.overlap B) := ⟨hx, (p.maps (ra ht)).2⟩
  exact l.graph.mpr ⟨hx, B.whole.toGood.injOn (l.emb.face hf) (q.maps (rb ht))
    ((l.emb.mark hf).trans ((p.mark _ (ra ht)).trans (q.mark _ (rb ht)).symm))⟩

/-! ## Reduction to countably many worlds -/

def shot (A B : World) : Set (Tangent A.M) :=
  {p | ∃ q, A.Fellow B p q ∧ B.life q 1}

lemma shot_open (A B : World) : IsOpen (A.shot B) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨_, ⟨D, f, l, hx, rfl⟩, h⟩
  have hc := continuousAt_tangentMap (p := p) (l.emb.cdAt_one (interior_subset hx))
  filter_upwards [(isOpen_interior.preimage Tangent.continuous_base).mem_nhds hx,
    hc (h.eventually_phase B.reg)] with z hz h
  exact ⟨_, ⟨_, _, l, hz, rfl⟩, h⟩

lemma reach_of_exp {G : Set A.M} (ho : IsOpen G) (hne : (interior A.U ∩ G).Nonempty)
    (step : ∀ p, A.life p 1 → p.base ∈ G → A.exp p ∈ G) :
    interior A.U ⊆ G := by
  have conn := A.whole.interior_preconnected A.whole.connected.2
  apply conn.subset_of_closure_inter_subset ho hne
  rintro x ⟨hx, hu⟩
  obtain ⟨Ω, n, h, hs⟩ := A.reg.exists_normal hu univ_mem
  obtain ⟨y, hy, hg⟩ := mem_closure_iff.mp hx Ω n.isOpen h
  have sub := hs.trans inter_subset_left
  have l := n.lives_log hy h
  rw [← n.exp_log hy h, Lor.exp, ← l.pos_mono A.reg sub]
  exact step _ (l.mono sub) hg

private lemma countable_expand {X : Type*} (f : X → Set X) (h : ∀ x, (f x).Countable)
    {s : Set X} (hs : s.Countable) :
    ∃ t : Set X, t.Countable ∧ s ⊆ t ∧ ∀ x ∈ t, f x ⊆ t := by
  let r : ℕ → Set X := Nat.rec s (fun _ u => ⋃ x ∈ u, f x)
  refine ⟨⋃ n, r n, countable_iUnion ?_, subset_iUnion r 0, ?_⟩
  · intro n
    induction n with
    | zero => exact hs
    | succ n ih => exact ih.biUnion (fun x _ => h x)
  · intro x hx y hy
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    exact subset_iUnion r (n+1) (mem_biUnion hn hy)

/-- A countable family covering all developments of given data. -/
theorem family (C : World) :
    ∃ F : ℕ → World, (∀ i, (F i).key = C.key) ∧
      ∀ A : World, A.key = C.key → ∀ x ∈ A.U, ∃ i, x ∈ A.overlap (F i) := by
  let I := {A : World // A.key = C.key}
  let c : I := ⟨C, rfl⟩
  let dom (i : I) := i.1.W.dom i.1.U
  obtain ⟨T, ht, he⟩ := TopologicalSpace.isOpen_iUnion_countable dom
    (fun i => i.1.whole.dom_open)
  choose f hf hes using fun i : I => TopologicalSpace.isOpen_iUnion_countable
    (fun j : I => i.1.shot j.1) (fun _ => shot_open _ _)
  obtain ⟨S, hs, sub, grow⟩ := countable_expand f hf (ht.insert c)
  have hc : c ∈ S := sub (mem_insert _ _)
  obtain ⟨F, hF⟩ := hs.exists_eq_range ⟨_, hc⟩
  refine ⟨fun n => (F n).1, fun n => (F n).2, ?_⟩
  intro A hk x hx
  let a : I := ⟨A, hk⟩
  suffices ∃ i ∈ S, x ∈ A.overlap i.1 by
    rw [hF] at this
    obtain ⟨_, ⟨n, rfl⟩, g⟩ := this
    exact ⟨n, g⟩
  rcases A.whole.dichotomy hx with h | h
  · let G := ⋃ i ∈ S, interior (A.overlap i.1)
    suffices x ∈ G by
      obtain ⟨i, hi, hg⟩ := mem_iUnion₂.mp this
      exact ⟨i, hi, interior_subset hg⟩
    refine reach_of_exp (isOpen_biUnion (fun _ _ => isOpen_interior)) ?_ ?_ h
    · obtain ⟨_, l⟩ := overlap_link hk
      have h0 := l.stable.whole.maps_interior zero_mem_interior_disk
      exact ⟨_, interior_mono l.stable.ro.subset h0, mem_biUnion hc h0⟩
    intro p hp hg
    obtain ⟨i, hi, hg⟩ := mem_iUnion₂.mp hg
    obtain ⟨q, v⟩ := fellow_exists hp.base_mem (interior_subset hg)
    have hq := subset_iUnion (fun j : I => i.1.shot j.1) a
      (show q ∈ i.1.shot a.1 from ⟨_, v.symm, hp⟩)
    rw [← hes i] at hq
    obtain ⟨j, hj, r, w, hr⟩ := mem_iUnion₂.mp hq
    refine mem_biUnion (grow i hi hj) ?_
    rw [(A.overlap_open _).interior_eq]
    exact ⟨((v.trans w).exp hp hr).mem, hp.pos_mem⟩
  · have hd : A.W.mark x ∈ dom a := ⟨_, h, rfl⟩
    have hu := subset_iUnion dom a hd
    rw [← he] at hu
    obtain ⟨i, hi, hg⟩ := mem_iUnion₂.mp hu
    refine ⟨i, sub (.inr hi), ?_⟩
    rw [← A.whole.toGood.param_mark h]
    exact (mate_param (hk.trans i.2.symm) hd hg).mem

end World

/-! ## Cauchy property on gluing -/

/-- A union remains a Cauchy development if covered by developments with
Cauchy overlaps. -/
lemma Whole.of_cover {ι : Type} [Nonempty ι] [CausalAPI] [Lor.LimitAPI]
    {M : Mfd 4} {W : Wall M} {U : Set M} {σ : V 3 → M} (P : ι → Set M)
    (hw : W.Local ∞ U) (w : ∀ i, W.Whole (P i) σ)
    (pair : ∀ i j, W.Whole (P i ∩ P j) σ)
    (hs : ∀ i, P i ⊆ U) (cov : ∀ x ∈ U, ∃ i, x ∈ P i) :
    W.Whole U σ := by
  let o : ι := Classical.ofNonempty
  let S := σ '' disk
  let F := ⋃ i, W.h.future (P i) S
  have ro (i) := (w i).isOpen.mono (hs i) hw.isOpen.subset
  have future {x} (hf : x ∈ F) {i} (hx : x ∈ P i) : x ∈ W.h.future (P i) S := by
    obtain ⟨j, hj⟩ := mem_iUnion.mp hf
    rcases (pair i j).past_or_future ⟨hx, Lor.future_subset hj⟩ with ⟨z, hz, c⟩|⟨z, hz, c⟩
    · have h := (w j).cauchy.acausal.mem_of_future_of_past hj
        ⟨z, hz, c.mono inter_subset_right⟩
      exact Lor.subset_future (w i).cauchy.subset h
    · exact ⟨z, hz, c.mono inter_subset_left⟩
  let R (x y) := x ∈ F → y ∈ F ∧ (y ∈ S → x = y)
  have prop {x y} (c : W.h.Causal U x y) : R x y := by
    refine c.of_local R ?_ ?_
    · intro a b d h k ha
      obtain ⟨hb, eb⟩ := h ha
      obtain ⟨hd, ed⟩ := k hb
      exact ⟨hd, fun hs => (eb (ed hs ▸ hs)).trans (ed hs)⟩
    · intro z hz
      obtain ⟨i, hi⟩ := cov z hz
      obtain ⟨V, hv, e⟩ := (ro i).exists_open
      refine ⟨V, hv.mem_nhds (show z ∈ U ∩ V from e ▸ hi).2, ?_⟩
      rw [← e]
      intro a b h ha
      have f := future ha h.left_mem
      refine ⟨mem_iUnion.mpr ⟨i, h.mem_future f⟩, fun hb => ?_⟩
      have hs := (w i).cauchy.acausal.mem_of_future_of_past f ⟨_, hb, h⟩
      exact (w i).cauchy.acausal.eq hs hb h
  refine ⟨hw, (w o).span, (w o).cauchy.subset.trans (hs o), ?_, ?_⟩
  · intro a ha b hb x c d
    obtain ⟨hx, e⟩ := prop c (mem_iUnion.mpr ⟨o, Lor.subset_future (w o).cauchy.subset ha⟩)
    exact e ((prop d hx).2 hb ▸ hb)
  · intro p hp
    obtain ⟨i, hi⟩ := cov _ (hp.mem 0)
    obtain ⟨f, hf, _⟩ := hp.restrict_line (hs i) (ro i).mem hi
    obtain ⟨_, ht⟩ := (w i).cauchy.meets hf
    exact ⟨_, ht⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall
