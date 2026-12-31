module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Reach
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Deck.DeckAPI
public import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation.Universal
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.OpticsDelayAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorNormalAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.VIPhysicalForever
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Maximal.CausalMaximalExistence
import Mathlib.Topology.LocallyClosed

/-!
# Retention and properness

Proofs of `PlaceAPI`, `RetainAPI`, `ProperAPI`, `ReachAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse

open SmoothBranching

set_option autoImplicit false

open Set Filter Topology

/-!
## Placing the retained region

Given a possibly larger computed Ricci-flat development with
past rays running out through the incoming collar, the collar's
thin cap supplies a Cauchy surface for the whole development.
Use smooth-data CBG with terminal property also for classical
(C40) competitors. Thus we may analyze that computed region
as a past set in the whole smooth, past-complete, retarded MG.
-/

section
namespace BlackHoleFormation.Physical
open scoped VacuumCollapse.Extensions.Matrix

open SmoothBranching.Lor
open scoped ContDiff Matrix Matrix.Norms.Elementwise

sb_fix_matrix

variable [GeoAPI]

section

variable {M N : Mfd 4} {g : Lor M} {h : Lor N} {U : Set M}
variable {W : Set N} {f : M → N}
variable (hf : g.LocalIso h 1 U W f)
  (hg : g.Regular 2 U) (hh : h.Regular 2 W) (hc : g.PastComplete U)
include hf hg hh hc

/-- Past geodesics in an extension lift as far as desired. -/
lemma past_lives {q : Tangent N} {t : ℝ} (hb : q.base ∈ f '' U)
    (hq : h.IsCausal q) (ht : t ≤ 0) :
    h.Lives W q t ∧ h.pos W q t ∈ f '' U := by
  obtain ⟨x, hx, he⟩ := hb
  let p : Tangent M := ⟨x, (jac M N f x)⁻¹ *ᵥ q.vec⟩
  have e : SmoothBranching.tangentMap M N f p = q :=
    Tangent.ext he (mulVec_inv_mulVec₀ (hf.det _ hx) _)
  have hp : g.IsCausal p :=
    (hf.causal_iff hx).mp (show h.IsCausal (SmoothBranching.tangentMap M N f p) from e.symm ▸ hq)
  have hl : g.Lives U p t := hc p hx hp ht
  rw [← e]
  exact ⟨hf.lives hg hh hl, _, hl.pos_mem, hf.map_pos hg hh hl⟩

lemma image_past [NormalAPI] : h.PastSet W (f '' U) := by
  intro x y hxy
  refine NormalAPI.causal_induction hh
    (fun x y => y ∈ f '' U → x ∈ f '' U)
    (fun h₁ h₂ hy => h₁ (h₂ hy)) ?_ hxy
  intro p hp hl he
  have := (past_lives hf hg hh hc (q := h.flow W p 1) he
    (hl.isCausal hh hp) (show -1 ≤ 0 by simp)).2
  rwa [pos, hl.flow_back hh] at this

lemma larger_complete [PathTheory] [LimitAPI] {S : Set N}
    (hs : h.Cauchy W S) (hsub : S ⊆ f '' U) :
    h.PastComplete W :=
  hs.pastComplete_self hh fun _ hb hq _ ht =>
    (past_lives hf hg hh hc (hsub hb) hq ht).1

end

variable [NormalAPI] [PathTheory] [LimitAPI] [SurfaceAPI]

variable [CurvatureAPI] {N : Mfd 4} {g : Lor N} {R : Set N}

lemma dev {M : Mfd 4} {h : Lor M} {U : Set M} {e : M → N} {σ : V 3 → M}
    (hh : h.Dev U σ) (hc : h.PastComplete U) (hg : g.RicciFlat 40 R)
    (he : h.IsoEmb g 1 U R e)
    (meets : ∀ p, g.Line R p → ∃ t, p t ∈ e '' U) :
    g.DevAt 40 R (e ∘ σ) ∧ g.data (e ∘ σ) = h.data σ := by
  -- Immediate chronology control in the image.
  have hp := image_past he.toLocalIso hh.toRegular.two
    (hg.toRegular.of_le (by decide)) hc
  have hs := Cau.Maximal.copy_cauchy he hh.cauchy
  have sub := he.mapsTo.image_subset
  have cauchy : g.Cauchy R (e '' range σ) := {
    subset := hs.subset.trans sub
    acausal := by
      intro a ha b hb z haz hzb
      have hzb' := hp.causal hzb (hs.subset hb)
      exact hs.acausal ha hb (hp.causal haz hzb'.left_mem) hzb'
    meets := by
      intro p hline
      obtain ⟨a, ha⟩ := meets p hline
      exact hs.meets_larger he.isOpen_image sub hline ha
  }
  have conn := cauchy.isConnected hg.toGoodOn hg.isOpen
    ((isConnected_range hh.embedding.continuous).image _
      (he.continuousOn.mono hh.cauchy.subset))
  have h40 := hh.of_le (show (40 : ℕ∞ω) ≤ ∞ by decide)
  exact Cau.Maximal.copy_dev (by decide) h40 ⟨hg, conn⟩
    (he.upgrade (by decide) h40.toRegular hg.toRegular) cauchy

public theorem placeAPI [Cau.CBG] [NullInfinity.Radiation.UniversalAPI] : PlaceAPI where
  place {N g R T f} hg sub source := by
    obtain ⟨X, e, hx, he, visit⟩ := source
    obtain ⟨B, σ, cap, -⟩ := NullInfinity.Radiation.UniversalAPI.thin hx isOpen_univ (subset_univ _)
    have embed := he.mono cap.dev.isOpen cap.sub (he.mapsTo.mono cap.sub sub)
    have meets p (hp : g.Line R p) : ∃ t, p t ∈ e '' B := by
      obtain ⟨x, hx, z, hz, eq⟩ := visit _ hp.reverse.ray
      obtain ⟨t, ⟨ht, heq⟩, h⟩ := (eq.and (hz.eventually (cap.germ _ hx))).exists
      exact ⟨-t, z t, h ht, heq⟩

    obtain ⟨hr, hd⟩ := dev cap.dev cap.complete hg embed meets
    refine ⟨hr.cauchy.gh hg.toGoodOn hg.isOpen, ?_⟩
    have rb := cap.dev.toRegular.two
    have rg : g.Regular 2 R := hg.toRegular.of_le (by decide)
    have rc := larger_complete embed.toLocalIso rb rg cap.complete hr.cauchy
      ((range_comp e σ).subset.trans (image_mono cap.dev.cauchy.subset))

    obtain ⟨M, h, τ, hm, heq⟩ := cap.dev.exists_mg
    obtain ⟨a, ha, hmark⟩ := hm.terminal40 hr (hd.trans heq.symm)
    have incl := ha.of_le (show 1 ≤ _ by decide)
    have rm := hm.toRegular.two
    have image : range τ ⊆ (a ∘ e) '' B := by
      rw [← hmark]
      exact (range_comp (a ∘ e) σ).subset.trans (image_mono cap.dev.cauchy.subset)
    have both := (incl.comp embed).toLocalIso
    refine ⟨⟨_, h, a⟩, {
      mg := ⟨τ, hm⟩
      retarded := cap.retarded hm heq
      complete := larger_complete both rb rm cap.complete hm.cauchy image
      iso := ha
      past := image_past incl.toLocalIso rg rm rc
    }, ⟨_, ?_, hm.cauchy⟩, fun x => ?_⟩
    · intro y hy
      obtain ⟨z, hz, rfl⟩ := image hy
      exact ⟨e z, he.mapsTo (cap.sub hz), rfl⟩

    rcases hm.cauchy.past_or_future rm.toGoodOn rm.isOpen (mem_univ x) with
        ⟨y, hy, hxy⟩ | ⟨y, hy, hyx⟩
    · obtain ⟨z, hz, rfl⟩ := image_past both rb rm cap.complete hxy (image hy)
      exact ⟨e z, he.mapsTo (cap.sub hz), .refl (mem_univ _)⟩
    · obtain ⟨z, hz, rfl⟩ := image hy
      exact ⟨e z, he.mapsTo (cap.sub hz), hyx⟩

end BlackHoleFormation.Physical
end

/-!
## Proof of restoration

First extend the past-Scri coverage to the whole retained region to reach
the MG via `PlaceAPI`. To get GH up to (retained) future Scri, exclude
past rays imprisoned in closed future cones, using physical GH to handle
physical pasts.
-/

namespace SmoothBranching.Lor

variable {M : Mfd 4} {g : Lor M} {U : Set M} {Ω : M → ℝ}

private lemma PastSet.of_closure_future {S : Set M} (hs : g.PastSet U S)
    {x y} (hy : y ∈ closure (g.future U {x})) (ho : S ∈ 𝓝[U] y) :
    x ∈ S ∧ y ∈ closure (g.future S {x}) := by
  have f : ∃ᶠ z in 𝓝 y, z ∈ g.future S {x} := by
    refine ((mem_closure_iff_frequently.mp hy).and_eventually
      (eventually_nhdsWithin_iff.mp ho)).mono fun z hz => ?_
    exact mem_future_singleton.mpr (hs.causal (mem_future_singleton.mp hz.1)
      (hz.2 (future_subset hz.1)))
  obtain ⟨_, hz⟩ := f.exists
  exact ⟨(mem_future_singleton.mp hz).left_mem, mem_closure_iff_frequently.mpr f⟩

variable [PathTheory] [LimitAPI]

/-- A past ray imprisoned in the closed cone never visits a GH open past set:
otherwise it has a tail there, which lives in a compact diamond. -/
private lemma GH.ray_avoids_past {S : Set M} (gh : g.GH S)
    (hs : g.PastSet U S) (ho : IsOpen S) (su : S ⊆ U)
    {p} (hp : g.reverse.Ray U p) {x} (hf : MapsTo p (Ici 0) (closure (g.future U {x})))
    {a : ℝ} (ha : 0 ≤ a) : p a ∉ S := by
  intro hpa
  have hr := (hp.shift ha).mono su (fun _ ht =>
    hs (hp.causal ha (le_add_of_nonneg_left ht)).of_reverse hpa)
  have mem {t} (ht : (0 : ℝ) ≤ t) := hs.of_closure_future (hf (add_nonneg ht ha))
    (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds (hr.mapsTo ht)))
  have sx := singleton_subset_iff.mpr (mem le_rfl).1
  have K := gh.diamond isCompact_singleton sx isCompact_singleton
    (singleton_subset_iff.mpr hr.zero_mem)
  obtain ⟨t, ht, he⟩ := ((eventually_ge_atTop 0).and (hr.escapes gh.reverse.strong K
    (inter_subset_left.trans future_subset))).exists
  exact he ⟨gh.relClosed_future isCompact_singleton sx ⟨hr.mapsTo ht, (mem ht).2⟩,
    mem_past_singleton.mpr (hr.causal le_rfl ht).of_reverse⟩

variable [PushAPI]

/-- GH criterion up to an outflow face. -/
private lemma Outflow.gh (h : g.Outflow U Ω)
    (hr : ∀ y ∈ U, ∀ p, g.reverse.Ray U p →
      ¬ MapsTo p (Ici 0) (closure (g.future U {y}))) :
    g.GH U := by
  -- Within each closed cone limit curves apply without the ray exception.
  let C y := closure (g.future U {y})
  let W y := U ∩ C y
  have hg y : g.reverse.GoodOn (W y) :=
    PathTheory.good_reverse (h.goodOn.mono inter_subset_left)
  have hc y : IsClosed (C y) := isClosed_closure
  have hl y : IsLocallyClosed (W y) :=
    h.locallyClosed.inter (hc y).isLocallyClosed
  have hn y (hy : y ∈ U) p (hp : g.reverse.Ray (W y) p) : False := by
    apply hr y hy p _ (hp.mapsTo.mono_right inter_subset_right)
    exact hp.of_closed inter_subset_left (fun _ hz =>
      ⟨hz.2, closure_minimal inter_subset_right (hc y) hz.1⟩)
  have mem {y a} (hya : g.Causal U y a) : a ∈ W y :=
    ⟨hya.right_mem, subset_closure (mem_future_singleton.mpr hya)⟩
  have restrict {y a b} (hya : g.Causal U y a) (hab : g.Causal U a b) :
      g.Causal (W y) a b :=
    hab.restrict (fun _ haz _ => mem (hya.trans haz))
  -- Strong causality.
  have hs : g.StronglyCausal U := by
    intro x hx V hV
    obtain ⟨y, hy⟩ := (h.frequent hx).exists
    have hat := (hg y).strongAt_of_no_ray (hl y) (mem (hy.causal h.goodOn))
      (fun p hp => (hn y hy.left_mem p hp).elim)
    have hat' := hat.reverse
    rw [reverse_reverse] at hat'
    obtain ⟨A, hA, hs⟩ := hat' V hV
    refine ⟨_, inter_mem hA (eventually_nhdsWithin_iff.mp (h.eventually_right hy)),
      fun a ha _ hb z haz hzb => ?_⟩
    have hya := (ha.2 haz.left_mem).causal h.goodOn
    exact hs ha.1 hb.1 (restrict hya haz) (restrict (hya.trans haz) hzb)
  apply hs.gh_of_precompact h.goodOn
  -- Cover the initial compact by finitely many cones.
  intro K hK hu
  let P (S : Set M) := ∃ B, IsCompact B ∧ B ⊆ U ∧
    g.future U S ∩ g.past U K ⊆ B
  refine hK.induction_on (p := P) ?_ ?_ ?_ ?_
  · refine ⟨∅, isCompact_empty, empty_subset _, ?_⟩
    rintro _ ⟨⟨_, hz, _⟩, _⟩
    exact hz.elim
  · rintro _ _ hst ⟨_, hc, hu, ht⟩
    exact ⟨_, hc, hu, fun _ hz => ht ⟨future_mono hst hz.1, hz.2⟩⟩
  · rintro _ _ ⟨A, cA, uA, sA⟩ ⟨B, cB, uB, sB⟩
    refine ⟨A ∪ B, cA.union cB, union_subset uA uB, ?_⟩
    rintro _ ⟨⟨_, ha|ha, hz⟩, hk⟩
    · exact .inl (sA ⟨⟨_, ha, hz⟩, hk⟩)
    · exact .inr (sB ⟨⟨_, ha, hz⟩, hk⟩)
  · intro x hx
    obtain ⟨y, hy⟩ := (h.frequent (hu hx)).exists
    have hB := (hg y).isCompact_future_of_no_ray (hl y) (hK.inter_right (hc y))
      (inter_subset_inter_left _ hu)
      (fun p hp => (hn y hy.left_mem p hp).elim)
    refine ⟨_, nhdsWithin_mono _ hu (h.eventually_right hy), _,
      hB, future_subset.trans inter_subset_left, ?_⟩
    rintro _ ⟨⟨_, ha, haz⟩, _, hb, hzb⟩
    have hyz := (ha.causal h.goodOn).trans haz
    exact ⟨_, ⟨hb, (mem (hyz.trans hzb)).2⟩, (restrict hyz hzb).reverse⟩

end SmoothBranching.Lor

section
namespace BlackHoleFormation.Physical

open SmoothBranching.Lor

namespace Scene
variable {S : Scene} {f : News} {p : ℝ → S.N}

private lemma reverse_same (h : S.Geometry) :
    S.h.reverse.SameCones S.g.reverse where
  time := by ext x v; change S.h.time x (-v) ↔ S.g.time x (-v); rw [h.same.time]
  causal := by
    ext x v
    refine ((S.h.cone x).reverse_causal v).trans (Iff.trans ?_
      ((S.g.cone x).reverse_causal v).symm)
    change S.h.causal x (-v) ↔ S.g.causal x (-v)
    rw [h.same.causal]

variable [PathTheory] [LimitAPI]

/-- Any past ray in a retained past set eventually lies in the strict early part. -/
lemma enters_early (h : S.Retain) {U : Set S.N} (hu : U ⊆ S.D)
    (up : S.h.PastSet S.A U) (hp : S.h.reverse.Ray U p) :
    ∀ᶠ t in atTop, p t ∈ S.E0 \ S.L := by
  obtain ⟨a, ha, hn⟩ : ∃ a ∈ Ici (0 : ℝ), p a ∉ S.L := by
    by_contra! hall
    refine h.late p ⟨hp.causalOn, fun _ ht => hall _ ht, fun y hy lim => ?_⟩
    have yc := hp.causalOn.causal_upper ordConnected_Ici
      (fun _ ht => hall _ ht) self_mem_Ici (by rwa [upperEnd_Ici]) hy
    exact hp.future y (up (yc.of_reverse.mono S.LA) hp.zero_mem) lim
  filter_upwards [eventually_ge_atTop a] with t ht
  have hn' : p t ∉ S.L :=
    mt (h.futureL ((hp.causal ha ht).mono (hu.trans h.DA))) hn
  have htD := hu (hp.mapsTo (ha.trans ht))
  exact ⟨htD.resolve_right (fun hl => hn' hl.1), hn'⟩

variable [PushAPI]

private lemma sourcedR (h : S.Restore f) : Sourced S.g S.dawn f S.R := by
  obtain ⟨X, e, hx, he, cover⟩ := h.sourced
  refine ⟨X, e, hx, he, ?_⟩
  intro p hp
  have hp' : S.h.reverse.Ray S.R p := (reverse_same h.toGeometry).ray.symm ▸ hp
  obtain ⟨a, ha⟩ := eventually_atTop.mp
    ((enters_early h.toRetain S.RD h.pastR hp').and (eventually_ge_atTop 0))
  have hs := hp.shift (ha a le_rfl).2
  obtain ⟨x, hx, z, hz, hev⟩ := cover _ (hs.mono S.dawnR (fun t ht =>
    ⟨(ha _ (le_add_of_nonneg_left ht)).1, (hs.mapsTo ht).2⟩))
  have lim : Tendsto (fun t => t - a) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  refine ⟨x, hx, z ∘ _, hz.comp lim, ?_⟩
  simpa only [Function.comp_apply, sub_add_cancel] using lim.eventually hev

private lemma ghD (h : S.Restore f) (gh : S.h.GH S.R) : S.h.GH S.D := by
  refine h.outD.gh fun x _ p hp hf => ?_
  obtain ⟨a, ha⟩ := eventually_atTop.mp
    ((enters_early h.toRetain subset_rfl h.pastD hp).and (eventually_ge_atTop 0))
  have sa := (ha a le_rfl).2
  have mem {t : ℝ} (ht : 0 ≤ t) := (ha (t + a) (le_add_of_nonneg_left ht)).1
  have hr := (hp.shift sa).mono S.E0D (fun _ ht => (mem ht).1)
  have early {t} (ht : 0 ≤ t) : S.E0 ∈ 𝓝[S.D] (p (t + a)) := by
    refine eventually_nhdsWithin_iff.mpr ?_
    filter_upwards [h.nhds_notL (h.E0A (mem ht).1) (mem ht).2] with _ hn hy
    exact hy.resolve_right (fun hl => hn hl.1)
  -- The closed cone in D restricts to the strict early region.
  have cf {t} (ht : 0 ≤ t) := (h.pastE0A.mono h.DA).of_closure_future
    (hf (add_nonneg ht sa)) (early ht)
  refine h.scri x (cf le_rfl).1 _ hr fun _ ht =>
    ⟨(cf ht).2, h.E0A (mem ht).1, fun hw => ?_⟩
  exact gh.ray_avoids_past (h.pastR.mono h.DA) h.openR S.RD hp hf (add_nonneg ht sa)
    ⟨S.E0D (mem ht).1, hw⟩

end Scene

public theorem retainAPI [PathTheory] [LimitAPI] [PushAPI] [PlaceAPI] : RetainAPI where
  restore {S} {_} h := by
    obtain ⟨gh, p, hp, canvas, ha⟩ := PlaceAPI.place h.vacuum S.dawnR (Scene.sourcedR h)
    exact ⟨p, h, hp, Scene.ghD h (by rw [h.same.gh]; exact gh), gh, canvas, ha⟩

end BlackHoleFormation.Physical
end

/-!
## Properness away from the inner wall

Once the retained set is placed in MG, show there can be no new MG
accumulation points at the regular deleted boundary (they receive
from the whole emitter), at Scri (infinite length), or at late time
(chronologically downstream of the same obstructions). In the early
part such accumulation could therefore only happen via the singular
tip; tip non-extendibility then gives the contradiction.
-/

section
namespace BlackHoleFormation.Physical
open SmoothBranching.Extensions

open SmoothBranching.Lor Kerr

variable {S : Scene} {D : Deck S} {p : Place S.N} {f : News}
variable [PathTheory] [LimitAPI] [KAPI] [EmissionAPI]

variable (h : S.Restored p f) (he : Emission S.g S.R S.a S.γ)
include h he

lemma no_ceiling (x : p.M)
    (ceiling : ∀ t ∈ S.I true, p.g.Causal univ (p.e (S.emit true t)) x) : False := by
  have em := EmissionAPI.map he (h.vacuum.toRegular.of_le (by decide))
    h.regularM.two (h.iso.of_le (by decide))
  have e := em.emits true
  obtain ⟨s, hs⟩ := exists_between e.neg
  have diamond := h.ghM.diamond
    (isCompact_singleton (x := p.e (S.emit true s))) (subset_univ _)
    (isCompact_singleton (x := x)) (subset_univ _)
  obtain ⟨K, hK⟩ := diamond.bddAbove_image (f := p.g.kretsch)
    (fun _ _ => (h.regularM.two.kretsch_continuousAt (mem_univ _)).continuousWithinAt)
  obtain ⟨t, ht, ht'⟩ := ((em.high true K).and_eventually (Ioo_mem_nhdsLT hs.2)).exists
  have hi : t ∈ S.I true := ⟨hs.1.trans ht'.1, ht'.2⟩
  have hst := (e.geo.causalOn e.causal).causal_of_le e.mem ht'.1.le
    (ordConnected_Ioo.out hs hi)
  exact ht.not_ge (hK ⟨_, ⟨⟨_, rfl, hst⟩, ⟨_, rfl, ceiling t hi⟩⟩, rfl⟩)

variable [PushAPI]

lemma obstruction (x : p.M) {y} (hy : y ∈ S.A \ S.R) :
    ∃ z, S.h.Chron S.A z y ∧ ∃ U ∈ 𝓝 x,
      ∀ w ∈ S.R, S.h.Causal S.A z w → p.e w ∉ U := by
  obtain ⟨z, hzy, hn⟩ : ∃ z, S.h.Chron S.A z y ∧
      ¬ (z ∈ S.R ∧ p.g.Causal univ (p.e z) x) := by
    by_contra hn
    have H z (hzy : S.h.Chron S.A z y) :
        z ∈ S.R ∧ p.g.Causal univ (p.e z) x := by
      by_contra bad
      exact hn ⟨z, hzy, bad⟩
    by_cases yd : y ∈ S.D
    · have h0 := le_antisymm
        (not_lt.mp fun hw => hy.2 ⟨yd, hw⟩) (h.outflow.nonneg hy.1)
      obtain ⟨q, hq, -, endq⟩ := h.outflow.forever h.same
        (fun _ ha hw => h.conformal _ ⟨ha, hw⟩) hy.1 h0
      have hm := hq.map h.iso.toLocalIso (endq.mono fun _ ht => (H _ ht).1)
      exact hm.no_ceiling h.goodM h.ghM (endq.mono fun _ ht => (H _ ht).2)
    · have cl := mem_closure_iff_frequently.mpr ((h.outflow.frequent hy.1).mono
        fun _ ht => S.RD (H _ ht).1)
      obtain ⟨z, hz, hzy⟩ := h.reaches_frontier ⟨⟨cl, hy.1⟩, yd⟩
      refine no_ceiling h he x fun t ht => ?_
      exact (H _ (h.outflow.pushUp.left (h.reaches _ _ ht _ hz) hzy)).2
  by_cases hz : z ∈ S.R
  · have ev := h.ghM.eventually_not_causal (mem_univ (p.e z)) (mem_univ x)
      (fun hx => hn ⟨hz, hx⟩)
    refine ⟨z, hzy, {v | ¬ p.g.Causal univ (p.e z) v},
      (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually ev, fun w hw hzw hw' => hw' ?_⟩
    apply h.iso.map_causal
    rw [← h.same.causal_rel]
    exact h.pastR.causal hzw hw
  · exact ⟨z, hzy, univ, univ_mem, fun _ hw hzw _ => hz (h.pastR hzw hw)⟩

lemma separated (x : p.M) {y} (hy : y ∈ S.A \ S.R) :
    ∃ U ∈ 𝓝 x, ∀ᶠ z in 𝓝[S.R] y, p.e z ∉ U := by
  obtain ⟨_, hz, U, hu, miss⟩ := obstruction h he x hy
  refine ⟨U, hu, ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    (h.outflow.eventually_right hz).filter_mono (nhdsWithin_mono _ h.RA)] with w hw hzw
  exact miss w hw (hzw.causal h.goodOn)

lemma miss (x : p.M) (hx : x ∉ p.e '' S.R) {y} (hy : y ∈ S.A) :
    ∃ U ∈ 𝓝 x, ∀ᶠ z in 𝓝[S.R] y, p.e z ∉ U := by
  by_cases hyn : y ∈ S.R
  · obtain ⟨U, V, uo, vo, xu, yv, disj⟩ :=
      t2_separation (show x ≠ p.e y from fun eq => hx ⟨_, hyn, eq.symm⟩)
    exact ⟨U, uo.mem_nhds xu,
      ((h.iso.continuousOn _ hyn).eventually (vo.mem_nhds yv)).mono
        fun _ hv hu => Set.disjoint_left.mp disj hu hv⟩
  · exact separated h he x ⟨hy, hyn⟩

lemma miss_compact (x : p.M) (hx : x ∉ p.e '' S.R)
    {K : Set S.N} (kc : IsCompact K) (sub : K ⊆ S.A) :
    ∀ᶠ x' in 𝓝 x, x' ∉ p.e '' (K ∩ S.R) := by
  refine kc.induction_on
    (p := fun K => ∀ᶠ x' in 𝓝 x, x' ∉ p.e '' (K ∩ S.R)) ?_ ?_ ?_ ?_
  · simp
  · intro _ _ s a
    exact a.mono fun _ ha hb => ha (image_mono (inter_subset_inter_left _ s) hb)
  · intro _ _ a b
    rw [union_inter_distrib_right, image_union]
    exact (a.and b).mono fun _ h => not_or.mpr h
  · intro y hy
    obtain ⟨U, ux, no⟩ := miss h he x hx (sub hy)
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (eventually_nhdsWithin_iff.mp no), ?_⟩
    filter_upwards [ux]
    rintro _ hu ⟨_, ⟨ha, hr⟩, rfl⟩
    exact ha hr hu

lemma miss_early (x : p.M) (hx : x ∉ p.e '' S.R) :
    ∀ᶠ x' in 𝓝 x, x' ∉ p.e '' (S.E ∩ S.R) := by
  by_contra! freq
  obtain ⟨l, hl, start, time⟩ := h.goodM.exists_timelike_line isOpen_univ (mem_univ x)
  let φ t := -Real.exp (-t)
  let c := l ∘ φ
  have cc : p.g.CausalOn c (Ici 0) := hl.causalOn.reparam (mapsTo_univ ..)
    (continuous_id'.neg.rexp.neg.continuousOn)
    (fun _ _ _ _ h => neg_le_neg (Real.exp_le_exp.mpr (neg_le_neg h)))
  have tend : Tendsto c atTop (𝓝 x) := start ▸
    hl.continuous.continuousAt.tendsto.comp (by
      simpa using Real.tendsto_exp_neg_atTop_nhds_zero.neg)
  have : Nonempty S.N := ⟨S.emit true 0⟩
  let q := Function.invFunOn p.e S.R ∘ c
  have inv := h.iso.invFunOn

  -- Every negative-time point is in the image of the early region.
  have early t : c t ∈ p.e '' S.R ∧ q t ∈ S.E0 := by
    have lt : φ t < 0 := neg_lt_zero.mpr (Real.exp_pos _)
    have ch := time.chron_of_lt (mapsTo_univ ..) lt (subset_univ _)
    rw [start] at ch
    obtain ⟨_, ⟨y, ⟨hy, hyr⟩, rfl⟩, ch'⟩ :=
      (freq.and_eventually (ch.eventually_right h.goodM isOpen_univ)).exists
    have ca := h.past.causal (ch'.causal h.goodM) ⟨y, hyr, rfl⟩
    refine ⟨ca.left_mem, ?_⟩
    have ca' := inv.map_causal ca
    rw [h.iso.injOn.leftInvOn_invFunOn hyr, ← h.same.causal_rel] at ca'
    exact h.pastE0A (ca'.mono h.RA) ((S.D_early hy).mp hyr.1)
  have qr t : q t ∈ S.R := inv.mapsTo (early t).1
  have image : p.e ∘ q = c := funext fun t => (Function.invFunOn_pos (early t).1).2

  -- This ray runs out the tip; no other endpoint is available.
  have no y (hy : y ∈ S.E) (ht : Tendsto q atTop (𝓝 y)) : False := by
    obtain ⟨U, u, m⟩ := miss h he x hx (S.EA hy)
    rw [← image] at tend
    obtain ⟨_, a, b⟩ := (((tendsto_nhdsWithin_iff.mpr
      ⟨ht, .of_forall qr⟩).eventually m).and (tend.eventually u)).exists
    exact a b
  have ca : S.h.CausalOn q (Ici 0) := by
    rw [h.same.causalOn]
    exact inv.map_causalOn (fun t _ => (early t).1) cc
  have tip : S.IsTip q :=
    ⟨⟨ca, fun t _ => (early t).2, fun y hy => no y (h.subE0 hy)⟩, no⟩
  exact h.tip_escape _ tip _ h.goodM _
    ((h.iso.restrict h.openDawn S.dawnR).of_le (by decide)) x (image.symm ▸ tend)

variable [Deck.API] (d : D.Ok) (access : D.Access)
include d access

lemma miss_late (w : p.M) :
    ∃ t, ∃ U ∈ 𝓝 w, ∀ v ∈ S.L ∩ S.R, t ≤ D.c v 0 → p.e v ∉ U := by
  obtain ⟨ε, hε, acc⟩ := access
  obtain ⟨n, hn⟩ : ∃ n : V 3, rad n = 1 :=
    ⟨_, rad_dir (one_ne_zero (α := V 3))⟩
  let r s := polar 0 s n
  have xr s (hs : s < wallX) : x (r s) = s :=
    x_polar _ (hs.trans wallX_lt_two) hn
  have half s (hs : s ∈ Ico 0 wallX) : r s ∈ D.half := by
    rw [Deck.mem_half, xr _ hs.2]
    exact ⟨le_rfl, hs⟩
  have zero := half 0 ⟨le_rfl, wallX_pos⟩
  have scri := (d.scri_symm zero).mpr (xr 0 wallX_pos)
  obtain ⟨z, hz, U, u, m⟩ := obstruction h he w ⟨scri.1, fun hr => scri.2 hr.2⟩
  have ev := eventually_nhdsWithin_iff.mp (h.outflow.eventually_right hz)
  have cr : Continuous r :=
    (contDiff_polar (k := 1) contDiff_const contDiff_id contDiff_const).continuous
  have ct := (D.c.symm.continuousAt (d.target_half zero)).comp cr.continuousAt
  obtain ⟨s, ⟨hs, hs'⟩, ch⟩ := ((show ∀ᶠ s in 𝓝[>] (0 : ℝ),
      0 < s ∧ s < min ε wallX from Ioo_mem_nhdsGT (lt_min hε wallX_pos)).and
    ((ct.eventually ev).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨se, sw⟩ := lt_min_iff.mp hs'
  have sh := half s ⟨hs.le, sw⟩
  have first := (ch (S.LA (d.late sh))).causal h.goodOn
  obtain ⟨t, ht⟩ := acc _ sh.1 (by rw [xr _ sw]; exact ⟨hs, se⟩)
  refine ⟨t, U, u, fun v hv tv => m v hv.2 (first.trans ?_)⟩
  apply Chron.causal _ h.goodOn
  rw [Function.comp_apply, d.chron_iff (d.late sh) hv.1, d.right sh]
  exact ht _ (d.halfL hv.1).1 tv

omit h he access d [PathTheory] [LimitAPI] [KAPI] [EmissionAPI] [PushAPI] [Deck.API] in
lemma slab (t r : ℝ) : IsCompact {z : V 4 | z 0 ∈ Icc 0 t ∧ x z ∈ Icc 0 r} := by
  refine ((isCompact_Icc (a := 0) (b := t)).prod
    (show IsCompact {n : V 3 | rad n ≤ 2} from isCompact_rad_le _)).image
    (continuous_fst.tx continuous_snd) |>.of_isClosed_subset ?_ ?_
  · exact (isClosed_Icc.preimage (continuous_apply 0)).inter (isClosed_Icc.preimage continuous_x)
  · exact fun z hz => ⟨(z 0, sp z), ⟨hz.1, sub_nonneg.mp hz.2.1⟩, tx_sp z⟩

lemma closed {T} (sub : T ⊆ S.R) (away : D.Away T) :
    closure (p.e '' T) ⊆ p.e '' S.R := by
  obtain ⟨r, hr, bound⟩ := away
  intro w hw
  by_contra hn
  obtain ⟨t, U, u, m⟩ := miss_late h he d access w
  let K := {z : V 4 | z 0 ∈ Icc 0 t ∧ x z ∈ Icc 0 r}
  have half : K ⊆ D.half := fun _ hz => Deck.mem_half.mpr
    ⟨hz.1.1, hz.2.1, hz.2.2.trans_lt hr⟩
  have cont := D.c.continuousOn_symm.mono (half.trans d.target_half)
  have subK : D.c.symm '' K ⊆ S.A := image_subset_iff.mpr
    fun _ hz => S.LA (d.late (half hz))
  apply mem_closure_iff_frequently.mp hw
  filter_upwards [miss_compact h he w hn ((slab t r).image_of_continuousOn cont) subK,
    miss_early h he w hn, u]
  rintro _ mk me hu ⟨z, hz, rfl⟩
  have zr := sub hz
  rcases h.RA zr with ze | zl
  · exact me ⟨_, ⟨ze, zr⟩, rfl⟩
  rcases le_total t (D.c z 0) with high | low
  · exact m z ⟨zl, zr⟩ high hu
  · have ch := (d.halfL zl).1
    have ck : D.c z ∈ K := ⟨⟨ch.1, low⟩, ch.2.1, bound z ⟨hz, zl⟩⟩
    exact mk ⟨_, ⟨⟨_, ck, d.left zl⟩, zr⟩, rfl⟩

lemma proper : D.Proper p where
  closed _ := closed h he d access
  separated x _ := separated h he x
  onto away := by
    have cl := isClosed_of_closure_subset (closed h he d access (Subset.refl _) away)
    obtain ⟨t, ht⟩ := exists_between (h.a_neg true)
    exact eq_univ_of_univ_subset (h.mg.choose_spec.connected.isPreconnected.subset_isClopen
      ⟨cl, h.iso.isOpen_image⟩ ⟨_, mem_univ _, _, h.emit_R true ht, rfl⟩)

omit h he d access in
public theorem properAPI : ProperAPI where
  proper h he := proper h he

end BlackHoleFormation.Physical
end

/-!
## Edge escapes everywhere

No auxiliary-horizon point is retained: follow its generator back
to a deleted point on the seam. All retained points on the seam are
exterior. Thus all later retained points are exterior too, by tracing
the past back to the seam.
-/

section
namespace BlackHoleFormation.Physical

open Kerr SmoothBranching.Lor

variable {S : Scene} {D : Deck S} {d : Backdrop} {L C : ℝ}
variable (del : d.Delay L) (g : d.h.Good d.g d.m C) (h : D.Ok)
  (eqn : D.cyl = d.cyl) (edge : ∀ n, rad n = 1 → D.f n < d.h (0,n))

lemma small : (0 : ℝ) < 0.4999999 := by norm_num
lemma large : 0.5000001 < wallX := by norm_num [wallX]
lemma low {u : ℝ × V 3} (hu : 0 ≤ u.1) : -0.01 < u.1 :=
  lt_of_lt_of_le (by norm_num) hu

include del g eqn in
lemma access : D.Access := by
  refine ⟨_, small, ?_⟩
  rw [eqn]
  exact fun z hz hx => del.access hz hx.1
    (sub_pos.mpr (hx.2.trans (g.range (u := (z 0, ang z)) (low hz.1)).1))

include h edge

lemma seam {y} (hy : y ∈ S.G) (hd : y ∈ S.D) : 0 < d.h.gap (D.c y) := by
  have e := (h.E0_iff hy).mp ((S.D_early hy.1).mp hd)
  rw [Height.gap, (h.E_iff hy.2).mp hy.1]
  exact sub_pos.mpr (e.trans (edge _ (rad_ang ((h.halfL hy.2).2.trans wallX_lt_two))))

variable [Deck.API] [PathTheory]
include del g eqn

lemma no_zero {y} (hy : y ∈ S.L) (hd : y ∈ S.D) : d.h.gap (D.c y) ≠ 0 := by
  intro he
  have half := h.halfL hy
  have ht := half.1.1
  have ha := rad_ang (half.2.trans wallX_lt_two)
  obtain ⟨n, hn, en⟩ := (del.bij_D ht).surjOn ha
  have gen := (del.causal_generator hn hn le_rfl).mpr ⟨rfl, ht⟩
  rw [Backdrop.generator, del.D_zero, Backdrop.generator, en, Height.pt_repr he,
    ← eqn] at gen
  have hh := h.past_half gen half
  have ca : S.h.Causal S.A (D.c.symm (d.h.pt 0 n)) y := by
    rwa [h.causal_iff (h.late hh) hy, h.right hh]
  have pos := seam h edge ((h.G_symm hh).mpr rfl) (h.pastD ca hd)
  have bound : d.h (0,n) < 2 := (g.range (low le_rfl)).2.trans (large.trans wallX_lt_two)
  exact pos.ne' (by rw [h.right hh, Height.gap_pt bound hn])

variable [LimitAPI] [PushAPI]

lemma gap_pos (y) (hy : y ∈ S.D ∩ S.L) : 0 < d.h.gap (D.c y) := by
  by_contra! hn
  have hyr : y ∈ S.R := by
    have hg := g.range (u := (D.c y 0, ang (D.c y))) (low (h.halfL hy.2).1.1)
    exact ⟨hy.1, (h.W_iff hy.2).mpr
      ((small.trans hg.1).trans_le (sub_nonpos.mp hn))⟩
  obtain ⟨p, hp, e⟩ := (PathTheory.good_reverse
    (h.goodOn.mono h.RA)).exists_ray h.retain.openR hyr
  obtain ⟨t, ht, ht'⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (Scene.enters_early h.retain S.RD h.pastR hp)).exists
  have ca : S.h.Causal S.A (p t) y :=
    e ▸ (hp.causal le_rfl ht).of_reverse.mono h.RA
  obtain ⟨z, hz, -, cz⟩ := h.causal_split ca (h.subE0 ht'.1) hy.2
  have pos := seam h edge hz (h.pastD (cz.mono S.LA) hy.1)

  obtain ⟨q, hq, m, eq, eq'⟩ := cz
  have cont : ContinuousOn (d.h.gap ∘ D.c) S.L := by
    intro a ha
    have half := h.halfL ha
    exact ((Height.gap_cd (half.2.trans wallX_lt_two)
      (g.cd (low half.1.1))).continuousAt.comp
      (D.c.continuousAt (h.source ha))).continuousWithinAt
  subst eq eq'
  obtain ⟨s, hs, zero⟩ := intermediate_value_Icc' zero_le_one
    (cont.comp hq.continuousOn m) ⟨hn, pos.le⟩
  have last := hq.causal_of_le m hs.2 (Icc_subset_Icc_left hs.1)
  exact no_zero del g h eqn edge (m hs) (h.pastD (last.mono S.LA) hy.1) zero

lemma outside : D.Outside d where
  gap := gap_pos del g h eqn edge
  away := by
    refine ⟨_, large, fun y hy => ?_⟩
    have pos := gap_pos del g h eqn edge y ⟨hy.1.1, hy.2⟩
    exact ((sub_pos.mp pos).trans (g.range (u := (D.c y 0, ang (D.c y)))
      (low (h.halfL hy.2).1.1)).2).le
  escapes y hy := by
    have half := h.halfL hy.2
    have pos := gap_pos del g h eqn edge y ⟨hy.1.1, hy.2⟩
    obtain ⟨t, ht⟩ := del.access (eqn ▸ half.1)
      ((h.W_iff hy.2).mp hy.1.2) pos
    rw [← eqn] at ht
    let z := polar (max 0 t) 0 (ang (D.c y))
    have zero : x z = 0 :=
      x_polar _ (by norm_num) (rad_ang (half.2.trans wallX_lt_two))
    have hz : z ∈ D.half := by
      rw [Deck.mem_half, zero]
      exact ⟨le_max_left .., le_rfl, wallX_pos⟩
    refine ⟨_, ⟨(h.scri_symm hz).mpr zero, h.late hz⟩, h.chronL ?_ hy.2⟩
    rw [h.chron_iff hy.2 (h.late hz), h.right hz]
    exact ht z hz.1 (le_max_right ..)

omit del g h eqn edge in
public theorem reachAPI [HorizonAPI] [Backdrop.DelayAPI] : ReachAPI where
  reach := by
    obtain ⟨_, -, good⟩ := Backdrop.eventually_horizon
    obtain ⟨_, delay⟩ := Backdrop.DelayAPI.delay
    filter_upwards [good, delay] with d g del S D h e
    have eqn : D.cyl = d.cyl := congrArg stage e
    exact ⟨access del g eqn, fun edge => outside del g h eqn edge⟩

end BlackHoleFormation.Physical
end

namespace BlackHoleFormation.Assembly.Main
attribute [scoped instance]
  NullInfinity.Radiation.universalAPI
  BlackHoleFormation.Physical.placeAPI
  BlackHoleFormation.Physical.retainAPI
  BlackHoleFormation.Physical.properAPI
  BlackHoleFormation.Physical.reachAPI
end BlackHoleFormation.Assembly.Main

end OAI.MathematicalPhysics.VacuumCollapse
