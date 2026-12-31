module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Far.RInfinityDeck
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Rim.RInfinityScreen
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParamInv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Flow

/-!
# Seed matching; canonicity in the presence of continuation

The continuation (supplied later by attachment) gives both a larger
physical spacetime and a larger rectangular collar, through and beyond
the corner where infinity meets horizon. Also assume every future light ray
in the original spacetime, if it goes to arbitrarily late affine
parameter, arrives at our standard infinity — except
we allow also arrival at the corner. This suffices to compare against
any competing collar and prove canonicity, even though canonicity
refers to the *original* spacetime and infinity only.

* Package our enlarged collar for comparison (`rim`, `port`).
* Describe this continuation setup (`Slack`).
* Through each edge point of an alternative collar, produce an arriving
  ray, matching also our collar in the enlarged spacetime (`align`).
* Globalize (`Slack.canonical`); in particular we see that comparisons
  cannot use the added part after all.

See V.R4.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

noncomputable section

open Set Filter Topology

open scoped Accelerate

section
namespace Global.Far

open Cyl (rad)
open Opt

variable {S : ST} {F : Far} {d : ℝ} {x : X 4}

namespace OK
variable (h : F.OK d)

lemma smooth_across (h : F.OK d) (hx : 1-d < rad x) : CAt 2 F.omega x :=
  (contDiffAt_uncY (h.full.ret_across hx)).const_smul F.scale⁻¹

abbrev rim (h : F.OK d) : Rim where
  D := {x | -F.gate < x 0 ∧ 1-d < rad x ∧ MetricAt 1 F.h x}
  openD := (isOpen_lt continuous_const (continuous_apply _)).inter
    ((isOpen_lt continuous_const rad_cont).inter
      (isOpen_iff_mem_nhds.mpr fun _ hx => MetricAt.ev hx (by decide)))
  h := F.h
  omega := F.omega
  regular := fun _ hx => hx.2.2.lower (by decide)
  bound := fun _ hx => halfBound hx.2.2 (h.smooth_across hx.2.1).continuousAt
  inner_reg := by
    intro x hx pos
    have xt := (h.full.positive hx.2.1).mp pos
    have xd := h.full.dom (show x ∈ _ from ⟨hx.1, xt.le, hx.2.1⟩)
    exact ⟨(h.interior x xd xt).lower (by decide), hx.2.2.symm, hx.2.2.det⟩
  smooth := fun _ hx => h.smooth_across hx.2.1

lemma rim_D (hx : x ∈ F.deck d) : x ∈ h.rim.D :=
  ⟨hx.1, hx.2.2, h.m_at (h.full.dom hx)⟩

lemma rim_side : x ∈ h.rim.side ↔ x ∈ F.deck d :=
  ⟨fun hx => ⟨hx.1.1, (h.full.nonneg hx.1.2.1).mp hx.2, hx.1.2.1⟩,
    fun hx => ⟨h.rim_D hx, (h.full.nonneg hx.2.2).mpr hx.2.1⟩⟩

lemma rim_dom : h.rim.side ⊆ F.domain d := fun _ hx => h.full.dom (h.rim_side.mp hx)

lemma rim_time (hx : x ∈ h.rim.edge) : x 0 = 0 := (h.full.zero hx.1.2.1).mp hx.2

lemma rim_strip : x ∈ h.rim.inner ↔ x ∈ F.strip d :=
  ⟨fun hx => ⟨⟨hx.1.1, (h.full.positive hx.1.2.1).mp hx.2⟩, hx.1.2.1⟩,
    fun hx => ⟨h.rim_D (strip_deck hx), (h.full.positive hx.2).mpr hx.1.2⟩⟩

lemma standard : h.rim.Standard where
  full := fun _ hx => hx.2.2
  horizontal := fun _ hx => h.tangential _ (h.rim_dom (Rim.edge_side hx))
  plane := fun _ hx => h.domega (h.rim_dom (Rim.edge_side hx)) (h.rim_time hx)
  lor := fun _ hx => (h.optics (h.rim_dom hx)).lorentz
  null := fun _ hx => (Conf.gradSq_eq ..).trans (h.normal_null (h.rim_dom hx))
  sign := fun _ hx =>
    ⟨(and_iff_right hx).trans (h.full.positive hx.2.1),
     (and_iff_right hx).trans (h.full.zero hx.2.1)⟩

lemma flat : h.rim.Flat :=
  fun _ hx => h.omega_flat (h.rim_dom (Rim.edge_side hx)) (h.rim_time hx)

end OK

variable {place : X 4 → S}

namespace Placed
variable (p : F.Placed d d place)

abbrev port : p.rim.Port S where
  τ := fun _ => dtCov
  reg := by
    change (ST.coord p.rim.inner (Conf.physical F.h F.omega)).Regular 2
    rw [Set.ext (fun _ => p.rim_strip), ← F.as_physical]
    exact p.core_reg
  place := place
  emb := by
    change (ST.coord p.rim.inner (Conf.physical F.h F.omega)).IsoEmb S place
    rw [Set.ext (fun _ => p.rim_strip), ← F.as_physical]
    exact p.iso

lemma port_jac (x : X 4) : p.port.jac x = (F.core d).diff S.toAtlas place x := by
  change (Atlas.euclid p.rim.inner).diff _ place x = _
  rw [Set.ext (fun _ => p.rim_strip)]

/-- A ray arriving in our patch has a terminal state from `arrival`. -/
lemma terminal {c : ℝ → S} {v : ℝ → X 4} {s : ℝ}
    (geo : S.Geodesic c v (Ici s))
    (future : ∀ t ∈ Ici s, S.Future (c t) (v t))
    {z : ℝ → X 4} {q : X 4} (lim : Tendsto z atTop (𝓝 q))
    (ev : ∀ᶠ t in atTop, z t ∈ F.strip d ∧ place (z t) = c t)
    (qd : q ∈ F.deck d) (qt : q 0 = 0) :
    ∃ w, p.rim.Dry w ∧ ∃ Z, Tendsto Z atTop (𝓝 w) ∧
      ∀ᶠ t in atTop, p.rim.Wet (Z t) ∧ place (Z t).1 = c t ∧ p.port.speed (Z t) = v t := by
  obtain ⟨a, ha⟩ := eventually_atTop.mp ((eventually_ge_atTop s).and ev)
  have g : S.Geodesic (place ∘ z) v (Ici a) :=
    (geo.mono (fun _ ht => (ha _ ht).1)).congr (fun t ht => (ha t ht).2.2.symm) (fun _ _ => rfl)
  obtain ⟨A, u, l, light, neg, H⟩ :=
    (p.arrival ordConnected_Ici nonempty_Ici g
      (fun t ht => (ha t ht).2.2.symm ▸ future t (ha t ht).1)
      (fun t ht => (ha t ht).2.1)
      (by rw [topOf_Ici]; exact lim) qt).2
  rw [topOf_Ici] at l
  have e := OK.omega_zero F qt
  have dry : p.rim.Dry (q, u) :=
    ⟨⟨p.rim_D qd, e.ge, neg_pos.mpr neg, light.1⟩, e⟩
  refine ⟨_, dry, _, lim.prodMk_nhds l, ?_⟩
  have cq := (p.rim.q_reg dry.1.dom).continuousAt
  filter_upwards [((cq.tendsto.comp (lim.prodMk_nhds l)).eventually
    (lt_mem_nhds dry.1.pos)), eventually_ge_atTop a] with t pos ht
  have hx := p.rim_strip.mpr (ha t ht).2.1
  refine ⟨⟨⟨hx.1, hx.2.le, pos, (H t ht).1⟩, hx.2⟩, (ha t ht).2.2, ?_⟩
  rw [Rim.Port.speed, port_jac]
  exact (H t ht).2

end Placed
end Global.Far
end

section
namespace Global.Rim

variable {S T : ST} {R : Rim} {w : State}

lemma Good.ne (g : R.Good w) : w.2 ≠ 0 :=
  fun e => g.pos.ne (by simp [q, e])

namespace Port

abbrev post (P : R.Port S) {incl : S → T}
    (iso : S.IsoEmb T incl) (sr : S.Regular 2) (tr : T.Regular 2) : R.Port T :=
  ⟨P.τ, P.reg, incl ∘ P.place, iso.comp P.emb P.reg sr tr⟩

lemma light (P : R.Port S) (hw : R.Wet w) (h : Lightlike (R.h w.1) (P.τ w.1) w.2)
    (reg : S.Regular 2) : S.Lightlike (P.place w.1) (P.speed w) := by
  apply ((P.emb.isoAt hw.mem).lightlike_iff P.reg reg hw.mem).mpr
  have hl : P.core.Lightlike w.1 w.2 :=
    (lightlike_smul (pow_pos (inv_pos.mpr hw.2) 2)).mpr h
  exact hl.smul (pow_pos hw.2 _)

end Port
end Global.Rim
end

section
namespace NullBoundary.Window

open Global Global.Rim
variable {S : ST} {C : NullBoundary S} (W : Window C) {w : State}

def Lit (z : State) := Lightlike (W.h z.1) (W.τ z.1) z.2

lemma near_lit (hw : W.rim.Dry w) :
    ∀ᶠ z in 𝓝 w, W.rim.Wet z → W.Lit z := by
  -- On the edge, transversality with positive q forces the future orientation.
  have hs := edge_side hw.mem
  have fw := (W.oriented hs).future_of_neg (W.light hw.mem).future hw.1.null.le
    ((N_bil hs.1 _).trans_lt (neg_pos.mp hw.1.pos))
  obtain ⟨v, hv⟩ := W.marker hs
  have e := (W.oriented hs).bil_neg (hv.self_of_nhdsWithin hs) fw hw.1.ne
  have c : CAt 0 (fun z : State => (W.h z.1).bil v z.2) w :=
    CAt.bil ((W.metric _ hs.1).reg.chain contDiffAt_fst) contDiffAt_const contDiffAt_snd
  filter_upwards [continuousAt_fst.eventually (eventually_nhdsWithin_iff.mp hv),
    c.continuousAt.eventually (gt_mem_nhds e)] with z m n wet
  have zs := to_side wet.mem
  have o := W.oriented zs
  exact ⟨wet.1.null, o.dot_pos (o.future_of_neg (m zs).future wet.1.null.le n) wet.1.ne⟩

end NullBoundary.Window
end

namespace Global.Far

open NullBoundary Rim

variable {S T : ST} {F : Far} {d : ℝ}

/-- Continuation with slack: enlarge both spacetime and standard collar
through the would-be corner. -/
public structure Slack (F : Far) (d : ℝ) (place : X 4 → S) (incl : S → T)
    (more : X 4 → T) : Prop where
  pre : F.Placed d 0 place
  full : F.Placed d d more
  vac : S.Vacuum 0
  iso : S.IsoEmb T incl
  eq : EqOn more (incl ∘ place) (F.strip 0)
  original : ∀ x ∈ F.strip d, more x ∈ incl '' S.pts → x ∈ F.strip 0
  light : ∀ {x : ℝ → S} {v : ℝ → X 4} {s : ℝ}, S.Geodesic x v (Ici s) →
    (∀ t ∈ Ici s, S.Lightlike (x t) (v t)) →
    ∃ p ∈ F.domain 0, p 0 = 0 ∧ ∃ z, Tendsto z atTop (𝓝 p) ∧
      ∀ᶠ t in atTop, z t ∈ F.strip 0 ∧ place (z t) = x t

namespace Slack

variable {place : X 4 → S} {incl : S → T} {more : X 4 → T}
  (h : F.Slack d place incl more)
  {C : NullBoundary S} (W : Window C)

abbrev post : W.rim.Port T := W.port.post h.iso h.pre.regular h.full.regular

/-- Produce an aligned state in the enlarged spacetime. -/
lemma align {w : State} (hw : W.rim.Dry w) :
    ∃ z, h.full.port.Align (h.post W) z w := by
  obtain ⟨V, hv, q, hq, rfl⟩ := exists_tube hw.1 hw.2
  obtain ⟨b, hb⟩ := nonempty_Ioo.mpr V.pos
  let Y := V.play q b
  have wet : ∀ t, 0 ≤ t → W.rim.Wet (Y t) :=
    fun _ ht => V.wet hq (V.marked hq hb ht).1
  obtain ⟨s, hs⟩ : ∃ s, ∀ t, s ≤ t → 0 ≤ t ∧ W.Lit (Y t) := by
    apply eventually_atTop.mp
    filter_upwards [eventually_ge_atTop _, (V.play_tendsto hq hb).eventually
      (W.near_lit hw)] with t ht lt using ⟨ht, lt (wet t ht)⟩
  have sub : Ici s ⊆ Ici 0 := fun t ht => (hs t ht).1
  -- The ray arrives in standard coordinates by classification in S.
  obtain ⟨p, pd, pt, z, l, ez⟩ := h.light ((W.port.placed h.pre.regular hq hb).mono sub)
    (fun t ht => W.port.light (wet t (sub ht)) (hs t ht).2 h.pre.regular)
  have deck : p ∈ F.deck d :=
    ⟨by rw [pt]; exact neg_lt_zero.mpr h.full.gate_pos, pt.le,
      ret_lt.mp (pd.2.2.trans_lt (by linarith only [h.full.d_pos]))⟩
  -- Hence in T, the ray has a dry terminal state.
  let P := h.post W
  obtain ⟨w, dry, Z, lim, ev⟩ :=
    h.full.terminal ((P.placed h.full.regular hq hb).mono sub)
      (fun t ht => (P.light (wet t (sub ht)) (hs t ht).2 h.full.regular).future) l
      (ez.mono fun t ht => ⟨strip_sub h.pre.le ht.1,
        (h.eq ht.1).trans (congrArg incl ht.2)⟩)
      deck pt
  apply Port.align _ _ h.full.standard.toRigidity hq hv hb dry lim
  filter_upwards [ev, eventually_ge_atTop (0:ℝ)] with t et ht using
    ⟨et.1, wet t ht, et.2.1.symm, et.2.2.symm⟩

open Cyl (rad)

lemma exclude {x : X 4} (hx : x ∈ h.full.rim.side)
    (reach : ∀ᶠ y in 𝓝 x, y ∈ h.full.rim.inner → more y ∈ incl '' S.pts) :
    1-0 < rad x := by
  -- Nearby inward point, keeping exactly the same radius.
  have c : Tendsto (fun t => X.cons t (X.tail x)) (𝓝[<] (x 0)) (𝓝 x) := by
    have l : Tendsto (fun t => (t, X.tail x)) (𝓝[<] (x 0)) (𝓝 (x 0, X.tail x)) :=
      tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)
    simpa [Function.comp_def] using X.continuous_cons.continuousAt.tendsto.comp l
  obtain ⟨t, ht, d, r⟩ := (eventually_mem_nhdsWithin.and
    (c.eventually ((h.full.rim.openD.eventually_mem hx.1).and reach))).exists
  have neg : X.cons t (X.tail x) 0 < 0 := by
    rw [X.cons_zero]
    exact (show t < x 0 from ht).trans_le (h.full.rim_side.mp hx).2.1
  have wet := (h.full.standard.sign _ d).1.mpr neg
  have := h.original _ (h.full.rim_strip.mp wet) (r wet)
  simpa [rad] using this.2

/-!
## Globalizing the comparison

Use turns delivered by `Align.turn` (orientation standard to alternative),
and take the union of their images. Inverses agree on overlaps and glue to
a single map G: where defined, G can be read off as a limit from the interior.
The same is true of the scale K (limit of ratios).

We use turns across the extended rim. A posteriori each comparison actually
lives in the original collar: otherwise it would encounter new spacetime
points there, by `exclude`.
-/

structure Trial (C : NullBoundary S) where
  W : Window C
  shadow : Shadow W.rim.edge W.h W.o
  f : X 4 → X 4
  a : X 4 → ℝ

local notation "R" => (h.full.rim)
local notation "B" => (F.window 0 place)

abbrev Trial.pt (P : Trial C) := P.W.c.pt ∘ P.f

/-- A trial works at points of the standard collar where it gives a
comparison in a neighborhood. -/
structure Works (P : Trial C) (x : X 4) : Prop where
  side : x ∈ (R).side
  germ : ∀ᶠ y in 𝓝 x, (R).Turn P.W.rim P.f P.a y ∧
    (y ∈ (R).inner → incl (C.place (P.pt y)) = more y)

variable (C)

/-- The set on which the inverse comparison is realized. -/
def locus : Set C.collar := {p | ∃ (P : Trial C) (x : X 4), h.Works P x ∧ P.pt x = p}

def reads (_h : F.Slack d place incl more) :=
  Function.invFunOn place (F.strip 0) ∘ C.place

def G (p : C.collar) := limUnder (𝓝[C.inner] p) (h.reads C)

def K (p : C.collar) := limUnder (𝓝[C.inner] p) fun q => C.Ω q / F.omega (h.reads C q)

variable {C}

lemma covered (cv : C.Competes) : C.edge ⊆ h.locus C := by
  intro p hp
  obtain ⟨W, ⟨sh⟩, x, hx, rfl⟩ := cv.window h.pre.regular hp
  obtain ⟨v, dry⟩ := W.transverse hx
  obtain ⟨z, al⟩ := h.align W dry
  obtain ⟨e, a, t⟩ := al.turn h.full.regular h.full.standard
  exact ⟨⟨W, sh, _, a⟩, z.1, ⟨edge_side al.dry.1.mem, t⟩, congrArg W.c.pt e⟩

namespace Works
variable {h} {P : Trial C} {x : X 4} (w : h.Works P x)
include w

lemma nearby : ∀ᶠ y in 𝓝[(R).side] x, h.Works P y :=
  (eventually_mem_nhdsWithin.and
    (w.germ.eventually_nhds.filter_mono nhdsWithin_le_nhds)).mono fun _ hy => ⟨hy.1, hy.2⟩

lemma turn : (R).Turn P.W.rim P.f P.a x := w.germ.self_of_nhds.1

lemma box : P.f x ∈ P.W.c.box := P.W.box (w.turn.side.mpr w.side)

lemma pt : P.pt x ∈ C.collar.pts := P.W.pt w.box

lemma factor : C.Ω (P.pt x) = P.a x * (R).omega x :=
  (P.W.oeq _ w.turn.dst w.box).symm.trans w.turn.fact

lemma inner : P.pt x ∈ C.inner ↔ x ∈ (R).inner := by
  rw [NullBoundary.inner, Rim.inner, mem_ofPred, mem_ofPred, and_iff_right w.pt,
    and_iff_right w.turn.src, w.factor, mul_pos_iff_of_pos_left w.turn.pos]

lemma edge : P.pt x ∈ C.edge ↔ x ∈ (R).edge := by
  rw [NullBoundary.edge, Rim.edge, mem_ofPred, mem_ofPred, and_iff_right w.pt,
    and_iff_right w.turn.src, w.factor, mul_eq_zero, or_iff_right w.turn.pos.ne']

lemma deck : x ∈ F.deck 0 := by
  have d := h.full.rim_side.mp w.side
  exact ⟨d.1, d.2.1, h.exclude w.side (w.germ.mono fun y ty hy =>
    ⟨_, P.W.emb.maps (ty.1.inner.mpr hy), ty.2 hy⟩)⟩

lemma strip (hx : x ∈ (R).inner) : x ∈ F.strip 0 :=
  h.pre.to_strip (show x ∈ (B).inner from ⟨w.deck, hx.2⟩)

lemma physical (hx : x ∈ (R).inner) : C.place (P.pt x) = place x :=
  h.iso.emb.inj (P.W.emb.maps (w.turn.inner.mpr hx)) (h.pre.emb.maps (w.strip hx))
    ((w.germ.self_of_nhds.2 hx).trans (h.eq (w.strip hx)))

lemma reads (hx : x ∈ (R).inner) : h.reads C (P.pt x) = x := by
  rw [Slack.reads, Function.comp_apply, w.physical hx]
  exact h.pre.emb.inj.leftInvOn_invFunOn (w.strip hx)

lemma onto_f : map P.f (𝓝[(R).side] x) = 𝓝[P.W.c.box] (P.f x) := by
  have e := (w.turn.reg.inverse_facts le_rfl (w.turn.bij w.side).1).1
  rw [nhdsWithin, nhdsWithin, ← e, ← map_inf_principal_preimage]
  congr 1
  apply nhdsWithin_eq_iff_eventuallyEqSet.mpr
  filter_upwards [w.germ] with y hy
  exact propext (hy.1.side.symm.trans ((and_iff_right hy.1.dst).trans
    (P.W.shape _ hy.1.dst).symm))

lemma onto : map P.pt (𝓝[(R).side] x) = 𝓝[C.collar.pts] (P.pt x) := by
  rw [Trial.pt, ← map_map, w.onto_f]
  exact P.W.chart.pt_map w.box

lemma onto_inner : map P.pt (𝓝[(R).inner] x) = 𝓝[C.inner] (P.pt x) := by
  have sub : C.inner ⊆ C.collar.pts := fun _ h => h.1
  rw [← inter_eq_self_of_subset_right sub, nhdsWithin_inter', ← w.onto,
    ← map_inf_principal_preimage, ← nhdsWithin_inter']
  congr 1
  apply nhdsWithin_eq_iff_eventuallyEqSet.mpr
  filter_upwards [eventually_nhdsWithin_iff.mp w.nearby] with y hy
  exact propext ⟨fun m => ⟨to_side m, (hy (to_side m)).inner.mpr m⟩, fun m =>
    (hy m.1).inner.mp m.2⟩

lemma near_inner : ∀ᶠ y in 𝓝[(R).inner] x, h.Works P y ∧ y ∈ (R).inner :=
  (w.nearby.filter_mono (nhdsWithin_mono _ (fun _ => to_side))).and eventually_mem_nhdsWithin

lemma G_eq : h.G C (P.pt x) = x := by
  have := Port.side_ne h.full.standard w.side
  rw [G, ← w.onto_inner]
  apply Tendsto.limUnder_eq
  exact tendsto_map'_iff.mpr ((tendsto_id'.mpr nhdsWithin_le_nhds).congr'
    (w.near_inner.mono fun _ hy => (hy.1.reads hy.2).symm))

lemma K_eq : h.K C (P.pt x) = P.a x := by
  have := Port.side_ne h.full.standard w.side
  rw [K, ← w.onto_inner]
  apply Tendsto.limUnder_eq
  rw [tendsto_map'_iff]
  apply (w.turn.cont.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [w.near_inner] with y hy
  rw [Function.comp_apply, hy.1.reads hy.2]
  exact ((div_eq_iff hy.2.2.ne').mpr hy.1.factor).symm

lemma unique {P' : Trial C} (w' : h.Works P' x) : P.pt x = P'.pt x := by
  have := Port.side_ne h.full.standard w.side
  refine tendsto_nhds_unique_of_eventuallyEq
    (w.onto_inner.trans_le nhdsWithin_le_nhds)
    (w'.onto_inner.trans_le nhdsWithin_le_nhds) ?_
  filter_upwards [w.near_inner, w'.near_inner] with y hy hy'
  have m := hy.1.inner.mpr hy.2
  have m' := hy'.1.inner.mpr hy.2
  exact P.W.valid.embedding.inj ⟨m.1, m⟩ ⟨m'.1, m'⟩
    ((hy.1.physical hy.2).trans (hy'.1.physical hy.2).symm)

lemma dom : P.pt x ∈ P.W.c.dom := P.W.chart.inv_maps w.box

lemma coord : P.W.c.coord (P.pt x) = P.f x := P.W.chart.right w.box

lemma reg : C.collar.FuncAt 1 (h.G C) (P.pt x) := by
  obtain ⟨g, cg, inv, -⟩ := w.turn.reg.exists_inverse le_rfl (w.turn.bij w.side).1
  have ch := (P.W.chart.funcAt_coord w.dom).of_le (show 1 ≤ 3 by decide)
  rw [← w.coord] at cg
  apply (ch.post_local P.W.valid.atlas cg.ev_nat).congr P.W.valid.atlas
  rw [← w.onto, Filter.EventuallyEq, eventually_map]
  filter_upwards [w.nearby, inv.filter_mono nhdsWithin_le_nhds] with y hy e
  rw [hy.G_eq, Function.comp_apply, hy.coord]
  exact e.symm

lemma chain (v : X 4) :
    fderiv ℝ P.f x (C.collar.deriv (h.G C) (P.pt x) v) = (P.W.c.jac (P.pt x)).mv v := by
  have e : P.f ∘ h.G C =ᶠ[𝓝[C.collar.pts] (P.pt x)] P.W.c.coord := by
    rw [← w.onto, Filter.EventuallyEq, eventually_map]
    filter_upwards [w.nearby] with y hy
    rw [Function.comp_apply, hy.G_eq, hy.coord]
  have d := w.reg.deriv_post P.W.valid.atlas w.pt
    (show CAt 1 P.f _ by rw [w.G_eq]; exact w.turn.reg) v
  rw [w.G_eq, Atlas.deriv_congr P.W.valid.atlas w.pt e,
    P.W.chart.deriv_coord P.W.valid.atlas w.dom] at d
  exact d.symm

lemma injective : Function.Injective (C.collar.deriv (h.G C) (P.pt x)) := by
  intro u v e
  apply Mat.det_ne_iff.mp (P.W.chart.det _ w.dom)
  rw [← w.chain, ← w.chain, e]

lemma normal (hp : P.pt x ∈ C.edge) :
    C.collar.deriv (h.G C) (P.pt x) (C.normal (P.pt x)) =
      (h.K C (P.pt x))⁻¹ • (R).N (h.G C (P.pt x)) := by
  apply (w.turn.bij w.side).1
  rw [w.chain, w.G_eq, w.K_eq, map_smul,
    Turn.normal (w.germ.mono fun _ hy => hy.1) (w.edge.mp hp),
    inv_smul_smul₀ w.turn.pos.ne', P.W.normal w.dom (by rw [w.coord]; exact w.turn.dst),
    w.coord]

lemma open_G :
    𝓝[F.deck 0] (h.G C (P.pt x)) ≤ map (h.G C) (𝓝[C.collar.pts] (P.pt x)) := by
  have e : h.G C ∘ P.pt =ᶠ[𝓝[(R).side] x] id := w.nearby.mono fun _ hy => hy.G_eq
  rw [← w.onto, map_map, map_congr e, map_id, w.G_eq]
  exact nhdsWithin_mono _ (fun _ hy => h.full.rim_side.mpr (deck_sub h.pre.le hy))

lemma cont_K : ContinuousWithinAt (h.K C) C.collar.pts (P.pt x) := by
  rw [ContinuousWithinAt, ← w.onto, tendsto_map'_iff, w.K_eq]
  exact (w.turn.cont.tendsto.mono_left nhdsWithin_le_nhds).congr'
    (w.nearby.mono fun _ hy => hy.K_eq.symm)

end Works

lemma op : RelOpen C.collar.pts (h.locus C) := by
  constructor
  · rintro _ ⟨_, _, w, rfl⟩
    exact w.pt
  · rintro _ ⟨_, _, w, rfl⟩
    rw [← w.onto]
    exact w.nearby.mono fun _ hy => ⟨_, _, hy, rfl⟩

lemma maps : MapsTo (h.G C) (h.locus C) (F.deck 0) := by
  rintro _ ⟨_, _, w, rfl⟩
  rw [w.G_eq]
  exact w.deck

lemma embedding (cv : C.Competes) :
    (C.collar.sub (h.locus C)).Embedding (B).collar.toAtlas 1 (h.G C) ∧
    RelOpen (F.deck 0) (h.G C '' h.locus C) := by
  let M := C.collar.toAtlas.sub (h.locus C)
  let N := Atlas.euclid (F.deck 0)
  have e : M.pts = h.locus C := inter_eq_self_of_subset_right h.op.1
  have ma : ∀ p ∈ M.pts, C.collar.MapAt N 1 (h.G C) p := by
    intro p hp
    refine (Atlas.mapAt_to_euclid cv.atlas hp.1).mpr
      ⟨(eventually_mem_set.mpr (h.op.2 _ hp.2)).mono fun _ hx => h.maps hx, ?_⟩
    obtain ⟨_, _, w, rfl⟩ := hp.2
    exact w.reg
  have m : M.Map N 1 (h.G C) :=
    (Atlas.map_iff (cv.atlas.sub_rel h.op)).mpr fun p hp => (ma p hp).sub_dom _
  have onto : ∀ p ∈ M.pts, 𝓝[N.pts] (h.G C p) ≤ map (h.G C) (𝓝[M.pts] p) := by
    rw [e]
    intro p hp
    rw [h.op.nhdsWithin_eq hp]
    obtain ⟨_, _, w, rfl⟩ := hp
    exact w.open_G
  refine ⟨m.embedding_of_onto ?_ ?_ onto, e ▸ m.relOpen_of_onto onto⟩
  · rw [e]
    rintro _ ⟨_, x, w, rfl⟩ _ ⟨_, y, v, rfl⟩ eq
    rw [w.G_eq, v.G_eq] at eq
    subst y
    exact w.unique v
  · intro p hp u v
    rw [(ma p hp).diff_sub_dom cv.atlas h.pre.valid.atlas h.op.thickSub hp,
      Atlas.diff_to_euclid (h.maps hp.2), Atlas.diff_to_euclid (h.maps hp.2)]
    obtain ⟨_, _, w, rfl⟩ := hp.2
    exact fun eq => w.injective eq

lemma Gedge (cv : C.Competes) : MapsTo (h.G C) C.edge (B).edge := by
  intro p hp
  obtain ⟨_, _, w, rfl⟩ := h.covered cv hp
  rw [w.G_eq]
  exact ⟨w.deck, (w.edge.mp hp).2⟩

lemma Kpos (cv : C.Competes) {p} (hp : p ∈ C.edge) : 0 < h.K C p := by
  obtain ⟨_, _, w, rfl⟩ := h.covered cv hp
  rw [w.K_eq]
  exact w.turn.pos

open Rim.Screen
section

variable (cv : C.Competes) {γ : ℝ → C.collar} {I : Set ℝ}
  (hi : I.OrdConnected) (hg : C.Generator γ I)
include cv hi hg

/-- G takes generators to reparametrized generators. -/
lemma arc : Arc R (h.G C ∘ γ) (fun t => (h.K C (γ t))⁻¹) I := by
  refine ⟨h.full.standard.full, h.full.flat, hi, ?_, ?_, ?_⟩
  · intro t ht
    have e := h.Gedge cv (hg.1 ht)
    exact ⟨h.full.rim_D (deck_sub h.pre.le e.1), e.2⟩
  · intro t ht
    obtain ⟨_, _, w, e⟩ := h.covered cv (hg.1 ht)
    exact ((e ▸ w.cont_K : ContinuousWithinAt (h.K C) _ (γ t)).tendsto.comp
      (hg.2 t ht).tendsto).inv₀ (h.Kpos cv (hg.1 ht)).ne'
  · intro t ht
    have m := hg.1 ht
    obtain ⟨_, _, w, e⟩ := h.covered cv m
    have f : C.collar.FuncAt 1 (h.G C) (γ t) := e ▸ w.reg
    have d := f.comp_tangent (hg.2 t ht) cv.atlas ht
    rw [Function.comp_apply, ← e, w.normal (e.symm ▸ m), e] at d
    exact d

/-- On each such arc K is locally constant (`Turn.affine`) and thus constant. -/
lemma fixed {t u} (ht : t ∈ I) (hu : u ∈ I) : h.K C (γ t) = h.K C (γ u) := by
  refine hi.isPreconnected.induction₂ (fun t u => h.K C (γ t) = h.K C (γ u)) ?_
    (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm) ht hu
  intro t ht
  obtain ⟨P, x, w, e⟩ := h.covered cv (hg.1 ht)
  have loc : ∀ᶠ p in 𝓝[C.collar.pts] (γ t),
      h.Works P (h.G C p) ∧ h.K C p = P.a (h.G C p) := by
    rw [← e, ← w.onto, eventually_map]
    filter_upwards [w.nearby] with y hy
    rw [hy.G_eq]
    exact ⟨hy, hy.K_eq⟩
  have near := (hg.2 _ ht).tendsto.eventually loc
  filter_upwards [self_mem_nhdsWithin, Ode.eventually_segment hi ht near] with u hu good
  have sub := hi.uIcc_subset ht hu
  have a := h.arc cv hi hg
  have aj : Arc R (h.G C ∘ γ) (fun t => (h.K C (γ t))⁻¹) (uIcc t u) :=
    ⟨a.full, a.flat, ordConnected_uIcc, a.edge.mono_left sub, a.cont.mono sub,
     fun _ hv => (a.deriv _ (sub hv)).mono sub⟩
  rw [(good t left_mem_uIcc).2, (good u right_mem_uIcc).2]
  exact Turn.affine aj h.full.standard P.shadow
    (fun _ hv => (good _ hv).1.germ.mono fun _ hy => hy.1)
    left_mem_uIcc right_mem_uIcc

lemma tangent : ∃ c : ℝ, 0 < c ∧
    (B).collar.Tangent (h.G C ∘ γ) (fun t => c • (B).normal ((h.G C ∘ γ) t)) I := by
  rcases I.eq_empty_or_nonempty with rfl|⟨t, ht⟩
  · exact ⟨1, one_pos, fun _ h => h.elim⟩
  have m : MapsTo (h.G C ∘ γ) I (F.deck 0) := fun _ hu => (h.Gedge cv (hg.1 hu)).1
  refine ⟨_, inv_pos.mpr (h.Kpos cv (hg.1 ht)), Atlas.tangent_euclid.mpr ⟨m, fun u hu => ?_⟩⟩
  have e := h.fixed cv hi hg ht hu
  rw [h.pre.normal place (m hu), e]
  exact (h.arc cv hi hg).deriv u hu

end

include h in
/-- Canonicity in presence of slack. -/
public theorem canonical : (B).Canonical := by
  refine ⟨fun _ cv => cv.competitor h.pre.regular h.vac, ?_⟩
  intro C cv
  obtain ⟨emb, image⟩ := h.embedding cv
  refine ⟨_, h.op, h.covered cv, h.G C, emb, image, h.Gedge cv, ?_, ?_,
    fun _ _ hi hg => h.tangent cv hi hg⟩
  · rintro _ ⟨⟨_, _, w, rfl⟩, i⟩
    rw [w.G_eq]
    exact ⟨w.deck, (w.inner.mp i).2⟩
  · rintro _ ⟨⟨_, _, w, rfl⟩, i⟩
    rw [Function.comp_apply, w.G_eq]
    exact (w.physical (w.inner.mp i)).symm

include h

public theorem good (sep : (F.window 0 place).Separated) : (F.scri place).Good where
  width := h.pre.gate_pos
  valid := h.pre.valid
  edge := fun _ hx => h.pre.zero hx.2.2
  holder := h.pre.half _
  separated := sep
  canonical := h.canonical
  flat := fun _ hx => h.pre.hess hx
  generator := fun _ hn => h.pre.gen hn _
  cut := fun _ _ => line_zero _
  bij := h.pre.line_bij _
  continuous := fun _ hx => (h.pre.line_cont hx.1 hx.2).continuousWithinAt
  round := h.pre.round
  crosses n hn u hu := by
    have i := hu.trans h.pre.cut_time
    have e : ret (F.line n (F.stamp n u)) = u := by
      rw [h.pre.line_stamp hn i, h.pre.walk_ret hn i]
    have l := (h.pre.stamp_neg hn i).mpr hu
    exact ⟨_, ⟨l, e⟩, fun _ ht => (h.pre.ret_line hn).injOn ht.1.le l.le (ht.2.trans e.symm)⟩

public theorem continues (sep : (F.window d more).Separated) :
    (F.scri place).Continues incl d more where
  range := ⟨h.full.d_pos, h.full.d_lt⟩
  valid := h.full.valid
  edge := fun _ hx => h.full.zero hx.2.2
  holder := h.full.half _
  separated := sep
  agrees := fun _ hx => h.eq (h.pre.to_strip hx)
  original := fun _ hx hy => h.pre.inner _ (h.original _ (h.full.to_strip hx) hy)
  generator := fun _ hn => h.full.gen_long hn _

end Slack
end Global.Far

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
