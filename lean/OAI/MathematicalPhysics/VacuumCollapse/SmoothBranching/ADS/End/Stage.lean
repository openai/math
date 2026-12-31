module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.End.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.InnerEndHorizon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.End.Rescale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star.Bloom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.CylinderAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Workspace.Exit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.SignAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Signals
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundarySection

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTangentBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManNull

/-!
# Setting the stage

Fix the output of the reflecting core gluing theorem. Define our collapsing
universe (region, markings and units). Here:

* The predictable region candidate has a Cauchy surface, namely the marked
  slice for core insertion (cf. ADm1). Hence it embeds into our original
  greatest development, by recentering there.
* As soon as we have the tip and horizon analysis (`View`), that embedding
  is onto. Thus we automatically have a greatest development.
* We also set up the regular horizon, both extensions (finite and smooth),
  deadline cut, and incoming argument for rays.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.End

set_option autoImplicit false

@[expose] public section

noncomputable section

open Build Set Filter Topology Lor
open scoped ContDiff

/-- Geometry input, including a realization by core gluing. -/
structure Stage where
  k : ℕ
  high : 30 ≤ k
  c : Star.Core
  bloom : Star.Bloom c
  ℓ : ℝ
  L : Universe
  μ : V 3 → L.M
  b : sph 2 → ℝ
  d : sph 2 → ℝ
  lower : IsLower c ℓ L μ b
  M : Model
  e : L.M → M.w.N
  ok : M.Correct k c ℓ d
  lower_emb : M.EmbedsLower c ℓ L μ b d e

namespace Stage

variable (s : Stage)

abbrev w := s.M.w

/-- Candidate greatest development. -/
abbrev X : Universe where
  M := s.w.N
  W := s.M.wall s.ℓ
  U := s.M.B s.c
  σ := s.e ∘ s.L.σ

abbrev H := s.M.C s.c

def ν : V 3 → s.X.M := s.e ∘ s.μ

lemma scale : s.X.g = s.w.g.scale (s.ℓ ^ 2) := s.ok.scale

lemma high' : (30 : ℕ∞ω) ≤ s.k := by exact_mod_cast s.high

lemma wallD : s.X.W.Good s.k s.w.D :=
  s.ok.wall_good.of_le ((by decide : (2 : ℕ∞ω) ≤ 30).trans s.high') (self_le_add_right _ _)

lemma connD : IsConnected s.w.D := by
  apply s.ok.connected_P.subset_closure s.ok.PD
  rw [s.ok.phys]
  exact fun _ hx => s.wallD.closure hx

lemma μ_slice : ν s '' disk = range s.w.σ := s.lower_emb.slice

lemma realLower :
    ∃ U, s.L.W.Good ∞ U ∧ U ⊆ s.L.U ∧ past s.L s.μ ⊆ U ∧
      s.L.W.Emb s.X.W ∞ U s.X.U s.e := s.lower_emb.emb

lemma μ_span : s.L.W.Span s.μ where
  compact := isCompact_disk
  around := s.lower.mg.toLocal.around.mono s.lower.maps.image_subset
  cd := s.lower.cd
  spacelike := s.lower.spacelike
  injOn := s.lower.injOn
  toFace p := (s.lower.boundary p).2

lemma μ_past : s.μ '' disk ⊆ past s.L s.μ :=
  fun _ hx => ⟨_, hx, .refl (s.lower.maps.image_subset hx)⟩

lemma μ_whole [Wall.FullAPI] : s.L.W.Whole s.L.U s.μ :=
  s.lower.mg.full.whole s.μ_span s.lower.maps

lemma initial_past [Wall.FullAPI] [Wall.CausalAPI] :
    s.L.initial ⊆ past s.L s.μ := by
  intro x hx
  rcases s.μ_whole.past_or_future (s.lower.mg.cauchy.subset hx) with hp | hf
  · exact hp
  obtain ⟨_, ⟨z, hz, rfl⟩, hc⟩ := hf
  have m := s.lower.mg.toDev.whole
  have : s.μ z ∈ s.L.h.past _ _ := ⟨_, hx, hc⟩
  rw [m.past_eq_diff] at this
  exact (this.2 (s.lower.after hz)).elim

section

variable [World.SignAPI]

lemma candidate : s.w.Pre s.X.U := s.ok.sign.pre

lemma closed : closure s.X.U ⊆ s.w.D := s.candidate.closure_subset

lemma subset : s.X.U ⊆ s.w.D := s.candidate.subset

lemma pastSet : s.X.h.PastSet s.w.D s.X.U :=
  fun _ _ h => s.candidate.pastSet (h.mono s.ok.DW)

lemma relU : RelOpen s.X.U s.w.D :=
  ⟨s.subset, fun x hx => nhdsWithin_mono x s.ok.DW (s.candidate.nhds_W hx)⟩

lemma wallU : s.X.W.Good ∞ s.X.U := by
  obtain ⟨_, h, sub, hpre, -⟩ := s.ok.smooth_part
  exact h.mono ⟨hpre, fun x hx => nhdsWithin_mono x sub (s.relU.mem x hx)⟩

lemma phys : s.X.phys = s.X.U ∩ s.w.P :=
  s.relU.interior_eq.trans (congrArg _ s.ok.phys.symm)

lemma e_maps : MapsTo s.e (past s.L s.μ) s.X.U :=
  mapsTo_iff_image_subset.mpr (s.lower_emb.image.subset.trans s.candidate.past_subset)

lemma copy : s.L.W.Copy s.X.W ∞ (past s.L s.μ) s.e := by
  obtain ⟨U, h, -, sub, e⟩ := s.realLower
  exact e.asCopy h.toLocal s.wallU.toLocal sub

/-- The central slice ν = e ∘ μ is Cauchy in our candidate. -/
lemma whole [PathTheory] [LimitAPI] : s.X.W.Whole s.X.U s.ν where
  toLocal := s.wallU.toLocal
  span := s.μ_span.copy (s.copy.mono s.μ_past)
  cauchy := s.μ_slice.symm ▸ s.candidate.cauchy_of_frame s.ok.toFrame s.ok.no_reverse

section

variable [Wall.CausalAPI] [Wall.FullAPI]

lemma data [SurfaceAPI] : s.X.data = s.L.data :=
  s.lower.mg.toDev.whole.span.copy_data (s.copy.mono s.initial_past)

omit [Wall.FullAPI] [Wall.CausalAPI] in
lemma slice_future [PathTheory] : s.ν '' disk ⊆ s.X.future := by
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, h⟩ := s.lower.after hz
  refine ⟨s.X.σ x, ⟨x, hx, rfl⟩, ?_⟩
  have c : s.L.h.Causal (past s.L s.μ) (s.L.σ x) (s.μ z) :=
    pastSet_past.causal (h.causal s.lower.mg.goodOn) (s.μ_past ⟨_, hz, rfl⟩)
  obtain ⟨_, hU, -, sub, e⟩ := s.realLower
  obtain ⟨p, hp, hm, h0, h1⟩ := c
  exact ⟨_, e.map_causalOn hU.toBasic s.wallU.toBasic hp (hm.mono_right sub), s.e_maps.comp hm,
    congrArg s.e h0, congrArg s.e h1⟩

variable [PathTheory] [LimitAPI] [SurfaceAPI] [GeoAPI] [WallGeoAPI]

/-- Identification after we have the horizon and emitter information.
Rigidity on the past is used to apply the maximality criterion. -/
lemma identification {r : Runaway s.X} (v : r.View s.k) :
    ∃ g, s.L.W.Emb s.X.W ∞ s.L.U s.X.U g ∧ g '' s.L.U = s.X.U ∧
      EqOn g s.e (Build.past s.L s.μ) := by
  have copy := s.copy.mono s.μ_past
  obtain ⟨f, emb, match_slice⟩ := s.lower.mg.full.terminal s.μ_whole s.whole
    (s.μ_span.copy_data copy) (s.μ_span.toFace.copy_rim copy)
  obtain ⟨U, hU, hsub, sub, e⟩ := s.realLower
  obtain ⟨x, hx⟩ := s.μ_whole.connected_past.nonempty
  have o := hU.component x
  have sub' := s.μ_whole.connected_past.isPreconnected.subset_connectedComponentIn hx sub
  have equ := ((emb.comp e hU.toBasic).restrict o.subset subset_rfl).eqOn_of_span
    (s.lower.mg.emb_id.restrict (o.subset.trans hsub) subset_rfl).toImm (hU.mono o).toBasic
    s.lower.mg.toBasic isPreconnected_connectedComponentIn s.μ_span
    (mapsTo_iff_image_subset.mpr (s.μ_past.trans sub')) match_slice
  have onto := v.onto s.μ_whole s.whole emb match_slice
    (fun _ hx => ⟨_, s.e_maps hx, equ (sub' hx)⟩)
  let : Nonempty s.X.M := ⟨s.X.σ 0⟩
  obtain ⟨ϕ, rfl, src, -, -, inv⟩ := emb.exists_oph s.wallU.toBasic s.lower.mg.toBasic
  rw [onto] at inv
  refine ⟨_, inv, (inv.maps s.lower.mg.toBasic).image_subset.antisymm
    (fun _ hx => ⟨_, onto.subset ⟨_, hx, rfl⟩, ϕ.left_inv (src hx)⟩), fun y hy => ?_⟩
  exact (congrArg ϕ.symm (equ (sub' hy)).symm).trans (ϕ.left_inv (src (s.e_maps hy)))

/-- Transfer development and greatest-development properties across
the identification (for the original initial data). -/
lemma mg {r : Runaway s.X} (v : r.View s.k) : s.X.MG := by
  obtain ⟨g, emb, onto, eq⟩ := s.identification v
  have eqσ : EqOn (g ∘ s.L.σ) s.X.σ disk := fun x hx => eq (s.initial_past ⟨_, hx, rfl⟩)
  refine ⟨⟨s.wallU, ?_, ?_⟩, ?_⟩
  · obtain ⟨_, hU, -, sub, e⟩ := s.realLower
    exact (s.lower.mg.slice.of_maps (mapsTo_iff_image_subset.mpr
      (s.initial_past.trans sub))).image hU.toLocal s.wallU.toLocal e
  · have h := s.lower.mg.toDev.whole.image s.wallU.toLocal emb
    rw [onto] at h
    rw [← eqσ.image_eq]
    exact h.cauchy
  · intro _ _ _ _ d data
    obtain ⟨f, e, h⟩ := s.lower.mg.terminal d (data.trans s.data)
    exact ⟨_, emb.comp e d.toBasic, fun x hx => (congrArg g (h hx)).trans (eqσ hx)⟩

end

/-! ## Horizon geometry -/

end

abbrev cutMap (θ : sph 2) : cyl := (s.d θ, θ)

def cut : Set s.X.M :=
  {x ∈ s.X.W.face s.w.D | s.X.mark x ∈ range s.cutMap}

def regular : Set s.X.M :=
  s.H.e '' {p ∈ Cylinder.domain | p.2 ≠ s.H.star}

lemma marks :
    range (fun θ => s.X.mark (s.H.e (1, θ))) = range s.cutMap := by
  refine s.ok.end_mark.trans ?_
  ext ⟨t, θ⟩
  simp [cutMap, eq_comm]

section

variable [World.CylinderAPI]

lemma cylinder : s.H.IsNull s.X.h s.k :=
  s.ok.cyl_shape.null

lemma cd (p) (hp : p ∈ Cylinder.domain) : CdAt cyl s.X.M s.k s.H.e p := by
  rcases p with ⟨t, θ⟩
  rcases lt_or_eq_of_le (show t ≤ 1 from hp) with h | rfl
  · exact s.cylinder.regular _ h
  · exact s.ok.end_regular θ

lemma smooth (p) (hp : p ∈ Cylinder.domain) (h : p.2 ≠ s.H.star) :
    ∀ᶠ q in 𝓝 p, CdAt cyl s.X.M ∞ s.H.e q := by
  rcases p with ⟨t, θ⟩
  rcases lt_or_eq_of_le (show t ≤ 1 from hp) with ht | rfl
  · filter_upwards [continuousAt_fst (Iio_mem_nhds ht), continuousAt_snd (compl_singleton_mem_nhds h)]
      with q hq hq' using s.cylinder.smooth q hq hq'
  · exact s.ok.end_smooth _ h

lemma inj : InjOn s.H.e Cylinder.domain :=
  injOn_iff_injective.mpr s.cylinder.embedding.injective

lemma closure_eq : s.w.D ∩ closure s.H.image = s.H.complete :=
  s.ok.cyl_shape.end_strip.closure_eq

lemma cylinder_phys : s.H.image = s.H.complete ∩ interior s.w.D := by
  rw [← s.ok.phys, inter_comm]
  exact s.ok.cyl_shape.image.trans (congrArg _ s.ok.cyl_shape.complete.symm)

lemma endpoint (θ) : s.H.e (1, θ) ∈ s.cut := by
  have he : s.H.e (1, θ) ∈ s.H.complete := ⟨_, (le_refl _ : (1:ℝ) ≤ 1), rfl⟩
  rcases s.wallD.dichotomy (s.closure_eq.symm.subset he).1 with hp | hp
  · obtain ⟨p, ht, hp'⟩ := s.cylinder_phys.symm.subset ⟨he, hp⟩
    change p.1 < 1 at ht
    obtain rfl := s.inj ht.le (le_refl (1:ℝ)) hp'
    exact (lt_irrefl _ ht).elim
  · exact ⟨hp, s.marks.subset ⟨_, rfl⟩⟩

lemma cut_subset : range s.cutMap ⊆ s.X.W.dom s.w.D := by
  rw [← s.marks]
  rintro _ ⟨θ, rfl⟩
  exact ⟨_, (s.endpoint θ).1, rfl⟩

lemma cylinder_end : s.H.NullEnd s.X.Ω s.w.D s.cut := by
  refine ⟨range_subset_iff.mpr s.endpoint |>.antisymm ?_, s.closure_eq, fun θ => ?_⟩
  · intro x hx
    obtain ⟨θ, hm⟩ := s.marks.symm.subset hx.2
    exact ⟨_, s.wallD.injOn (s.endpoint θ).1 hx.1 hm⟩
  · have eq (x : s.X.M) : s.M.F.Ω x = s.ℓ * s.X.Ω x :=
      (mul_div_cancel₀ _ s.lower.pos.ne').symm
    have he := (s.endpoint θ).1
    have ht : ((jac s.X.M line s.M.F.Ω (s.H.e (1, θ))).mulVec (s.H.vel 1 θ)) 0 < 0 :=
      s.ok.cyl_shape.end_strip.transverse θ
    rw [jac_of_mul ((s.wallD.cdNear.cdAt he.1).of_le s.wallD.one_le) cdAt_const he.2
      (.of_forall eq), Matrix.smul_mulVec] at ht
    exact neg_of_mul_neg_right ht s.lower.pos.le

variable [World.SignAPI]

lemma boundary : closure s.X.U \ s.X.U = s.H.complete :=
  (s.ok.cyl_shape.complete.trans s.ok.sign.hz_eq).symm

lemma disjoint : Disjoint s.H.complete s.X.U := by
  rw [← s.boundary]
  exact disjoint_sdiff_left

lemma complete_sub : s.H.complete ⊆ closure s.X.U := by
  rw [← s.boundary]
  exact sdiff_subset

lemma isClosed : IsClosed s.H.complete := by
  have sub : s.H.image ⊆ closure s.X.U :=
    fun _ hx => s.complete_sub (s.cylinder_phys.subset hx).1
  rw [← s.closure_eq,
    inter_eq_self_of_subset_right ((closure_minimal sub isClosed_closure).trans s.closed)]
  exact isClosed_closure

lemma closed_bad : IsClosed (s.H.complete \ s.regular) := by
  have emb : IsClosedEmbedding (Cylinder.domain.domRestrict s.H.e) :=
    ⟨s.cylinder.embedding, by rw [range_domRestrict]; exact s.isClosed⟩
  have eq : s.H.complete \ s.regular =
      Cylinder.domain.domRestrict s.H.e '' {p | p.val.2 = s.H.star} := by
    ext x
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, h⟩
      exact ⟨⟨p, hp⟩, by_contra fun hn => h ⟨_, ⟨hp, hn⟩, rfl⟩, rfl⟩
    · rintro ⟨⟨p, hp⟩, eq, rfl⟩
      refine ⟨⟨_, hp, rfl⟩, ?_⟩
      rintro ⟨q, ⟨hq, h⟩, he⟩
      obtain rfl := s.inj hq hp he
      exact h eq
  rw [eq]
  exact emb.isClosedMap _ (isClosed_eq continuous_subtype_val.snd continuous_const)

/-- A smooth smaller extension. Remove the exceptional generator,
then take a connected component. It retains all the required generators,
since they are in the closure of the pre-region. -/
lemma region [PathTheory] [LimitAPI] [Wall.CausalAPI] :
    ∃ S, s.X.W.Good ∞ S ∧ IsConnected S ∧ s.X.U ⊆ S ∧ S ⊆ s.w.D ∧
      S ∩ s.H.complete = s.regular := by
  obtain ⟨U, h, sub, pre, reg⟩ := s.ok.smooth_part
  let V := U \ (s.H.complete \ s.regular)
  have good : s.X.W.Good ∞ V :=
    h.mono ((RelOpen.refl U).inter_open s.closed_bad.isOpen_compl)
  have cin := s.whole.connected
  obtain ⟨x, hx⟩ := cin.nonempty
  have preV : s.X.U ⊆ V :=
    fun _ hy => ⟨pre hy, fun hn => disjoint_left.mp s.disjoint hn.1 hy⟩
  have comp := good.component x
  refine ⟨_, good.mono comp, ⟨⟨_, mem_connectedComponentIn (preV hx)⟩,
    isPreconnected_connectedComponentIn⟩, cin.isPreconnected.subset_connectedComponentIn hx preV,
    fun _ hy => sub (comp.subset hy).1, ?_⟩
  refine Subset.antisymm (fun y hy => by_contra fun hn =>
    (comp.subset hy.1).2 ⟨hy.2, hn⟩) (fun y hy => ?_)
  have he : y ∈ s.H.complete := image_mono (fun _ h => h.1) hy
  have hyV : y ∈ V := by
    refine ⟨?_, fun hn => hn.2 hy⟩
    obtain ⟨p, ⟨hp, h⟩, rfl⟩ := hy
    exact reg p hp h
  have cn : IsConnected (V ∩ closure s.X.U) :=
    cin.subset_closure (subset_inter preV subset_closure) inter_subset_right
  exact ⟨cn.isPreconnected.subset_connectedComponentIn ⟨preV hx, subset_closure hx⟩
    inter_subset_left ⟨hyV, s.complete_sub he⟩, he⟩

end

/-! ## Rays from tip back through the start slice -/

lemma approach_iff {p : ℝ → s.w.N} {l : Filter ℝ} :
    Tendsto p l (Tip.approach s.w.ic) ↔ s.w.Tip p l := by
  refine ⟨fun h => ⟨h.eventually ?_, Tendsto.comp ?_ h⟩, Tip.approach_of_tip s.ok.toFrame⟩
  · exact eventually_map.mpr ((eventually_mem_set.mpr Tip.iCoords_endI).mono
      (fun _ hx => s.ok.ibox.mapsTo_symm hx))
  · rw [Tip.approach, tendsto_map'_iff]
    exact (tendsto_comap.mono_left (show Tip.endI ≤ _ from inf_le_left)).congr'
      ((eventually_mem_set.mpr Tip.iCoords_endI).mono fun x hx =>
        congrArg (fun x => x 0) (s.ok.ibox.right_inv hx).symm)

variable [World.SignAPI]

lemma regPhys : s.X.g.Regular 2 s.X.phys := s.wallU.phys.of_le s.wallU.low

lemma inner_phys : s.w.I ⊆ s.X.phys :=
  (subset_inter s.candidate.i_subset s.ok.i_subset).trans s.phys.symm.subset

lemma XW : s.X.U ⊆ s.w.W := s.subset.trans s.ok.DW

variable [GeoAPI] [PathTheory] [LimitAPI]

/-- A maximal causal geodesic heading for the tip necessarily came
through the seed disk in the central slice. Otherwise to the past it is
trapped in a compact time interval in chamber I. -/
lemma starts (p : Tangent s.X.M) (hp : p.base ∈ s.X.phys) (hv : p.vec ≠ 0)
    (hc : s.X.g.IsCausal p)
    (ht : Tendsto (s.X.g.pos s.X.phys p) (upperEnd (s.X.g.life s.X.phys p))
      (Tip.approach s.w.ic)) :
    ∃ t, s.X.g.Lives s.X.phys p t ∧ s.X.g.pos s.X.phys p t ∈ s.ν '' World.disk := by
  let x := s.X.g.pos s.X.phys p
  let I := s.X.g.life s.X.phys p
  have ord := s.X.g.life_ordConnected s.X.phys p
  have path : s.X.h.CausalOn x I := by
    rw [← Runaway.View.same.causalOn]
    exact CausalOn.of_hasVelWithinAt fun _ ht => ⟨_, (s.regPhys.geoOn_flow p).hasVelWithinAt ht,
      Lives.isCausal ht s.regPhys hc⟩
  have maps : MapsTo x I s.w.W := mapsTo_pos.mono_right (interior_subset.trans s.XW)
  have ne : I.Nonempty := ⟨_, s.regPhys.lives_zero hp⟩
  have := upperEnd_neBot ne
  have := lowerEnd_neBot ne
  obtain ⟨b, hb, hx⟩ := ((upperEnd_mem I).and (s.approach_iff.mp ht).1).exists
  have causal {t} (ht : t ∈ I) (le : t ≤ b) : s.w.h.Causal s.w.W (x t) (x b) :=
    path.causal_of_le maps le (ord.out ht hb)
  obtain ⟨a, ha, le, h⟩ : ∃ a ∈ I, a ≤ b ∧ s.w.start (x a) ≤ 0 := by
    by_contra! h
    suffices ∃ y ∈ s.w.I, Tendsto x (lowerEnd I) (𝓝 y) by
      obtain ⟨_, hy, lim⟩ := this
      exact s.regPhys.no_endpoint hp hv (.inr rfl) (s.inner_phys hy) lim
    have lim := s.ok.strong.tendsto_lower path ord maps
      (s.ok.ibox.isCompact (K := Icc 0 (s.w.τ (x b))) isCompact_Icc)
      (fun _ hy => s.ok.i_W hy.1)
    refine Exists.imp (fun _ hy => ⟨hy.1.1, hy.2⟩) (lim (Eventually.frequently ?_))
    filter_upwards [lowerEnd_mem I, lowerEnd_ge hb] with t ht le
    have hy := s.ok.past_I (causal ht le) hx (h t ht le).le
    exact ⟨hy, s.ok.τ_nonneg hy,
      (s.ok.convex_I.causal (causal ht le) hy hx).temporal_le s.ok.temporal_τ⟩
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc le
    ((s.ok.start_cut.continuousOn.comp path.continuousOn maps).mono (ord.out ha hb))
    ⟨h, s.ok.start_of_I hx⟩
  have ht' := ord.out ha hb ht
  have hi := s.ok.past_I (causal ht' ht.2) hx he.ge
  have hz := (s.ok.ibox.mapsTo hi).2
  refine ⟨_, ht', _, hz, (s.lower_emb.chart _ hz).trans ?_⟩
  rw [← (s.ok.start_i hi).mp he, tx_sp, s.ok.ibox.left_inv hi]

end Stage

section Origins

private theorem shift [GeoAPI] {X : Universe} (g : X.g.Regular 2 X.phys)
    {p : Tangent X.M} {t : ℝ} (ht : X.g.Lives X.phys p t) {y : X.M}
    (lim : let q := X.g.flow X.phys p t
           Tendsto (X.g.pos X.phys q) (lowerEnd (X.g.life X.phys q)) (𝓝 y)) :
    Tendsto (X.g.pos X.phys p) (lowerEnd (X.g.life X.phys p)) (𝓝 y) := by
  dsimp only at lim
  have e : X.g.life X.phys (X.g.flow X.phys p t) =
      (fun s => s - t) '' X.g.life X.phys p := by
    refine Subset.antisymm (fun s hs => ⟨_, ht.add g hs, by dsimp; abel⟩) ?_
    rintro _ ⟨s, hs, rfl⟩
    exact ht.sub g hs
  rw [e, lowerEnd_image (fun _ _ _ _ h => sub_le_sub_right h _), tendsto_map'_iff] at lim
  exact lim.congr' ((lowerEnd_mem _).mono fun _ hs =>
    congrArg Tangent.base (ht.flow_sub g hs))

open scoped Matrix in
private lemma transferOrigin [GeoAPI] {L X : Universe} {f : L.M → X.M}
    (h : L.W.Good ∞ L.U) (g : X.W.Good ∞ X.U)
    (e : L.W.Emb X.W ∞ L.U X.U f) (onto : f '' L.U = X.U)
    {μ : V 3 → L.M} {window : Set cyl} (inc : Incoming L μ window)
    {z} (hz : z ∈ World.disk) (hz' : μ z ∈ L.U)
    {p : Tangent X.M} (hp : p.base ∈ X.phys) (he : p.base = f (μ z)) (hv : p.vec ≠ 0)
    (hc : X.g.IsCausal p) (hn : X.g.normSq p = 0) :
    ∃ x ∈ X.face, X.mark x ∈ window ∧
      Tendsto (X.g.pos X.phys p) (lowerEnd (X.g.life X.phys p)) (𝓝 x) := by
  let : Nonempty L.M := ⟨μ z⟩
  obtain ⟨ϕ, rfl, src, -, -, inv⟩ := e.exists_oph h.toBasic g.toBasic
  rw [onto] at inv
  have iso := e.phys.of_le (by decide : (1 : ℕ∞ω) ≤ ∞)
  have iso' := inv.phys.of_le (by decide : (1 : ℕ∞ω) ≤ ∞)
  let q := tangentMap X.M L.M ϕ.symm p
  have tgt := he.symm ▸ ϕ.map_source (src hz')
  have eq : tangentMap L.M X.M ϕ q = p := by
    refine Tangent.ext (ϕ.right_inv tgt) ?_
    have germ : ϕ ∘ ϕ.symm =ᶠ[𝓝 p.base] id :=
      (ϕ.open_target.eventually_mem tgt).mono fun _ => ϕ.right_inv
    dsimp only [q]
    rw [tangentMap_vec, tangentMap_vec, tangentMap_base, Matrix.mulVec_mulVec,
      ← jac_comp _ (iso.cdAt_one (iso'.mapsTo hp)) (iso'.cdAt_one hp),
      jac_congr germ, jac_id, Matrix.one_mulVec]
  have he' : q.base = μ z :=
    (congrArg ϕ.symm he).trans (ϕ.left_inv (src hz'))
  have hv' : q.vec ≠ 0 := by
    intro H
    apply hv
    rw [← eq, tangentMap_vec, H, Matrix.mulVec_zero]
  obtain ⟨y, hy, wm, lim⟩ := inc _ hz q he' hv' ((iso'.causal_iff hp).mpr hc)
    ((iso'.bil hp ..).trans hn)
  have a := h.phys.of_le h.low
  have b := g.phys.of_le g.low
  have life : X.g.life X.phys p = L.g.life L.phys q :=
    Subset.antisymm (fun _ => iso'.lives b a)
      (fun _ ht => eq ▸ iso.lives a b ht)
  have mk : X.mark (ϕ y) = L.mark y := e.mark hy
  refine ⟨_, e.face hy, mk.symm ▸ wm, ?_⟩
  rw [life]
  refine (((ϕ.continuousAt (src hy.1)).tendsto).comp lim).congr' ?_
  filter_upwards [lowerEnd_mem _] with t ht
  exact (iso.map_pos a b ht).trans (congrArg (X.g.pos X.phys · t) eq)

/-- For null geodesics coming through this disk the incoming hypothesis
gives the past endpoint. We can simply transport by the global identification. -/
lemma Stage.back
    [World.SignAPI] [Wall.FullAPI] [Wall.CausalAPI]
    [SurfaceAPI] [PathTheory] [LimitAPI] [GeoAPI] [WallGeoAPI]
    (s : Stage) {r : Runaway s.X} (v : r.View s.k)
    (tip : r.tip = Tip.approach s.w.ic) {window}
    (inc : Incoming s.L s.μ window) : r.Back window := by
  intro p hp hv hc hn ht
  rw [tip] at ht
  obtain ⟨t, ht, z, hz, he⟩ := s.starts p hp hv hc ht
  obtain ⟨g, e, onto, eq⟩ := s.identification v
  have hz' : z ∈ disk := interior_subset (mem_interior_disk.mpr
    ((World.mem_disk.mp hz).trans_lt (by unfold World.rim; norm_num)))
  obtain ⟨x, hx, wm, lim⟩ := transferOrigin s.lower.mg.toGood s.wallU e onto inc
    hz (s.lower.maps hz') ht.pos_mem
    (he.symm.trans (eq (s.μ_past ⟨_, hz', rfl⟩)).symm)
    (ht.flow_vec_ne_zero s.regPhys hv)
    (ht.isCausal s.regPhys hc) ((ht.normSq_flow s.regPhys).trans hn)
  exact ⟨x, hx, wm, shift s.regPhys ht lim⟩

end Origins
/-! ## Chamber transfer -/

namespace Stage

variable (s : Stage)

lemma factor : 0 < s.ℓ ^ 2 := pow_pos s.lower.pos _

abbrev tip := Tip.approach s.w.ic

lemma tip_iff {p : ℝ → s.w.N} {l : Filter ℝ} (h : Tendsto p l s.tip) :
    Emitter.Tip s.c.profile s.w.ic p l := by
  have ht := s.approach_iff.mp h
  exact ⟨ht.1.mono fun _ hx => ⟨s.ok.ibox.source hx, (s.ok.ibox.mapsTo hx).2⟩, ht.2⟩

variable [World.SignAPI]

lemma subP : s.X.phys ⊆ s.w.P :=
  s.phys.subset.trans inter_subset_right

lemma gReg : s.w.g.Regular 2 s.X.phys :=
  s.ok.regular.mono isOpen_interior s.subP

lemma obstruction : Tip.Escapes s.X.g s.X.phys s.tip := by
  rw [s.scale]
  exact Tip.Escapes.scale (s.bloom.tip.escapes s.ok.toFrame s.ok.i_match isOpen_interior s.inner_phys) s.factor

lemma realizes : Emitter.Realizes s.c.profile s.w.ic s.w.g s.X.phys s.c.gi := by
  have co {t : ℝ} (ht : 0 ≤ t) {x} (hx : x ∈ s.c.profile.D) :
      tx t x ∈ World.iCoords := ⟨by simpa using ht, by rw [sp_tx]; exact hx⟩
  exact ⟨s.gReg, s.ok.ibox.chart.of_le (by decide),
    (eventually_ge_atTop 0).mono fun _ ht _ hx =>
      ⟨s.ok.ibox.target (co ht hx), s.inner_phys (s.ok.ibox.mapsTo_symm (co ht hx)),
        s.ok.i_match _ (co ht hx)⟩,
    (eventually_ge_atTop 0).mono fun _ ht _ hx => s.bloom.tip.contracting.1 _ (co ht hx)⟩

lemma facts [Emitter.API] : Emitter.Facts s.c.profile s.w.ic s.w.g s.X.phys true :=
  s.bloom.engine.facts s.realizes

variable [GeoAPI]

/-- Observer hypotheses for curves escaping to the tip. In particular unit
timelike geodesics ending there hit a fixed six-null set in phase.
Here we have to renormalize unit speeds to core units. -/
lemma guard [Emitter.API] [World.CylinderAPI]
    (r : Runaway s.X) (tip : r.tip = s.tip) (H : r.H = s.H) : r.Guard := by
  constructor
  · intro p hp
    rw [tip, s.scale, Rescale.pos s.factor.ne', Rescale.life s.factor.ne']
    intro ht lim
    have ne : p.vec ≠ 0 := by
      have n := (s.gReg.good _ hp).neg (show s.w.g.Time p from ht)
      rintro h
      simp [h, bil] at n
    exact s.facts.finite _ _ (s.gReg.isOpen_life p) (life_ordConnected ..)
      (s.gReg.geoOn_flow p)
      (fun _ hl => Lives.isCausal hl s.gReg ((s.gReg.good _ hp).causal_of_time ht))
      (fun _ hl => Lives.flow_vec_ne_zero hl s.gReg ne)
      (s.tip_iff lim)
  · intro reg
    rw [tip, s.scale, Rescale.pos s.factor.ne', Rescale.life s.factor.ne',
      Rescale.lives s.factor.ne', Rescale.flow s.factor.ne']
    obtain ⟨S, hn, h⟩ := s.facts.avoid reg
    refine ⟨(s.ℓ⁻¹ • ·) '' S, hn.image (k := 1)
      (fun p _ => (cdAt_const.tangentSMul (reg.cdAt.id_TM reg)).cdWithinAt) one_ne_zero, ?_⟩
    intro p hp hu lim
    let q := s.ℓ • p
    have lives (t : ℝ) : s.w.g.Lives s.X.phys q t ↔ s.w.g.Lives s.X.phys p (s.ℓ*t) :=
      s.gReg.lives_smul
    have life : s.w.g.life s.X.phys p = (s.ℓ * ·) '' s.w.g.life s.X.phys q := by
      refine Subset.antisymm (fun t ht => ?_) ?_
      · have e := mul_div_cancel₀ t s.lower.pos.ne'
        exact ⟨_, (lives _).mpr (by rw [e]; exact ht), e⟩
      · rintro _ ⟨t, ht, rfl⟩
        exact (lives _).mp ht
    rw [life, upperEnd_image (fun _ _ _ _ h => mul_le_mul_of_nonneg_left h s.lower.pos.le),
      tendsto_map'_iff] at lim
    have tend : Tendsto (s.w.g.pos s.X.phys q) _ _ := lim.congr' ((upperEnd_mem _).mono
      fun t ht => congrArg Tangent.base (((lives t).mp ht).flow_smul s.gReg).symm)
    have unit : s.w.g.UnitTime q := by
      refine ⟨(s.gReg.good _ hp).time_smul s.lower.pos hu.1, ?_⟩
      rw [← hu.2, Rescale.normSq_eq]
      rw [show q = s.ℓ • p from rfl, normSq, Tangent.smul_base, Tangent.smul_vec, bil_smul_left,
        bil_smul_right, sq, mul_assoc]
    have freq := h _ _ ⟨_, s.gReg.lives_zero (p := q) hp⟩ (s.gReg.isOpen_life q)
      (life_ordConnected ..) (s.gReg.geoOn_flow q)
      (fun _ hl => Lives.unitTime hl s.gReg unit) (s.tip_iff tend)
    obtain ⟨t, hf, hq⟩ := (freq.and_eventually (upperEnd_mem _)).exists
    have ht := (lives t).mp hq
    refine ⟨_, ht, _, hf, ?_⟩
    dsimp only [q]
    rw [ht.flow_smul s.gReg, inv_smul_smul₀ s.lower.pos.ne']
  · rw [H, show s.H.image = s.M.w.P ∩ s.M.w.hzA s.c.h s.M.s from s.ok.cyl_shape.image]
    exact s.ok.cyl_shape.almost

variable [WallGeoAPI] [PathTheory] [LimitAPI]

/-- Exit dichotomy for the Jacobi analysis. A finite end has to be tip or
an ordinary endpoint in the compactification; in the second case it has
to be physical and there is continuation in the extension. -/
lemma exitAJ : s.w.ExitAJ s.X.phys := by
  intro p L h
  have path : s.w.h.CausalOn (s.w.g.pos s.X.phys p) (Ico 0 L) := by
    rw [← s.ok.same.causalOn]
    exact (CausalOn.of_hasVelWithinAt fun _ ht => ⟨_, (s.gReg.geoOn_flow p).hasVelWithinAt ht,
      Lives.isCausal ht s.gReg h.causal⟩).mono fun _ => h.lives _
  have maps : MapsTo (s.w.g.pos s.X.phys p) (Ico 0 L) s.X.U :=
    fun _ ht => interior_subset (h.lives _ ht).pos_mem
  have out := s.candidate.exit_of_frame s.ok.toFrame ordConnected_Ico (nonempty_Ico.mpr h.pos)
    path maps
  rw [upperEnd_Ico h.pos] at out
  refine out.imp_left ?_
  rintro ⟨x, hx, lim⟩
  have sq : s.X.g.normSq p ≤ 0 := by
    rw [s.scale, Rescale.normSq_eq, h.null, mul_zero]
  have lives : Ico 0 L ⊆ s.X.g.life (interior s.w.D) p := by
    rw [s.scale, Rescale.life s.factor.ne', ← s.ok.phys]
    exact fun _ ht => (h.lives _ ht).mono s.subP
  have endlim : Tendsto (s.X.g.pos (interior s.w.D) p) (𝓝[<] L) (𝓝 x) := by
    rw [s.scale, Rescale.pos s.factor.ne', ← s.ok.phys]
    exact lim.congr' ((eventually_mem_set.mpr (Ico_mem_nhdsLT h.pos)).mono fun _ ht =>
      ((h.lives _ ht).pos_mono s.ok.regular s.subP).symm)
  have through := (s.wallD.lives_of_end h.ne sq h.pos lives hx endlim).1
  rwa [show s.X.W.g = _ from s.scale, Rescale.lives s.factor.ne', ← s.ok.phys] at through

end Stage

/-! ## The tip is the end of the horizon -/

namespace Stage

variable (s : Stage)

lemma deep (t : ℝ) : ∀ᶠ x in s.tip, x ∈ s.w.I ∧ t ≤ s.w.τ x := by
  refine eventually_map.mpr ?_
  have ht : ∀ᶠ p in Tip.endI, t ≤ p 0 :=
    mem_inf_of_left (preimage_mem_comap (eventually_ge_atTop t))
  filter_upwards [ht, Tip.iCoords_endI] with p ht hp
  exact ⟨s.ok.ibox.mapsTo_symm hp,
    ht.trans_eq (congrArg (fun x => x 0) (s.ok.ibox.right_inv hp)).symm⟩

lemma negative {t : ℝ} (ht : t < 0) (θ) :
    s.H.e (t, θ) ∈ s.w.E ∧ s.w.t (s.H.e (t, θ)) = t := by
  have unit := rad_eq_one.mpr θ.property
  have mem := s.ok.basic.cyl_mem ht.le unit
  have h := (s.ok.e_full mem (s.ok.basic.gap_cyl ht.le unit).le).1
  rw [show s.H.e (t, θ) = _ from s.w.cylinder_e_neg s.c.h s.M.s ht]
  exact ⟨s.ok.ebox.mapsTo_symm h, congrArg (fun x => x 0) (s.ok.ebox.right_inv h)⟩

lemma bound {K : Set s.w.N} (hk : IsCompact K) :
    ∃ a, ∀ x ∈ K, x ∈ s.w.I → s.w.τ x < a := by
  obtain ⟨a, ha⟩ := (hk.inter_right s.ok.ibox.closed).bddAbove_image
    (((continuous_apply 0).comp_continuousOn s.ok.ibox.continuousOn).mono inter_subset_right)
  exact ⟨a+1, fun _ hx hi => (ha ⟨_, ⟨hx, hi⟩, rfl⟩).trans_lt (lt_add_one _)⟩

lemma escape {K : Set s.w.N} (hk : IsCompact K) : Kᶜ ∈ s.tip := by
  obtain ⟨a, ha⟩ := s.bound hk
  exact (s.deep a).mono fun _ hi hk => (ha _ hk hi.1).not_ge hi.2

lemma closure_pre [World.SignAPI] [World.CylinderAPI] :
    closure s.X.U = s.X.U ∪ s.H.complete :=
  s.ok.sign.closure_pre.trans (congrArg _ s.ok.cyl_shape.complete.symm)

/-- Use the chamber signal from sufficiently deep in I to a sufficiently
far point on the horizon in E. Such a signal automatically avoids the compact
set: any intervening point is deep in I or far in E by time monotonicity. -/
lemma join [World.SignAPI] [World.CylinderAPI] [PathTheory]
    [World.Signals] {K : Set s.w.N} (hk : IsCompact K) :
    ∀ᶠ t in atBot, ∀ θ, ∀ᶠ x in s.tip,
      s.X.h.Chron ((s.X.U ∪ s.H.complete) \ K) x (s.H.e (t, θ)) := by
  obtain ⟨a, ha⟩ := s.bound hk
  obtain ⟨b, hb⟩ := (hk.inter_right s.ok.ebox.closed).bddBelow_image
    (((continuous_apply 0).comp_continuousOn s.ok.ebox.continuousOn).mono inter_subset_right)
  filter_upwards [eventually_lt_atBot (0 : ℝ), eventually_lt_atBot b] with t ht tb θ
  have out : s.H.e (t, θ) ∈ s.H.image := ⟨_, ht.trans zero_lt_one, rfl⟩
  have closure_y := s.complete_sub (s.cylinder_phys.subset out).1
  obtain ⟨u, hu⟩ := World.Signals.lateChron s.ok.toShapeA s.bloom.chatter _ (s.ok.cyl_shape.image.subset out)
  filter_upwards [s.deep a, s.deep u] with x hx hx'
  have chron : s.w.h.Chron s.w.W x (s.H.e (t, θ)) := by
    rw [← s.ok.same.chron]
    exact (hu x hx'.1 hx'.2).mono (s.ok.PD.trans s.ok.DW)
  obtain ⟨p, hp, m, h0, h1⟩ := chron
  refine ⟨p, hp, fun l hl => ?_, h0, h1⟩
  have hc := hp.causalOn fun _ ht => s.ok.good_W.good _ (m ht)
  have c := hc.causal_of_le m hl.1 (Icc_subset_Icc le_rfl hl.2)
  rw [h0] at c
  have d := hc.causal_of_le m hl.2 (Icc_subset_Icc hl.1 le_rfl)
  rw [h1] at d
  refine ⟨s.closure_pre.subset (s.ok.sign.pastSet_closure d closure_y), fun hk => ?_⟩
  rcases le_total (s.w.ring (p l)) 0 with hi | he
  · have h := s.ok.future_I c hx.1 hi
    exact (ha _ hk h).not_ge (hx.2.trans ((s.ok.convex_I.causal c hx.1 h).temporal_le s.ok.temporal_τ))
  · obtain ⟨hy, t_eq⟩ := s.negative ht θ
    have h := s.ok.past_E d hy he
    have low : b ≤ s.w.t (p l) := hb ⟨_, ⟨hk, h⟩, rfl⟩
    exact tb.not_ge ((low.trans ((s.ok.convex_E.causal d h hy).temporal_le s.ok.temporal_t)).trans_eq t_eq)

variable [World.SignAPI] [PathTheory] [LimitAPI]

lemma future [Wall.CausalAPI] : s.X.phys ∩ s.X.future ∈ s.tip := by
  refine (s.deep 0).mono fun x hx => ⟨s.inner_phys hx.1, ?_⟩
  rcases s.whole.past_or_future (s.candidate.i_subset hx.1) with ⟨y, hy, hc⟩ | ⟨y, hy, hc⟩
  · obtain rfl := s.ok.start_cut.eq (hc.mono s.XW) (s.ok.start_of_I hx.1)
      (s.ok.range_past (s.μ_slice.subset hy)).2
    exact s.slice_future hy
  · obtain ⟨_, hz, h⟩ := s.slice_future hy
    exact ⟨_, hz, h.trans hc⟩

lemma exit {I : Set ℝ} {p : ℝ → s.w.N} (ord : I.OrdConnected) (ne : I.Nonempty)
    (hp : s.X.h.CausalOn p I) (m : MapsTo p I (closure s.X.U)) :
    (∃ x ∈ closure s.X.U, Tendsto p (upperEnd I) (𝓝 x)) ∨ Tendsto p (upperEnd I) s.tip := by
  refine (s.ok.exit ord ne hp (m.mono_right (s.closed.trans s.ok.DW))).imp ?_
    (Tip.approach_of_tip s.ok.toFrame)
  rintro ⟨_, -, lim⟩
  have := upperEnd_neBot ne
  exact ⟨_, isClosed_closure.mem_of_tendsto lim ((upperEnd_mem _).mono fun _ ht => m ht), lim⟩

lemma ray {p} (hp : s.X.h.Ray (closure s.X.U) p) : Tendsto p atTop s.tip := by
  have h := s.exit ordConnected_Ici nonempty_Ici hp.causalOn hp.mapsTo
  rw [upperEnd_Ici] at h
  exact h.resolve_left fun ⟨x, hx, lim⟩ => hp.future x hx lim

end Stage

/-! ## Result -/

private lemma access [PathTheory] [LimitAPI] [Wall.CausalAPI] {M : Mfd 4} {W : Wall M} {k U}
    (h : W.Local k U) (high : 30 ≤ k) : Runaway.Access W.h U := by
  refine ⟨h.goodOn, h.pushUp high, h.eventually_chron_left high,
    h.eventually_chron_right high, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨_, -, rfl, hc⟩ := h.exists_line high hx
    exact ⟨_, hc zero_lt_one⟩
  · intro x hx
    obtain ⟨_, hp, rfl, -⟩ := h.exists_line high hx
    exact ⟨_, hp.ray, rfl⟩
  · intro x hx
    obtain ⟨_, hp, rfl, -⟩ := h.exists_line high hx
    exact ⟨_, hp.reverse.ray, congrArg _ (neg_zero)⟩

namespace Stage

variable (s : Stage)

/-- Template specifying all fields except the smooth region and emitter pair. -/
def model (S : Set s.w.N) (a : Bool → ℝ) (γ : Bool → ℝ → Tangent s.w.N) :
    Runaway s.X := ⟨s.d, s.H, s.w.D, S, a, γ, s.tip⟩

variable [PathTheory] [LimitAPI] [World.SignAPI] [World.CylinderAPI] [Wall.CausalAPI]

variable [World.Signals]

lemma tipEnd {S a γ} : (s.model S a γ).TipEnd where
  chamber := by
    refine ⟨s.w.ic, s.ok.ibox.chart, s.ok.ibox.target,
      s.ok.ibox.mapsTo_symm.mono_right s.inner_phys, ?_, rfl⟩
    rw [s.scale, Lor.inChart_scale]
    exact (s.bloom.tip.contracting_inChart s.ok.i_match).scale s.factor
  future := s.future
  escape _ hk _ := s.escape hk
  exit ord ne hp m := by
    have h := s.exit ord ne hp (m.mono_right subset_closure)
    rwa [s.closure_pre] at h
  obstruction := s.obstruction
  reaches _ hk _ := s.join hk

variable [GeoAPI]

/-- Having emitter candidates from the contracting chamber, take our region,
horizon and actual emitters (rescale timelike to proper time). -/
theorem realize {a : Bool → ℝ} {γ : Bool → ℝ → Tangent s.w.N}
    (chip : ∀ i, s.w.Chip s.c.profile s.X.phys true i (a i) (γ i)) :
    ∃ S a', a' false = a false ∧ (s.model S a' (Obs.pair γ s.ℓ⁻¹)).View s.k := by
  obtain ⟨S, wallS, connS, us, sd, retains⟩ := s.region
  let c (i : Bool) : ℝ := if i then s.ℓ⁻¹ else 1
  have pos (i) : 0 < c i := by
    cases i
    · exact zero_lt_one
    · exact inv_pos.mpr s.lower.pos
  let γ' (i) (t) := c i • γ i (c i*t)
  let a' (i) := (c i)⁻¹ * a i
  have pair : γ' = Obs.pair γ s.ℓ⁻¹ := by
    funext i t
    cases i
    · simp [γ', c, Obs.pair]
    · rfl
  refine ⟨S, a', by simp [a', c], ?_⟩
  rw [← pair]
  refine {
    high := s.high
    wallU := s.wallU
    wallS := wallS
    wallD := s.wallD
    connS := connS
    connD := s.connD
    us := us
    sd := sd
    closed := s.closed
    boundary := s.boundary
    retains := retains
    past := s.pastSet
    strong := s.ok.strong.mono s.ok.DW
    pre := access s.wallU.toLocal (by decide)
    small := access wallS.toLocal (by decide)
    full := access s.wallD.toLocal s.high'
    cylinder := s.cylinder
    cylinder_end := s.cylinder_end
    cylinder_phys := s.cylinder_phys
    cd := s.cd
    smooth := s.smooth
    cut := s.cut_subset
    panels := ?_
    tipEnd := s.tipEnd
    escape := s.ray
    emit := ?_
    approach i := (Tip.approach_of_tip s.ok.toFrame (chip i).tip).comp (Rescale.tendsto (pos i)) }
  · rw [s.scale, s.phys]
    exact Rescale.panels s.factor s.ok.cyl_shape.panels
  · intro i
    rw [s.scale]
    refine Rescale.emitter (chip i).emitter s.factor (pos i) ?_
    rintro rfl
    simp [c, s.lower.pos.ne']

end Stage

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.End
