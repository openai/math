module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGlueSeamModels
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoGlueLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoSTIso
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts

/-!
# Construction of glued spacetimes

We give assembly lemmas and use them for both open and closed gluing.

First choose a Hausdorff topological space in which all our points will
live. The common assembly step uses **tiles** covering the points, each
mapping a relatively open set of points homeomorphically to an open part
of a tile spacetime. If transitions are sufficiently regular oriented
isometries, we give the space a spacetime structure. For the tangent
frame, select a reference tile at each point.

Each tile will then be locally isometric to the assembly, in the strong
sense of `Pattern.piece`.

Also some shared topology tools: both gluings use ambient spaces with
the final topology; and we transfer second-countability via a Lindelöf
argument.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Build

open Set Filter StableAttractors.ST
open scoped Topology

set_option autoImplicit false

/-! ## Assembly -/

variable {P : Type} [TopologicalSpace P]

/-- Spacetime with a local identification of points. -/
structure Tile (s : Set P) (k : ℕ∞) extends ST where
  reg : toST.Regular k
  dom : Set P
  box : Set Pt
  f : P → Pt
  i : Pt → P
  od : RelOpen s dom
  ob : RelOpen pts box
  homeo : HomeoOn dom box f i

/-- Compatible tiling of our space; allows any collection of tiles. -/
structure Pattern (s : Set P) (k : ℕ∞) where
  pos : 1 ≤ k
  tiles : Set (Tile s k)
  cover : ∀ p ∈ s, ∃ S ∈ tiles, p ∈ S.dom
  compat : ∀ ⦃S⦄, S ∈ tiles → ∀ ⦃T⦄, T ∈ tiles → ∀ ⦃p⦄, p ∈ S.dom → p ∈ T.dom →
    ∃ h, S.PieceAt T.toST k h (S.f p) ∧ h ∘ S.f =ᶠ[𝓝[s] p] T.f

section

variable {k : ℕ∞} {s : Set P} {p : P}

namespace Tile

variable (S : Tile s k)

theorem mem (hp : p ∈ S.dom) : S.f p ∈ S.pts := S.ob.1 (S.homeo.maps hp)

theorem nhds (hp : p ∈ S.dom) : map S.f (𝓝[s] p) = 𝓝[S.pts] (S.f p) := by
  rw [← S.od.nhdsWithin_eq hp, S.homeo.map_nhdsWithin hp,
    S.ob.nhdsWithin_eq (S.homeo.maps hp)]

theorem left (hp : p ∈ S.dom) : S.i ∘ S.f =ᶠ[𝓝[s] p] id :=
  mem_of_superset (S.od.2 p hp) S.homeo.left

def tr (T : Tile s k) : S.Pt → T.Pt := T.f ∘ S.i

theorem tr_f (T : Tile s k) (hp : p ∈ S.dom) : S.tr T ∘ S.f =ᶠ[𝓝[s] p] T.f :=
  (S.left hp).mono fun _ => congrArg T.f

end Tile

namespace Pattern

open Classical

variable (B : Pattern s k) {S T : Tile s k}

/-- At each point, identify the tangent space using a chosen tile. -/
def ref (p : P) (hp : p ∈ s) := (B.cover p hp).choose

theorem ref_mem (hp : p ∈ s) : B.ref p hp ∈ B.tiles := (B.cover p hp).choose_spec.1

theorem mem_ref (hp : p ∈ s) : p ∈ (B.ref p hp).dom := (B.cover p hp).choose_spec.2

theorem tr_piece (hs : S ∈ B.tiles) (ht : T ∈ B.tiles)
    (hps : p ∈ S.dom) (hpt : p ∈ T.dom) :
    S.PieceAt T.toST k (S.tr T) (S.f p) := by
  obtain ⟨h, hh, he⟩ := B.compat hs ht hps hpt
  apply hh.congr S.reg (S.mem hps)
  rw [← S.nhds hps]
  exact (S.tr_f T hps).trans he.symm

/-- Jacobian from reference frame into tile. -/
def jac (S : Tile s k) (p : P) : Mat 4 :=
  if hp : p ∈ s then
    let R := B.ref p hp
    R.diff S.toAtlas (R.tr S) (R.f p)
  else 0

theorem jac_det (hs : S ∈ B.tiles) (hps : p ∈ S.dom) : (B.jac S p).det ≠ 0 := by
  have hp := S.od.1 hps
  rw [jac, dite_eq_left hp]
  exact (B.tr_piece (B.ref_mem hp) hs (B.mem_ref hp) hps).det (B.ref p hp).reg
    ((B.ref p hp).mem (B.mem_ref hp))

theorem jac_tr (hs : S ∈ B.tiles) (ht : T ∈ B.tiles)
    (hps : p ∈ S.dom) (hpt : p ∈ T.dom) :
    (S.diff T.toAtlas (S.tr T) (S.f p)).mm (B.jac S p) = B.jac T p := by
  have hp := S.od.1 hps
  let R := B.ref p hp
  have hpr : p ∈ R.dom := B.mem_ref hp
  have hl := (B.tr_piece (B.ref_mem hp) hs hpr hps).reg.of_le (one_le_step k)
  have hr := (B.tr_piece hs ht hps hpt).reg.of_le (one_le_step k)
  have e : S.f p = R.tr S (R.f p) := congrArg S.f (R.homeo.left hpr).symm
  rw [e] at hr ⊢
  rw [jac, jac, dite_eq_left hp, dite_eq_left hp,
    ← hr.diff_comp hl R.reg.good S.reg.good T.reg.good (R.mem hpr)]
  apply Atlas.diff_congr R.reg.good (R.mem hpr)
  rw [← R.nhds hpr]
  exact (((R.tr_f S hpr).fun_comp (S.tr T)).trans
    (S.tr_f T hps)).trans (R.tr_f T hpr).symm

/-- Lift charts (contained in the tile's box) from any tile. -/
def lift (S : Tile s k) (c : Chart 4 S.Pt) : Chart 4 P where
  dom := S.dom ∩ S.f ⁻¹' c.dom
  box := c.box
  coord := c.coord ∘ S.f
  pt := S.i ∘ c.pt
  jac p := (c.jac (S.f p)).mm (B.jac S p)

def Allowed (a : Chart 4 P) : Prop :=
  ∃ S ∈ B.tiles, ∃ c, S.IsChart (k+1) c ∧ c.dom ⊆ S.box ∧ B.lift S c = a

theorem valid {a} (ha : B.Allowed a) : a.Valid s := by
  obtain ⟨S, hs, c, hc, sub, rfl⟩ := ha
  refine ⟨(S.homeo.restrict_preimage sub).then_comp hc.toHomeoOn,
    S.od.trans (hc.isOpen.preimage (fun _ => S.mem) S.homeo.cont), hc.thick, ?_⟩
  intro p hp
  change ((c.jac (S.f p)).mm _).det ≠ 0
  rw [Mat.det_mm]
  exact mul_ne_zero (hc.det _ hp.2) (B.jac_det hs hp.1)

section

variable [T2Space P]

/-- The assembled spacetime: use all lifted charts. The cocycle
rule will give an atlas; then locally there is an open isometry into
any tile, which gives metric regularity. -/
abbrev world : ST where
  Pt := P
  pts := s
  charts := {c | B.Allowed c}
  g p := if hp : p ∈ s then (B.ref p hp).g ((B.ref p hp).f p) else 0
  τ p := if hp : p ∈ s then (B.ref p hp).τ ((B.ref p hp).f p) else 0

theorem good : B.world.Good (k+1) := by
  refine ⟨?_, fun _ => B.valid, ?_⟩
  · intro p hp
    obtain ⟨S, hs, hps⟩ := B.cover p hp
    obtain ⟨c, hc, hpc⟩ := S.reg.good.exists_chart (S.mem hps)
    exact ⟨_, ⟨S, hs, _, hc.restrict S.reg.good (S.ob.restrict hc.isOpen.1),
      inter_subset_right, rfl⟩, hps, hpc, S.homeo.maps hps⟩
  · rintro _ ⟨S, hs, c, hc, -, rfl⟩ _ ⟨T, ht, b, hb, -, rfl⟩ p hp hq
    have e : S.tr T (S.f p) = T.f p := congrArg T.f (S.homeo.left hp.1)
    have hpt : S.tr T (S.f p) ∈ b.dom := e.symm ▸ hq.2
    have r := (B.tr_piece hs ht hp.1 hq.1).reg
    rw [max_eq_right (one_le_step k)]
    refine ⟨r.in_chart S.reg.good T.reg.good hc hb hp.2 hpt,
      ((r.of_le (one_le_step k)).eJac_chart S.reg.good T.reg.good hc hb hp.2 hpt).trans ?_⟩
    change _ = ((b.jac (T.f p)).mm (B.jac T p)).mm ((c.jac (S.f p)).mm (B.jac S p)).inv
    rw [e, ← B.jac_tr hs ht hp.1 hq.1, Mat.inv_mm]
    simp only [← Mat.mm_assoc]
    rw [Mat.mm_assoc _ (B.jac S p), Mat.mm_inv (B.jac_det hs hp.1), Mat.mm_one]

theorem map (ht : T ∈ B.tiles) (hp : p ∈ T.dom) :
    B.world.MapAt T.toAtlas (k+1) T.f p := by
  refine ⟨mem_of_superset (T.od.2 p hp) (fun _ => T.mem),
    (T.homeo.cont p hp).mono_of_mem_nhdsWithin (T.od.2 p hp), ?_⟩
  rintro _ ⟨S, hs, c, hc, -, rfl⟩ hps b hb hpt
  exact (B.tr_piece hs ht hps.1 hp).reg.in_chart S.reg.good T.reg.good hc
    (T.reg.good.isChart hb) hps.2 (show T.f (S.i (S.f p)) ∈ b.dom by rwa [S.homeo.left hps.1])

theorem diff (ht : T ∈ B.tiles) (hp : p ∈ T.dom) :
    B.world.diff T.toAtlas T.f p = B.jac T p := by
  obtain ⟨a, ha, hpa⟩ := B.good.cover _ (T.od.1 hp)
  have ha' := B.good.isChart ha
  obtain ⟨S, hs, c, hc, -, rfl⟩ := ha
  obtain ⟨b, hb, hpb⟩ := T.reg.good.exists_chart (T.mem hp)
  have e : S.tr T (S.f p) = T.f p := congrArg T.f (S.homeo.left hpa.1)
  rw [((B.map ht hp).of_le (one_le_step k)).diff_chart B.good T.reg.good ha' hb hpa hpb,
    ← B.jac_tr hs ht hpa.1 hp,
    ((B.tr_piece hs ht hpa.1 hp).reg.of_le (one_le_step k)).diff_chart S.reg.good T.reg.good
      hc hb hpa.2 (e.symm ▸ hpb), e, Mat.mm_assoc _ (c.jac _)]
  rfl

/-- Local isometry from assembly into tile. -/
theorem piece (ht : T ∈ B.tiles) (hp : p ∈ T.dom) :
    B.world.OpenPieceAt T.toST k T.f p := by
  have both q (hq : q ∈ T.dom) :
      (T.g (T.f q)).pull (B.world.diff T.toAtlas T.f q) = B.world.g q ∧
      ∀ v, B.world.Future q v → T.Future (T.f q) ((B.world.diff T.toAtlas T.f q).mv v) := by
    have hm := T.od.1 hq
    let R := B.ref q hm
    have hqr : q ∈ R.dom := B.mem_ref hm
    have r := B.tr_piece (B.ref_mem hm) ht hqr hq
    have e : R.tr T (R.f q) = T.f q := congrArg T.f (R.homeo.left hqr)
    rw [B.diff ht hq, ← e, jac, dite_eq_left hm]
    simp only [ST.Future, dite_eq_left hm]
    exact ⟨r.eq (R.mem hqr), fun _ => (r.future_iff R.reg T.reg (R.mem hqr)).mpr⟩
  exact ⟨⟨⟨(B.map ht hp).of_le (add_le_add_left B.pos 1),
    mem_of_superset (T.od.2 p hp) (fun q hq => (both q hq).1),
    mem_of_superset (T.od.2 p hp) (fun q hq => (both q hq).2)⟩,
    B.map ht hp⟩, (T.nhds hp).ge⟩

theorem regular : B.world.Regular k := by
  apply regular_of_isoAt B.good
  · intro p hp
    simp only [dite_eq_left hp]
    exact (B.ref p hp).reg.oriented _ ((B.ref p hp).mem (B.mem_ref hp))
  · intro p hp
    obtain ⟨S, hs, hps⟩ := B.cover p hp
    exact ⟨_, _, S.reg, B.map hs hps, (B.piece hs hps).toIsoAt⟩

end

end Pattern

end

/-! ## Countability lemmas -/

section

variable {Q : Type} [TopologicalSpace Q]

public theorem sc_source {s : Set P} {t : Set Q} {f : P → Q} (hf : RelEmbedding s t f)
    (ht : SecondCountableTopology t) :
    SecondCountableTopology s := by
  let g : s → t := fun p => ⟨_, hf.maps p.2⟩
  have hi : Topology.IsInducing g := by
    rw [Topology.isInducing_iff_nhds]
    intro p
    refine le_antisymm ?_ ?_
    · exact (hf.cont.domRestrict.subtype_mk _).continuousAt.le_comap
    · refine tendsto_id'.mp (Topology.IsInducing.subtypeVal.tendsto_nhds_iff.mpr
        ((hf.inv_tendsto p.2 (Eventually.of_forall fun p : s => p.2) ?_).mono_right
          nhdsWithin_le_nhds))
      exact (continuous_subtype_val.tendsto (g p)).comp tendsto_comap
  exact hi.secondCountableTopology

theorem sc_iUnion {I : Type} [Countable I] {u : I → Set P} {s : Set P}
    (hu : ∀ i, RelOpen s (u i)) (h : ∀ i, SecondCountableTopology (u i)) :
    SecondCountableTopology ↥(⋃ i, u i) := by
  let v (i : I) : Set ↥(⋃ i, u i) := Subtype.val ⁻¹' u i
  have hv i : SecondCountableTopology (v i) :=
    ((Topology.IsInducing.subtypeVal.comp .subtypeVal).codRestrict
      (s := u i) (fun x : v i => x.property)).secondCountableTopology
  apply TopologicalSpace.secondCountableTopology_of_countable_cover (U := v)
  · intro i
    exact (relOpen_iff_subtype.mp ((hu i).mono (relOpen_iUnion hu).1 (subset_iUnion u i))).2
  · exact preimage_iUnion.symm.trans (Subtype.coe_preimage_self _)

public theorem lindelof {s : Set P} (hs : SecondCountableTopology s) : IsLindelof s :=
  isLindelof_iff_lindelofSpace.mpr inferInstance

variable {d : ℕ} {M : Atlas d} {k : ℕ∞}

/-- A Lindelöf subset of a manifold has a second-countable open neighborhood. -/
public theorem sc_nhds (hm : M.Good k) {s : Set M} (hs : s ⊆ M.pts) (hl : IsLindelof s) :
    ∃ u, RelOpen M.pts u ∧ s ⊆ u ∧ SecondCountableTopology u := by
  have hl' : IsLindelof (Subtype.val ⁻¹' s : Set M.pts) := by
    rwa [Topology.IsInducing.subtypeVal.isLindelof_iff, Subtype.image_preimage_coe,
      inter_eq_self_of_subset_right hs]
  obtain ⟨r, hr, sub⟩ := hl'.elim_countable_subcover _
    (fun c : M.charts => (relOpen_iff_subtype.mp (hm.valid c.2).isOpen).2) (by
      intro p _
      obtain ⟨c, hc, hpc⟩ := hm.cover _ p.2
      exact mem_iUnion.mpr ⟨⟨c, hc⟩, hpc⟩)
  have : Countable r := hr.to_subtype
  have h (i : r) := hm.valid i.1.2
  refine ⟨_, relOpen_iUnion (fun i => (h i).isOpen), ?_, sc_iUnion
    (fun i => (h i).isOpen) (fun i => sc_source (h i).relEmbedding inferInstance)⟩
  intro p hp
  obtain ⟨c, hc, hpc⟩ := mem_iUnion₂.mp (@sub ⟨p, hs hp⟩ hp)
  exact mem_iUnion.mpr ⟨⟨c, hc⟩, hpc⟩

public theorem sc_of_lindelof (hm : M.Good k) (hl : IsLindelof M.pts) :
    SecondCountableTopology M.pts := by
  obtain ⟨u, hu, hs, h⟩ := sc_nhds hm Set.Subset.rfl hl
  rwa [Subset.antisymm hs hu.1]

end

/-! ## Final topology -/

variable {Q : Type}

/-- Final topology from a single map defined on a subset. We will use
suprema of these. -/
abbrev along (s : Set P) (f : P → Q) : TopologicalSpace Q :=
  TopologicalSpace.coinduced (s.domRestrict f) inferInstance

variable {s : Set P} {f : P → Q}

theorem cont_along [τ : TopologicalSpace Q] (h : along s f ≤ τ) : ContinuousOn f s :=
  continuousOn_iff_continuous_domRestrict.mpr (continuous_iff_coinduced_le.mpr h)

/-- No constraints off our actual space of points. -/
theorem free_along {t u : Set Q} (hu : Disjoint t u ∨ t ⊆ u) (hf : MapsTo f s t) :
    IsOpen[along s f] u := by
  rw [isOpen_coinduced]
  rcases hu with hu | hu
  · have : (s.domRestrict f) ⁻¹' u = ∅ :=
      eq_empty_of_forall_notMem fun p => disjoint_left.mp hu (hf p.prop)
    exact this.symm ▸ isOpen_empty
  · have : (s.domRestrict f) ⁻¹' u = univ :=
      eq_univ_of_forall fun p => hu (hf p.prop)
    exact this.symm ▸ isOpen_univ

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Build
