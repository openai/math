module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.RealCharts
public import OAI.AlgebraicGeometry.ZilberPink.Pink.DomainAction

/-!
# Action on the domain component
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix QGrp Set Filter Topology

attribute [local instance 100] LieRing.ofAssociativeRing

lemma Datum.component_open (D : Datum) (x : D.X) : IsOpen (connectedComponent x) := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  rw [connectedComponent_eq hy]
  have t := D.orbit_open y
  have h := t.continuous.mapsTo_connectedComponent 1
  have a := t.map_nhds_eq 1
  rw [one_smul] at h a
  rw [← a]
  rw [mem_map]
  exact mem_of_superset (D.steam.open_comp.mem_nhds mem_connectedComponent) h

namespace PointedDomain

variable (m : PointedDomain)

lemma component_emb : IsOpenEmbedding (Subtype.val : m.dom → _) :=
  (m.D.component_open m.p).isOpenEmbedding_subtypeVal

lemma t2 : T2Space m.dom := by
  have := m.D.t2
  infer_instance

lemma second : SecondCountableTopology m.dom := by
  have := m.D.second
  infer_instance

lemma connected : ConnectedSpace m.dom := isConnected_iff_connectedSpace.mp isConnected_connectedComponent

lemma moves_iff (g : m.D.plus) (x : m.dom) :
    g.val ∈ m.moves ↔ g • x.val ∈ connectedComponent m.p := by
  constructor
  · intro h
    rw [← show _ = g • x.val from act_val h x]
    exact Subtype.property _
  · intro h
    refine ⟨g,fun y => ?_,rfl⟩
    have := m.D.continuous_act
    have c (k : m.D.plus) : Continuous (fun y : m.D.X => k • y) :=
      continuous_const.smul continuous_id
    have a := (c g).mapsTo_connectedComponent x.val
    have b := (c g⁻¹).mapsTo_connectedComponent (g • x.val)
    rw [inv_smul_smul, ← connectedComponent_eq h, ← connectedComponent_eq x.property] at b
    rw [← connectedComponent_eq h, ← connectedComponent_eq x.property] at a
    exact ⟨fun hy => (inv_smul_smul g y) ▸ (b hy), fun hy => a hy⟩

lemma continuous_act : ContinuousSMul m.moves m.dom := by
  have := m.D.continuous_act
  let f (g : m.moves) : m.D.plus := ⟨g.val,m.moves_le g.property⟩
  refine ⟨continuous_induced_rng.mpr ?_⟩
  have c : Continuous f := continuous_subtype_val.subtype_mk _
  exact ((c.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd)).congr
    (fun p => (act_val p.1.property p.2).symm)

lemma moves_conn (g : m.D.plus) (hg : g ∈ connectedComponent 1) : g.val ∈ m.moves := by
  rw [m.moves_iff g m.pt]
  have h := (m.D.quotient m.p).continuous.mapsTo_connectedComponent 1 hg
  rw [one_smul] at h
  exact h

abbrev actionGroup := warm m.D.plus

lemma warm_moves : m.actionGroup ≤ m.moves := by
  rintro _ ⟨g,hg,rfl⟩
  exact m.moves_conn g hg

lemma steam : AnalyticSubgroup m.moves m.D.V :=
  m.D.steam.intermediate m.warm_moves m.moves_le

lemma warm_eq : warm m.moves = m.actionGroup :=
  le_antisymm (warm_mono m.moves_le) ((m.D.steam.warm_le_iff m.steam.heated).mpr le_rfl)

lemma zdense : zClosure (Subtype.val '' connectedComponent (1 : m.moves)) = univ :=
  m.steam.heated.dense m.D.conn
    (top_unique (m.P.span_clear.ge.trans (Submodule.span_mono m.D.stain.clear_le)))

variable {m}

abbrev stride (x y : m.dom) := (m.D.stride (m.D.armature x.val) y.val).val

lemma stride_warm (x y : m.dom) : stride x y ∈ m.actionGroup :=
  m.D.steam.heated.ex (m.D.pace _ _).property.1

lemma stride_tendsto (x : m.dom) : Tendsto (stride x) (𝓝 x) (𝓝 1) := by
  have t := (m.D.stride_cont x.val (m.D.armature x.val)).self_of_nhds.tendsto
  rw [m.D.stride_self] at t
  exact (continuous_subtype_val.tendsto 1).comp (t.comp (continuous_subtype_val.tendsto x))

lemma stride_act (x : m.dom) : ∀ᶠ y in 𝓝 x, m.act (stride x y) x = y := by
  filter_upwards [(continuous_subtype_val.tendsto x).eventually
    (m.D.stride_move x.val (m.D.armature x.val) rfl)] with y hy
  exact Subtype.ext ((act_val (m.warm_moves (stride_warm x y)) x).trans hy)

/-- Orbit along a subgroup of moves. -/
def trail (S : Subgroup m.P) (x : m.dom) : Set m.dom :=
  (fun g => m.act g x) '' S

lemma trail_self (S : Subgroup m.P) (x : m.dom) : x ∈ trail S x :=
  ⟨_,S.one_mem,m.act_one x⟩

variable {S : Subgroup m.P}

lemma trail_mono {T} (l : S ≤ T) (x : m.dom) : trail S x ⊆ trail T x :=
  image_mono l

lemma act_inv {g : m.P} (hg : g ∈ m.moves) (x : m.dom) : m.act g⁻¹ (m.act g x) = x := by
  rw [← act_mul (inv_mem hg) hg,inv_mul_cancel,act_one]

lemma act_act_inv {g : m.P} (hg : g ∈ m.moves) (x : m.dom) : m.act g (m.act g⁻¹ x) = x := by
  rw [← act_mul hg (inv_mem hg),mul_inv_cancel,act_one]

variable (l : S ≤ m.moves)
include l

lemma trail_symm {x y : m.dom} (h : y ∈ trail S x) : x ∈ trail S y := by
  obtain ⟨g,hg,rfl⟩ := h
  exact ⟨_,S.inv_mem hg,act_inv (l hg) x⟩

lemma trail_trans {x y z : m.dom} (h : y ∈ trail S x) (k : z ∈ trail S y) : z ∈ trail S x := by
  obtain ⟨g,hg,rfl⟩ := h
  obtain ⟨a,ha,rfl⟩ := k
  exact ⟨_,S.mul_mem ha hg,act_mul (l ha) (l hg) x⟩

lemma trail_eq {x y : m.dom} (h : y ∈ trail S x) : trail S y = trail S x :=
  subset_antisymm (fun _ => trail_trans l h) (fun _ => trail_trans l (trail_symm l h))

lemma trail_of_local {C : Set m.dom} (hc : IsPreconnected C)
    (h : ∀ x ∈ C, ∀ᶠ y in 𝓝 x, y ∈ C → y ∈ trail S x) {x} (hx : x ∈ C) :
    C ⊆ trail S x :=
  fun _ => hc.induction₂ (fun x y => y ∈ trail S x)
    (fun x hx => eventually_nhdsWithin_iff.mpr (h x hx))
    (fun _ _ _ _ _ _ => trail_trans l) (fun _ _ _ _ => trail_symm l) hx

lemma trail_of_stride (h : ∀ x y : m.dom, stride x y ∈ S) (x y : m.dom) :
    y ∈ trail S x := by
  have := m.connected
  refine trail_of_local l isPreconnected_univ ?_ (mem_univ x) (mem_univ y)
  exact fun z _ => (stride_act z).mono (fun w he _ => ⟨_,h z w,he⟩)

omit l

lemma warm_transitive (x y : m.dom) : y ∈ trail m.actionGroup x :=
  trail_of_stride m.warm_moves stride_warm x y

lemma transitive (x y : m.dom) :
    ∃ g ∈ connectedComponent (1 : m.moves), g • x = y := by
  obtain ⟨g,hg,e⟩ := warm_transitive x y
  rw [← m.warm_eq] at hg
  obtain ⟨k,hk,rfl⟩ := hg
  exact ⟨k,hk,e⟩
