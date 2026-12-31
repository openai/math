module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoGlueCompatible
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Build

-- internal

/-!
# Open gluing

Glue the family along a compatible equivalence relation. Use final topology;
the graph condition gives Hausdorffness since we identify by local isometries.
Each inhabited input itself gives a tile in the `Build` construction; this directly
assembles the spacetime.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST

open Set Filter
open scoped Topology

set_option autoImplicit false

-- begin internal

open Build

namespace Many

theorem open_along {P Q : Type} [TopologicalSpace P] {s : Set P} {f : P → Q} {u : Set Q} :
    IsOpen[along s f] u ↔ RelOpen s (s ∩ f ⁻¹' u) := by
  rw [isOpen_coinduced, relOpen_iff_subtype, preimage_inter, Subtype.coe_preimage_self,
    univ_inter, and_iff_right inter_subset_left]
  rfl

variable {I : Type} {S : I → ST} {k : ℕ∞} {R : (i j : I) → S i → S j → Prop}
  (c : Compatible S k R)

/-- Ambient point as predicate for an equivalence class. We allow arbitrary
predicates (extraneous points will be isolated). -/
structure Point (c : Compatible S k R) where
  pred : (i : I) → S i → Prop

def ins (i : I) (x : S i) : Point c := ⟨fun j y => R i j x y⟩

def pts : Set (Point c) := ⋃ i, ins c i '' (S i).pts

theorem mem (i : I) : MapsTo (ins c i) (S i).pts (pts c) :=
  fun _ hx => mem_iUnion.mpr ⟨i, mem_image_of_mem _ hx⟩

variable {i j : I} {x : S i} {y : S j}

theorem eq (hy : y ∈ (S j).pts) : ins c i x = ins c j y ↔ R i j x y := by
  unfold ins
  rw [Point.mk.injEq]
  constructor
  · intro h
    exact (congrFun (congrFun h j) y).symm ▸ c.refl hy
  · intro h
    funext _ _
    exact propext ⟨c.trans (c.symm h), c.trans h⟩

instance topo : TopologicalSpace (Point c) := ⨆ i, along (S i).pts (ins c i)

/-- A relative neighborhood maps to a neighborhood even in the ambient.
We first show this for open sets. -/
theorem image_open {u} (hu : RelOpen (S i).pts u) : IsOpen (ins c i '' u) := by
  refine isOpen_iSup_iff.mpr fun j => open_along.mpr ⟨inter_subset_left, ?_⟩
  rintro y ⟨hy, x, hx, e⟩
  have h := c.symm ((eq c hy).mp e)
  obtain ⟨f, hf, hr⟩ := c.germ h
  have ef : f y = x := c.diag (c.trans (c.symm (hr.self_of_nhdsWithin hy)) h)
  filter_upwards [self_mem_nhdsWithin, hr, hf.reg.tendsto (hu.2 _ (ef.symm ▸ hx))]
    with _ hq r qx using ⟨hq, _, qx, (eq c hq).mpr (c.symm r)⟩

theorem image_mem (hx : x ∈ (S i).pts) {u} (hu : u ∈ 𝓝[(S i).pts] x) :
    ins c i '' u ∈ 𝓝 (ins c i x) := by
  obtain ⟨v, hv, hxv, sub⟩ := exists_relOpen hx hu
  exact mem_of_superset ((image_open c hv).mem_nhds (mem_image_of_mem _ hxv))
    (image_mono sub)

theorem embed (i) : RelEmbedding (S i).pts (pts c) (ins c i) :=
  RelEmbedding.of_onto (mem c i)
    (cont_along (le_iSup (fun i => along (S i).pts (ins c i)) i))
    (fun _ _ _ hy e => c.diag ((eq c hy).mp e))
    (fun _ hx => nhdsWithin_le_nhds.trans (le_map_iff.mpr fun _ => image_mem c hx))

instance : T2Space (Point c) := by
  -- Extraneous points are clopen.
  have off {p q : Point c} (hp : p ∉ pts c) (ne : p ≠ q) : Disjoint (𝓝 p) (𝓝 q) := by
    have d := disjoint_singleton_right.mpr hp
    have openP : IsOpen {p} :=
      isOpen_iSup_iff.mpr fun i => free_along (.inl d) (mem c i)
    have openC : IsOpen ({p}ᶜ) :=
      isOpen_iSup_iff.mpr fun i => free_along
        (.inr (subset_compl_iff_disjoint_right.mpr d)) (mem c i)
    exact Filter.disjoint_iff.mpr ⟨_, openP.mem_nhds rfl, _, openC.mem_nhds ne.symm,
      disjoint_compl_right⟩
  rw [t2Space_iff_disjoint_nhds]
  intro p q ne
  by_cases! hp : p ∉ pts c
  · exact off hp ne
  by_cases! hq : q ∉ pts c
  · exact (off hq ne.symm).symm
  -- Separate representatives in pieces using closed graph.
  rw [Filter.disjoint_iff]
  obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.mp hp
  obtain ⟨j, y, hy, rfl⟩ := mem_iUnion.mp hq
  have h : {z | ¬ R i j z.1 z.2} ∈ 𝓝 (x, y) :=
    not_frequently.mp fun hf => ne ((eq c hy).mpr (c.closed hx hy hf.mem_closure))
  rw [nhds_prod_eq] at h
  obtain ⟨u, hu, v, hv, d⟩ := mem_prod_iff.mp h
  refine ⟨_, image_mem c hx (nhdsWithin_le_nhds hu), _,
    image_mem c hy (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds hv)), ?_⟩
  rw [disjoint_left]
  rintro _ ⟨a, ha, rfl⟩ ⟨b, ⟨hb, hbv⟩, e⟩
  exact @d (a, b) ⟨ha, hbv⟩ ((eq c hb).mp e.symm)

variable (pos : 1 ≤ k) (reg : ∀ i, (S i).Regular k)

/-- The localizing map of this tile goes to an input piece, via inversion
of its insertion. -/
abbrev tile (i : I) (x : S i) : Tile (pts c) k :=
  letI : Nonempty (S i) := ⟨x⟩
  { toST := S i
    reg := reg i
    box := (S i).pts
    ob := relOpen_self
    dom := ins c i '' (S i).pts
    od := ⟨(mem c i).image_subset, fun _ hp =>
      nhdsWithin_le_nhds ((image_open c relOpen_self).mem_nhds hp)⟩
    f := Function.invFunOn (ins c i) (S i).pts
    i := ins c i
    homeo := ((embed c i).homeoOn (embed c i).inj.leftInvOn_invFunOn).symm }

def pattern : Pattern (pts c) k where
  pos := pos
  tiles := {a | ∃ i x, tile c reg i x = a}
  cover _ hp := by
    obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.mp hp
    exact ⟨_, ⟨i, x, rfl⟩, mem_image_of_mem _ hx⟩
  compat := by
    rintro _ ⟨i, x, rfl⟩ _ ⟨j, y, rfl⟩ p h1 h2
    let a := tile c reg i x
    let b := tile c reg j y
    obtain ⟨f, hf, r⟩ := c.germ ((eq c (b.mem h2)).mp
      ((a.homeo.left h1).trans (b.homeo.left h2).symm))
    refine ⟨f, hf.toPieceAt, ?_⟩
    rw [← a.nhds h1] at r
    filter_upwards [eventually_map.mp r, a.left h1] with q r e
    have h := c.mem (c.symm r)
    have e' : b.i (f (a.f q)) = q := ((eq c h).mpr r).symm.trans e
    exact (b.homeo.right h).symm.trans (congrArg b.f e')

theorem piece (i) : (S i).OpenPiece (pattern c pos reg).world k (ins c i) := by
  let B := pattern c pos reg
  apply OpenPiece.of_local (reg i) B.regular pos (embed c i).inj
  intro x hx
  let a := tile c reg i x
  have h : a.i x ∈ a.dom := mem_image_of_mem _ hx
  have e := B.piece (T := a) ⟨i, x, rfl⟩ h
  have e' := e.inverse B.regular a.reg pos (a.od.1 h) (a.left h)
  rwa [a.homeo.right hx] at e'

end Many

open Many

-- end internal

/-- Glue a family of spacetimes along opens identified by local isometries,
subject to the usual closed graph requirement. -/
public theorem glue {I : Type} {S : I → ST} {k : ℕ∞}
    {R : (i j : I) → S i → S j → Prop}
    (hk : 1 ≤ k) (h : ∀ i, (S i).Regular k) (hR : Compatible S k R) :
    ∃ G e, Glued S k R G e := /-impl-/ by
  let B := pattern hR hk h
  refine ⟨B.world, ins hR, B.regular, piece hR hk h, fun _ => mem_iUnion.mp,
    fun _ _ _ _ _ => eq hR, ?_, ?_⟩
  · intro _ hs
    exact sc_of_lindelof B.good (isLindelof_iUnion fun i =>
      (lindelof (hs i)).image_of_continuousOn (embed hR i).cont)
  · rintro ho _ ⟨_, ⟨i, x, rfl⟩, b, hb, -, rfl⟩
    exact hb.open_box (h i).good (ho i)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST
