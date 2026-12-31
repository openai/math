module
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoMGDev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Loc.GeoLocalCrossAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLocalInducedAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorNaturality
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalMapping
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoGlueClosed
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoGlueLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoSTInduced
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRBridgeAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalFaces

/-!
# Gluing with prescribed local boundary properties

* A formalism for keeping track of edges/feet while gluing.
* Seam criterion `Cut.Sound.joint` for spacelike slices
  with agreement of induced data; includes null edge case.

Used by `JoinAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Stitch

set_option autoImplicit false
open scoped Accelerate FastAdditive

noncomputable section

open Set Filter Topology
section

/-!
## Colors

The AF world will be glued along two seams. Pieces at each stage
may be *colored*: each point is either blank, edge, or foot (with
a spatial label in the last case). The color is a promise about
the local behavior at points which will not be on a remaining
interface. Promises propagate by copying from the pieces (away
from a seam) and from the seam model.
-/

open Atlas StableAttractors.ST

inductive Color where
  | blank
  | edge
  | foot (x : X 3)

structure Part extends ST where
  tag : Pt → Color

instance : CoeSort Part (Type) := ⟨fun S => S.Pt⟩

def Part.foot (S : Part) : Set S := {p ∈ S.pts | ∃ x, S.tag p = .foot x}

def Part.edge (S : Part) : Set S := {p ∈ S.pts | S.tag p = .edge}

structure Basic (S : Part) : Prop where
  reg : S.Regular 40
  sc : S.SC
  lc : LocallyCompactSpace S.pts

abbrev domain := euclid (d := 3) univ

/-- A patch of the marking. -/
structure Initial (v : CData (X 3)) (S : Part) (p : S) (x : X 3)
    (f : X 3 → S) : Prop where
  eq : f x = p
  map : domain.MapAt S.toAtlas 40 f x
  tag : ∀ᶠ y in 𝓝 x, S.tag (f y) = .foot y
  loc : ∀ A ∈ 𝓝 x, ∀ᶠ q in 𝓝[S.pts] p, ∀ y, S.tag q = .foot y → y ∈ A
  space : S.SpacelikeAt domain f x
  data : (S.induced domain f).eval x = v.eval x

/-- Parameters of the promises to be kept in building a particular world.
Which extensions are acceptable; which data need to be realized. -/
structure Goal where
  ext : ST → Prop
  data : CData (X 3) → Prop

/-- Access to a larger spacetime. -/
def Access (g : Goal) (S : Part) (p : S) : Prop :=
  ∃ W, g.ext W ∧ W.Regular 40 ∧ ∃ f, S.PieceAt W 40 f p ∧ W.Interior (f p)

/-- The local promises. -/
inductive Ok (g : Goal) (S : Part) (p : S) : Prop where
  | blank : S.tag p = .blank → S.Interior p →
      (∀ᶠ q in 𝓝[S.pts] p, S.tag q = .blank) → Ok g S p
  | edge : S.tag p = .edge → S.EdgeAt S.edge p →
      (∀ᶠ q in 𝓝[S.pts] p, q ∉ S.foot) → Access g S p → Ok g S p
  | foot (x) : S.tag p = .foot x → S.BaseAt S.foot p →
      (∀ᶠ q in 𝓝[S.pts] p, q ∉ S.edge) →
      (∀ v, g.data v → ∃ f, Initial v S p x f) → Ok g S p

/-! ### Transport -/

variable {g : Goal} {S T : Part} {p : S}

structure Match (S T : Part) (F : S → T) (p : S) : Prop where
  openAt : S.OpenPieceAt T.toST 40 F p
  tags : ∀ᶠ q in 𝓝[S.pts] p, T.tag (F q) = S.tag q

lemma good_domain (k : ℕ∞) : domain.Good k := good_euclid (thick_of_isOpen isOpen_univ)

namespace Match
variable {F : S → T} (m : Match S T F p) (hp : p ∈ S.pts)
include m hp

theorem tag : T.tag (F p) = S.tag p := m.tags.self_of_nhdsWithin hp

variable (hs : S.Regular 40) (ht : T.Regular 40)
include hs ht

theorem initial {x v f} (h : Initial v S p x f) : Initial v T (F p) x (F ∘ f) := by
  obtain rfl : f x = p := h.eq
  refine ⟨rfl, (m.openAt.reg.of_le (by decide)).comp h.map (good_domain 40) hs.good ht.good trivial,
    ?_, ?_, ?_, ?_⟩
  · have htend : Tendsto f (𝓝 x) (𝓝[S.pts] (f x)) := by
      rw [← nhdsWithin_univ]
      exact h.map.tendsto
    exact ((htend.eventually m.tags).and h.tag).mono fun y hy => hy.1.trans hy.2
  · intro A hA
    rw [← m.openAt.map_nhdsWithin, eventually_map]
    filter_upwards [m.tags, h.loc A hA] with q e hq
    rwa [e]
  · exact (m.openAt.spacelikeAt_iff (h.map.of_le (by decide)) (good_domain 40)
      hs ht trivial).mpr h.space
  · exact (m.openAt.induced_map h.space (h.map.of_le (by decide)) (good_domain 2)
      (hs.of_le (by decide)) (ht.of_le (by decide)) trivial).trans h.data

theorem inverse : ∃ G, Match T S G (F p) ∧ G (F p) = p := by
  obtain ⟨G, hG, e, _⟩ := m.openAt.exists_inverse hs ht (by decide) hp
  refine ⟨G, ⟨hG, ?_⟩, e.eq_of_nhdsWithin hp⟩
  rw [← m.openAt.map_nhdsWithin, eventually_map]
  filter_upwards [m.tags, e] with q eq en
  rw [eq, show G (F q) = q from en]

theorem access (h : Access g S p) : Access g T (F p) := by
  obtain ⟨W, he, hw, f, hf, hi⟩ := h
  obtain ⟨G, hG, e⟩ := m.inverse hp hs ht
  refine ⟨W, he, hw, f ∘ G, ?_, by rwa [Function.comp_apply, e]⟩
  exact (show S.PieceAt W 40 f (G (F p)) by rwa [e]).comp hG.openAt.toPieceAt
    ht hs hw (by decide) (m.openAt.reg.mem_pts hp)

theorem ok (h : Ok g S p) : Ok g T (F p) := by
  have ef : ∀ᶠ q in 𝓝[S.pts] p, q ∈ S.foot ↔ F q ∈ T.foot := by
    filter_upwards [self_mem_nhdsWithin, m.tags, m.openAt.reg.mem] with q hq e hm
    simp only [Part.foot, mem_ofPred_eq, hq, hm, e]
  have ee : ∀ᶠ q in 𝓝[S.pts] p, q ∈ S.edge ↔ F q ∈ T.edge := by
    filter_upwards [self_mem_nhdsWithin, m.tags, m.openAt.reg.mem] with q hq e hm
    simp only [Part.edge, mem_ofPred_eq, hq, hm, e]
  cases h with
  | blank e hi hb =>
    refine .blank ((m.tag hp).trans e) (m.openAt.interior hs ht hi) ?_
    rw [← m.openAt.map_nhdsWithin, eventually_map]
    exact (m.tags.and hb).mono fun _ h => h.1.trans h.2
  | edge e he hb a =>
    refine .edge ((m.tag hp).trans e) ((m.openAt.edgeAt hs ht hp ee).mp he) ?_
      (m.access hp hs ht a)
    rw [← m.openAt.map_nhdsWithin, eventually_map]
    exact (ef.and hb).mono fun _ h => h.1.not.mp h.2
  | foot x e hf hb i =>
    refine .foot x ((m.tag hp).trans e) ?_ ?_ ?_
    · have h1 : S.Regular 1 := hs.of_le (by decide)
      have h2 : T.Regular 1 := ht.of_le (by decide)
      exact ((m.openAt.coneIsoAt h1 h2 hp).baseAt h1 h2 hp m.openAt.onto ef).mp hf
    · rw [← m.openAt.map_nhdsWithin, eventually_map]
      exact (ee.and hb).mono fun _ h => h.1.not.mp h.2
    · intro v hv
      obtain ⟨_, hi⟩ := i v hv
      exact ⟨_, m.initial hp hs ht hi⟩

theorem ok_back (h : Ok g T (F p)) : Ok g S p := by
  obtain ⟨_, n, e⟩ := m.inverse hp hs ht
  rw [← e]
  exact n.ok (m.openAt.reg.mem_pts hp) ht hs h

end Match

/-! ### Discharging the promises -/

namespace Ok

theorem off_foot (h : Ok g S p) (hp : p ∈ S.pts) (ho : p ∉ S.foot) :
    ∀ᶠ q in 𝓝[S.pts] p, q ∉ S.foot := by
  cases h with
  | blank _ _ b => exact b.mono fun q eq ⟨_, _, e⟩ => by cases eq.symm.trans e
  | edge _ _ b _ => exact b
  | foot x e => exact (ho ⟨hp, x, e⟩).elim

theorem off_edge (h : Ok g S p) (hp : p ∈ S.pts) (ho : p ∉ S.edge) :
    ∀ᶠ q in 𝓝[S.pts] p, q ∉ S.edge := by
  cases h with
  | blank _ _ b => exact b.mono fun q eq ⟨_, e⟩ => by cases eq.symm.trans e
  | edge e => exact (ho ⟨hp, e⟩).elim
  | foot _ _ _ b => exact b

theorem at_edge (h : Ok g S p) (e : S.tag p = .edge) :
    S.EdgeAt S.edge p ∧ Access g S p := by
  cases h with
  | blank e' => cases e.symm.trans e'
  | edge _ a _ b => exact ⟨a, b⟩
  | foot _ e' => cases e.symm.trans e'

theorem at_foot {x} (h : Ok g S p) (e : S.tag p = .foot x) :
    S.BaseAt S.foot p ∧ ∀ v, g.data v → ∃ f, Initial v S p x f := by
  cases h with
  | blank e' | edge e' => cases e.symm.trans e'
  | foot _ e' a _ b => cases e.symm.trans e'; exact ⟨a, b⟩

end Ok

def Complete (g : Goal) (S : Part) : Prop := ∀ p ∈ S.pts, Ok g S p

namespace Complete

theorem panel (h : Complete g S) : S.Panel S.foot S.edge where
  foot_sub _ hp := hp.1
  edge_sub _ hp := hp.1
  disjoint := disjoint_left.mpr fun _ ⟨_, _, e⟩ he => by cases e.symm.trans he.2
  offFoot := ⟨sdiff_subset, fun p hp => inter_mem self_mem_nhdsWithin
    ((h p hp.1).off_foot hp.1 hp.2)⟩
  offEdge := ⟨sdiff_subset, fun p hp => inter_mem self_mem_nhdsWithin
    ((h p hp.1).off_edge hp.1 hp.2)⟩
  baseAt := fun p ⟨hp, _, e⟩ => ((h p hp).at_foot e).1
  edgeAt := fun p ⟨hp, e⟩ => ((h p hp).at_edge e).1
  interior p hp hf he := by
    cases h p hp with
    | blank _ i => exact i
    | edge e => exact (he ⟨hp, e⟩).elim
    | foot x e => exact (hf ⟨hp, x, e⟩).elim

theorem base (h : Complete g S) (hn : ∀ W, ¬ g.ext W) : S.Base S.foot :=
  ⟨h.panel.foot_sub, h.panel.baseAt, fun p hp hf => h.panel.interior p hp hf (fun he => by
    obtain ⟨W, hW, _⟩ := ((h p hp).at_edge he.2).2
    exact hn W hW)⟩

/-- Given global existence and uniqueness of a point with each label,
the local marking patches yield a global initial data embedding. -/
theorem realizes (h : Complete g S) {v} (hv : g.data v)
    (m : X 3 → S) (hm : ∀ x, m x ∈ S.pts ∧ S.tag (m x) = .foot x)
    (uq : ∀ x p, p ∈ S.pts → S.tag p = .foot x → m x = p) :
    (Dev.mk (M := domain) S.toST m).Realizes v ∧ m '' univ = S.foot := by
  have gm := good_domain 40
  have i x : Initial v S (m x) x m := by
    obtain ⟨f, hf⟩ := ((h _ (hm x).1).at_foot (hm x).2).2 v hv
    have e : m =ᶠ[𝓝[domain.pts] x] f :=
      (hf.map.mem.and (hf.tag.filter_mono nhdsWithin_le_nhds)).mono
        fun y hy => uq y _ hy.1 hy.2
    exact ⟨rfl, hf.map.congr gm trivial e, Eventually.of_forall fun y => (hm y).2, hf.loc,
      hf.space.congr gm trivial e, (ST.induced_congr gm trivial e).trans hf.data⟩
  refine ⟨⟨?_, fun x _ => (i x).space,
    fun x _ => congrArg Prod.fst (i x).data, fun x _ => congrArg Prod.snd (i x).data⟩, ?_⟩
  · refine ⟨(map_iff gm).mpr (fun x _ => (i x).map), ?_, ?_, fun x _ => (i x).space.immersion⟩
    · intro x _ y _ e
      change m x = m y at e
      exact Color.foot.inj ((hm x).2.symm.trans ((congrArg _ e).trans (hm y).2))
    · intro x _ l _ ht A hA
      have ht' : Tendsto m l (𝓝[S.pts] (m x)) :=
        tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall fun y => (hm y).1⟩
      exact (ht'.eventually ((i x).loc A hA)).mono fun y hy => hy y (hm y).2
  · exact Subset.antisymm (image_subset_iff.mpr fun x _ => ⟨(hm x).1, x, (hm x).2⟩)
      fun p ⟨hp, x, e⟩ => ⟨x, trivial, uq x p hp e⟩

end Complete

/-! ## Gluing two colored pieces -/

/-- A prescribed seam with local models. -/
structure Joint (S T C : Part) (F : S → C)
    (u : Set (X 3)) (a : X 3 → S) (b : X 3 → T) : Prop where
  bs : Basic S
  bt : Basic T
  rc : C.Regular 40
  emb_a : RelClosedEmbedding u S.pts a
  emb_b : RelClosedEmbedding u T.pts b
  pair : ∃ G : T → C, ∀ z ∈ u,
    SeamModel S.toST T.toST 40 u a b z C.toST F G ∧
    (∀ᶠ p in 𝓝[S.pts] (a z), C.tag (F p) = S.tag p) ∧
    (∀ᶠ q in 𝓝[T.pts] (b z), C.tag (G q) = T.tag q)

/-- The resulting gluing diagram. -/
structure Weld (S T C : Part) (F : S → C)
    (u : Set (X 3)) (a : X 3 → S) (b : X 3 → T)
    (W : Part) (i : S → W) (j : T → W) : Prop
    extends Joint S T C F u a b where
  basic : Basic W
  left : S.ClosedPiece W.toST 40 i
  right : T.ClosedPiece W.toST 40 j
  tag_i : ∀ p ∈ S.pts, W.tag (i p) = S.tag p
  tag_j : ∀ q ∈ T.pts, W.tag (j q) = T.tag q
  cover : i '' S.pts ∪ j '' T.pts = W.pts
  overlap : ∀ p ∈ S.pts, ∀ q ∈ T.pts, i p = j q ↔ ∃ z ∈ u, a z = p ∧ b z = q
  match_i : ∀ p ∈ S.pts, p ∉ a '' u → Match S W i p
  match_j : ∀ q ∈ T.pts, q ∉ b '' u → Match T W j q
  realize : ∀ z ∈ u, ∃ f, Match W C f (i (a z)) ∧ f (i (a z)) = F (a z)

variable {C W : Part} {F : S → C} {u : Set (X 3)} {a : X 3 → S} {b : X 3 → T}
  {i : S → W} {j : T → W} {z : X 3}

inductive Single (S T C : Part) (F : S → C) (G : T → C) (_ : X 3) :
    (D : ST) → (S → D) → (T → D) → Prop
  | yes : Single S T C F G _ C.toST F G

theorem Joint.weld (h : Joint S T C F u a b) : ∃ W i j, Weld S T C F u a b W i j := by
  obtain ⟨G, m⟩ := h.pair
  have models : SeamModels S.toST T.toST 40 u a b (Single S T C F G) := by
    refine ⟨h.emb_a, h.emb_b, fun _ _ => ⟨_, _, _, .yes⟩, ?_, ?_, ?_⟩
    · rintro z hz _ _ _ r; cases r; exact (m z hz).1
    · rintro z hz _ _ _ r; cases r; exact Eventually.of_forall fun _ => .yes
    · rintro z hz _ _ _ _ _ _ r r'
      cases r; cases r'
      have hp := (m z hz).1.left.reg.mem_pts (h.emb_a.maps hz)
      exact ⟨id, (h.rc.openPiece_id (by decide)).pieceAt hp, .rfl, .rfl⟩
  obtain ⟨D, i, j, w⟩ := glueSeam (by decide) h.bs.reg h.bt.reg h.bs.lc h.bt.lc models

  -- Colors agree at seam points, hence descend to the gluing.
  have singleColor (r : D) : ∃ c, (∀ p ∈ S.pts, i p = r → c = S.tag p) ∧
      ∀ q ∈ T.pts, j q = r → c = T.tag q := by
    by_cases hr : r ∈ i '' S.pts
    · obtain ⟨p, hp, rfl⟩ := hr
      refine ⟨_, fun p' hp' e => congrArg _ (w.left.relClosedEmbedding.inj hp hp' e.symm), ?_⟩
      intro q hq e
      obtain ⟨z, hz, rfl, rfl⟩ := (w.overlap p hp q hq).mp e.symm
      obtain ⟨s, l, u⟩ := m z hz
      rw [← l.self_of_nhdsWithin hp, ← u.self_of_nhdsWithin hq, s.agree.self_of_nhdsWithin hz]
    by_cases ht : r ∈ j '' T.pts
    · obtain ⟨q, hq, rfl⟩ := ht
      exact ⟨_, fun p hp e => (hr ⟨_, hp, e⟩).elim,
        fun _ hq' e => congrArg _ (w.right.relClosedEmbedding.inj hq hq' e.symm)⟩
    · exact ⟨.blank, fun _ hp e => (hr ⟨_, hp, e⟩).elim, fun _ hq e => (ht ⟨_, hq, e⟩).elim⟩
  choose tag ht using singleColor

  let W : Part := ⟨D, tag⟩
  have l p hp : W.tag (i p) = S.tag p := (ht _).1 p hp rfl
  have r q hq : W.tag (j q) = T.tag q := (ht _).2 q hq rfl
  refine ⟨W, i, j, h, ⟨w.regular, w.sc h.bs.sc h.bt.sc, w.locallyCompact⟩,
    w.left, w.right, l, r, w.cover, w.overlap,
    fun p hp o => ⟨w.left_off hp o, mem_of_superset self_mem_nhdsWithin l⟩,
    fun q hq o => ⟨w.right_off hq o, mem_of_superset self_mem_nhdsWithin r⟩, ?_⟩
  intro z hz
  obtain ⟨f, hf, fi, fj⟩ := w.realize hz .yes
  refine ⟨f, ⟨hf, ?_⟩, fi.eq_of_nhdsWithin (h.emb_a.maps hz)⟩
  change ∀ᶠ _ in 𝓝[D.pts] _, _
  rw [w.nhds models hz, eventually_sup, eventually_map, eventually_map]
  constructor
  · filter_upwards [(m z hz).2.1, self_mem_nhdsWithin, fi] with p e hp e'
    rw [l p hp, show f (i p) = F p from e', e]
  · filter_upwards [(m z hz).2.2, self_mem_nhdsWithin, fj] with q e hq e'
    rw [r q hq, show f (j q) = G q from e', e]

namespace Weld

variable (w : Weld S T C F u a b W i j)
include w

theorem same (hz : z ∈ u) : i (a z) = j (b z) :=
  (w.overlap _ (w.emb_a.maps hz) _ (w.emb_b.maps hz)).mpr ⟨z, hz, rfl, rfl⟩

theorem all {P : W → Prop}
    (l : ∀ p ∈ S.pts, p ∉ a '' u → P (i p))
    (r : ∀ q ∈ T.pts, q ∉ b '' u → P (j q))
    (s : ∀ z ∈ u, P (i (a z))) : ∀ p ∈ W.pts, P p := by
  rw [← w.cover]
  rintro _ (⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩)
  · by_cases e : p ∈ a '' u
    · obtain ⟨z, hz, rfl⟩ := e; exact s z hz
    exact l p hp e
  · by_cases e : q ∈ b '' u
    · obtain ⟨z, hz, rfl⟩ := e
      rw [← w.same hz]
      exact s z hz
    exact r q hq e

theorem ok_i (hp : p ∈ S.pts) (ho : p ∉ a '' u) :
    Ok g S p → Ok g W (i p) :=
  (w.match_i p hp ho).ok hp w.bs.reg w.basic.reg

theorem ok_j {q} (hq : q ∈ T.pts) (ho : q ∉ b '' u) :
    Ok g T q → Ok g W (j q) :=
  (w.match_j q hq ho).ok hq w.bt.reg w.basic.reg

theorem ok_at (hz : z ∈ u) (h : Ok g C (F (a z))) : Ok g W (i (a z)) := by
  obtain ⟨_, m, e⟩ := w.realize z hz
  exact m.ok_back (w.left.reg.maps (w.emb_a.maps hz)) w.basic.reg w.rc (e.symm ▸ h)

theorem complete
    (l : ∀ p ∈ S.pts, p ∉ a '' u → Ok g S p)
    (r : ∀ q ∈ T.pts, q ∉ b '' u → Ok g T q)
    (s : ∀ z ∈ u, Ok g C (F (a z))) : Complete g W :=
  w.all (fun _ h o => w.ok_i h o (l _ h o)) (fun _ h o => w.ok_j h o (r _ h o))
    (fun _ h => w.ok_at h (s _ h))

end Weld

/-- The seam still works after gluing the second piece to something
else, as long as this was done away from this seam. -/
theorem Joint.enlarge (h : Joint S T C F u a b)
    (bw : Basic W) (e : RelClosedEmbedding T.pts W.pts j)
    (m : ∀ z ∈ u, Match T W j (b z)) :
    Joint S W C F u a (j ∘ b) := by
  refine ⟨h.bs, bw, h.rc, h.emb_a, e.comp h.emb_b, ?_⟩
  obtain ⟨G, r⟩ := h.pair
  have : Nonempty T := ⟨b 0⟩
  let k := Function.invFunOn j T.pts
  have eq : LeftInvOn k j T.pts := e.inj.leftInvOn_invFunOn
  refine ⟨G ∘ k, ?_⟩
  intro z hz
  obtain ⟨s, l, t⟩ := r z hz
  have hb := h.emb_b.maps hz
  have op := (m z hz).openAt
  have ik := op.inverse h.bt.reg bw.reg (by decide) hb (i := k)
    (mem_of_superset self_mem_nhdsWithin (fun _ hy => eq hy))
  refine ⟨⟨h.rc, s.left, ?_, ?_, ?_, ?_⟩, l, ?_⟩
  · have right : T.PieceAt C.toST 40 G (k (j (b z))) := by rw [eq hb]; exact s.right
    exact right.comp ik.toPieceAt bw.reg h.bt.reg h.rc (by decide) (e.maps hb)
  · filter_upwards [s.agree, self_mem_nhdsWithin] with y ey hy
    rw [ey, Function.comp_apply, Function.comp_apply, eq (h.emb_b.maps hy)]
  · rw [Function.comp_apply, nhdsWithin_prod_eq, ← op.map_nhdsWithin, prod_map_right,
      eventually_map, ← nhdsWithin_prod_eq]
    filter_upwards [s.overlap, self_mem_nhdsWithin] with xy hover hxy heq
    change F xy.1 = G (k (j xy.2)) at heq
    rw [eq hxy.2] at heq
    obtain ⟨w, hw, ea, eb⟩ := hover heq
    exact ⟨w, hw, ea, congrArg _ eb⟩
  · have ek := ik.map_nhdsWithin
    rw [eq hb] at ek
    rw [Function.comp_apply, ← map_map, ek]
    exact s.cover
  · rw [Function.comp_apply, ← op.map_nhdsWithin, eventually_map]
    filter_upwards [self_mem_nhdsWithin, (m z hz).tags, t] with y hy ey et
    rw [Function.comp_apply, eq hy, ey, et]

end

open Atlas StableAttractors.ST Loc

/-!
## Seam criterion for spacetime regions

Two coordinate regions are to be joined along closed faces.
Near this seam pull both metrics into common coordinates:
the right coordinates directly; the left via a map Γ. We
assume that near the seam, in these coordinates, the metrics
have matching initial data along a horizontal slice. We
allow a null edge; then matching is only required on one
side. The slice comparison holds even if the seam itself
omits part of the slice (e.g. at a cusp of the left region).
We will get the seam models by identifying the second region
to the first (extended), by local geometric uniqueness including
up to the edge.
-/

abbrev box (s : Set (X 4)) (g : X 4 → Mat 4) (k : X 4 → Color)
    (τ : X 4 → X 4 := fun _ => dtCov) : Part :=
  ⟨coord s g τ, k⟩

/-- Templates for the seam. Fields, grouped in order:
* Left piece `s`; seam model `c` (same fields); time function `σ`; gap `d`.
* Right piece `r` (time coordinate, orientation covector `dtCov`), slice time `t`, gap `e`.
* Interface `u`, parametrizations `a`, `b`. Slice flattening map `Γ`.

Local picture (see `Ready`): left piece, up to the seam, sits at `σ ≤ 0`;
model continues it by filling in the nonnegative gap side from the slice
onwards. We will match the right piece to the `σ ≥ 0` part of this model. -/
structure Cut where
  s : Set (X 4)
  c : Set (X 4)
  g : X 4 → Mat 4
  τ : X 4 → X 4
  l : X 4 → Color
  σ : X 4 → ℝ
  d : X 4 → ℝ
  r : Set (X 4)
  h : X 4 → Mat 4
  k : X 4 → Color
  t : ℝ
  e : X 4 → ℝ
  u : Set (X 3)
  a : X 3 → X 4
  b : X 3 → X 4
  Γ : X 4 → X 4

/-- Pure edge/interior coloring; used just to the future of slice. -/
def hue (d : ℝ) : Color := if d = 0 then .edge else .blank

lemma hue_edge (d : ℝ) : hue d = .edge ↔ d = 0 := by
  by_cases h : d = 0 <;> simp [hue, h]

lemma hue_not_foot (d : ℝ) (x : X 3) : hue d ≠ .foot x := by
  by_cases h : d = 0 <;> simp [hue, h]

namespace Cut

variable (D : Cut)

abbrev L := box D.s D.g D.l D.τ
abbrev C := box D.c D.g D.l D.τ
abbrev R := box D.r D.h D.k

open SignType (sign)

structure First (y : X 4) : Prop where
  earlier : y ∈ D.s → y ∈ D.c ∧ D.σ y ≤ 0 ∧ (D.σ y = 0 → y ∈ D.a '' D.u)
  past : y ∈ D.c → D.σ y < 0 → y ∈ D.s
  above : 0 ≤ D.σ y → (y ∈ D.c ↔ 0 ≤ D.d y)
  reg : CAt 2 D.σ y
  gap : CAt 2 D.d y
  metric : MetricAt 80 D.g y
  oriented : y ∈ D.c → Oriented (D.g y) (D.τ y)
  time : y ∈ D.c → StableAttractors.IsTime (D.g y) (D.τ y) (fun i => pd i D.σ y)
  vac : 0 ≤ D.σ y → y ∈ D.c → ric D.g y = 0
  null : 0 ≤ D.σ y → D.d y = 0 → NullDeriv D.g (D.τ y) D.d y
  hue : 0 < D.σ y → y ∈ D.c → D.l y = hue (D.d y)

structure Second (y : X 4) : Prop where
  region : y ∈ D.r ↔ D.t ≤ y 0 ∧ 0 ≤ D.e y
  gap : CAt 2 D.e y
  temporal : TemporalAt 80 D.h y
  vac : D.t ≤ y 0 → ric D.h y = 0
  null : D.t ≤ y 0 → D.e y = 0 → NullDeriv D.h dtCov D.e y
  hue : D.t < y 0 → y ∈ D.r → D.k y = hue (D.e y)

structure Slice (x : X 3) : Prop where
  sign : sign (D.d (D.Γ (X.cons D.t x))) = sign (D.e (X.cons D.t x))
  color : 0 ≤ D.e (X.cons D.t x) → D.l (D.Γ (X.cons D.t x)) = D.k (X.cons D.t x)
  data : 0 ≤ D.e (X.cons D.t x) →
    (induced (D.Γ ∘ X.cons D.t) D.g D.τ).eval x =
      (induced (X.cons D.t) D.h).eval x

structure Ready (z : X 3) : Prop where
  slice : D.b z 0 = D.t
  eq : D.Γ (D.b z) = D.a z
  reg : CAt 81 D.Γ (D.b z)
  det : (jac D.Γ (D.b z)).det ≠ 0
  clock : D.σ ∘ D.Γ =ᶠ[𝓝 (D.b z)] fun y => y 0 - D.t
  first : ∀ᶠ y in 𝓝 (D.a z), D.First y
  second : ∀ᶠ y in 𝓝 (D.b z), D.Second y
  compare : ∀ᶠ x in 𝓝 (D.b z).tail, D.Slice x

end Cut

section
variable {s t : Set (X 4)} {g h : Field4} {τ τ' : X 4 → X 4} {p : X 4}

lemma piece (hs : Thick s) (hp : p ∈ s) {f : X 4 → X 4}
    (hf : CAt 41 f p)
    (near : ∀ᶠ y in 𝓝[s] p, f y ∈ t ∧ pullMetric f h y = g y ∧
      ∀ v, StableAttractors.Future (g y) (τ y) v → StableAttractors.Future (h (f y)) (τ' (f y)) ((jac f y).mv v)) :
    (coord s g τ).PieceAt (coord t h τ') 40 f p := by
  have m : (euclid s).MapAt (euclid t) 41 f p :=
    (mapAt_to_euclid (good_euclid (k := 41) hs) hp).mpr
      ⟨near.mono fun _ h => h.1, (funcAt_euclid hp).mpr (.of_cAt hf (by decide))⟩
  have e : ∀ᶠ y in 𝓝[s] p,
      (coord s g τ).diff (coord t h τ').toAtlas f y = jac f y := by
    filter_upwards [self_mem_nhdsWithin, near,
      (hf.ev (by decide)).filter_mono nhdsWithin_le_nhds] with y hy n c
    exact (diff_euclid hy n.1).trans (eJac_of_cAt hs hy (c.lower (by decide)))
  refine ⟨⟨m.of_le (by decide), ?_, ?_⟩, m⟩
  · filter_upwards [e, near] with y eq n
    rw [pull, eq]
    exact n.2.1
  · filter_upwards [e, near] with y eq n
    rw [eq]
    exact n.2.2

lemma piece_id (hs : Thick s) (hp : p ∈ s) (ht : t ∈ 𝓝[s] p) :
    (coord s g τ).PieceAt (coord t g τ) 40 id p := by
  apply piece hs hp contDiffAt_id
  filter_upwards [ht] with y hy
  refine ⟨hy, ?_, ?_⟩
  · rw [pullMetric, jac_id, Mat.pull_one]; rfl
  · intro v; rw [jac_id, Mat.one_mv]; exact id

lemma match_id {l : X 4 → Color} (hs : Thick s) (hp : p ∈ s)
    (h : ∀ᶠ y in 𝓝 p, y ∈ s ↔ y ∈ t) :
    Match (box s g l τ) (box t g l τ) id p := by
  refine ⟨⟨piece_id hs hp ?_, ?_⟩, Eventually.of_forall fun _ => rfl⟩
  · filter_upwards [self_mem_nhdsWithin, h.filter_mono nhdsWithin_le_nhds]
      with y hy e using e.mp hy
  · rw [map_id]
    exact le_of_eq (nhdsWithin_eq_iff_eventuallyEqSet.mpr
      (h.mono fun _ e => propext e.symm))

end

namespace Cut

/-- Hypotheses for building a joint. -/
structure Sound (D : Cut) : Prop where
  left : Basic D.L
  right : Basic D.R
  model : D.C.Regular 40
  emb_a : RelClosedEmbedding D.u D.s D.a
  emb_b : RelClosedEmbedding D.u D.r D.b
  ready : ∀ z ∈ D.u, D.Ready z

variable {D : Cut} {z : X 3} {f : X 4 → X 4}

/-- What we need out of geometric uniqueness. -/
structure Fits (D : Cut) (f : X 4 → X 4) (z : X 3) : Prop where
  seam : f (D.b z) = D.a z
  reg : CAt 41 f (D.b z)
  det : (jac f (D.b z)).det ≠ 0
  near : ∀ᶠ y in 𝓝 (D.b z),
    (y ∈ D.r ↔ f y ∈ D.c ∧ 0 ≤ D.σ (f y)) ∧
    (y ∈ D.r → D.l (f y) = D.k y ∧ pullMetric f D.g y = D.h y ∧
      ∀ v, StableAttractors.Future (D.h y) dtCov v →
        StableAttractors.Future (D.g (f y)) (D.τ (f y)) ((jac f y).mv v))

namespace Sound

variable (h : Sound D) (hz : z ∈ D.u)
include h hz

lemma cover (F : Fits D f z) :
    𝓝[D.c] (D.a z) ≤ map id (𝓝[D.s] (D.a z)) ⊔ map f (𝓝[D.r] (D.b z)) := by
  have cr : CAt 1 f (D.b z) := F.reg.lower (by decide)
  have n : map f (𝓝 (D.b z)) = 𝓝 (D.a z) := by
    rw [← F.seam]
    refine (CNearAt.of_cAt cr (by decide)).map_nhds thick_univ trivial ?_ univ_mem
    rw [eJac_of_cAt thick_univ trivial cr]
    exact F.det
  rw [map_id]
  intro A hA
  obtain ⟨l, r⟩ := mem_sup.mp hA
  have future : ∀ᶠ y in 𝓝 (D.a z), y ∈ D.c → 0 ≤ D.σ y → y ∈ A := by
    rw [← n, eventually_map]
    have h1 : f ⁻¹' A ∈ 𝓝[D.r] (D.b z) := r
    filter_upwards [F.near, eventually_nhdsWithin_iff.mp h1] with y hy m
    exact fun a b => m (hy.1.mpr ⟨a, b⟩)
  refine eventually_nhdsWithin_iff.mpr ?_
  filter_upwards [future, (h.ready z hz).first, eventually_nhdsWithin_iff.mp l] with y a b c
  exact fun hy => (le_or_gt 0 (D.σ y)).elim (a hy) (fun lt => c (b.past hy lt))

lemma right_piece (F : Fits D f z) : D.R.PieceAt D.C.toST 40 f (D.b z) :=
  piece h.right.reg.thick (h.emb_b.maps hz) F.reg (by
    filter_upwards [self_mem_nhdsWithin, F.near.filter_mono nhdsWithin_le_nhds]
      with y hy m using ⟨(m.1.mp hy).1, (m.2 hy).2⟩)

lemma overlap (F : ∀ z ∈ D.u, Fits D f z) :
    ∀ᶠ p in 𝓝[D.s ×ˢ D.r] (D.a z, D.b z),
      p.1 = f p.2 → ∃ w ∈ D.u, D.a w = p.1 ∧ D.b w = p.2 := by
  have hf := h.right_piece hz (F z hz)
  have hb := h.emb_b.maps hz
  obtain ⟨s, hs, hi⟩ := (hf.reg.of_le (by decide : 1 ≤ (40 : ℕ∞) + 1)).exists_inj
    h.right.reg.good h.model.good hb (Mat.mv_injective (hf.det h.right.reg hb))
  have ha : ∀ᶠ y in 𝓝 (D.a z), y ∈ D.a '' D.u →
      ∃ w ∈ D.u, D.a w = y ∧ D.b w ∈ s := by
    rw [← eventually_nhdsWithin_iff, ← h.emb_a.map_nhdsWithin hz, eventually_map]
    filter_upwards [self_mem_nhdsWithin, h.emb_b.tendsto hz hs] with w hw hw'
    exact ⟨w, hw, rfl, hw'⟩
  rw [nhdsWithin_prod_eq]
  filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin,
    tendsto_fst.eventually ((ha.and (h.ready z hz).first).filter_mono nhdsWithin_le_nhds),
    tendsto_snd.eventually self_mem_nhdsWithin, tendsto_snd hs,
    tendsto_snd.eventually ((F z hz).near.filter_mono nhdsWithin_le_nhds)]
  rintro ⟨x, y⟩ hx ⟨l, k⟩ hy hys m (e : x = f y)
  obtain ⟨_, le, im⟩ := k.earlier hx
  obtain ⟨w, hw, ea, hws⟩ := l (im (le.antisymm (by rw [e]; exact (m.1.mp hy).2)))
  exact ⟨w, hw, ea, hi hws hys ((F w hw).seam.trans (ea.trans e))⟩

omit hz in
lemma joint_of_fits (F : ∀ z ∈ D.u, Fits D f z) :
    Joint D.L D.R D.C id D.u D.a D.b := by
  refine ⟨h.left, h.right, h.model, h.emb_a, h.emb_b, f, fun z hz =>
    ⟨⟨h.model, ?_, h.right_piece hz (F z hz), ?_, h.overlap hz F, h.cover hz (F z hz)⟩,
      Eventually.of_forall (fun _ => rfl), ?_⟩⟩
  · refine piece_id h.left.reg.thick (h.emb_a.maps hz) ?_
    exact eventually_nhdsWithin_iff.mpr <| (h.ready z hz).first.mono
      fun _ k hx => (k.earlier hx).1
  · filter_upwards [self_mem_nhdsWithin] with w hw using (F w hw).seam.symm
  · exact eventually_nhdsWithin_iff.mpr <| (F z hz).near.mono fun _ m hy => (m.2 hy).1

end Sound

/-! ### Flattening the earlier region -/

open SignType (sign)

abbrev flat (D : Cut) := pullMetric D.Γ D.g
abbrev depth (D : Cut) := D.d ∘ D.Γ

lemma pd_time (y : X 4) (t : ℝ) : (fun i => pd i (fun x : X 4 => x 0 - t) y) = dtCov := by
  funext i
  let L : X 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  change fderiv ℝ (fun x => L x - t) y (axis _ i) = _
  rw [(L.hasFDerivAt.sub_const t).fderiv]
  change (Pi.single (M := fun _ => ℝ) i 1) 0 = _
  simp only [dtCov, Pi.single_apply, eq_comm]

structure Flat (D : Cut) (y : X 4) : Prop where
  first : D.First (D.Γ y)
  reg : CAt 81 D.Γ y
  det : (jac D.Γ y).det ≠ 0
  clock : D.σ ∘ D.Γ =ᶠ[𝓝 y] fun x => x 0 - D.t

namespace Flat

variable {y : X 4} (g : Flat D y)
include g

lemma clock_pd :
    (jac D.Γ y).tp.mv (fun i => pd i D.σ (D.Γ y)) = dtCov := by
  rw [← pd_time y D.t]
  funext i
  rw [← pd_congr i g.clock]
  exact (pd_comp i (g.first.reg.diff (by decide)) (g.reg.diff (by decide))).symm

lemma clock_eq : D.σ (D.Γ y) = y 0 - D.t := g.clock.eq_of_nhds

lemma above_cut (ht : D.t ≤ y 0) : 0 ≤ D.σ (D.Γ y) := by
  rw [g.clock_eq]
  exact sub_nonneg.mpr ht

lemma temp (hc : D.Γ y ∈ D.c) : TemporalAt 80 D.flat y := by
  refine .of_metricAt (g.first.metric.pull g.reg g.det) ?_
  change Oriented _ dtCov
  rw [← g.clock_pd]
  exact ((g.first.oriented hc).oriented (g.first.time hc)).pull g.det

lemma future (hc : D.Γ y ∈ D.c) (v : X 4) :
    StableAttractors.Future (D.flat y) dtCov v ↔ StableAttractors.Future (D.g (D.Γ y)) (D.τ (D.Γ y)) ((jac D.Γ y).mv v) := by
  rw [← g.clock_pd]
  exact future_pull.trans ((g.first.oriented hc).future_iff (g.first.time hc)).symm

lemma gap : CAt 2 D.depth y := g.first.gap.chain (g.reg.lower (by decide))

lemma above (ht : D.t ≤ y 0) : D.Γ y ∈ D.c ↔ 0 ≤ D.depth y :=
  g.first.above (g.above_cut ht)

lemma null (ht : D.t ≤ y 0) (he : D.depth y = 0) :
    NullDeriv D.flat dtCov D.depth y := by
  have hc := (g.above ht).mpr he.ge
  exact (g.first.null (g.above_cut ht) he).pull
    (g.first.gap.diff (by decide)) (g.reg.diff (by decide)) g.det rfl
    (g.temp hc).temporal (fun v => (g.future hc v).mpr)

lemma vac (ht : D.t ≤ y 0) (hd : 0 < D.depth y) : Einstein 0 D.flat y := by
  have hc := (g.above ht).mpr hd.le
  rw [Einstein, flat, ric_pull (g.first.metric.lower (by decide)) (g.reg.lower (by decide)) g.det,
    g.first.vac (g.above_cut ht) hc, zero_smul]
  simp

end Flat

lemma Ready.flat (r : Ready D z) : ∀ᶠ y in 𝓝 (D.b z), Flat D y := by
  have h := r.first
  rw [← r.eq] at h
  filter_upwards [r.reg.continuousAt.eventually h, r.reg.ev (by decide),
    ev_jac_det (r.reg.lower (by decide)) r.det, r.clock.eventuallyEq_nhds] with y a b c d
  exact ⟨a, b, c, d⟩

lemma Second.einstein {y} (h : Second D y) (ht : D.t ≤ y 0) : Einstein 0 D.h y :=
  (h.vac ht).trans (zero_smul ..).symm

lemma slice_data {x} (s : D.Slice x)
    (g : Flat D (X.cons D.t x)) (h : Second D (X.cons D.t x))
    (hd : 0 < D.depth (X.cons D.t x)) :
    data D.flat D.t x = data D.h D.t x := by
  have hc := (g.above (X.cons_zero ..).ge).mpr hd.le
  have he : 0 ≤ D.e (X.cons D.t x) := by
    rw [← sign_nonneg_iff, ← s.sign, sign_nonneg_iff]
    exact hd.le
  have ht := (g.temp hc).temporal
  rw [← induced_cons ht, ← induced_cons h.temporal.temporal, ← s.data he]
  exact (induced_postcomp (g.reg.lower (by decide)) (smooth_cons D.t).contDiffAt
    (g.first.metric.lower (by decide)) ht (g.first.oriented hc)
    .rfl (fun v => (g.future hc v).mp) (pullMetric_cons_pos ht)).symm

/-! ### Applying local uniqueness -/

variable {x : X 3} {A A' : Harm}

structure Center (D : Cut) (A A' : Harm) (x : X 3) : Prop where
  pair : Pair (rank 80) D.flat D.h D.t A A' x
  flat : ∀ᶠ y in 𝓝 (X.cons D.t x), Flat D y
  second : ∀ᶠ y in 𝓝 (X.cons D.t x), D.Second y
  slice : ∀ᶠ w in 𝓝 x, D.Slice w
  mem : X.cons D.t x ∈ D.r

namespace Center

variable (b : Center D A A' x)
include b

local notation "p" => (X.cons D.t x)
local notation "B" => (bridge A A')

lemma fixed : B p = p := b.pair.fixed.self_of_nhds

lemma tendsto : Tendsto B (𝓝 p) (𝓝 p) := by
  simpa only [ContinuousAt, b.fixed] using b.pair.reg.continuousAt

/-- At the null edge, footprint uniqueness and matching. At positive gap
we just need ordinary geometric uniqueness etc. -/
lemma edge :
    ∀ᶠ y in 𝓝 p, D.t ≤ y 0 →
      sign (D.depth (B y)) = sign (D.e y) ∧
      (0 ≤ D.e y → Loc.Iso D.h D.flat B y) := by
  have g := b.flat.self_of_nhds
  have h := b.second.self_of_nhds
  obtain ⟨ht, he⟩ := h.region.mp b.mem
  have s : sign (D.depth p) = sign (D.e p) := b.slice.self_of_nhds.sign
  have c := cons_cont (x := x) (t := D.t)
  have m := (b.slice.and (c.eventually (b.flat.and b.second))).mono
    fun _ k => slice_data k.1 k.2.1 k.2.2
  rcases he.eq_or_lt with he | he
  · refine b.pair.edge ⟨ht, ?_, g.gap, b.flat.mono fun _ f => f.null⟩
      ⟨ht, he.symm, h.gap, b.second.mono fun _ f => f.null⟩
      (b.flat.mono fun _ f => f.vac) (b.second.mono fun _ f => f.einstein) m
      (b.slice.mono fun _ k => k.sign)
    rw [← sign_eq_zero_iff, s, sign_eq_zero_iff, ← he]
  have ep := h.gap.continuousAt.eventually (lt_mem_nhds he)
  have dp := g.gap.continuousAt.eventually (lt_mem_nhds (show 0 < D.depth p by
    rwa [← sign_eq_one_iff, s, sign_eq_one_iff]))
  have iso := b.pair.future
    (((b.flat.and b.second).and dp).mono fun _ k t => ⟨k.1.1.vac t k.2, k.1.2.einstein t⟩)
    ((m.and (c.eventually dp)).mono fun _ k => k.1 k.2)
  filter_upwards [iso, ep, b.tendsto.eventually dp] with y i e d
  exact fun t => ⟨(sign_eq_one_iff.mpr d).trans (sign_eq_one_iff.mpr e).symm, fun _ => i t⟩

-- At the slice use color agreement (`compare`). Above the slice,
-- null edge matching gives the result: edge ↔ edge, blank ↔ blank.

/-- The flattened bridge fits the seam and preserves color. -/
lemma fits (hb : D.b z = p) (ha : D.Γ p = D.a z) :
    Fits D (D.Γ ∘ B) z where
  seam := by rw [hb, Function.comp_apply, b.fixed, ha]
  reg := by
    rw [hb]
    refine CAt.chain (k := 41) (f := B) (g := D.Γ) ?_ (b.pair.reg.lower (by decide : 41 ≤ rank 80))
    rw [b.fixed]
    exact b.flat.self_of_nhds.reg.lower (by decide)
  det := by
    have g := b.flat.self_of_nhds
    obtain ⟨t, e⟩ := b.second.self_of_nhds.region.mp b.mem
    rw [hb, jac_comp _ (b.pair.reg.diff (by decide)), b.fixed, Mat.det_mm]
    · exact mul_ne_zero g.det ((b.edge.self_of_nhds t).2 e).det
    · rw [b.fixed]
      exact g.reg.diff (by decide)
  near := by
    rw [hb]
    filter_upwards [b.edge, b.tendsto.eventually b.flat, b.second, b.pair.side,
      b.pair.reg.ev (by decide), tail_tendsto.eventually (b.pair.fixed.and b.slice)]
      with y r g h s cr l
    have cut : 0 ≤ D.σ (D.Γ (B y)) ↔ D.t ≤ y 0 := by rw [g.clock_eq, sub_nonneg, s.1]
    have mem (t : D.t ≤ y 0) : D.Γ (B y) ∈ D.c ↔ 0 ≤ D.e y := by
      rw [g.above (s.1.mpr t), ← sign_nonneg_iff, (r t).1, sign_nonneg_iff]
    constructor
    · rw [h.region, Function.comp_apply, cut, and_comm]
      exact and_congr_left fun t => (mem t).symm
    intro hy
    obtain ⟨t, e⟩ := h.region.mp hy
    have c := (mem t).mpr e
    have i := (r t).2 e
    refine ⟨?_, ?_, ?_⟩
    · rw [Function.comp_apply]
      rcases t.eq_or_lt with t0 | lt
      · have ey := cons_tail_of t0.symm
        have k := l.2.color
        have f := l.1
        rw [ey] at k f
        rw [f]
        exact k e
      · rw [h.hue lt hy, g.first.hue (by rw [g.clock_eq, sub_pos, s.2]; exact lt) c]
        change hue (D.depth _) = _
        have iff0 : D.depth (B y) = 0 ↔ D.e y = 0 := by
          rw [← sign_eq_zero_iff, (r t).1, sign_eq_zero_iff]
        simp only [hue, iff0]
    · rw [pullMetric_comp _ (g.reg.diff (by decide)) (cr.diff (by decide))]
      exact i.pull
    · intro v hv
      rw [jac_comp (g.reg.diff (by decide)) (cr.diff (by decide)), Mat.mm_mv]
      exact (g.future c _).mp ((i.future v).mpr hv)

end Center

/-- Harmonic coordinates across the slice give the *same* comparison
map for all seam points. Thus we get coherent seam models. -/
theorem Sound.joint (h : Sound D) : Joint D.L D.R D.C id D.u D.a D.b := by
  obtain ⟨A, A', m⟩ := pair (N := 80) (by decide) D.flat D.h D.t
  refine h.joint_of_fits (f := D.Γ ∘ bridge A A') (fun z hz => ?_)
  have r := h.ready z hz
  have e := cons_tail_of r.slice
  have hc : D.Γ (D.b z) ∈ D.c := by
    rw [r.eq]
    exact (r.first.self_of_nhds.earlier (h.emb_a.maps hz)).1
  have p : Center D A A' (D.b z).tail :=
    ⟨m _ (by rw [e]; exact r.flat.self_of_nhds.temp hc)
         (by rw [e]; exact r.second.self_of_nhds.temporal),
      by rw [e]; exact r.flat,
      by rw [e]; exact r.second, r.compare,
      by rw [e]; exact h.emb_b.maps hz⟩
  exact p.fits e.symm (by rw [e, r.eq])

end Cut

/-! ## Promises on coordinate pieces -/

variable {s : Set (X 4)} {g : Field4} {τ : X 4 → X 4} {k : X 4 → Color}
  {p : X 4} {G : Goal}

lemma basic (hs : (coord s g τ).Regular 40) (hl : (coord s g τ).LC) :
    Basic (box s g k τ) :=
  ⟨hs, (by change SecondCountableTopology s; infer_instance), hl.locallyCompactSpace⟩

lemma ok_blank (h : ∀ᶠ y in 𝓝 p, y ∈ s ∧ k y = .blank) : Ok G (box s g k τ) p :=
  .blank h.self_of_nhds.2 (interior_euclid.mpr <| mem_interior_iff_mem_nhds.mpr
      (h.mono fun _ h => h.1))
    ((h.mono fun _ h => h.2).filter_mono nhdsWithin_le_nhds)

lemma ok_hue (hs : (coord s g τ).Regular 40) (hp : p ∈ s)
    {d : X 4 → ℝ} (hd : CAt 41 d p)
    (h : ∀ᶠ y in 𝓝 p, (y ∈ s ↔ 0 ≤ d y) ∧ (y ∈ s → k y = hue (d y)) ∧
      (d y = 0 → NullDeriv g (τ y) d y))
    (a : d p = 0 → Access G (box s g k τ) p) :
    Ok G (box s g k τ) p := by
  rcases (h.self_of_nhds.1.mp hp).eq_or_lt with e | e
  · have ke : k p = .edge := by rw [h.self_of_nhds.2.1 hp, hue_edge]; exact e.symm
    apply Ok.edge ke _ _ (a e.symm)
    · have iff : ∀ᶠ y in 𝓝[s] p, y ∈ (box s g k τ).edge ↔ d y = 0 := by
        filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy m
        change (_ ∧ k y = .edge) ↔ _
        rw [hy.2.1 m, hue_edge, and_iff_right (show y ∈ (box s g k τ).pts from m)]
      refine edgeAt_coord hs hp ⟨hp, ke⟩ hd ?_ (h.mono fun _ hy => hy.1) iff
      filter_upwards [iff, h.filter_mono nhdsWithin_le_nhds] with y i hy
      exact fun m => hy.2.2 (i.mp m)
    · filter_upwards [h.filter_mono nhdsWithin_le_nhds] with y hy
      rintro ⟨m, _, (he : k y = _)⟩
      rw [hy.2.1 m] at he
      exact hue_not_foot _ _ he
  · refine ok_blank ?_
    filter_upwards [h, hd.continuousAt.eventually (lt_mem_nhds e)] with y hy (e' : 0 < d y)
    have m := hy.1.mpr e'.le
    exact ⟨m, by rw [hy.2.1 m, hue, ite_eq_right e'.ne']⟩

lemma pull_eq {v : CData (X 3)} {a b : X 3 → X 3} {x}
    (e : a =ᶠ[𝓝 x] b) : (v.pull a).eval x = (v.pull b).eval x := by
  simp only [CData.eval, CData.pull, pullMetric, jac_congr e, e.eq_of_nhds]

lemma inverse40 {x : X 3} {l : X 3 → X 3}
    (hl : CAt 40 l x) (hd : (jac l x).det ≠ 0) :
    ∃ f, CAt 40 f (l x) ∧ (jac f (l x)).det ≠ 0 ∧ f (l x) = x ∧
      l ∘ f =ᶠ[𝓝 (l x)] id := by
  have cn : CNearAt 40 l univ x := .of_cAt hl (by decide)
  have d : (eJac univ l x).det ≠ 0 := by
    rwa [eJac_of_cAt thick_univ trivial (hl.lower (by decide))]
  obtain ⟨f, h⟩ := cn.exists_inverse thick_univ trivial (Mat.mv_injective d) (by decide)
  rw [nhdsWithin_univ] at h
  obtain ⟨e, hf⟩ := h.self_of_nhds
  refine ⟨f, hf, ?_, e, ?_⟩
  · refine Mat.det_ne_of_right_inv (B := jac l x) ?_
    have he : f ∘ l =ᶠ[𝓝 x] id := h.mono fun _ a => a.1
    rw [← jac_comp (hf.diff (by decide)) (hl.diff (by decide)), jac_congr he, jac_id]
  · rw [← (cn.of_le (by decide)).map_nhds thick_univ trivial d univ_mem]
    exact eventually_map.mpr (h.mono fun y hy => congrArg l hy.1)

/-- Transfer the initial data promise to a coordinate face.
Here we label points of the face via a coordinate diffeomorphism `l`;
the marking is obtained by inverting it. -/
lemma ok_foot (hs : (coord s g τ).Regular 40)
    (x : X 3) (l : X 3 → X 3) (hl : CAt 40 l x) (hd : (jac l x).det ≠ 0)
    (hg : MetricAt 1 g (X.cons 0 x))
    (ht : StableAttractors.IsTime (g (X.cons 0 x)) (τ (X.cons 0 x)) dtCov)
    (h : ∀ᶠ y in 𝓝 (X.cons 0 x), (y ∈ s ↔ 0 ≤ y 0) ∧
      (y ∈ s → k y = if y 0 = 0 then .foot (l y.tail) else .blank))
    (data : ∀ v, G.data v → (v.pull l).eval x = (induced (X.cons 0) g τ).eval x) :
    Ok G (box s g k τ) (X.cons 0 x) := by
  have Z := X.cons_zero (0 : ℝ) x
  have hp := h.self_of_nhds.1.mpr Z.ge
  have tag : k (X.cons 0 x) = .foot (l x) := by
    rw [h.self_of_nhds.2 hp, ite_eq_left Z, X.tail_cons]
  have ho := hs.oriented _ hp
  have h1 := h.filter_mono (nhdsWithin_le_nhds (s := s))
  refine .foot _ tag ?_ ?_ ?_
  · let L : X 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
    refine baseAt_coord (hs.of_le (by decide)) hp ⟨hp, _, tag⟩
      L.contDiff.contDiffAt ?_ (h.mono fun _ a => a.1) ?_
    · intro v hv vn
      rw [L.fderiv]
      simpa [dtCov, L] using ho.isTime_iff.mp ht v hv vn
    · filter_upwards [h1, self_mem_nhdsWithin] with y a m
      change (y ∈ s ∧ ∃ z, k y = .foot z) ↔ y 0 = 0
      by_cases e : y 0 = 0 <;> simp [a.2 m, e, m]
  · filter_upwards [h1] with y a
    rintro ⟨m, (e : k y = _)⟩
    rw [a.2 m] at e
    split at e <;> cases e

  -- Local marking patch. Factor the embedding through the horizontal slice.
  intro v hv
  obtain ⟨f, hf, df, ef, r⟩ := inverse40 hl hd
  let m := X.cons 0 ∘ f
  have cc : CAt 40 (X.cons 0) (f (l x)) := (smooth_cons _).contDiffAt
  have cm : CAt 40 m (l x) := cc.comp _ hf
  have em : m (l x) = X.cons 0 x := congrArg (X.cons 0) ef
  have pm : ∀ᶠ y in 𝓝 (l x), m y ∈ s ∧ k (m y) = .foot y := by
    have tend : Tendsto m (𝓝 (l x)) (𝓝 (X.cons 0 x)) := em ▸ cm.continuousAt
    filter_upwards [tend.eventually h, r] with y a e
    have z : m y 0 = 0 := X.cons_zero ..
    have p := a.1.mpr z.ge
    exact ⟨p, by rw [a.2 p, ite_eq_left z, show (m y).tail = f y from X.tail_cons ..,
      show l (f y) = y from e]⟩
  have mp : ∀ᶠ y in 𝓝[univ] (l x), m y ∈ s :=
    (pm.mono fun _ a => a.1).filter_mono nhdsWithin_le_nhds
  have pos : (pullMetric (X.cons 0) g (f (l x))).PosDef := by
    rw [ef]
    exact pullMetric_cons_pos (ho.oriented ht)
  have pos' : (pullMetric m g (l x)).PosDef := by
    unfold m
    rw [pullMetric_comp g (cc.diff (by decide)) (hf.diff (by decide))]
    exact pos.pull df
  refine ⟨m, em, ?_, pm.mono (fun _ a => a.2), ?_, ?_, ?_⟩
  · exact (mapAt_to_euclid (good_domain 40) trivial).mpr
      ⟨mp, (funcAt_euclid (mem_univ (l x))).mpr (.of_cAt cm (by decide))⟩
  · intro A hA
    have t : Tendsto X.tail (𝓝[s] (X.cons 0 x)) (𝓝 x) :=
      tail_tendsto.mono_left nhdsWithin_le_nhds
    filter_upwards [t (hl.continuousAt hA), h1, self_mem_nhdsWithin] with y ya a my
    intro z (e : k y = _)
    rw [a.2 my] at e
    split at e <;> cases e
    exact ya
  · exact (spacelikeAt_coord thick_univ trivial (em.symm ▸ hp)
      (cm.lower (by decide))).mpr pos'
  · refine (induced_coord thick_univ trivial mp (cm.lower (by decide))
      (hs.of_le (by decide)) (by rw [em]; exact hg) pos').trans ?_
    unfold m
    have ve : (induced (X.cons 0) g τ).eval (f (l x)) = (v.pull l).eval (f (l x)) := by
      rw [ef, data v hv]
    rw [induced_precomp (hf.lower (by decide)) df (cc.lower (by decide))
      (by rw [ef]; exact hg) (by rw [ef]; exact ho) pos,
      CData.pull_congr ve, ← CData.pull_comp v (hf.diff (by decide))
        (by rw [ef]; exact hl.diff (by decide)), pull_eq r, CData.pull_id]

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Stitch
