module

public import OAI.AlgebraicTopology.VanKampen.TransportGrid

namespace OAI

@[expose] public section

/-!
# Fundamental group of a star

A star of open sets with possible multiple edges to each satellite. The sets interpolating the
edges will be disjoint components of the intersections. We give the universal mapping property
in groups, with specified base paths (see `OAI.AlgebraicTopology.VanKampen.UniversalProperty`).
-/

noncomputable section
namespace AlgebraicTopology.VanKampen

open Set
open MulAut (conj)
open scoped unitInterval Function
variable {X ι κ G : Type*} [TopologicalSpace X] [Group G]

structure StarCover (ι κ X : Type*) [TopologicalSpace X] where
  U : Set X
  V : ι → Set X
  E : ι → κ → Set X
  center : U
  sideBasepoint : ∀ i, V i
  overlapBasepoint : ∀ i j, E i j
  overlap_subset_left : ∀ i j, E i j ⊆ U
  overlap_subset_right : ∀ i j, E i j ⊆ V i
  common : ∀ {x i}, x ∈ U → x ∈ V i → ∃ j, x ∈ E i j
  cover : ∀ x, x ∈ U ∨ ∃ i, x ∈ V i
  disjoint_sides : Pairwise (Disjoint on V)
  disjoint_overlaps : ∀ i, Pairwise (Disjoint on (E i))
  openU : IsOpen U
  openV : ∀ i, IsOpen (V i)
  openE : ∀ i j, IsOpen (E i j)
  connU : PathConnectedSpace U
  connV : ∀ i, PathConnectedSpace (V i)
  connE : ∀ i j, PathConnectedSpace (E i j)
  preferred : κ
  leftPath : ∀ i j, Arrow center (Set.inclusion (overlap_subset_left i j) (overlapBasepoint i j))
  rightPath : ∀ i j, Arrow (sideBasepoint i) (Set.inclusion (overlap_subset_right i j) (overlapBasepoint i j))

namespace StarCover
attribute [instance] connU connV connE

variable (P : StarCover ι κ X)

abbrev leftInclusion (i j) := ContinuousMap.inclusion (P.overlap_subset_left i j)
abbrev rightInclusion (i j) := ContinuousMap.inclusion (P.overlap_subset_right i j)

abbrev basepoint := P.center.val
abbrev sidePoint (i) := (P.sideBasepoint i).val

def connectingPath (i : ι) (j : κ) : Arrow P.basepoint (P.sidePoint i) :=
  (P.leftPath i j).map (into P.U) ▷ ((P.rightPath i j).map (into (P.V i))).symm

-- `connected` not an instance since P isn't determined by X
include P in
lemma connected : PathConnectedSpace X := by
  have join (x : X) : Joined P.basepoint x := by
    rcases P.cover x with hx | ⟨i, hi⟩
    · exact ⟨(PathConnectedSpace.somePath P.center ⟨x, hx⟩).map (into P.U).continuous⟩
    have vv : Arrow P.basepoint x := P.connectingPath i P.preferred ▷ Path.Homotopic.Quotient.map
      (Transport.normalizedPathClass (P.sideBasepoint i) ⟨x, hi⟩) (into (P.V i))
    exact ⟨(_root_.Quotient.out vv)⟩
  exact ⟨⟨P.basepoint⟩, fun x y => (join x).symm.trans (join y)⟩

abbrev CenterGroup := Loops P.U P.center
abbrev SideGroup (i) := Loops (P.V i) (P.sideBasepoint i)
abbrev OverlapGroup (i j) := Loops (P.E i j) (P.overlapBasepoint i j)

def left (i j) : P.OverlapGroup i j →* P.CenterGroup :=
    mapBasedLoops (P.leftInclusion i j) (P.leftPath i j)
def right (i j) : P.OverlapGroup i j →* P.SideGroup i :=
    mapBasedLoops (P.rightInclusion i j) (P.rightPath i j)

def fromU : P.CenterGroup →* Loops X P.basepoint := mapBasedLoops (into P.U) (.refl P.basepoint)
def fromV (i) : P.SideGroup i →* Loops X P.basepoint :=
    mapBasedLoops (into (P.V i)) (P.connectingPath i P.preferred)

lemma bridge_map {i j} {x y : P.E i j} (p : Arrow x y) :
    (p.map (P.rightInclusion i j)).map (into (P.V i)) = (p.map (P.leftInclusion i j)).map (into P.U) := by
  rw [← Path.Homotopic.Quotient.map_comp, ← Path.Homotopic.Quotient.map_comp]; rfl

/-- Go out on the given leg and back on the preferred one. -/
def stableLetter (i : ι) (j : κ) : Loops X P.basepoint :=
    toLoop (P.connectingPath i j ▷ (P.connectingPath i P.preferred).symm)

@[simp] lemma stableLetter_preferred (i) : P.stableLetter i P.preferred = 1 := by simp [stableLetter]

set_option backward.isDefEq.respectTransparency false in
lemma fromV_connectingPath (i j p) : conj (P.stableLetter i j) (P.fromV i p) = mapBasedLoops
    (into (P.V i)) (P.connectingPath i j) p := by
  apply toPathClass_injective
  simp only [MulAut.conj_apply, toPathClass_mul, toPathClass_inv, toPathClass_toLoop, stableLetter, fromV]
  simp

set_option backward.isDefEq.respectTransparency false in
lemma compat (i j p) : P.fromU (P.left i j p) = conj (P.stableLetter i j)
    (P.fromV i (P.right i j p)) := by
  rw [P.fromV_connectingPath]
  apply toPathClass_injective
  simp [fromU, left, right, connectingPath, bridge_map]

/-! Agreement of transports on overlaps. -/

lemma overlap_unique {i j j' x} (h : x ∈ P.E i j) (k : x ∈ P.E i j') : j = j' := by
  by_contra e
  exact Set.disjoint_left.mp (P.disjoint_overlaps i e) h k

lemma side_unique {i i' x} (h : x ∈ P.V i) (k : x ∈ P.V i') : i = i' := by
  by_contra e
  exact Set.disjoint_left.mp (P.disjoint_sides e) h k

lemma overlap_path (p : C(I, X)) {i} (u : ∀ t, p t ∈ P.U) (v : ∀ t, p t ∈ P.V i) :
    ∃ j, ∀ t, p t ∈ P.E i j := by
  obtain ⟨j, h⟩ := P.common (u 0) (v 0)
  let W (j : κ) := p ⁻¹' P.E i j
  have e : (W j)ᶜ = ⋃ j' : {j' // j ≠ j'}, W j'.val := by
    ext x; constructor
    · intro hx
      obtain ⟨j', k⟩ := P.common (u x) (v x)
      have ht : j ≠ j' := by rintro rfl; exact hx k
      exact mem_iUnion.mpr ⟨⟨j', ht⟩, k⟩
    · intro hx y
      obtain ⟨j', ht⟩ := mem_iUnion.mp hx
      exact j'.property (P.overlap_unique y ht)
  have cl : IsClopen (W j) := by
    refine ⟨isOpen_compl_iff.mp ?_, (P.openE _ _).preimage p.continuous⟩
    rw [e]; exact isOpen_iUnion (fun _ => (P.openE _ _).preimage p.continuous)
  have eq := cl.eq_univ (show (W j).Nonempty from ⟨0, h⟩)
  exact ⟨j, fun t => show t ∈ W j from eq.symm ▸ Set.mem_univ _⟩

/-- Transport agrees on an edge if its *whole pullback* to the overlap is equal (not just the one
basepointed homomorphism). -/
def AgreesOnOverlaps (S : Transport P.U G) (T : ∀ i, Transport (P.V i) G) : Prop :=
  ∀ i j, S.pull (P.leftInclusion i j) = (T i).pull (P.rightInclusion i j)

-- apply TransportCover.descent via Option ι

def piece : Option ι → Set X
  | none => P.U
  | some i => P.V i

def localTransport (S : Transport P.U G) (T : ∀ i, Transport (P.V i) G) :
    ∀ i : Option ι, Transport (P.piece i) G
  | none => S
  | some i => T i

lemma grid_agreesOnOverlaps (S : Transport P.U G) (T : ∀ i, Transport (P.V i) G)
    (w : P.AgreesOnOverlaps S T) :
    VanKampen.AgreesOnOverlaps (P.localTransport S T) := by
  have st (i : ι) {a b : P.U} {c d : P.V i} (p : Path a b) (q : Path c d)
      (h : ∀ t, (p t).val = (q t).val) : S.path p = (T i).path q := by
    let R := p.map (into P.U).continuous
    have hv (t : I) : R.toContinuousMap t ∈ P.V i := by
      change (p t).val ∈ _; rw [h]; exact (q t).property
    obtain ⟨j, hj⟩ := P.overlap_path R.toContinuousMap (fun t => (p t).property) hv
    let r := restrictPath R (P.E i j) hj
    calc
      S.path p = (S.pull (P.leftInclusion i j)).path r := by
        rw [Transport.path_pull]; apply S.path_congr; intro; rfl
      _ = (T i).path q := by
        rw [w, Transport.path_pull]; apply (T i).path_congr; intro t; exact Subtype.ext (h t)
  rintro (_ | i) (_ | j) a b c d p q h
  · apply S.path_congr; exact fun t => Subtype.ext (h t)
  · exact st j p q h
  · exact (st i q p (fun t => (h t).symm)).symm
  · have eq : i = j := P.side_unique (show (p 0).val ∈ P.V i from (p 0).property) (by
      rw [h]; exact (q 0).property)
    subst j
    apply (T i).path_congr; exact fun t => Subtype.ext (h t)

lemma grid (S : Transport P.U G) (T : ∀ i, Transport (P.V i) G) (w : P.AgreesOnOverlaps S T) :
    TransportCover (P.localTransport S T) where
  isOpen i := by cases i; exacts [P.openU, P.openV _]
  cover x := (P.cover x).elim (fun h => ⟨none, h⟩) (by rintro ⟨i, hi⟩; exact ⟨some i, hi⟩)
  agrees := P.grid_agreesOnOverlaps S T w

lemma transports_agree (S T : Transport X G)
    (u : S.pull (into P.U) = T.pull (into P.U))
    (v : ∀ i, S.pull (into (P.V i)) = T.pull (into (P.V i))) : S = T := by
  let U := T.pull (into P.U); let V (i : ι) := T.pull (into (P.V i))
  have w : P.AgreesOnOverlaps U V := by
    intro i j; apply Transport.ext; intro _ _ p; exact congrArg _ (P.bridge_map p).symm -- implicit
  apply (P.grid _ _ w).descent.unique
  · intro i; cases i; exacts [u, v _]
  · rintro (_ | i) <;> rfl

end StarCover
end AlgebraicTopology.VanKampen

end

end

end OAI
