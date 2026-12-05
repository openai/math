module

public import OAI.DifferentialTopology.Handles.TorusDisks

/-! A criterion for constructing disjoint towers from the paired collars on corner tori. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {V : Set complexTwoSpace} {I : Type}[Finite I]
def collarUnion (a : I → Collar V) : Set complexTwoSpace :=⋃i, (a i).support

/-- Conditions on the ambient open set and the family of attaching collars. -/
structure AmbientTowerDomain (a : I → Collar V) : Prop where
 openDomain : IsOpen V
 inessential : InessentialIn V V
 disjoint : Pairwise (Disjoint on fun i => (a i).support)
 admitsCornerTori :∀ W, collarUnion a ⊆ W → (∃ K ⊆ V, IsCompact K ∧ W ⊆ collarUnion a ∪ K) →
     IsOpen (V\W)→LiftsMeridians (V\W) V →
     (∀ i, (a i).interiorSupport ⊆ regularLocus W) →
   ∀{L},IsCompact L→L⊆V→∀{J:Type}[Finite J], ∀m:J→I,
    ∃ D : J → twoTorus → complexTwoSpace, TorusFillings V W D ∧
       ∀ j, torusCenter (D j) ∈ (a (m j)).interiorSupport ∧ Disjoint (torusImage (D j)) L

variable {a : I → Collar V}

namespace TowerFamily
variable {G : TowerFamily I V}
def HasCollars (G : TowerFamily I V) (a : I → Collar V) : Prop :=∀ i, (G i).collar = a i
omit [Finite I] in lemma HasCollars.collarUnion_subset (u : G.HasCollars a) : collarUnion a ⊆ G.support := iUnion_mono fun i => u i ▸ (G i).collarAgreement

lemma HasCollars.covered_by_collar_and_compact (u : G.HasCollars a) :
    ∃ K ⊆ V, IsCompact K ∧ G.support ⊆ collarUnion a ∪ K := by
 refine ⟨⋃i, (G i).tower.support, iUnion_subset fun i => (G i).image.trans (G i).support_subset_ambient,
     isCompact_iUnion (fun _ => Tower.compact_support _), iUnion_subset ?_⟩
 intro i
 refine union_subset_union ?_ (subset_iUnion (fun i => (G i).tower.support) i)
 rw[u i]; exact subset_iUnion (fun i => (a i).support) i
variable {d : G.Terminal → ambientSelfMap}

lemma HasCollars.exists_terminalDisks_with_meridian_lifts (u : G.HasCollars a)
    (p : AmbientTowerDomain a) (b : G.TerminalDisks d)
   (y : LiftsMeridians (V\G.support) V) :
   ∃ g, G.TerminalDisks g ∧ LiftsMeridians (V\G.cappedSupport g) V := by
 obtain ⟨D, x, w⟩ := p.admitsCornerTori G.support u.collarUnion_subset u.covered_by_collar_and_compact (G.proper p.openDomain) y
   (fun i => u i ▸ b.disjoint.propagates.collar_subset_regularLocus i) b.compact_support b.sub id

 obtain ⟨g, K, c, t, _, k⟩ := x.exists_meridianSupports_avoiding_disks b.genericDisks b.edges (fun i => (w i).2)
 have m := b.update t Subset.rfl c
 refine ⟨g, m, m.propagates.pulls p.openDomain (m.proper p.openDomain) m.support_subset_ambient fun i =>
   ⟨_,?_, (u i).symm ▸ show torusCenter (D i) ∈ (a i).interiorSupport from (w i).1⟩⟩
 have a := (k i).1.transfer (U := G.cappedSupport g) <| show AgreeNear (K i) G.support _ from
   fun _ x => (m.compact_support.isClosed.isOpen_compl.eventually_mem (disjoint_left.mp (k i).2 x)).mono
      fun _ n => or_iff_left n
 exact a.trivialMeridian p.openDomain a.inessentialNeighborhood.subset_ambient

def emptyObstacles : Set (Set complexTwoSpace) := {∅}
lemma TerminalDisks.supportConditions_cappedSupport (p : G.TerminalDisks d) (o : IsOpen V) :
    SupportConditions V (G.cappedSupport d) emptyObstacles :=
   ⟨o, p.support_subset_ambient, p.proper o, by simpa [emptyObstacles], by simp [emptyObstacles]⟩

lemma HasCollars.finiteDisjointSupports (u : G.HasCollars a) (p : AmbientTowerDomain a)
    (b : G.TerminalDisks d)
   (y : LiftsMeridians (V\G.cappedSupport d) V) :
   HasFiniteDisjointSupports V (G.cappedSupport d) emptyObstacles (regularLocus (G.cappedSupport d)) := by
 apply b.propagates.supports_of_distinct_representatives (b.supportConditions_cappedSupport p.openDomain)
 intro J j i
 obtain ⟨L, k, n, r⟩ := u.covered_by_collar_and_compact
 obtain ⟨D, x, m⟩ := p.admitsCornerTori (G.cappedSupport d) (u.collarUnion_subset.trans subset_union_left)
   ⟨_, union_subset k b.sub, n.union b.compact_support, union_assoc .. ▸ union_subset_union r Subset.rfl⟩
   (b.proper p.openDomain) y (fun i => u i ▸ b.propagates.collar_subset_regularLocus i)
      isCompact_empty (empty_subset _) i
 obtain ⟨K, b, t⟩ := x.exists_disjoint_meridianSupports
 obtain ⟨l, g⟩ := exists_injective_supported t b (show ∅ ∈ emptyObstacles from rfl) (fun _ => disjoint_empty _)
 exact ⟨_, l, fun j => u _ ▸ (m j).1, g⟩

lemma extend_tower_levels
    (k : List StageType) (u : G.HasCollars a) (p : AmbientTowerDomain a)
    (g : ExteriorCondition G ∅)
    (y :∀ i, (G i).tower.HasLevels k)
    (l : List StageType) :
   ∃ R : TowerFamily I V, R.HasCollars a ∧ R.ExteriorCondition ∅ ∧ ∀ i, (R i).tower.HasLevels (k++l) := by
 induction l generalizing G k with
 | nil => exact ⟨_, u, g, by simpa⟩
 | cons j l ih =>
   obtain ⟨_, b, _⟩ := g.exists_diskFamily_disjoint p.openDomain
   obtain ⟨_, b, v⟩ := u.exists_terminalDisks_with_meridian_lifts p b (by simpa using g.liftsTransport)
   obtain ⟨Y, z, d, c, f, h⟩ := b.exists_resolved_family g.inessential (b.supportConditions_cappedSupport p.openDomain) (u.finiteDisjointSupports p b v)
     (fun _ e => (mem_singleton_iff.mp e).symm ▸ by
       rw [sdiff_empty]; exact ⟨Subset.rfl, fun _ _ => id⟩) j
   simpa [List.append_assoc] using ih (G := c.extend) (k := k++[j]) u (mem_singleton_iff.mp z ▸ h)
      (fun i => c.grade i (y i) f)

end TowerFamily

theorem AmbientTowerDomain.exists_tower_family (p : AmbientTowerDomain a) (l : List StageType) :
    ∃ R : TowerFamily I V, R.HasCollars a ∧ R.PairwiseDisjoint ∧ ∀ i, (R i).tower.HasLevels l := by
 let G : TowerFamily I V := fun i => (a i).terminalTower
 have m i : (G i).tower.HasLevels [] := by simp [G, Collar.terminalTower]

 have w i : (G i).support = (a i).support := by rw[CollaredTower.support_eq]; simp [G, Collar.terminalTower]
 have b : G.PairwiseDisjoint := fun i j n => by dsimp only; rw[w, w]; exact p.disjoint n
 have s : G.ExteriorCondition ∅ := ⟨b, by simpa using p.openDomain,
      disjoint_empty _, fun _ y _ => ⟨_, p.openDomain, y.trans G.support_subset_ambient, Subset.rfl, p.inessential⟩, by
        simpa using b.loose p.openDomain (G.proper p.openDomain) G.support_subset_ambient m⟩
 obtain ⟨R, k, v, f⟩ := TowerFamily.extend_tower_levels _ (fun _ => rfl) p s m l
 exact ⟨_, k, v.disjoint, f⟩

end DifferentialTopology.Handles

end

end

end OAI
