import OAI.Geometry.DifferentialTopology.Surgery.GluingStages

/-!
Build a grope recursively by attaching further stages at the free tips. Compatibility and
disjointness of the grafts give an embedded grope.
-/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

inductive Grope
| leaf (g:FramedLoop)
| attach {m:StageKind} (r:GropeStage m) (kid:r.FreeTip→Grope)
namespace Grope

def root : Grope→FramedLoop
| .leaf g=>g
| .attach r _=>r.surface.root

def TipIndex : Grope→Type
| .leaf _=>Unit
| .attach r h=>Σi:r.FreeTip,(h i).TipIndex

def boundaryAt(x : Grope) : x.TipIndex→FramedLoop :=
 match x with
 | .leaf g=>fun _=>g
 | .attach _ h=>fun i=>(h i.1).boundaryAt i.2

instance finite(x : Grope) : Finite x.TipIndex := by
 induction x with
 | leaf =>exact inferInstanceAs (Finite Unit)
 | attach r h _=>exact inferInstanceAs (Finite (Σi:r.FreeTip,(h i).TipIndex))

def HasStages : Grope→List StageKind→Prop
| .leaf _=>fun l=>l=[]
| @attach m _ h=>fun l=>∃k,l=m::k ∧ ∀i,HasStages (h i) k

variable {m : StageKind} {r : GropeStage m} {h : r.FreeTip→Grope} {x : Grope}
variable {w : List StageKind} {l : StageKind} {g : FramedLoop} {i : r.FreeTip}

attribute [simp] root

@[simp] lemma hasStages_leaf : HasStages (.leaf g) w ↔ w=[] := Iff.rfl

@[simp] lemma hasStages_attach :
    HasStages (.attach r h) (l::w) ↔ m = l ∧ ∀i, HasStages (h i) w := by
 rw[HasStages];simp [eq_comm]

@[simp] lemma hasStages_void:¬HasStages (.attach r h) [] := by simp [HasStages]

lemma eq_leaf(d : x.HasStages []) : x = leaf x.root := by cases x <;>simp_all

lemma exists_firstStage (d : x.HasStages (l::w)) : ∃(r : GropeStage l)(h : r.FreeTip→Grope),
   x = attach r h ∧ ∀i, (h i).HasStages w := by
 cases x with
 | leaf=>simp at d
 | attach r h=>
   obtain ⟨rfl, k⟩ := hasStages_attach.mp d;exact ⟨_, _, rfl, k⟩

def support : Grope→Set ComplexPlanePair
| leaf g=>g.image
| attach r h=>r.support∪⋃i,(h i).support

/-- The support with the root curve removed. -/
def offRoot (x : Grope) := x.support\x.root.image

@[simp] lemma offRoot_leaf : (leaf g).offRoot=∅:=by simp[offRoot, support]

lemma stage_subset (h : r.FreeTip→Grope) : r.support ⊆ (attach r h).support := subset_union_left

lemma branch_subset(h:r.FreeTip→Grope)(i): (h i).support⊆ (attach r h).support:=fun _ s=>Or.inr <| mem_iUnion.mpr ⟨_,s⟩

lemma offRoot_stage_subset(h : r.FreeTip→Grope) : r.offRoot ⊆ (attach r h).offRoot := by
 rw[r.offRoot_eq, offRoot, root];exact sdiff_subset_sdiff_left (stage_subset h)

lemma root_subset (x : Grope) : x.root.image ⊆ x.support := by
 cases x with
 | leaf=>exact .rfl
 | attach r h=> exact r.root_subset.trans (stage_subset h)

lemma support_eq_union (x : Grope) : x.support = x.offRoot∪x.root.image :=
  (sdiff_union_of_subset x.root_subset).symm

lemma offRoot_subset (x : Grope) : x.offRoot ⊆ x.support := sdiff_subset

lemma isCompact_support (x : Grope) : IsCompact x.support := by
 induction x with
 | leaf =>apply FramedLoop.isCompact_image
 | attach r h i=>rw [support];exact r.isCompact_support.union (isCompact_iUnion i)

lemma boundaryAt_in (x : Grope) (j : x.TipIndex) : (x.boundaryAt j).image ⊆ x.support := by
 induction x with
 | leaf g =>exact .rfl
 | attach r h t=> exact (t j.1 j.2).trans (branch_subset ..)

def Embedded : Grope→Prop
| leaf _=>True
| attach r h=>
   (∀i, Embedded (h i)) ∧
   (∀i, AgreesNearCircle (h i).root.chart (r.boundaryAt i).chart) ∧
   (∀i, Disjoint (h i).offRoot r.support) ∧
   Pairwise (fun i j => Disjoint (h i).offRoot (h j).offRoot)
@[simp] lemma embedded_leaf : (leaf g).Embedded := trivial

namespace Embedded
variable (t : (Grope.attach r h).Embedded)

lemma attach
   (b : ∀i, (h i).Embedded)
   (j : ∀i, AgreesNearCircle (h i).root.chart (r.boundaryAt i).chart)
   (a : ∀i, Disjoint (h i).offRoot r.support)
   (d : Pairwise (fun i j => Disjoint (h i).offRoot (h j).offRoot)) :
   (Grope.attach r h).Embedded := ⟨b, j, a, d⟩

include t
lemma sub (i : r.FreeTip) : (h i).Embedded := t.1 i

lemma root_agrees (i : r.FreeTip) :
    AgreesNearCircle (h i).root.chart (r.boundaryAt i).chart := t.2.1 i

lemma avoids_stage (i : r.FreeTip) : Disjoint (h i).offRoot r.support := t.2.2.1 i

lemma disjoint_siblings {i j} (n : i ≠ j) : Disjoint (h i).offRoot (h j).offRoot := t.2.2.2 n

lemma entry_offRoot(i : r.FreeTip) : (h i).root.image ⊆ r.offRoot := by
 rw[(t.root_agrees i).Z_eq];exact r.tip_subset _

lemma inter_eq_root (i : r.FreeTip) : r.support∩(h i).support = (h i).root.image := by
 refine Subset.antisymm (fun x m => by_contradiction fun d =>
  disjoint_left.mp (t.avoids_stage i) ⟨m.2, d⟩ m.1)
  (subset_inter ((t.entry_offRoot i).trans r.offRoot_subset) (h i).root_subset)

lemma avoids_sibling {i j} (n : i ≠ j) : Disjoint (h i).offRoot (h j).support := by
 rw[(h j).support_eq_union, disjoint_union_right]
 exact ⟨t.disjoint_siblings n, (t.avoids_stage i).mono_right
     ((t.entry_offRoot j).trans r.offRoot_subset)⟩

lemma inter_subset_stage {i j} (n : i ≠ j) : (h i).support∩(h j).support ⊆ r.support := by
 rintro x ⟨y, z⟩
 rw[(h i).support_eq_union] at y;rcases y with y|y
 · exact (disjoint_left.mp (t.avoids_sibling n) y z).elim
 exact r.offRoot_subset (t.entry_offRoot i y)

lemma disjoint_root(i : r.FreeTip) : Disjoint (h i).support r.surface.root.image := by
 rw [(h i).support_eq_union, disjoint_union_left]
 exact ⟨(t.avoids_stage _).mono_right r.root_subset, by
   have e := t.entry_offRoot i;rw[r.offRoot_eq] at e
   exact disjoint_left.mpr fun _ m => (e m).2⟩

lemma inside(i : r.FreeTip) : (h i).support ⊆ (Grope.attach r h).offRoot :=
   subset_sdiff.mpr ⟨branch_subset .., t.disjoint_root i⟩

lemma offRoot_attach :
  (Grope.attach r h).offRoot = r.offRoot∪⋃i, (h i).offRoot := by
 refine Subset.antisymm ?_
    (union_subset (offRoot_stage_subset h)
        (iUnion_subset fun i => (h i).offRoot_subset.trans (t.inside i)))
 rintro x ⟨y, u⟩
 rw [support] at y;rcases y with y|y
 · left;rw[r.offRoot_eq];exact ⟨y, u⟩
 obtain ⟨i, a⟩ := mem_iUnion.mp y
 rw[(h i).support_eq_union] at a;rcases a with a|a
 · exact Or.inr (mem_iUnion.mpr ⟨_, a⟩)
 exact Or.inl (t.entry_offRoot i a)

lemma prior (i : (Grope.attach r h).TipIndex) :
    ((Grope.attach r h).boundaryAt i).image ⊆ (Grope.attach r h).offRoot :=
   ((h i.1).boundaryAt_in i.2).trans (t.inside i.1)

end Embedded

def seams : Grope→Set ComplexPlanePair
| leaf g=>g.image
| attach r h=>r.surface.support∪⋃i,(h i).seams

lemma seams_in(x : Grope) : x.seams ⊆ x.support := by
 induction x with
 | leaf =>exact .rfl
 | attach r _ i=>exact union_subset_union r.surface_subset (iUnion_mono i)

lemma isCompact_seams(x : Grope) : IsCompact x.seams := by
 induction x with
 | leaf =>apply FramedLoop.isCompact_image
 | attach r _ i=>exact r.surface.isCompact_support.union (isCompact_iUnion i)

variable {V : Set ComplexPlanePair}

lemma Embedded.root_bounds (t : x.Embedded)
   (v : x.seams ⊆ V)(a : ∀i, BoundsIn V (x.boundaryAt i).circle) :
   BoundsIn V x.root.circle := by
 induction x with
 | leaf => exact a ()
 | attach r h k=>
   apply r.root_bounds_of_tips (subset_union_left.trans v)
   intro i
   rw [←(t.root_agrees i).circle_eq]
   exact k i (t.sub i)
     (fun y m => v (Or.inr (mem_iUnion.mpr ⟨_, m⟩)))
     (fun j => a ⟨i, j⟩)

lemma Embedded.killsNearbyLoops
   (t : x.Embedded) (o : IsOpen V)
   (v : x.support ⊆ V)(a : ∀i, BoundsIn V (x.boundaryAt i).circle) :
   KillsNearbyLoops V x.support := by
 induction x with
 | leaf g =>
   rw [support, g.image_eq_range]
   exact (a ()).killsNearbyLoops o g.injective_circle
 | attach r h k=>
   rw[support, ←biUnion_univ]
   have b(i : r.FreeTip)(j : (h i).TipIndex) : BoundsIn V ((h i).boundaryAt j).circle := a ⟨_, j⟩
   have y(i : r.FreeTip) := (branch_subset h i).trans v
   exact KillsNearbyLoops.many r.isCompact_support finite_univ (fun i _ => isCompact_support _)
     (fun i _ => by rw[t.inter_eq_root i]; exact FramedLoop.pre _)
     (fun _ _ _ _ => t.inter_subset_stage)
     (r.killsNearbyLoops o ((stage_subset h).trans v) <| fun i=> (t.root_agrees i).circle_eq ▸
        (t.sub i).root_bounds ((h i).seams_in.trans (y i)) (b i))
     (fun i _ => k i (t.sub i) (y i) (b i))

lemma Embedded.bounded
   (t : x.Embedded)
   {l : List StageKind}
   (e:.capped ∈ l)(g : x.HasStages l)(v : x.support ⊆ V) :
   BoundsIn V x.root.circle := by
 induction x generalizing l with
 | leaf g=>simp_all
 | @attach m r h a=>
   obtain ⟨k, rfl, j⟩ := g
   rcases List.mem_cons.mp e with e|e
   · exact r.root_bounds_of_capped e.symm ((stage_subset h).trans v)
   exact r.root_bounds_of_tips (r.surface_subset.trans ((stage_subset h).trans v)) fun i =>
     (t.root_agrees i).circle_eq ▸ a i (t.sub i) e (j i) ((branch_subset h i).trans v)

end Grope

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

namespace Grope

def graft (x : Grope) : (x.TipIndex→Grope)→Grope :=
 match x with
 | leaf _=>fun a=>a ()
 | attach r h=>fun a=>attach r fun i=> (h i).graft fun j=>a ⟨i,j⟩

def RootsAgree (x : Grope) (a : x.TipIndex→Grope) : Prop :=
   ∀i, AgreesNearCircle (a i).root.chart (x.boundaryAt i).chart

structure CompatibleGrafts (x : Grope) (a : x.TipIndex→Grope) : Prop where
  embedded : x.Embedded
  embedded_grafts : ∀i, (a i).Embedded
  matching : x.RootsAgree a
  disjoint_base : ∀i, Disjoint (a i).offRoot x.support
  pairwise_disjoint : Pairwise (fun i j => Disjoint (a i).offRoot (a j).offRoot)

variable {m : StageKind} {r : GropeStage m} {h : r.FreeTip→Grope}
   {x : Grope}{g : FramedLoop}{a : x.TipIndex→Grope}
   {e : (attach r h).TipIndex→Grope}

abbrev branchGrafts (e : (attach r h).TipIndex→Grope) (i : r.FreeTip) : (h i).TipIndex→Grope :=
  fun j => e ⟨i, j⟩

abbrev graftBranches (e : (attach r h).TipIndex→Grope) (i : r.FreeTip) : Grope :=
  (h i).graft (branchGrafts e i)

@[simp] lemma graft_attach :
 graft (attach r h) e = attach r (graftBranches e) := rfl

@[simp] lemma graft_leaf {x : (leaf g).TipIndex→Grope} :
 graft (leaf g) x = x () := rfl

lemma RootsAgree.branch (t : (attach r h).RootsAgree e) (i : r.FreeTip) :
 (h i).RootsAgree (branchGrafts e i) := fun j => t ⟨i, j⟩

lemma RootsAgree.root_agrees (t : x.RootsAgree a) :
    AgreesNearCircle (graft x a).root.chart x.root.chart := by
 cases x
 · exact t ()
 exact AgreesNearCircle.rfl

lemma RootsAgree.graftRoot_subset(t : x.RootsAgree a) (i : x.TipIndex) :
    (a i).root.image ⊆ x.support := by
 rw[(t i).Z_eq]; exact x.boundaryAt_in _

lemma RootsAgree.support_graft(t : x.RootsAgree a) :
 (graft x a).support = x.support∪⋃i, (a i).offRoot := by
 induction x with
 | leaf g =>
   rw[graft_leaf, support]
   have b : (⋃i, (a i).offRoot) = (a ()).offRoot :=
      Subset.antisymm (iUnion_subset (ι := Unit) (fun
        | ()=>Subset.rfl))
        (fun _ h => mem_iUnion.mpr ⟨(), h⟩)
   rw[b, (a ()).support_eq_union]
   simpa [union_comm, boundaryAt] using congrArg (fun z => (a ()).offRoot∪z)
     (AgreesNearCircle.Z_eq (t ()))
 | attach r h ig =>
   have ih(i : r.FreeTip) : (graftBranches a i).support = (h i).support∪⋃j, (a ⟨i, j⟩).offRoot :=
     ig _ (t.branch i)
   rw[graft_attach, support, support]

   simp_rw [ih, iUnion_union_distrib, union_assoc]
   rw[iUnion_sigma' (s := fun i j => (a ⟨i, j⟩).offRoot)]
   rfl

lemma RootsAgree.support_subset(t : x.RootsAgree a) : x.support ⊆ (graft x a).support :=
   t.support_graft ▸ subset_union_left

lemma RootsAgree.offRoot_subset(t : x.RootsAgree a) : x.offRoot ⊆ (graft x a).offRoot := by
 rw[offRoot, offRoot, t.root_agrees.Z_eq];exact sdiff_subset_sdiff_left t.support_subset

lemma RootsAgree.branch_subset(t : x.RootsAgree a) (i : x.TipIndex) :
    (a i).support ⊆ (graft x a).support := by
 rw[t.support_graft, (a i).support_eq_union]
 exact union_subset (fun _ y => Or.inr (mem_iUnion.mpr ⟨_, y⟩))
   ((t.graftRoot_subset _).trans subset_union_left)

lemma CompatibleGrafts.offRoot_graft(t : x.CompatibleGrafts a) :
 (graft x a).offRoot = x.offRoot∪⋃i, (a i).offRoot := by
   have d : Disjoint (⋃i, (a i).offRoot) x.root.image := disjoint_iUnion_left.mpr
      fun i => (t.disjoint_base i).mono_right x.root_subset
   rw[offRoot, t.matching.support_graft, t.matching.root_agrees.Z_eq, union_sdiff_distrib,
      sdiff_eq_left.mpr d];rfl

lemma CompatibleGrafts.offRoot_subset(t : x.CompatibleGrafts a) (i : x.TipIndex) :
    (a i).offRoot ⊆ (graft x a).offRoot := by
 rw[t.offRoot_graft]
 exact fun _ y=> Or.inr <| mem_iUnion.mpr ⟨_,y⟩

lemma CompatibleGrafts.branch(t : (attach r h).CompatibleGrafts e) (i : r.FreeTip) :
    (h i).CompatibleGrafts (branchGrafts e i) :=
 ⟨t.embedded.sub i, fun j => t.embedded_grafts ⟨_, j⟩, t.matching.branch i,
    fun j=>(t.disjoint_base ⟨_,j⟩).mono_right <| branch_subset .., fun _ _ n=>t.pairwise_disjoint
     (mt (Sigma.mk.inj_iff.mp · |>.2 |> eq_of_heq) n)⟩

lemma CompatibleGrafts.attach_embedded(t : x.CompatibleGrafts a) : (graft x a).Embedded := by
 induction x with
 | leaf=>exact t.embedded_grafts ()
 | attach r h ih=>
   have d{i j : r.FreeTip}(n : i ≠ j) :
     Disjoint (graftBranches a i).offRoot (h j).offRoot := by
      change Disjoint ((h i).graft _).offRoot _
      rw[(t.branch i).offRoot_graft, disjoint_union_left, disjoint_iUnion_left]
      exact ⟨t.embedded.disjoint_siblings n, fun s => (t.disjoint_base ⟨_, s⟩).mono_right
        ((h j).offRoot_subset.trans (branch_subset ..))⟩
   rw [graft_attach]
   exact Embedded.attach (fun i => ih _ (t.branch i))
    (fun i => (t.matching.branch i).root_agrees.chain (t.embedded.root_agrees i))
    (fun i => by
        change Disjoint ((h i).graft _).offRoot _
        rw[(t.branch i).offRoot_graft, disjoint_union_left, disjoint_iUnion_left]
        exact ⟨t.embedded.avoids_stage _, fun j => (t.disjoint_base ⟨_, j⟩).mono_right (stage_subset h)⟩)
    (fun i j n => by
        change Disjoint ((h i).graft _).offRoot ((h j).graft _).offRoot
        rw[(t.branch j).offRoot_graft, disjoint_union_right, disjoint_iUnion_right]
        refine ⟨d n, fun u => ?_⟩
        rw[(t.branch i).offRoot_graft, disjoint_union_left, disjoint_iUnion_left]
        exact ⟨((t.disjoint_base ⟨_, u⟩).mono_right ((h i).offRoot_subset.trans
                (branch_subset ..))).symm,
          fun v => t.pairwise_disjoint (show (⟨_, v⟩ : (attach r h).TipIndex) ≠ ⟨_, u⟩ from
             mt (congrArg Sigma.fst) n)⟩)

lemma RootsAgree.compatibleGrafts(t : x.RootsAgree a) (u : (graft x a).Embedded) :
    CompatibleGrafts x a := by
 induction x with
 | leaf g=>
   refine ⟨embedded_leaf, fun i => ?_, t, fun i => ?_, fun i j n => ?_⟩
   · rcases i with ⟨⟩;exact u
   · have p : g.image = (a i).root.image := (t i).Z_eq.symm
     rw[support, p]
     exact disjoint_left.mpr (fun _ i => i.2)
   rcases i with ⟨⟩;rcases j with ⟨⟩
   exact (n rfl).elim
 | attach r h ih=>
   rw[graft_attach] at u
   have b(i : r.FreeTip) := ih _ (t.branch i) (u.sub i)
   refine ⟨Embedded.attach (fun i => (b i).embedded)
    (fun i => (t.branch i).root_agrees.sym.chain (u.root_agrees i))
    (fun i => (u.avoids_stage i).mono_left (t.branch i).offRoot_subset)
    (fun i j d => (u.disjoint_siblings d).mono (t.branch i).offRoot_subset (t.branch j).offRoot_subset),
     fun i => (b i.1).embedded_grafts i.2, t, ?_, ?_⟩
   · rintro ⟨i, v⟩
     rw[support, disjoint_union_right, disjoint_iUnion_right]
     refine ⟨(u.avoids_stage i).mono_left ((b i).offRoot_subset v), fun j => ?_⟩
     by_cases d : i = j
     · subst j;exact (b i).disjoint_base v
     exact (u.avoids_sibling d).mono ((b i).offRoot_subset v) (t.branch j).support_subset

   rintro ⟨i, v⟩ ⟨j, w⟩ n
   by_cases d : i = j
   · subst j; exact (b i).pairwise_disjoint (mt (congrArg (fun z => (⟨i, z⟩ : (attach r h).TipIndex))) n)
   exact (u.disjoint_siblings d).mono ((b i).offRoot_subset v) ((b j).offRoot_subset w)

lemma hasStages_graft {l k : List StageKind}
   (p : x.HasStages l)(j : ∀i, (a i).HasStages k) :
   (graft x a).HasStages (l++k) := by
 induction x generalizing l with
 | leaf g=>rw [hasStages_leaf] at p; subst l; exact j ()
 | attach r h t=>
   obtain ⟨q, rfl, o⟩ := p
   exact hasStages_attach.mpr ⟨rfl, fun i => t i (o i) (fun v => j ⟨_, v⟩)⟩

lemma split_hasStages {l k : List StageKind}
    (p : x.HasStages (l++k)) :
    ∃b a, b.HasStages l ∧ b.RootsAgree a ∧ (∀i, (a i).HasStages k) ∧
      x = graft b a := by
 induction l generalizing x with
 | nil =>
   exact ⟨leaf x.root, fun _ => x, hasStages_leaf.mpr rfl, fun _ => AgreesNearCircle.rfl,
    by simpa using fun (_:(leaf x.root).TipIndex)=>p,rfl⟩
 | cons d l ih=>
   obtain ⟨s, h, rfl, e⟩ := exists_firstStage p
   choose k a q n w y using fun i => ih (e i)
   refine ⟨attach s k, fun j => a j.1 j.2, hasStages_attach.mpr ⟨rfl, q⟩,
     fun j => n _ _, fun j => w _ _, ?_⟩
   exact congrArg (attach _) (funext y)

def singleStage (r : GropeStage m) : Grope := attach r fun i => leaf (r.boundaryAt i)

lemma singleStage_embedded (r : GropeStage m) : (singleStage r).Embedded :=
  Embedded.attach (fun _ => embedded_leaf)
  (fun _ => AgreesNearCircle.rfl) (by intro; simp) (by intros i j _; simp)

lemma singleStage_W (r : GropeStage m) : (singleStage r).support = r.support :=
  union_eq_self_of_subset_right
    (iUnion_subset (fun i => (r.tip_subset i).trans r.offRoot_subset))

lemma singleStage_offRoot(r : GropeStage m) : (singleStage r).offRoot = r.offRoot := by
 rw[offRoot, singleStage_W, r.offRoot_eq];rfl

lemma singleStage_hasStages(r : GropeStage m) : (singleStage r).HasStages [m] := by
  simp[singleStage]

end Grope

end

end OAI.Geometry.DifferentialTopology.Surgery
