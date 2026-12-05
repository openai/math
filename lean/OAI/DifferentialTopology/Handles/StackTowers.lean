module

public import OAI.DifferentialTopology.Handles.Towers

/-! Grafting compatible towers onto the outgoing circles of a finite tower. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

namespace Tower

def extend (x : Tower) : (x.Terminal → Tower) → Tower :=
 match x with
 | terminal _ => fun a => a ()
 | attach r h => fun a => attach r fun i => (h i).extend fun j => a ⟨i, j⟩

def CompatibleTerminals (x : Tower) (a : x.Terminal → Tower) : Prop :=
   ∀ i, SameBoundaryGerm (a i).attachingBoundary.chart (x.terminalBoundary i).chart

structure DisjointExtensions (x : Tower) (a : x.Terminal → Tower) : Prop where
  rootAdmissible : x.Admissible
  admissible :∀ i, (a i).Admissible
  compatible : x.CompatibleTerminals a
  avoidsRoot :∀ i, Disjoint (a i).interiorSupport x.support
  disjoint : Pairwise (fun i j => Disjoint (a i).interiorSupport (a j).interiorSupport)

variable {m : StageType} {r : TowerStage m} {h : r.Outlet → Tower}
   {x : Tower} {g : FramedCircle} {a : x.Terminal → Tower}
   {e : (attach r h).Terminal → Tower}

/-- Restriction of the data to one child. -/
abbrev extensionAt (e : (attach r h).Terminal → Tower) (i : r.Outlet) : (h i).Terminal → Tower :=
  fun j => e ⟨i, j⟩
abbrev extendedChild (e : (attach r h).Terminal → Tower) (i : r.Outlet) : Tower :=
    (h i).extend (extensionAt e i)

@[simp] lemma extend_extend :
 extend (attach r h) e = attach r (extendedChild e) := rfl

@[simp] lemma graft_leaf {x : (terminal g).Terminal → Tower} :
 extend (terminal g) x = x () := rfl

lemma CompatibleTerminals.child_compatible (t : (attach r h).CompatibleTerminals e) (i : r.Outlet) :
 (h i).CompatibleTerminals (extensionAt e i) := fun j => t ⟨i, j⟩

lemma CompatibleTerminals.entrance (t : x.CompatibleTerminals a) :
    SameBoundaryGerm (extend x a).attachingBoundary.chart x.attachingBoundary.chart := by
 cases x
 · exact t ()
 exact SameBoundaryGerm.refl

lemma CompatibleTerminals.last (t : x.CompatibleTerminals a) (i : x.Terminal) :
    (a i).attachingBoundary.support ⊆ x.support := by
 rw[(t i).framedCircle_image_eq]; exact x.outlet_subset _

lemma CompatibleTerminals.W_extend (t : x.CompatibleTerminals a) :
 (extend x a).support = x.support ∪⋃i, (a i).interiorSupport := by
 induction x with
 | terminal g =>
   rw[graft_leaf, support]
   have b : (⋃i, (a i).interiorSupport) = (a ()).interiorSupport :=
      Subset.antisymm (iUnion_subset (ι := Unit) (fun
        | () => Subset.rfl))
        (fun _ h => mem_iUnion.mpr ⟨(), h⟩)
   rw[b, (a ()).support_eq_union]
   rw [union_comm g.support]
   exact congrArg (fun z => (a ()).interiorSupport ∪ z) (SameBoundaryGerm.framedCircle_image_eq (t ()))
 | attach r h ig =>
   have ih (i : r.Outlet) : (extendedChild a i).support = (h i).support ∪⋃j, (a ⟨i, j⟩).interiorSupport := ig _ (t.child_compatible i)
   rw[extend_extend, support, support]

   simp_rw [ih, iUnion_union_distrib, union_assoc]
   rw[iUnion_sigma' (s := fun i j => (a ⟨i, j⟩).interiorSupport)]
   rfl

lemma CompatibleTerminals.subset_graft (t : x.CompatibleTerminals a) : x.support ⊆
    (extend x a).support :=
   t.W_extend ▸ subset_union_left
lemma CompatibleTerminals.interior_subset_graft (t : x.CompatibleTerminals a) :
    x.interiorSupport ⊆ (extend x a).interiorSupport := by
 rw[interiorSupport, interiorSupport, t.entrance.framedCircle_image_eq]; exact sdiff_subset_sdiff_left t.subset_graft
lemma CompatibleTerminals.next (t : x.CompatibleTerminals a) (i : x.Terminal) : (a i).support ⊆
    (extend x a).support := by
 rw[t.W_extend, (a i).support_eq_union]
 exact union_subset (fun _ y => Or.inr (mem_iUnion.mpr ⟨_, y⟩))
   ((t.last _).trans subset_union_left)

lemma DisjointExtensions.interiorSupport_extend (t : x.DisjointExtensions a) :
 (extend x a).interiorSupport = x.interiorSupport ∪⋃i, (a i).interiorSupport := by
   have d : Disjoint (⋃i, (a i).interiorSupport) x.attachingBoundary.support := disjoint_iUnion_left.mpr
      fun i => (t.avoidsRoot i).mono_right x.inlet_subset
   rw[interiorSupport, t.compatible.W_extend, t.compatible.entrance.framedCircle_image_eq, union_sdiff_distrib,
      sdiff_eq_left.mpr d]; rfl
lemma DisjointExtensions.next (t : x.DisjointExtensions a) (i : x.Terminal) :
    (a i).interiorSupport ⊆ (extend x a).interiorSupport := by
 rw[t.interiorSupport_extend]
 exact fun _ y => Or.inr <| mem_iUnion.mpr ⟨_, y⟩

lemma DisjointExtensions.branch (t : (attach r h).DisjointExtensions e) (i : r.Outlet) :
    (h i).DisjointExtensions (extensionAt e i) :=
 ⟨t.rootAdmissible.sub i, fun j => t.admissible ⟨_, j⟩, t.compatible.child_compatible i,
    fun j => (t.avoidsRoot ⟨_, j⟩).mono_right <| child_subset .., fun _ _ n => t.disjoint
     (mt (Sigma.mk.inj_iff.mp · |>.2 |> eq_of_heq) n)⟩

lemma DisjointExtensions.admissible_graft (t : x.DisjointExtensions a) : (extend x a).Admissible := by
 induction x with
 | terminal => exact t.admissible ()
 | attach r h ih =>
   have d {i j : r.Outlet} (n : i ≠ j) :
     Disjoint (extendedChild a i).interiorSupport (h j).interiorSupport := by
      change Disjoint ((h i).extend _).interiorSupport _
      rw[(t.branch i).interiorSupport_extend, disjoint_union_left, disjoint_iUnion_left]
      exact ⟨t.rootAdmissible.apart n, fun s => (t.avoidsRoot ⟨_, s⟩).mono_right
        ((h j).nostrict.trans (child_subset ..))⟩
   rw [extend_extend]
   exact Admissible.make (fun i => ih _ (t.branch i))
    (fun i => (t.compatible.child_compatible i).entrance.trans (t.rootAdmissible.entry i))
    (fun i => by
        change Disjoint ((h i).extend _).interiorSupport _
        rw[(t.branch i).interiorSupport_extend, disjoint_union_left, disjoint_iUnion_left]
        exact ⟨t.rootAdmissible.interior_disjoint _, fun j => (t.avoidsRoot ⟨_, j⟩).mono_right (stage h)⟩)
    (fun i j n => by
        change Disjoint ((h i).extend _).interiorSupport ((h j).extend _).interiorSupport
        rw[(t.branch j).interiorSupport_extend, disjoint_union_right, disjoint_iUnion_right]
        refine ⟨d n, fun u =>?_⟩
        rw[(t.branch i).interiorSupport_extend, disjoint_union_left, disjoint_iUnion_left]
        exact ⟨((t.avoidsRoot ⟨_, u⟩).mono_right ((h i).nostrict.trans (child_subset ..))).symm,
          fun v => t.disjoint (show (⟨_, v⟩ : (attach r h).Terminal) ≠ ⟨_, u⟩ from
             mt (congrArg Sigma.fst) n)⟩)

lemma CompatibleTerminals.pack (t : x.CompatibleTerminals a) (u : (extend x a).Admissible) :
    DisjointExtensions x a := by
 induction x with
 | terminal g =>
   refine ⟨admissible_leaf, fun i =>?_, t, fun i =>?_, fun i j n =>?_⟩
   · rcases i with ⟨⟩; exact u
   · have p : g.support = (a i).attachingBoundary.support := (t i).framedCircle_image_eq.symm
     rw[support, p]
     exact disjoint_left.mpr (fun _ i => i.2)
   rcases i with ⟨⟩; rcases j with ⟨⟩
   exact (n rfl).elim
 | attach r h ih =>
   rw[extend_extend] at u
   have b (i : r.Outlet) := ih _ (t.child_compatible i) (u.sub i)
   refine ⟨Admissible.make (fun i => (b i).rootAdmissible)
    (fun i => (t.child_compatible i).entrance.symm.trans (u.entry i))
    (fun i => (u.interior_disjoint i).mono_left (t.child_compatible i).interior_subset_graft)
    (fun i j d => (u.apart d).mono (t.child_compatible i).interior_subset_graft (t.child_compatible j).interior_subset_graft),
     fun i => (b i.1).admissible i.2, t, ?_,?_⟩
   · rintro ⟨i, v⟩
     rw[support, disjoint_union_right, disjoint_iUnion_right]
     refine ⟨(u.interior_disjoint i).mono_left ((b i).next v), fun j =>?_⟩
     by_cases d : i = j
     · subst j; exact (b i).avoidsRoot v
     exact (u.sibling_interior_disjoint d).mono ((b i).next v) (t.child_compatible j).subset_graft

   rintro ⟨i, v⟩ ⟨j, w⟩ n
   by_cases d : i = j
   · subst j; exact (b i).disjoint (mt (congrArg (fun z => (⟨i, z⟩ : (attach r h).Terminal))) n)
   exact (u.apart d).mono ((b i).next v) ((b j).next w)

lemma depth_graft {l k : List StageType}
   (p : x.HasLevels l) (j :∀ i, (a i).HasLevels k) :
   (extend x a).HasLevels (l++k) := by
 induction x generalizing l with
 | terminal g => rw [depth_leaf_iff] at p; simp only [p, List.nil_append, graft_leaf]; exact j ()
 | attach r h t =>
   obtain ⟨q, rfl, o⟩ := p
   exact depth_attach.mpr ⟨rfl, fun i => t i (o i) (fun v => j ⟨_, v⟩)⟩

lemma split_hasLevels {l k : List StageType}
    (p : x.HasLevels (l++k)) :
    ∃ b a, b.HasLevels l ∧ b.CompatibleTerminals a ∧ (∀ i, (a i).HasLevels k) ∧
      x = extend b a := by
 induction l generalizing x with
 | nil =>
   exact ⟨terminal x.attachingBoundary, fun _ => x, depth_leaf_iff.mpr rfl, fun _ => SameBoundaryGerm.refl,
    by simpa using fun (_ : (terminal x.attachingBoundary).Terminal) => p, rfl⟩
 | cons d l ih =>
   obtain ⟨s, h, rfl, e⟩ := exists_attachment_of_depth_cons p
   choose k a q n w y using fun i => ih (e i)
   refine ⟨attach s k, fun j => a j.1 j.2, depth_attach.mpr ⟨rfl, q⟩,
     fun j => n _ _, fun j => w _ _,?_⟩
   exact congrArg (attach _) (funext y)

lemma outlet_exists (x : Tower) (a : x.Terminal → Tower)
  (j : (x.extend a).Terminal) :
  ∃ i k, (x.extend a).terminalBoundary j = (a i).terminalBoundary k := by
 induction x with
 | terminal => exact ⟨_, j, rfl⟩
 | attach r h k =>
    change (attach r (extendedChild a)).Terminal at j
    obtain ⟨i, t, w⟩ := k j.1 (extensionAt a j.1) j.2
    exact ⟨⟨j.1, i⟩, t, w⟩

def singleStage (r : TowerStage m) : Tower := attach r fun i => terminal (r.outletCircle i)

lemma singleStage_ok (r : TowerStage m) : (singleStage r).Admissible :=
    Admissible.make (fun _ => admissible_leaf)
  (fun _ => SameBoundaryGerm.refl) (by intro; simp) (by intros i j _; simp)

lemma singleStage_W (r : TowerStage m) : (singleStage r).support = r.support :=
  union_eq_self_of_subset_right
    (iUnion_subset (fun i => (r.tips i).trans r.nostrict))

lemma singleStage_interiorSupport (r : TowerStage m) :
    (singleStage r).interiorSupport = r.interiorSupport := by
 rw[interiorSupport, singleStage_W, r.interiorSupport_eq]; rfl

lemma singleStage_hasLevels (r : TowerStage m) : (singleStage r).HasLevels [m] := by simp[singleStage]

end Tower

end DifferentialTopology.Handles

end

end

end OAI
