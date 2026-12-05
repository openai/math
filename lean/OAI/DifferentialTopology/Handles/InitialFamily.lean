module

public import OAI.DifferentialTopology.Handles.SheetJunctions

/-! Finite families of distinct regular points with disjoint meridian supports. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {V W Y : Set complexTwoSpace} {S : Set (Set complexTwoSpace)}

lemma HasDisjointSupports.image_union
    {I : Type} {x y : I → complexTwoSpace}
    {P : I → Set complexTwoSpace} {F : Set complexTwoSpace} {R : Set I}
    (h : SupportConditions V W S) (l : R.Finite)
    (d :∀ i ∈ R, P i ⊆ regularLocus W ∧ IsPreconnected (P i) ∧ x i ∈ P i ∧ y i ∈ P i)
    (a : InjOn x R) (b : InjOn y R)
    (s : Disjoint (x '' R) (y '' R))
    (z : F.Finite) (t : Disjoint (x '' R) F) (u : Disjoint (y '' R) F)
    (g : HasDisjointSupports V W S (x '' R ∪ F)) :
     HasDisjointSupports V W S (y '' R ∪ F) := by
 induction R, l using Set.Finite.induction_on generalizing F with
 | empty => simpa using g
 | @insert i R n l ih =>
    simp only[image_insert_eq] at *
    let m := subset_insert i R
    have e := mem_insert i R
    have dx : x i ∉ x '' R := by
       rintro ⟨_, w, h⟩; exact n (a (m w) e h ▸ w)
    obtain ⟨k, p, c, f⟩ := d _ e
    have q : x i ∉ F := disjoint_left.mp t (mem_insert ..)
    rw[insert_union] at *
    have du := disjoint_insert_left.mp u
    have w : y i ∉ x '' R := fun r => disjoint_left.mp s
        (mem_insert_of_mem _ r) (mem_insert ..)
    have j := g.insert_of_connected (not_or.mpr ⟨dx, q⟩) h ((l.image x).union z) p k c
       (show y i ∈ _ from ⟨f, not_or.mpr ⟨w, du.1⟩⟩)
    rw[←union_insert] at j ⊢
    refine ih (fun i h => d i (m h)) (a.mono m) (b.mono m)
       (s.mono (subset_insert ..) (subset_insert ..))
       (z.insert _) (disjoint_insert_right.mpr ⟨w, t.mono_left (subset_insert ..)⟩)
       (disjoint_insert_right.mpr ⟨?_, du.2⟩) j
    rintro ⟨_, q, h⟩; exact n (b (m q) e h ▸ q)

lemma exists_distinct_representatives {I X : Type}[Nonempty X] {P : I → Set X}
    {s : Set I} (f : s.Finite)
    (r :∀ i ∈ s, (P i).Infinite)
    {K : Set X} (k : K.Finite) :
    ∃ d : I → X, InjOn d s ∧∀ i ∈ s, d i ∈ P i\K := by
 classical
 induction s, f using Finite.induction_on with
 | empty => exact ⟨fun _ => Classical.arbitrary X, injOn_empty _, by simp⟩
 | @insert i s n p ih =>
   obtain ⟨u, e, d⟩ := ih (fun j m => r _ (mem_insert_of_mem _ m))
   have w := r i (mem_insert ..)
   obtain ⟨y, t, m⟩ := ((w.sdiff (k.union (p.image u))).nonempty)
   let v := update u i y
   have g : EqOn v u s := fun j q => update_of_ne (fun a : j = i => n (a ▸ q)) ..
   refine ⟨v,?_,?_⟩
   · rw [injOn_insert n]
     refine ⟨e.congr g.symm,?_⟩
     rw[g.image_eq, show v i = y from update_self ..]
     exact (not_or.mp m).2
   rintro j (rfl|p)
   · exact (show v j = y from update_self ..) ▸ ⟨t, (not_or.mp m).1⟩
   exact g p ▸ d _ p

lemma RegularSheetGerm.infinite {P : Set complexTwoSpace} (a : RegularSheetGerm W P) (m : P.Nonempty) : P.Infinite := fun e =>
   let ⟨_, i⟩ := m
   let ⟨_, h, t⟩ := (a.frequently_outside_finite e i).exists
   t h

namespace TowerFamily
variable {I : Type} {G : TowerFamily I V}

lemma CapCondition.supports_of_distinct_representatives (w : CapCondition G W)
   (h : SupportConditions V W S)
   (g :∀ {J : Type}[Finite J],∀ i : J → I,∃ z : J → complexTwoSpace,
       Injective z ∧ (∀ j, z j ∈ (G (i j)).collar.interiorSupport) ∧ HasDisjointSupports V W S (range z)) :
    HasFiniteDisjointSupports V W S (Handles.regularLocus W) := by
 apply w.regularLocus_hasFiniteDisjointSupports h
 intro F k l
 have : Finite F := k.to_subtype
 choose i r using (fun x : F => mem_iUnion.mp <| l x.property)
 obtain ⟨z, u, d, b⟩ := g i
 let X (j : F) : Set complexTwoSpace := (G (i j)).collar.interiorSupport
 have m (j : F) : RegularSheetGerm W (X j) := ⟨w.collar_subset_regularLocus _, w.area _⟩
 have e := finite_range z
 obtain ⟨q, kq, p⟩ := exists_distinct_representatives (s := univ) finite_univ (fun j _ => (m j).infinite ⟨_, r j⟩)
    (e.union k)

 have qd :∀ j, q j ∈ X j := fun j => (p j trivial).1
 have qn :∀ j, q j ∉ range z ∪ F := fun j => (p j trivial).2

 have f : HasDisjointSupports V W S (q '' univ ∪ ∅) := by
   refine HasDisjointSupports.image_union (x := z) (P := X) h finite_univ (fun j _ =>
     ⟨(m j).1, (G (i j)).collar.connected, d _, qd _⟩)
     u.injOn kq (disjoint_right.mpr ?_) finite_empty (disjoint_empty _) (disjoint_empty _) ?_
   · rintro _ ⟨x, _, rfl⟩
     rw[image_univ]
     exact (not_or.mp (qn _)).1
   rw[image_univ, union_empty]; exact b
 have y : (Subtype.val : F → complexTwoSpace) '' univ ∪ ∅= F := by simp
 rw[←y]
 exact HasDisjointSupports.image_union (P := X) h finite_univ (fun j _ => ⟨(m j).1, (G _).collar.connected, qd j, r j⟩)
    kq Subtype.val_injective.injOn (disjoint_left.mpr (by
      rintro _ ⟨x, _, rfl⟩ ⟨y, _, e⟩; exact (not_or.mp (qn _)).2 (e ▸ y.property)))
    finite_empty (disjoint_empty _) (disjoint_empty _) f

lemma exists_injective_supported
    {J : Type} {x : J → complexTwoSpace} {K : J → Set complexTwoSpace}
    (d :∀ j, MeridianSupport V W (x j) (K j))
    (a : Pairwise (Disjoint on K))
    (t : Y ∈ S)
    (e :∀ j, Disjoint (K j) Y) :
    Injective x ∧ HasDisjointSupports V W S (range x) := by
 have n : Injective x := fun i j w => not_not.mp fun b =>
    disjoint_left.mp (a b) (d i).containsPoint (w ▸ (d j).containsPoint)
 let L := Function.extend x K (fun _ =>∅)
 have w (j) : L (x j) = K j := n.extend_apply ..
 refine ⟨n, Y, t, L,?_,?_,?_⟩
 · rintro _ ⟨j, rfl⟩; rw[w j]; exact d j
 · rintro _ ⟨j, rfl⟩ _ ⟨l, rfl⟩ b
   change Disjoint (L (x j)) _
   rw[w j, w l]; exact a (mt (congr_arg x) b)
 rintro _ ⟨j, rfl⟩; rw[w j]; exact e j

end TowerFamily

end DifferentialTopology.Handles

end

end

end OAI
