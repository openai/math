module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Univ

/-!
# Coherence identities for tensor reindexing

Laws for renaming, splitting, grouping over entire index types. Most
proofs follow this recipe, useful also for custom identities.

* Compose the basic `route_reTen`, `route_splitTen`, `route_groupTen`
  proofs, always tracking labels in a *single fixed type*. Each basic route
  may need to undergo `relabel` or the more general `expand` to express all
  slots via those fixed labels.
* Then `Route.eq_univ` proves equality of arrows from the same source, given
  just a list identity at target. (For more than two layers, intermediate
  lists may also need aligning first.)
* These list equations are routine with append, map and flatMap laws.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open Arr Ob Finset

variable {C : Sheet} [C.Tensor]
variable {I J K L M N : Type*}

namespace Route

variable {l k : List J} {f g : C.Arr}

/-- Relabel, often more convenient than `map` for inference. -/
theorem relabel (X : I → C.Ob) (e : J → I) (r : Route (fun j => X (e j)) l k f) :
    Route X (l.map e) (k.map e) f :=
  r.map

/-- Substitute strings, often more convenient than `flatMap` for inference. -/
theorem expand (X : I → C.Ob) (e : J → List I)
    (r : Route (fun j => (e j).ten X) l k f) :
    Route X (l.flatMap e) (k.flatMap e) f :=
  r.flatMap

/-- Substitute tensors indexed by K. -/
theorem block (X : I → C.Ob) [Fintype K] (e : J → K → I)
    (r : Route (fun j => univ.ten fun a => X (e j a)) l k f) :
    Route X (l.flatMap fun j => univ.toList.map (e j))
      (k.flatMap fun j => univ.toList.map (e j)) f :=
  r.substitute _ (by simp)

theorem comp' {Y : J → C.Ob} {m n : List J}
    (r : Route Y m n g) (s : Route Y l k f) (e : k = m) :
    Route Y l n (g ⊚ f) := by
  subst m
  exact r.comp s

theorem eq_univ [Fintype J] {Y : J → C.Ob}
    (r : Route Y univ.toList l f) (s : Route Y univ.toList k g) (e : l = k) : f = g := by
  subst k
  exact r.unique s (nodup_toList _)

theorem id_relabel (X : I → C.Ob) [Fintype J] (e : J → I) :
    Route X (univ.toList.map e) (univ.toList.map e)
      (univ.ten fun j => X (e j)).id :=
  relabel X e (.id _)

end Route

namespace Ob
open Route (relabel block id_relabel)

variable [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype M] [Fintype N]
variable (X : I → C.Ob)

@[simp] theorem reTen_refl : reTen X (.refl _) = (univ.ten X).id :=
  (route_reTen X (.refl _)).eq_univ (.id _) (by simp)

theorem reTen_reTen (e : J ≃ I) (a : K ≃ J) :
    reTen (fun j => X (e j)) a ⊚ reTen X e = reTen X (a.trans e) :=
  ((relabel X e (route_reTen _ a)).comp (route_reTen X e)).eq_univ
    (route_reTen ..) (by simp)

theorem inv_reTen (e : J ≃ I) :
    (reTen X e).inv = reTen (fun j => X (e j)) e.symm :=
  (iso_reTen ..).inv_eq_of_left (by wt)
    (by rw [reTen_reTen, Equiv.symm_trans_self, reTen_refl, src_reTen])

attribute [local simp] Function.comp_def List.map_flatMap List.flatMap_map List.flatMap_assoc
theorem splitTen_reTen (e : J ≃ I) (a : K ⊕ L ≃ J) :
    splitTen (fun j => X (e j)) a ⊚ reTen X e = splitTen X (a.trans e) :=
  ((relabel X e (route_splitTen _ a)).comp (route_reTen X e)).eq_univ
    (route_splitTen ..) (by simp)

theorem groupTen_reTen (e : J ≃ I) (a : K × L ≃ J) :
    groupTen (fun j => X (e j)) a ⊚ reTen X e = groupTen X (a.trans e) :=
  ((relabel X e (route_groupTen _ a)).comp (route_reTen X e)).eq_univ
    (route_groupTen ..) (by simp)

theorem reTen_splitTen (e : J ⊕ K ≃ I) (a : L ≃ J) (b : M ≃ K) :
    reTen (fun j => X (e (.inl j))) a * reTen (fun k => X (e (.inr k))) b ⊚ splitTen X e =
      splitTen X ((Equiv.sumCongr a b).trans e) := by
  have r := (relabel X (fun j => e (.inl j)) (route_reTen _ a)).mul
    (relabel X (fun k => e (.inr k)) (route_reTen _ b))
  exact (r.comp (route_splitTen X e)).eq_univ (route_splitTen ..) (by simp)

theorem reTen_groupTen (e : J × K ≃ I) (a : L ≃ J) :
    reTen (fun j => univ.ten fun k => X (e (j,k))) a ⊚ groupTen X e =
      groupTen X ((a.prodCongr (.refl _)).trans e) :=
  ((block X (fun j k => e (j,k)) (route_reTen _ a)).comp (route_groupTen X e)).eq_univ
    (route_groupTen ..) (by simp)

theorem ten_reTen_groupTen (e : J × K ≃ I) (b : L ≃ K) :
    univ.ten (fun j => reTen (fun k => X (e (j,k))) b) ⊚ groupTen X e =
      groupTen X (((Equiv.refl _).prodCongr b).trans e) := by
  have r := Route.ten (s := univ) fun j _ => relabel X (fun k => e (j,k)) (route_reTen _ b)
  exact (r.comp (route_groupTen X e)).eq_univ (route_groupTen ..) (by simp)

theorem swap_splitTen (e : J ⊕ K ≃ I) :
    (univ.ten fun j => X (e (.inl j))).swap (univ.ten fun k => X (e (.inr k))) ⊚
      splitTen X e =
    splitTen X ((Equiv.sumComm _ _).trans e) := by
  have r := Route.swap (X := X) (univ.toList.map fun j => e (.inl j))
    (univ.toList.map fun k => e (.inr k))
  simp only [List.ten_map, Finset.ten_toList] at r
  exact (r.comp (route_splitTen X e)).eq_univ (route_splitTen ..) rfl

theorem splitTen_assoc (e : L ⊕ K ≃ I) (a : J ⊕ M ≃ L)
    (f : J ⊕ N ≃ I) (b : M ⊕ K ≃ N)
    (hj : ∀ j, e (.inl (a (.inl j))) = f (.inl j))
    (hm : ∀ m, e (.inl (a (.inr m))) = f (.inr (b (.inl m))))
    (hk : ∀ k, e (.inr k) = f (.inr (b (.inr k)))) :
    splitTen (fun l => X (e (.inl l))) a * (univ.ten fun k => X (e (.inr k))).id ⊚
      splitTen X e =
    (univ.ten fun j => X (f (.inl j))).id * splitTen (fun n => X (f (.inr n))) b ⊚
      splitTen X f := by
  have r := (relabel X (fun l => e (.inl l)) (route_splitTen _ a)).mul
    (id_relabel X (fun k => e (.inr k)))
  have s := (id_relabel X (fun j => f (.inl j))).mul
    (relabel X (fun n => f (.inr n)) (route_splitTen _ b))

  apply (r.comp (route_splitTen X e)).eq_univ (s.comp (route_splitTen X f))
  simp [hj,hm,hk]

theorem groupTen_assoc (e : L × K ≃ I) (a : J × M ≃ L)
    (f : J × N ≃ I) (b : M × K ≃ N)
    (h : ∀ j m k, e (a (j,m),k) = f (j,b (m,k))) :
    groupTen (fun l => univ.ten fun k => X (e (l,k))) a ⊚ groupTen X e =
      univ.ten (fun j => groupTen (fun n => X (f (j,n))) b) ⊚ groupTen X f := by
  have r := block X (fun l k => e (l,k)) (route_groupTen _ a)
  have s := Route.ten (s := univ) fun j _ =>
    relabel X (fun n => f (j,n)) (route_groupTen _ b)
  apply (r.comp (route_groupTen X e)).eq_univ (s.comp (route_groupTen X f))
  simp [h]

variable {P : Type*} [Fintype P]

theorem splitTen_groupTen (e : L × K ≃ I) (a : J ⊕ M ≃ L)
    (f : N ⊕ P ≃ I) (b : J × K ≃ N) (c : M × K ≃ P)
    (hj : ∀ j k, e (a (.inl j),k) = f (.inl (b (j,k))))
    (hm : ∀ m k, e (a (.inr m),k) = f (.inr (c (m,k)))) :
    splitTen (fun l => univ.ten fun k => X (e (l,k))) a ⊚ groupTen X e =
      groupTen (fun n => X (f (.inl n))) b * groupTen (fun p => X (f (.inr p))) c ⊚
        splitTen X f := by
  have r := block X (fun l k => e (l,k)) (route_splitTen _ a)
  have s := (relabel X (fun n => f (.inl n)) (route_groupTen _ b)).mul
    (relabel X (fun p => f (.inr p)) (route_groupTen _ c))
  apply (r.comp (route_groupTen X e)).eq_univ (s.comp (route_splitTen X f))
  simp [hj,hm]

theorem splitTen_empty_left [IsEmpty J] (e : J ⊕ K ≃ I)
    (a : K ≃ I) (h : ∀ k, e (.inr k) = a k) :
    splitTen X e = reTen X a :=
  (route_splitTen ..).eq_univ (route_reTen ..) (by simp [h])

theorem splitTen_empty_right [IsEmpty K] (e : J ⊕ K ≃ I)
    (a : J ≃ I) (h : ∀ j, e (.inl j) = a j) :
    splitTen X e = reTen X a :=
  (route_splitTen ..).eq_univ (route_reTen ..) (by simp [h])

theorem univ_toList_unique [Subsingleton J] (j : J) : univ.toList = [j] := by
  have h : univ = ({j} : Finset J) := by
    ext i; simp [show i = j from Subsingleton.elim ..]
  simp [h]

theorem groupTen_unique_left [Subsingleton J] (e : J × K ≃ I)
    (j : J) (a : K ≃ I) (h : ∀ k, e (j,k) = a k) :
    groupTen X e = reTen X a :=
  (route_groupTen ..).eq_univ (route_reTen ..) (by simp [univ_toList_unique j,h])

theorem groupTen_unique_right [Subsingleton K] (e : J × K ≃ I)
    (k : K) (a : J ≃ I) (h : ∀ j, e (j,k) = a j) :
    groupTen X e = reTen X a :=
  (route_groupTen ..).eq_univ (route_reTen ..) (by
    simp [univ_toList_unique k,h]
    generalize (univ : Finset J).toList = l
    induction l with
    | nil => simp
    | cons j l ih => simp [ih])

private theorem pairwise_univ (h : Pairwise fun i j => (X i).Apart (X j)) :
    univ.toList.Pairwise fun i j => (X i).Apart (X j) :=
  (nodup_toList _).imp (fun ne => h ne)

theorem reTen_of_apart (e : J ≃ I) (h : Pairwise fun i j => (X i).Apart (X j)) :
    reTen X e = (univ.ten X).id :=
  (route_reTen ..).eq_id_of_apart (pairwise_univ _ h)

theorem splitTen_of_apart (e : J ⊕ K ≃ I) (h : Pairwise fun i j => (X i).Apart (X j)) :
    splitTen X e = (univ.ten X).id :=
  (route_splitTen ..).eq_id_of_apart (pairwise_univ _ h)

theorem groupTen_of_apart (e : J × K ≃ I) (h : Pairwise fun i j => (X i).Apart (X j)) :
    groupTen X e = (univ.ten X).id :=
  (route_groupTen ..).eq_id_of_apart (pairwise_univ _ h)

theorem groupTen'_of_apart {τ : J → Type*} [∀ j, Fintype (τ j)]
    (e : (Σ j : J, τ j) ≃ I) (h : Pairwise fun i j => (X i).Apart (X j)) :
    groupTen' X e = (univ.ten X).id :=
  (route_groupTen' ..).eq_id_of_apart (pairwise_univ _ h)

end Ob

namespace Route

theorem via_interchange (X : I → C.Ob) (a b c d : List I) :
    Route X ((a ++ b) ++ (c ++ d)) ((a ++ c) ++ (b ++ d))
      (interchange (a.ten X) (b.ten X) (c.ten X) (d.ten X)) := by
  have r := ((Route.id (X := X) a).mul (.swap b c)).mul (.id d)
  simpa [interchange] using r

theorem via_unzipWord (X : I → C.Ob) (a b : J → List I) (l : List J) :
    Route X (l.flatMap fun j => a j ++ b j) (l.flatMap a ++ l.flatMap b)
      (unzipWord l (fun j => (a j).ten X) (fun j => (b j).ten X)) := by
  induction l with
  | nil => simpa [id_one] using Route.id (X := X) []
  | cons j l ih =>
    have r := (via_interchange X (a j) (b j) _ _).comp ((Route.id _).mul ih)
    simpa only [List.ten_flatMap, List.ten_append, List.flatMap_cons, unzipWord_cons] using r

theorem via_unzipTen (X : I → C.Ob) (a b : J → List I) (s : Finset J) :
    Route X (s.toList.flatMap fun j => a j ++ b j) (s.toList.flatMap a ++ s.toList.flatMap b)
      (unzipTen s (fun j => (a j).ten X) (fun j => (b j).ten X)) :=
  via_unzipWord ..

end Route

namespace Ob
open Route (relabel)

variable {P : Type*}
variable [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype M] [Fintype N] [Fintype P]
variable (X : I → C.Ob)

theorem ten_splitTen_groupTen (e : K × L ≃ I) (a : J ⊕ M ≃ L)
    (f : N ⊕ P ≃ I) (b : K × J ≃ N) (c : K × M ≃ P)
    (hj : ∀ k j, e (k,a (.inl j)) = f (.inl (b (k,j))))
    (hm : ∀ k m, e (k,a (.inr m)) = f (.inr (c (k,m)))) :
    unzipTen univ
        (fun k => univ.ten fun j => X (e (k,a (.inl j))))
        (fun k => univ.ten fun m => X (e (k,a (.inr m)))) ⊚
      univ.ten (fun k => splitTen (fun l => X (e (k,l))) a) ⊚
      groupTen X e =
    groupTen (fun n => X (f (.inl n))) b * groupTen (fun p => X (f (.inr p))) c ⊚
      splitTen X f := by
  have r := Route.ten (s := univ) fun k _ =>
    relabel X (fun l => e (k,l)) (route_splitTen _ a)
  simp only [List.map_append, List.map_map, Function.comp_def] at r
  have u := Route.via_unzipTen X
    (fun k => univ.toList.map fun j => e (k,a (.inl j)))
    (fun k => univ.toList.map fun m => e (k,a (.inr m))) univ
  simp only [List.ten_map, Finset.ten_toList] at u
  have s := (relabel X (fun n => f (.inl n)) (route_groupTen _ b)).mul
    (relabel X (fun p => f (.inr p)) (route_groupTen _ c))
  apply (u.comp (r.comp (route_groupTen X e))).eq_univ (s.comp (route_splitTen X f))
  simp [List.map_flatMap, Function.comp_def, hj,hm]

/-- The two ways to split a two-by-two. -/
theorem splitTen_interchange {Q R : Type*} [Fintype Q] [Fintype R]
    (e : N ⊕ P ≃ I) (a : J ⊕ K ≃ N) (b : L ⊕ M ≃ P)
    (f : Q ⊕ R ≃ I) (c : J ⊕ L ≃ Q) (d : K ⊕ M ≃ R)
    (hj : ∀ j, e (.inl (a (.inl j))) = f (.inl (c (.inl j))))
    (hk : ∀ k, e (.inl (a (.inr k))) = f (.inr (d (.inl k))))
    (hl : ∀ l, e (.inr (b (.inl l))) = f (.inl (c (.inr l))))
    (hm : ∀ m, e (.inr (b (.inr m))) = f (.inr (d (.inr m)))) :
    interchange
      (univ.ten fun j => X (e (.inl (a (.inl j)))))
      (univ.ten fun k => X (e (.inl (a (.inr k)))))
      (univ.ten fun l => X (e (.inr (b (.inl l)))))
      (univ.ten fun m => X (e (.inr (b (.inr m))))) ⊚
      splitTen (fun n => X (e (.inl n))) a * splitTen (fun p => X (e (.inr p))) b ⊚
      splitTen X e =
    splitTen (fun q => X (f (.inl q))) c * splitTen (fun r => X (f (.inr r))) d ⊚
      splitTen X f := by
  have left := (relabel X (fun n => e (.inl n)) (route_splitTen _ a)).mul
    (relabel X (fun p => e (.inr p)) (route_splitTen _ b))
  simp only [List.map_append, List.map_map, Function.comp_def] at left
  have r := (Route.via_interchange X _ _ _ _).comp (left.comp (route_splitTen X e))
  simp only [List.ten_map, Finset.ten_toList] at r
  have s := (relabel X (fun q => f (.inl q)) (route_splitTen _ c)).mul
    (relabel X (fun r => f (.inr r)) (route_splitTen _ d))
  apply r.eq_univ (s.comp (route_splitTen X f))
  simp [Function.comp_def,hj,hk,hl,hm]

end Ob
end OAI.NumberTheory.BSD.RADCOM.Sheet
