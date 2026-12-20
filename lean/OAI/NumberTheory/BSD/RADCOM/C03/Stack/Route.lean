module
public import OAI.NumberTheory.BSD.RADCOM.C03.Stack.Ten
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Univ

/-!
# Reordering the tensor of bundles

The word-reordering arrow on the generic-fibre objects gives a bundle
isomorphism between the corresponding products, also for arrows splitting
or grouping a word.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Finset

variable (W : Coh) [W.Strict]
variable {I : Type*} {A : I → W.C.Ob} {X : I → W.G.Ob}

theorem isom_route {l k : List I} {f} (h : ∀ i ∈ l, W.Form (A i) (X i))
    (r : Route X l k f) :
    W.Isom (l.ten A) (k.ten A) f := by
  induction r with
  | id => exact (W.form_list_ten h).isom_id
  | swap =>
    rw [List.ten_append, List.ten_append]
    rw [List.forall_mem_append] at h
    have p := W.form_list_ten h.1
    have q := W.form_list_ten h.2
    rw [← p.eta, ← q.eta]
    exact W.isom_swap p.bundle q.bundle
  | mul _ _ p q =>
    rw [List.ten_append, List.ten_append]
    rw [List.forall_mem_append] at h
    exact (p h.1).mul (q h.2)
  | comp _ r p q =>
    exact (p fun i hi => h i (r.perm.mem_iff.mpr hi)).comp (q h)

theorem isom_weave {l k : List I} (h : ∀ i ∈ l, W.Form (A i) (X i))
    (p : l.Perm k) (hl : l.Nodup) :
    W.Isom (l.ten A) (k.ten A) (weave X l k) :=
  W.isom_route h (route_weave X p hl)

variable [Fintype I] {J K : Type*} [Fintype J] [Fintype K]
  (h : ∀ i, W.Form (A i) (X i))
include h

theorem isom_reTen (e : J ≃ I) :
    W.Isom (univ.ten A) (univ.ten fun j => A (e j)) (Ob.reTen X e) := by
  simpa using W.isom_route (fun i _ => h i) (Ob.route_reTen X e)

theorem isom_splitTen (e : J ⊕ K ≃ I) :
    W.Isom (univ.ten A)
      (univ.ten (fun j => A (e (.inl j))) * univ.ten (fun k => A (e (.inr k))))
      (Ob.splitTen X e) := by
  simpa using W.isom_route (fun i _ => h i) (Ob.route_splitTen X e)

theorem isom_groupTen (e : J × K ≃ I) :
    W.Isom (univ.ten A) (univ.ten fun j => univ.ten fun k => A (e (j,k)))
      (Ob.groupTen X e) := by
  simpa using W.isom_route (fun i _ => h i) (Ob.route_groupTen X e)

theorem isom_groupTen' {κ : J → Type*} [∀ j, Fintype (κ j)] (e : (Σ j, κ j) ≃ I) :
    W.Isom (univ.ten A) (univ.ten fun j => univ.ten fun k => A (e ⟨j,k⟩))
      (Ob.groupTen' X e) := by
  simpa using W.isom_route (fun i _ => h i) (Ob.route_groupTen' X e)

end OAI.NumberTheory.BSD.RADCOM.Coh
