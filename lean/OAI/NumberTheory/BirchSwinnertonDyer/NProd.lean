module

public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Products on finite subsets

`nprod` denotes the product over a finset in the fixed order of its `toList`.
Thus one needn't carry a proof of commutation around; with such a proof the
order doesn't matter.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
variable {ι κ M : Type*}

section Monoid
variable [Monoid M] {s t : Finset ι} {f g : ι → M}

@[elab_without_expected_type]
def nprod (s : Finset ι) (f : ι → M) : M :=
  (s.toList.map f).prod

@[simp] theorem nprod_empty : nprod ∅ f = 1 := by simp [nprod]

@[simp] theorem nprod_singleton (i : ι) : nprod {i} f = f i := by simp [nprod]

theorem nprod_congr (h : ∀ i ∈ s, f i = g i) : nprod s f = nprod s g :=
  congrArg List.prod (List.map_congr_left (by simpa))

theorem map_nprod {N F : Type*} [Monoid N] [FunLike F M N] [MonoidHomClass F M N]
    (φ : F) (s : Finset ι) (f : ι → M) :
    φ (nprod s f) = nprod s (fun i => φ (f i)) := by simp [nprod, map_list_prod, Function.comp_def]

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.Commute.nprod_right {x : M} (h : ∀ i ∈ s, Commute x (f i)) :
    Commute x (nprod s f) := Commute.list_prod_right _ _ (by simpa)

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.Commute.nprod_left {x : M} (h : ∀ i ∈ s, Commute (f i) x) :
    Commute (nprod s f) x := (Commute.nprod_right (fun i hi => (h i hi).symm)).symm

private theorem aux (l : List M) (m : Multiset M) (e : (l : Multiset M) = m) (comm) :
    l.prod = m.noncommProd comm := by subst m; simp

theorem nprod_eq_noncommProd (comm) : nprod s f = s.noncommProd f comm := by
  apply aux
  simp [←Multiset.map_coe]

theorem nprod_perm (comm : (s : Set ι).Pairwise (fun i j => Commute (f i) (f j)))
    {l : List ι} (h : (l : Multiset ι) = s.val) :
    nprod s f = (l.map f).prod := by
  rw [nprod_eq_noncommProd comm]
  symm
  apply aux
  rw [←Multiset.map_coe,h]

/-- Cross commutation away from the diagonal. -/
def CrossComm (f g : ι → M) : Prop := ∀ ⦃i j⦄, i ≠ j → Commute (f i) (g j)

abbrev NComm (f : ι → M) := CrossComm f f

theorem CrossComm.symm (h : CrossComm f g) : CrossComm g f := fun _ _ ne => (h ne.symm).symm

theorem CrossComm.pw (h : CrossComm f g) (s : Finset ι) :
    (s : Set ι).Pairwise (fun i j => Commute (f i) (g j)) := fun _ _ _ _ ne => h ne

theorem nprod_insert [DecidableEq ι] (cf : NComm f) {i : ι} (hi : i ∉ s) :
    nprod (insert i s) f = f i * nprod s f := by
  rw [nprod_eq_noncommProd (cf.pw _), nprod_eq_noncommProd (cf.pw s)]
  exact Finset.noncommProd_insert_of_notMem _ _ _ _ hi

theorem nprod_union [DecidableEq ι] (cf : NComm f) (h : Disjoint s t) :
    nprod (s ∪ t) f = nprod s f * nprod t f := by
  simp only [nprod_eq_noncommProd (cf.pw _)]
  exact Finset.noncommProd_union_of_disjoint h _ _

theorem nprod_image [DecidableEq ι] (cf : NComm f) {r : κ → ι} {u : Finset κ}
    (hinj : Set.InjOn r u) :
    nprod (u.image r) f = nprod u (fun j => f (r j)) := by
  rw [nprod_perm (cf.pw _) (l := u.toList.map r)]
  · simp [nprod,Function.comp_def]
  rw [← Multiset.map_coe,Finset.coe_toList]
  exact (Finset.image_val_of_injOn hinj).symm

theorem nprod_equiv [Fintype ι] [Fintype κ] (cf : NComm f) (r : κ ≃ ι) :
    nprod Finset.univ (fun j => f (r j)) = nprod Finset.univ f := by
  classical
  rw [←nprod_image cf r.injective.injOn,Finset.image_univ_equiv]

@[simp] theorem nprod_const (s : Finset ι) (x : M) : nprod s (fun _ => x) = x ^ s.card := by
  rw [nprod_eq_noncommProd (fun _ _ _ _ _ => Commute.refl x)]
  exact Finset.noncommProd_eq_pow_card _ _ _ x fun _ _ => rfl

theorem CrossComm.nprod_commute (h : CrossComm f g) (d : Disjoint s t) :
    Commute (nprod s f) (nprod t g) :=
  .nprod_left fun _ hi => .nprod_right fun _ hj => h (by rintro rfl; exact Finset.disjoint_left.mp d hi hj)

theorem nprod_biUnion [DecidableEq ι] (cf : NComm f) {u : κ → Finset ι}
    (dis : Pairwise (fun a b => Disjoint (u a) (u b))) (s : Finset κ) :
    nprod (s.biUnion u) f = nprod s (fun a => nprod (u a) f) := by
  classical
  have c : NComm (fun a => nprod (u a) f) := fun _ _ ne => cf.nprod_commute (dis ne)
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [nprod_insert c ha, Finset.biUnion_insert,nprod_union cf,ih]
    rw [Finset.disjoint_biUnion_right]
    intro b hb
    exact dis (by rintro rfl; contradiction)

theorem nprod_mul (cf : NComm f) (cg : NComm g) (cross : CrossComm f g) (s : Finset ι) :
    nprod s (fun i => f i * g i) = nprod s f * nprod s g := by
  change nprod s (f*g) = _
  rw [nprod_eq_noncommProd (Finset.noncommProd_mul_distrib_aux
      (cf.pw s) (cg.pw s) (cross.symm.pw s)),
    nprod_eq_noncommProd (cf.pw s),nprod_eq_noncommProd (cg.pw s)]
  exact Finset.noncommProd_mul_distrib f g _ _ (cross.symm.pw s)

end Monoid

theorem nprod_eq_prod [CommMonoid M] (s : Finset ι) (f : ι → M) :
    nprod s f = s.prod f := by
  rw [← Finset.noncommProd_eq_prod]
  exact nprod_eq_noncommProd _

section Semiring
variable [Semiring M] {f g : ι → M}

theorem NComm.add (cf : NComm f) (cg : NComm g) (cross : CrossComm f g) :
    NComm (fun i => f i + g i) :=
  fun _ _ ne => ((cf ne).add_right (cross ne)).add_left
    ((cross.symm ne).add_right (cg ne))

open Finset in
theorem nprod_add [DecidableEq ι] (cf : NComm f) (cg : NComm g) (cross : CrossComm f g)
    (s : Finset ι) :
    nprod s (fun i => g i + f i) =
      ∑ t ∈ s.powerset, nprod (s \ t) g * nprod t f := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [nprod_insert (cg.add cf cross.symm) hi,ih,add_mul,mul_sum,mul_sum,
      sum_powerset_insert hi]
    apply congrArg₂ (· + ·) <;> apply sum_congr rfl <;> intro t ht <;>
      have hit : i ∉ t := fun h => hi ((mem_powerset.mp ht) h)
    · rw [insert_sdiff_of_notMem _ hit,nprod_insert cg (by simp [hi]),mul_assoc]
    · have e : insert i s \ insert i t = s \ t := by ext; simp; aesop
      have c : Commute (f i) (nprod (s \ t) g) := .nprod_right fun j hj =>
        cross (by rintro rfl; exact hi (mem_sdiff.mp hj).1)
      rw [e,nprod_insert cf hit,c.left_comm]

variable [DecidableEq ι]

open Function in
theorem nprod_update_factor (f : ι → M) {s : Finset ι} {i : ι} (hi : i ∈ s) :
    ∃ x y, ∀ a, nprod s (update f i a) = x * (a*y) := by
  obtain ⟨l,r,e⟩ := List.append_of_mem (show i ∈ s.toList by simpa)
  have nd := s.nodup_toList
  rw [e,List.nodup_append,List.nodup_cons] at nd
  refine ⟨(l.map f).prod,(r.map f).prod,fun a => ?_⟩
  have hl : l.map (update f i a) = l.map f :=
    List.map_congr_left fun j hj => update_of_ne (nd.2.2 j hj i (by simp)) _ _
  have hr : r.map (update f i a) = r.map f :=
    List.map_congr_left fun j hj => update_of_ne (by rintro rfl; exact nd.2.1.1 hj) _ _
  simp [nprod,e,hl,hr]

open Finset in
theorem nprod_sum [Fintype ι] {K : ι → Type*} [∀ i, Fintype (K i)] (f : ∀ i, K i → M) :
    nprod univ (fun i => ∑ j, f i j) = ∑ r : ∀ i, K i, nprod univ (fun i => f i (r i)) := by
  let μ : MultilinearMap ℕ (fun _ : ι => M) M :=
    .mk' (nprod univ) (by
      intro g i a b
      obtain ⟨x,y,h⟩ := nprod_update_factor g (mem_univ i)
      rw [h,h,h,add_mul,mul_add]) (by
      intro g i c a
      obtain ⟨x,y,h⟩ := nprod_update_factor g (mem_univ i)
      rw [h,h,smul_mul_assoc,mul_smul_comm])
  exact μ.map_sum f

end Semiring

section Ring
variable [Ring M] {f g : ι → M}

theorem NComm.sub (cf : NComm f) (cg : NComm g) (cross : CrossComm f g) :
    NComm (fun i => f i - g i) :=
  fun _ _ ne => ((cf ne).sub_right (cross ne)).sub_left
    ((cross.symm ne).sub_right (cg ne))

theorem nprod_expand [DecidableEq ι] [Fintype ι]
    (cf : NComm f) (cg : NComm g) (cross : CrossComm f g) :
    nprod Finset.univ f =
      ∑ t : Finset ι, nprod tᶜ g * nprod t (fun i => f i - g i) := by
  simpa [Finset.compl_eq_univ_sdiff, add_comm] using
    nprod_add (cf.sub cg cross) cg
      (fun _ _ ne => (cross ne).sub_left (cg ne)) Finset.univ

end Ring
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5
