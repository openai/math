module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Scene.Track

/-!
# Parallel leaf calculus along a path
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Scene

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory P3.Stars P4

section

variable {ι M : Type*} [Monoid M]

def Cross (s : Finset ι) (f g : ι → M) : Prop :=
  (s : Set ι).Pairwise fun i j => Commute (f i) (g j)

variable {s t : Finset ι} {f g : ι → M}

namespace Cross

lemma at_pair (c : Cross s f g) {i j} (hi : i ∈ s) (hj : j ∈ s) (ne : i ≠ j) :
    Commute (f i) (g j) := c hi hj ne

lemma mono (c : Cross s f g) (le : t ⊆ s) : Cross t f g :=
  fun _ hi _ hj => c.at_pair (le hi) (le hj)

lemma symm (c : Cross s f g) : Cross s g f :=
  fun _ hi _ hj ne => (c hj hi ne.symm).symm

variable [DecidableEq ι] {i : ι}

lemma peel (c : Cross (insert i s) f f) (hi : i ∉ s) :
    nprod (insert i s) f = f i * nprod s f := by
  rw [nprod_eq_noncommProd c,
    nprod_eq_noncommProd (c.mono (Finset.subset_insert ..))]
  exact Finset.noncommProd_insert_of_notMem _ _ _ _ hi

lemma last (c : Cross (insert i s) f f) (hi : i ∉ s) :
    nprod (insert i s) f = nprod s f * f i := by
  rw [c.peel hi]
  apply Commute.nprod_right
  exact fun _ hj => c.at_pair (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem hj)
    (ne_of_mem_of_not_mem hj hi).symm

lemma take (c : Cross s f f) (hi : i ∈ s) :
    nprod s f = nprod (s.erase i) f * f i := by
  have e := Finset.insert_erase hi
  conv_lhs => rw [← e]
  exact (show Cross (insert i _) f f by rwa [e]).last (Finset.notMem_erase _ _)

end Cross

lemma product (cf : Cross s f f) (cg : Cross s g g) (c : Cross s f g) :
    nprod s (fun i => f i * g i) = nprod s f * nprod s g := by
  change nprod s (f*g) = _
  rw [nprod_eq_noncommProd (Finset.noncommProd_mul_distrib_aux cf cg c.symm),
    nprod_eq_noncommProd cf,nprod_eq_noncommProd cg]
  exact Finset.noncommProd_mul_distrib f g _ _ c.symm

lemma similar (cf : Cross s f f) (cg : Cross s g g) (c : Cross s f g)
    {x : M} (h : ∀ i ∈ s, f i * x = g i * x) :
    nprod s f * x = nprod s g * x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    have sub := Finset.subset_insert i s
    have cm : Commute (f i) (nprod s g) :=
      .nprod_right fun _ hj => c.at_pair (Finset.mem_insert_self ..) (sub hj)
        (ne_of_mem_of_not_mem hj hi).symm
    rw [cf.peel hi,cg.last hi,mul_assoc,ih (cf.mono sub) (cg.mono sub) (c.mono sub)
      (fun _ hj => h _ (sub hj)),cm.left_comm,h i (Finset.mem_insert_self ..),mul_assoc]

end

section
variable {ι M : Type*} [DecidableEq ι] [Semiring M]
  {s t : Finset ι} {f g : ι → M}

private def trunc (s : Finset ι) (f : ι → M) (i) := if i ∈ s then f i else 0

private lemma Cross.truncated (c : Cross s f g) :
    CrossComm (trunc s f) (trunc s g) := by
  intro i j ne
  unfold trunc
  split
  · split
    · exact c ‹_› ‹_› ne
    · exact .zero_right _
  · exact .zero_left _

private lemma same_trunc (le : t ⊆ s) :
    nprod t (trunc s f) = nprod t f :=
  nprod_congr fun _ hi => _root_.ite_eq_left (le hi)

lemma expand (cf : Cross s f f) (cg : Cross s g g) (c : Cross s f g) :
    nprod s (fun i => f i + g i) =
      ∑ t ∈ s.powerset, nprod (s \ t) f * nprod t g := by
  have e : nprod s (fun i => f i + g i) =
      nprod s (fun i => trunc s f i + trunc s g i) :=
    nprod_congr fun i hi => by simp [trunc,hi]
  rw [e,nprod_add cg.truncated cf.truncated c.symm.truncated]
  refine Finset.sum_congr rfl fun _ ht => ?_
  rw [same_trunc Finset.sdiff_subset, same_trunc (Finset.mem_powerset.mp ht)]

end

variable {s : Scene} {d : ℕ}

lemma Path.has (w : s.Path d) (i) : w.r i ∉ w.todo :=
  fun h => Path.fresh h i rfl

namespace Booth

variable {C : Type*} [Category* C] [Preadditive C] (b : s.Booth C)

def Local (J : Finset s.Node) (i : s.Node) (x : b.Op) : Prop :=
  ∀ y, (∀ r, r ∉ J → Commute y (b.reset r i)) →
    (∀ A : s.Region, (∀ j ∈ J, i ≠ j → A.Away j) → Commute y (b.cut A)) →
    Commute y x

def Grove (J : Finset s.Node) (f : s.Node → b.Op) : Prop :=
  ∀ i ∈ J, b.Local J i (f i)

variable {b} {i j r : s.Node} {I J : Finset s.Node}
  {x y : b.Op} {f g : s.Node → b.Op} {A : s.Region}

namespace Local

lemma mono (h : b.Local J i x) (le : I ⊆ J) : b.Local I i x :=
  fun z p q => h z (fun _ hr => p _ (fun h => hr (le h))) (fun _ a => q _ (fun _ hi => a _ (le hi)))

lemma reset (hr : r ∉ J) : b.Local J i (b.reset r i) :=
  fun _ p _ => p _ hr

lemma cut (a : ∀ j ∈ J, i ≠ j → A.Away j) : b.Local J i (b.cut A) :=
  fun _ _ q => q _ a

lemma first (hr : r ∉ J) : b.Local J i (b.cut (s.first r i)) :=
  .cut fun _ hj => first_away (ne_of_mem_of_not_mem hj hr).symm

lemma zero : b.Local J i 0 := fun _ _ _ => .zero_right _
lemma one : b.Local J i 1 := fun _ _ _ => .one_right _

lemma neg (h : b.Local J i x) : b.Local J i (-x) :=
  fun z p q => (h z p q).neg_right

lemma add (h : b.Local J i x) (k : b.Local J i y) : b.Local J i (x + y) :=
  fun z p q => (h z p q).add_right (k z p q)

lemma mul (h : b.Local J i x) (k : b.Local J i y) : b.Local J i (x * y) :=
  fun z p q => (h z p q).mul_right (k z p q)

lemma sub (h : b.Local J i x) (k : b.Local J i y) : b.Local J i (x - y) :=
  fun z p q => (h z p q).sub_right (k z p q)

lemma sum {ι : Type*} {a : Finset ι} {u : ι → b.Op}
    (h : ∀ r ∈ a, b.Local J i (u r)) : b.Local J i (∑ r ∈ a, u r) :=
  fun z p q => .sum_right _ _ _ fun _ hr => h _ hr z p q

lemma commute_cut (h : b.Local J i x) (a : A.Away i) : Commute (b.cut A) x :=
  h _ (fun _ _ => b.commute_cut _ a) (fun _ _ => b.cut_comm ..)

lemma commute (h : b.Local J i x) (k : b.Local J j y)
    (hi : i ∈ J) (hj : j ∈ J) (ne : i ≠ j) : Commute x y := by
  apply k
  · intro t ht
    symm
    apply h
    · intro r hr
      exact b.reset_comm ne.symm (ne_of_mem_of_not_mem hi ht).symm (ne_of_mem_of_not_mem hj hr).symm
    · exact fun _ a => (b.commute_cut _ (a _ hj ne)).symm
  · exact fun _ a => (h.commute_cut (a _ hi ne.symm)).symm

end Local

namespace Grove

lemma mono (h : b.Grove J f) (le : I ⊆ J) : b.Grove I f :=
  fun _ hi => (h _ (le hi)).mono le

lemma cross (h : b.Grove J f) (k : b.Grove J g) : Cross J f g :=
  fun _ hi _ hj => (h _ hi).commute (k _ hj) hi hj

lemma self (h : b.Grove J f) : Cross J f f := h.cross h

lemma mul (h : b.Grove J f) (k : b.Grove J g) :
    b.Grove J (fun i => f i * g i) :=
  fun _ hi => (h _ hi).mul (k _ hi)

lemma separate (h : b.Grove J f) (k : b.Grove J g) :
    nprod J (fun i => f i * g i) = nprod J f * nprod J g :=
  product h.self k.self (h.cross k)

lemma congr (h : b.Grove J f) (k : b.Grove J g)
    (e : ∀ i ∈ J, f i * x = g i * x) : nprod J f * x = nprod J g * x :=
  similar h.self k.self (h.cross k) e

lemma expand (h : b.Grove J f) (k : b.Grove J g) :
    nprod J (fun i => f i + g i) =
      ∑ I ∈ J.powerset, nprod (J \ I) f * nprod I g :=
  Scene.expand h.self k.self (h.cross k)

lemma commute_erase (h : b.Grove J f) (k : b.Local J i x) (hi : i ∈ J) :
    Commute x (nprod (J.erase i) f) :=
  .nprod_right fun _ hj =>
    k.commute (h _ (Finset.mem_erase.mp hj).2) hi
      (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1.symm

end Grove

end Booth
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Scene
