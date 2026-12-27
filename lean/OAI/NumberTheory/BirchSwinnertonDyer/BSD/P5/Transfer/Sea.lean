module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Panel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LaurentWindow

/-!
# Open places and pole parameters

`Sea` open places, two marked: arch, giant. We use pole vectors
on this varying set with integral coordinates.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P4 Wide Laurent

variable {I J V : Type} {T : I → ℝ} {h : V → ℝ}

/-- Integral depth, or integral pole magnitude. -/
@[ext] structure Cut (T : I → ℝ) where
  val : I → ℤ
  bound : ExpLin T (fun i => val i)

namespace Cut
instance : CoeFun (Cut T) (fun _ => I → ℤ) where coe := val

variable (p q : Cut T)

theorem moderate : Moderate T (fun i => p i) := p.bound.moderate

abbrev reindex (e : J → I) : Cut (fun j => T (e j)) :=
  ⟨_,p.bound.comp e⟩

instance : Preorder (Cut T) := Preorder.lift val

abbrev const (T : I → ℝ) (c : ℤ) : Cut T := ⟨_,.const _ (c:ℝ)⟩

instance : Zero (Cut T) := ⟨const T 0⟩
instance : One (Cut T) := ⟨const T 1⟩
instance : Add (Cut T) := ⟨fun p q => ⟨fun i => p i + q i,
  (p.bound.add q.bound).congr (by simp)⟩⟩
instance : Neg (Cut T) := ⟨fun p => ⟨fun i => -p i,p.bound.neg.congr (by simp)⟩⟩
instance : Sub (Cut T) := ⟨fun p q => ⟨fun i => p i - q i,
  (p.bound.sub q.bound).congr (by simp)⟩⟩
instance : Mul (Cut T) := ⟨fun p q => ⟨fun i => p i * q i,
  (p.bound.mul q.bound).congr (by simp)⟩⟩
instance : Max (Cut T) := ⟨fun p q => ⟨fun i => max (p i) (q i),
  (p.bound.max q.bound).congr (by simp)⟩⟩

@[simp] theorem reindex_apply (e : J → I) (j) : p.reindex e j = p (e j) := rfl
@[simp] theorem const_apply (c : ℤ) (i) : const T c i = c := rfl
@[simp] theorem zero_apply (i) : (0 : Cut T) i = 0 := rfl
@[simp] theorem one_apply (i) : (1 : Cut T) i = 1 := rfl
@[simp] theorem add_apply (i) : (p+q) i = p i + q i := rfl
@[simp] theorem neg_apply (i) : (-p) i = -p i := rfl
@[simp] theorem sub_apply (i) : (p-q) i = p i - q i := rfl
@[simp] theorem mul_apply (i) : (p*q) i = p i * q i := rfl
@[simp] theorem max_apply (i) : (max p q) i = max (p i) (q i) := rfl

theorem neg_le_neg {p q : Cut T} (h : p ≤ q) : -q ≤ -p := fun i => _root_.neg_le_neg (h i)

abbrev ceil {x : I → ℝ} (hx : ExpLin T x) : Cut T :=
  ⟨fun i => ⌈x i⌉,(hx.abs.add (.const _ 1)).of_le' (fun i => by
    rw [abs_le]
    constructor
    · linarith [Int.le_ceil (x i),neg_le_abs (x i)]
    · exact (Int.ceil_lt_add_one _).le.trans (by simp [le_abs_self]))⟩

end Cut

variable {T : Profile I}

/-- Open places and two markings. -/
structure Sea (T : Profile I) (h : V → ℝ) where
  s : I → Finset V
  bound : ExpLin T (fun i => placeHeight h (s i))
  arch : ∀ i, s i
  giant : ∀ i, s i
  apart : ∀ i, (arch i).val ≠ (giant i).val

namespace Sea
variable (s : Sea T h)

abbrev reindex (e : J → I) : Sea (T.reindex e) h :=
  ⟨_,s.bound.comp e,_,_,fun j => s.apart (e j)⟩

abbrev Place (i : I) := {v // v ∈ s.s i}
abbrev Channel := ∀ i, s.Place i

theorem small : SmallSet h T s.s := s.bound.moderate

theorem nonempty (i) : Nonempty (s.Place i) := ⟨s.arch i⟩

theorem place (v : s.Channel) : ExpLin T (fun i => h (v i)) :=
  s.bound.of_le' (fun i => abs_le_placeHeight h (v i).property)

theorem card : ExpLin T (fun i => (s.s i).card) :=
  s.bound.of_le' (fun _ => by rw [abs_of_nonneg (by positivity)]; exact card_le_placeHeight ..)

abbrev rest : Cut T :=
  ⟨fun i => ((s.s i).card : ℤ)-2, (s.card.sub (.const _ 2)).congr (by simp)⟩

theorem rest_nonneg : 0 ≤ s.rest := by
  intro i
  classical
  have hs : ({(s.arch i).val,(s.giant i).val} : Finset V) ⊆ s.s i :=
    Finset.insert_subset (s.arch i).property (Finset.singleton_subset_iff.mpr (s.giant i).property)
  have e := Finset.card_le_card hs
  simp [s.apart] at e
  change 0 ≤ (_:ℤ)-2
  omega

end Sea

/-- Integral pole caps. `other` holds all the coordinates away
from the two marked ones (its entries at the marked ones are ignored). -/
structure Caps (s : Sea T h) where
  a : Cut T
  g : Cut T
  other : Cut (fun z : Sigma s.Place => T z.1)

/-- Arch pole p, giant pole q, common pole r at the other opens. -/
abbrev Sea.triple (s : Sea T h) (p q r : Cut T) : Caps s :=
  ⟨p,q,r.reindex Sigma.fst⟩

namespace Caps

variable {s : Sea T h} (x : Caps s)

abbrev reindex (e : J → I) : Caps (s.reindex e) :=
  ⟨x.a.reindex e, x.g.reindex e, x.other.reindex (fun z : Sigma (s.reindex e).Place => ⟨e z.1,z.2⟩)⟩

open Classical in
def pickAt (v a g : V) (j p q : ℤ) : ℤ :=
  if v = a then p else if v = g then q else j

abbrev pick (i : I) (v : s.Place i) : ℤ :=
  pickAt v.val (s.arch i).val (s.giant i).val (x.other ⟨i,v⟩) (x.a i) (x.g i)

abbrev pole (i : I) : Pole V :=
  patch (s.s i) 0 (fun v => x.pick i v)

variable (i : I)

theorem unmarked {v : s.Place i} (ha : v.val ≠ (s.arch i).val) (hg : v.val ≠ (s.giant i).val) :
    x.pick i v = x.other ⟨i,v⟩ := by simp [pick,pickAt,ha,hg]

@[simp] theorem pick_arch : x.pick i (s.arch i) = x.a i := by simp [pick,pickAt]

@[simp] theorem pick_giant : x.pick i (s.giant i) = x.g i := by
  simp [pick,pickAt,(s.apart i).symm]

theorem closed {v : V} (hv : v ∉ s.s i) : x.pole i v = 0 := by simp [pole,hv]

theorem covers : Covers (s.s i) 0 (x.pole i) := covers_patch ..

@[simp] theorem pole_open (v : s.Place i) : x.pole i v = x.pick i v := patch_val ..

theorem arch : x.pole i (s.arch i) = x.a i := by simp

theorem giant : x.pole i (s.giant i) = x.g i := by simp

theorem arch_neg : ((-x.a) i : ℝ) = - x.pole i (s.arch i) := by simp
theorem giant_neg : ((-x.g) i : ℝ) = - x.pole i (s.giant i) := by simp

theorem support : (x.pole i).support ⊆ s.s i :=
  fun _ hv => by_contra fun hn => Finsupp.mem_support_iff.mp hv (x.closed i hn)

theorem joint :
    ExpLin (fun p : Sigma s.Place => T p.1) (fun p => x.pick p.1 p.2) := by
  refine (((x.a.bound.abs.max x.g.bound.abs).comp Sigma.fst).max x.other.bound.abs).of_le'
    (fun p => ?_)
  unfold pick pickAt; split_ifs
  · exact le_max_of_le_left (le_max_left ..)
  · exact le_max_of_le_left (le_max_right ..)
  · exact le_max_right ..

theorem bound : ExpLin T (fun i => height h (x.pole i)) := by
  obtain ⟨c,_,q⟩ := x.joint.bound
  refine (s.bound.add (s.card.mul ((lin_pace T).const_mul c).exp)).of_le' (fun i => ?_)
  rw [abs_of_nonneg (height_nonneg ..)]
  refine add_le_add (placeHeight_mono h (x.support i)) ?_
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (x.support i)
    (fun _ _ _ => abs_nonneg _)) ?_
  rw [← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum (fun v hv => by
    rw [show v = (⟨_,hv⟩ : s.Place i).val by rfl,pole_open]
    exact q ⟨_,_,_⟩)

theorem small : SmallPole h T x.pole := x.bound.moderate

abbrev degree (x : Caps s) (i) := deg (x.pole i)

theorem degree_bound : ExpLin T x.degree :=
  x.bound.of_le' (fun _ => abs_deg_le_height _ _)

variable (s)

lemma triple (p q r : Cut T) :
    (s.triple p q r).pole i =
      ((fill (s.s i) 0 (r i)).update (s.giant i) (q i)).update (s.arch i) (p i) := by
  ext v
  obtain rfl|ha := eq_or_ne v (s.arch i).val
  · rw [update_self_apply,arch]
  rw [update_of_ne _ _ ha]
  obtain rfl|hg := eq_or_ne v (s.giant i).val
  · rw [update_self_apply,giant]
  rw [update_of_ne _ _ hg]
  by_cases hv : v ∈ s.s i
  · rw [fill_mem _ _ _ hv]
    rw [show v = (⟨_,hv⟩ : s.Place i).val by rfl,pole_open,unmarked _ _ ha hg]
  · rw [closed _ _ hv,fill_notMem _ _ _ hv,Finsupp.coe_zero,Pi.zero_apply]

@[simp] lemma degree_triple (p q r : Cut T) :
    (s.triple p q r).degree i =
      (p i : ℝ) + q i + r i * s.rest i := by
  rw [degree,triple,deg_update,deg_update,deg_fill_zero,
    update_of_ne _ _ (s.apart i),fill_val,fill_val]
  change _ = _ + _ * (((s.s i).card - 2 : ℤ) : ℝ)
  push_cast
  ring

end Caps
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
