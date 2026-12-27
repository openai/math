module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.ChartProof.Block
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

/-!
# Finite carving

The two-list rule for lattice operations. Finite decision trees testing
coordinates, with an age threshold at each leaf, carve out exactly
matching rank and event measure. These trees form a sublattice.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.ChartProof

open SharedCat
open Set Function MeasureTheory Filter
open scoped Classical

structure Laws (D : Type) [Fintype D] {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] where
  age : J → Set Ω
  ageMeas (a) : MeasurableSet (age a)
  ageMono : Monotone age
  slab : D → J → Set Ω
  slabMeas (i t) : MeasurableSet (slab i t)
  slabMono (i) : Monotone (slab i)
  ageTop : age 1 =ᵐ[μ] univ
  ageZero : age 0 =ᵐ[μ] (∅ : Set Ω)
  slabTop (i) : slab i 1 =ᵐ[μ] univ
  prob (a) (y : D → J) : μ.real (age a ∩ ⋂ i, slab i (y i)) = a.val * ∏ i, (y i).val

variable {X : Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {D : Type} [Fintype D]
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (M : Mosaic D X) (L : Laws D μ)

def bandMix (w s t : Set Ω) := (s ∩ w) ∪ (t ∩ wᶜ)

inductive Carve (M : Mosaic D X) (L : Laws D μ) : X → Set Ω → Prop
| leaf (a) : Carve M L (M.age a) (L.age a)
| branch (i t) {x y u v} (l : Carve M L x u) (r : Carve M L y v) :
    Carve M L ((M.fork i t).mix x y) (bandMix (L.slab i t) u v)

namespace Carve

variable {M L} {x y : X} {u v : Set Ω}

lemma meas (h : Carve M L x u) : MeasurableSet u := by
  induction h with
  | leaf => exact L.ageMeas _
  | branch _ _ _ _ l r => exact (l.inter (L.slabMeas ..)).union (r.inter (L.slabMeas ..).compl)

lemma split (h : Carve M L x u) (i t) : (M.fork i t).Splits x := by
  induction h with
  | leaf => exact M.age_split ..
  | branch _ _ _ _ l r => exact (l.inf (M.l_split ..)).sup (r.inf (M.r_split ..))

lemma comp (h : Carve M L x u) : IsComplemented x := by
  induction h with
  | leaf => exact M.comp _
  | branch _ _ l r hl hr =>
    exact Fork.mix_comp (by rw [M.span]; exact M.root_comp) (l.split ..) (r.split ..) hl hr

lemma le (h : Carve M L x u) : x ≤ M.root := by
  induction h with
  | leaf => exact M.block_root ..
  | branch _ _ _ _ l r => exact sup_le (inf_le_of_left_le l) (inf_le_of_left_le r)

lemma lattice (h : Carve M L x u) (k : Carve M L y v) :
    Carve M L (x ⊔ y) (u ∪ v) ∧ Carve M L (x ⊓ y) (u ∩ v) := by
  let R (x y : X) (u v : Set Ω) :=
    Carve M L (x ⊔ y) (u ∪ v) ∧ Carve M L (x ⊓ y) (u ∩ v)
  have flip {x y u v} : R x y u v → R y x v u := by
    simp [R,sup_comm,inf_comm,union_comm,inter_comm]
  have base {a b} (hab : a ≤ b) : R (M.age a) (M.age b) (L.age a) (L.age b) := by
    unfold R
    rw [sup_eq_right.mpr (M.age_mono hab), inf_eq_left.mpr (M.age_mono hab),
      union_eq_self_of_subset_left (L.ageMono hab), inter_eq_self_of_subset_left (L.ageMono hab)]
    exact ⟨.leaf _,.leaf _⟩
  have step (i t) {x y z u v w} (l : Carve M L x u) (r : Carve M L y v)
      (k : Carve M L z w) (hl : R x z u w) (hr : R y z v w) :
      R ((M.fork i t).mix x y) z (bandMix (L.slab i t) u v) w := by
    unfold R
    let p := L.slab i t
    have eu : bandMix p u v ∪ w = bandMix p (u ∪ w) (v ∪ w) := by
      ext a; by_cases h : a ∈ p <;> simp [bandMix,h]
    have ei : bandMix p u v ∩ w = bandMix p (u ∩ w) (v ∩ w) := by
      ext a; by_cases h : a ∈ p <;> simp [bandMix,h]
    unfold p at eu ei
    rw [Fork.mix_sup (l.split ..) (r.split ..) (k.split ..), Fork.mix_inf (k.split ..), eu, ei]
    exact ⟨.branch i t hl.1 hr.1, .branch i t hl.2 hr.2⟩
  change R x y u v
  induction h with
  | leaf a =>
    apply flip
    induction k with
    | leaf b => exact (le_total b a).elim base (fun h => flip (base h))
    | branch i t l r hl hr => exact step i t l r (.leaf _) hl hr
  | branch i t l r hl hr => exact step i t l r k hl hr


lemma sup (h : Carve M L x u) (k : Carve M L y v) : Carve M L (x ⊔ y) (u ∪ v) :=
  (h.lattice k).1

lemma inf (h : Carve M L x u) (k : Carve M L y v) : Carve M L (x ⊓ y) (u ∩ v) :=
  (h.lattice k).2

end Carve

namespace Laws

def box (p : D → J) := ⋂ i, L.slab i (p i)

lemma boxMeas (p) : MeasurableSet (L.box p) := .iInter (fun _ => L.slabMeas ..)

lemma boxTop : L.box 1 =ᵐ[μ] univ := by
  filter_upwards [ae_all_iff.mpr L.slabTop] with ω h
  change (ω ∈ L.box 1) = True
  suffices ω ∈ L.box 1 from eq_true this
  exact mem_iInter.mpr fun i => (h i).mpr trivial

lemma boxInter (p) (i t) :
    L.box p ∩ L.slab i t = L.box (update p i (min (p i) t)) := by
  have e : L.slab i (min (p i) t) = L.slab i (p i) ∩ L.slab i t := by
    rcases le_total (p i) t with h|h
    · rw [min_eq_left h, inter_eq_self_of_subset_left (L.slabMono i h)]
    · rw [min_eq_right h, inter_eq_self_of_subset_right (L.slabMono i h)]
  ext ω
  simp only [box, mem_inter_iff, mem_iInter]
  constructor
  · rintro ⟨h,k⟩ j
    by_cases hj : j = i
    · rw [hj,update_self,e]
      exact ⟨h _,k⟩
    · rw [update_of_ne hj]
      exact h _
  · intro h
    have hi := h i
    rw [update_self,e] at hi
    refine ⟨fun j => ?_,hi.2⟩
    by_cases hj : j = i
    · rw [hj]; exact hi.1
    · simpa only [update_of_ne hj] using h j

end Laws


/-! ## Mixed moments against positively-oriented boxes -/

structure Probe (p : D → J) (x : X) : Prop where
  split : ∀ i t, (M.fork i t).Splits x
  cut : ∀ a, M.age a ⊓ x = M.block a p forward

variable {M L}

lemma Probe.root (M : Mosaic D X) : Probe M 1 M.root where
  split i t := M.age_top ▸ M.age_split i t 1
  cut _ := inf_eq_left.mpr (M.block_root ..)

lemma Probe.next {p : D → J} {x : X} (h : Probe M p x) (i t) :
    Probe M (update p i (min (p i) t)) (x ⊓ (M.fork i t).l) where
  split j u := (h.split j u).inf (M.l_split ..)
  cut a := by rw [← inf_assoc, h.cut, M.mask_inf]

lemma probMix (u : Set Ω) {w v s : Set Ω}
    (hw : MeasurableSet w) (hv : MeasurableSet v) (hs : MeasurableSet s) :
    μ.real (bandMix w u v ∩ s) = μ.real (u ∩ (s ∩ w)) +
      (μ.real (v ∩ s) - μ.real (v ∩ (s ∩ w))) := by
  have e : bandMix w u v ∩ s = (u ∩ (s ∩ w)) ∪ ((v ∩ s) \ w) := by
    ext a; by_cases h : a ∈ w <;> simp [bandMix,h]
  rw [e, measureReal_union (disjoint_left.mpr (fun _ a b => b.2 a.2.2)) ((hv.inter hs).diff hw),
    ← inter_assoc v, eq_sub_of_add_eq' (measureReal_inter_add_sdiff (μ := μ) (s := v ∩ s) hw)]


lemma Fork.sizeMix {s : Fork X} (x) {y z} (hy : s.Splits y) (hz : s.Splits z) :
    size (s.mix x y ⊓ z) = size (x ⊓ (z ⊓ s.l)) +
      (size (y ⊓ z) - size (y ⊓ (z ⊓ s.l))) := by
  rw [s.mix_inf hz, mix, s.plus_size inf_le_right inf_le_right,
    (hy.inf hz).size_eq, ← inf_assoc, ← inf_assoc, add_sub_cancel_left]

namespace Carve

variable {x : X} {u : Set Ω}

lemma moment (h : Carve M L x u) {p : D → J} {z} (hz : Probe M p z) :
    size (x ⊓ z) = size M.root * μ.real (u ∩ L.box p) := by
  induction h generalizing p z with
  | leaf => rw [hz.cut,M.rank,Laws.box,L.prob,mul_assoc]
  | branch i t l r hl hr =>
    rw [Fork.sizeMix _ (r.split ..) (hz.split ..),
      probMix _ (L.slabMeas ..) r.meas (L.boxMeas p),
      hl (hz.next ..), hr hz, hr (hz.next ..), L.boxInter, mul_add, mul_sub]

lemma size_eq (h : Carve M L x u) :
    size x = size M.root * μ.real u := by
  have e : (u ∩ L.box 1 : Set Ω) =ᵐ[μ] u := by
    filter_upwards [L.boxTop] with ω h
    change (_ ∧ _) = (ω ∈ u)
    simp [show ω ∈ L.box 1 from h.mpr trivial]
  simpa only [inf_eq_left.mpr h.le,measureReal_congr e] using h.moment (.root M)

end Carve
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.ChartProof
