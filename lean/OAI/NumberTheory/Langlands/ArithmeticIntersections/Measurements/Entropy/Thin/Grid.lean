module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Thin.Policy
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Thin.Tendril
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Table
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Samples.Pack
import OAI.NumberTheory.Langlands.Tensor.WidthBasic

/-!
# Wall records, tolerances and branch tests

Package walls, auxiliary records and branch tests as pads.
We pay for auxiliary records two ways: displacement from origin
(coarse, enough for lower estimate with very short displacements)
or width increment.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Thin
open PF Desk NumberField Filter
open scoped Topology
open Real (log)

set_option autoImplicit false

variable [VerticalSystem] {V : Venue} {L X : Type}
  [Finite L] [Finite X]

/-- All the records of a signal at a set of sites. -/
def sticks (V : Venue) (s : Finset Plane) (x : L → X) : Pad V L :=
  s.sup fun z => record (V.ap.site z) (info x)

lemma sticks_eq [DecidableEq (Book V.N)] (s) (x : L → X) (p i) :
    sticks V s x p i = (V.cross.loc p i).D.records (s.image V.ap.site) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sticks]; rfl
  | insert z s _ ih =>
    rw [Finset.image_insert,Scene.records_insert,← ih,
        sticks,Finset.sup_insert,record_info]
    rfl


lemma sticks_cost [SaveAPI] [Nonempty X] {s t} (h : s ⊆ t)
    (hs : ∃ v ∈ s, v.re = 0) (x : L → X) :
    Pays (sticks V s x) (sticks V t x)
      ((Tensor.meanWidth t - Tensor.meanWidth s)*log (Nat.card X)) := by
  classical
  intro p i
  have nn := mul_nonneg (sub_nonneg.mpr (Tensor.meanWidth_mono h))
    (Real.log_nonneg (show 1 ≤ (Nat.card X : ℝ) from by exact_mod_cast Nat.card_pos))
  apply (Probe.gap_le_ofReal_iff nn).mp
  unfold Pad.pack
  rw [sticks_eq, sticks_eq]
  exact (V.B.loc p i).records_gap _ h hs x

namespace Signal

variable {r : Request} (x : Signal r X)

def wallPad (V : Venue) (t : ℝ) : Pad V X :=
  x.w.sup fun z => Desk.record (V.ap.site (t • z)) (info x.π)

lemma wall_pack (t) :
    (x.wallPad V t).pack = x.wall V.B V.ap t := by
  rw [wallPad, Pad.pack_join]
  simp only [record_info]; rfl

lemma wall_straight : Straight (x.wallPad V) :=
  .join _ fun _ _ => .dot _ _ _

lemma wall_has (t) {v} (hv : v ∈ x.w) :
    Desk.record (V.ap.site (t • v)) (info x.π) ≤ x.wallPad V t :=
  Finset.le_sup (f := fun v => Desk.record (V.ap.site (t • v)) (info x.π)) hv

lemma wall_zero (t) :
    Desk.record (V.ap.site 0) (info x.π) ≤ x.wallPad V t := by
  simpa using x.wall_has t x.origin


def aux (V : Venue) (t : ℝ) : Pad V X :=
  Desk.record (V.ap.site (t • r.v)) (info x.π)

lemma aux_pack (t) : (x.aux V t).pack = x.record V.B V.ap t := by
  rw [aux, record_info]; rfl

lemma aux_straight : Straight (x.aux V) :=
  .dot _ _ _

lemma aux_short [Nonempty X] (d) {t : ℝ} (ht : 0 ≤ t) :
    Pays (x.wallPad V d) (x.aux V t) (t * (‖r.v‖ * (info x.π).size)) := by
  apply Pays.have_more _ (x.wall_zero d)
  simpa [norm_smul,abs_of_nonneg ht,mul_assoc,aux] using
    pay_record V.ap 0 (t • r.v) (info x.π)

lemma aux_cost [SaveAPI] [Nonempty X] {t} (ht : 0 ≤ t) :
    Pays (x.wallPad V t) (x.aux V t) (t * x.cost) := by
  classical
  have : Nonempty x.A := Nonempty.map x.π inferInstance
  have h := sticks_cost (V := V) (Finset.image_subset_image (f := (t • ·))
    (Finset.subset_insert r.v x.w))
    ⟨_, Finset.mem_image_of_mem _ x.origin, by simp⟩ x.π
  rw [Tensor.meanWidth_image_smul _ ht, Tensor.meanWidth_image_smul _ ht,
    ← mul_sub,mul_assoc] at h
  simp only [sticks, Finset.sup_image,Finset.sup_insert] at h
  exact h.mono le_rfl le_sup_left le_rfl


def branch (V : Venue) (t : ℝ) : Pad V X :=
  chisel r.P r.q x.π x.y (r.level t) 0

lemma branch_le [SaveAPI] {E} (v : r.Valid E) (t) :
    x.branch V t ≤ x.wallPad V t ⊔ x.aux V t := by
  refine (chisel_site _ (v.cheap t).depth (.of_forall fun _ => Request.level_le ..)).trans ?_
  rw [axis_zero]
  exact sup_le_sup (x.wall_zero t) le_rfl

lemma branch_pack (t) : (x.branch V t).pack = x.test V.B V.ap t := rfl

end Signal

variable {I : Type}

namespace Signals

variable {r : I → Request} (x : Signals r X)

def border (V : Venue) (t : ℝ) : Pad V X := ⨆ i, (x i).wallPad V t
def aux (V : Venue) (t : ℝ) : Pad V X := ⨆ i, (x i).aux V t
def branch (V : Venue) (t : ℝ) : Pad V X := ⨆ i, (x i).branch V t

lemma branch_le [SaveAPI] {E} (v : ∀ i, (r i).Valid E) (t) :
    x.branch V t ≤ x.border V t ⊔ x.aux V t := by
  rw [border,aux,join_iSup]
  exact iSup_mono fun i => (x i).branch_le (v i) _

lemma aux_zero (t) : x.aux V 0 ≤ x.border V t :=
  iSup_mono fun i => by rw [Signal.aux,zero_smul]; exact (x i).wall_zero t


variable [Fintype I]

lemma border_straight : Straight (x.border V) := .iSup fun i => (x i).wall_straight
lemma aux_straight : Straight (x.aux V) := .iSup fun i => (x i).aux_straight

lemma pack_border (t) :
    (x.border V t).pack = walls V.B V.ap x t := by
  simp [border,Pad.pack_iSup,walls,Signal.wall_pack,finprod_eq_prod_of_fintype]

lemma pack_ext (t) :
    (x.border V t).pack * (x.aux V t).pack = extensions V.B V.ap x t := by
  simp [pack_border,aux,Pad.pack_iSup,extensions,Signal.aux_pack,finprod_eq_prod_of_fintype]

lemma read_as (P : ℝ → V.B.Pack X) (t) :
    read V.B V.ap x P t = P t * (x.border V t).pack * (x.branch V t).pack := by
  simp [pack_border,branch,Pad.pack_iSup,walls,read,Signal.branch_pack,
    finprod_eq_prod_of_fintype,Finset.prod_mul_distrib,mul_assoc]

def span := ∑ i, ‖(r i).v‖ * (info (x i).π).size

lemma aux_short [Nonempty X] (d) {t} (ht : 0 ≤ t) :
    Pays (x.border V d) (x.aux V t) (t * x.span) := by
  rw [span,Finset.mul_sum]
  exact .iSup fun i => ((x i).aux_short d ht).have_more (le_iSup (fun j => (x j).wallPad V d) i)


lemma toll [SaveAPI] [Nonempty X] {P : ℝ → V.B.Pack X} {Δ}
    (h : Tolerates V.B V.ap x P Δ) {t} (ht : 0 < t) :
    P t * (x.border V t).pack * (x.aux V t).pack ≤
      V.B.shift (P t * (x.border V t).pack) (t * Δ : ℝ) := by
  rcases h with k | k
  · rw [finsum_eq_sum_of_fintype] at k
    have g : Pays (x.border V t) (x.aux V t) (t * Δ) := by
      apply Pays.mono _ le_rfl le_rfl (mul_le_mul_of_nonneg_left k ht.le)
      rw [Finset.mul_sum]
      exact .iSup fun i => ((x i).aux_cost ht.le).have_more
        (le_iSup (fun j => (x j).wallPad V t) i)
    rw [mul_assoc]
    exact g.keep.with_pack _
  · rw [mul_assoc,x.pack_ext,x.pack_border]; exact k t ht

end Signals

end Thin

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
