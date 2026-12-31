module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Hull
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Locker
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RkLength
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MonoDegree

/-!
# Tape slot interpolation interface
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier

open NumberTheory.Langlands

open ArithmeticIntersections Arith Filter
open scoped Ac Topology

variable {R : Arith} {V T : R.Bundle}


variable {P : PrimePlaces R} {L : ℝ}

abbrev gate (t : Tape P L) (w : ℝ) (b : Box L) : (t.T w).Cut := (t.evG b w).ker

def Apart (a b : Box L) : Prop := Disjoint a.band.region b.band.region

structure Yard [R.Coherent] (S : Scalar R) (t : Tape P L) : Prop where
  valid : t.Valid
  uses (p) : p ∈ t.uses
  has {w} : 0 ≤ w → ∀ b, S.Has (gate t w b)
  size {w} {b : Box L} : b.mass ≤ w → slack (gate t w b) = t.mult * b.mass
  separate {w} {ι : Type} [Fintype ι] (a : Box L) (b : ι → Box L) :
    Pairwise (fun i j => Apart (b i) (b j)) → (∀ i, Apart a (b i)) →
    a.mass + ∑ i, (b i).mass = w →
    let s := gate t w a
    let r := joint (fun i => gate t w (b i))
    slack r = t.mult * ∑ i, (b i).mass ∧ s ⊔ r = ⊤ ∧ s ⊓ r = ⊥

lemma paid_gate (t : Tape P L) (w : ℝ) (b : Box L) : Paid (gate t w b) :=
  Bundle.rational_ker ..

lemma fee_ker (hv : V.Neutral) (f : Mor V.obj T.obj)
    (h : slack (V.map T f).ker = T.rank) :
    fee (V.map T f).ker ≤ T.deg := by
  have k : rk (V.map T f).ker = R.rk f.ker.obj := by
    rw [← Bundle.fiber_ker]
    exact V.rank_fiber _
  have d : R.deg V.obj = 0 := hv.deg
  rw [slack, k, V.rank_eq_rk, T.rank_eq_rk] at h
  have q : R.rk f.range.obj = R.rk T.obj := by
    rw [← f.push_top, R.rk_push, R.rk_top, top_inf_eq, h]
  have p : fee (V.map T f).ker = R.deg f.range.obj := by
    rw [fee, (V.isSat_ker T f).d_eq, EReal.toReal_coe,
      ← f.push_top, R.deg_push, R.deg_top, top_inf_eq, d, zero_sub]
  rw [p]
  exact R.deg_le_of_monic f.range.incl_monic q

variable [R.Coherent] {S : Scalar R} {t : Tape P L}

lemma Yard.fee_bound (h : Yard S t) {w : ℝ} {b : Box L} (hw : b.mass ≤ w) :
    fee (gate t w b) ≤ (t.S b w).deg :=
  fee_ker (h.valid.neutral (b.mass_pos.le.trans hw)) _ ((h.size hw).trans (h.valid.rankS ..).symm)

lemma apart_left {a b : Box L} (h : a.band.hi ≤ b.band.lo) : Apart a b :=
  Set.disjoint_left.mpr (fun _ ha hb => hb.1.not_ge (ha.2.trans h))

lemma Yard.comp (h : Yard S t) {w : ℝ} {a : Box L} (ha : a.mass < w) :
    ∃ s', S.Has s' ∧ gate t w a ⊔ s' = ⊤ ∧ gate t w a ⊓ s' = ⊥ := by
  let u : FBand L := a.band.shift a.band.len
  let b : Box L := ⟨u, (w - a.mass) / u.len, div_pos (sub_pos.mpr ha) u.len_pos⟩
  have cost : b.mass = w - a.mass := div_mul_cancel₀ _ u.len_pos.ne'
  have apart : Apart a b := by
    apply apart_left
    change _ ≤ a.band.lo + (a.band.hi - a.band.lo)
    linarith
  have z := (h.separate (w := w) a (fun _ : Unit => b)
    (fun i j hne => (hne (Subsingleton.elim ..)).elim)
    (fun _ => apart) (by simp [cost])).2
  refine ⟨gate t w b, h.has (a.mass_pos.le.trans ha.le) b, ?_⟩
  simpa [joint] using z

def Yard.station (h : Yard S t) {w : ℝ} {a : Box L} (ha : a.mass < w) : Slot S where
  T := t.T w
  neutral := h.valid.neutral (a.mass_pos.le.trans ha.le)
  s := gate t w a
  paid := paid_gate ..
  pos := (h.size ha.le).symm ▸ mul_pos h.valid.mult_pos a.mass_pos
  has := h.has (a.mass_pos.le.trans ha.le) a
  comp := h.comp ha

lemma Yard.bays (h : Yard S t) {w : ℝ} {ι : Type} [Fintype ι]
    (a : Box L) (b : ι → Box L)
    (p : Pairwise (fun i j => Apart (b i) (b j))) (g : ∀ i, Apart a (b i))
    (m : a.mass + ∑ i, (b i).mass = w) :
    Bays (gate t w a) (fun i => gate t w (b i)) := by
  obtain ⟨e, f, -⟩ := h.separate a b p g m
  refine ⟨fun _ => paid_gate .., f, ?_⟩
  rw [e, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i hi => (h.size (by
    rw [← m]
    exact le_add_of_nonneg_of_le a.mass_pos.le
      (Finset.single_le_sum (fun j _ => (b j).mass_pos.le) hi))).symm)

end OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier
