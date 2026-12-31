module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital.Modulus
public import OAI.NumberTheory.Langlands.Fr.Twin

import OAI.NumberTheory.Langlands.Fr.Height
import OAI.NumberTheory.Langlands.Fr.Span
import OAI.ArithmeticGeometry.Langlands.DirectedLengthGap
import OAI.NumberTheory.Langlands.Cyc.Contact

/-! Insertions on a fixed band in the slit. Stabilization of joint
contact from saturation on a bracket. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital

open ArithmeticGeometry.Langlands
open Cyc Digit Fr LatticeModifications.Period

variable {p : ℕ} [Fact p.Prime]
local notation "A" => AinfC p
local notation "R" => FrameC p
local notation "emb" => algebraMap A R


structure Band (p : ℕ) where
  a : ℝ
  b : ℝ
  left : -logP p ≤ a
  lt : a < b
  right : b ≤ 0
  small : b - a ≤ Real.log 2

namespace Band

variable (β : Band p)

abbrev seg := Set.Ioc β.a β.b

omit [Fact p.Prime] in
theorem sub : β.seg ⊆ slit p := Set.Ioc_subset_Ioc β.left β.right

open Classical in
def paint (x : Fr p Ix) (u : ℝ) := if u ∈ β.seg then x else 1

/-- Cyclotomic packet. -/
def packet (n : ℕ) (I : Finset ℕ) (z : K p) :=
  β.paint (tri (coeff n z) 1 (modulus I z))

/-- Lower scalar packet. -/
def low (I : Finset ℕ) (z : K p) :=
  β.paint (tri 0 (modulus I z) (modulus I z))

variable {x y : Fr p Ix} {z : K p} {t : ℝ}

theorem step_paint (x) : StepOn (β.paint x) (slit p) := by
  classical
  exact (StepOn.mem_Ioc ..).piecewise (.const _) (.const _)

theorem sub_paint (h : ∀ u ∈ β.seg, SubAt (t*Real.exp (-u)) x y) :
    SubTo t (β.paint x) (β.paint y) := by
  intro u _
  unfold paint; split
  · exact h u ‹_›
  · exact .refl _

theorem inside (h : ∀ d, SubAt d x 1) : Inside 1 (β.paint x) where
  step := β.step_paint _
  upper _ u _ := by
    rw [map_one]; unfold paint
    split
    · exact h _
    · exact .refl _

theorem bounds (h : Inside 1 (β.paint x))
    {b : GL Ix ℚ_[p]} (hb : lat b ≤ lat 1)
    (h' : ∀ u ∈ β.seg, SubAt (t*Real.exp (-u)) (rat b) x) :
    Bounds 1 b (β.paint x) t where
  step := h.step
  upper := h.upper t
  le := hb
  lower u _ := by
    unfold paint; split
    · exact h' u ‹_›
    · simpa using subAt_rat (d := t*Real.exp (-u)) hb

open MeasureTheory

theorem rate_paint [DegreeAPI p] (x) :
    rate 1 (β.paint x) = (β.b-β.a) * deg x := by
  rw [rate, map_one, deg_one, Int.cast_zero, zero_mul, sub_zero, height]
  have eq : (fun u => (deg (β.paint x u) : ℝ)) = β.seg.indicator (fun _ => (deg x : ℝ)) := by
    funext u; by_cases h : u ∈ β.seg <;> simp [paint, h, deg_one]
  rw [eq, setIntegral_indicator measurableSet_Ioc, Set.inter_eq_self_of_subset_right β.sub,
    setIntegral_const]
  simp [seg, β.lt.le]

variable (n : ℕ) (I : Finset ℕ)

theorem rate_packet [DegreeAPI p] (h : Disk z) :
    rate 1 (β.packet n I z) = (β.b-β.a) * I.card := by
  rw [packet, rate_paint, deg_row _ h, Int.cast_natCast]

theorem packet_in (h : Disk z) : Inside 1 (β.packet n I z) :=
  β.inside fun _ => tri_top ok_one (ok_modulus I h)

theorem low_in (h : Disk z) : Inside 1 (β.low I z) :=
  β.inside fun _ => tri_top (ok_modulus I h) (ok_modulus I h)

theorem low_sub (h : Disk z) : SubTo t (β.low I z) (β.packet n I z) :=
  β.sub_paint fun _ _ => diag_row (ok_modulus I h) (ok_modulus I h) J_self

theorem packet_sub {L : Finset ℕ} (h : Disk z) (hL : L ⊆ I) :
    SubTo t (β.packet n I z) (β.packet n L z) :=
  β.sub_paint fun _ _ =>
    row_sub (ok_modulus I h) (ok_modulus L h)
      (J_le.mp (J_dvd (Finset.prod_dvd_prod_of_subset _ _ _ hL))) (by simp)

end Band

variable {x y : Fr p Ix} {D : ℝ}

def Saturates (x y : Fr p Ix) (D : ℝ) : Prop :=
  ∀ d, ∀ u : Ix → A, col u ∈ deep p Ix D → col u ∈ span d x ⊔ span d y

theorem Saturates.mono (h : Saturates x y D) {d} (hd : D ≤ d) : Saturates x y d :=
  fun e u hu => h e u (deep_anti hd hu)

theorem saturates_row {a b c c' : A} (ha : OK a) (hb : OK b)
    (h : Cyc.ideal p D ≤ (principal a ⊔ principal b) ⊔ principal (c - c')) :
    Saturates (tri c 1 a) (tri c' 1 b) D := by
  intro d u hu
  rw [col_deep] at hu
  have hv := h (sub_mem (hu 1) (Ideal.mul_mem_left _ c (hu 0)))
  obtain ⟨_,hv,t,ht,e⟩ := Submodule.mem_sup.mp hv
  obtain ⟨s,rfl⟩ := Ideal.mem_span_singleton.mp ht
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hv
  let w : Ix → A := ![-s,y - c'*s]
  apply Submodule.mem_sup.mpr
  refine ⟨col (u-w), (row_mem ha).mpr ?_, col w, (row_mem hb).mpr ?_, by simp⟩
  · rw [show (u-w) 1 - c*(u-w) 0 = x by
      simp [w]; linear_combination -e]
    exact J_principal hx
  · simpa [w] using (show y ∈ J d b from J_principal hy)

theorem span_sup_deep (x : Fr p Ix) {d} (hd : D ≤ d) :
    span d x ⊔ deep p Ix D = span D x := by
  rw [span, sup_assoc, sup_eq_right.mpr (deep_anti hd), span]

theorem Saturates.cost (h : Saturates x y D) {d} (hd : D ≤ d)
    (hx : SubAt d x 1) (hy : SubAt d y 1) :
    boxOut p (span d 1) (span d x ⊔ span d y) = boxOut p (span D 1) (span D x ⊔ span D y) := by
  have hk : span d 1 ⊓ deep p Ix D ≤ span d x ⊔ span d y := by
    rintro _ ⟨hv,hD⟩
    obtain ⟨_,⟨u,rfl⟩,w,hw,rfl⟩ := Submodule.mem_sup.mp hv
    exact add_mem (h d u (by simpa [col] using sub_mem hD (deep_anti hd hw)))
      (Submodule.mem_sup_left (deep_le_span hw))
  have le := sup_le hx.span hy.span
  rw [boxOut_split_exact le (deep p Ix D), boxOut_zero (le_inf hk inf_le_right), add_zero]
  rw [← boxOut_sup_left, ← sup_assoc, sup_eq_left.mpr le, span_sup_deep _ hd,
    ← sup_idem (deep p Ix D), sup_sup_sup_comm, span_sup_deep _ hd, span_sup_deep _ hd]

namespace Band

variable (β : Band p)

theorem orth (hx : ∀ d, SubAt d x 1) (hy : ∀ d, SubAt d y 1) (h : Saturates x y D)
    (hm : MonotoneOn (twin 1 (β.paint x) (β.paint y)) (Set.Ici 0)) :
    ∃ C, ∀ t, 0 ≤ t → twin 1 (β.paint x) (β.paint y) t ≤ C := by
  let s := max D 0
  have hs : 0 ≤ s := le_max_right _ _
  refine ⟨twin 1 (β.paint x) (β.paint y) s, fun t ht => ?_⟩
  obtain hl|hl := le_total t s
  · exact hm ht hs hl
  apply le_of_eq
  unfold twin
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
  simp only [map_one, paint]
  split
  · have hh := h.mono ((le_max_left D 0).trans
      (le_mul_of_one_le_right hs (exp_neg_bounds p hu).1))
    rw [hh.cost (mul_le_mul_of_nonneg_right hl (Real.exp_pos _).le) (hx _) (hy _)]
  · simp

theorem splice [DegreeAPI p] (n : ℕ) {i : ℕ} {I : Finset ℕ} {z : K p} (hz : Good z)
    (hi : ∀ j ∈ I, i < j)
    (hm : MonotoneOn (twin 1 (β.packet n {i} z) (β.packet n I z)) (Set.Ici 0)) :
    Splice 1 (β.packet n {i} z) (β.packet n I z) (β.packet n (insert i I) z) where
  rate_join := by
    have h : i ∉ I := fun h => (hi i h).false
    rw [β.rate_packet _ _ hz.disk, β.rate_packet _ _ hz.disk, β.rate_packet _ _ hz.disk,
      Finset.card_insert_of_notMem h, Finset.card_singleton, Nat.cast_add, mul_add, add_comm]
  sub_left _ := β.packet_sub _ _ hz.disk (by simp)
  sub_right _ := β.packet_sub _ _ hz.disk (Finset.subset_insert ..)
  orth := by
    have h := fun L => ok_modulus L hz.disk
    obtain ⟨D,hD⟩ := orth_ideal I hz i hi
    exact β.orth (fun _ => tri_top ok_one (h _)) (fun _ => tri_top ok_one (h _))
      (saturates_row (h _) (h _) (D := D)
        (by rw [modulus_singleton]; exact hD.trans le_sup_left)) hm

end Band

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital
