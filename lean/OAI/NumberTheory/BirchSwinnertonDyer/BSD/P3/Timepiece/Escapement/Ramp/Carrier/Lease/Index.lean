module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp.Lease
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Paint.Index
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Exact
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Total
import Mathlib.Data.Nat.Choose.Cast

/-!
# Index of splitting

Compute via a sufficiently large box, then translate to the index and
energy statements for paints.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat BSDSpec.Timepiece.Comb
open scoped Classical

open FM Filter BSD.P3.Radial
attribute [-simp] CategoryTheory.End.one_def CategoryTheory.End.mul_def
open Finset

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C] {W : C}
  {G : Grid (End W)} {P : G.Pair} {V : WSys C} {c : Carrier P V}
  {r : ℝ} {U : Slot P r}

namespace Carrier.Lease

section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {s : ι → ℝ}
  {D : ∀ j, Slot P (s j)} {L : V.Roster ι} {M : ℝ}
  (h : c.Lease U D L M)
include h

private theorem window_box {a b : ℝ} {R : Quad}
    (ht : R.Tria b) (hx : R.lo false ≤ 0) (hy : R.lo true ≤ a - r) :
    RankEq (imageWindow D a b) (dirDist (V.F R a) (L.watch univ R b)) := by
  let F := V.F R a
  let T := L.watch univ R b
  let k := P.geo.cut (high Radial.total a)
  let H := ap T.proj ∘ₗ c.crop R ∘ₗ U.rep.act ∘ₗ k.act
  have dr (v) (hv : P.geo.Depth v a) :
      P.geo.Depth (U.rep.act v) a := by
    rw [← h.front.mem_near]
    exact c.near_of_depth _ hv
  have o (v) (hv : P.geo.Depth v a) :
      Ortho P R.lo (U.rep.act v) := by
    have hs : InStrip P false 0 (0 + r) (U.rep.act v) := by
      rw [Slot.rep, h.front.write]
      exact c.write_band h.front.regular ..
    exact hs.other (dr v hv) _ hx (by simpa using hy)
  rw [dirDist_eq_rk]
  apply RankEq.of_ker_eq (f := H)
  · apply RankEq.of_range_eq (rankEq_ap (F.arrow ≫ T.proj))
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      let w := c.roll R (ap F.arrow x)
      have dw : P.geo.Depth w a := c.mem_F.mp (arrow_mem ..)
      refine ⟨w, ?_⟩
      dsimp only [H, LinearMap.comp_apply]
      rw [show k.act w = w from (P.geo.depth_iff).mp dw, ap_comp,
        eq_comm, ← sub_eq_zero, ← map_sub, ap_proj_eq_zero]
      apply FM.mem_of_le (le_sup_left.trans (h.law.le_watch univ R b))
      have hw := o w dw
      rw [Slot.rep, h.front.write] at hw ⊢
      simpa only [w, crop_roll] using c.crop_write_mem h.front.regular (c.roll_ortho ..) hw
    · rintro _ ⟨u, rfl⟩
      obtain ⟨x, e⟩ := c.crop_mem_F R (dr (k.act u) (P.geo.depth_cut ..))
      exact ⟨x, by rw [ap_comp, e]; rfl⟩
  ext u
  rw [LinearMap.mem_ker]
  dsimp only [H, LinearMap.comp_apply]
  rw [ap_proj_eq_zero, LinearMap.mem_ker, mem_watch, funext_iff]
  apply forall_congr'
  intro j
  rw [← c.near_iff (h.branch j).regular ht (o (k.act u) (P.geo.depth_cut ..)),
    (h.branch j).mem_near, ← LM.act_mul]
  have e : (D j).rep * U.rep = (D j).rep := h.restrict j
  rw [e, P.geo.depth_iff, imageWindow_apply, P.high_eq, P.high_eq, LM.act_sub, LM.act_one,
    Pi.zero_apply, sub_eq_zero]
  exact eq_comm

/-- Rank contributed by the total tail at `a`, reading in each branch at
the default band modulo the total tail at `b`. -/
theorem rank {a b : ℝ} (l : a + (M - 1) * r ≤ b) :
    RankEq (imageWindow D a b)
      (density len P * ((b - a) * r - L.index univ)) := by
  have g := h.law.rank c.exact univ (t := a) (T := b) (by rwa [h.total])
  rw [h.total] at g
  obtain ⟨R, e, ht, hx, hy⟩ := (g.and ((Quad.eventually_tria b).and
    ((Quad.eventually_lo false 0).and (Quad.eventually_lo true (a - r))))).exists
  rw [← e]
  exact h.window_box ht hx hy

end

variable {p : Nat.Primes} {L : V.Roster (ZMod p)} {B : ℝ}

/-- The paint index in terms of roster index. -/
theorem index (D : Paint p U) (h : c.Lease U D.slot L (1 + B)) (a : ℝ) :
    D.index len B a = density len P * L.index univ := by
  have h0 : 0 ≤ B * r :=
    mul_nonneg (by simpa using h.law.margin) h.front.regular.nonneg
  have e := (D.rank_imageWindow h0 a).unique (h.rank (by simp))
  linear_combination -e

/-- Constant off-diagonal price case. -/
theorem index_energy (D : Paint p U) (h : c.Lease U D.slot L (1 + B))
    (he : ∀ i j, i ≠ j → L.energy i j = (1 + B) * (r / p) * (r / p)) (a : ℝ) :
    D.index len B a = energy len p P r B := by
  have row (i : ZMod p) : ∑ j ∈ univ.erase i, (L.energy i j - L.rate i * L.rate j) =
      ((p : ℝ) - 1) * (B * (r / p) ^ 2) := by
    have entry j (hj : j ∈ univ.erase i) :
        L.energy i j - L.rate i * L.rate j = B * (r / p) ^ 2 := by
      rw [he i j (mem_erase.mp hj).1.symm, h.rates, h.rates]
      ring
    rw [sum_congr rfl entry, sum_const, nsmul_eq_mul,
      card_erase_of_mem (mem_univ i), card_univ, ZMod.card,
      Nat.cast_sub p.prop.one_lt.le, Nat.cast_one]
  rw [h.index D, energy, Nat.cast_choose_two, WSys.Roster.index]
  simp_rw [row, sum_const, nsmul_eq_mul, card_univ, ZMod.card]
  ring

/-- Producing a paint for equally priced branches, transporting widths. -/
theorem pigment {s : ZMod p → ℝ} {D : ∀ j, Slot P (s j)} {t : ℝ}
    (h : c.Lease U D L (1 + B)) (hc : Caged P)
    (hr : r = t) (hs : ∀ j, s j = t / p)
    (he : ∀ i j, i ≠ j → L.energy i j = (1 + B) * (t / p) * (t / p)) :
    ∃ U' : Slot P t, U'.write = U.write ∧
      ∃ D' : Paint p U', (∀ j, (D'.slot j).write = (D j).write) ∧
        D'.split.Cost (B * t) ∧ D'.Strong len B := by
  subst t
  obtain rfl : s = fun _ ↦ r / p := funext hs
  let D' : Paint p U := ⟨D, h.split hc⟩
  refine ⟨U, rfl, D', fun _ ↦ rfl, ?_, fun a ↦ (h.index_energy D' he a).ge⟩
  simpa using h.cost D'.split

end Carrier.Lease

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp
