module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Coupon

/-! Composite coupons -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral

open Display Showroom LatticeModifications Filter
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable {B : Backdrop} {p : Nat.Primes}
variable [GenericKit.{0}]
variable {d : Place.Actual B p} (t : Timbral d) (a : Band (chart p)) (m : Cabin)

variable {ι : Type} {A : ι → Lab B.K}
variable (x : ∀ i, Flow d a m (A i)) (u : ∀ i, t.DCut a m (A i)) (r c : ι → ℝ)

lemma bundle (s : Finset ι) (h : ∀ i ∈ s, t.Coupon a m (x i) (r i) (c i) (u i)) :
    t.Coupon a m (fun j z => (FRep d).sub.tuck (fun i => x i j z) s)
      (∏ i ∈ s, r i) (∑ i ∈ s, c i) ((t.inks a m).tuck u s) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Weaver.tuck_empty, Finset.prod_empty, Finset.sum_empty]
    exact (t.coupon_unit ..).act _
  | @insert i s hi ih =>
    have w : CatWords {i} s (insert i s) := ⟨by simpa, by simp⟩
    simp only [← Weaver.tuck_merge _ _ w, Weaver.tuck_single,
      Finset.prod_insert hi, Finset.sum_insert hi]
    exact (((h i (by simp)).act _).mul
      (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))).act _

abbrev Logged {L : Lab B.K} (size : ℝ) (p : t.DCut a m L) :=
  (t.scene a m).act.Logged B (t.Demb a m) size p

lemma logged_bundle (s : Finset ι) (h : ∀ i ∈ s, t.Logged a m (r i) (u i)) :
    t.Logged a m (∏ i ∈ s, r i) ((t.inks a m).tuck u s) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Weaver.tuck_empty,Finset.prod_empty]
    exact ((t.scene a m).act.logged_unit B (t.Demb a m)).act _
  | @insert i s hi ih =>
    have w : CatWords {i} s (insert i s) := ⟨by simpa, by simp⟩
    rw [← Weaver.tuck_merge _ _ w, Weaver.tuck_single,Finset.prod_insert hi]
    exact (((h i (by simp)).act _).mul
      (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))).act _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
