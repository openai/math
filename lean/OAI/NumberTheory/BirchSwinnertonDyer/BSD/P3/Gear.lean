module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.ContactDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Events.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Flat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Sounder.Send
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.TowerStamp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.ValpInt

/-!
# Gearing known scalars to a prescribed approximate valuation depth
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open SharedCat P2 Common.Hodge
open scoped NNReal
open Set

/-- Gear the valuation to elapsed time at depth u up to v. -/
structure Gear (p : Nat.Primes) (u v : ℝ≥0) where
  J : Type
  [finite : Fintype J]
  band : J → Set ℝ
  meas j : MeasurableSet (band j)
  spans : Ico 0 (Phase.period p) ⊆ ⋃ j, band j
  disjoint : Pairwise (Function.onFun Disjoint band)
  value : J → TiltInt p
  lower j : ∀ t ∈ band j, ↑((u : ℝ) * Real.exp t) ≤ Tilt.v (value j).val
  upper j : ∀ t ∈ band j, Tilt.v (value j).val ≤ ↑((v : ℝ) * Real.exp t)

attribute [instance] Gear.finite

namespace Gear

variable {p : Nat.Primes} {u v : ℝ≥0} (g : Gear p u v)


open scoped NNRat in
theorem nonempty (p : Nat.Primes) (h : u < v) : Nonempty (Gear p u v) := by
  classical
  let b (r : ℚ≥0) : Set ℝ := { t | (u : ℝ) * Real.exp t < r } ∩ { t | (r : ℝ) < v * Real.exp t }
  have hb (r) : IsOpen (b r) :=
    (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt continuous_const (by fun_prop))
  have c : Icc 0 (Phase.period p) ⊆ ⋃ r, b r := by
    intro t _
    obtain ⟨q,hq⟩ := exists_rat_btwn
      (mul_lt_mul_of_pos_right (NNReal.coe_lt_coe.mpr h) (Real.exp_pos t))
    have p : (0:ℝ) ≤ q := le_trans (by positivity) hq.1.le
    refine mem_iUnion.mpr ⟨⟨q,by exact_mod_cast p⟩,?_⟩
    simpa [b]
  obtain ⟨s,hs⟩ := isCompact_Icc.elim_finite_subcover b hb c
  let a (i : s) := b i.val
  let : LocallyFiniteOrderBot s := ⟨fun x => (Iio x).toFinset, fun x => (Iic x).toFinset, by simp, by simp⟩
  refine ⟨⟨s, disjointed a, ?_, ?_, disjoint_disjointed a, fun i => pFlatPow p i.val, ?_, ?_⟩⟩
  · intro i
    rw [disjointed_eq_inter_compl]
    exact (hb _).measurableSet.inter (.iInter fun _ => .iInter fun _ => (hb _).measurableSet.compl)
  · rw [iUnion_disjointed]
    simpa [a,iUnion_subtype] using Ico_subset_Icc_self.trans hs
  · intro i t ht
    rw [v_pFlatPow, WithTop.coe_le_coe]
    exact (disjointed_subset a i ht).1.le
  · intro i t ht
    rw [v_pFlatPow, WithTop.coe_le_coe]
    exact (disjointed_subset a i ht).2.le

section
variable {R : Type*} [Ring R] (W : WindowActions p R)

/-- The shifting scalar assembled on all bands. -/
def op : R :=
  ∑ j, W.t (AInf.teich (g.value j)) * W.time (g.band j)

lemma map {S : Type*} [Ring S] (f : R →+* S) :
    f (g.op W) = g.op (W.map f) := by simp [op]

variable {W}

lemma commute {a : R} (h : W.Calm a) : Commute (g.op W) a :=
  Commute.sum_left _ _ _ fun _ _ => (h.t _).mul_left (h.time _)

lemma sum_time (h : W.Laws) : ∑ j, W.time (g.band j) = 1 := by
  rw [← W.time.iUnion_fintype g.meas g.disjoint]
  simpa [h.time_range] using
    W.time.mul_of_subset g.spans (MeasurableSet.iUnion g.meas)

lemma time_op (h : W.Laws) (j : g.J) :
    W.time (g.band j) * g.op W =
      W.t (AInf.teich (g.value j)) * W.time (g.band j) := by
  rw [op, Finset.mul_sum, Finset.sum_eq_single j]
  · rw [← mul_assoc, ← (h.t_time ..).eq, mul_assoc, W.time.mul_self]
  · intro i _ ne
    rw [← mul_assoc, ← (h.t_time ..).eq, mul_assoc,
      W.time.mul_of_disjoint (g.disjoint ne.symm), mul_zero]
  · simp

lemma zero {n : ℕ} (h : W.Stamp n u) : g.op W = 0 :=
  Finset.sum_eq_zero fun j _ => h.depth _ _ (g.lower j)


lemma time_dvd (h : W.Laws) (B : Set ℝ) (a : TiltInt p)
    (ha : ∀ t ∈ B, Tilt.v a.val ≤ ↑((u : ℝ) * Real.exp t)) :
    W.t (AInf.teich a) ∣ W.time B * g.op W := by
  rw [op, Finset.mul_sum]
  apply Finset.dvd_sum
  intro j _
  rw [← mul_assoc, ← (h.t_time ..).eq, mul_assoc]
  by_cases d : Disjoint B (g.band j)
  · rw [W.time.mul_of_disjoint d, mul_zero]
    exact dvd_zero _
  obtain ⟨t, ht, ht'⟩ := not_disjoint_iff.mp d
  have k : a ∣ g.value j := (valp_le_iff_dvd p _ _).mp ((ha t ht).trans (g.lower j t ht'))
  exact dvd_mul_of_dvd_left (map_dvd W.t (map_dvd _ k)) _

end


/-- If the depth test holds against a shortening map for constant values,
the assembled shifting scalar has kernel contained in the kernel of shortening. -/
lemma kernel {A : Type*} [Category* A] [Preadditive A]
    {X Y : A} {W : WindowActions p (End X)} (h : W.Laws)
    (f : X ⟶ Y)
    (test : ∀ (a : TiltInt p) (B : Set ℝ),
      (∀ t ∈ B, Tilt.v a.val ≤ ↑((v : ℝ) * Real.exp t)) →
      ∀ (Z : A) (x : Z ⟶ X),
      x ≫ (W.t (AInf.teich a) * W.time B).coeHom = 0 →
      x ≫ (W.time B).coeHom ≫ f = 0)
    (Z : A) (x : Z ⟶ X) (hx : x ≫ (g.op W).coeHom = 0) :
    x ≫ f = 0 := by
  conv_lhs => arg 2; rw [← Category.id_comp f]
  rw [← End.coeHom_one, ← g.sum_time h, End.coeHom_sum,
    Preadditive.sum_comp, Preadditive.comp_sum]
  exact Finset.sum_eq_zero fun j _ => test _ _ (g.upper j) _ _ (by
    rw [← g.time_op h, End.coeHom_mul, ← Category.assoc, hx, zero_comp])


end Gear
namespace Sounder

open CategoryTheory Limits
open SharedCat P2 QSlot
open scoped ENNReal NNReal

variable {I P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [HasOrdinary P]

local notation "T" => Twist I P Seam

variable [Finite I] [LinearOrder I]
variable [Apart P] [Mass P ℝ] [Controls P] [RefinesPole P]
variable {C A : Type*} [Category* C] [Category* A] [Abelian C] [Abelian A] [LengthInf A]
variable [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]

attribute [local instance] Abelian.hasFiniteBiproducts


variable {X : Sh I (Twist I P Seam) C} {Q : C ⥤ A} {c : ℝ} (S : Sounder X Q c)

open Common.Hodge

variable [Q.Additive] [PreservesFiniteLimits Q] [PreservesFiniteColimits Q]
variable {p : Nat.Primes} {i j : I}
variable {W : WindowActions p (TowerEnd X [window p i 1])}
variable (stamp : W.TowerStamp 1 Q)
variable {u v : ℝ≥0} (g : Gear p u v)



/-- On window measurements. -/
abbrev radio (p : Nat.Primes) (i : I) (s : ℝ≥0) (d : T) :=
  S.listen _ (S.regular _) d _ (window_live X p i s)


omit [HasExactColimitsOfShape (Cut ℝ) C] in
lemma gear_zero
    [HasExactColimitsOfShape (Cut ℝ) C] {X : Sh I (Twist I P Seam) C} {Q : C ⥤ A} {c : ℝ}
    (S : Sounder X Q c) [Q.Additive] [PreservesFiniteLimits Q] [PreservesFiniteColimits Q]
    {p : Nat.Primes} {i : I} {W : WindowActions p (TowerEnd X [window p i 1])}
    (stamp : W.TowerStamp 1 Q) {u v : ℝ≥0} (g : Gear p u v)
    {ps} (rp : Regular X ps) (lp : Live X [window p i 1] ps) (d : T)
    (kill : Killed (QSlot X ps) (window p i u)) :
    S.listen ps rp d _ lp (g.op W) = 0 := by
  have z : TowerEnd.slot ps lp (g.op W) = 0 := by
    rw [g.map]
    exact g.zero (stamp.stamp ps lp u kill)
  rw [listen, RingHom.comp_apply, z, _root_.map_zero]

omit [PreservesFiniteLimits Q] [PreservesFiniteColimits Q] in
lemma rebound
    [PreservesFiniteLimits Q] [PreservesFiniteColimits Q] {p : Nat.Primes} {i : I}
    {W : WindowActions p (TowerEnd X [window p i 1])} (stamp : W.TowerStamp 1 Q)
    {d d' : ℝ≥0} (le : d' ≤ d)
    (a : TiltInt p) (B : Set ℝ)
    (h : ∀ t ∈ B, Tilt.v a.val ≤ ↑(((d:ℝ) - d') * Real.exp t)) (D : T)
    (s : Step X D [window p i d] D [window p i d'])
    (Z : LengthInf.Fin A) (x : Z ⟶ _)
    (hx : x ≫ (S.radio p i d D (W.t (AInf.teich a) * W.time B)).coeHom = 0) :
    x ≫ (S.radio p i d D (W.time B)).coeHom ≫ S.send (S.regular _) (S.regular _) s = 0 := by
  have k := congrArg (fun f => f.hom) hx
  apply ObjectProperty.hom_ext
  simp only [ObjectProperty.FullSubcategory.comp_hom,radio,hom_listen,hom_send,s.sections_res]
  exact stamp.rebound rfl le a B h D _ x.hom k


include stamp in
lemma gear_kernel {d d' : ℝ≥0} (le : d' + v ≤ d)
    (D : T) (s : Step X D [window p i d] D [window p i d'])
    (Z : LengthInf.Fin A) (x : Z ⟶ _)
    (hx : x ≫ (S.radio p i d D (g.op W)).coeHom = 0)
    (hl : W.Laws) :
    x ≫ S.send (S.regular _) (S.regular _) s = 0 := by
  rw [g.map] at hx
  refine g.kernel (hl.map _) _ ?_ Z x hx
  intro a B h Y y hy
  exact S.rebound stamp (le_trans le_self_add le) a B (fun t ht => le_trans (h t ht) (by
    rw [WithTop.coe_le_coe]
    exact mul_le_mul_of_nonneg_right (by rw [le_sub_iff_add_le', ← NNReal.coe_add]; exact_mod_cast le)
      (Real.exp_pos t).le)) D s Y y (by simpa using hy)

end Sounder
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3
