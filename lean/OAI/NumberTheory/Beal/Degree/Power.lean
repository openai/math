module

public import OAI.NumberTheory.Beal.Cone.Leg
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone

open Real
open scoped Classical

namespace PriceModel

variable (L : PriceModel)

/-- A scalar with specified valuation. -/
def scl (t : ℝ) : L.K :=
  if t = 0 then 1 else (L.onto _ (exp_pos (-t))).choose

@[simp] theorem scl_zero : L.scl 0 = 1 := by simp [scl]

@[simp] theorem av_scl (t : ℝ) : L.av (L.scl t) = exp (-t) := by
  by_cases h : t = 0
  · simp [h]
  · simpa only [scl, ite_eq_right h] using (L.onto _ (exp_pos (-t))).choose_spec

@[simp] theorem scl_ne_zero (t : ℝ) : L.scl t ≠ 0 :=
  L.av.pos_iff.mp ((L.av_scl t).symm ▸ exp_pos _)

theorem scl_mem_int {t} : L.scl t ∈ L.int ↔ 0 ≤ t := by
  simp [L.mem_int]

variable {X : Type} {M : Submodule L.int (X → L.K)} {f : X → L.K}

/-- Multiply by an integral scalar. -/
theorem smul_mem {a} (ha : L.av a ≤ 1) (hf : f ∈ M) : a • f ∈ M :=
  M.smul_mem ⟨a, ha⟩ hf

/-- Replace a scalar by one of no greater absolute value. -/
theorem shrink {a b} (hab : L.av a ≤ L.av b) (h : b • f ∈ M) : a • f ∈ M := by
  by_cases ha : a = 0
  · rw [ha, zero_smul]; exact M.zero_mem
  have bp := (L.av.pos ha).trans_le hab
  have bi : L.av (a / b) ≤ 1 := by rw [map_div₀]; exact (div_le_one bp).mpr hab
  have := L.smul_mem bi h
  rwa [smul_smul, div_mul_cancel₀ _ (L.av.pos_iff.mp bp)] at this

theorem shrink_scl {s t} (hst : s ≤ t) (h : L.scl s • f ∈ M) : L.scl t • f ∈ M :=
  L.shrink (by simpa using hst) h

/-! ## Monic reduction -/

section

open Polynomial

private theorem pow_span [Finite X] {f : X → L.K} (hf : ∀ x, L.av (f x) ≤ 1)
    (i : ℕ) : f ^ i ∈ Submodule.span L.int
      (Set.range (fun j : Fin (Nat.card X) => f ^ (j : ℕ))) := by
  let := Fintype.ofFinite X
  let a (x : X) : L.int := ⟨f x, hf x⟩
  let p : Polynomial L.int := ∏ x, (Polynomial.X - C (a x))
  have hm : p.Monic := monic_prod_of_monic _ _ fun x _ => monic_X_sub_C _
  have hd : p.natDegree = Nat.card X := by
    unfold p
    rw [natDegree_prod_of_monic _ _ (fun x _ => monic_X_sub_C _)]
    simp [Nat.card_eq_fintype_card]
  have hz : Polynomial.aeval f p = 0 := by
    funext x
    unfold p
    rw [map_prod, Finset.prod_apply]
    apply Finset.prod_eq_zero (Finset.mem_univ x)
    rw [map_sub, aeval_X, aeval_C, Pi.sub_apply]
    exact sub_self _
  have le : (Algebra.adjoin L.int {f}).toSubmodule ≤ Submodule.span L.int
      (Set.range (fun j : Fin (Nat.card X) => f ^ (j : ℕ))) := by
    rw [← Submodule.span_range_natDegree_eq_adjoin hm hz, hd]
    apply Submodule.span_mono
    intro y hy
    let : DecidableEq (X → L.K) := fun _ _ => Classical.propDecidable _
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    exact ⟨⟨j,Finset.mem_range.mp hj⟩,rfl⟩
  exact le ((Algebra.adjoin ..).pow_mem (Algebra.self_mem_adjoin_singleton _ _) _)

end

/-- High powers follow from the first `Nat.card X`, also with a prefactor. -/
theorem pow_mem [Finite X] (hf : ∀ x, L.av (f x) ≤ 1) {h : X → L.K} (i : ℕ)
    (hmem : ∀ j, j ≤ i → j < Nat.card X → h * f ^ j ∈ M) :
    h * f ^ i ∈ M := by
  by_cases hi : i < Nat.card X
  · exact hmem i le_rfl hi
  have le : Submodule.span L.int (Set.range (fun j : Fin (Nat.card X) => f ^ (j : ℕ))) ≤
      M.comap (LinearMap.mulLeft L.int h) :=
    Submodule.span_le.mpr <| Set.range_subset_iff.mpr fun j =>
      hmem j.val (j.isLt.le.trans (not_lt.mp hi)) j.isLt
  exact le (L.pow_span hf i)

end PriceModel

namespace Leg

variable {L : PriceModel} {X Y I : Type}

/-- Closure under multiplication, expressed as idempotence. -/
def Closed (M : Leg L X) : Prop := M + M = M

variable {M N : Leg L X} {f g : X → L.K}

theorem Closed.mul_mem (h : M.Closed) (hf : f ∈ M.space) (hg : g ∈ M.space) :
    f * g ∈ M.space :=
  (congrArg space h).le (Submodule.mul_mem_mul hf hg)

theorem le_add_left (M N : Leg L X) : M ≤ M + N := le_add_of_nonneg_right N.nonneg

theorem le_add_right (M N : Leg L X) : N ≤ M + N := le_add_of_nonneg_left M.nonneg

theorem Closed.of_le (h : M + M ≤ M) : M.Closed :=
  le_antisymm h (le_add_left ..)

theorem Closed.of_mul (h : ∀ f ∈ M.space, ∀ g ∈ M.space, f*g ∈ M.space) : M.Closed :=
  .of_le (Submodule.mul_le.mpr h)

theorem Closed.pow_mem (h : M.Closed) (hf : f ∈ M.space) (n : ℕ) : f ^ n ∈ M.space := by
  induction n with
  | zero => rw [pow_zero]; exact M.one
  | succ n ih => rw [pow_succ]; exact h.mul_mem ih hf

@[simp] theorem closed_zero : Closed (0 : Leg L X) := zero_add _

theorem Closed.add (h : M.Closed) (k : N.Closed) : (M+N).Closed :=
  (add_add_add_comm M N M N).trans (congrArg₂ (· + ·) h k)

theorem Closed.comap (h : M.Closed) (p : Y → X) : (M.comap p).Closed :=
  (comap_add ..).symm.trans (congrArg (·.comap p) h)

theorem Closed.add_le (h : M.Closed) {A B : Leg L X} (ha : A ≤ M) (hb : B ≤ M) :
    A + B ≤ M := (add_le_add ha hb).trans h.le

theorem Closed.absorb (h : M.Closed) (hle : N ≤ M) : M + N = M :=
  le_antisymm (h.add_le le_rfl hle) (le_add_left ..)

theorem Closed.sum {s : Finset I} {A : I → Leg L X} (h : ∀ i ∈ s, (A i).Closed) :
    (∑ i ∈ s, A i).Closed :=
  Finset.sum_induction _ _ (fun _ _ => Closed.add) closed_zero h

theorem Closed.sum_le (h : M.Closed) {s : Finset I} {A : I → Leg L X}
    (hle : ∀ i ∈ s, A i ≤ M) : ∑ i ∈ s, A i ≤ M :=
  Finset.sum_induction _ (· ≤ M) (fun _ _ => h.add_le) M.nonneg hle

theorem const_mem (M : Leg L X) (a : L.K) (ha : L.av a ≤ 1) : (fun _ : X => a) ∈ M.space := by
  have : a • (1 : X → L.K) = fun _ => a := funext fun _ => mul_one _
  exact this ▸ L.smul_mem ha M.one

/-- The subalgebra of observations available on a closed leg. -/
def Closed.subalgebra (h : M.Closed) : Subalgebra L.int (X → L.K) where
  carrier := M.space
  add_mem' := M.space.add_mem
  mul_mem' := h.mul_mem
  algebraMap_mem' a := M.const_mem a.val a.2

def Closed.subring (h : M.Closed) : Subring (X → L.K) := h.subalgebra.toSubring

@[simp] theorem Closed.mem_subalgebra (h : M.Closed) :
    f ∈ h.subalgebra ↔ f ∈ M.space := Iff.rfl

@[simp] theorem Closed.mem_subring (h : M.Closed) :
    f ∈ h.subring ↔ f ∈ M.space := Iff.rfl

@[simp] theorem closed_tap [Finite X] (p : X → Y) : (tap L p).Closed := by
  apply Closed.of_mul
  intro f hf g hg
  exact ⟨fun x => L.int.mul_mem (hf.1 x) (hg.1 x),
    fun x y h => congrArg₂ (· * ·) (hf.2 x y h) (hg.2 x y h)⟩

/-! ## Series and powers -/

variable [Finite X] {pen : ℕ → ℝ}

theorem series_one (L : PriceModel) (f : X → L.K) (h : pen 0 = 0) :
    1 ∈ Submodule.span L.int
      (Set.range (fun i : Fin (Nat.card X) => L.scl (pen i.val) • f ^ i.val)) := by
  cases isEmpty_or_nonempty X
  · exact Subsingleton.elim (1 : X → L.K) 0 ▸ Submodule.zero_mem _
  · exact Submodule.subset_span ⟨⟨0,Nat.card_pos⟩, by simp [h]⟩

/-- The leg of powers with penalties, indexed from 0 to (but not including) the
number of assignments. Dummy zero if the initial penalty is not zero. -/
def series (L : PriceModel) (f : X → L.K) (pen : ℕ → ℝ) : Leg L X :=
  if h : pen 0 = 0 then span L _ (series_one L f h) else 0

theorem gen_series_card (L : PriceModel) (f : X → L.K) (h : pen 0 = 0) :
    (series L f pen).Gen (fun i : Fin (Nat.card X) => L.scl (pen i.val) • f ^ i.val) := by
  rw [series, dite_eq_left h]
  exact gen_span ..

omit [Finite X] in
theorem Gen.rescale {a b : I → L.K} {p : I → X → L.K}
    (h : M.Gen (fun i => a i • p i)) (he : ∀ i, L.av (b i) = L.av (a i)) :
    M.Gen (fun i => b i • p i) := by
  apply le_antisymm
  · exact Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i => L.shrink (he i).le (h.mem i))
  · rw [← h]
    exact Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i =>
      L.shrink (he i).ge (Submodule.subset_span ⟨i,rfl⟩))

theorem gen_series (hf : ∀ x, L.av (f x) ≤ 1) (h : pen 0 = 0) (hm : Monotone pen) :
    (series L f pen).Gen (fun i => L.scl (pen i) • f ^ i) := by
  have H := gen_series_card L f h
  apply le_antisymm
  · rw [Submodule.span_le, Set.range_subset_iff]
    intro i
    change (fun _ => L.scl (pen i)) * f ^ i ∈ _
    apply L.pow_mem hf
    exact fun j hji hj => L.shrink_scl (hm hji) (H.mem ⟨j,hj⟩)
  · rw [← H]
    exact Submodule.span_mono (Set.range_subset_iff.mpr fun i => ⟨i.val,rfl⟩)

theorem comap_series [Finite Y] (hf : ∀ x, L.av (f x) ≤ 1) (h : pen 0 = 0)
    (hm : Monotone pen) (p : Y → X) :
    (series L f pen).comap p = series L (f ∘ p) pen :=
  ((gen_series hf h hm).comap p).unique (gen_series (f := f ∘ p) (fun _ => hf _) h hm)

/-- The power leg, for an integral observation. Dummy zero otherwise. -/
def power (L : PriceModel) (f : X → L.K) : Leg L X :=
  if ∀ x, L.av (f x) ≤ 1 then series L f 0 else 0

theorem series_zero_pen (hf : ∀ x, L.av (f x) ≤ 1) :
    series L f 0 = power L f := (ite_eq_left hf).symm

theorem gen_power_card (hf : ∀ x, L.av (f x) ≤ 1) :
    (power L f).Gen (fun i : Fin (Nat.card X) => f ^ i.val) := by
  simpa only [Pi.zero_apply, PriceModel.scl_zero, one_smul, series_zero_pen hf]
    using (gen_series_card L f (pen := 0) rfl)

theorem gen_power (hf : ∀ x, L.av (f x) ≤ 1) :
    (power L f).Gen (fun i : ℕ => f ^ i) := by
  simpa only [Pi.zero_apply, PriceModel.scl_zero, one_smul, series_zero_pen hf]
    using (gen_series hf (pen := 0) rfl monotone_const)

theorem mem_power (hf : ∀ x, L.av (f x) ≤ 1) : f ∈ (power L f).space := by
  simpa only [pow_one] using (gen_power hf).mem 1

theorem comap_power [Finite Y] (hf : ∀ x, L.av (f x) ≤ 1) (p : Y → X) :
    (power L f).comap p = power L (f ∘ p) :=
  ((gen_power hf).comap p).unique (gen_power (f := f ∘ p) (fun _ => hf _))

@[simp] theorem closed_power (L : PriceModel) (f : X → L.K) : (power L f).Closed := by
  by_cases hf : ∀ x, L.av (f x) ≤ 1
  · have h := gen_power hf
    apply Closed.of_le
    exact (h.add h).le fun ij => by
      simpa only [pow_add] using h.mem (ij.1+ij.2)
  · rw [power, ite_eq_right hf]; exact closed_zero

theorem Closed.power_le (h : M.Closed) (hf : f ∈ M.space) : power L f ≤ M := by
  by_cases hb : ∀ x, L.av (f x) ≤ 1
  · exact (gen_power hb).le fun i => h.pow_mem hf i
  · rw [power, ite_eq_right hb]
    exact M.nonneg

theorem Closed.power_le_iff (h : M.Closed) (hf : ∀ x, L.av (f x) ≤ 1) :
    power L f ≤ M ↔ f ∈ M.space :=
  ⟨fun h => h (mem_power hf), h.power_le⟩

@[simp] theorem power_const (L : PriceModel) (a : L.K) : power L (fun _ : X => a) = 0 := by
  by_cases ha : ∀ _x : X, L.av a ≤ 1
  · refine le_antisymm (closed_zero.power_le ?_) (nonneg _)
    cases isEmpty_or_nonempty X
    · rw [Subsingleton.elim (fun _ : X => a) 0]
      exact Submodule.zero_mem _
    · exact const_mem _ _ (ha (Classical.ofNonempty))
  · exact ite_eq_right ha

@[simp] theorem power_zero (L : PriceModel) : power L (0 : X → L.K) = 0 := power_const L _

theorem power_add_le (hf : ∀ x, L.av (f x) ≤ 1) (hg : ∀ x, L.av (g x) ≤ 1) :
    power L (f + g) ≤ power L f + power L g :=
  ((closed_power ..).add (closed_power ..)).power_le
    (Submodule.add_mem _ (le_add_left _ _ (mem_power hf)) (le_add_right _ _ (mem_power hg)))

theorem power_mul_le (hf : ∀ x, L.av (f x) ≤ 1) (hg : ∀ x, L.av (g x) ≤ 1) :
    power L (f * g) ≤ power L f + power L g :=
  ((closed_power ..).add (closed_power ..)).power_le
    (Submodule.mul_mem_mul (mem_power hf) (mem_power hg))

theorem power_smul_le {a b : L.K} (hab : L.av a ≤ L.av b)
    (hb : ∀ x, L.av (b*f x) ≤ 1) :
    power L (a • f) ≤ power L (b • f) :=
  (closed_power ..).power_le (L.shrink hab (mem_power (f := b • f) hb))

theorem power_smul_eq {a b : L.K} (hab : L.av a = L.av b) (f : X → L.K) :
    power L (a • f) = power L (b • f) := by
  have eqv (x) : L.av ((a • f) x) = L.av ((b • f) x) := by
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, hab]
  by_cases hb : ∀ x, L.av ((b • f) x) ≤ 1
  · exact le_antisymm (power_smul_le hab.le hb)
      (power_smul_le hab.ge (fun x => (eqv x).trans_le (hb x)))
  · rw [power, power, ite_eq_right hb, ite_eq_right]
    exact fun ha => hb (fun x => (eqv x).symm.trans_le (ha x))

@[simp] theorem power_neg (f : X → L.K) : power L (-f) = power L f := by
  simpa only [neg_smul, one_smul] using power_smul_eq (L.av.map_neg 1) f

theorem power_scl_le (hf : ∀ x, L.av (f x) ≤ 1)
    {s t} (hst : s ≤ t) (hs : 0 ≤ s) :
    power L (L.scl t • f) ≤ power L (L.scl s • f) :=
  power_smul_le (by simpa using hst) fun x =>
    L.int.mul_mem (L.scl_mem_int.mpr hs) (hf x)

/-- Powers of a scaled observation, with the scalar pulled out. -/
theorem gen_power_smul_card {a : L.K} (hf : ∀ x, L.av (a * f x) ≤ 1) :
    (power L (a • f)).Gen (fun i : Fin (Nat.card X) => a^i.val • (f^i.val)) := by
  simpa only [smul_pow] using gen_power_card (f := a • f) hf

theorem gen_power_smul {a : L.K} (hf : ∀ x, L.av (a * f x) ≤ 1) :
    (power L (a • f)).Gen (fun i : ℕ => a^i • (f^i)) := by
  simpa only [smul_pow] using gen_power (f := a • f) hf

theorem power_le_tap {p : X → Y}
    (hp : ∀ x y, p x = p y → f x = f y) :
    power L f ≤ tap L p := by
  by_cases hf : ∀ x, L.av (f x) ≤ 1
  · exact (closed_tap p).power_le ⟨hf,hp⟩
  · rw [power, ite_eq_right hf]; exact nonneg _

end Leg
end OAI.NumberTheory.Beal.Cone
