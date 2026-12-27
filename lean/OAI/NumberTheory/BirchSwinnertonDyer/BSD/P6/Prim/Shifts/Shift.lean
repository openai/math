module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Generate
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Deleting a rational prime from a primary sum
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Shifts

open Common
open Nat (Primes)

variable [Palette]

open Filter Topology
open Set

local notation "G" => Gauss ℤ

def box (s : Set ℕ) : Set G := {a | IsMain a ∧ gNorm a ∈ s}

variable (f : Gauss ℤ →* ℂ)

def total (s : Set ℕ) := ∑' a : box s, f a

def Shift (q : Primes) (t d : ℂ) : Prop :=
  ∀ s : Set ℕ, Summable (fun a : box s => f a) →
    total f (s ∩ {n | q.val ∣ n}) =
      t * total f ((q.val * ·) ⁻¹' s) - d * total f ((q.val ^ 2 * ·) ⁻¹' s)

variable {q : Primes}

private theorem subSum {s t : Set G} (h : Summable (fun a : s => f a)) (ht : t ⊆ s) :
    Summable (t.indicator f) := by
  have h' : Summable (s.indicator f) := summable_subtype_iff_indicator.mp h
  simpa only [indicator_indicator, inter_eq_self_of_subset_left ht] using h'.indicator t

private theorem unionSum {s u v : Set G} (h : Summable (fun a : s => f a))
    (hu : u ⊆ s) (hv : v ⊆ s) :
    ∑' a : ↥(u ∪ v), f a =
      ((∑' a : u, f a) + ∑' a : v, f a) - ∑' a : ↥(u ∩ v), f a := by
  rw [eq_sub_iff_add_eq, tsum_subtype, tsum_subtype, tsum_subtype, tsum_subtype,
    ← (subSum f h (union_subset hu hv)).tsum_add
      (subSum f h (inter_subset_left.trans hu)),
    ← (subSum f h hu).tsum_add (subSum f h hv)]
  exact tsum_congr (congrFun (indicator_union_add_inter ..))

private def multiples (s : Set ℕ) (π : G) : Set G :=
  box s ∩ {a | π ∣ a}

private theorem multiples_sum (s : Set ℕ) {π : G} (hπ : IsMain π) :
    ∑' a : multiples s π, f a =
      f π * total f ((gNorm π * ·) ⁻¹' s) := by
  let e (a : box ((gNorm π * ·) ⁻¹' s)) : multiples s π :=
    ⟨π * a, ⟨hπ.mul a.property.1, by rw [map_mul]; exact a.property.2⟩, dvd_mul_right ..⟩
  have he : Function.Bijective e := by
    refine ⟨fun _ _ h => Subtype.ext
      (mul_left_cancel₀ hπ.ne_zero (congrArg Subtype.val h)), ?_⟩
    rintro ⟨a, ⟨ha, hs⟩, b, rfl⟩
    rw [map_mul] at hs
    exact ⟨⟨b, hπ.mul_iff.mp ha, hs⟩, rfl⟩
  rw [← (Equiv.ofBijective e he).tsum_eq, total, ← tsum_mul_left]
  exact tsum_congr fun a => map_mul f π a.val

theorem shift_inert (h : IsInert q) : Shift f q 0 (-f (-q.val)) := by
  intro s _
  have he : box (s ∩ {n | q.val ∣ n}) = multiples s (-q.val) := by
    ext; simp [box, multiples, h.dvd_gNorm, and_assoc]
  rw [total, he, multiples_sum f s h.main]
  simp

theorem shift_split {π : G} (h : IsSplit q π) :
    Shift f q (f π + f (star π)) (f π * f (star π)) := by
  intro s hs
  have he : box (s ∩ {n | q.val ∣ n}) = multiples s π ∪ multiples s (star π) := by
    ext; simp [box, multiples, h.dvd_gNorm, and_assoc, and_or_left]
  have hi : multiples s π ∩ multiples s (star π) = multiples s (π * star π) := by
    ext a
    exact ⟨fun ha => ⟨ha.1.1, h.coprime.mul_dvd ha.1.2 ha.2.2⟩, fun ha =>
      ⟨⟨ha.1, dvd_trans (dvd_mul_right ..) ha.2⟩, ⟨ha.1, dvd_trans (dvd_mul_left ..) ha.2⟩⟩⟩
  have sub (a) : multiples s a ⊆ box s := inter_subset_left
  rw [total, he, unionSum f hs (sub _) (sub _), hi,
    multiples_sum f s h.main, multiples_sum f s h.star.main,
    multiples_sum f s (h.main.mul h.star.main), map_mul, map_mul, h.norm, h.star.norm,
    add_mul, sq]

theorem shift_zero (h : ∀ a, IsMain a → q.val ∣ gNorm a → f a = 0) :
    Shift f q 0 0 := by
  intro s _
  rw [zero_mul, zero_mul, sub_self, total, tsum_congr (g := fun _ => 0)
    (fun a : box (s ∩ {n | q.val ∣ n}) => h a a.property.1 a.property.2.2), tsum_zero]

theorem shift_bad (h : ¬ Sound q) : Shift f q 0 0 :=
  shift_zero f fun _ ha hd => False.elim (h (ha.sound hd))

@[simp] theorem total_empty : total f ∅ = 0 := by
  simp [total, box]

theorem finite_single (n : ℕ) : (box {n}).Finite :=
  (finite_gNorm_le n).subset fun _ ha => le_of_eq ha.2

@[simp] theorem total_one : total f {1} = 1 := by
  have he : box {1} = {1} :=
    Set.ext fun a => ⟨fun h => h.1.eq_one h.2, fun (h : a = 1) => by simp [box, h]⟩
  rw [total, he]
  simp

@[simp] theorem total_zero : total f {0} = 0 := by
  have he : box {0} = ∅ :=
    eq_empty_of_forall_notMem fun _ ha => ha.1.ne_zero (gNorm_eq_zero.mp ha.2)
  rw [total, he]
  simp

variable {f} {t d : ℂ}

theorem Shift.single (h : Shift f q t d) (n : ℕ) :
    total f {q.val * n} = t * total f {n} -
      d * (if q.val ∣ n then total f {n / q.val} else 0) := by
  have hs := h {q.val * n} (by
    let := (finite_single (q.val * n)).fintype
    exact (hasSum_fintype _).summable)
  have sub : {q.val * n} ⊆ {n | q.val ∣ n} := singleton_subset_iff.mpr (dvd_mul_right ..)
  rw [inter_eq_self_of_subset_left sub] at hs
  have hp : Function.Injective (q.val * ·) := fun _ _ => Nat.eq_of_mul_eq_mul_left q.prop.pos
  have h1 : (q.val * ·) ⁻¹' {q.val * n} = {n} := Set.ext fun _ => hp.eq_iff
  have h2 : (q.val ^ 2 * ·) ⁻¹' {q.val * n} = (q.val * ·) ⁻¹' {n} := by
    ext; simp only [mem_preimage, mem_singleton_iff, sq, mul_assoc]; exact hp.eq_iff
  rw [h1, h2] at hs
  rw [hs]
  split
  · rename_i hd
    have he : (q.val * ·) ⁻¹' {n} = {n / q.val} := by
      nth_rw 1 [← Nat.mul_div_cancel' hd]
      exact Set.ext fun _ => hp.eq_iff
    rw [he]
  · rename_i hd
    have he : (q.val * ·) ⁻¹' {n} = ∅ :=
      eq_empty_of_forall_notMem fun x (hx : q.val * x = n) => hd ⟨x, hx.symm⟩
    rw [he, total_empty]

private def away (s : Finset Primes) : Set ℕ := {n | ∀ q ∈ s, ¬ (q : Primes).val ∣ n}

private theorem sum_all (hf : Summable (fun a : box univ => f a)) (s : Set ℕ) :
    Summable (fun a : box s => f a) :=
  summable_subtype_iff_indicator.mpr (subSum f hf fun _ ha => ⟨ha.1, trivial⟩)

private theorem delete (h : Shift f q t d) (hf : Summable (fun a : box univ => f a))
    (s : Finset Primes) (hq : q ∉ s) :
    total f (away (insert q s)) = (1 - t + d) * total f (away s) := by
  let u := away (insert q s)
  let v := away s ∩ {n | q.val ∣ n}
  have huv : box u ∩ box v = ∅ :=
    eq_empty_of_forall_notMem fun _ ha => ha.1.2 _ (Finset.mem_insert_self ..) ha.2.2.2
  have hun : box u ∪ box v = box (away s) := by
    ext a
    simp [box, u, v, away]
    tauto
  have hi := unionSum f (sum_all hf (away s))
    (u := box u) (v := box v)
    (by rw [← hun]; exact subset_union_left) (by rw [← hun]; exact subset_union_right)
  rw [hun, huv] at hi
  simp only [tsum_empty, sub_zero] at hi
  change total f (away s) = total f u + total f (away s ∩ _) at hi
  rw [h _ (sum_all hf _)] at hi
  have hy (n) : q.val * n ∈ away s ↔ n ∈ away s := by
    refine ⟨fun hn r hrs hd => hn r hrs (dvd_mul_of_dvd_right hd _),
      fun hn r hrs hd => ?_⟩
    rcases r.prop.dvd_mul.mp hd with hd | hd
    · have : r = q := Subtype.ext ((Nat.prime_dvd_prime_iff_eq r.prop q.prop).mp hd)
      exact hq (this ▸ hrs)
    · exact hn r hrs hd
  have hy1 : (q.val * ·) ⁻¹' away s = away s := Set.ext hy
  have hy2 : (q.val ^ 2 * ·) ⁻¹' away s = away s := by ext; simp [sq, mul_assoc, hy]
  rw [hy1, hy2] at hi
  change total f u = _
  linear_combination -hi

private theorem limit_one (hf : Summable (fun a : box univ => f a)) :
    Tendsto (fun s => total f (away s)) atTop (𝓝 1) := by
  rw [← total_one (f := f)]
  simp_rw [total, tsum_subtype]
  have hn : Summable ((box univ).indicator f) := summable_subtype_iff_indicator.mp hf
  apply tendsto_tsum_of_dominated_convergence hn.norm
  · intro a
    apply tendsto_const_nhds.congr'
    suffices he : ∀ᶠ s in atTop, a ∈ box (away s) ↔ a ∈ box {1} by
      classical
      filter_upwards [he] with s hs
      simp [indicator, hs]
    by_cases ha : gNorm a = 1
    · refine Eventually.of_forall fun s => ?_
      have hw : 1 ∈ away s := fun q _ => q.prop.not_dvd_one
      simp [box, ha, hw]
    obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd ha
    filter_upwards [eventually_finset_mem_atTop (⟨q, hq⟩ : Primes)] with s hs
    have : gNorm a ∉ away s := fun h => h _ hs hd
    simp [box, ha, this]
  · refine Eventually.of_forall fun s a => ?_
    by_cases ha : a ∈ box (away s)
    · have hu : a ∈ box univ := ⟨ha.1, trivial⟩
      simp [ha, hu]
    simp [ha]

theorem euler (hf : Summable (fun a : box univ => f a))
    (u : Primes → ℂ)
    (h : ∀ q, ∃ t d, Shift f q t d ∧ (1 - t + d) * u q = 1) :
    HasProd u (total f univ) := by
  have he (s : Finset Primes) : total f (away s) * ∏ q ∈ s, u q = total f univ := by
    induction s using Finset.induction_on with
    | empty => simp [away]
    | @insert q s hq ih =>
      obtain ⟨t, d, h1, h2⟩ := h q
      rw [Finset.prod_insert hq, delete h1 hf s hq, mul_mul_mul_comm, h2, one_mul, ih]
  have ht := tendsto_const_nhds (x := total f univ) |>.div (limit_one hf) one_ne_zero
  rw [div_one] at ht
  change Tendsto _ atTop _
  apply ht.congr'
  filter_upwards [(limit_one hf).eventually (eventually_ne_nhds one_ne_zero)] with s hs
  exact (div_eq_iff hs).mpr (by rw [mul_comm, he])

abbrev Levels (d : ℕ) :=
  (u : Paint d) × {a // IsMain a ∧ gCast _ a = u.val.val}

theorem by_level (d : ℕ) [NeZero d] (F : G → ℂ)
    (h0 : ∀ a, IsMain a → ¬ IsUnit (gCast (ZMod d) a) → F a = 0)
    {L : ℂ} (h : HasSum (fun x : Levels d => F x.2.val) L) :
    HasSum (fun a : box univ => F a) L := by
  let i (x : Levels d) : box univ := ⟨x.2.val, x.2.property.1, trivial⟩
  have hi : Function.Injective i := by
    rintro ⟨u, a⟩ ⟨v, b⟩ he
    have e : a.val = b.val := congrArg Subtype.val he
    have hv : u = v := Subtype.ext (Units.ext (by rw [← a.property.2, ← b.property.2, e]))
    subst v
    rw [Subtype.ext e]
  refine (hi.hasSum_iff ?_).mp h
  intro a ha
  refine h0 _ a.property.1 fun hu => ?_
  exact ha ⟨⟨⟨hu.unit,a.property.1.mem_mainGroup rfl⟩, a.val, a.property.1, rfl⟩, rfl⟩

theorem by_mass (f : G →* ℂ) (weight : ℕ → ℂ)
    {L : ℂ} (h : HasSum (fun a : box univ => weight (gNorm a) * f a) L) :
    HasSum (fun n => weight n * total f {n}) L := by
  refine (h.tsum_fiberwise (fun a => gNorm a.val)).congr_fun ?_
  intro n
  let e : ↥(((fun a : box univ => gNorm a.val) ⁻¹' {n})) ≃ box {n} :=
    { toFun := fun a => ⟨a.val.val, a.val.property.1, a.property⟩
      invFun := fun a => ⟨⟨a.val, a.property.1, trivial⟩, a.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [total, ← e.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun a => ?_
  have ha : gNorm a.val.val = n := a.property
  rw [ha]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Shifts
