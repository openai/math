module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.BLaurent

import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Solver
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocal.Integral
import Mathlib.Data.Int.Interval
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Laurent gluing proof

For H⁰ we lift a compatible pair of idempotents to a global
function using iteration and a finite-module approximation argument;
then use integrality. For H¹ we lift a root equation with extra factors,
using the Henselian solver.
-/

/-!
## Finite Laurent windows
-/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.LaurentData

open Filter

variable {R K ι : Type} [CommRing R] [Field K] [Algebra R K]
variable {t : K} {d : ι → K}

noncomputable section

def shifts (R : Type) [CommRing R] [Algebra R K] (t : K) (d : ι → K) : Submodule R K :=
  Submodule.span R (Set.range (fun p : ℤ × ι => t ^ p.1 * d p.2))

abbrev Window (D : ℤ) (ι : Type) := (Set.Icc (-D) D) × ι

def shifted (t : K) (d : ι → K) (D : ℤ) (i : Window D ι) : K :=
  t ^ (i.1.val) * d i.2

def band (R : Type) [CommRing R] [Algebra R K] (t : K) (d : ι → K) (D : ℤ) : Submodule R K :=
  Submodule.span R (Set.range (shifted t d D))

variable {x y : K} {D : ℤ}

lemma shifts_mem (j : ℤ) (i : ι) : t ^ j * d i ∈ shifts R t d :=
  Submodule.subset_span ⟨(j, i), rfl⟩

lemma seed_mem (i : ι) : d i ∈ shifts R t d := by
  simpa only [zpow_zero, one_mul] using (shifts_mem (R := R) (t := t) (d := d) 0 i)

lemma band_mem (j : ℤ) (hj : j ∈ Set.Icc (-D) D) (i : ι) :
    t ^ j * d i ∈ band R t d D :=
  Submodule.subset_span ⟨(⟨j, hj⟩, i), rfl⟩

lemma band_fg [Finite ι] : (band R t d D).FG :=
  Submodule.fg_span (Set.finite_range _)

lemma band_eventually (hx : x ∈ shifts R t d) : ∀ᶠ D in atTop, x ∈ band R t d D := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨j, i⟩, rfl⟩ := hx
    exact (eventually_ge_atTop |j|).mono fun D hD => band_mem j (abs_le.mp hD) i
  | zero => exact Eventually.of_forall fun _ => zero_mem _
  | add _ _ _ _ hx hy => exact (hx.and hy).mono fun _ h => add_mem h.1 h.2
  | smul a _ _ hx => exact hx.mono fun _ h => Submodule.smul_mem _ _ h

lemma span_mul {s : Set K} (hx : x ∈ Submodule.span R s) (W : Submodule R K)
    (h : ∀ z ∈ s, y * z ∈ W) : y * x ∈ W := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact h _ hx
  | zero => rw [mul_zero]; exact zero_mem _
  | add _ _ _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul a _ _ hx => rw [mul_smul_comm]; exact W.smul_mem _ hx

lemma shifts_zpow (ht : t ≠ 0) (hx : x ∈ shifts R t d) (k : ℤ) : t ^ k * x ∈ shifts R t d := by
  apply span_mul hx
  rintro _ ⟨⟨j, i⟩, rfl⟩
  rw [← mul_assoc, ← zpow_add₀ ht]
  exact shifts_mem (k + j) i

lemma band_zpow (ht : t ≠ 0) (hx : x ∈ band R t d D) (k N : ℤ) (h : |k| + D ≤ N) :
    t ^ k * x ∈ band R t d N := by
  apply span_mul hx
  rintro _ ⟨⟨⟨j, hj⟩, i⟩, rfl⟩
  change t ^ k * (t ^ j * d i) ∈ _
  rw [← mul_assoc, ← zpow_add₀ ht]
  exact band_mem _ (abs_le.mp ((abs_add_le ..).trans
    ((add_le_add le_rfl (abs_le.mpr hj)).trans h))) _

lemma shifts_mul (ht : t ≠ 0) (h : ∀ i j, d i * d j ∈ shifts R t d)
    (hx : x ∈ shifts R t d) (hy : y ∈ shifts R t d) : x * y ∈ shifts R t d := by
  apply span_mul hy
  rintro _ ⟨⟨j, i⟩, rfl⟩
  rw [mul_comm]
  apply span_mul hx
  rintro _ ⟨⟨j', i'⟩, rfl⟩
  rw [mul_mul_mul_comm, ← zpow_add₀ ht]
  exact shifts_zpow ht (h i i') _

lemma integral_mem {U : Subalgebra R K} (hx : x ∈ U) : IsIntegral U x :=
  show IsIntegral U (algebraMap U K ⟨x, hx⟩) from isIntegral_algebraMap

lemma integral_mono {U V : Subalgebra R K} (h : U ≤ V) (hx : IsIntegral U x) :
    IsIntegral V x := by
  let : Algebra U V := (Subalgebra.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower U V K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact hx.tower_top

variable (l : LaurentData R K)

lemma tA : l.t ∈ l.A :=
  (l.spec_A _).mpr (integral_mem (Algebra.subset_adjoin (Set.mem_singleton _)))

lemma tB : l.t⁻¹ ∈ l.B :=
  (l.spec_B _).mpr (integral_mem (Algebra.subset_adjoin (Set.mem_singleton _)))

def base : Subalgebra R K := Algebra.adjoin R {l.t, l.t⁻¹}

lemma base_le : l.base ≤ l.C :=
  Algebra.adjoin_le (by
    rintro x (rfl | rfl)
    · exact l.AC l.tA
    · exact l.BC l.tB)

lemma zpow_mem (j : ℤ) : l.t ^ j ∈ l.base := by
  have h : l.t ∈ l.base := Algebra.subset_adjoin (Set.mem_insert ..)
  have h' : l.t⁻¹ ∈ l.base := Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)
  cases j with
  | ofNat j => simpa using pow_mem h j
  | negSucc j => simpa [zpow_negSucc] using pow_mem h' (j+1)

lemma integral_base (hx : x ∈ l.C) : IsIntegral l.base x := by
  obtain ⟨n, hn⟩ := l.denom_A x hx
  have hn : IsIntegral l.base (l.t ^ n * x) :=
    integral_mono (Algebra.adjoin_mono (Set.singleton_subset_iff.mpr (Set.mem_insert ..)))
      ((l.spec_A _).mp hn)
  have := (integral_mem (l.zpow_mem (-n))).mul hn
  rwa [zpow_neg, zpow_natCast, inv_mul_cancel_left₀ (pow_ne_zero _ l.nz)] at this

lemma shifts_base_mul (hx : x ∈ l.base) :
    ∀ y ∈ shifts R l.t d, x * y ∈ shifts R l.t d := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    intro y hy
    rcases hx with rfl|rfl
    · simpa using shifts_zpow l.nz hy 1
    · simpa using shifts_zpow l.nz hy (-1)
  | algebraMap r =>
    intro y hy
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ _ hy
  | add x z _ _ hx hz =>
    intro y hy
    rw [add_mul]
    exact add_mem (hx y hy) (hz y hy)
  | mul x z _ _ hx hz =>
    intro y hy
    rw [mul_assoc]
    exact hx _ (hz y hy)

lemma shifts_eq (U : Subalgebra l.base K)
    (h : Submodule.span l.base (Set.range d) = U.toSubmodule) :
    shifts R l.t d = (U.restrictScalars R).toSubmodule := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨j, i⟩, rfl⟩
    have hd : d i ∈ U.toSubmodule := h ▸ Submodule.subset_span ⟨i, rfl⟩
    exact U.mul_mem (U.algebraMap_mem (⟨_, l.zpow_mem j⟩ : l.base)) hd
  · intro x hx
    change x ∈ U.toSubmodule at hx
    rw [← h] at hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact seed_mem i
    | zero => exact zero_mem _
    | add _ _ _ _ hx hy => exact add_mem hx hy
    | smul r x _ hx =>
      rw [Algebra.smul_def]
      exact l.shifts_base_mul r.property _ hx

lemma finite_hull (I : Ideal R) (s t : Finset K) (hs : ∀ x ∈ s, x ∈ l.C)
    (ht : ∀ x ∈ t, x ∈ I • l.C.toSubmodule) :
    ∃ (n : ℕ) (d : Fin n → K) (U : Subalgebra R K),
      shifts R l.t d = U.toSubmodule ∧ U ≤ l.C ∧
      (∀ x ∈ s, x ∈ U) ∧ (∀ x ∈ t, x ∈ I • U.toSubmodule) := by
  classical
  let S (F : Finset l.C) := ((↑) : l.C → K) '' (F : Set l.C)
  let U (F : Finset l.C) := Algebra.adjoin l.base (S F)
  let V F := (U F).restrictScalars R
  have inc : ∀ x ∈ l.C.toSubmodule, ∀ᶠ F in atTop, x ∈ (V F).toSubmodule := by
    intro x hx
    apply (eventually_ge_atTop ({⟨x, hx⟩} : Finset l.C)).mono
    intro F hF
    exact show x ∈ U F from
      Algebra.subset_adjoin ⟨⟨x, hx⟩, hF (Finset.mem_singleton_self _), rfl⟩
  have es : ∀ᶠ F in atTop, ∀ x ∈ s, x ∈ V F :=
    (eventually_all_finset _).mpr fun x hx => inc x (hs x hx)
  have et : ∀ᶠ F in atTop, ∀ x ∈ t, x ∈ I • (V F).toSubmodule :=
    (eventually_all_finset _).mpr fun x hx => Small.eventually inc (ht x hx)
  obtain ⟨F, hs, ht⟩ := (es.and et).exists
  have hS : ∀ x ∈ S F, x ∈ l.C := by rintro _ ⟨x, -, rfl⟩; exact x.property
  have hfg : (U F).toSubmodule.FG :=
    fg_adjoin_of_finite ((Finset.finite_toSet F).image _) (fun x hx =>
      l.integral_base (hS x hx))
  obtain ⟨n, d, hd⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hfg
  refine ⟨n, d, V F, l.shifts_eq (U F) hd, ?_, hs, ht⟩
  intro x hx
  change x ∈ U F at hx
  induction hx using Algebra.adjoin_induction with
  | mem => exact hS _ ‹_›
  | algebraMap r => exact l.base_le r.property
  | add => exact add_mem ‹_› ‹_›
  | mul => exact mul_mem ‹_› ‹_›

lemma tail_aux (A : Subalgebra R K) (ht : t ∈ A) (ht0 : t ≠ 0)
    (h : ∃ n : ℕ, t ^ n * x ∈ A) :
    ∀ᶠ M : ℤ in atTop, ∀ j : ℤ, M ≤ j → t ^ j * x ∈ A := by
  obtain ⟨n, hn⟩ := h
  refine (eventually_ge_atTop (n : ℤ)).mono fun M hM j hj => ?_
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k + (n : ℤ) :=
    ⟨(j - n).toNat, by omega⟩
  rw [zpow_add₀ ht0, zpow_natCast, zpow_natCast, mul_assoc]
  exact A.mul_mem (pow_mem ht k) hn

lemma tails [Finite ι] (hd : ∀ i, d i ∈ l.C) :
    ∀ᶠ M : ℤ in atTop, ∀ i,
      (∀ j : ℤ, M ≤ j → l.t ^ j * d i ∈ l.A) ∧
      (∀ j : ℤ, j ≤ -M → l.t ^ j * d i ∈ l.B) := by
  refine eventually_all.mpr fun i =>
    (tail_aux _ l.tA l.nz (l.denom_A _ (hd i))).and ?_
  apply (tail_aux _ l.tB (inv_ne_zero l.nz) (l.denom_B _ (hd i))).mono
  intro M hM j hj
  simpa using hM (-j) (by omega)

end

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.LaurentData

/-!
## Laurent connectedness

Lift compatible idempotents to a compatible global function using
infinitely accurate approximation and an auxiliary finite module.
Then use integrality of global functions.
-/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.LaurentData

open IsLocalRing

variable {R K ι : Type} [CommRing R] [Field K] [Algebra R K]

/-! #### Iterating idempotent improvement -/

def step (x : K) := x - (x ^ 2 - x) * (x + x - 1)

structure Approx (I : Ideal R) (U : Subalgebra R K) (x : K) : Prop where
  mem : x ∈ U
  err : x ^ 2 - x ∈ I • U.toSubmodule

section

variable {I : Ideal R} {U : Subalgebra R K} {x y : K}

lemma mul (hx : x ∈ I • U.toSubmodule) (hy : y ∈ U) : x * y ∈ I • U.toSubmodule :=
  Small.mul hx (fun _ hz => U.mul_mem hz hy)

lemma Approx.move (hx : Approx I U x) (h : y - x ∈ I • U.toSubmodule) : Approx I U y := by
  have hy : y ∈ U := by
    rw [← sub_add_cancel y x]
    exact U.add_mem (Submodule.smul_le_right h) hx.mem
  refine ⟨hy, ?_⟩
  rw [show y ^ 2 - y = (x ^ 2 - x) + (y - x) * (y + x - 1) by ring]
  exact add_mem hx.err (mul h (sub_mem (add_mem hy hx.mem) (one_mem _)))

lemma Approx.iterate_sub (hx : Approx I U x) (n : ℕ) :
    step^[n] x - x ∈ I • U.toSubmodule := by
  induction n with
  | zero => rw [Function.iterate_zero_apply, sub_self]; exact zero_mem _
  | succ n ih =>
    have ha := hx.move ih
    rw [Function.iterate_succ_apply', step, sub_right_comm]
    exact sub_mem ih (mul ha.err (sub_mem (add_mem ha.mem ha.mem) (one_mem _)))

lemma step_deep (hx : Approx I U x) (hy : Approx I U y) {n : ℕ}
    (h : x - y ∈ I ^ (n + 1) • U.toSubmodule) :
    step x - step y ∈ I ^ (n + 1 + 1) • U.toSubmodule := by
  have h' : x - y ∈ I • U.toSubmodule := by
    rw [pow_succ, ← smul_smul] at h
    exact Submodule.smul_le_right h
  have three : (3 : K) ∈ U := by exact_mod_cast U.natCast_mem 3
  have hs : (x - y) * (x - y) - (x ^ 2 - x) * 3 - (y ^ 2 - y) * 3 ∈ I • U.toSubmodule :=
    sub_mem (sub_mem (mul h' (sub_mem hx.mem hy.mem)) (mul hx.err three))
      (mul hy.err three)
  rw [pow_succ, ← smul_smul,
      show step x - step y = (x - y) * ((x - y) * (x - y) - (x ^ 2 - x) * 3 - (y ^ 2 - y) * 3) by
        unfold step; ring]
  refine Small.mul h fun z hz => ?_
  rw [mul_comm]
  exact mul hs hz

lemma deep (hx : Approx I U x) (hy : Approx I U y) (h : x - y ∈ I • U.toSubmodule)
    (n : ℕ) : step^[n] x - step^[n] y ∈ I ^ (n + 1) • U.toSubmodule := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact step_deep (hx.move (hx.iterate_sub n)) (hy.move (hy.iterate_sub n)) ih

end

/-! #### Krull intersection applied to the finite obstruction

Imagine mapping K to the R-module quotient by
`vanishesOnFiber l.A ⊔ vanishesOnFiber l.B`.
`obstruction` considers any such linear map (over a noetherian coefficient
ring) retaining these key properties: on the two almost-idempotents,
iteration does not change the obstruction (image of the difference), and
the map kills small multiples of tails in a finite Laurent hull.
Thus the obstruction belongs to a certain finite submodule. Iterating the
step and applying `deep`, it moreover lies in arbitrarily high powers
of the ideal times this submodule. -/

lemma krull [IsNoetherianRing R] {M : Type} [AddCommGroup M] [Module R M]
    (I : Ideal R) {W : Submodule R M} (hW : W.FG) {x : M}
    (hx : ∀ n : ℕ, x ∈ I ^ n • W) : ∃ r ∈ I, r • x = x := by
  have := Module.Finite.iff_fg.mpr hW
  let z : W := ⟨x, Submodule.smul_le_right (hx 0)⟩
  have hz (n : ℕ) : z ∈ I ^ n • (⊤ : Submodule R W) := by
    have hx' : x ∈ (I ^ n • (⊤ : Submodule R W)).map W.subtype := by
      rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype]
      exact hx n
    obtain ⟨y, hy, he⟩ := hx'
    exact (Subtype.ext he : y = z) ▸ hy
  obtain ⟨r, hr⟩ := (I.mem_iInf_smul_pow_eq_bot_iff z).mp (by rw [Submodule.mem_iInf]; exact hz)
  exact ⟨r, r.property, congrArg Subtype.val hr⟩

lemma obstruction [IsNoetherianRing R] [Finite ι] {I : Ideal R}
    {U : Subalgebra R K} {x y : K} (hx : Approx I U x) (hy : Approx I U y)
    (h : x - y ∈ I • U.toSubmodule) {t : K} {d : ι → K}
    (hU : shifts R t d = U.toSubmodule)
    {M : Type} [AddCommGroup M] [Module R M] (f : K →ₗ[R] M)
    (hf : ∀ n, f (step^[n] x - step^[n] y) = f (x - y))
    {D : ℤ} (ht : ∀ i (j : ℤ), j ∉ Set.Icc (-D) D →
      ∀ r ∈ I, f (r • (t ^ j * d i)) = 0) :
    ∃ r ∈ I, r • f (x - y) = f (x - y) := by
  let W := (band R t d D).map f
  have hu (z) (hz : z ∈ I • U.toSubmodule) : f z ∈ W := by
    refine Submodule.smul_induction_on hz ?_ ?_
    · intro r hr b hb
      rw [← hU] at hb
      induction hb using Submodule.span_induction with
      | mem _ hb =>
        obtain ⟨⟨j, i⟩, rfl⟩ := hb
        by_cases hj : j ∈ Set.Icc (-D) D
        · exact Submodule.mem_map_of_mem (Submodule.smul_mem _ _ (band_mem _ hj i))
        · rw [ht _ _ hj _ hr]; exact zero_mem _
      | zero => rw [smul_zero, map_zero]; exact zero_mem _
      | add _ _ _ _ hx hy => rw [smul_add, map_add]; exact add_mem hx hy
      | smul a _ _ hx => rw [smul_comm, map_smul]; exact W.smul_mem _ hx
    · intro a b ha hb
      rw [map_add]
      exact add_mem ha hb
  refine krull I (W := W) (band_fg.map f) fun n => ?_
  rw [← hf n]
  have hn := deep hx hy h n
  rw [pow_succ, ← smul_smul] at hn
  refine Submodule.smul_induction_on hn ?_ ?_
  · intro r hr b hb
    rw [map_smul]
    exact Submodule.smul_mem_smul hr (hu _ hb)
  · intro a b ha hb
    rw [map_add]
    exact add_mem ha hb

/-! #### Descend finite evidence to a Noetherian subring -/

open Filter

variable {I : Ideal R} {d : ι → K} {t : K}

def base0 (F : Finset R) : Subalgebra ℤ R := Algebra.adjoin ℤ (F : Set R)

lemma base0_mem (r : R) : ∀ᶠ F in atTop, r ∈ base0 F := by
  classical
  exact (eventually_ge_atTop ({r} : Finset R)).mono fun F hF =>
    Algebra.subset_adjoin (hF (Finset.mem_singleton_self r))

lemma down {x : K} (hx : x ∈ shifts R t d) :
    ∀ᶠ F : Finset R in atTop, x ∈ shifts (base0 F) t d := by
  classical
  induction hx using Submodule.span_induction with
  | mem x hx =>
    exact Eventually.of_forall fun _ => Submodule.subset_span hx
  | zero => exact Eventually.of_forall fun _ => zero_mem _
  | add _ _ _ _ hx hy => exact (hx.and hy).mono fun _ h => add_mem h.1 h.2
  | smul r _ _ hx => exact (hx.and (base0_mem r)).mono fun F h =>
      Submodule.smul_mem _ (⟨r, h.2⟩ : base0 F) h.1

lemma down_small {x : K} (hx : x ∈ I • shifts R t d) :
    ∀ᶠ F : Finset R in atTop, x ∈ I.under (base0 F) • shifts (base0 F) t d := by
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro r hr x hx
    refine ((down hx).and (base0_mem r)).mono fun F h =>
      Submodule.smul_mem_smul (show (⟨r, h.2⟩ : base0 F) ∈ I.under (base0 F) from hr) h.1
  · intro x y hx hy
    exact (hx.and hy).mono fun _ h => add_mem h.1 h.2

variable [IsLocalRing R]

local notation "𝔪" => maximalIdeal R

lemma obstruction_zero [Finite ι] {U : Subalgebra R K} {x y : K}
    (hx : Approx 𝔪 U x) (hy : Approx 𝔪 U y) (h : x - y ∈ 𝔪 • U.toSubmodule)
    (ht0 : t ≠ 0) (hU : shifts R t d = U.toSubmodule)
    {M : Type} [AddCommGroup M] [Module R M] (f : K →ₗ[R] M)
    (hf : ∀ n, f (step^[n] x - step^[n] y) = f (x - y))
    {D : ℤ} (ht : ∀ i (j : ℤ), j ∉ Set.Icc (-D) D →
      ∀ r ∈ 𝔪, f (r • (t ^ j * d i)) = 0) :
    f (x - y) = 0 := by
  classical
  let W F := shifts (base0 (R := R) F) t d
  have hw (a) (ha : a ∈ U) : ∀ᶠ F in atTop, a ∈ W F := down (by rw [hU]; exact ha)
  have hi (a) (ha : a ∈ 𝔪 • U.toSubmodule) :
      ∀ᶠ F in atTop, a ∈ (𝔪).under (base0 F) • W F := down_small (by rwa [hU])
  have hd (i) : d i ∈ U.toSubmodule := hU ▸ seed_mem i
  have hdd : ∀ᶠ F in atTop, ∀ i j, d i * d j ∈ W F :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => hw _ (U.mul_mem (hd i) (hd j))
  suffices H : ∀ᶠ _ : Finset R in atTop, f (x - y) = 0 from H.exists.choose_spec
  filter_upwards [hdd, hw 1 U.one_mem, hw x hx.mem, hw y hy.mem,
      hi _ hx.err, hi _ hy.err, hi _ h] with F hm ho hFx hFy hxe hye he
  let V := (W F).toSubalgebra ho (fun _ _ => shifts_mul ht0 hm)
  have : Algebra.FiniteType ℤ (base0 F) := Algebra.FiniteType.adjoin_of_finite F.finite_toSet
  have := Algebra.FiniteType.isNoetherianRing ℤ (base0 F)
  obtain ⟨r, hr, hr'⟩ := obstruction (U := V) ⟨hFx, hxe⟩ ⟨hFy, hye⟩ he
    (t := t) (d := d) rfl (f.restrictScalars (base0 F)) hf
    (fun i j hj r hr => ht i j hj r hr)
  change (r : R) • f (x - y) = f (x - y) at hr'
  have hu := isUnit_one_sub_self_of_mem_nonunits (r : R) hr
  exact hu.smul_left_cancel.mp (by rw [smul_zero, sub_smul, one_smul, hr', sub_self])

/-- Compatibility lifts at the level of unrestricted functions. -/
lemma glue (l : LaurentData R K) (x y : K) (hx : Approx 𝔪 l.A x)
    (hy : Approx 𝔪 l.B y) (h : x - y ∈ 𝔪 • l.C.toSubmodule) :
    x - y ∈ 𝔪 • l.A.toSubmodule ⊔ 𝔪 • l.B.toSubmodule := by
  classical
  have hx' : x ^ 2 - x ∈ 𝔪 • l.C.toSubmodule :=
    (Submodule.smul_mono le_rfl (show l.A.toSubmodule ≤ _ from l.AC)) hx.err
  have hy' : y ^ 2 - y ∈ 𝔪 • l.C.toSubmodule :=
    (Submodule.smul_mono le_rfl (show l.B.toSubmodule ≤ _ from l.BC)) hy.err
  obtain ⟨n, d, U, hU, hUC, hs, ht⟩ := l.finite_hull 𝔪 {x, y} {x ^ 2 - x, y ^ 2 - y, x - y}
    (by simpa using And.intro (l.AC hx.mem) (l.BC hy.mem))
    (by simpa using And.intro hx' (And.intro hy' h))
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] at hs ht
  have hd (i) : d i ∈ l.C := hUC (show d i ∈ U.toSubmodule from hU ▸ seed_mem i)
  obtain ⟨D, hD⟩ := (l.tails hd).exists
  let N := 𝔪 • l.A.toSubmodule ⊔ 𝔪 • l.B.toSubmodule
  have hA : 𝔪 • l.A.toSubmodule ≤ N := le_sup_left
  have hB : 𝔪 • l.B.toSubmodule ≤ N := le_sup_right
  rw [← Submodule.Quotient.mk_eq_zero]
  refine obstruction_zero ⟨hs.1, ht.1⟩ ⟨hs.2, ht.2.1⟩ ht.2.2 l.nz hU N.mkQ ?_ (D := D) ?_
  · intro k
    rw [← sub_eq_zero, ← map_sub, sub_sub_sub_comm, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact sub_mem (hA (hx.iterate_sub k)) (hB (hy.iterate_sub k))
  · intro i j hj r hr
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    by_cases h : D ≤ j
    · exact hA (Submodule.smul_mem_smul hr ((hD i).1 j h))
    · have : j ≤ -D := by rw [Set.mem_Icc] at hj; omega
      exact hB (Submodule.smul_mem_smul hr ((hD i).2 j this))

/-! #### Global functions form a local ring -/

omit [IsLocalRing R] in
lemma global_integral (l : LaurentData R K) :
    Algebra.IsIntegral R ↥(l.A ⊓ l.B : Subalgebra R K) := by
  constructor
  intro x
  let U := l.A ⊓ l.B
  apply (isIntegral_algebraMap_iff (A := U) (B := K)).mp
  change (x : K) ∈ (integralClosure R K).toSubring
  by_contra h
  obtain ⟨V, hV, hx⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn h
  let W : Subalgebra R K := {
    V.toSubring with
    algebraMap_mem' := fun r => hV ((integralClosure R K).algebraMap_mem r) }
  apply hx
  refine (Subring.isIntegrallyClosedIn_iff (S := V)).mp inferInstance
    (show IsIntegral W (x : K) from ?_)
  rcases V.mem_or_inv_mem l.t with ht|ht
  · exact integral_mono (Algebra.adjoin_le (Set.singleton_subset_iff.mpr ht))
      ((l.spec_A _).mp x.property.1)
  · exact integral_mono (Algebra.adjoin_le (Set.singleton_subset_iff.mpr ht))
      ((l.spec_B _).mp x.property.2)

lemma near_one {x z u : K} {U : Subalgebra R K}
    (hx : Approx 𝔪 U x) (hz : z - x ∈ 𝔪 • U.toSubmodule)
    (hu : u ∈ U) (h : z * u = 1) :
    x - 1 ∈ 𝔪 • U.toSubmodule := by
  have hs := sub_mem (mul (hx.move hz).err hu) hz
  rwa [sq, sub_mul, mul_assoc, h, mul_one, sub_sub_sub_cancel_left] at hs

lemma near_zero {x z u : K} {U : Subalgebra R K}
    (hx : Approx 𝔪 U x) (hz : z - x ∈ 𝔪 • U.toSubmodule)
    (hu : u ∈ U) (h : (1 - z) * u = 1) :
    x ∈ 𝔪 • U.toSubmodule := by
  have hs := sub_mem (neg_mem (mul (hx.move hz).err hu)) hz
  rwa [← neg_mul, neg_sub, sq, ← mul_one_sub, mul_assoc, h, mul_one, sub_sub_cancel] at hs

lemma connected [StrictLocal R]
    (l : LaurentData R K) (a b : K) (ha : a ∈ l.A) (hb : b ∈ l.B)
    (ha2 : a ^ 2 - a ∈ vanishesOnFiber l.A)
    (hb2 : b ^ 2 - b ∈ vanishesOnFiber l.B)
    (hab : a - b ∈ vanishesOnFiber l.C) :
    (a ∈ vanishesOnFiber l.A ∧ b ∈ vanishesOnFiber l.B) ∨
    (a - 1 ∈ vanishesOnFiber l.A ∧ b - 1 ∈ vanishesOnFiber l.B) := by
  have hx : Approx 𝔪 l.A a := ⟨ha, ha2⟩
  have hy : Approx 𝔪 l.B b := ⟨hb, hb2⟩
  obtain ⟨r, hr, s, hs, hrs⟩ := Submodule.mem_sup.mp (glue l a b hx hy hab)
  have hza : a - r - a ∈ 𝔪 • l.A.toSubmodule := by
    rw [sub_right_comm, sub_self, zero_sub]
    exact neg_mem hr
  have hzb : a - r - b ∈ 𝔪 • l.B.toSubmodule := by
    rwa [sub_right_comm, ← hrs, add_sub_cancel_left]
  let U := l.A ⊓ l.B
  have : Algebra.IsIntegral R U := global_integral l
  have := StrictLocal.domain_local R U
  let z : U := ⟨a - r, (hx.move hza).mem, (hy.move hzb).mem⟩
  rcases isUnit_or_isUnit_one_sub_self z with h|h
  · obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp h
    exact .inr ⟨near_one hx hza u.property.1 (congrArg Subtype.val hu),
      near_one hy hzb u.property.2 (congrArg Subtype.val hu)⟩
  · obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp h
    exact .inl ⟨near_zero hx hza u.property.1 (congrArg Subtype.val hu),
      near_zero hy hzb u.property.2 (congrArg Subtype.val hu)⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.LaurentData

/-!
## Laurent splitting

Lift `z^n = 1` modulo maximal ideal on overlap to an equation
`(z+x)^n = (1-a)(1-b)`. Solve by perturbing the root in central Laurent
degrees and the two factors in respectively high and low degrees. Taking
the central cutoff sufficiently large, cross terms between the factors
stay in the chosen finite band. Taking the band sufficiently large
relative to the center, errors from perturbing at the center also do so.
Then take nth roots.
-/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.LaurentData

open IsLocalRing Filter Polynomial

variable {R K ι : Type} [CommRing R] [IsLocalRing R] [Field K] [Algebra R K]

lemma small_band {x t : K} {d : ι → K}
    (hx : x ∈ maximalIdeal R • shifts R t d) :
    ∀ᶠ D in atTop, x ∈ maximalIdeal R • band R t d D :=
  Small.eventually (fun _ => band_eventually) hx

/-- A large band is roomy enough for perturbations along a given finite
family of central shifts. -/
lemma roomy {t u : K} {d : ι → K} (U : Subalgebra R K)
    (hU : shifts R t d = U.toSubmodule)
    (p : K[X]) (hp : ∀ n, p.coeff n ∈ U)
    (hu : u ∈ U)
    (he : p.coeff 1 * u - 1 ∈ vanishesOnFiber U)
    {α : Type} [Finite α] (w : α → K) (hw : ∀ j, w j ∈ U) :
    ∀ᶠ D in atTop,
      (∀ j, (p.coeff 1 * u - 1) * w j ∈ maximalIdeal R • band R t d D) ∧
      ∀ n (k : Fin n → α), p.coeff n * ∏ i, (u * w (k i)) ∈ band R t d D := by
  apply Eventually.and
  · refine eventually_all.mpr fun j => small_band ?_
    rw [hU]
    exact Small.mul he (fun _ hx => U.mul_mem hx (hw j))
  · have h : ∀ᶠ D in atTop, ∀ n ∈ p.support, ∀ k : Fin n → α,
        p.coeff n * ∏ i, (u * w (k i)) ∈ band R t d D := by
      refine (eventually_all_finset _).mpr fun n _ => eventually_all.mpr fun k =>
        band_eventually ?_
      rw [hU]
      exact U.mul_mem (hp n) (prod_mem fun i _ => U.mul_mem hu (hw _))
    refine h.mono fun D hD n k => ?_
    by_cases hz : p.coeff n = 0
    · rw [hz, zero_mul]
      exact zero_mem _
    · exact hD n (mem_support_iff.mpr hz) k

variable [StrictLocal R]

lemma from_hull (l : LaurentData R K) (p : K[X]) (u : K)
    [Fintype ι] (d : ι → K) (U : Subalgebra R K)
    (hU : shifts R l.t d = U.toSubmodule) (hUC : U ≤ l.C)
    (hp : ∀ n, p.coeff n ∈ U)
    (hu : u ∈ U) (h0 : p.coeff 0 ∈ vanishesOnFiber U)
    (he : p.coeff 1 * u - 1 ∈ vanishesOnFiber U) :
    ∃ x ∈ vanishesOnFiber l.C, ∃ a ∈ vanishesOnFiber l.A, ∃ b ∈ vanishesOnFiber l.B,
      p.eval x + a + b - a * b = 0 := by
  have hd (i) : d i ∈ U.toSubmodule := hU ▸ seed_mem i
  -- Central cutoff: estimates products of generators, separates tails.
  have hprod : ∀ᶠ M in atTop, ∀ i j, d i * d j ∈ band R l.t d M :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      band_eventually (by rw [hU]; exact U.mul_mem (hd i) (hd j))
  obtain ⟨M, ⟨hpos, hprod⟩, htail⟩ := (((eventually_gt_atTop 0).and hprod).and
    (l.tails (fun i => hUC (hd i)))).exists
  let w : Option (Window M ι) → K := fun j => Option.elim j 0 (shifted l.t d M)
  have hw : ∀ j, w j ∈ U := by
    rintro (_|j)
    · exact zero_mem U
    · exact show _ ∈ U.toSubmodule from hU ▸ shifts_mem j.1.val j.2
  -- Overall cutoff: roomy enough for perturbations in the center,
  -- as well as the initial error. No need to explicitly request M ≤ D.
  have hz : p.coeff 0 ∈ maximalIdeal R • shifts R l.t d := by rw [hU]; exact h0
  obtain ⟨D, h0D, hlin, hpow⟩ := ((small_band hz).and (roomy U hU p hp hu he w hw)).exists
  let s := shifted l.t d D
  let a (i : Window D ι) := if M ≤ i.1.val then s i else 0
  let b (i : Window D ι) := if i.1.val ≤ -M then s i else 0
  have ha (i) : a i ∈ l.A := by
    unfold a
    split
    · exact (htail i.2).1 _ ‹_›
    · exact zero_mem _
  have hb (i) : b i ∈ l.B := by
    unfold b
    split
    · exact (htail i.2).2 _ ‹_›
    · exact zero_mem _
  have cw (i) : ∃ j, w j = s i - a i - b i := by
    unfold a b
    split <;> split
    · omega
    · exact ⟨none, by rw [sub_self, sub_zero]; rfl⟩
    · exact ⟨none, by rw [sub_zero, sub_self]; rfl⟩
    · have h : i.1.val ∈ Set.Icc (-M) M := by constructor <;> omega
      rw [sub_zero, sub_zero]
      exact ⟨some (⟨_, h⟩, i.2), rfl⟩
  choose c hc using cw
  let v i := u * w (c i)
  have hv (i) : v i ∈ l.C := hUC (U.mul_mem hu (hw (c i)))
  have h1 (i) : p.coeff 1 * v i + a i + b i - s i ∈ maximalIdeal R • band R l.t d D := by
    rw [show p.coeff 1 * v i + a i + b i - s i = (p.coeff 1 * u - 1) * w (c i) by
      unfold v; rw [hc]; ring]
    exact hlin (c i)
  have hcross (i j) : a i * b j ∈ band R l.t d D := by
    unfold a b
    split
    · split
      · unfold s shifted
        rw [mul_mul_mul_comm, ← zpow_add₀ l.nz]
        refine band_zpow l.nz (hprod _ _) _ _ ?_
        have hi := i.1.property.2
        have hj := j.1.property.1
        rw [← le_sub_iff_add_le, abs_le]
        omega
      · rw [mul_zero]; exact zero_mem _
    · rw [zero_mul]; exact zero_mem _
  obtain ⟨x, hx, hx'⟩ := StrictLocal.solve_cross p s v a b (band R l.t d D) rfl h0D h1
    (fun n _ k => hpow n (c ∘ k)) hcross
  refine ⟨_, sum_mem ?_, _, sum_mem ?_, _, sum_mem ?_, hx'⟩
  · exact fun i _ => Submodule.smul_mem_smul (hx i) (hv i)
  · exact fun i _ => Submodule.smul_mem_smul (hx i) (ha i)
  · exact fun i _ => Submodule.smul_mem_smul (hx i) (hb i)

lemma solve (l : LaurentData R K) (p : K[X]) (u : K)
    (hp : ∀ n, p.coeff n ∈ l.C)
    (hu : u ∈ l.C) (h0 : p.coeff 0 ∈ vanishesOnFiber l.C)
    (he : p.coeff 1 * u - 1 ∈ vanishesOnFiber l.C) :
    ∃ x ∈ vanishesOnFiber l.C, ∃ a ∈ vanishesOnFiber l.A, ∃ b ∈ vanishesOnFiber l.B,
      p.eval x + a + b - a * b = 0 := by
  classical
  obtain ⟨n, d, U, hU, hUC, hs, ht⟩ := l.finite_hull (maximalIdeal R)
    (insert u (p.support.image p.coeff)) {p.coeff 0, p.coeff 1 * u - 1}
    (by simpa using And.intro hu (fun n (_ : p.coeff n ≠ 0) => hp n))
    (by simpa [vanishesOnFiber] using And.intro h0 he)
  refine l.from_hull p u d U hU hUC ?_ (hs _ (by simp)) (ht _ (by simp)) (ht _ (by simp))
  intro n
  by_cases h : p.coeff n = 0
  · rw [h]; exact zero_mem _
  · exact hs _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (mem_support_iff.mpr h)))

omit [StrictLocal R] in
lemma roots [IsAlgClosed K] {n : ℕ} (hn : 0 < n) {x a b : K} (he : x ^ n = a * b) :
    ∃ y z : K, y ^ n = a ∧ z ^ n = b ∧ y * z = x := by
  obtain ⟨y, rfl⟩ := IsAlgClosed.exists_pow_nat_eq a hn
  by_cases h : y = 0
  · obtain ⟨z, rfl⟩ := IsAlgClosed.exists_pow_nat_eq b hn
    subst y
    have hx : x = 0 := by simpa [hn.ne'] using he
    exact ⟨0, z, rfl, rfl, by rw [zero_mul, hx]⟩
  · exact ⟨y, x / y, rfl, by rw [div_pow, he, mul_div_cancel_left₀ _ (pow_ne_zero _ h)],
      mul_div_cancel₀ _ h⟩

lemma split [IsAlgClosed K]
    (l : LaurentData R K) (n : ℕ) (hn : IsUnit (n : R))
    (z : K) (hz : z ∈ l.C) (hz' : z ^ n - 1 ∈ vanishesOnFiber l.C) :
    ∃ a ∈ l.A, ∃ b ∈ l.B,
      a ^ n - 1 ∈ vanishesOnFiber l.A ∧
      b ^ n - 1 ∈ vanishesOnFiber l.B ∧
      a * b - z ∈ vanishesOnFiber l.C := by
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h => hn.ne_zero (h ▸ Nat.cast_zero)
  obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp hn
  have hu : (n : K) * algebraMap R K u = 1 := by
    rw [← map_natCast (algebraMap R K), ← map_mul, hu, map_one]
  let p := taylor z (X ^ n - 1)
  have hp (i) : p.coeff i ∈ l.C := by
    let q := taylor (⟨z, hz⟩ : l.C) (X ^ n - 1)
    have h : q.map (algebraMap l.C K) = p := by
      rw [map_taylor, Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_one]
      rfl
    rw [← h, coeff_map]
    exact (q.coeff i).property
  have he : p.coeff 1 * (algebraMap R K u * z) = z ^ n := by
    unfold p
    rw [taylor_coeff_one, derivative_sub, derivative_X_pow, derivative_one, sub_zero, eval_mul,
      eval_C, eval_pow, eval_X, mul_mul_mul_comm, hu, one_mul, ← pow_succ, Nat.sub_add_cancel hn0]
  obtain ⟨x, hx, a, ha, b, hb, hab⟩ := l.solve p _ hp (mul_mem (l.C.algebraMap_mem u) hz)
    (by rwa [taylor_coeff_zero, eval_sub, eval_pow, eval_X, eval_one]) (by rwa [he])
  have hab' : (x + z) ^ n = (1 - a) * (1 - b) := by
    unfold p at hab
    rw [taylor_eval, eval_sub, eval_pow, eval_X, eval_one] at hab
    linear_combination hab
  obtain ⟨y, w, hy, hw, hyw⟩ := roots hn0 hab'
  refine ⟨y, (l.spec_A _).mpr (.of_pow hn0 ?_), w, (l.spec_B _).mpr (.of_pow hn0 ?_), ?_, ?_, ?_⟩
  · rw [hy, ← l.spec_A]; exact sub_mem (one_mem _) (Submodule.smul_le_right ha)
  · rw [hw, ← l.spec_B]; exact sub_mem (one_mem _) (Submodule.smul_le_right hb)
  · simpa [hy] using ha
  · simpa [hw] using hb
  · rwa [hyw, add_sub_cancel_right]

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.LaurentData

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

public theorem laurentGluing : LaurentGluing where
  connected := LaurentData.connected
  split := LaurentData.split

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
