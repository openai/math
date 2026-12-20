module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Generic
import OAI.NumberTheory.Transcendence.Geo.Proj.AmpleAvoid
import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilDivisors.Fiber
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing

/-! Weak approximation for scaling packets. -/

@[expose] public section
noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Neron

open Filter
open scoped WithZero

variable {B : Base} {I : Type} [Finite I]

private def normV (v : B.V) : Valuation B.K ℤᵐ⁰ :=
  (IsDiscreteValuationRing.maximalIdeal v.O).valuation _

open IsDedekindDomain.HeightOneSpectrum

private lemma normV_le (v : B.V) (a : B.K) :
    normV v a ≤ 1 ↔ a ∈ Set.range v.incl := by
  refine ⟨fun h => IsDiscreteValuationRing.exists_lift_of_le_one h, ?_⟩
  rintro ⟨x,rfl⟩
  exact valuation_le_one ..

private lemma normV_lt (v : B.V) (a b : v.O)
    (ha : ¬ IsUnit a) (hb : IsUnit b) :
    normV v (v.incl a) < normV v (v.incl b) := by
  have e : normV v (v.incl b) = 1 :=
    (valuation_eq_one_iff_notMem _).mpr (fun h => h hb)
  rw [e]
  exact (valuation_lt_one_iff_mem _ _).mpr ha

open OAI.NumberTheory.Transcendence

private lemma sections {E : Set B.V} (hE : E.Finite)
    (P : B.V → Prop) (L : B.X.Line) (l : L.IsAmple) :
    ∀ᶠ n : ℕ in atTop, ∃ s : B.X.Raw, (L^n).Reg s ∧ B.X.genericValue s ≠ 0 ∧
    ∀ v ∈ E, IsUnit (s v.x) ↔ P v := by
  let S := insert (genericPoint B.X) (Base.V.x '' {v ∈ E | P v})
  let T := {v ∈ E | ¬ P v}
  have hS : S.Finite := ((hE.sep _).image _).insert _
  let U : B.X.Opens := ⟨(⋃ v ∈ T, {v.x})ᶜ,
    ((hE.sep _).isClosed_biUnion (fun v _ => v.closed)).isOpen_compl⟩
  have sub : S ⊆ U := by
    intro x hx e
    obtain ⟨v,⟨_,n⟩,rfl⟩ := Set.mem_iUnion₂.mp e
    rcases hx with h|⟨v',⟨_,p⟩,h⟩
    · exact v.ne_generic h
    · exact n (Base.V.ext h ▸ p)
  filter_upwards [l.eventually_avoid hS sub] with n hn
  obtain ⟨s,r,-,ok,i⟩ := hn
  exact ⟨s,r,(Scheme.isUnit_of_mem_unitOpen (ok (Set.mem_insert ..))).ne_zero,
    fun v hv => r.mem_unitOpen.symm.trans
      ⟨fun h => by
        by_contra p
        exact i h (Set.mem_iUnion₂.mpr ⟨v,⟨hv,p⟩,rfl⟩),
      fun p => ok (Set.mem_insert_of_mem _ ⟨v,⟨hv,p⟩,rfl⟩)⟩⟩

private lemma force {E : Set B.V} (hE : E.Finite) (d : B.V → I) :
    ∃ c : I → B.K, (∀ i, c i ≠ 0) ∧
      ∀ v ∈ E, ∀ i, i ≠ d v → normV v (c i) < normV v (c (d v)) := by
  obtain ⟨L,l⟩ := IsProjective.exists_isAmple B.π
  obtain ⟨n,hn⟩ := (eventually_all.mpr
    (fun i => sections hE (fun v => i = d v) L l)).exists
  choose s r nz h using hn
  let c (i) : B.K := B.X.genericValue (s i)
  refine ⟨c,nz,fun v hv i ne => ?_⟩
  let w : B.K := (L^n).weight v.x
  have eq (j) : c j = v.incl (s j v.x) * w := (r j v.x).genericValue_eq
  have p : 0 < normV v w :=
    pos_iff_ne_zero.mpr ((map_ne_zero _).mpr ((L^n).weight_ne_zero v.x))
  rw [eq,eq (d v), map_mul,map_mul]
  exact mul_lt_mul_of_pos_right (normV_lt v _ _ ((h i v hv).not.mpr ne)
    ((h _ v hv).mpr rfl)) p

private lemma eventually_le {x : ℤᵐ⁰} (ne : x ≠ 0) (h : x < 1) (y : ℤᵐ⁰) :
    ∀ᶠ n : ℕ in atTop, x^n * y ≤ 1 := by
  lift x to Multiplicative ℤ using ne
  by_cases e : y = 0
  · simp [e]
  lift y to Multiplicative ℤ using e
  have hx : x < 1 := WithZero.coe_lt_coe.mp h
  obtain ⟨n,hn⟩ := exists_pow_lt hx y⁻¹
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [← WithZero.coe_pow,← WithZero.coe_mul]
  apply WithZero.coe_le_coe.mpr
  calc
    _ ≤ y⁻¹ * y := mul_le_mul_left ((pow_le_pow_right_of_le_one' hx.le hm).trans hn.le) _
    _ = 1 := inv_mul_cancel _

theorem scales {J : Type} [Finite J]
    (C : I → I → J → B.K) (good : B.V → I → Prop)
    (cover : ∀ v, ∃ i, good v i)
    (large : ∀ᶠ v in cofinite, (∀ i, good v i) ∧
      ∀ i j t, C i j t ∈ Set.range v.incl) :
    ∃ c : I → B.K, (∀ i, c i ≠ 0) ∧
      ∀ v, ∃ i, good v i ∧ ∀ j, j ≠ i → ∀ t,
        c j / c i * C i j t ∈ Set.range v.incl := by
  choose d hd using cover
  let E := {v | ¬ ((∀ i, good v i) ∧ ∀ i j t, C i j t ∈ Set.range v.incl)}
  have hE : E.Finite := eventually_cofinite.mp large
  obtain ⟨b,nz,p⟩ := force hE d
  have ev : ∀ᶠ n : ℕ in atTop, ∀ v ∈ E, ∀ j, j ≠ d v → ∀ t,
      b j ^ n / b (d v) ^ n * C (d v) j t ∈ Set.range v.incl := by
    refine hE.eventually_all.mpr fun v hv => eventually_all.mpr fun j => ?_
    by_cases e : j = d v
    · simp [e]
    have r : normV v (b j / b (d v)) < 1 := by
      rw [map_div₀]
      rw [div_lt_iff₀ (zero_le.trans_lt (p v hv j e)), one_mul]
      exact p v hv j e
    have nr := (map_ne_zero (normV v)).mpr (div_ne_zero (nz j) (nz (d v)))
    filter_upwards [eventually_all.mpr (fun t =>
      eventually_le nr r (normV v (C (d v) j t)))] with n hn _ t
    rw [← normV_le, ← div_pow,map_mul,map_pow]
    exact hn t
  obtain ⟨n,hn⟩ := ev.exists
  refine ⟨fun i => b i ^ n, fun i => pow_ne_zero _ (nz _), fun v => ?_⟩
  by_cases hv : v ∈ E
  · exact ⟨d v, hd v, hn v hv⟩
  simp only [E,Set.mem_ofPred,not_not] at hv
  have : Nonempty I := ⟨d v⟩
  obtain ⟨i,h⟩ := Finite.exists_max (fun i => normV v (b i ^ n))
  refine ⟨i,hv.1 _,fun j _ t => (normV_le ..).mp ?_⟩
  rw [map_mul,map_div₀]
  exact mul_le_one' (div_le_one_of_le₀ (h j) zero_le) ((normV_le ..).mpr (hv.2 ..))

end OAI.AlgebraicGeometry.FunctionFieldBSD.Neron
