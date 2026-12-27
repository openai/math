module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Voyager.Manifest
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Voyager.Logbook

/-!
# Relative presentation; single value in low degrees
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSDSpec Abelian Conductor Polynomial _root_.CategoryTheory CategoryTheory _root_.Function Function
open BSDSpec.P8.Norm

namespace BSD.P8.Voyager
open Common GS Shoal


attribute [local instance_reducible] Common.Weil.BC Common.Weil.BC.left Common.Weil.BC.right Common.Weil.BC.map RingPushout.desc
  Points.WR.Tensor Points.WR.left Points.WR.right Points.WR.desc

variable {p q : Nat.Primes} {n m : ℕ} [NeZero n] [NeZero m]
    {E : AV ℚ} {P : Biext E.toGS E.toGS} {y : E.pts ℚ} {χ : Character q n}
    {Θ : Polynomial ℤ}
local notation "W" => χ.wheel E
local notation "L" => Wheel.absolute W
local notation "H" => Wheel.hub E χ.κ (Wheel.basisEmb _)

private theorem both_congr {x f g : RingOf p} (h : x ∣ f - g) :
    both x f = both x g := by
  obtain ⟨a,ha⟩ := h
  have : f = x * a + g := sub_eq_iff_eq_add.mp ha
  subst f
  exact le_antisymm
    (both_le.mpr ⟨both_fst, mem_both.mpr ⟨a,1,by ring⟩⟩)
    (both_le.mpr ⟨both_fst, mem_both.mpr ⟨-a,1,by ring⟩⟩)

namespace Chart
variable (c : Chart P y p χ Θ) (a : Hop p n m)
local notation "M" => χ.layer E a.d

abbrev apex : (H).Apex (inc q a.d) :=
  (M).apex _ (Wheel.basisEmb_comp _)

lemma apex_unique (U : (H).Apex (inc q a.d)) : U = apex (χ := χ) a :=
  (M).apex_unique _ _ U

include c

omit [NeZero n] in
lemma one_read (hn : 1 < n) {z : ℂ} (hz : IsPrimitiveRoot z n)
    {ι : ℂ →+* PadicAlgCl p} {f : R p} (hf : Reads p E.spec χ z ι f) :
    fac p n ∣ ink p Θ - f := by
  rw [←aeval_zero c.pp (hz.map_of_injective ι.injective), map_sub, c.theta_eval hn ι hz,
    sub_eq_zero]
  exact hf.symm

theorem primitive_spec (U : (H).Apex (inc q a.d)) :
    Primitive p (χ := χ) U := by
  rw [apex_unique a U]
  constructor
  · exact (M).A.spec_isAV
  · intro z hz ι f hf C
    have h := presentationA M C (c.cycled_primitive a)
    rw [c.primitive a, both_congr (c.one_read a.one hz hf)] at h
    exact h
  · intro z hz hv
    rw [c.theta_zero a.one hz,c.fac_iff a.one] at hv
    exact ⟨(c.growth a hv).2.2, fun C => (shaP_iff (M).A p C).mpr (c.growth a hv).2.1⟩
  · intro z hz hv
    rw [Ne, c.theta_zero a.one hz,c.fac_iff a.one] at hv
    have hr := (c.still a).mp hv
    exact ⟨hr, fun C => presentsSha (M).A p C (c.stage.noP_A M) hr⟩

theorem relative (hs : ∃ C, Subsingleton (ShaP p (E.spec.over (K q m)) C))
    (a : Hop p n m) :
    Diagram p (χ := χ) (H) (generated p n (image p Θ)) := by
  obtain ⟨C,hs⟩ := hs
  have h := c.diagram
  rw [c.presentation a ((port_iff E (χ.lower a.d) C).mp hs)] at h
  exact h

include a

theorem one_value (low : m ≤ 2) {z : ℂ} (hz : IsPrimitiveRoot z n)
    {ι : ℂ →+* PadicAlgCl p} {f : R p} (hf : Reads p E.spec χ z ι f)
    (hl : relation p m ∣ f) :
    Diagram p (χ := χ) (H) (generated p n f) := by
  have hd : T p n ∣ ink p Θ - f := by
    rw [←T_prod c.pp,a.divisors]
    apply facs_dvd
    intro d dh
    rcases Finset.mem_insert.mp dh with rfl|dh
    · exact ⟨c.pp,c.one_read a.one hz hf⟩
    · have dv := (Nat.mem_divisors.mp dh).1
      have pd := a.pow.of_dvd dv
      exact ⟨pd,(fac_dvd pd).trans ((T_dvd dv).trans (dvd_sub (c.low_theta a.d low) hl))⟩
  have h := c.diagram
  rw [c.presentation a ((c.lower a.d).little low).2.1, both_congr hd] at h
  exact h

omit a

theorem low_spec (low : n ≤ 2) :
    (E.spec.over (K q n)).rank = n ∧
    (∀ C, Subsingleton (ShaP p (E.spec.over (K q n)) C)) ∧
    ∀ (h : Hub E.spec χ.κ) C, ∃ g,
      Presentation p (C := C) h.s (Ideal.span {relation p n}) g := by
  obtain ⟨hj,hs,hr⟩ := c.little low
  refine ⟨(χ.pier_rank E).symm.trans hr, fun C => (port_iff E χ C).mpr hs,fun h C => ?_⟩
  rw [Wheel.hub_unique E χ.κ (Wheel.basisEmb _) h]
  have d := c.diagram
  rw [hj] at d
  obtain ⟨_,_,_,_,hg,_⟩ := d C
  exact ⟨_,hg⟩

omit [NeZero n] in
theorem first : First p E.spec χ := by
  have d := Nat.gcd_dvd_left n 2
  have : NeZero (n.gcd 2) := ⟨(c.pp.of_dvd d).pos.ne'⟩
  exact ⟨shapiro,(c.lower d).low_spec (Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right ..))⟩

end Chart
end BSD.P8.Voyager

end OAI.NumberTheory.BirchSwinnertonDyer
