module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Stages

/-!
# The meromorphic localization as direct limit

Common in FC §§70–71 and P3.
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Stages

open CategoryTheory Sites Filter

variable {k : Type} [Field k] {R : CommAlgCat.{0} k} {d : Deco R}
    {U : Stages d} {s : U.S}

lemma basic_event {x} (hx : x ∈ d.denom) :
    ∀ᶠ t in atTop, U.patch t ≤ PrimeSpectrum.basicOpen x := by
  obtain ⟨t,ht⟩ := U.large _ hx
  exact (eventually_ge_atTop t).mono (fun _ h => (U.anti h).trans ht)

lemma unit_event {x} (hx : x ∈ d.denom) :
    ∀ᶠ t in atTop, IsUnit (U.inc t x) := by
  filter_upwards [U.basic_event hx] with t ht
  have : IsUnit (Reg.inc (PrimeSpectrum.basicOpen x) x) :=
    show IsUnit (algebraMap _ (Reg (PrimeSpectrum.basicOpen x)) x) from
      IsLocalization.Away.algebraMap_isUnit x
  rw [← show Reg.resO ht (Reg.inc _ x) = U.inc t x from
    ConcreteCategory.congr_hom (Reg.inc_resO ht) x]
  exact this.map (Reg.resO ht).hom

lemma inc_mer (s : U.S) (a) : U.toMer s (U.inc s a) = d.mer a :=
  ConcreteCategory.congr_hom (U.inc_toMer s) a

variable (U) in
public theorem toMer_surj (x : d.Mer) :
    ∀ᶠ t in atTop, ∃ y, U.toMer t y = x := by
  obtain ⟨⟨a,b⟩,h⟩ := IsLocalization.surj d.denom (S := Localization _) x
  change x * d.mer b.val = d.mer a at h
  filter_upwards [U.unit_event b.property] with t ht
  obtain ⟨y,hy⟩ := ht.dvd (a := U.inc t a)
  use y
  apply (d.mer_unit b.property).mul_right_cancel
  rw [h, ← inc_mer t, ← inc_mer t a, hy, map_mul, mul_comm]

lemma inc_zero_event {x} (h : d.mer x = 0) :
    ∀ᶠ t in atTop, U.inc t x = 0 := by
  obtain ⟨m,hm⟩ := (IsLocalization.map_eq_zero_iff d.denom (Localization _) x).mp h
  filter_upwards [U.unit_event m.property] with t ht
  exact ht.mul_left_cancel (by rw [← map_mul, hm, map_zero, mul_zero])

lemma res_repr (x : U.O s) :
    ∃ (a b : R), b ∈ d.denom ∧
      ∀ᶠ t in atTop, ∃ h : s ≤ t, U.res h x * U.inc t b = U.inc t a := by
  obtain ⟨g,ug,p⟩ := U.small s
  obtain ⟨n,a,h⟩ := IsLocalization.Away.surj g (Reg.val (Reg.resO p x))
  rw [← map_pow] at h
  have h : Reg.resO p x * Reg.inc _ (g^n) = Reg.inc _ a := h
  refine ⟨a, g^n, pow_mem ug n, ?_⟩
  filter_upwards [eventually_ge_atTop s, U.basic_event ug] with t ht q
  use ht
  have ri (z) : Reg.resO q (Reg.inc _ z) = U.inc t z :=
    ConcreteCategory.congr_hom (Reg.inc_resO q) _
  rw [← ri, ← ri a, ← h, map_mul, show Reg.resO q (Reg.resO p x) = U.res ht x from
    ConcreteCategory.congr_hom (Reg.resO_resO p q) _]

public theorem toMer_zero {x : U.O s} (e : U.toMer s x = 0) :
    ∀ᶠ t in atTop, ∃ h : s ≤ t, U.res h x = 0 := by
  obtain ⟨a,b,hb,h⟩ := res_repr x
  have z : d.mer a = 0 := by
    obtain ⟨t,ht,ex⟩ := h.exists
    rw [← inc_mer t, ← ex, map_mul,
      show U.toMer t (U.res ht x) = U.toMer s x from
        ConcreteCategory.congr_hom (U.res_toMer ht) x, e, zero_mul]
  filter_upwards [U.inc_zero_event z, U.unit_event hb, h] with t ha hb' e
  obtain ⟨ht,e⟩ := e
  exact ⟨ht, hb'.mul_right_cancel (by rw [e, ha, zero_mul])⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Stages
