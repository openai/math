module

public import OAI.NumberTheory.Langlands.CFT.Local.Frob
public import OAI.NumberTheory.Langlands.CFT.World
public import OAI.NumberTheory.Langlands.CFT.LocalAPI

/-! Unramified reference extensions and seeds. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.CFT

/-- A character with desired value on a generator. -/
theorem exists_gen_char {G : Type*} [Group G] [Finite G]
    {s : G} (hs : ∀ g, g ∈ Subgroup.zpowers s)
    {z : Multiplicative QZ} (hz : z ^ Nat.card G = 1) :
    ∃ χ : G →* Multiplicative QZ, χ s = z := by
  obtain ⟨φ, hφ, he⟩ := exists_invariant_gen Nat.card_pos.ne' (dvd_refl _) s
    (orderOf_eq_card_of_forall_mem_zpowers hs)
  obtain ⟨g, rfl⟩ := (hφ.mem_range z).mpr hz
  obtain ⟨k, rfl⟩ := hs g
  exact ⟨φ ^ k, by simp⟩

namespace Local

open Langlands

open Function

variable {K L : Type}
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
  {f : K →+* L}

/-- Seed relation: a symbol for an unramified character. -/
def Unram (y : Br f) (x : Multiplicative QZ) : Prop :=
  ∃ χ z, UR χ z ∧ ∃ a : Kˣ, y = brSymbol f χ a ∧ x = z ^ ordInt (a : K)

omit [LocalFld L] [IsUltrametricDist L] in
theorem Unram.zpow {y : Br f} {x} (h : Unram y x) (l : ℤ) :
    Unram (y ^ l) (x ^ l) := by
  obtain ⟨χ, z, hχ, a, rfl, rfl⟩ := h
  exact ⟨χ, z, hχ, a ^ l, (map_zpow _ _ _).symm, by
    rw [Units.val_zpow_eq_zpow_val, ordInt_zpow, ← zpow_mul, mul_comm]⟩

omit [IsUltrametricDist L] in
theorem Unram.restrict {K' L' : Type}
    [NontriviallyNormedField K'] [LocalFld K'] [IsUltrametricDist K']
    [NontriviallyNormedField L'] [LocalFld L']
    (hf : f.IsGalois) (f' : K' →+* L')
    {i : K →+* K'} (ci : Continuous i) {j : L →+* L'} (cj : Continuous j)
    (sq : j.comp f = f'.comp i) {y : Br f} {x} (h : Unram y x) :
    Unram (brRes hf f' i j sq y) (x ^ i.degree) := by
  obtain ⟨χ, z, hχ, a, rfl, rfl⟩ := h
  refine ⟨_, _, hχ.restrict hf f' ci cj sq, _, brRes_symbol .., ?_⟩
  change _ = _ ^ ordInt (i (a : K))
  rw [ord_map ci, ← zpow_natCast, ← zpow_natCast z (resDegree K K'), ← zpow_mul,
    ← zpow_mul, ← ef ci, Nat.cast_mul, mul_comm, mul_comm (ramIndex K K' : ℤ)
      (resDegree K K'), mul_assoc]

theorem ur_exists (cf : Continuous f) (hf : f.IsGalois)
    (hr : ramIndex K L = 1) {z : Multiplicative QZ} (hz : z ^ f.degree = 1) :
    ∃ χ : f.Gal →* Multiplicative QZ, UR χ z := by
  obtain ⟨s, hs⟩ := exists_frob cf hf
  have fin := f.finite_of_continuous_local cf
  rw [← hf.card_gal fin] at hz
  have := fin.gal
  obtain ⟨χ, rfl⟩ := exists_gen_char (hs.gen cf hf hr) hz
  exact ⟨χ, ur_of_one cf hf hr hs χ⟩

theorem unram_exists (cf : Continuous f) (hf : f.IsGalois)
    (hr : ramIndex K L = 1) :
    ∃ y : Br f, Unram y (mfrac f.degree) := by
  obtain ⟨χ, hχ⟩ := ur_exists cf hf hr (pow_mfrac _)
  exact ⟨_, χ, _, hχ, uniformizer K, rfl, by rw [ordInt_uniformizer, zpow_one]⟩

/-- Computing norms and invariants in unramified extensions. -/
theorem reference (cf : Continuous f) (hf : f.IsGalois)
    (hb : Nat.card (Br f) ∣ Nat.card f.Gal) (hr : ramIndex K L = 1) :
    (∀ a : Kˣ, a ∈ f.normUnits.range ↔ (f.degree : ℤ) ∣ ordInt (a : K)) ∧
    ∃ I : Br f →* Multiplicative QZ, Injective I ∧
      ∀ y x, Unram y x → I y = x := by
  obtain ⟨s, hs⟩ := exists_frob cf hf
  have gen := hs.gen cf hf hr
  have fin := f.finite_of_continuous_local cf
  have := fin.gal
  let := Fintype.ofFinite f.Gal
  have : IsCyclic f.Gal := isCyclic_iff_exists_zpowers_eq_top.mpr
    ⟨s, top_unique fun g _ => gen g⟩
  let v : Kˣ →* f.Gal := MonoidHom.mk' (fun a => s ^ ordInt (a : K)) fun a b => by
    rw [Units.val_mul, ordInt_mul a.ne_zero b.ne_zero, zpow_add]
  have hv : Surjective v := by
    intro g
    obtain ⟨l, rfl⟩ := gen g
    have he : v (uniformizer K) = s := by
      change s ^ ordInt _ = _
      rw [ordInt_uniformizer, zpow_one]
    exact ⟨uniformizer K ^ l, by rw [map_zpow, he]⟩
  have h (a : Kˣ) : v a = 1 ↔ (f.degree : ℤ) ∣ ordInt (a : K) := by
    rw [← hf.card_gal fin, ← orderOf_eq_card_of_forall_mem_zpowers gen,
      orderOf_dvd_iff_zpow_eq_one]
    rfl
  have hn (b : Lˣ) : v (f.normUnits b) = 1 := by
    rw [h, ord_normUnits cf, ← ef cf, hr, one_mul]
    exact dvd_mul_right _ _
  obtain ⟨-, hnorm, I, hI, hsym⟩ := (unitNormPair hf fin).reference hb
    (.id _) injective_id v hv hn
  refine ⟨fun a => (hnorm a).symm.trans (h a), I, hI.injective, ?_⟩
  rintro _ _ ⟨χ, z, hχ, a, rfl, rfl⟩
  apply (hsym χ a).trans
  change χ (s ^ ordInt (a : K)) = _
  rw [map_zpow, hχ s 1 hs, pow_one]

theorem unram_norm_iff [LocalFormation] (cf : Continuous f) (hf : f.IsGalois)
    (hr : ramIndex K L = 1) (a : Kˣ) :
    a ∈ f.normUnits.range ↔ (f.degree : ℤ) ∣ ordInt (a : K) := by
  have fin := f.finite_of_continuous_local cf
  have hc := (LocalFormation.laws.isInvariant hf cf).card fin.degree_pos.ne'
  exact (reference cf hf ((hc.trans (hf.card_gal fin).symm).dvd) hr).1 a

theorem ur_inv [LocalFormation] (cf : Continuous f) (hf : f.IsGalois)
    {χ : f.Gal →* Multiplicative QZ} {z} (hχ : UR χ z) (a : Kˣ) :
    localInv f (brSymbol f χ a) = z ^ ordInt (a : K) := by
  obtain ⟨s, hs⟩ := exists_frob cf hf
  rw [LocalFormation.laws.unram hf cf s, hχ s 1 hs, pow_one]
  · simpa only [FrobPow, pow_one] using hs
  · intro g hg
    rw [hχ g 0, pow_zero]
    simpa only [FrobPow, pow_zero, pow_one] using hg

/-- Comparing to a reference after inflation to a common extension. -/
theorem Unram.compare
    {M N : Type}
    [NontriviallyNormedField M] [LocalFld M] [IsUltrametricDist M]
    [NontriviallyNormedField N] [LocalFld N] [IsUltrametricDist N]
    (cf : Continuous f) (hf : f.IsGalois)
    {u : K →+* M} (cu : Continuous u) (hu : u.IsGalois)
    (hr : ramIndex K M = 1) (hd : u.degree = f.degree)
    {v : K →+* N} (cv : Continuous v) (hv : v.IsGalois)
    {j : L →+* N} (cj : Continuous j) (ej : j.comp f = v.comp (.id K))
    {k : M →+* N} (ck : Continuous k) (ek : k.comp u = v.comp (.id K))
    {y : Br f} {x} (h : Unram y x) :
    ∃ w : Br u, Unram w x ∧ brRes hu v _ _ ek w = brRes hf v _ _ ej y := by
  obtain ⟨χ, z, hχ, a, rfl, rfl⟩ := h
  obtain ⟨ψ, hψ⟩ := ur_exists cu hu hr (z := z) (by rw [hd]; exact hχ.pow cf hf)
  refine ⟨_, ⟨ψ, z, hψ, a, rfl, rfl⟩, ?_⟩
  have ci : Continuous (RingHom.id K) := continuous_id
  rw [brRes_symbol, brRes_symbol, UR.unique cv hv (hψ.restrict hu v ci ck ek)
    (hχ.restrict hf v ci cj ej)]

end Local
end OAI.NumberTheory.Langlands.CFT
