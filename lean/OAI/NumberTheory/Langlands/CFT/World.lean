module

public import OAI.NumberTheory.Langlands.CFT.IndexCyclic
public import OAI.NumberTheory.Langlands.CFT.World.System.Bound
public import OAI.NumberTheory.Langlands.CFT.Brauer
public import OAI.NumberTheory.Langlands.RingHom.Continuous
public import OAI.NumberTheory.Langlands.RingHom.RingNorm
import OAI.NumberTheory.Langlands.RingHom.ExplicitNorm
import OAI.NumberTheory.Langlands.CFT.Hilbert90
import OAI.NumberTheory.Langlands.LocalFieldFinite
import OAI.NumberTheory.Langlands.ArchClosure
import OAI.NumberTheory.Langlands.AbsDegree

/-!
# Local fields and cohomological index bound
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.CFT

open Langlands

open Function

theorem unitNormPair {K L : Type} [Field K] [Field L]
    {f : K →+* L} (hf : f.IsGalois) (fin : f.Finite) [Fintype f.Gal] :
    NormPair (unitAct f) (Units.map f.toMonoidHom) f.normUnits where
  injective := Units.map_injective f.injective
  fixed := unitAct_map f
  descent x := (unit_invariants hf fin x).mpr
  norm := RingHom.normUnits_gal hf fin

namespace Local

open Analysis.Langlands

open GroupTheory.Langlands.Fredholm

structure FieldObj where
  F : Type
  [field : NontriviallyNormedField F]
  [localFld : LocalFld F]

attribute [instance] FieldObj.field FieldObj.localFld

variable {K L : Type}
  [NontriviallyNormedField K] [LocalFld K]
  [NontriviallyNormedField L] [LocalFld L]
  {f : K →+* L}

private theorem complete {M : Type} [Field M] (i : K →+* M) (hi : i.Finite) :
    ∃ (N : FieldObj) (e : M ≃+* N.F), Continuous (e.toRingHom.comp i) := by
  let := i.toAlgebra
  have : FiniteDimensional K M := hi
  let a : M →ₐ[K] AlgClosure K := IsAlgClosed.lift
  have : FiniteDimensional K a.fieldRange := a.toLinearMap.finiteDimensional_range
  refine ⟨⟨a.fieldRange⟩, a.equivFieldRange.toRingEquiv, ?_⟩
  change Continuous (a.equivFieldRange.toRingEquiv.toRingHom.comp i)
  rw [show a.equivFieldRange.toRingEquiv.toRingHom.comp i = algebraMap K a.fieldRange from
    RingHom.ext (a.equivFieldRange.commutes)]
  exact (isometry_algebraMap _ _).continuous

private theorem over {M : Type} [NontriviallyNormedField M] [LocalFld M]
    {g : L →+* M} (hf : Continuous f) (hg : Continuous (g.comp f)) :
    Continuous g := by
  let := normedAlgebraOfIsometry f (f.isometry_of_continuous_local hf)
  let := normedAlgebraOfIsometry _ ((g.comp f).isometry_of_continuous_local hg)
  have := LocalFld.finiteDimensional K L
  let a : L →ₐ[K] M := { g with commutes' := fun _ => rfl }
  exact (isometry_of_isAlgebraic a).continuous

def world : World where
  Obj := FieldObj
  F := FieldObj.F
  valid f := Continuous f
  valid_id _ := continuous_id
  valid_comp hg hf := hg.comp hf
  over hf hg := by exact over hf hg
  finite := RingHom.finite_of_continuous_local _
  complete i hi := by exact complete i hi

instance (K : world.Obj) : NontriviallyNormedField (world.F K) := FieldObj.field K
instance (K : world.Obj) : LocalFld (world.F K) := FieldObj.localFld K

abbrev obj (K : Type) [NontriviallyNormedField K] [LocalFld K] : world.Obj := ⟨K⟩

abbrev emb (cf : Continuous f) : World.Emb (obj K) (obj L) := ⟨f, cf⟩

def system : world.System where
  C K := (world.F K)ˣ
  map f := Units.map f.hom.toMonoidHom
  map_id _ := rfl
  map_comp _ _ _ := rfl
  injective f := Units.map_injective f.hom.injective
  descent f hf a ha := by exact (unit_invariants hf f.finite a).mpr ha

theorem act_eq (cf : Continuous f) :
    system.act (emb cf) = unitAct f := rfl

/-- Power index formula input. -/
def PowerLaw : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [LocalFld K],
    ∀ (p : ℕ), p.Prime → powQ p Kˣ = p / (modulus K p : ℝ)

theorem power_ne (hpw : PowerLaw) (K : Type) [NontriviallyNormedField K] [LocalFld K]
    {p : ℕ} (hp : p.Prime) : powQ p Kˣ ≠ 0 := by
  rw [hpw K p hp]
  exact div_ne_zero (Nat.cast_ne_zero.mpr hp.ne_zero)
    (NNReal.coe_ne_zero.mpr ((map_ne_zero _).mpr (Nat.cast_ne_zero.mpr hp.ne_zero)))

theorem modulus_map (cf : Continuous f) (x : K) :
    modulus L (f x) = modulus K x ^ f.degree := by
  let := normedAlgebraOfIsometry f (f.isometry_of_continuous_local cf)
  exact modulus_algebraMap K L x

theorem prime_index (hpw : PowerLaw) (cf : Continuous f)
    (hf : f.IsGalois) (hp : f.degree.Prime) :
    f.normUnits.range.index = f.degree := by
  have fin := f.finite_of_continuous_local cf
  have := fin.gal
  let := Fintype.ofFinite f.Gal
  refine ((unitNormPair hf fin).prime_index hp (hf.card_gal fin)
    (power_ne hpw K hp) ?_ (.inl (hilbert90 fin))).2
  rw [hpw K _ hp, hpw L _ hp, ← map_natCast f, modulus_map cf, NNReal.coe_pow, div_pow,
    div_mul_eq_mul_div, ← pow_succ', Nat.sub_add_cancel hp.one_lt.le]

private theorem prime_bound (hpw : PowerLaw) (cf : Continuous f)
    (hf : f.IsGalois) (hp : f.degree.Prime) : BoundedH (unitAct f) := by
  have fin := f.finite_of_continuous_local cf
  have hc := hf.card_gal fin
  have := fin.gal
  let := Fintype.ofFinite f.Gal
  have : Fact f.degree.Prime := ⟨hp⟩
  have := isCyclic_of_prime_card hc
  exact ⟨hilbert90 fin, by rw [(unitNormPair hf fin).card, prime_index hpw cf hf hp, hc]⟩

theorem bound (hpw : PowerLaw) : system.Bound :=
  system.bound_of_prime (fun {_ _} f => prime_bound hpw f.valid)

theorem br_bound (hb : system.Bound) (cf : Continuous f) (hf : f.IsGalois) :
    Nat.card (Br f) ∣ Nat.card f.Gal :=
  (hb (emb cf) hf).dvd

end Local
end OAI.NumberTheory.Langlands.CFT
