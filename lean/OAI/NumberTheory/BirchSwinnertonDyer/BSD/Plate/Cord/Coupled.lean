module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Geo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.RealizeBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Honest
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Sum

/-!
# Coupling Rzn to Cords

This lets two constructions use the same underlying rational spaces,
mixed Hodge, de Rham and dyadic realization. Cords additionally
track all actors, including Galois realizations at other primes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord
open scoped TensorProduct
open ExtQ Function

abbrev gal₂ (X : Cord meshQ) := X.gal ⟨2,Nat.prime_two⟩

/-- Agreement of an honest Cord with an Rzn on the common data,
at *all* Galois elements. -/
structure Coupled (X : Cord meshQ) (r : Rzn X.space) : Prop where
  honest : X.Honest
  H : r.H = X.hodge
  ρ (g) : r.ρ g = X.gal₂ g
  dr (σ x) : X.fly (v := ()) (.dr σ) (changeV σ.ring x) = r.form.act σ x

namespace Coupled
variable {X Y : Cord meshQ} {r : Rzn X.space} {s : Rzn Y.space}

theorem mh (hx : X.Coupled r) : X.MH () r.H := hx.H ▸ hx.honest.mh

theorem flight (hx : X.Coupled r) (g) :
    X.Flight () () ⟨2,Nat.prime_two⟩ g (r.ρ g) := by
  rw [hx.ρ]
  exact hx.honest.flight _ _

theorem acts (hx : X.Coupled r) : r.Acts ⊤ := by
  intro g h _ _
  rw [hx.ρ,hx.ρ,hx.ρ]
  exact hx.honest.mul _ _ _

theorem real (hx : X.Coupled r) : r.IsRealOp X.real where
  gal := by rw [hx.ρ]; exact hx.honest.real.gal ⟨2,Nat.prime_two⟩
  filtration := by unfold Rzn.F; rw [hx.H]; exact hx.honest.real.filtration

theorem realGood (hx : X.Coupled r) : r.RealGood := ⟨_,hx.real⟩

theorem of_injective (hy : Y.Coupled s) {f} (hf : X.HomQ Y f)
    (hf' : r.Hom s f ⊤) (hi : Injective f) :
    X.Coupled r := by
  have hx := hy.honest.of_injective hf hi
  refine ⟨hx, (hf.mh_inj hy.mh r.good hf'.mh hi).eq.symm, fun g => ?_, ?_⟩
  · refine LinearMap.ext fun x => (BC.injective_bc ℚ_[2]).mpr hi ?_
    rw [Filter.eventually_top.mp hf'.gal g, hy.ρ]
    exact (hf.gal hx hy.honest ⟨2,Nat.prime_two⟩ g x).symm
  · intro σ x
    apply (BC.injective_bc ℂ).mpr hi
    rw [hf'.act, ← hy.dr, changeV_baseChange]
    exact hf.comm _ _

theorem of_surjective (hx : X.Coupled r) {f} (hf : X.HomQ Y f)
    (hf' : r.Hom s f ⊤) (hs : Surjective f) :
    Y.Coupled s := by
  have hy := hx.honest.of_surjective hf hs
  refine ⟨hy, (hf.mh_surj hx.mh s.good hf'.mh hs).eq.symm, fun g => ?_, ?_⟩
  · refine LinearMap.ext fun y => ?_
    obtain ⟨x,rfl⟩ := (BC.surjective_bc ℚ_[2]).mpr hs y
    rw [← Filter.eventually_top.mp hf'.gal g, hx.ρ]
    exact hf.gal hx.honest hy ⟨2,Nat.prime_two⟩ g x
  · intro σ y
    obtain ⟨x,rfl⟩ := (BC.surjective_bc ℂ).mpr hs y
    rw [changeV_baseChange, ← hf'.act, ← hx.dr]
    exact (hf.comm _ _).symm

theorem hom (hx : X.Coupled r) (hy : Y.Coupled s)
    {f} (hf : X.HomQ Y f) : r.Hom s f ⊤ where
  d := (r.form.maps_iff s.form _).mpr fun σ x => by
    rw [← hx.dr, ← hy.dr, changeV_baseChange]
    exact hf.comm _ _
  mh := hf.filtered hx.mh hy.mh
  gal := Filter.Eventually.of_forall fun g x => by
    rw [hx.ρ, hy.ρ]
    exact hf.gal hx.honest hy.honest ⟨2,Nat.prime_two⟩ g x

theorem stable (hx : X.Coupled r) {p} (hp : X.StableQ p) : r.Stable p ⊤ where
  d := r.form.defined_iff.mpr fun σ x h => by
    rw [← hx.dr]
    refine (hp.mem (v := ()) (.dr σ) _).mpr ?_
    simpa only [changeS_baseChange] using (changeV_mem σ.ring _ x).mpr h
  mh := hp.mh hx.mh
  gal := Filter.Eventually.of_forall fun g x => (hp.flight (hx.flight g) x).mpr

end Coupled
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord
