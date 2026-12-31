module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Season
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Allowance
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Water

/-!
# Era day profit accounting

For P5 vert:prices variant.
Fixed era pair of terminals. To get Cargo, restrict the polynomial
estimates (`Mizzle`'s Green) and supply Flashes. To get those estimates
via `Mizzle`, prepare its Fresh hypothesis, in particular calibrate
bills and ignite (control near zero).
All conditional.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

open LatticeModifications Sweep MGL UpperHalfPlane Mizzle

set_option autoImplicit false


variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}

lemma Task.sold_iff {V} (τ : Task (Worth.Mask S)) :
    τ.Sold S V ↔ τ.a ∈ Set.Ioc 0 1 ∧ Thick V τ.mask := by
  unfold Sold Priced Thick Plump Worth.mass
  rw [and_assoc, inf_idem]

/-- Era day, with a complex fee on each side. -/
structure Manifest (l : S.Scope p) (X Y : Dial) where
  u : Parcel (Worth.Mask S) X Y
  x : l.Weight → X.C.Obj → ℂ
  y : l.Weight → Y.C.Obj → ℂ

namespace Manifest

variable {l : S.Scope p} {X Y : Dial} (d : Manifest l X Y)

def field (t : ℚ) : Pasture l X Y where
  parcel := d.u
  x := fun v w => d.x w v
  y := fun v w => d.y w v
  label := t
  d := 2*S.clock.totalDim

variable [HaveLocale]

open Peak ArithmeticGeometry.Langlands.Slot Lab in
/-- In particular: a score predicting bills for every positive aperture
(still only where motions exist; score's balance estimate is only required
through aperture one). -/
def MeasuredOn (V : Set (Offset S.n F)) : Prop :=
  ∀ (t : ℚ) (v : X.C.Obj), ∃ B ≥ 0,
    ∀ Ω : Worth.Mask S, Thick V Ω → ∀ wx wy, l.Mint wx → l.Mint wy →
    ∀ δ ≥ 0, l.Gap wx wy Ω δ →
    ∃ (K : Key) (inp : ℂ → Fare) (s : Score),
      K.OK ∧ K.D ≤ 2*S.clock.totalDim ∧ (∀ z : ℍ, inp z = (X.price z).fare v) ∧
      s.OK K inp (δ*B) ∧
      ((d.field t).bladeX v Ω wx).Fits s.X ∧
      ((d.field t).bladeY v Ω wy).Fits s.Y

def Ignited (V : Set (Offset S.n F)) : Prop :=
  ∀ (t : ℚ) (v) (w), l.Mint w →
    Kindled V (fun Ω => (d.field t).bladeX v Ω w) (d.x w v)

def Flashes (A : Set (AutoSpace S.n F)) (V : Set (Offset S.n F)) : Prop :=
  ∀ (π : ℂ →ₗ[ℝ] ℝ), ∀ τ, Task.Sold S V τ →
    ∀ w, l.Display A w →
    d.u.Flare S.summerGrid τ (π ∘ d.x w)

variable {A : Set (AutoSpace S.n F)} {V : Set (Offset S.n F)}

lemma fresh [WaterAPI]
    {cx cy} (hx : Allowance X l.bank cx d.x) (hy : Allowance Y l.bank cy d.y)
    (spin : ∃ r, X.Spins r)
    (water : ∀ t, Watered V d.u t)
    (cal : d.MeasuredOn V)
    (ign : d.Ignited V)
    (t : ℚ) :
    (d.field t).Fresh V :=
  { linearX := hx.extend
    moneyX := hx.continuous
    moneyY := hy.continuous
    spins := spin
    fits := cal t
    poolX := fun v w h => WaterAPI.Xpool (water t) v w (hx.charge h.bank)
    poolY := fun v w h => WaterAPI.Ypool (water t) v w (hy.charge h.bank)
    kindle := ign t }

omit [HaveLocale] in
private lemma spire_if {r : ℕ} {v} {f} (P : Prop)
    (nonempty : ∀ ⦃a b⦄, f a b → P)
    (h : P → Spire r v f) : Spire r v f := by
  by_cases b : P
  · exact h b
  exact ⟨Polynomial.C v, by simp, by simp, fun _ _ h => (b (nonempty h)).elim⟩

/-- At this point we need lights for Cargo; for its other components we can
restrict Green to sold tasks. A thick mask witness to obtain Green suffices,
since we'll use it only in the presence of such a mask. -/
lemma profit
    (green : ∀ Ω : Worth.Mask S, Thick V Ω → ∀ t, (d.field t).Green V)
    (light : d.Flashes A V)
    (π : ℂ →ₗ[ℝ] ℝ) :
    Cargo d.u (l.season A V) (fun w => π ∘ d.x w) (fun w => π ∘ d.y w) := by
  constructor
  · intro Ω t s w hw v
    apply spire_if (Thick V Ω)
    · rintro _ _ ⟨τ,⟨e,rfl,_⟩,_⟩
      exact (τ.sold_iff.mp e).2
    intro thick
    apply Spire.restrict ((green Ω thick t).X v Ω w thick hw s π)
    rintro _ _ ⟨τ,⟨e,rfl,rfl⟩,rfl,b,h,rfl⟩
    exact ⟨_,⟨(τ.sold_iff.mp e).1.1,b,h,rfl⟩, π.map_smul ..⟩
  · intro Ω t s w u _ _ avg v
    apply spire_if (Thick V Ω)
    · rintro _ _ ⟨τ,⟨e,rfl,_⟩,_⟩
      exact (τ.sold_iff.mp e).2
    intro thick
    apply Spire.restrict ((green Ω thick t).Y v Ω w u thick.2 avg s π)
    rintro _ _ ⟨τ,⟨e,rfl,rfl⟩,rfl,b,h,rfl⟩
    exact ⟨_,⟨(τ.sold_iff.mp e).1.1,b,h,rfl⟩, π.map_smul ..⟩
  · intro τ h w _
    exact light π τ h w

end Manifest

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
