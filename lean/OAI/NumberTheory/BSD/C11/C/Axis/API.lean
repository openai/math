module
public import OAI.NumberTheory.BSD.C11.C.Axis.Base
public import OAI.NumberTheory.BSD.C11.C.Gauge.Defs
public import OAI.NumberTheory.BSD.C11.C.Ratio
public import OAI.NumberTheory.BSD.Cat.Conj

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C11.Axis

open ShaFiniteness Stage AG AuxGeom Function Filter

section Reconstruction

variable {C : Stage} {W : C.Obj}

/-- One sequence of axis codes, in degrees at least B. -/
structure AxisCodes (k : C.Scalars Kalg) (B : ℕ)
    (c : ℕ → AddSubgroup (Tors → W)) : Prop where
  admissible {n} : B ≤ n → Admissible (c n)
  mds {n} : B ≤ n → MDS (c n) n
  mul {n} : B ≤ n → ∀ {d : ℕ} {s : Tors → Kalg}, s ∈ Γ (d • θ .id) →
    ∀ {f}, f ∈ c n → (fun r => k.map W (s r) (f r)) ∈ c (n + d)

/-- Horizontal and vertical codes; simultaneous grid filling. -/
structure Square (k : C.Scalars Kalg) (B : ℕ)
    (c d : Tors → ℕ → AddSubgroup (Tors → W)) : Prop where
  pos : 0 < B
  hor (s) : AxisCodes k B (c s)
  ver (r) : AxisCodes k B (d r)
  grid (I J : Finset Tors) : B ≤ I.card → B ≤ J.card →
    ∀ a : I → J → W, ∃ g : Tors → Tors → W,
      (∀ s, (fun r => g r s) ∈ c s I.card) ∧ (∀ r, g r ∈ d r J.card) ∧
      ∀ (i : I) (j : J), g i j = a i j

def Preserves (B : ℕ) (c : Tors → ℕ → AddSubgroup (Tors → W)) (e : W.End) : Prop :=
  ∀ s n, B ≤ n → ∀ f ∈ c s n, (fun r => e (f r)) ∈ c s n

structure Fits (G : Gauge W (Fin 2)) (B : ℕ)
    (c d : Tors → ℕ → AddSubgroup (Tors → W)) : Prop where
  hor (s n) : B ≤ n → G.pool ![0, s] ![1, 0] (n • θ .id) = c s n
  ver (r n) : B ≤ n → G.pool ![r, 0] ![0, 1] (n • θ .id) = d r n
  acts (e : W.End) : Preserves B c e → Preserves B d e → G.Acts e

end Reconstruction

/-- Axis reconstruction. -/
class Reconstruction : Prop where
  reconstruct {C : Stage} [C.Strict] {W : C.Obj} {k : C.Scalars Kalg} {B : ℕ}
    {c d : Tors → ℕ → AddSubgroup (Tors → W)} :
    Square k B c d → ∃ G : Gauge W (Fin 2), G.Good k ∧ Fits G B c d

/-- Recovered data: rational coordinate readings and step transports. -/
structure Recovered {C : Stage} {W : C.Obj} {ι : Type} [Fintype ι]
    (G : Gauge W ι) (t : ι → Tors) (w : ι → ℤ) (S : Subring W.End) : Prop where
  unit : G.F.RegularUnit (θ (Map.row w)) (zetaVal (Map.row w))
  ratio (prim : ∃ z, w ⬝ᵥ z = 1) (m : ℕ) {s} : (m • θ (Map.row w)).Section s →
    (G.gauge t).conj (G.F.ratio s (zetaVal (Map.row w) ^ m) (taut t).vb) ∈ S
  step (r : Tors) :
    ∃ (f : (taut t - θ (Map.row w)).vb ⟶ᵥ (taut t).vb)
      (g : (taut t - θ (Map.row w)).vb ⟶ᵥ (taut (walk t w r)).vb)
      (e : W ≅ₒ W),
      Bijective (G.F.hom f) ∧ Bijective (G.F.hom g) ∧ e.hom ∈ S ∧ e.symm.hom ∈ S ∧
      e.hom ∘ₒ (G.gauge t).hom ∘ₒ G.F.hom f = (G.gauge (walk t w r)).hom ∘ₒ G.F.hom g

/-- Recovery from systematic coefficients for high codes. -/
class Recovery : Prop where
  recover {C : Stage} [C.Strict] {W : C.Obj} {k : C.Scalars Kalg} {ι : Type} [Fintype ι]
    {G : Gauge W ι} {t : ι → Tors} {w : ι → ℤ} {S : Subring W.End} :
    G.Good k → (∀ a, k.map W a ∈ S) →
    (∀ᶠ n : ℕ in atTop, MDS (G.pool t w (n • θ .id)) n ∧
      CoeffsIn (G.pool t w (n • θ .id)) n S) →
    Recovered G t w S

end OAI.NumberTheory.BSD.C11.Axis
