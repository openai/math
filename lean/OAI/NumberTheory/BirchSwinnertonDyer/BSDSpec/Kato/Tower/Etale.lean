module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato.Tower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato.Shelf

/-!
# Cyclotomic étale cohomology with its cocycle readout
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato

open Nat (Primes)
open scoped Matrix

variable {p : Primes} {ι : Type} [Fintype ι]

namespace Tower

variable (W : Tower p) (s : Shelf p) (σ : Γ → Matrix ι ι W.Ω)

/-- Action at a finite layer, for direct image. -/
def atLevel (n : ℕ) (g : Γ) : (ι → Layer p n) →+ (ι → Layer p n) :=
  ((σ g).map (W.π n)).mulVecLin.toAddMonoidHom

def lower (n : ℕ) : (ι → Layer p (n+1)) →+ (ι → Layer p n) where
  toFun v j := W.step (Nat.le_succ n) (v j)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_zero' := funext fun _ => map_zero _

def scale (n : ℕ) (r : W.Ω) : (ι → Layer p n) →+ (ι → Layer p n) where
  toFun v := W.π n r • v
  map_add' _ _ := smul_add _ _ _
  map_zero' := smul_zero _

def Compatible (i : ℕ) (v : ∀ n, s.H (W.atLevel σ n) i) : Prop :=
  ∀ n, ∃ proof, s.map i (W.lower n) proof (v (n+1)) = v n

/-- Identifies a module with the inverse limit. -/
def IsLimit (i : ℕ) {H : Type} [AddCommGroup H] [Module W.Ω H]
    (proj : ∀ n, H →+ s.H (W.atLevel σ n) i) : Prop :=
  (∀ x, W.Compatible s σ i (fun n => proj n x)) ∧
  (∀ v, W.Compatible s σ i v → ∃! x, ∀ n, proj n x = v n) ∧
  ∀ (n : ℕ) (r : W.Ω) (x : H), ∃ proof,
    s.map i (W.scale n r) proof (proj n x) = proj n (r • x)

def Cycle (P : Places) (z : Γ → ι → W.Ω) : Prop :=
  IsCrossed (fun g x => σ g *ᵥ x) z ∧
    ∀ q, q ≠ p → ∃ x, ∀ g, Inertia q g →
      z (P.loc q g) = σ (P.loc q g) *ᵥ x - x

def Principal (z : Γ → ι → W.Ω) : Prop :=
  ∃ x, ∀ g, z g = σ g *ᵥ x - x

/-- H¹ including cocycle presentation. -/
structure One (P : Places) extends Presentation W.Ω (W.Cycle σ P) (W.Principal σ) where
  proj (n : ℕ) : H →+ s.H (W.atLevel σ n) 1
  limit : W.IsLimit s σ 1 proj
  records (z : Z) (n) : s.Records (W.atLevel σ n) (fun g j => W.π n (z.val g j))
    (proj n (classOf z))

/-- H². -/
structure Two where
  H : Type
  [add : AddCommGroup H]
  [mod : Module W.Ω H]
  proj (n : ℕ) : H →+ s.H (W.atLevel σ n) 2
  limit : W.IsLimit s σ 2 proj

attribute [instance] Two.add Two.mod

variable [DecidableEq ι]

def induced (κ : Γ → ℤ_[p]ˣ) (ρ : Γ →* Matrix ι ι ℤ_[p]) :
    Γ → Matrix ι ι W.Ω :=
  Twist ρ (fun g => (W.ψ (κ g)).val)

def inclusion (A : Matrix ι ι ℤ_[p]) (n : ℕ) :
    (ι → Layer p n) →+ (ι → Layer p n) :=
  (A.map (algebraMap ℤ_[p] (Layer p n))).mulVecLin.toAddMonoidHom

/-- Length assertion on all lattices, given the classes with common denominator b. -/
def Lengths (κ : Γ → ℤ_[p]ˣ) (ρ : Γ →* Matrix ι ι ℤ_[p]) (P : Places)
    (h : W.One s (W.induced κ ρ) P)
    (b : ℤ_[p]) (z : (ι → ℤ_[p]) → h.H) : Prop :=
  ∀ (ρ' : Γ →* Matrix ι ι ℤ_[p]) (A : Matrix ι ι ℤ_[p]),
    A.det ≠ 0 → (∀ g, A * ρ' g = ρ g * A) →
    ∃ (h' : W.One s (W.induced κ ρ') P) (k' : W.Two s (W.induced κ ρ'))
      (f : h'.H →ₗ[W.Ω] h.H),
      (∀ x n, ∃ proof, s.map 1 (inclusion A n) proof (h'.proj n x) = h.proj n (f x)) ∧
        Located f (algebraMap ℤ_[p] _ b) (fun v => z (A *ᵥ v)) k'.H

end Tower
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato
