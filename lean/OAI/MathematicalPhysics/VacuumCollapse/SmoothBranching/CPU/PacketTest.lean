module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.SoftDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.GeoTrail

/-!
# Tests by spacetime packets for the wave inverse

Shared primitives, Ch5–7. Pairings are sesquilinear for coordinate volume,
with the first packet conjugated. Box amplitudes pay `0` at the box scale.
The phase is linear with covector the beam frequency *after a quadratic
coordinate change*. Usually that change is chosen to kill Christoffel symbols
(at the center) for the reference wave metric. The widths are typically the
one-third width of Ch7 or a tiny positive exponent at low frequencies.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra
open scoped ContDiff

/-- Array of connection coefficients frozen at a packet center. -/
abbrev Bend := Fin 4 → Fin 4 → V 4

/-- The centered coordinate map for a packet with that bend.
Indices `γ k i j`: output, then inputs. -/
def Bend.coord (γ : Bend) (z : V 4) : V 4 :=
  fun k => z k + (∑ i, ∑ j, γ k i j * z i * z j) / 2

def boxPhase (γ : Bend) (b : Beam) (y : V 4) : ℝ :=
  b.k ⬝ᵥ γ.coord (y - b.x)

/-- Smooth amplitude supported within the box, typed at cost 0. -/
structure BoxAmp [Scale] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ : Hy ℝ) (x : Hy (V 4)) (a : Hy (V 4 → E)) : Prop where
  smooth : Ev (ContDiff ℝ ∞ a)
  small (y : Hy (V 4)) : Typed σ 0 a y
  supp (y : Hy (V 4)) : Ev (a y ≠ 0) → Mic σ x y

/-- Quadratically modulated packet. -/
def Bent [Scale] (γ : Hy Bend) (σ : Hy ℝ) (b : Hy Beam) (f : Hy CFld) : Prop :=
  ∃ a : Hy CFld, BoxAmp σ b.x a ∧
    Ev (∀ y, f y = Micro.cis (boxPhase γ b y) • a y)

/-- A test packet with bounded bend. -/
def BoxTest [Scale] (σ : Hy ℝ) (b : Hy Beam) (f : Hy CFld) : Prop :=
  ∃ γ : Hy Bend, Lim ‖γ‖ ∧ Bent γ σ b f

open MeasureTheory

/-- Spacetime sesquilinear pairing. Linearly extended like Fourier
tests, to simplify arguments with finite sums and linear operators.
Use `pair_eq` for the integral on integrable inputs. -/
def pair (X : CFld) : CFld →ₗ[ℂ] ℂ where
  toFun Y := Micro.hintegral volume (fun p => star (X p) ⬝ᵥ Y p)
  map_add' Y Z := by
    rw [← map_add]
    congr 1
    exact funext fun p => dotProduct_add _ (Y p) (Z p)
  map_smul' c Y := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    exact funext fun p => dotProduct_smul c _ (Y p)

theorem pair_def (X Y : CFld) :
    pair X Y = Micro.hintegral volume (fun p => star (X p) ⬝ᵥ Y p) :=
  rfl

attribute [irreducible] pair

theorem pair_eq {X Y : CFld} (h : Integrable fun p => star (X p) ⬝ᵥ Y p) :
    pair X Y = ∫ p, star (X p) ⬝ᵥ Y p := by
  rw [pair_def, Micro.hintegral_eq _ h]

theorem star_pair (X Y : CFld) : star (pair X Y) = pair Y X := by
  rw [pair_def, pair_def, ← Micro.hintegral_star]
  congr 1
  funext p
  simp only [Pi.star_apply, dotProduct, star_sum, star_mul, star_star]

theorem pair_star (X Y : CFld) : pair (star X) (star Y) = star (pair X Y) := by
  rw [star_pair, pair_def, pair_def]
  congr 1
  funext p
  rw [Pi.star_apply, Pi.star_apply, star_star, dotProduct_comm]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
