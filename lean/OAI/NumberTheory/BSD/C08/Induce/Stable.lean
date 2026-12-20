module

public import OAI.NumberTheory.BSD.C07.Profile.Masks

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage OAI.NumberTheory.HeckeWeil.AR MeasureTheory

namespace OAI.NumberTheory.BSD
open AC

variable {A : AC} {pr : Set Nat.Primes} {x : RDiag A pr} {G : PhaseGroup}

namespace Masks
variable (M : Masks x G)

structure Stable (B : Box) (L : ∀ w, (x.slot B w).Cut) : Prop where
  good (w : ℝ) : (x.slot B w).Good (L w)
  preserves (w : ℝ) : (M.label B w).Preserves (L w)
  rad (p : pr) {a b : ℝ} (h : a ≤ b) :
    (x.srad B p h).fiber.map (L a) = L b

/-- Frequency moment of the mask measure on a cut. -/
def moment (B : Box) (w : ℝ) (X : (x.slot B w).Cut) : ℝ :=
  ∫ z, z.freq ∂((M.label B w).massOn X)

structure StableLaw : Prop where
  stable_top (B : Box) : M.Stable B (fun _ => ⊤)
  stable_slotKer {B : Box} {P : Profile G} (h : M.SlotGood B P) :
    M.Stable B (fun w => M.slotKer B w P)
  len_eq {B : Box} {L : ∀ w, (x.slot B w).Cut} (h : M.Stable B L) (w v : ℝ) :
    len (L w) = len (L v)
  affine {B : Box} {L : ∀ w, (x.slot B w).Cut} (h : M.Stable B L) (w v : ℝ) :
    (x.slot B v).price (L v) =
      (x.slot B w).price (L w) + (v - w) * M.moment B w (L w)
  moment_eq {B : Box} {L : ∀ w, (x.slot B w).Cut} (h : M.Stable B L) (w v : ℝ) :
    M.moment B w (L w) = M.moment B v (L v)
  moment_sub {B : Box} {w : ℝ} {U V : (x.slot B w).Cut}
    (hU : (M.label B w).Preserves U) (hV : (M.label B w).Preserves V)
    (μ : Measure (Z G)) [IsFiniteMeasure μ]
    (hm : ∀ F : Set (Z G), MeasurableSet F →
      μ.real F = len (V ⊓ M.part B w F) - len (U ⊓ M.part B w F)) :
    M.moment B w V - M.moment B w U = ∫ z, z.freq ∂μ

end Masks

class StableAPI : Prop where
  law {A : AC} [A.Tensor] [A.TorsionComplete]
    {pr : Set Nat.Primes} {x : RDiag A pr} {G : PhaseGroup}
    {M : Masks x G} {V : PlaceEnv A pr} : M.Base V → M.StableLaw

theorem Masks.Base.stableLaw [StableAPI] [A.Tensor] [A.TorsionComplete]
    {M : Masks x G} {V : PlaceEnv A pr} (h : M.Base V) :
    M.StableLaw := StableAPI.law h

end OAI.NumberTheory.BSD
