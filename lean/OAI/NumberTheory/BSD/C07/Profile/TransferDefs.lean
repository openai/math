module

public import OAI.NumberTheory.BSD.C07.Persistence.Map
public import OAI.NumberTheory.BSD.C08.Induce.Stable

/-!
# Transfer of masks

Persistence interface for extension and renewal.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Masks

variable {A A' : AC} [A.Tensor] [A'.Tensor] {pr : Set Nat.Primes}
  {V : PlaceEnv A pr} {V' : PlaceEnv A' pr}
  {F : V.Map V'} {x : RDiag A pr} {x' : RDiag A' pr} {G : PhaseGroup}
  (M : Masks x G) (l : F.RLink x x')

/-- Transfer mask data along slot links of restriction families. -/
def transfer : Masks x' G where
  law := M.law
  label B w := (M.label B w).push (l.slot B w).fiber.cut

/-- Slot degree assumption for transfer of goodness:
`c` is scale factor; slot degrees scale; on stable cuts no loss. -/
structure Gain (c : ℝ) : Prop where
  mass (B : Box) (w : ℝ) : (x'.slot B w).mass = c * (x.slot B w).mass
  stable {B : Box} {L : ∀ w, (x.slot B w).Cut} (h : M.Stable B L) (w : ℝ) :
    (x'.slot B w).Good ((l.slot B w).fiber.cut (L w)) ∧
      c * (x.slot B w).price (L w) ≤
        (x'.slot B w).price ((l.slot B w).fiber.cut (L w))

end OAI.NumberTheory.BSD.Masks
