module

public import OAI.NumberTheory.BSD.C03.Transport.Defs
public import OAI.NumberTheory.BSD.C03.Strong.Defs
public import OAI.NumberTheory.BSD.C03.Slope.Conv
public import OAI.NumberTheory.BSD.C09.Mask.Silks
public import OAI.NumberTheory.BSD.C09.Mask.Pressure
public import OAI.NumberTheory.BSD.C09.Vol.Sound

set_option autoImplicit false

@[expose] public section

namespace OAI.NumberTheory.BSD.C09.Mask

/-- Amplification with density parameter r. -/
noncomputable abbrev padded {A : AC} [A.Tensor] {G : PhaseGroup}
    (T : Kernel A G) (Q : A.Bundle) (r : ℝ) : Kernel A G where
  tape w := T.tape w ⊗ᵦ Q
  K w p := T.K w p ⊗ₛ ⊤
  rho := r

class Upgrade : Prop where
  upgrade :
    ∃ (I : Type) (u : Ultrafilter I), UFree u ∧
      ∀ {G : PhaseGroup} {A B C : AC} [A.Tensor] [B.Tensor] [C.Tensor]
        [A.Ambient] [B.Ambient] [C.Ambient]
        (P : AC.Transport u (fun _ => A) B) [P.IsLimit]
        (j : AC.Strong C B)
        (_surj : ∀ y, ∃ x, Nonempty (j.Link x y))
        (_lift : ∀ {x y} (r : j.Link x y) {v}, y.Clear v →
          ∃ z, r.fiber.cut z = v ∧ x.Clear z)
        (T : Kernel A G) (S : Kernel C G) [T.Sound] [S.Sound]
        (_cost : T.cost = S.cost)
        (_linked : ∀ w, ∃ y, ∃ (l : P.Link (fun _ => T.tape w) y)
          (r : j.Link (S.tape w) y), ∀ k,
          l.fiber.cut (fun _ => T.K w k) = r.fiber.cut (S.K w k)),
        ∃ Q : C.Bundle, Q.Neutral ∧ Q.rank = 1 ∧
          ∀ ρ : ℝ, (padded S Q ρ).cost = S.cost →
            Nonempty (Silks (padded S Q ρ)) ∧ ∃ m : Tickets (padded S Q ρ), m.Pressure

end OAI.NumberTheory.BSD.C09.Mask
