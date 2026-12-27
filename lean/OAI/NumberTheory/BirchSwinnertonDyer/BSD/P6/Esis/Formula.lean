module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Flash.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Echo.Meter

/-!
## Echo formula
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis

open CategoryTheory Plate
open scoped Common.Analytic

variable {D t : ℕ} [NeZero D]
variable {X : QP ℚ} {b : Book D t (X.scene here)} {l : Lantern X}

open ProdCat Polar Echo

private lemma listen_echo {C : Dia (QP ℚ)} {X : QP ℚ} {k}
    (f : C.Hom (.of X) k) (x) (y : (tones X).H) (m n : ℂ)
    (h : m • (x - hush.ev C x) = n • f.ev music y) :
    m • (meter C x - (C.pt here).extB (starRingEnd ℂ) (meter C x)) =
      n • (f.pt here).B ℂ ((hall X).per y) := by
  have e := congrArg (meter C) h
  rw [meter_linear C m, meter_linear C n, map_sub, meter_bar,
    meter_natural] at e
  exact e

/-- The imaginary part of the cone class in Betti is given by
the period of the pair, up to minus the square of the mass. -/
lemma Flash.echo (h : Flash b l)
    {Ad : Submodule ℚ (hall X).Form} (r q : Rime b Ad)
    (rs : ∀ x, (hall X).Good r.α x)
    (rc : (hall X).d r.α = 0)
    (rd : (hall X).Deg ((t:ℤ)+1) r.α)
    (qs : ∀ x, (hall X).Good q.α x)
    (qc : (hall X).d q.α = 0)
    (qd : (hall X).Deg ((t:ℤ)+1) q.α)
    (a : l.slant.cone.eval music) (ha : (l.slant.cone.eval music).Cycle a)
    (hz : (l.slant.toFiber music a).1.val =
      ear (fst X X) r.α * ear (snd X X) q.α)
    (ht : (l.slant.toFiber music a).2 = 0) :
    ∃ (c : tones X) (hc : (tones X).Cycle c),
      (tones X).Deg (2*((t:ℤ)+1)-1) c ∧ c.val = pair r q ∧
      let x := meter l.slant.cone ((l.slant.cone.eval music).cl a ha)
      (2*Complex.I)⁻¹ • (x - (l.slant.cone.pt here).extB (starRingEnd ℂ) x) =
        (-(l.mass:ℂ)^2) • (l.slant.π.pt here).B ℂ ((hall X).per ((tones X).cl c hc)) := by
  obtain ⟨c,hc,dc,ec,main⟩ := h.echo_smooth r q rs rc rd qs qc qd a ha hz ht
  exact ⟨c,hc,dc,ec,listen_echo l.slant.π _ _ _ _ main⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis
