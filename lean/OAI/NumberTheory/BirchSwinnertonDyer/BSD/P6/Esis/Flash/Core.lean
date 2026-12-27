module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Echo.Music
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Bridge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.EvalFiber
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Ev
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Echo.Glass

/-!
## Echo: smooth identity
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis

open CategoryTheory Plate
open scoped Common.Analytic

variable {D t : ℕ} [NeZero D]
variable {X : QP ℚ} {b : Book D t (X.scene here)} {l : Lantern X}

open ProdCat Polar Echo

/-- The imaginary part of the smooth cone class is given by the pair,
up to minus the square of the mass. -/
lemma Flash.echo_smooth (h : Flash b l)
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
      (2*Complex.I)⁻¹ • ((l.slant.cone.eval music).cl a ha -
        hush.ev l.slant.cone ((l.slant.cone.eval music).cl a ha)) =
        (-(l.mass:ℂ)^2) • l.slant.π.ev music ((tones X).cl c hc) := by
  exact echo_impl h r q rs rc rd qs qc qd a ha hz ht

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis
