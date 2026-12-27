module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic.Margins.Margins
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening.Formula
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Pendant.Pendant
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Margin.Simple
import OAI.NumberTheory.BirchSwinnertonDyer.QuinticComparator
import OAI.NumberTheory.BirchSwinnertonDyer.OpeningResult
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic.QuinticSymphony

/-!
# Margins theorem
-/

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic.Margins

open BSD BSD.P8 BSD.P8.Quintic Margin BSDSpec.Abelian
open Opening hiding field
open P6.Three89 (F1 R)

attribute [local instance] quad field Opening.field
public theorem statement : Statement := by
  refine ⟨field,actual,actual_performance,?_⟩
  refine with_coding
    (fun {_} {_} {κ} d {f} {_} t =>
      ∃ (Y : Points ℚ) (g : Hub Y κ) (D : Diagram d g),
        BSDSpec.P8.Law.NonCM F1.spec ∧ Obstructs d.A ∧
        Scene D R t ∧ g.A.rank = 4 ∧ Simple f d.A ∧ Simple f Y) ?_
  have h := four (Fiber.exact_size Opening.c).2 empty
  exact ⟨F'.spec,b',D,Pendant.nonCM,Pendant.obstructs,scene,h,
    simple_A,simple_twist h⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic.Margins
