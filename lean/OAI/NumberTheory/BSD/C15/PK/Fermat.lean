module

public import OAI.NumberTheory.BSD.C14.Milestone
public import OAI.NumberTheory.BSD.C15.Pencil.AlignDefs

public section
namespace OAI.NumberTheory.BSD

open ShaFiniteness Stage Obj Lit Mixed AC C15.PK
open HeckeWeil.AR
open scoped HeckeWeil.AR.DualLen

class C15.PK.FermatAPI : Prop where
  primeField [BarePlace.EvalGap] {X S} {F : Bank X S} {i c n ρ q T U}
    (hc : C14.Test F i c n ρ q T U)
    (hn : 0 < n) (ht : 0 < (ρ : ℝ)*logp q) (hρ : ρ < 0.0001)
    (hq : X.E.Good q) (hT : T ≠ ⊥) (hU : U ≠ ⊥)
    {s : Shape} {j J} (hs : s.Valid) (hj : j ∈ s.z)
    (a₁ : ((slot X i 1).line c n).Apart s)
    (a₂ : ((slot X i 2).line c (q.val*n : ℕ)).Apart s)
    (h₁ : F.Aligned ((slot X i 1).line c n) s
      (slot X i 1).z j T J (1e-5*n))
    (h₂ : F.Aligned ((slot X i 2).line c (q.val*n : ℕ)) s
      (slot X i 2).z j U J (1e-5*((q.val*n : ℕ) : ℚ)))
    (k : Weier) :
    let P := (S.place q).point _ ht
    ∃ V ≤ P.dspec _ J, 0.98 * len J ≤ len V ∧
      (F.test P (some q) s V).Kill (k.weight j + q.val • k.weight j)
        (fermat q.val (k.pencil X.E j)) (0.05*n)

namespace C14.Test
export BSD.C15.PK.FermatAPI (primeField)
end C14.Test

end OAI.NumberTheory.BSD
