module
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.Defs

/-!
# Algebra and continuity of diagonals

Using just basic tape properties.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Filter Topology

namespace Kernel

variable {W : Coh} {G : QGroup}

/-- Algebraic API for diagonals between basic tapes. -/
structure DiagAlgebra (T S : Kernel W G) : Prop where
  diag_le (P : Profile G) :
    T.diag S P ≤ (W.η.ob (T.obj*S.obj)).full
  diag_zero :
    T.diag S 0 = (W.η.ob (T.obj*S.obj)).full
  swap (P : Profile G) :
    ((W.η.ob T.obj).swap (W.η.ob S.obj)).map (T.diag S P) = S.diag T P.rev
  tendsto {p : ℕ → Profile G} {P : Profile G} (hp : ∀ n, (p n).Lsc)
      (hm : Monotone p) (hl : ∀ z, Tendsto (fun n => p n z) atTop (𝓝 (P z))) :
    Tendsto (fun n => T.diag S (p n)) atTop (𝓝 (T.diag S P))
  map_left {T' : Kernel W G} (hT' : T'.Basic) {f : W.G.Arr}
      (hf : f :ₒ W.η.ob T.obj ⟶ W.η.ob T'.obj)
      (hk : ∀ P, f.map (T.ker P) ≤ T'.ker P) (P : Profile G) :
    (f * (W.η.ob S.obj).id).map (T.diag S P) ≤ T'.diag S P
  comap_left {T' : Kernel W G} (hT' : T'.Basic) {f : W.G.Arr}
      (hf : f :ₒ W.η.ob T.obj ⟶ W.η.ob T'.obj)
      (hk : ∀ P, f.comap (T'.ker P) = T.ker P) (P : Profile G) :
    (f * (W.η.ob S.obj).id).comap (T'.diag S P) = T.diag S P
  map_iso {T' S' : Kernel W G} (hT' : T'.Basic) (hS' : S'.Basic) {f g : W.G.Arr}
      (hf : f :ₒ W.η.ob T.obj ⟶ W.η.ob T'.obj) (hi : f.Iso)
      (hk : ∀ P, f.map (T.ker P) = T'.ker P)
      (hg : g :ₒ W.η.ob S.obj ⟶ W.η.ob S'.obj) (hj : g.Iso)
      (hl : ∀ P, g.map (S.ker P) = S'.ker P) (P : Profile G) :
    (f * g).map (T.diag S P) = T'.diag S' P
  amplify (A : W.C.Ob) (P : Profile G) :
    (T.amplify A).diag S P = (W.η.ob A).full * T.diag S P

end Kernel

namespace C08

class AlgebraTheory : Prop where
  diag_algebra {W : Coh} [W.Strict] [W.Metric] {G : QGroup}
    {T S : Kernel W G} : T.Basic → S.Basic → T.DiagAlgebra S

end C08

namespace Kernel.Basic

variable [C08.AlgebraTheory] {W : Coh} [W.Strict] [W.Metric] {G : QGroup}

theorem diag {T S : Kernel W G} (hT : T.Basic) (hS : S.Basic) : T.DiagAlgebra S :=
  C08.AlgebraTheory.diag_algebra hT hS

end Kernel.Basic
end OAI.NumberTheory.BSD.RADCOM
