module
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.NetDefs
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.CapAt
public import OAI.NumberTheory.BSD.RADCOM.C08.Core.Tape
public import OAI.NumberTheory.BSD.RADCOM.C03.Core

public section
namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil.AR Filter Topology
open scoped Profile

universe u

namespace KNet

variable {W : Coh} {G : QGroup} {ι : Type*}

/-- Basic data with kernel theorem inputs on each tape. -/
structure Input (N : KNet W G ι) (R : Rotor W G) : Prop extends N.Basic where
  input (i) : (N.tape i).Input R

end KNet

namespace Kernel

variable {W : Coh} {G : QGroup}

/-- Comparison rules with normalized tape as center. -/
structure StarSpec (T : Kernel W G) (R : Rotor W G) : Prop where
  late {L : Profile G} (hL : L.Lsc) (hr : W.Reg T.obj (T.ker L))
      {ι : Type u} [Finite ι] {N : KNet W G ι}
      (hN : N.Input R) {P : ι → Profile G} (hP : ∀ i, (P i).Lsc) :
    Tendsto
      (fun n : ℝ => W.capAt (Z.tau n : Z G).R N.obj (N.kernel P (Z.tau n))
        (len (T.ker L)))
      atTop (𝓝 (len (N.diag T (T.ker L) P)))
  clear {ι : Type u} [Finite ι] {N : KNet W G ι}
      (hN : N.Input R) (hc : N.Clear)
      {P : ι → Profile G} (hP : ∀ i, (P i).Lsc) (z : Z G) :
    W.capAt z.R N.obj (N.kernel P z) T.width =
      len (N.diag T (W.η.ob T.obj).full P)
  /-- Uniform comparison, unmasked, neutral. -/
  uniform {ι : Type u} [Finite ι] {P Q : ι → Profile G}
      (hP : ∀ i, (P i).Lsc) (hQ : ∀ i, (Q i).Lsc)
      (hpq : ∀ i, Q i ≪ₚ P i)
      {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ {N : KNet W G ι}, N.Input R → W.Neutral N.obj →
        (∀ i, W.Neutral (N.side i)) → ∀ z : Z G,
        let E := ε * len N.mask - A * (W.deg N.obj N.mask / z.R)
        W.capAt z.R N.obj (N.kernel P z) T.width ≤
          len (N.diag T (W.η.ob T.obj).full Q) + E ∧
        len (N.diag T (W.η.ob T.obj).full P) ≤
          W.capAt z.R N.obj (N.kernel Q z) T.width + E

end Kernel

namespace C08

class StarTheory : Prop where
  spec {W : Coh} [W.Core] [W.Scaled] {G : QGroup}
    {R : Rotor W G} [R.Law] [R.HasTapes]
    {T : Kernel W G} : T.Normal R → Kernel.StarSpec.{u} T R

end C08

namespace Kernel.Normal

theorem star_spec [C08.StarTheory.{u}]
    {W : Coh} [W.Core] [W.Scaled] {G : QGroup}
    {R : Rotor W G} [R.Law] [R.HasTapes]
    {T : Kernel W G} (hT : T.Normal R) :
    Kernel.StarSpec.{u} T R :=
  C08.StarTheory.spec hT

end Kernel.Normal
end OAI.NumberTheory.BSD.RADCOM
