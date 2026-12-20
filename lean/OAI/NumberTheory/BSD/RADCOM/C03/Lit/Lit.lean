module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Reading
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.MapDefs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh

open Sheet Budget

structure Twist (W : Coh) (g : Ground) where
  line : Bill → W.C.Ob
  isLine {d} : d.Over g → W.Line (line d)
  line_zero : line 0 = 1
  line_add {d e} : d.Over g → e.Over g → line (d + e) = line d * line e
  monotone {d e} : d.Over g → e.Over g → d ≤ e → W.Below (line d) (line e)
  d_line {d} : d.Over g → W.d (line d) = d.deg
  cover {d e} : d.Over g → e.Over g → d ⊔ e = 0 →
    (W.incl (line d) 1).im ⊔ (W.incl (line e) 1).im = (1 : W.C.Ob).full

attribute [simp] Twist.line_zero

structure Lit (W : Coh) (g : Ground) extends
    W.Reading (Mold.Good g) (fun A => A.Global g), W.Twist g where
  integral {X Y : Mold} {A : X.Mat Y} {d : Bill} :
    A.Good g → d.Over g → Pays d (entries A) →
    W.Integral (obj X) (line d * obj Y) (map A)

namespace Map
variable {W V : Coh} [W.Strict] [V.Strict] {g : Ground}

/-- Strict compatibility of literal coordinates. -/
structure PreservesLit (F : W.Map V) (L : W.Lit g) (M : V.Lit g) : Prop where
  ultra : L.ultra = M.ultra
  obj {X} : X.Good g → F.c.ob (L.obj X) = M.obj X
  map {X Y : Mold} {A : X.Mat Y} :
    A.Global g → F.g.arr (L.map A) = M.map A
  line {d : Bill} : d.Over g → F.c.ob (L.line d) = M.line d

end Map
end OAI.NumberTheory.BSD.RADCOM.Coh
