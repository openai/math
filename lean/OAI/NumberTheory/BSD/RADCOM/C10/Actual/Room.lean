module
public import OAI.NumberTheory.BSD.RADCOM.C03.Core
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.NeutralTensor
public import OAI.NumberTheory.BSD.RADCOM.C08.Core.ActionDefs
public import OAI.NumberTheory.BSD.RADCOM.C09.Matrix.SpreadVol
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Kit
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Extras
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Rectangle
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open C09 Sheet

structure Room (W : Coh) [W.Core] (G : QGroup) (a : ℕ) where
  Φ : CoreAction W G
  sky : Sky G a
  pos : 0 < a
  extra : ℕ ↪ ℝ
  fees : Fees
  toll : NW → Pulse → ℝ
  plug : NW → Hue → Plug → W.N.Ob
  retag : NW → Hue → Hue → Plug → W.N.Arr
  exit : NW → Hue → Plug → Plug → W.N.Arr
  atom {I : Type} [Fintype I] : NW → (I ↪ ℕ) → Atom I → W.N.Cut
  passive : NW → ℕ → ℕ → ℝ → ℝ → Packet → W.N.Cut
  query {I : Type} [Fintype I] : NW → (I ↪ ℕ) → Atom I → (I → Pulse) → W.G.Cut

namespace Room
variable {W : Coh} [W.Core] {G : QGroup} {a : ℕ}
variable (r : Room W G a)

/-- Total fees for queries. -/
def due {I : Type} [Fintype I] (x : NW) (p : I → Pulse) : ℝ :=
  ∑ i, r.toll x (p i)

/-- Kit in neutral sheet at one index. -/
@[instance_reducible] def kit (x : NW) : Kit where
  toFees := r.fees
  a := a
  pos := r.pos
  N := W.N
  rk_mul := Ob.rk_mul
  rk_one := Ob.rk_one
  extra := r.extra
  plug := r.plug x
  retag := r.retag x
  exit := r.exit x
  atom := r.atom x
  passive := r.passive x
  vol := r.sky.spreadVol

variable [UPTheory]

/-- Kit in UP neutral sheet. -/
@[instance_reducible] def limit : Kit where
  toFees := r.fees
  a := a
  pos := r.pos
  N := UP NW.ul (fun _ => W.N)
  rk_mul := Ob.rk_mul
  rk_one := Ob.rk_one
  extra := r.extra
  plug c p := UP.ob NW.ul (fun x => (r.kit x).plug c p)
  retag c d p := UP.arr NW.ul (fun x => (r.kit x).retag c d p)
  exit c p q := UP.arr NW.ul (fun x => (r.kit x).exit c p q)
  atom t A := UP.cut NW.ul (fun x => (r.kit x).atom t A)
  passive k l b b' p := UP.cut NW.ul (fun x => (r.kit x).passive k l b b' p)
  vol := r.sky.spreadVol

end Room
end OAI.NumberTheory.BSD.RADCOM.C10
