module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.DegDefs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil.AR

@[ext] structure Pens (ι : Type*) (L : Type*) where
  w : ι → ℝ
  tgt : ι → L

namespace Pens

variable {ι κ L M : Type*}

def empty : Pens Empty L := ⟨Empty.elim, Empty.elim⟩

def single (w : ℝ) (x : L) : Pens Unit L := ⟨fun _ ↦ w, fun _ ↦ x⟩

variable (p : Pens ι L)

def Nonneg : Prop := ∀ i, 0 ≤ p.w i

def map (f : L → M) : Pens ι M := ⟨p.w, f ∘ p.tgt⟩

def scale (c : ℝ) : Pens ι L := ⟨fun i ↦ c * p.w i, p.tgt⟩

def reindex (f : κ → ι) : Pens κ L := ⟨p.w ∘ f, p.tgt ∘ f⟩

def append (q : Pens κ L) : Pens (ι ⊕ κ) L :=
  ⟨Sum.elim p.w q.w, Sum.elim p.tgt q.tgt⟩

def push (w : ℝ) (x : L) : Pens (ι ⊕ Unit) L := p.append (single w x)

/-- Total penalty weight. -/
def mass [Fintype ι] : ℝ := ∑ i, p.w i

def loss [Fintype ι] [Min L] [Len L] (x : L) : ℝ :=
  ∑ i, p.w i * (len x - len (x ⊓ p.tgt i))

instance [TopologicalSpace L] : TopologicalSpace (Pens ι L) :=
  TopologicalSpace.induced (fun p ↦ (p.w, p.tgt)) inferInstance

end Pens

namespace Deg

variable {L ι : Type*} (D : Deg L ℝ)

/-- Upper semicontinuity only required relative to the regular domain.
Useful for scalar reading of matrix degrees at singular tests. -/
structure Weak [Lattice L] [OrderBot L] [TopologicalSpace L] : Prop
    extends D.Law where
  usc : UpperSemicontinuousOn D.deg {x | D.Reg x}
  bdd : ∃ C : ℝ, ∀ ⦃x⦄, D.Reg x → D.deg x ≤ C
  host : ∃ h : L, ∀ ⦃x⦄, D.Reg x → x ≤ h

variable [Min L] [Len L]

section
variable [Fintype ι] (p : Pens ι L)

def penalize : Deg L ℝ where
  Reg := D.Reg
  deg x := D.deg x - p.loss x

def pObj (t : ℝ) (x : L) : ℝ := D.deg x + t * len x - p.loss x

def P (t : ℝ) : ℝ := (D.penalize p).H (-t)

def POpt (t : ℝ) (x : L) : Prop := D.Reg x ∧ D.pObj p t x = D.P p t

def PHi [Nonempty L] (t : ℝ) : L := (D.penalize p).hi (-t)

def PLo [Nonempty L] (t : ℝ) : L := (D.penalize p).lo (-t)

def clampedObj (t : ℝ) (a b : L) (R : ℝ) (x : L) : ℝ :=
  D.pObj ((p.push R a).push R b) (t + R) x - R * len a

def clamped (t : ℝ) (a b : L) (R : ℝ) : ℝ :=
  D.P ((p.push R a).push R b) (t + R) - R * len a

end

def pinCost (x : L) (t s : ℝ) : ℝ :=
  t * len x - D.P (.single (t + s) x) t

end Deg
end OAI.NumberTheory.BSD.RADCOM
