module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawDefs
public import OAI.NumberTheory.HeckeWeil.AR.Rank

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Set OAI.NumberTheory.HeckeWeil.AR

structure Deg (L : Type*) (V : Type*) where
  Reg : L → Prop
  deg : L → V

namespace Deg

variable {L M V : Type*}

section
variable (D : Deg L V)

def comap (g : M → L) : Deg M V where
  Reg x := D.Reg (g x)
  deg x := D.deg (g x)

def plus [Add V] (f : L → V) : Deg L V where
  Reg := D.Reg
  deg x := D.deg x + f x

def restrict (p : L → Prop) : Deg L V where
  Reg x := D.Reg x ∧ p x
  deg := D.deg

def map {W : Type*} (f : V → W) : Deg L W where
  Reg := D.Reg
  deg x := f (D.deg x)

def interval [Preorder L] [Sub V] (x y : L) : Deg (Icc x y) V where
  Reg z := D.Reg z
  deg z := D.deg z - D.deg x

def ofFun (f : L → V) : Deg L V where
  Reg _ := True
  deg := f

instance [Zero V] : Zero (Deg L V) := ⟨ofFun (fun _ ↦ 0)⟩

instance [Add V] : Add (Deg L V) :=
  ⟨fun D E ↦ ⟨fun x ↦ D.Reg x ∧ E.Reg x, fun x ↦ D.deg x + E.deg x⟩⟩

open Classical in
def edeg (x : L) : WithBot V := if D.Reg x then ↑(D.deg x) else ⊥

structure Same (E : Deg L V) : Prop where
  iff (x) : D.Reg x ↔ E.Reg x
  eq {x} : D.Reg x → D.deg x = E.deg x

structure Law [Max L] [Min L] [Bot L] [Add V] [Zero V] [LE V] : Prop where
  sup {x y} : D.Reg x → D.Reg y → D.Reg (x ⊔ y)
  inf {x y} : D.Reg x → D.Reg y → D.Reg (x ⊓ y)
  bot : D.Reg ⊥
  deg_bot : D.deg ⊥ = 0
  supermod {x y} : D.Reg x → D.Reg y →
    D.deg x + D.deg y ≤ D.deg (x ⊓ y) + D.deg (x ⊔ y)

end

variable (D : Deg L ℝ)

section
variable [Lattice L] [OrderBot L] [TopologicalSpace L]

structure Good : Prop extends D.Law where
  closed : IsClosed {p : L × ℝ | D.Reg p.1 ∧ p.2 ≤ D.deg p.1}
  bdd : ∃ C : ℝ, ∀ ⦃x⦄, D.Reg x → D.deg x ≤ C
  host : ∃ x, ∀ ⦃y⦄, D.Reg y → y ≤ x := by exact ⟨⊤, fun _ _ ↦ le_top⟩

structure FullOn (x : L) : Prop extends D.Good where
  top : D.Reg x
  le {y} : D.Reg y → y ≤ x := by intros; exact le_top

abbrev Full [OrderTop L] : Prop := D.FullOn ⊤

end

structure Increment [LE L] [Len L] (E : Deg L ℝ) (l u : ℝ) : Prop where
  iff (x) : D.Reg x ↔ E.Reg x
  lower {x y} : D.Reg x → D.Reg y → x ≤ y →
    l * (len y - len x) ≤ E.deg y - D.deg y - (E.deg x - D.deg x)
  upper {x y} : D.Reg x → D.Reg y → x ≤ y →
    E.deg y - D.deg y - (E.deg x - D.deg x) ≤ u * (len y - len x)

variable [Len L]

def shift (c : ℝ) : Deg L ℝ := D.plus fun x ↦ c * len x

def score (t : ℝ) (x : L) : ℝ := D.deg x - t * len x

def H (t : ℝ) : ℝ := sSup (D.score t '' {x | D.Reg x})

def Opt (t : ℝ) (x : L) : Prop := D.Reg x ∧ D.score t x = D.H t

/-- Slope law, valid under `D.Full`. -/
def slope : SLaw := Classical.epsilon (fun σ ↦ σ.call = D.H)

variable [Nonempty L]

/-- Largest optimizer (slope ≥ t), valid under `D.Good`. -/
def hi (t : ℝ) : L :=
  Classical.epsilon (fun x ↦ D.Opt t x ∧ ∀ y, D.Opt t y → len y ≤ len x)

/-- Least optimizer (slope > t), valid under `D.Good`. -/
def lo (t : ℝ) : L :=
  Classical.epsilon (fun x ↦ D.Opt t x ∧ ∀ y, D.Opt t y → len x ≤ len y)

end Deg
end OAI.NumberTheory.BSD.RADCOM
