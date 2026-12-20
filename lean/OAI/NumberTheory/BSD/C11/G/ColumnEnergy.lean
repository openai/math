module
public import OAI.NumberTheory.BSD.C11.G.Balanced
public import OAI.NumberTheory.BSD.C11.G.Scene
public import OAI.NumberTheory.BSD.C11.G.Lens
public import OAI.NumberTheory.BSD.C11.G.Stall
public import OAI.NumberTheory.BSD.C11.GradeColumn.QDefs
public import OAI.NumberTheory.BSD.C11.Mural.Pi
public import OAI.NumberTheory.BSD.Cat.Ultra.Limit
public import OAI.NumberTheory.BSD.C05.Energy.Limit.Ultra
public import OAI.NumberTheory.BSD.C05.Energy.Limit.Tail
public import OAI.NumberTheory.BSD.C05.Energy.EI

/-! # Column-level inputs to the energy argument

Intermediate statement separating the deck-of-penalties argument from W.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11.G
open ShaFiniteness Stage Paints MatrixDegree Plane Filter Topology

variable {β : Set.Ioc (0 : ℝ) 1}
variable {J : Type} [Fintype J]

abbrev cpLink {C : ℕ → Stage} {B : Stage} {t : Transport C B}
    {V : ∀ n, (C n).Obj} {X : B.Obj} (l : t.Link V X) (K : Type) [Finite K] :
    t.Link (fun n => (C n).copies K (V n)) (B.copies K X) :=
  Transport.Link.pi (fun _ => l)

/-- Energy input at one stage; `e k` is the Euler form on k columns
(already rebased to plane). -/
structure Fuel {C : Stage} [C.Full] {I : Type} [PartialOrder I] [Fintype I]
    {W V : C.Obj} (m : Mural I W V)
    (D : QColumn (J × Fin 2) W) (E : QColumn (J × Fin 2) V)
    (e : ℕ → (twoInk β).Euler) : Prop where
  grade : D.Grades E m 0
  old (s : Sheet W) : ((D.d s).plane β).EI (e (Nat.card s.idx))
  fresh (s : Sheet V) : ((E.d s).plane β).EI (e (Nat.card s.idx))
  attains (s : Sheet W) (flip : Bool) : Attains (((D.d s).plane β).pp (A flip))
  top (s : Sheet W) : (D.d s).d ⊤ = 0
  vol : W.vol = 1

/-- Energy, convergence and calibration. -/
structure Station {u : Ultrafilter ℕ}
    {C : ℕ → Stage} [∀ n, (C n).Full] {B : Stage} [B.Full]
    {t : Transport C B} [t.Exact]
    {I : ℕ → Type} [∀ n, PartialOrder (I n)] [∀ n, Fintype (I n)]
    {W V : ∀ n, (C n).Obj} {X : B.Obj}
    (h : t.Ultra u) (l : t.Link V X) (m : ∀ n, Mural (I n) (W n) (V n))
    (D : ∀ n, QColumn (J × Fin 2) (W n))
    (E : ∀ n, QColumn (J × Fin 2) (V n)) (F : QColumn (J × Fin 2) X)
    (e : ℕ → ℕ → (twoInk β).Euler) (g : ℕ → (twoInk β).Euler) : Prop where
  fuel (n) : Fuel (m n) (D n) (E n) (e n)
  limit (K : Type) [Finite K] : IsLimit ((cpLink l K).rLim h)
    (fun n => ((E n).copies K).real β) ((F.copies K).real β)
  safe (K : Type) [Finite K] (flip : Bool) :
    Degree.Safe u (fun n => (((E n).copies K).plane β).pp (A flip))
  euler (k : ℕ) : Tendsto (fun n => e n k) u (𝓝 (g k))

class ColumnEnergy : Prop where
  balanced
    {β : Set.Ioc (0 : ℝ) 1}
    {J : Type} [Fintype J]
    {u : Ultrafilter ℕ}
    {C : ℕ → Stage} [∀ n, (C n).Full] {B : Stage} [B.Full]
    {t : Transport C B} [t.Exact]
    {I : ℕ → Type} [∀ n, PartialOrder (I n)] [∀ n, Fintype (I n)]
    {W V : ∀ n, (C n).Obj} {X : B.Obj} [UFree u]
    {h : t.Ultra u} {l : t.Link V X} {m : ∀ n, Mural (I n) (W n) (V n)}
    {D : ∀ n, QColumn (J × Fin 2) (W n)}
    {E : ∀ n, QColumn (J × Fin 2) (V n)} {F : QColumn (J × Fin 2) X}
    {e : ℕ → ℕ → (twoInk β).Euler} {g : ℕ → (twoInk β).Euler}
    (hS : Station h l m D E F e g)
    {b : Wiring} {r : ℕ} {flip : Bool}
    (a : ∀ n, Seed b r (D n)) (s : Scene b r F flip)
    (mark : ∀ i j, (cpLink l (b.I i j)).relCut
      (fun n => ((m n).cp _).linear ((a n).f.mark i j)) (s.f.mark i j))
    {Ω : Type} [MeasurableSpace Ω] {z : Label s.Y.Cut Ω} {p : Ω → Plane}
    (score : s.Scored z p) (size : Sized flip z.mass p) :
    Balanced flip β (g r (sw β (basis 0)) (sw β (basis 1))) z.mass p

end OAI.NumberTheory.BSD.C11.G
