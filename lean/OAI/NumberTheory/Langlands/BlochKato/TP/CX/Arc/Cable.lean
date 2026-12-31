module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Telegraph
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Ghost

/-!
# Operators on a cable

Here we use only degree one. The stage-wise operators are ordinary maps
of complexes, hence we pay fees / compare compositions at stage.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ENNReal
open TP
open Studio Scale
open scoped DC

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc

variable {R D : Type} [Ring R] [PartialOrder D] [AddCommGroup D] [IsOrderedAddMonoid D]
variable {F G : Fabric R D} {K L : Set D} {a b c : D}

/-- Totalize an operator application. -/
def dispatch (f : Fabric.Op F G K c) (a b : D) : F.slot K a ⟶d G.slot K b := by
  classical
  exact if h : a + c ≤ b then f.map h else 0

theorem dispatch_eq (f : Fabric.Op F G K c) (h : a + c ≤ b) :
    dispatch f a b = f.map h := dite_eq_left h

def sendUp (F : Fabric R D) (K : Set D) (a b : D) : F.slot K a ⟶d F.slot K b :=
  dispatch (Fabric.Op.id F K) a b

theorem sendUp_eq (F : Fabric R D) (K : Set D) (h : a ≤ b) :
    sendUp F K a b = F.up K h := dispatch_eq _ ((add_zero a).le.trans h)

variable {E : Point} (T : Zoom E) {X Y Z V : ℕ → DC E.R}

/-- A signal cable: operator on frames at stage. -/
abbrev Cable {R : Type} [Ring R] (X Y : ℕ → DC R) := ∀ n, X n ⟶d Y n

abbrev Wire (X : ℕ → DC E.R) := T.Obj (fun n => (X n).H 1)

/-- Send a signal on a cable. -/
def send (f : Cable X Y) : Wire T X →ₗ[T.target.R] Wire T Y :=
  T.lin fun n => (f n).H 1

theorem send_live (f : Cable X Y) (x : Wire T X) :
    ∀ᶠ ω in T.env, T.rep (send T f x) ω = (f (T.idx ω)).H 1 (T.rep x ω) := T.rep_lin ..

theorem send_null {f : Cable X Y} {x : Wire T X} :
    send T f x = 0 ↔ ∀ᶠ ω in T.env, (f (T.idx ω)).H 1 (T.rep x ω) = 0 := by
  unfold send
  exact ⟨fails T, fun h => drop T (f := fun n => (f n).H 1) h⟩

theorem send_chain (f : Cable X Y) (g : Cable Y Z) (l : Cable X Z)
    (e : ∀ᶠ n in uf.f, (g n).comp (f n) = l n)
    (x : Wire T X) : send T g (send T f x) = send T l x := by
  apply T.ext
  filter_upwards [send_live T f x, send_live T g (send T f x), send_live T l x,
    T.eventually e] with _ h k q e
  rw [k,h,q, ← e, DC.Hom.comp_H, LinearMap.comp_apply]

def cableComp {R : Type} [Ring R] {X Y Z : ℕ → DC R}
    (g : Cable Y Z) (f : Cable X Y) : Cable X Z := fun n => (g n).comp (f n)

theorem send_comp (g : Cable Y Z) (f : Cable X Y) (x : Wire T X) :
    send T (cableComp g f) x = send T g (send T f x) :=
  (send_chain T f g _ (Eventually.of_forall fun _ => rfl) x).symm

theorem send_square {f : Cable X Y} {g : Cable Y Z} {h : Cable X V} {l : Cable V Z}
    (e : ∀ᶠ n in uf.f, (g n).comp (f n) = (l n).comp (h n))
    (x : Wire T X) : send T g (send T f x) = send T l (send T h x) :=
  (send_chain T f g (cableComp l h) e x).trans (send_comp ..)

theorem send_inj {f : Cable X Y}
    (hf : ∀ᶠ n in uf.f, Function.Injective ((f n).H 1)) :
    Function.Injective (send T f) := by
  intro x y h
  apply T.ext
  filter_upwards [send_live T f x, send_live T f y, T.eventually hf] with _ a b inj
  apply inj
  rw [← a, ← b,h]

/-- Two shortcuts for passing common witnesses to stage. -/
theorem send_edge {g : Cable Z V} {a : Cable X Z} {b : Cable Y Z} {x : Wire T X} {y : Wire T Y}
    (e : send T g (send T a x - send T b y) = 0) :
    ∀ᶠ ω in T.env, let n := T.idx ω
      ((g n).comp (a n)).H 1 (T.rep x ω) = ((g n).comp (b n)).H 1 (T.rep y ω) := by
  rw [map_sub, sub_eq_zero, ← send_comp, ← send_comp] at e
  filter_upwards [send_live T (cableComp g a) x, send_live T (cableComp g b) y] with _ h k
  exact h.symm.trans ((congrArg (fun z => T.rep z _) e).trans k)

theorem send_mixed {ι : Type} [Fintype ι] {g : Cable Z V} {a : Cable X Z} {b : ι → Cable Y Z}
    {x : Wire T X} {y : ι → Wire T Y}
    (e : send T g (send T a x - ∑ j, send T (b j) (y j)) = 0) :
    ∀ᶠ ω in T.env, let n := T.idx ω
      ((g n).comp (a n)).H 1 (T.rep x ω) =
        ∑ j, ((g n).comp (b j n)).H 1 (T.rep (y j) ω) := by
  simp only [map_sub, sub_eq_zero, map_sum, ← send_comp] at e
  filter_upwards [send_live T (cableComp g a) x,
    rep_sum T Finset.univ (fun j => send T (cableComp g (b j)) (y j)),
    eventually_all.mpr fun j => send_live T (cableComp g (b j)) (y j)] with _ h k l
  rw [e,k] at h
  exact h.symm.trans (Finset.sum_congr rfl fun j _ => l j)

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc
