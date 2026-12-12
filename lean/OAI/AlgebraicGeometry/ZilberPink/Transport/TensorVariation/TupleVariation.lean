module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.RegularSamples
public import OAI.AlgebraicGeometry.ZilberPink.Transport.PeriodCalibration.PuncturedLines

/-!
Semantic witness for Powered: tuple variation with excitation certificate.
Adapts *Arithmetic estimates* MarkedSystems.ArithmeticSystem syntax.
-/

@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Transport

open Tangent OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups
open Matrix OAI.NumberTheory.Transcendence.MumfordTate.Spec

structure VariationInput where
  E : IntermediateField ℚ ℂ
  [fd : FiniteDimensional ℚ E]
  ι : Type
  [fin : Fintype ι]
  B : BoundaryPair E ι
  G : VariationBase B
  a : Arc B

attribute [instance] VariationInput.fd VariationInput.fin

def VariationInput.Pin (t : VariationInput) (z : ℂ) : Prop :=
  t.a.Pin z ∨ (∃ e, ((t.B.poly.coeff e : t.E) : ℂ) = z) ∨ ∃ i, ((t.G.center i : t.E) : ℂ) = z

structure VariationTuple where
  J : Type
  [fin : Fintype J]
  t : J → VariationInput

attribute [instance] VariationTuple.fin

namespace VariationTuple

variable (O : VariationTuple)
abbrev B (j) := (O.t j).B
abbrev G (j) := (O.t j).G
abbrev a (j) := (O.t j).a
abbrev U (j) := (O.B j).U
abbrev Mark := ∀ j, (O.U j).Mark

def loc (x : O.Mark) (j) := ((O.U j).loc (x j)).toRingHom
abbrev Route (x y : O.Mark) := ∀ j, Tangent.Route (O.loc x j) (O.loc y j)

def Along (φ : ℂ →+* ℂ) (x y : O.Mark) : Prop :=
  ∀ j, φ.comp (O.loc x j) = O.loc y j

abbrev Same := O.Along (.id _)

def Cheap (x : O.Mark) (k : ℕ) : Prop :=
  ∀ j, (O.G j).Cheap (x j) k

def Step (x y : O.Mark) : Prop := ∀ j, (O.B j).Step (x j) (y j)

def cp : O.Mark := fun j => (O.G j).cp
def home : O.Mark := fun j => (O.a j).home

variable {O} {x y z : O.Mark} {φ : ℂ →+* ℂ}

def Along.route (h : O.Along φ x y) : O.Route x y := fun j => via φ (h j)

def Route.then (p : O.Route x y) (q : O.Route y z) : O.Route x z :=
  fun j => (p j).trans (q j)

def PathInduced (p : O.Route x y) : Prop :=
  ∀ j, ∃ q : Path.Homotopic.Quotient (x j) (y j),
    p j = (O.U j).sail (q.map (O.U j).loc)

lemma same (O : VariationTuple) (x : O.Mark) : O.Same x x := fun _ => rfl
lemma cheap_cp (O : VariationTuple) (k : ℕ) : O.Cheap O.cp k := fun _ => Or.inl rfl

lemma Step.refl : O.Step x x :=
  fun _ => ⟨fun _ => _,continuousOn_const,rfl,rfl,by simp⟩

lemma Cheap.mono {d d'} (h : O.Cheap x d) (e : d ≤ d') : O.Cheap x d' :=
  fun j => (h j).imp id (fun a i => by
    obtain ⟨b,c,z,s⟩ := a i
    exact ⟨b,c,z,s.trans e⟩)

variable (O) in
abbrev RayLift (φ : ℂ →+* ℂ) (s τ : ℂ) := ∀ j, (O.a j).RayLift φ s τ

variable {s τ : ℂ}
def RayLift.mark (f : O.RayLift φ s τ) : O.Mark := fun j => (f j).mark
def RayLift.route [Current] (f : O.RayLift φ s τ) : O.Route O.home f.mark :=
  fun j => (f j).route

end VariationTuple

variable {O P : VariationTuple}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

namespace VariationTuple

abbrev integer (R : Type) [CommRing R] : GL n ℤ →* GL n R :=
  GeneralLinearGroup.map (Int.castRingHom R)
abbrev padic : GL n ℤ_[2] →* GL n ℚ_[2] :=
  GeneralLinearGroup.map (algebraMap ℤ_[2] ℚ_[2])

end VariationTuple
open VariationTuple (integer padic)

structure TensorPresentation (O : VariationTuple) (n : Type) [DecidableEq n] [Fintype n] where
  B : Pairing n
  F : O.Mark → Filtration n
  tr {x y} : O.Route x y → GL n ℤ_[2]
  shift {x y} : O.Same x y → GL n ℤ
  continuous_tr {x y} : Continuous (tr (x := x) (y := y))
  tr_then {x y z} (p : O.Route x y) (q : O.Route y z) :
    tr (p.then q) = tr q * tr p
  tr_sail {x y} (p : O.Route x y) : VariationTuple.PathInduced p → tr p = 1
  tr_shift {x y} (e : O.Same x y) : tr e.route = integer _ (shift e)
  isom {x y} (e : O.Same x y) : B.Isom (integer ℂ (shift e)).val
  flag {x y} (e : O.Same x y) : F y = push (integer ℂ (shift e)).val (F x)
  positive (x) : B.Positive (F x)
  horizontal (f : ℂ → O.Mark) (z : ℂ) : ContinuousAt f z →
    (∀ j a, AnalyticAt ℂ (fun w => O.loc (f w) j a) z) →
    OAI.NumberTheory.Transcendence.MumfordTate.H.VHS.Horizontal (F ∘ f) z

namespace TensorPresentation

lemma inj_integer (R : Type) [CommRing R] [CharZero R] :
    Function.Injective (integer (n:=n) R) :=
  Units.map_injective (Matrix.map_injective (Int.cast_injective (α:=R)))

variable (V : TensorPresentation O n)

lemma shift_same (x) : V.shift (O.same x) = 1 := by
  apply inj_integer ℤ_[2]
  rw [map_one, ← V.tr_shift]
  exact V.tr_sail _ (fun j => ⟨.refl _, by simp [VariationTuple.Along.route,via_id]; rfl⟩)

inductive Travel : O.Mark → O.Mark → ℕ → GL n ℤ → Prop
  | step {x y k} : O.Cheap x (k+1) → O.Cheap y (k+1) → O.Step x y →
      Travel x y (k+1) 1
  | shift {x y k} (e : O.Same x y) : O.Cheap x (k+1) → O.Cheap y (k+1) →
      Travel x y (k+1) (V.shift e)
  | trans {x y z k l g h} : Travel x y k g → Travel y z l h →
      Travel x z (k+l) (h*g)

def Drive (d : ℕ) (g : GL n ℤ) : Prop :=
  ∃ k ≤ d, V.Travel O.cp O.cp k g

lemma drive_one : V.Drive 1 1 :=
  ⟨1,le_rfl,.step (O.cheap_cp _) (O.cheap_cp _) .refl⟩

lemma Drive.mul {V : TensorPresentation O n} {d d' g h} (a : V.Drive d g) (b : V.Drive d' h) :
    V.Drive (d+d') (g*h) := by
  rw [add_comm]
  obtain ⟨_,r,x⟩ := a
  obtain ⟨_,s,y⟩ := b
  exact ⟨_,add_le_add s r,.trans y x⟩

lemma Drive.mono {V : TensorPresentation O n} {d d' g} (a : V.Drive d g) (e : d ≤ d') :
    V.Drive d' g :=
  a.imp fun _ => And.imp_left fun r => r.trans e

structure InvariantVector (v : n → ℤ) : Prop where
  clef : PeriodCalibration.FrameBound V.B (V.F O.cp) v 1
  fixed {φ} (e : O.Along φ O.cp O.cp) :
    (V.tr e.route).val *ᵥ (fun i => (v i : ℤ_[2])) = (fun i => (v i : ℤ_[2]))

def CuspComparison (d : ℕ) (u : n → ℤ) : Prop :=
  ∃ v g, V.InvariantVector v ∧ V.Drive d g ∧ u = g.val *ᵥ v

lemma CuspComparison.mono {V : TensorPresentation O n} {d d' u} (h : V.CuspComparison d u) (e : d ≤ d') :
    V.CuspComparison d' u := by
  obtain ⟨v,g,h,r,j⟩ := h
  exact ⟨v,g,h,r.mono e,j⟩

structure CenteredVariation (d : ℕ) : Prop where
  center (j) : (O.G j).center none = 1
  geometry (j) : (O.G j).cost ≤ d
  factors : Fintype.card O.J ≤ d
  width : V.B.L ≤ d
  rank : Fintype.card n ≤ d
  matrix : ∃ M : Matrix n n ℤ, M.det ≠ 0 ∧ (∀ i j, (M i j).natAbs ≤ d) ∧ ∀ j, V.CuspComparison d (M.col j)

variable [Current]

def value {φ s τ} (f : O.RayLift φ s τ) : Smooth n :=
  ⟨V.F f.mark, V.B, padic (V.tr f.route)⟩

def Hit (φ : ℂ →+* ℂ) (s τ : ℂ) (x : Smooth n) : Prop :=
  ∃ f : O.RayLift φ s τ, x = V.value f

end TensorPresentation

end OAI.AlgebraicGeometry.ZilberPink.Transport
