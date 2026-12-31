module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Antenna
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Winch

/-!
# Paired winches

Carry a payload pair over the same wind. `StrapLaw` is the horizontal
seam: if the winches are clear and compatible apertures can be
chosen paired in an antenna, the square runs.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

open Filter _root_.CategoryTheory
open LatticeModifications Supply PIT Emission Probe DG
open scoped Ac
open Brine SSP

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type}
    {U : UFrame I} {V : UFrame J} [Serre.Available.{0}]
    {x : Brine K S U} {y : Brine K S V}

variable {g : Gate x.W y.W} {z : Bow x} {w : Bow y} {b : U.Branch V}
    {H : Flight z w b g}
    {F : Face} {L : Layout S}
    {A : Dock z F L} {B : Dock w F L} {η : Enh A.D B.D}
    (W : Wake H A B η)

variable {N : Layout S}
    {D : Dock z F N} {E : Dock w F N} {θ : Enh D.D E.D}
    (T : Wake H D E θ)

@[instance_reducible] def Oar.shadow (d : Oar z F L N) : Oar w F L N :=
  let v := T.echo (d.v.enlarge d.roles)
  ⟨_, d.apart, d.roles, ⟨d.v.w ∘ b.base, d.v.width,
    {v.usage with roles := b.tendsto.eventually d.v.usage.roles}, v.has⟩⟩

inductive Strap (z : Bow x) (g : Gate x.W y.W) (F : Face) (L N : Layout S)
  | boost (k : Wind L N)
  | lay (k : Wind L N) {P P'} (c : Cover g P P')
  | insert (k : Wind L N) (d : Oar z F L N) {P P'} (c : Cover g P P')

namespace Strap

variable (s : Strap z g F L N)

@[instance_reducible] def left : Winch z F L N :=
  match s with
  | .boost k => .boost k
  | .lay (P := P) k _ => .lay k P
  | .insert (P := P) k d _ => .insert k d P

@[instance_reducible] def right : Winch w F L N :=
  match s with
  | .boost k => .boost k
  | .lay (P' := P') k _ => .lay k P'
  | .insert (P' := P') k d _ => .insert k (d.shadow T) P'

theorem word (v) :
    T.echo (s.left.word v) = (s.right T).word (W.echo v) := by
  cases s <;> rfl

theorem weight :
    s.left.weight = (s.right T).weight := by
  cases s with
  | boost => rfl
  | lay _ c | insert _ _ c => exact c.rank

theorem forward :
    s.left.forward = (s.right T).forward := by
  cases s <;> rfl

@[instance_reducible] def extend {X X'} (e : Cover g X X') :
    Cover g (s.left.wire X) ((s.right T).wire X') :=
  match s with
  | .boost _ => e
  | .lay _ c | .insert _ _ c => e.zip c

/-- How the payload starts at a cell. -/
@[instance_reducible] def jump (v) {X X'} (e : Cover g X X') :
    θ.ob (s.left.load D v X) ⟶ (s.right T).load E (W.echo v) X' :=
  Eq.mp (congrArg (fun u => θ.ob (s.left.load D v X) ⟶ E.cell u ((s.right T).wire X'))
    (s.word W T v)) (T.start _ (s.extend T e))

structure Runs (t : Brand (Enh A.D E.D)) : Prop where
  left : s.left.Tight A D
  right : (s.right T).Tight B E
  fits : t.Fits (θ.comp (s.left.send A D)) (((s.right T).send B E).comp η)
  step (v) {X X'} (e : Cover g X X') :
    atV fits.iso.hom (A.cell v X) ≫
        ((s.right T).send B E).h.map (W.start v e) ≫ (s.right T).line B E (W.echo v) X' =
      θ.h.map (s.left.line A D v X) ≫ s.jump W T v e

def tag := Classical.epsilon (s.Runs W T)

/-- The paired winch. -/
@[instance_reducible] def leg : Hall.Leg W.pier T.pier :=
  ⟨s.left.send A D, (s.right T).send B E, s.tag W T⟩

abbrev Ready := s.Runs W T (s.tag W T)

variable {s W T}

theorem Ready.leg_fits (h : s.Ready W T) : (s.leg W T).Fits := h.fits

/-- Pairing condition. -/
def Clear (_W : Wake H A B η) (T : Wake H D E θ) (s : Strap z g F L N) : Prop :=
  A.mode ≤ D.mode ∧ B.mode ≤ E.mode ∧
  ∃ (σ : Type) (_ : Fintype σ) (d : σ → ℕ) (a : Aperture z F d) (a' : Aperture w F d),
    Nonempty (Antenna H a a') ∧ a.Opens D ∧ a'.Opens E ∧
    (s.left.inlet a).Opens A ∧ ((s.right T).inlet a').Opens B

end Strap

/-- Horizontal winch seam. -/
class StrapLaw : Prop where
  holds {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type}
    {U : UFrame I} {V : UFrame J} [Serre.Available.{0}]
    [S.Pulls] [U.CI] [V.CI]
    {x : Brine K S U} {y : Brine K S V}
    {g : Gate x.W y.W} {z : Bow x} {w : Bow y} {b : U.Branch V}
    {H : Flight z w b g}
    {F : Face} {L N : Layout S}
    {A : Dock z F L} {B : Dock w F L} {η : Enh A.D B.D}
    {D : Dock z F N} {E : Dock w F N} {θ : Enh D.D E.D}
    {W : Wake H A B η} {T : Wake H D E θ}
    {s : Strap z g F L N} :
    s.Clear W T → s.Ready W T

variable [StrapLaw] [S.Pulls] [U.CI] [V.CI]

namespace Strap

theorem Clear.ready {s : Strap z g F L N} {W : Wake H A B η} {T : Wake H D E θ} :
    s.Clear W T → s.Ready W T :=
  StrapLaw.holds

theorem ready (s : Strap z g F L N)
    {σ : Type} [Fintype σ] {d : σ → ℕ}
    {a : Aperture z F d} {a' : Aperture w F d}
    (le : A.mode ≤ D.mode) (le' : B.mode ≤ E.mode)
    (r : Antenna H a a') (o : a.Opens D) (o' : a'.Opens E)
    (i : (s.left.inlet a).Opens A) (i' : ((s.right T).inlet a').Opens B) :
    s.Ready W T :=
  Clear.ready ⟨le, le', _, _, _, _, _, ⟨r⟩, o, o', i, i'⟩

end Strap
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
