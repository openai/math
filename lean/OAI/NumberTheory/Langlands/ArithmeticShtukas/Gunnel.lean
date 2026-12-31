module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Belay
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Step
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.DrydockKit
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Recore
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Haul
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Cairn

/-!
# Direct motion activation

The matching bridge itself is fixed for the motion, independently of
any choice of print/inking. Two inputs concern it, at the level of the
whole billed stations:

* a pair of vaults, with Wire (validity including ink compatibility;
  for deck enlargement Wire allows for reduced scope on right),
* existence of a Post of level, for any markers.

Now geometry can be passed in: a Step proposes the *specific* action
on seeds; Step is also posed on a bridge but uses it only as a matching
criterion. A proposal then transports directly, preserving both
generation and features of price and readiness. This
follows from the general Sail law.

Apply in D, both bare and paid: the motion-wise postability comes
from Drydock and Haul, the paired vaults from Bank and Florin.Recore.
Here Step comes from a foothold on arrows already before passage to
fractions; some bridge comparisons even use literal equality (replay).
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart

open LatticeModifications PIT _root_.CategoryTheory DG Supply Lab

set_option backward.isDefEq.lazyProjDelta false

variable [SailLaw] [SealLaw] [CastLaw] [CanvasLaw] [Forge.DialLaw]
variable {σ D ι : Type} [AddCommGroup D] {I J : Type} {M : Machine I} {N : Machine J}
variable {p : Pattern σ D} {P : Playbill M D ι} {Q : Playbill N D ι} {L : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab ι}
variable {B : Bridge M N} {mode : Prop} {x : Vault p M} {y : Vault p N}

theorem Vault.Wire.direct [Finite σ]
    (w : x.Wire y B P Q L mode)
    (posts : ∀ m n, ∃ a : Post B
      ⟨P.edict.st,P.edict.head,P.reader,m,x.allow⟩
      ⟨Q.edict.st,Q.edict.head,Q.reader,n,y.allow⟩,
      a.Level)
    {f : P.seeds.Map Q.seeds} (s : B.Step f) :
    ∃ a, Direct (P.scene L) (Q.scene L) f a := by
  let := Fintype.ofFinite σ
  have c := w.coupled id (.id _) f (fun _ => Function.surjective_id) s.seed
  obtain ⟨_,l⟩ := posts x.count.stamp.mark y.count.stamp.mark
  exact TandemOn.direct s (c.fair l)

omit [SailLaw] [SealLaw] [CastLaw] [CanvasLaw] [Forge.DialLaw] in
lemma Pointer.Ray.make {A B : Scene L} (u : Pointer A B) (h : u.cond)
    (e : ∃ a, Direct A B (u.seed h) a) : u.Ray :=
  e.elim fun _ => Ray.of u h

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open _root_.CategoryTheory Filter DG
open LatticeModifications Place Supply PIT Cart Wall
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face}
variable [JacketKit]
variable {Flt : Fleet B.rates p} {μ : Mist l y t} {c : t.DayRights s l y Flt}
variable {z : Island l y} {Z : Finset ℕ} {σ : Type} {L : Legend l y Z σ}
variable {R : Roster} {K : Wall.Shape R} {Q : Counter K f} {M : Maze t c.mood z L Q}

variable [SailLaw] [SealLaw] [CastLaw] [CanvasLaw] [Forge.DialLaw]

theorem cornicePaid (bank : Florin.Bank μ c) (dock : Drydock μ c)
    (pay : M.Finance c.amber.valid) :
    CornicePaid μ c pay where
  climb {_ _} k {_ _ _} h h' u inc sub agr :=
    ((bank.gold pay k h .rfl).incl _ h' sub agr u u).direct
      ((dock.paid pay).incl k _ h h' u sub agr)
      ((Bridge.foothold_double _ inc).step _)
  drain {_ _} k {_ _} h h' n u :=
    ((bank.gold pay k h .rfl).narrow _ h' n u u).direct
      ((dock.paid pay).narrow k _ h h' u n)
      ((Bridge.foothold_widen
        (H := (pay.paid _ h').hedge) ((pay.paid k h).rd.sheds _ _ n) _ _).step _)
  retrace {_ _ _ _} π k {_ _} h h' {u w} rep :=
    ((bank.gold pay k h .rfl).replay π _ h' u w).direct
      ((dock.paid pay).replay π k _ h h' rep)
      ((Bridge.foothold_repeatAt ((pay.paid k h).rd.reprise _ _ _ π) _ _).step _)

theorem cornice [Dust.ChartKit] (bank : Florin.Bank μ c) (dock : Drydock μ c) :
    Cornice μ c where
  toBelay := belay c
  climb {_ _ _ _ _ _ _ _ H} h h' u t t' sub agr :=
    let inc := ((belay c).incl (h.bare c H).rd (h'.bare c H).rd H
      h.toStatus h'.toStatus sub agr).1
    .make _ inc <|
      ((bank.silver h _ t .rfl).incl h' _ t' sub agr u u).direct
        (dock.incl h h' u sub agr)
        ((Bridge.foothold_double _ inc).step _)
  drain {_ U _ _ _ _ H K} h u t t' n :=
    let shr := (h.bare c H).rd.sheds c.amber.valid U n
    have rep : Policy.Replay (.id U) u u :=
      (congrArg (Policy.Replay (.id U) u) (Policy.pre_id u)).mp (.pre u)
    .make _ shr <|
      ((bank.silver h _ t .rfl).replay (.id U) h _ t' u u).direct
        (dock.replay _ h h rep)
        ((Bridge.foothold_widen (H := (h.bare c K).hedge) shr _ _).step _)
  retrace {_ _ _ _ _ _ _ _ _ H} π h h' {u w} t t' rep :=
    .make _ trivial <|
      ((bank.silver h _ t .rfl).replay π h' _ t' u w).direct
        (dock.replay _ h h' rep)
        ((Bridge.foothold_repeatAt ((h.bare c H).rd.reprise _ _ _ π) _ _).step _)
  paid := cornicePaid bank dock

omit [SailLaw] [SealLaw] [CastLaw] [CanvasLaw] [Forge.DialLaw] [VelocityKit] in
theorem Rise.Tack.foothold
    {I : Type} {x : Rise l y I} {r : x.Forms t} {v : t.Valid}
    {k : Cabin} {ρ : k.Reindex x.cabin} (b : x.Tack s v ρ r)
    (j : x.Charted s r) (U : UFrame I) (f : Face) (H : I → ℝ) :
    (b.bridge U).Foothold (b.rd.clear v ρ b.rd' j U f H).graph :=
  Yard.Corral.foothold b.courier U _

theorem cairnPaid (porch : Florin.Recore μ c) (haul : Haul μ c)
    (pay : M.Finance c.amber.valid) :
    CairnPaid μ c pay where
  bend {_ U} k {_ _} ρ h h' j {u w} rep :=
    let R := (pay.paid k h).rd
    let R' := (pay.paid _ h').rd
    let b := Rise.Tack.mk R R' j.charter j.sound
    (porch.gold pay k ρ b _ h h' .rfl u w).direct
      (haul.paid pay k ρ b _ h h' rep)
      ((b.foothold j U f k.H).step _)

theorem cairn (porch : Florin.Recore μ c) (haul : Haul μ c) :
    Cairn μ c where
  bend {_ U _ f _ _ H _} ρ h h' {u w} t t' rep :=
    let R := (h.bare c H).rd
    let R' := (h'.bare c H).rd
    let j := Rise.Charted.mk c.mood.charter h.sound
    let b := Rise.Tack.mk R R' j.charter j.sound
    .make _ j <|
      (porch.silver ρ b h h' H H t t' .rfl u w).direct
        (haul.bare ρ b h h' rep)
        ((b.foothold j U f H).step _)
  paid := cairnPaid porch haul

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
