module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Viol
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pit.Certified

/-!
# Forecasts

As `Pit.Certified`:
* with exposure magazines in arbitrary splitter bases;
* a unary mandate in **all** summands of the setup;
* only a single high block for the moving mandate;
* supplying readings invariant under a group (to use at
  a Galois horizon).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pit

open LatticeModifications FundamentalCurve Compression Filter EN
variable {F : Type} [Field F] [NumberField F]
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable {K : LabelKit}
variable {S : FieldSetup F} {L : T.Lock} {R : RateAtlas K}
variable [GenericKit.{0}] [VelocityKit.{0}] [T.ProductLaws]

def fixed (G : Subgroup T.K) {X : B.R.N} (x : L.unary.Flag X) : Prop :=
  ∀ k ∈ G, (L.shift (1,k)).flag x = x

def fixedAxes (G : Subgroup T.K) {J : Type} [Finite J] {X : B.R.N}
    (x : (L.prod J).Flag X) : Prop :=
  ∀ k ∈ G, (L.act (fun _ => (1,k))).flag x = x

noncomputable abbrev Mic.signal {P : Pit S L R} (d : P.Mic)
    (m : Micro) (w : PosReal) {M : Lab finiteKit}
    {ι : Type} [Fintype ι] [DecidableEq ι] (z : Msg ι Unit M) (t : Traj d.p ι) :=
  d.hears ((d.choir.sing m z t).take w)

variable (P : Pit S L R) (E : Set P.Mic) (G : Subgroup T.K)

/-- Short magazine forecast. -/
def clip (m : Micro) (ι : Type) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ {M : Lab finiteKit} {k : ℝ} {z : Msg ι Unit M}, RipeAt m k z →
    ∀ {v : S.Viol ι}, v.Step → ∀ (w : PosReal),
      ∃ x : L.unary.Flag (P.staff.wire (R w M)), P.airy _ w x ∧ fixed G x ∧
        ∀ d ∈ E, ∀ {t}, v.Reads d.scope t → t.Sane → t.Bounded k →
          dist (d.r.still.flag x) (d.signal m w z t) ≤ Audition.tolerance m * √w

/-- Single high block. -/
def spool (m : Micro) : Prop :=
  ∀ {M : Lab finiteKit} {k : ℝ} {z : Msg S.Main Unit M}, RipeAt m k z →
    ∀ {b : S.Ledger Unit} {c : S.Dial}, b.OK P.ban → b.Static c →
    ∀ (j : ℝ) (w : PosReal),
      ∃ x : (L.prod (Option Unit)).Flag (P.staff.wire (R w M)),
        P.airy _ w x ∧ fixedAxes G x ∧
        ∀ d ∈ E, ∀ {s : d.scope.Stop Unit} {c'} {a},
          b.At s c c' → (∀ i, P.rep (a i) (s.x i)) →
            d.ear.Reach m k w z b s c' j a x

structure Multitalented : Prop where
  direct : ∀ᶠ m in comap Micro.M atTop, P.spool E G m
  brief (ι : Type) [Fintype ι] [DecidableEq ι] :
    ∀ᶠ m in comap Micro.M atTop, P.clip E G m ι
  air : P.audition.Air
  signal : ∀ d ∈ E, ∀ {M : Lab finiteKit} {ι : Type} [Fintype ι] [DecidableEq ι]
      m w (z : Msg ι Unit M) t, P.airy d.sys w (d.signal m w z t)
  anchor (M : Lab finiteKit) (w : PosReal) :
    ∃ x : L.unary.Flag (P.staff.wire (R w M)), fixed G x ∧
      ∀ d ∈ E, d.r.still.flag x = d.hears ((RayBeam.anchors R d.geo M).take w)
  hum (m : Micro) (ι : Type) [Fintype ι] (w : PosReal) :
    ∃ x : L.unary.Flag (P.staff.wire (R w (m.spareLab ι))), fixed G x ∧
      ∀ d ∈ E, d.r.still.flag x = d.hears ((m.hum ι).take w)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pit
