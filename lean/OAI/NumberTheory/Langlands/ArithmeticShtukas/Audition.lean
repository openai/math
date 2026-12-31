module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock.LockLaw
public import OAI.NumberTheory.Langlands.RateAtlas
public import OAI.NumberTheory.Langlands.LatticeModifications.Ripe
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording.Drop
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger.Call
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Batten
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Restore
public import OAI.NumberTheory.Langlands.WireSys.FlagSpec
public import OAI.NumberTheory.Langlands.WireSys.Echo.FlagEcho

/-!
# Raw row-wise direct pulse confidence

Statement seam. A horizontal score for a physical baseline
compression row and dial datum at an arbitrary rate. Tested at any donor at
matching poses; agreement in actual local FG score, before lag limits.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open FundamentalCurve LatticeModifications FieldSetup Compression Filter

variable {F : Type} [Field F] [NumberField F]
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable {K : LabelKit}

/-- Raw messages are taken in this setup at speed one, at label `R w M`.

In use:
* lock at subtotal banning the set `ban`;
* wires = neutral actors;
* airy = replicated Gaussian ("foam");
* `rep a z` requires `a` lies in Z_E, its Picard class represented by z⁻¹.
-/
structure Audition (S : FieldSetup F) (L : T.Lock) (R : RateAtlas K) where
  ban : Finset Nat.Primes
  wire : Lab K → B.R.N
  airy (D : WireSys B.R.N) [D.Complete] [D.Independent] (w : PosReal)
      {M : Lab finiteKit} : D.Flag (wire (R w M)) → Prop
  rep : T.Z → Idele S.E → Prop

namespace Audition
variable {S : FieldSetup F} [T.ProductLaws] {L : T.Lock} {R : RateAtlas K}
variable (A : Audition S L R)


/-- Donor observation; embedded processes on actual raw foregrounds. -/
structure Ear where
  p : Nat.Primes
  l : S.Scope p
  D : WireSys B.R.N
  complete : D.Complete
  r : Recording L D p
  signal (m : Micro) (w : PosReal) {M : Lab finiteKit} :
    Msg S.Main Unit M → Traj p S.Main → D.Flag (A.wire (R w M))

attribute [instance] Ear.complete

/-- Raw signal tolerance per-root-rate. -/
def tolerance (m : Micro) : ℝ := Real.exp (-(m.lg ^ (1.5 : ℝ)))

variable {A}
variable {M : Lab finiteKit}
variable {J : Type} [Fintype J] [DecidableEq J]

namespace Ear

/-- Close for all matching calls at these disk arguments. -/
def Close (d : A.Ear) (m : Micro) (k : ℝ) (w : PosReal) (z : Msg S.Main Unit M)
    (b : S.Ledger J) (T : d.l.Stop J) (c : S.Dial) (j : ℝ)
    (r : J → Cyc.K d.p) (x : d.D.Flag (A.wire (R w M))) : Prop :=
  ∀ (q : d.l.Quake) (y : q.Pair), b.Call T r q y →
    let t : Traj d.p S.Main := ((y.site T.s).traj c none).shift j
    t.Sane → t.Bounded k →
    dist x (d.signal m w z t) ≤ tolerance m * √w


/-- Lags and disk reach. Any choices of placements, since they give identical
answers in separated ultralimits. In `disk`, "residually" follows the choice
of placement `g`; the common statement for all readings at those arguments. -/
structure Reach (d : A.Ear) (m : Micro) (k : ℝ) (w : PosReal) (z : Msg S.Main Unit M)
    (b : S.Ledger J) (P : d.l.Stop J) (c : S.Dial) (j : ℝ) (a : J → T.Z)
    (x : (L.prod (Option J)).Flag (A.wire (R w M))) : Prop where
  lags {I : Type} {U : UFrame I} {h} : Lags.Escapes U h →
    ∀ᶠ i in U.f, ∀ g, d.r.Lags a (h i) g →
      d.Close m k w z b P c j (fun u => Cyc.base _ (h i u)) (g.flag x)
  disk {I : Type} {U : UFrame I} {h} {y : J} : Pulse.PartialEscape U h y →
    ∀ᶠ i in U.f, ∀ g, d.r.Solo a y (h i) g →
      ∀ᶠ ξ in residual (Cyc.Pt d.p),
        d.Close m k w z b P c j
          (Function.update (fun u => Cyc.base _ (h i u)) y ξ.val)
          (d.r.duo.flag (g.flag x) ξ)
  stems {I : Type} {U : UFrame I} {h} {y : J} : Pulse.PartialEscape U h y →
    ∀ᶠ i in U.f, ∀ g, d.r.Solo a y (h i) g →
      ∀ n g', d.r.Drop n g' →
        d.Close m k w z b P c j
          (fun u => Cyc.base _ (Function.update (h i) y n u))
          (g'.flag (g.flag x))

end Ear


variable (A)

/-- Direct CM pulse existence and quality. -/
def Direct (E : Set A.Ear) (m : Micro) (J : Type) [Fintype J] [DecidableEq J] : Prop :=
  ∀ {M : Lab finiteKit} {k : ℝ} {z : Msg S.Main Unit M}, RipeAt m k z →
    ∀ {b : S.Ledger J} {c : S.Dial}, b.OK A.ban → b.Static c →
    ∀ (j : ℝ) (w : PosReal),
    ∃ x : (L.prod (Option J)).Flag (A.wire (R w M)), A.airy _ w x ∧
      ∀ d ∈ E, ∀ {P : d.l.Stop J} {c'} {a},
        b.At P c c' → (∀ i, A.rep (a i) (P.x i)) → d.Reach m k w z b P c' j a x

/-- Short creation variant (no lag parameters). -/
def Brief (E : Set A.Ear) (m : Micro) : Prop :=
  ∀ {M : Lab finiteKit} {k : ℝ} {z : Msg S.Main Unit M}, RipeAt m k z →
    ∀ {b : S.Batten}, b.Step →
    ∀ (w : PosReal),
    ∃ x : L.unary.Flag (A.wire (R w M)), A.airy _ w x ∧
      ∀ d ∈ E, ∀ {t}, b.Reads d.l t → t.Sane → t.Bounded k →
        dist (d.r.still.flag x) (d.signal m w z t) ≤ tolerance m * √w

/-- Convenience packet; intended conclusion for fixed `A`. -/
structure Laws (E : Set A.Ear) : Prop where
  direct (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] :
    ∀ᶠ m in comap Micro.M atTop, A.Direct E m J
  brief : ∀ᶠ m in comap Micro.M atTop, A.Brief E m

end Audition
end OAI.NumberTheory.Langlands.ArithmeticShtukas
