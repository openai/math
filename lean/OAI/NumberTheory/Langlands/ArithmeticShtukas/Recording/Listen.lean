module

public import Mathlib.Topology.GDelta.Basic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock.LockCollapse
public import OAI.NumberTheory.Langlands.WireSys.Echo
public import OAI.NumberTheory.Langlands.Cyc.Point

/-!
# Raw placements

Wires for scalar local generic cuts, after fixing the donor, level and
disk interpolation. Incorporates a residual realization of
dynamic-and-static pairs.

Axes: low/static and one-moving/dynamic indexed by Bool. General
multi-axis indexed by `Option J` with low axis none.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas
open Filter FundamentalCurve WireSys

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws]

structure Recording (L : T.Lock) (D : WireSys B.R.N) (p : ℕ) [Fact p.Prime] where
  F : T.Z
  pos : 0 < F.1.toAdd
  still : L.unary.Emb D
  swing : Cyc.Pt p → L.unary.Emb D
  duo : (L.prod Bool).Echo D (residual (Cyc.Pt p))
  sample (k : ℤ) {X} (x : L.unary.pred X) :
    swing ⟨_,Cyc.good_base p k⟩ x = still (L.shift (F ^ k) x)
  quiet {X} (x : L.unary.pred X) :
    ∀ᶠ z in residual _, duo.rep (L.axis false x) z = still x
  loud {X} (x : L.unary.pred X) :
    ∀ᶠ z in residual _, duo.rep (L.axis true x) z = swing z x

namespace Recording

variable {L : T.Lock} {D : WireSys B.R.N} {p : ℕ} [Fact p.Prime]
variable (r : Recording L D p) {J : Type}

def turn (a : J → T.Z) (k : J → ℤ) : Option J → T.Z
  | none => 1
  | some j => a j * r.F ^ k j

open scoped Classical in
def channel (y : J) (j : Option J) : Bool :=
  if j = some y then true else false

open scoped Classical in
def liftTurn (a : J → T.Z) (y : J) (k : J → ℤ) (j : Option J) : T.Z :=
  if j = some y then a y else r.turn a k j

variable [Finite J]

/-- Fold all lagged axes into local generic cuts via the static interpretation.
We don't require a factorization via the unary system. -/
def Lags (a : J → T.Z) (k : J → ℤ) (g : (L.prod (Option J)).Spec D) : Prop :=
  ∀ (j : Option J) {X} (x : L.unary.pred X),
    g.sp (L.axis j x) = r.still (L.shift (r.turn a k j) x)

/-- Fold all but one, with the remaining axis (offset but not lagged)
available for the disk variable. -/
def Solo (a : J → T.Z) (y : J) (k : J → ℤ)
    (g : (L.prod (Option J)).Spec (L.prod Bool)) : Prop :=
  L.Folds (channel y) (r.liftTurn a y k) g

variable [L.CanFold]

lemma exists_lags (a : J → T.Z) (k : J → ℤ) : ∃ g, r.Lags a k g := by
  obtain ⟨g,hg⟩ := L.exists_places (r.turn a k)
  exact ⟨r.still.spec.comp g, fun j _ x => congrArg _ (hg j x)⟩

lemma exists_solo (a : J → T.Z) (y : J) (k : J → ℤ) : ∃ g, r.Solo a y k g :=
  L.exists_fold ..

end Recording
end OAI.NumberTheory.Langlands.ArithmeticShtukas
