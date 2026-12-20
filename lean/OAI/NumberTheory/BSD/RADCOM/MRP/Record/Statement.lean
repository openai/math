module
public import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Test
public import OAI.NumberTheory.BSD.RADCOM.MRP.Catalytic
public import OAI.NumberTheory.BSD.RADCOM.C05.Perm.Defs
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.StackGrade
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Defs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.MRP
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {C : Sheet} {J Λ : Type} [Fintype J] [Fintype Λ]

namespace Test
variable [C.Tensor] [C.Rectangle]
variable (t : Test C J) (X : C.Stack Λ) (π : Λ → Equiv.Perm J)

def recHi (r : Record J) : C.Cut :=
  Finset.univ.sup fun s => t.siteHi (π s) r * (X.inc s).im

def recLo (r : Record J) : C.Cut :=
  Finset.univ.sup fun s => t.siteLo (π s) r * (X.inc s).im

/-- Strict prefix of the record filtration. -/
def prev (r : Record J) : C.Cut :=
  (Finset.univ.filter fun q => q < r).sup (t.recHi X π)

/-- A slice for one record; presents the stack `Y` as a record grade. -/
structure Shows (r : Record J) (Y : C.Stack Λ) (S : C.Slice) : Prop where
  valid : S.Valid
  host : S.host = t.Z * X.total
  obj : S.obj = Y.total
  hi : S.hi = t.recHi X π r
  lo : S.lo = t.recLo X π r
  over (s) : S.Over S (t.Z.id * (X.inc s ⊚ X.pr s)) (Y.inc s ⊚ Y.pr s)

end Test

/-- Choice of record grade stacks and slices; see validity below. -/
structure Display (t : Test C J) (X : C.Stack Λ) (π : Λ → Equiv.Perm J) where
  Y : Record J → C.Stack Λ
  slice : Record J → C.Slice

namespace Display
variable [C.Tensor] [C.Rectangle]
variable {t : Test C J} {X : C.Stack Λ} {π : Λ → Equiv.Perm J}
variable (d : Display t X π)

structure Valid : Prop where
  test : t.Valid
  shows_at (r) : t.Shows X π r (d.Y r) (d.slice r)

/-- Grade an external cut (after extending to the host). -/
def gradeCut (r : Record J) (U : C.Cut) : C.Cut :=
  (d.slice r).push (t.prev X π r ⊔ t.Z.full * U)

variable [C.Length] [C.Complete]

/-- Grade an external flag. -/
def grade (r : Record J) (F : X.total.Flag) : (d.Y r).total.Flag :=
  (d.Y r).total.ofCuts (fun a => d.gradeCut r (F.atCut a))

/-- Use the record grade with any permutation labels. In particular in
multi-slot testing one uses the original (not stretched) labels. -/
def result (r : Record J) {I : Type} (τ : Λ → Equiv.Perm I) (F : X.total.Flag) :
    PermObj C Λ I :=
  ⟨d.Y r, τ, d.grade r F⟩

/-- Unconditional properties of grading. -/
structure Laws : Prop where
  rank_part (r s) : ((d.Y r).part s).rk = t.mass (π s) r * (X.part s).rk
  sum_rank : ∑ r, (d.Y r).total.rk = t.Z.rk * X.total.rk
  sum_len_gradeCut {U} (h : U ≤ X.total.full) :
    ∑ r, len (d.gradeCut r U) = t.Z.rk * len U
  /-- Grading a split cut is just pushing each sector separately;
  here there's no need to use previous records. -/
  gradeCut_box (r) (U : Λ → C.Cut) :
    d.gradeCut r (X.box U) =
      Finset.univ.sup fun s => (d.slice r).push (t.Z.full * (X.inc s).map (U s))
  atCut (r F a) : (d.grade r F).atCut a = d.gradeCut r (F.atCut a)
  simple (r) {F : X.total.Flag} : OAI.NumberTheory.ShaFiniteness.Simple F → OAI.NumberTheory.ShaFiniteness.Simple (d.grade r F)
  cap (r) {F : X.total.Flag} {a b} : InCap a b F → InCap a b (d.grade r F)
  sum_len (F) : ∑ r, len (d.grade r F) = t.Z.rk * len F
  sum_dispSign_sq (F u) :
    ∑ r, ((d.Y r).dispSign (d.grade r F) u)^2 ≤ t.Z.rk * (X.dispSign F u)^2

  /-- In particular, dispersion contracts even for unstretched labels. -/
  sum_dispersion {I : Type} [Fintype I] [DecidableEq I] (τ : Λ → Equiv.Perm I) (F) :
    ∑ r, (d.result r τ F).dispersion ≤ t.Z.rk * (PermObj.mk X τ F).dispersion

/-- Precision bounds. Take δ in absolute score units. -/
structure Accurate (F : X.total.Flag) (δ : ℝ) : Prop where
  width (c : Λ → ℝ) :
    |(∑ r, (d.Y r).width (d.grade r F) c) - t.Z.rk * X.width F c| ≤
      2 * δ * t.Z.rk * Real.sqrt X.total.rk * Real.sqrt (∑ s, (X.part s).rk * (c s)^2)
  /-- Sector grading *after* vs. *before* record grading. -/
  regrade [LinearOrder Λ] :
    ∑ r, (dist ((d.Y r).gradedFlag (d.grade r F)) (d.grade r (X.gradedFlag F)))^2 ≤
      δ^2 * (t.Z.rk * X.total.rk)
  /-- Corollary: mean scores have small correlation with any record
  statistic centered within each sector. -/
  covariance (z : Record J → ℝ) {K : ℝ} (hK : 0 ≤ K)
      (h0 : ∀ s, ∑ r, t.mass (π s) r * z r = 0)
      (h2 : ∀ s, ∑ r, t.mass (π s) r * (z r)^2 ≤ K^2 * t.Z.rk) :
    |∑ r, z r * len (d.grade r F)| ≤ δ * K * (t.Z.rk * X.total.rk)

end Display

/-- Repeat permutations independently of the slot. -/
def stretch (S : Type) {I : Type} (π : Λ → Equiv.Perm I) (s : Λ) :
    Equiv.Perm (S × I) :=
  Equiv.prodCongr (.refl S) (π s)

/-- The unconditional part, with no approximation or dispersion hypotheses. -/
class RecordLaws : Prop where
  exists_display {C : Sheet} [C.Ab] [C.Tensor] [C.Rectangle] [C.Biexact]
      [C.Length] [C.Complete] [C.ProductLength]
      {J Λ : Type} [Fintype J] [Fintype Λ] {t : Test C J}
      (ht : t.Valid) (X : C.Stack Λ) (π : Λ → Equiv.Perm J) :
    ∃ d : Display t X π, d.Valid
  laws {C : Sheet} [C.Ab] [C.Tensor] [C.Rectangle] [C.Biexact]
      [C.Length] [C.Complete] [C.ProductLength]
      {J Λ : Type} [Fintype J] [Fintype Λ] {t : Test C J}
      {X : C.Stack Λ} {π : Λ → Equiv.Perm J} {d : Display t X π} (hd : d.Valid) :
    d.Laws

/-- Accuracy conclusion, uniform in category, test and flags. -/
def Works (S : Type) [Fintype S] (K ε η : ℝ) (m n : ℕ) : Prop :=
  ∀ {C : Sheet} [C.Ab] [C.Tensor] [C.Rectangle] [C.Biexact]
    [C.Length] [C.Complete] [C.ProductLength] [C.Catalytic] [C.Linear ℚ]
    {I Λ : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype Λ]
    {P : PermObj C Λ I} {γ : ℝ} {t : Test C (S × I)}
    {d : Display t P.X (stretch S P.π)},
    P.GoodSep K γ n → t.Live → t.Approx m η → d.Valid →
      d.Accurate P.F (ε * Real.sqrt n)

class RecordEstimate : Prop where
  estimate (S : Type) [Fintype S] [Nonempty S] {K ε : ℝ} (hK : 1 ≤ K) (hε : 0 < ε) :
    ∃ η > 0, ∀ m, ∀ᶠ n in Filter.atTop, Works S K ε η m n

end OAI.NumberTheory.BSD.RADCOM.MRP
