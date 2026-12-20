module
public import OAI.NumberTheory.EllipticRank.XTR.BaseSpec
public import OAI.NumberTheory.EllipticRank.XTR.Located
public import OAI.NumberTheory.EllipticRank.XTR.FlagTransfer

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR
open NSA Growth ScaleSeq HX
set_option synthInstance.maxSize 4096

abbrev locPrice := QS 100
abbrev locTier := QS 509999900
abbrev rowCap := Slack 695000000

inductive LocStep : Scale → ℝˢ → Prop
  | two (i : ℕ) (lo : 100 ≤ i) (hi : i ≤ 509999900) : LocStep (QS i) (Q (i+2))

variable {G H : Scale} {κ : HX.Sig G} {C : HX G κ}
variable {κ₂ : HX.Sig H} {E : HX H κ₂}

/-- Extraction of a located cube. -/
def Produces (O : C.Obj) : Prop :=
  ∀ (U : NSA.Obj.{0}) [HFinite U], locTier.Mod (hcard U) →
  ∀ m : Menu U, locTier.Mod (HFinset.card m) →
  ∃ (W : C.Obj) (R : NSA.Obj.{0}) (_ : HFinite R)
    (X : HFinset U → Tape U R → W.Flag),
    Stack O W ∧ (hcard R : ℝˢ) ≤ rowCap ∧
    Located ledgerD locPrice locTier LocStep W m X

/-- Integral-flag prefix sums in fixed stacks. -/
def Writes (O : C.Obj) : Prop :=
  ∀ (W : C.Obj), Stack O W →
  ∀ (I : NSA.Obj.{0}) [Testable I] (n : ℕˢ) (r : ℤˢ), n ≤ iterCap → 0 ≤ r →
    G.Mod r →
  ∀ F : I → ℕˢ → W.Flag, Legal F → (∀ i t, (F i t).ZOn (-r) r) →
  ∃ X : I → ℕˢ → W.Flag, Legal X ∧
    (∀ i t, (X i t).ZOn (-(n*r)) (n*r)) ∧
    (∀ i, X i 0 = 0) ∧
    ∀ i t, t < n → X i (t+1) = X i t + F i t

/-- Vertical token channel. -/
def Carries (O : C.Obj) (P : Recipient E) : Prop :=
  ∀ (W : C.Obj), Stack O W → ¬ ledgerD.Tiny W.dim.val →
  ∀ (I : NSA.Obj.{0}) [Testable I], (hcard I : ℝˢ) ≤ Cloud 685000000 →
  ∀ (r : ℤˢ), 0 ≤ r → ledgerD.Mod r →
  ∀ X : I → W.Flag, Legal X → (∀ i, (X i).ZOn (-r) r) →
  ∃ (V : E.Obj) (ok : V.Sub → Prop) (Y : I → V.Flag),
    P V ok ∧ 0 < V.dim ∧ Legal Y ∧
    (∀ i, (Y i).ZOn (-r) r) ∧
    (∀ i t, ok ((Y i).cut t)) ∧
    ∀ T : Scale, locPrice ≤ T → T ≤ locTier → FlagTransfer T (Q 0) X Y

/-- Intermediate result. -/
structure Fields (O : C.Obj) (P : Recipient E) : Prop where
  coarse : ledgerD ≤ G
  fine : G ≤ H
  produces : Produces O
  writes : Writes O
  carries : Carries O P

end OAI.NumberTheory.RankCircuits.XTR
