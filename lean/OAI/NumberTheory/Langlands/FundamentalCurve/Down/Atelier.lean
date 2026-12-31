module

public import OAI.NumberTheory.Langlands.ProtoAdd.Seg

/-!
# Integral models in multiple directions

This is the data interface we'll use for filling in all-width models
in the alignment theorem. Abstracts degree on intervals in a presentation.

`Atelier G J` is a palette of possible models on objects of G, with real cut
degrees in arbitrary tests j : J. Each test separately has the ProtoAdd
calculus. Interval models exist with the saturation property in all tests
simultaneously. In addition there is a single test `tr` detecting integrality.

Here G is intended to implement *regular* cuts only, i.e. cuts of finite
degree in all tests; not all cuts of an ambient arithmetic.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open scoped Ac

/-- Models and test degrees. See module docstring. -/
structure Atelier (G : Ac.{0}) [Abel G] (J : Type) where
  M : G → Type
  nil : M 0
  plus : {X Y : G} → M X → M Y → M (bip X Y)
  d (j : J) {X : G} (x : M X) (K : Sb X) : ℝ
  tr : J
  d_bot (j) {X} (x : M X) : d j x ⊥ = 0
  d_super (j) {X} (x : M X) (K L : Sb X) :
    d j x K + d j x L ≤ d j x (K ⊔ L) + d j x (K ⊓ L)
  d_plus (j) {X Y} (x : M X) (y : M Y) (K : Sb X) (L : Sb Y) :
    d j (plus x y) (K.prod L) = d j x K + d j y L
  d_swap (j) {X Y} (x : M X) (y : M Y) (K : Sb (bip X Y)) :
    d j (plus y x) ((bip.swap X Y).hom.push K) = d j (plus x y) K
  d_assoc (j) {X Y Z} (x : M X) (y : M Y) (z : M Z) (K : Sb (bip (bip X Y) Z)) :
    d j (plus x (plus y z)) ((bip.assoc X Y Z).hom.push K) = d j (plus (plus x y) z) K
  d_diag (j) {X} (x : M X) : d j x ⊤ ≤ d j (plus x x) (aid X).graph
  detect {X Y} (x : M X) (y : M Y) (f : Mor X Y) :
    d tr x ⊤ ≤ d tr (plus x y) f.graph →
      ∀ j, d j x ⊤ ≤ d j (plus x y) f.graph
  sat {X Y} (x : M X) (q : Sq X Y) :
    ∃ y : M Y, ∀ j,
      d j (plus x y) q.rel = d j x q.hi ∧
      d j (plus x y) q.rel = d j x q.lo + d j y ⊤

namespace Atelier

variable {G : Ac} [Abel G] {J : Type} (S : Atelier G J) (j : J) {X Y Z : G}

/-- View as ProtoAdd. -/
@[instance_reducible] def proto (S : Atelier G J) (j : J) : ProtoAdd G where
  Sym := S.M
  nil := S.nil
  plus := S.plus
  d x K := S.d j x K
  d_ne_top _ _ := EReal.coe_ne_top _
  d_bot x := by rw [S.d_bot]; rfl
  d_top_ne_bot _ := EReal.coe_ne_bot _
  d_super x K L := by
    rw [← EReal.coe_add, ← EReal.coe_add]
    exact EReal.coe_le_coe_iff.mpr (S.d_super ..)
  d_plus x y K L := by rw [S.d_plus, EReal.coe_add]
  d_swap x y K := by rw [S.d_swap]
  d_assoc x y z K := by rw [S.d_assoc]
  d_diag x := EReal.coe_le_coe_iff.mpr (S.d_diag ..)

theorem proto_d (x : S.M X) (K : Sb X) : (S.proto j).d x K = S.d j x K := rfl

/-- Integrality at a test. -/
def Good (x : S.M X) (y : S.M Y) (f : Mor X Y) : Prop :=
  (S.proto j).Intg x y f

/-- Integral in all tests. -/
abbrev Sound (x : S.M X) (y : S.M Y) := S.Good S.tr x y

/-- Saturated model on a subquotient. -/
def span (x : S.M X) (q : Sq X Y) : S.M Y :=
  (S.sat x q).choose

theorem sat_span (x : S.M X) (q : Sq X Y) : (S.proto j).Sat x (S.span x q) q := by
  obtain ⟨h, h'⟩ := (S.sat x q).choose_spec j
  exact ⟨EReal.coe_ne_bot _, congrArg (fun r : ℝ => (r : EReal)) h,
    (congrArg (fun r : ℝ => (r : EReal)) h').trans (EReal.coe_add ..)⟩

theorem saturated : (S.proto j).Saturated :=
  fun x q _ _ => ⟨_, S.sat_span j x q⟩

theorem good_iff (x : S.M X) (y : S.M Y) (f : Mor X Y) :
    S.Good j x y f ↔ S.d j x ⊤ ≤ S.d j (S.plus x y) f.graph :=
  EReal.coe_le_coe_iff

theorem Good.all {S : Atelier G J} {x : S.M X} {y : S.M Y} {f : Mor X Y}
    (h : S.Good S.tr x y f) (j : J) : S.Good j x y f :=
  (S.good_iff ..).mpr (S.detect x y f ((S.good_iff ..).mp h) j)

/-- Saturated inclusion of models, at a test. -/
structure Sub (x : S.M X) (y : S.M Y) (f : Mor X Y) : Prop where
  good : S.Good j x y f
  monic : f.Monic
  degree : S.d j y f.range = S.d j x ⊤

/-- Saturated quotient of models, at a test. -/
structure Qu (x : S.M X) (y : S.M Y) (f : Mor X Y) : Prop where
  good : S.Good j x y f
  epic : f.Epic
  degree : S.d j x ⊤ = S.d j x f.ker + S.d j y ⊤

/-- Saturated SES of models, at a test. -/
structure Short (x : S.M X) (y : S.M Y) (z : S.M Z) (f : Mor X Y) (g : Mor Y Z) : Prop where
  sub : S.Sub j x y f
  qu : S.Qu j y z g
  exact : ExactA f g

end Atelier
end OAI.NumberTheory.Langlands.FundamentalCurve.Down
