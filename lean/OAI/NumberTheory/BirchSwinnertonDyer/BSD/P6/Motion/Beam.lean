module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PCat.Shadow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bimod.Delta
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Stage

/-!
# Motion at all prefix depths

Pro-action version of Ray tests in terms of ordinary additive functors,
by square-zero extension and inverse limits.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion

open CategoryTheory P3.Vol PCat

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [CostCat C] [CostLinear ℝ C]
variable {W : C}

namespace Region

variable (s : Region W)

/-- Hard Arch prefix at depth m*D. -/
abbrev plainAt (X : PCat s.stage) (m : ℕ+) : s.arch.Cat :=
  s.hard.obj ((s.stage.toD.obj X).cut (s.stage.multiple m))

def plainπ (X : PCat s.stage) (m n : ℕ+) :
    s.plainAt X m ⟶ s.plainAt X n :=
  s.hard.map ((s.stage.toD.obj X).cutπ _ _)

lemma static_plainπ (X : PCat s.stage) (m n : ℕ+) :
    (s.static true).map (s.plainπ X m n) = X.pπ m n := rfl

lemma plainAt_one (X : PCat s.stage) : s.plainAt X 1 = s.plain X := rfl

end Region

namespace Ray

/-- Input actions at all bilateral prefixes. -/
structure Beam (R : Ray W) (s : Region W) (X : PCat s.stage) where
  atDepth (m : ℕ+) : R.Act s (s.plainAt X m)
  compat : ∀ {m n}, n ≤ m →
    (R.plain s).Square (atDepth m) (atDepth n) (s.plainπ X m n) (s.plainπ X m n)



variable (R : Ray W) (s : Region W)

/-- The test category of a ray (bilateral). -/
abbrev Target :=
  (R.jet s true).Delta

abbrev cone : s.stage.Bil.Cat ⥤ R.Target s := (R.jet s true).inc

/-- Shadow functor, indexed by the ray and target object. -/
abbrev view (T : R.Target s) : PCat s.stage ⥤ AddCommGrpCat :=
  PCat.Shadow.functor (R.cone s) T

namespace Beam

variable {R s} {X Y Z : PCat s.stage}

/-- At depth D. -/
abbrev «on» (a : R.Beam s X) : R.On s X := a.atDepth 1

lemma π_test (a : R.Beam s X) {m n} (h : n ≤ m) :
    R.Test s true (a.atDepth m) (a.atDepth n) (X.pπ m n) :=
  (R.embed s true).square (a.compat h)

/-- The associated pro-action. -/
def action (a : R.Beam s X) : PAction (R.cone s) X where
  op m := (R.jet s true).edge ((R.embed s true).edge (a.atDepth m))
  compat h := ((R.jet s true).square_iff ..).mp (a.π_test h)

/-- Induced action on shadows. -/
def act (a : R.Beam s X) (T : R.Target s) :
    (R.view s T).obj X ⟶ (R.view s T).obj X :=
  a.action.act T

/-- Bilateral pro-equivariance. -/
def Inter (a : R.Beam s X) (b : R.Beam s Y) (f : X ⟶ Y) : Prop :=
  a.action.Inter b.action f


variable {a : R.Beam s X} {b : R.Beam s Y} {c : R.Beam s Z}
variable {f : X ⟶ Y} {g : Y ⟶ Z}

/-- Ordinary additive detection of pro-equivariance. -/
lemma inter_iff :
    a.Inter b f ↔ ∀ T, a.act T ≫ (R.view s T).map f = (R.view s T).map f ≫ b.act T :=
  PAction.inter_iff

lemma test_iff {m n} :
    R.Test s true (a.atDepth m) (b.atDepth n) (f.pCut m n) ↔
    a.action.InterAt b.action m n f :=
  (R.jet s true).square_iff ..

lemma inter_of_cofinal (h : ∀ m n, ∃ m' ≥ m, ∃ n' ≥ n,
    R.Test s true (a.atDepth m') (b.atDepth n') (f.pCut m' n')) : a.Inter b f :=
  PAction.inter_of_cofinal fun m n => by
    obtain ⟨m',hm,n',hn,ht⟩ := h m n
    exact ⟨_,hm,_,hn,test_iff.mp ht⟩

namespace Inter

lemma test (h : a.Inter b f) {m n} (hs : PStable m n f) :
    R.Test s true (a.atDepth m) (b.atDepth n) (f.pCut m n) :=
  test_iff.mpr (h hs)

protected lemma id (a : R.Beam s X) : a.Inter a (𝟙 _) := PAction.Inter.id _

lemma comp (h : a.Inter b f) (k : b.Inter c g) : a.Inter c (f ≫ g) :=
  PAction.Inter.comp h k


lemma inv (F : X ≅ Y) (h : a.Inter b F.hom) : b.Inter a F.inv :=
  PAction.Inter.inv F h

lemma zero (a : R.Beam s X) (b : R.Beam s Y) : a.Inter b 0 :=
  PAction.Inter.zero ..

lemma add (h : a.Inter b f) {f' : X ⟶ Y} (h' : a.Inter b f') : a.Inter b (f+f') :=
  PAction.Inter.add h h'

lemma neg (h : a.Inter b f) : a.Inter b (-f) := PAction.Inter.neg h

end Inter
end Beam
end Ray
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion
