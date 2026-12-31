module

public import OAI.NumberTheory.Langlands.BlochKato.ArtGeometry.Rule
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Moment
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.TheoryScale

/-!
# Wiring cohomologies and representations

`Setting` packages the theory over the geometric field, together with
the identifications of cohomology representations. `Setup`: a setting
for each prime. It gives a `Rule` for acting by Chern terms.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.ArtGeometry

open _root_.CategoryTheory AG Space AlgebraicGeometry.Langlands.EtaleTheory HTheory

set_option autoImplicit false

variable {F : Type} [Field F]

/-- Geometric fibre. -/
abbrev Piece.geo (x : Piece F) : Over (spec (AlgClosure F)) :=
  Over.mk (pb.snd x.X.hom (sp (algebraMap F (AlgClosure F))))

abbrev Piece.base (x : Piece F) : x.geo.left ⟶ x.X.left :=
  pb.fst ..

lemma Piece.geo_spd [ProjectiveFacts F] (x : Piece F) : SPD x.geo x.d :=
  x.spd.change (pb.isPullback ..)

lemma Piece.base_eq (x : Piece F) :
    x.base ≫ x.X.hom = x.geo.hom ≫ sp (algebraMap F (AlgClosure F)) := pb.condition ..

variable {x y : Piece F}

/-- Product projection. -/
def boxBase (x y : Piece F) : (Box x.geo y.geo).left ⟶ (Box x.X y.X).left :=
  pb.lift (leftProj.left ≫ x.base) (rightProj.left ≫ y.base)
    (by
      rw [Category.assoc,Category.assoc,x.base_eq,y.base_eq,
        ← Category.assoc,← Category.assoc]
      exact congrArg (· ≫ sp _) (boxSq x.geo y.geo).w)

def Wire.batch (w : Wire x y) : QC (Box x.geo y.geo).left :=
  (QC.pull (boxBase x y)).obj w.V

lemma Wire.batch_rank (w : Wire x y) : w.batch.HasRank w.r :=
  w.rank.pull _

variable {R : Type} [Field R]

def Wire.kernel (w : Wire x y) (T : HTheory (AlgClosure F) R) :=
  T.ch _ w.batch w.r w.a

/-- Operator between the indicated degrees. -/
def Wire.apply (w : Wire x y) (T : HTheory (AlgClosure F) R) :
    T.H x.geo x.i →ₗ[R] T.H y.geo y.i :=
  T.opr _ _ x.d _ _ _ (w.kernel T)

variable [NumberField F] [Cohomology] [FiniteDimensionality]

abbrev Piece.untwisted (x : Piece F) (p : ℕ) [Fact p.Prime] (i : ℕ) :
    FRep ℚ_[p] (AbsGal F) :=
  x.var.realization p i (AlgClosure F)

variable (F) in
structure Setting (p : ℕ) [Fact p.Prime] where
  T : HTheory (AlgClosure F) ℚ_[p]
  iso (x : Piece F) (i : ℕ) : (x.untwisted p i) ≃ₗ[ℚ_[p]] T.H x.geo i
  gal (x : Piece F) (g : AbsGal F) : (T.H x.geo).Hom (T.H x.geo)
  intertwine (x : Piece F) (g : AbsGal F) (i : ℕ) (z) :
    iso x i ((x.untwisted p i).ρ g z) = gal x g i (iso x i z)

variable (F) in
abbrev Setup := ∀ p : ℕ, ∀ [Fact p.Prime], Setting F p

namespace Setting

open ArithmeticGeometry.Langlands

variable {p : ℕ} [Fact p.Prime] (s : Setting F p)

abbrev here (x : Piece F) : (x.rep p) ≃ₗ[ℚ_[p]] s.T.H x.geo x.i :=
  s.iso x x.i

def act (w : Wire x y) : x.rep p →ₗ[ℚ_[p]] y.rep p :=
  (s.here y).symm.toLinearMap ∘ₗ w.apply s.T ∘ₗ (s.here x).toLinearMap

lemma here_act (w : Wire x y) (z) :
    s.here y (s.act w z) = w.apply s.T (s.here x z) :=
  (s.here y).apply_symm_apply _

lemma here_rho (x : Piece F) (g : AbsGal F) (z) :
    s.here x ((x.rep p).ρ g z) = cycloQ F p g ^ x.j • s.gal x g x.i (s.here x z) := by
  change s.iso x x.i (cycloPowOver F p ℚ_[p] x.j g • (x.untwisted p x.i).ρ g z) = _
  rw [map_smul,s.intertwine,cycloPowOver_apply']
  simp [here]

def alt (w : Wire x y) (u : Wire y x) (g : AbsGal F) : ℚ_[p] :=
  s.T.alternating x.geo y.geo x.d y.d (w.kernel _) (u.kernel _) (s.gal x g)

structure GalLaws : Prop where
  integral (x : Piece F) (g : AbsGal F) :
    ScaleIntegral s.T s.T (.of (s.gal x g)) x.d (((cycloQ F p g)⁻¹)^x.d)
  line (x : Piece F) : ∃ l, IsHyperplane x.geo l ∧ ∀ g,
    s.gal x g _ (s.T.c _ l) = (cycloQ F p g)⁻¹ • s.T.c _ l
  box {x y : Piece F} (w : Wire x y) (g : AbsGal F) :
    ∃ a, TensorTransport s.T s.T (.of (s.gal x g)) (.of (s.gal y g)) a ∧
      a _ (w.kernel s.T) = ((cycloQ F p g)⁻¹)^w.a • w.kernel s.T

end Setting

namespace Setup

variable (S : Setup F)

def rule : Rule F where
  act p _ := (S p).act

open Filter

structure Facts : Prop where
  numerical (p : ℕ) [Fact p.Prime] : (S p).T.Numerical
  hr (p : ℕ) [Fact p.Prime] [Algebra ℚ_[p] ℂ] : ((S p).T.baseChange ℂ).HR
  action (p : ℕ) [Fact p.Prime] : (S p).GalLaws
  alt (p p' : ℕ) [Fact p.Prime] [Fact p'.Prime]
    {x y : Piece F} (w : Wire x y) (u : Wire y x) :
    ∀ᶠ v : FinPlace F in cofinite, ∀ n : ℕ, 0 < n → ∃ r : ℚ,
      (S p).alt w u (v.gFrob ^ n) = r ∧ (S p').alt w u (v.gFrob ^ n) = r

end Setup

end OAI.NumberTheory.Langlands.BlochKato.ArtGeometry
