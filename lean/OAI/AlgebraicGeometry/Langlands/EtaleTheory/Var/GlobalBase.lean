module
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.Separated

/-!
# Base change of smooth proper varieties

`change` is pullback to the new ring. We generally also allow any
choice of model (`BaseOver`), so composites as well as direct
changes of base are treated uniformly.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var

open CategoryTheory NumberTheory.Langlands.AG Space

set_option autoImplicit false

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

lemma fp (X : Var R) : FinitePresentation X.obj.hom :=
  ⟨X.smooth.locallyFinitePresentation, X.proper.finiteType.quasiCompact,
    X.proper.separated.quasiSeparated⟩

lemma qcSep (X : Var R) : QcSepScheme X.obj.left :=
  .of_base X.smooth.representable X.proper.finiteType.quasiCompact X.proper.separated

lemma base_ok (X : Var R) {Y : Space ℤ} {u : spec S ⟶ spec R}
    {a : Y ⟶ X.obj.left} {b : Y ⟶ spec S}
    (sq : IsPullback a b X.obj.hom u) :
    Smooth b ∧ Proper b :=
  ⟨X.smooth.base sq,
    ⟨⟨X.proper.finiteType.locallyFiniteType.base sq,
      X.proper.finiteType.quasiCompact.base sq⟩,
      X.proper.separated.base sq,
      Relative.base X.proper.universallyClosed sq⟩⟩

@[ext] structure BaseOver (X : Var R) (f : R →+* S) (Y : Var S) where
  top : Y.obj.left ⟶ X.obj.left
  sq : IsPullback top Y.obj.hom X.obj.hom (sp f)

/-- Base change using the standard pullback. -/
def change (X : Var R) (f : R →+* S) : Var S where
  obj := Over.mk (pb.snd X.obj.hom (sp f))
  smooth := (X.base_ok (pb.isPullback ..)).1
  proper := (X.base_ok (pb.isPullback ..)).2

def changeOver (X : Var R) (f : R →+* S) : X.BaseOver f (X.change f) :=
  ⟨pb.fst _ _, pb.isPullback _ _⟩

namespace BaseOver

variable {X : Var R} {Y : Var S} {Z : Var T}
  {f : R →+* S} {u : S →+* T} (b : X.BaseOver f Y)

def same (X : Var R) : X.BaseOver (RingHom.id _) X :=
  ⟨𝟙 _, .of_id_fst⟩

def trans (c : Y.BaseOver u Z) : X.BaseOver (u.comp f) Z :=
  ⟨c.top ≫ b.top, c.sq.paste_horiz b.sq⟩

/-- Base change of an endomorphism. -/
def lift (g : End X.obj) : End Y.obj :=
  Over.homMk (b.sq.lift (b.top ≫ g.left) Y.obj.hom (by
    rw [Category.assoc, Over.w, b.sq.w])) (b.sq.lift_snd ..)

lemma lift_top (g) : (b.lift g).left ≫ b.top = b.top ≫ g.left :=
  b.sq.lift_fst ..

lemma factor {v : R →+* T} (d : X.BaseOver v Z) (e : u.comp f = v) :
    ∃ c : Y.BaseOver u Z, c.top ≫ b.top = d.top := by
  subst v
  refine ⟨⟨b.sq.lift d.top (Z.obj.hom ≫ sp u) d.sq.w,
    .of_right ?_ (b.sq.lift_snd ..) b.sq⟩, b.sq.lift_fst ..⟩
  erw [b.sq.lift_fst]
  exact d.sq

lemma factor_end {v : R →+* T} (d : X.BaseOver v Z) (e : u.comp f = v)
    (g : End X.obj) (k : End Z.obj)
    (hg : k.left ≫ d.top = d.top ≫ g.left) :
    ∃ c : Y.BaseOver u Z, k.left ≫ c.top = c.top ≫ (b.lift g).left := by
  obtain ⟨c,h⟩ := b.factor d e
  refine ⟨c,b.sq.hom_ext ?_ ?_⟩
  · rw [Category.assoc, h, hg, Category.assoc, b.lift_top, ← Category.assoc, h]
  · rw [Category.assoc, Category.assoc, Over.w, c.sq.w, ← Category.assoc, Over.w]

end BaseOver

/-! ### Finite type stages and descent of an endomorphism -/

variable {K : Type} [Field K]

/-- Stages inside an ambient field. -/
def Stage (K : Type) [Field K] := {R : Subalgebra ℤ K // R.FG}

namespace Stage

abbrev alg (R : Stage K) := R.val

instance : PartialOrder (Stage K) := inferInstanceAs (PartialOrder (Subtype _))

instance : CoeSort (Stage K) Type := ⟨fun R => ↥R.alg⟩

abbrev inc (R : Stage K) : R →+* K := R.alg.val.toRingHom

abbrev up {R S : Stage K} (h : R ≤ S) : R →+* S :=
  (Subalgebra.inclusion h).toRingHom

instance : Nonempty (Stage K) := ⟨⟨⊥,Subalgebra.fg_bot⟩⟩

instance : IsDirectedOrder (Stage K) :=
  ⟨fun R S => ⟨⟨_,R.property.sup S.property⟩,
    (le_sup_left : R.alg ≤ _), (le_sup_right : S.alg ≤ _)⟩⟩

instance (R : Stage K) : Algebra.FiniteType ℤ R :=
  R.alg.fg_iff_finiteType.mp R.property

instance (R : Stage K) : IsNoetherianRing R :=
  Algebra.FiniteType.isNoetherianRing ℤ R

lemma contains (x : K) : ∃ R : Stage K, x ∈ R.alg :=
  ⟨⟨Algebra.adjoin ℤ {x}, Subalgebra.fg_def.mpr
    ⟨_,Set.finite_singleton _,rfl⟩⟩, Algebra.subset_adjoin rfl⟩

lemma invert {R : Stage K} {x : R} (hx : x ≠ 0) :
    ∃ (S : Stage K) (h : R ≤ S), IsUnit (up h x) := by
  obtain ⟨R', hx'⟩ := contains (x : K)⁻¹
  obtain ⟨S,h,h'⟩ := exists_ge_ge R R'
  refine ⟨S,h,isUnit_iff_exists_inv.mpr ⟨⟨_,h' hx'⟩,?_⟩⟩
  exact Subtype.ext (mul_inv_cancel₀ (show (x : K) ≠ 0 from fun e => hx (Subtype.ext e)))

end Stage

/-- Descent datum to a finite type stage. -/
structure Model (X : Var K) (g : End X.obj) (R : Stage K) where
  var : Var R
  endo : End var.obj
  over : var.BaseOver R.inc X
  commute : g.left ≫ over.top = over.top ≫ endo.left

lemma Model.rise {X : Var K} {g : End X.obj} {R S : Stage K}
    (m : Model X g R) (h : R ≤ S) :
    ∃ m' : Model X g S, Nonempty (m.var.BaseOver (Stage.up h) m'.var) := by
  let b := m.var.changeOver (Stage.up h)
  obtain ⟨c,hc⟩ := b.factor_end m.over
    (show S.inc.comp (Stage.up h) = R.inc from rfl) m.endo g m.commute
  exact ⟨⟨_,_,c,hc⟩,⟨b⟩⟩

/-- Spreading out of smooth proper varieties and their endomorphisms,
as needed for global applications. -/
class Spread : Prop where
  model {K : Type} [Field K] (X : Var K) (g : End X.obj) :
    ∃ R, Nonempty (Model X g R)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var
