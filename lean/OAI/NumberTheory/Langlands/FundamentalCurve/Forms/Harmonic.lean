module

public import Mathlib.Analysis.Complex.Basic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Null
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Display
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.CAction
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Locally

/-!
# Harmonic sections

`Ω k` is the sheaf of harmonic sections on decorated rings (Paper 2, fc:fm:omega).
`Expr.realize` is the canonical map. `Deco.Small` is smallness on sequences.

Specifically, `Ω` is the associated sheaf of expressions modulo nullity, with
scalar action specified on expressions. We avoid fixing a particular model of
sheafification: we use the mapping property of being locally hit on every section
and being injective (after quotient by nullity) on every ring. For modularity,
`HaveOmega` here specifies that property.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms

open CategoryTheory Opposite Sites

abbrev Complexes (R : Type) [CommRing R] := C(PrimeSpectrum R, ℂ)

/-- Real-valued coefficients as complex coefficients. -/
def toComplex {R : Type} [CommRing R] (x : Reals R) : Complexes R :=
  ⟨fun p => x p, Complex.continuous_ofReal.comp x.continuous⟩

variable {k : Type} [Field k] [Points k] {R S T : CommAlgCat.{0} k}

structure HarmonicData (k : Type) [Field k] [Points k] where
  presheaf : (Deco.display k).Testᵒᵖ ⥤ ModuleCat.{1} ℂ
  coeff : CAction presheaf
  fromExpr (X : (Deco.display k).Test) :
    Expr (Deco.obj X) →ₗ[ℝ] presheaf.obj (op X)

structure HarmonicData.Good (H : HarmonicData k) : Prop where
  sheaf : Presheaf.IsSheaf (Deco.display k).J H.presheaf
  natural {X Y} (f : X ⟶ Y) (e : Expr (Deco.obj Y)) :
    H.presheaf.map f.op (H.fromExpr Y e) = H.fromExpr X (Expr.map (Deco.arrow_hom f) e)
  smul {X} (e : Expr (Deco.obj X)) (a : Reals X.base.unop) :
    H.fromExpr X (a • e) = H.coeff.act X (toComplex a) (H.fromExpr X e)
  rotate {X} (e : Expr (Deco.obj X)) :
    H.fromExpr X (Expr.i e) = Complex.I • H.fromExpr X e
  vanish {X} (e : Expr (Deco.obj X)) : H.fromExpr X e = 0 ↔ Null _ e
  hits {X} (x : H.presheaf.obj (op X)) :
    Locally X (fun Y f => ∃ e, H.fromExpr Y e = H.presheaf.map f.op x)

variable (k)

instance : Nonempty (HarmonicData k) := by
  let F := (Functor.const (Deco.display k).Testᵒᵖ).obj
    (ModuleCat.of ℂ PUnit.{2})
  have h (X) : Subsingleton (F.obj X) := inferInstanceAs (Subsingleton PUnit)
  exact ⟨⟨F,
    ⟨fun _ =>
       { toFun := fun _ => 0,
         map_zero' := rfl,
         map_add' := fun _ _ => Subsingleton.elim _ _,
         map_one' := Subsingleton.elim _ _,
         map_mul' := fun _ _ => Subsingleton.elim _ _,
         commutes' := fun _ => Subsingleton.elim _ _ },
      fun _ _ _ => Subsingleton.elim _ _⟩,
    fun _ => 0⟩⟩

/-- Interface assumption for availability of the sheafification. -/
class HaveOmega : Prop where
  exists_good : ∃ H : HarmonicData k, H.Good

@[no_expose] def harmonicData : HarmonicData k :=
  Classical.epsilon HarmonicData.Good

theorem harmonicData_good [HaveOmega k] : (harmonicData k).Good :=
  Classical.epsilon_spec (HaveOmega.exists_good (k := k))

/-- The harmonic sheaf. -/
def Ω : (Deco.display k).Testᵒᵖ ⥤ ModuleCat.{1} ℂ :=
  (harmonicData k).presheaf

/-- Continuous coefficients acting on the harmonic sheaf. -/
def ΩAction : CAction (Ω k) := (harmonicData k).coeff

theorem isSheaf_omega [HaveOmega k] : Presheaf.IsSheaf (Deco.display k).J (Ω k) :=
  (harmonicData_good k).sheaf

variable {k}
variable {d : Deco R} {d' : Deco S} {d'' : Deco T} {f : R ⟶ S} {g : S ⟶ T}

/-- Sections over a decorated ring. -/
abbrev Deco.O (d : Deco R) := (Ω k).obj (op d.test)

/-- Continuous coefficients. -/
def Deco.act (d : Deco R) : Complexes R →ₐ[ℂ] Module.End ℂ d.O :=
  (ΩAction k).act d.test

/-- Map to sections. -/
def Expr.realize : Expr d →ₗ[ℝ] d.O :=
  (harmonicData k).fromExpr d.test

/-- Pullback of sections. -/
def Deco.Hom.omap (hf : d.Hom d' f) : d.O →ₗ[ℂ] d'.O :=
  ((Ω k).map hf.arrow.op).hom

/-- Restrict sections. -/
def Deco.ores (d : Deco R) (x : R) : d.O →ₗ[ℂ] (d.push (toAway R x)).O :=
  (d.hom_push _).omap

/-- Small data at the test itself. -/
def Deco.Tiny (d : Deco R) (x : ℕ → d.O) : Prop :=
  ∃ b : Budget R, b.Valid d ∧ ∃ (N : ℕ) (t : ℕ → ℝ),
    Filter.Tendsto t Filter.atTop (nhds 0) ∧ ∀ n,
      ∃ p : Page d b N (t n),
        ∀ i, d.ores (p.x i) (x n) = Expr.realize (p.e i)

/-- Smallness of sequences: small data locally (one cover for the sequence). -/
def Deco.Small (d : Deco R) (x : ℕ → d.O) : Prop :=
  Locally d.test fun Y f =>
    (Deco.obj Y).Tiny (fun n => (Ω k).map f.op (x n))

namespace Deco

@[simp]
theorem omap_id (d : Deco R) (x) : d.hom_id.omap x = x :=
  ConcreteCategory.congr_hom ((Ω k).map_id _) x

theorem Hom.omap_comp (hf : d.Hom d' f) (hg : d'.Hom d'' g) (x) :
    (hf.comp hg).omap x = hg.omap (hf.omap x) :=
  ConcreteCategory.congr_hom ((Ω k).map_comp hf.arrow.op hg.arrow.op) x

theorem Hom.omap_act (hf : d.Hom d' f) (a : Complexes R) (x) :
    hf.omap (d.act a x) = d'.act (a.comp (spaceMap f.op)) (hf.omap x) :=
  (ΩAction k).natural hf.arrow a x

theorem Hom.ores_omap (hf : d.Hom d' f) (y : R) (x) :
    d'.ores (f y) (hf.omap x) = (hf.away y).omap (d.ores y x) := by
  rw [ores, ores, ← Hom.omap_comp, ← Hom.omap_comp]
  congr 2
  exact (toAway_awayMap f y).symm

variable [HaveOmega k]

theorem Hom.omap_realize (hf : d.Hom d' f) (e : Expr d) :
    hf.omap (Expr.realize e) = Expr.realize (Expr.map hf e) :=
  (harmonicData_good k).natural hf.arrow e

theorem ores_realize (d : Deco R) (x) (e : Expr d) :
    d.ores x (Expr.realize e) = Expr.realize (Expr.restrict e x) :=
  (d.hom_push _).omap_realize e

end Deco

variable [HaveOmega k]

theorem Expr.realize_eq_zero (e : Expr d) : realize e = 0 ↔ Null d e :=
  (harmonicData_good k).vanish (X := d.test) e

theorem Expr.realize_smul (e : Expr d) (a : Reals R) :
    realize (a • e) = d.act (toComplex a) (realize e) :=
  (harmonicData_good k).smul (X := d.test) e a

theorem Expr.realize_i (e : Expr d) :
    realize (i e) = Complex.I • realize e :=
  (harmonicData_good k).rotate (X := d.test) e

theorem omega_locally (x : d.O) :
    Locally d.test (fun Y f =>
      ∃ e : Expr (Deco.obj Y), Expr.realize e = (Ω k).map f.op x) :=
  (harmonicData_good k).hits x

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms
