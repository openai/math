module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.TSym
public import OAI.Analysis.Langlands.PSquare.SquareSequence
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Small
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.DecMor
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Global

/-! # Nuclear tensors of harmonic sections -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco

open Analysis.Langlands

open Sites HeckeLFunctions.Lift CategoryTheory

variable {k : Type} [Field k] [Points k] {D E : Display k}
variable {V W : Type*}

section Vector

variable [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
variable {R S : CommAlgCat.{0} k}

variable (d : Deco R) (h : V →ₗ[ℝ] d.O)

/-- Ink an array. -/
def array : (ℕ → Square ℝ V) →ₗ[ℝ] d.TSym :=
  d.tsq.comp (LinearMap.pi (fun j => (Square.map h).comp (LinearMap.proj j)))

theorem array_def (x) : d.array h x = d.tsq (fun j => Square.map h (x j)) := rfl

variable {d h} {d' : Deco S} {f : R ⟶ S}

theorem Hom.tmap_array_map (hf : d.Hom d' f) {h' : W →ₗ[ℝ] d'.O}
    (g : V →ₗ[ℝ] W) (hg : ∀ v, hf.omap (h v) = h' (g v)) (x) :
    hf.tmap (d.array h x) = d'.array h' (fun j => Square.map g (x j)) := by
  rw [array_def, hf.tmap_tsq, array_def]
  congr 1
  funext j
  induction x j using Square.induction_on <;> simp [*]

theorem Hom.tmap_array (hf : d.Hom d' f) {h' : V →ₗ[ℝ] d'.O}
    (hg : ∀ v, hf.omap (h v) = h' v) (x) :
    hf.tmap (d.array h x) = d'.array h' x := by
  simpa using hf.tmap_array_map (h' := h') .id hg x

namespace Family

variable (F : Family D)

/-- Tensor symbol sheaf of a presentation. -/
abbrev tPaper : VP D := decPull (tSheaf k) F

variable (h : V →ₗ[ℝ] Γₘ F.O)

/-- Specialization on an affine test. -/
def atO (X : D.Test) : V →ₗ[ℝ] (F.dec X).O :=
  ((Γₘ.eval X).restrictScalars ℝ).comp h

theorem atO_nat {X Y : D.Test} (f : X ⟶ Y) (v) :
    (F.hom f).omap (F.atO h Y v) = F.atO h X v :=
  (h v).natural f

/-- Read any sequence of tensors in the global sections of the tensor symbol sheaf. -/
def paper : (ℕ → Square ℝ V) →ₗ[ℝ] Γₘ F.tPaper where
  toFun x := Γₘ.mk (fun X => (F.dec X).array (F.atO h X) x)
    (fun f => (F.hom f).tmap_array (F.atO_nat h f) x)
  map_add' _ _ := Γₘ.ext (fun X => map_add ((F.dec X).array _) _ _)
  map_smul' _ _ := Γₘ.ext (fun X => map_smul ((F.dec X).array _) _ _)

theorem paper_app (x X) :
    (F.paper h x).app X = (F.dec X).array (F.atO h X) x := rfl

end Family
end Vector

namespace Family

variable [SeminormedAddCommGroup V] [NormedSpace ℝ V] [SeminormedAddCommGroup W] [NormedSpace ℝ W]
variable (F : Family D) (h : V →ₗ[ℝ] Γₘ F.O)

/-- Extension of the array map to projective symmetric tensors is possible. -/
def HasPatterns : Prop := ∃ b, PSquare.Reads (F.paper h) b

/-- Tensor pairing entry of a projective tensor, when the extension is possible. -/
@[no_expose] def pattern : PSquare ℝ V →ₗ[ℝ] Γₘ F.tPaper :=
  Classical.epsilon (PSquare.Reads (F.paper h))

variable {F h} {t : PSquare ℝ V} {a : ℕ → Square ℝ V}

namespace HasPatterns

variable (p : F.HasPatterns h)
include p

theorem reads : PSquare.Reads (F.paper h) (F.pattern h) := Classical.epsilon_spec p

theorem via (ha : PSquare.Via t a) (X) :
    (F.pattern h t).app X = (F.dec X).array (F.atO h X) a := by
  rw [p.reads ha, paper_app]

theorem algebraic (x X) :
    (F.pattern h (PSquare.algebraic x)).app X =
      (F.dec X).tsq (fun _ => Square.map (F.atO h X) x) :=
  p.via (a := fun _ => x) tendsto_const_nhds X

/-- Naturality on individual tests is enough for all the global comparisons. -/
theorem natural {F' : Family E} {h' : W →ₗ[ℝ] Γₘ F'.O} (p' : F'.HasPatterns h')
    (g : V →L[ℝ] W) {X Y f} (hf : (F.dec X).Hom (F'.dec Y) f)
    (hg : ∀ v, hf.omap (F.atO h X v) = F'.atO h' Y (g v)) (t) :
    hf.tmap ((F.pattern h t).app X) =
      (F'.pattern h' (PSquare.map g t)).app Y := by
  obtain ⟨a,ha⟩ := PSquare.exists_via t
  rw [p.via ha, p'.via (ha.map g)]
  exact hf.tmap_array_map g.toLinearMap hg _

end HasPatterns
end Family
end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco
