module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Small
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Global

/-! # Global harmonic sections and comparison -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Family

open Sites CategoryTheory

variable {k : Type} [Field k] [Points k] {D E E' : Display k}
variable {U : Family D} {V : Family E} {W : Family E'}
variable {F : DisplayMap E D} {G : DisplayMap E' E}

/-- Smallness of a sequence of sections (convergence to zero). -/
def GlobalSmall (U : Family D) (x : ℕ → Γₘ U.O) : Prop :=
  ∀ X, (U.dec X).Small (fun n => (x n).app X)

/-- Convergence of a sequence of sections. -/
def Converges (U : Family D) (x : ℕ → Γₘ U.O) (y : Γₘ U.O) : Prop :=
  U.GlobalSmall (fun n => x n - y)

namespace Mapping

/-- Pull on sections. -/
def gpull (h : U.Mapping V F) : Γₘ U.O →ₗ[ℂ] Γₘ V.O :=
  (Γₘ.map h.pull).comp (Γₘ.res _)

theorem gpull_app (h : U.Mapping V F) (x X) :
    (h.gpull x).app X = (h X).omap (x.app (F.obj X)) := rfl

omit [Points k] in
/-- Compose family comparisons. -/
theorem thenMap (h : U.Mapping V F) (h' : V.Mapping W G) :
    U.Mapping W (G.comp F) := fun X => (h _).comp (h' X)

theorem gpull_id (h : U.Mapping U (.id D)) (x) : h.gpull x = x :=
  Γₘ.ext fun X => omap_id (U.dec X) _

theorem gpull_comp (h : U.Mapping V F) (h' : V.Mapping W G) (x) :
    h'.gpull (h.gpull x) = (h.thenMap h').gpull x :=
  Γₘ.ext fun X => ((h _).omap_comp (h' X) _).symm

/-- Pullbacks agree across arrows over base identities. -/
theorem gpull_arrow {F' : DisplayMap E D} (h : U.Mapping V F) (h' : U.Mapping V F')
    (a : ∀ X, F.obj X ⟶ F'.obj X) (ha : ∀ X, baseMap (a X) = 𝟙 _) (x) :
    h.gpull x = h'.gpull x := by
  refine Γₘ.ext (fun X => ?_)
  have e : ((U.hom (a X)).comp (h X)).omap = (h' X).omap := by
    congr 1
    rw [Category.comp_id]
    exact congrArg Quiver.Hom.unop (ha X)
  rw [gpull_app, gpull_app, ← x.natural (a X), ← e, Hom.omap_comp]
  rfl

theorem gpull_small (h : U.Mapping V F) {x} (hx : U.GlobalSmall x) :
    V.GlobalSmall (fun i => h.gpull (x i)) :=
  fun X => (hx _).map (h X)

end Mapping

theorem globalSmall_iff {X} (reach : ∀ Y : D.Test, Nonempty (Y ⟶ X)) {x : ℕ → Γₘ U.O} :
    U.GlobalSmall x ↔ (U.dec X).Small (fun n => (x n).app X) := by
  refine ⟨fun h => h X, fun h Y => ?_⟩
  obtain ⟨f⟩ := reach Y
  simp only [← (x _).natural f]
  exact h.map (U.hom f)

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Family
