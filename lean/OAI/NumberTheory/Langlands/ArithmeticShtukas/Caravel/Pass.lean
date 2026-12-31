module

public import OAI.NumberTheory.Langlands.DG.DMap.DMap
import OAI.NumberTheory.Langlands.TriCat.TriAPI
import OAI.NumberTheory.Langlands.DG.DMap.DMapExact
public import OAI.NumberTheory.Langlands.DG.QuiverRep

/-! # Carrying a price, a fee, and an identification -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel

open CategoryTheory

open DG

variable {C D E : TriCat.{0}}
  {P : Price C} {Q : Price D} {R : Price E}
  {u : C → ℝ} {v : D → ℝ} {w : E → ℝ}
  {F : C ⥤ D} {G : D ⥤ E}

/-- Similar to `DMap.Shows` but on ordinary functors; also retains a fee. -/
structure Pass (P : Price C) (u : C → ℝ) (Q : Price D) (v : D → ℝ)
    (F : C ⥤ D) : Prop where
  exact : C.Exact F
  charge (X) : Q.Z (F.obj X) = P.Z X
  high ⦃p X⦄ : P.High p X → Q.High p (F.obj X)
  low ⦃p X⦄ : P.Low p X → Q.Low p (F.obj X)
  fee (X) : v (F.obj X) = u X

theorem Pass.shows {C D : DGCat.{0}} [Stable C] [Stable D]
    {P : Price C.triCat} {Q : Price D.triCat}
    {u : C.Obj → ℝ} {v : D.Obj → ℝ} {h : C ⟶ D}
    (p : h.Shows P Q 1) (fee : ∀ X, v (h.obj X) = u X) :
    Pass P u Q v h.h :=
  ⟨h.exact, fun X => by simpa only [Complex.ofReal_one, one_mul] using p.charge X,
    p.high, p.low, fee⟩

theorem Pass.refl (P : Price C) (u : C → ℝ) : Pass P u P u (𝟭 _) :=
  ⟨C.exact_id, fun _ => rfl, fun _ _ h => h, fun _ _ h => h, fun _ => rfl⟩

theorem Pass.trans (a : Pass P u Q v F) (b : Pass Q v R w G) :
    Pass P u R w (F ⋙ G) :=
  ⟨a.exact.comp b.exact, fun X => (b.charge _).trans (a.charge X),
    fun _ _ h => b.high (a.high h), fun _ _ h => b.low (a.low h),
    fun X => (b.fee _).trans (a.fee X)⟩

variable {J : Graph} {X : J.Rep C} {Y : J.Rep D} {Z : J.Rep E}

/-- Keep track of the representation, up to iso. -/
def Links (P : Price C) (u : C → ℝ) (X : J.Rep C)
    (Q : Price D) (v : D → ℝ) (Y : J.Rep D) : Prop :=
  ∃ F, Pass P u Q v F ∧ Nonempty (X.post F ≅ Y)

theorem Links.refl (P : Price C) (u : C → ℝ) (X : J.Rep C) :
    Links P u X P u X :=
  ⟨_, Pass.refl .., ⟨Iso.refl X⟩⟩

theorem Links.trans : Links P u X Q v Y → Links Q v Y R w Z → Links P u X R w Z := by
  rintro ⟨F, a, e⟩ ⟨G, b, i⟩
  exact ⟨_, a.trans b, ⟨Graph.Rep.isoPost e.some G ≪≫ i.some⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel
