module

public import OAI.NumberTheory.Langlands.BlochKato.ArtGeometry.RulePolar
import OAI.NumberTheory.Langlands.CoefficientComparison
import OAI.NumberTheory.Langlands.FinPlace.Residue
import OAI.ArithmeticGeometry.Langlands.PEmbeddingSurjective

/-!
# Single-place certification of a matrix projector from complex conjugacy
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.ArtGeometry

open _root_.CategoryTheory AG Space AlgebraicGeometry.Langlands.EtaleTheory HTheory

set_option autoImplicit false


namespace Cut

variable {k G H : Type} [Field k] [Group G] [Group H]
  {X Y : FRep k G} (c : Cut H X)

lemma projector_iff :
    c.Projector ↔ c.e * c.e = c.e ∧ c.e * c.op 1 * c.e = c.e ∧
      ∀ h j, c.e * c.op (h*j) * c.e = c.e * c.op h * c.e * c.op j * c.e :=
  ⟨fun p => ⟨LinearMap.ext p.idem, LinearMap.ext p.one, fun h j => LinearMap.ext (p.mul h j)⟩,
    fun ⟨a,b,d⟩ => ⟨LinearMap.congr_fun a, LinearMap.congr_fun b,
      fun h j => LinearMap.congr_fun (d h j)⟩⟩

variable (L : Type) [Field L] [Algebra k L]

omit [Group H] in
def extend : Cut H (X.baseChange L) :=
  ⟨c.e.baseChange L, fun h => (c.op h).baseChange L⟩

lemma extend_projector :
    (c.extend L).Projector ↔ c.Projector := by
  let f : Module.End k X → Module.End L (X.baseChange L) := LinearMap.baseChange L
  have hi : Function.Injective f := LinearMap.baseChangeHom_injective ..
  have hm (x y) : f (x * y) = f x * f y := LinearMap.baseChange_mul x y
  rw [projector_iff,projector_iff,show c.extend L = ⟨f c.e, fun h => f (c.op h)⟩ from rfl]
  simp only [← hm, hi.eq_iff]

variable {c} {d : Cut H Y}

lemma Projector.transfer (p : c.Projector) (f : X ≃ₗ[k] Y)
    (he : ∀ z, f (c.e z) = d.e (f z))
    (ho : ∀ h z, f (c.op h z) = d.op h (f z)) :
    d.Projector where
  idem z := by obtain ⟨w,rfl⟩ := f.surjective z; rw [← he, ← he, p.idem]
  one z := by
    obtain ⟨w,rfl⟩ := f.surjective z
    simp only [← he, ← ho, p.one]
  mul h j z := by
    obtain ⟨w,rfl⟩ := f.surjective z
    simp only [← he, ← ho, p.mul h j]

end Cut

namespace Rule

open ArithmeticGeometry.Langlands

variable {F : Type} [Field F] [NumberField F] [Cohomology] [FiniteDimensionality]

def Conjugate (R : Rule F) : Prop :=
  ∀ (p q : ℕ) [Fact p.Prime] [Fact q.Prime] [Algebra ℚ_[p] ℂ] [Algebra ℚ_[q] ℂ],
    ∃ f : ∀ x : Piece F, (x.rep p).baseChange ℂ ≃ₗ[ℂ] (x.rep q).baseChange ℂ,
      ∀ {x y} (u : Wire x y) z,
        f y ((R.act p u).baseChange ℂ z) = (R.act q u).baseChange ℂ (f x z)

variable {E : Type} [Field E] [NumberField E]

omit [Cohomology] [FiniteDimensionality] in
lemma embedding (e : E →+* ℂ) (v : FinPlace E) :
    ∃ f : v.Comp →+* ℂ, ∀ z, f (algebraMap _ _ z) = e z := by
  obtain ⟨τ⟩ : Nonempty (PEmbedding v.p.val v.Comp) :=
    PEmbedding.nonempty_iff.mpr (by rw [v.resChar_comp])
  have : Countable E := (Module.finBasis ℚ E).equivFun.injective.countable
  obtain ⟨i,hi⟩ := exists_padic_complex_comparison (τ.val.comp (algebraMap _ _)) e
  exact ⟨i.toRingHom.comp τ.val, hi⟩

variable {R : Rule F} {ι : Type} {v w : FinPlace E}

lemma Conjugate.eval [Algebra v.Comp ℂ] [Algebra ℚ_[v.p.val] ℂ]
    [IsScalarTower ℚ_[v.p.val] v.Comp ℂ]
    [Algebra w.Comp ℂ] [Algebra ℚ_[w.p.val] ℂ]
    [IsScalarTower ℚ_[w.p.val] w.Comp ℂ] (hc : R.Conjugate)
    (eqn : ∀ a : E, algebraMap v.Comp ℂ (algebraMap _ _ a) =
      algebraMap w.Comp ℂ (algebraMap _ _ a))
    [Finite ι] (x : ι → Piece F) :
    ∃ g : (ambient v x).baseChange ℂ ≃ₗ[ℂ] (ambient w x).baseChange ℂ,
      ∀ m : Matrices E x, ∀ z,
        g ((R.eval v m).baseChange ℂ z) = (R.eval w m).baseChange ℂ (g z) := by
  let := Fintype.ofFinite ι
  obtain ⟨f,hf⟩ := hc v.p.val w.p.val
  let g := parts v x ≪≫ₗ LinearEquiv.piCongrRight (fun i => f (x i)) ≪≫ₗ (parts w x).symm
  have hg z i : parts w x (g z) i = f (x i) (parts v x z i) := by simp [g]
  refine ⟨g, fun m => ?_⟩
  induction m with
  | nil => simp [eval_nil]
  | cons e _ ih =>
    intro z
    simp only [eval_cons,LinearMap.baseChange_add,LinearMap.baseChange_smul,
      LinearMap.add_apply,LinearMap.smul_apply,map_add,ih]
    rw [← algebraMap_smul ℂ, ← algebraMap_smul (R := w.Comp) ℂ, map_smul, eqn]
    congr 2
    apply (parts w x).injective
    funext i
    rw [hg]
    by_cases hi : i = e.t
    · subst i
      rw [part_action v x e.t e.s (R.block _ e) (R.act _ e.wire) (fun _ => proj_insert ..),
          part_action w x e.t e.s (R.block _ e) (R.act _ e.wire) (fun _ => proj_insert ..),
          hg]
      exact hf _ _
    · rw [part_action v x i e.s (R.block _ e) 0 (fun _ => proj_insert_ne _ _ hi _),
          part_action w x i e.s (R.block _ e) 0 (fun _ => proj_insert_ne _ _ hi _)]
      simp

theorem Conjugate.projector (hc : R.Conjugate)
    {H : Type} [Group H] [Finite ι] {x : ι → Piece F} {M : SystemData E H x}
    (h : (R.cut v M).Projector) : R.Projector M := by
  intro w
  let e : E →ₐ[ℚ] ℂ := IsAlgClosed.lift
  obtain ⟨a,ha⟩ := embedding e.toRingHom v
  obtain ⟨b,hb⟩ := embedding e.toRingHom w
  let := a.toAlgebra
  let := b.toAlgebra
  let := (a.comp (algebraMap ℚ_[v.p.val] _)).toAlgebra
  let := (b.comp (algebraMap ℚ_[w.p.val] _)).toAlgebra
  have : IsScalarTower ℚ_[v.p.val] v.Comp ℂ := .of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower ℚ_[w.p.val] w.Comp ℂ := .of_algebraMap_eq (fun _ => rfl)
  obtain ⟨g,hg⟩ := hc.eval (v := v) (w := w) (fun z => (ha z).trans (hb z).symm) x
  exact (Cut.extend_projector _ ℂ).mp
    (((Cut.extend_projector _ ℂ).mpr h).transfer g (hg M.e) (fun h => hg (M.op h)))

end Rule
end OAI.NumberTheory.Langlands.BlochKato.ArtGeometry
