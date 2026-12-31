module

public import OAI.NumberTheory.Langlands.AG.Cup.Stroke
public import OAI.NumberTheory.Langlands.AG.StalkResidue
public import OAI.NumberTheory.Langlands.AG.QC.Line.Frame
import OAI.NumberTheory.Langlands.AG.QC.Line.Frame.FrameMul
import OAI.NumberTheory.Langlands.AG.QC.Line.Frame.FrameTo

/-!
# Values in local rings
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace Cup.Recipe
open Space GD

variable {k : Type} [Field k] {X Y T : Space k} {G : GD X} {H : GD Y}
  {D E : Stroke G} {n : ℤ} {N : ℕ}
variable {A B : CommAlgCat.{0} k} [IsLocalRing A]

open QC

def basis (D : Stroke G) (x : X A) : D.L.val.Frame x :=
  (Line.Frame.nonempty _ _).some

def scalar (D : Stroke G) (x : X A) : A :=
  (basis D x).coeff (D.s.eval x)

lemma scalar_basis (D : Stroke G) {x : X A} (f : D.L.val.Frame x) :
    Associated (scalar D x) (f.coeff (D.s.eval x)) := by
  let e := basis D x
  rw [← e.scale_ratio f, e.coeff_scale]
  exact ⟨_,mul_comm (e.coeff (D.s.eval x)) (↑(e.ratio f)⁻¹ : A)⟩

lemma scalar_map [IsLocalRing B] (D : Stroke G) (φ : A ⟶ B) {x : X A} {y : X B}
    (h : X.map φ x = y) : Associated (scalar D y) (φ (scalar D x)) := by
  let e := basis D x
  change Associated _ (φ (e.coeff (D.s.eval x)))
  rw [← e.coeff_map φ h, D.s.naturality]
  exact scalar_basis _ _

lemma scalar_unit (D : Stroke G) (x : X A) :
    IsUnit (scalar D x) ↔ point x (IsLocalRing.closedPoint A) ∉ D.zeros := by
  rw [D.notMem_zeros, D.s.point_mem_nonvanishing_frame (basis D x)]
  exact IsLocalRing.notMem_maximalIdeal.symm

lemma scalar_ne [IsDomain A] (D : Stroke G) (x : X A) :
    scalar D x ≠ 0 ↔ point x ⊥ ∉ D.zeros := by
  rw [D.notMem_zeros,D.s.point_mem_nonvanishing_frame (basis D x)]
  rfl

lemma scalar_mul (D E : Stroke G) (x : X A) :
    Associated (scalar (D.mul E) x) (scalar D x * scalar E x) := by
  unfold scalar
  rw [ ← (basis D x).coeff_mul (basis E x)]
  exact scalar_basis (D.mul E) ((basis D x).mul (basis E x))

lemma scalar_iso (h : D.Same E) (x : X A) :
    Associated (scalar D x) (scalar E x) := by
  obtain ⟨i,h⟩ := h
  let j : D.L.val.sheaf ≅ E.L.val.sheaf := (EQC.forget G).mapIso i
  let e := basis D x
  have a := scalar_basis E (x := x) (e.transport j)
  rw [← h] at a
  change Associated _ ((e.transport j).coeff (j.hom.app x _)) at a
  rw [(Line.Frame.To.transport e j).coeff] at a
  exact a.symm

lemma scalar_pull (D : Stroke G) {f : Y ⟶ X} (F : Map H G f) (y : Y A) :
    Associated (scalar (D.pull F) y) (scalar D (f.app y)) :=
  scalar_basis (D.pull F) (x := y) ⟨(basis D (f.app y)).coeffL⟩

open IsLocalRing

lemma centered (x : X A) (p : PrimeSpectrum A) : point x p ≤ point x (closedPoint A) :=
  (specializes_closedPoint p).map (continuous_point x)

variable [IsScheme X]

/-- Simultaneous factorization of local domain points with prescribed
center and generic point. -/
lemma centers {x y : X.Pt} (hle : x ≤ y) :
    ∃ ψ : stalk y ⟶ residue x,
      ∀ {A : CommAlgCat.{0} k} [IsDomain A] [IsLocalRing A] (t : X A),
      point t ⊥ = x → point t (closedPoint A) = y →
      ∃ φ : stalk y ⟶ A, X.map φ (stalkPoint y) = t ∧ ∀ a, ψ a = 0 → φ a = 0 := by
  obtain ⟨ψ,e⟩ := (isStalk y).lift (residuePoint x) (by simpa)
  refine ⟨ψ, ?_⟩
  intro B _ _ t hx hy
  obtain ⟨φ,f⟩ := (isStalk y).lift t (fun p ↦ (centered t p).trans_eq hy)
  have : primeMap ψ ⊥ = primeMap φ ⊥ :=
    (isStalk y).embedding.injective (by rw [← point_map, ← point_map,e,f,hx,point_residuePoint])
  exact ⟨φ, f, fun a h ↦ show a ∈ (primeMap φ ⊥).asIdeal by rw [← this]; exact h⟩

open scoped RingTheory

set_option backward.isDefEq.respectTransparency.types false in
lemma local_domain {x y : X.Pt} (hle : x ≤ y) :
    ∃ (A : CommAlgCat.{0} k) (_ : IsDomain A) (_ : IsLocalRing A) (t : X A),
      point t ⊥ = x ∧ point t (closedPoint A) = y := by
  obtain ⟨p,hp⟩ := (range_stalkPoint y).ge hle
  let C := CommAlgCat.of k ((stalk y) ⧸ p.asIdeal)
  let φ : stalk y ⟶ C := CommAlgCat.ofHom (Ideal.Quotient.mkₐ k _)
  have : IsDomain C := by change IsDomain (_ ⧸ p.asIdeal); infer_instance
  have surj : Function.Surjective φ.hom.toRingHom := by
    change Function.Surjective (Ideal.Quotient.mk p.asIdeal)
    exact Ideal.Quotient.mk_surjective
  have : IsLocalRing C := .of_surjective' φ.hom.toRingHom surj
  have a : primeMap φ ⊥ = p := PrimeSpectrum.ext (Ideal.ext fun x ↦ by
    change Ideal.Quotient.mk p.asIdeal x = 0 ↔ _
    exact Ideal.Quotient.eq_zero_iff_mem)
  have b : primeMap φ (closedPoint C) = closedPoint (stalk y) :=
    PrimeSpectrum.ext <| eq_maximalIdeal <|
      Ideal.comap_isMaximal_of_surjective (K := maximalIdeal C)
        φ.hom.toRingHom surj
  exact ⟨C, ‹_›, ‹_›, X.map φ (stalkPoint y), by rw [point_map,a,hp],
    by rw [point_map,b,point_stalkPoint_closed]⟩

end Cup.Recipe
end OAI.NumberTheory.Langlands.AG
