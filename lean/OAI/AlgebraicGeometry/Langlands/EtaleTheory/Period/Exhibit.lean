module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.Expand
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.DAPI
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Comparison
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.GAlg.PowerSpan

/-! Comparison from a calibrated miniature. -/

public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period

open scoped TensorProduct
open CategoryTheory HTheory

private lemma one_dim {R : Type} [Field R] {A : GAlg R} {t : A 2} (h : GAlg.Tower 2 t) :
    Function.Bijective (fun a : R => a • t) := by
  have ht := h.nonzero (i:=1) (by decide)
  rw [GAlg.pow_first] at ht
  refine ⟨fun a b he => sub_eq_zero.mp ((smul_eq_zero.mp
    (show (a-b) • t = 0 by beta_reduce at he; rw [sub_smul, he, sub_self])).resolve_right ht), fun x => ?_⟩
  let m (i : ℕ) : Submodule R (A i) := match i with
    | 2 => LinearMap.range (LinearMap.toSpanSingleton R _ t)
    | _ => ⊤
  exact h.span m (fun i hi => by
    rcases i with _|_|i
    · trivial
    · rw [GAlg.pow_first]; exact ⟨1,one_smul ..⟩
    · omega) 2 x

namespace Miniature

open NumberTheory.Langlands

variable [PeriodRings] [PeriodRingModel] {p : ℕ} [Fact p.Prime] (m : Miniature p)
variable (r : (E p (origin p).left).Connected) {X Y : PageBase p}

omit [PeriodRings] [PeriodRingModel] in
private lemma same_smul {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]
    {A B : Type} [CommRing A] [Algebra ℚ_[p] A] [CommRing B] [Algebra ℚ_[p] B]
    (f : A →ₐ[ℚ_[p]] B) (a : A) (x : A ⊗[ℚ_[p]] V) :
    same f (a • x) = f a • same f x := by
  induction x with
  | add _ _ hx hy => simp only [map_add,smul_add,hx,hy]
  | tmul => simp only [TensorProduct.smul_tmul',same_tmul,smul_eq_mul,map_mul]

private def finalMap (r : (E p (origin p).left).Connected) (h : SP X) (i) :
    DR.H DR.full X i →ₛₗ[algebraMap (QpBar p) (BdR p)] BdR p ⊗[ℚ_[p]] E p X.left i where
  toFun x := same (includePlus p) (m.whole h i x)
  map_add' := by intros; simp
  map_smul' z x := by
    rw [m.whole_smul r,same_smul]
    rw [IsScalarTower.algebraMap_apply (QpBar p) (BdRPlus p) (BdR p)]
    rfl

private lemma final_natural (hx : SP X) (hy : SP Y) (g : Gp p) (f : Y.left ⟶ X.left)
    (w : f ≫ X.hom = Y.hom ≫ sp g.toRingHom) (i x) :
    TensorProduct.map (BdR.rep (.id _) g) (RAdic.pull etale p f i) (m.finalMap r hx i x) =
      m.finalMap r hy i (DR.map DR.full g.toRingHom f w i x) := by
  change _ = same _ (m.whole _ _ _)
  rw [← m.whole_natural hx]
  exact across_same (includePlus p) (MulSemiringAction.toAlgHom ℚ_[p] (BdR p) g) (J.action g) (includePlus p)
    (BdR.smul_plus g) (RAdic.pull etale p f i) (m.whole hx i x)

variable {d : DR.Chern (QpBar p)} {c : RAdic.Chern (QpBar p) p}

private abbrev basis (d : DR.Chern (QpBar p)) :=
  Function.Bijective (fun a : QpBar p => a • d (line p) (projO _ 2))

private lemma norm (L : (RAdic.theory c).EtaleLaws) (lit : m.Lit c)
    (b : basis d) (h : SP (line p)) :
    ∃ τ, Associated (BdRPlus.t p) τ ∧
      m.whole h 2 (d _ (projO _ 2)) = τ ⊗ₜ c _ (projO _ 2) := by
  have s : Function.Bijective (fun a : ℚ_[p] => a • c (line p) (projO _ 2)) :=
    one_dim (L.lyn.tower L.basic.point)
  obtain ⟨τ,e⟩ := (single s _).2 (m.whole h 2 (d _ (projO _ 2)))
  obtain ⟨x,μ,hm,q⟩ := lit h
  obtain ⟨a,rfl⟩ := b.2 x
  beta_reduce at e q
  rw [← cut_whole,m.whole_smul L.basic.point.1,← e,TensorProduct.smul_tmul',
      smul_eq_mul,J.cut,same_tmul] at q
  exact ⟨τ,assoc_of_calibrate hm a ((single s _).1 q),e.symm⟩

private lemma laws (L : (RAdic.theory c).EtaleLaws) (lit : m.Lit c) (b : basis d) :
    PeriodLaws (DR.theory d) (RAdic.theory c) DR.Fil (cutFil p) (fun {_} h => m.finalMap r h) where
  coeff := coeffFil
  constK x := by
    rw [IsScalarTower.algebraMap_apply _ (BdRPlus p)]
    exact include_mem _
  constR x := by
    rw [IsScalarTower.algebraMap_apply _ (BdRPlus p)]
    exact include_mem _
  one h := by
    have q := m.whole_scalar r h 1
    rw [one_smul,map_one] at q
    change same _ (m.whole _ _ (DR.unit _)) = _
    rw [q,same_tmul,map_one]; rfl
  cup h _ _ _ e x y := by
    change same _ (m.whole _ _ (DR.cup _ _ _ x y)) = _
    erw [whole_cup,same_cup]; rfl
  pull hx hy f i x := by
    refine (m.final_natural r hy hx 1 _ (Over.w f) i x).symm.trans ?_
    change _ = (RAdic.pull etale p f.left i).baseChange (BdR p) (m.finalMap r hy i x)
    rw [map_one]
    rfl
  filtered {X} h {n a x} hx := by
    have := m.finite h n
    exact cut_mem a (x := m.whole h n x) (by erw [cut_whole]; exact m.vanishes a h hx)
  normalize h := by
    obtain ⟨τ,t,e⟩ := m.norm L lit b h
    obtain ⟨n, i, j⟩ := assocInclude t
    refine ⟨_,n,i,j,?_⟩
    change same _ (m.whole h _ (d _ _)) = _
    rw [e,same_tmul]; rfl

lemma bridge [ComparisonAPI] [DR.API]
    (L : (RAdic.theory c).EtaleLaws) (lit : m.Lit c) : Nonempty (Bridge p) := by
  obtain ⟨d,l,b⟩ := DR.API.laws (QpBar p)
  have r := L.basic.point.1
  have q {X} (h : SP X) := ComparisonAPI.comparison l L (m.laws r L lit b) h
  exact ⟨{
    cmp := fun h => m.finalMap r h
    finite := fun h => (q h).finite
    bijective := fun h => (q h).bijective
    filtered_iff := fun h _ => (q h).filtered_iff
    natural := fun hx => m.final_natural r hx
  }⟩

end Miniature
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period
