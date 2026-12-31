module

public import OAI.NumberTheory.Langlands.ED.Rect
public import OAI.NumberTheory.Langlands.ED.SquareLaw.Interpolation
import OAI.NumberTheory.Langlands.ED.WidthReal
import OAI.NumberTheory.Langlands.ED.Width.WidthCone

/-! # From the square law to the rectangular law -/

public section

namespace OAI.NumberTheory.Langlands.ED

open Filter
open scoped ComplexConjugate

variable {d : Type} {P Q : Matrix d d ℂ → ℂ}

theorem Poly.ext_rank_one (hp : Poly P) (hq : Poly Q)
    (h : ∀ x, P (dir x x) = Q (dir x x))
    (x y : d → ℂ) : P (dir x y) = Q (dir x y) := by
  let a := (1/2 : ℂ) • (x + y)
  let b := (-Complex.I / 2) • (x - y)
  have hx : a + Complex.I • b = x := by
    unfold a b
    rw [smul_smul, show Complex.I * (-Complex.I / 2) = (1/2 : ℂ) by
      linear_combination - Complex.I_mul_I / 2]
    module
  have hy : a + conj Complex.I • b = y := by
    unfold a b
    rw [smul_smul, Complex.conj_I, show -Complex.I * (-Complex.I / 2) = (-1/2 : ℂ) by
      linear_combination Complex.I_mul_I / 2]
    module
  have hf : PolyMap (fun z : ℂ => dir (a + z • b) (a + conj z • b)) := by
    simp only [dir_add_left, dir_add_right, dir_smul_left, dir_smul_right, starRingEnd_self_apply]
    exact .add (.add (.const _) (.smul .id (.const _))) (.smul .id
      (.add (.const _) (.smul .id (.const _))))
  rw [← hx, ← hy]
  exact congrFun ((hp.comp hf).ext_real (hq.comp hf) (fun t => by simp [h])) Complex.I

variable [Fintype d]

theorem Poly.ext_sq (hp : Poly P) (hq : Poly Q)
    (h : ∀ x : d → GaussRat, P (Width.sq x).mat = Q (Width.sq x).mat)
    (x y : d → ℂ) : P (dir x y) = Q (dir x y) := by
  apply hp.ext_rank_one hq _ x y
  intro u
  refine GaussRat.denseRange_row.induction_on u ?_ (fun z => ?_)
  · exact isClosed_eq (hp.continuous.comp (by fun_prop)) (hq.continuous.comp (by fun_prop))
  · rw [← Width.mat_sq]
    exact h _

variable {D : Set (Width d)}

theorem SquareLaw.exists_rect {f : Width d → ℂ}
    (hs : SquareLaw D f) (hd : Upper D) :
    ∃ P, Rect P ∧ ∀ W ∈ D, P W.mat = f W := by
  obtain ⟨P,hp,ep⟩ := hs.exists_poly hd
  refine ⟨P,⟨hp,?_⟩,ep⟩
  intro W x y t
  refine Poly.ext_sq
    (P := fun V => P (W + t • V))
    (Q := fun V => P W + t * (P (W + V) - P W))
    (hp.comp (.add (.const _) (.smul (.const _) .id)))
    (.add (.const _) (.cmul ((hp.comp (.add (.const _) .id)).sub (.const _)) _))
    (fun z => ?_) x y
  let J := Width.sq z
  refine congrFun ((hp.translate (t • J.mat)).ext_upper
    (hp.add (((hp.translate J.mat).sub hp).cmul t)) hd (fun V hV => ?_)) W
  refine congrFun ((hp.line V.mat J.mat).ext_nat
    (.add (.const (P V.mat)) (.mul .id (.const (P (V.mat + J.mat) - P V.mat))))
    (Eventually.of_forall (fun n => ?_))) t
  have hJ : J.Nonneg := Width.nonneg_sq z
  rw [← Rat.cast_natCast (α := ℂ) n, ← Width.mat_smul, ← Width.mat_add,
    ← Width.mat_add, ep _ hV, ep _ (hd.add hV (hJ.smul (by positivity))),
    ep _ (hd.add hV hJ)]
  exact hs.line hd hV z _ (by positivity)

/-- Uniqueness at the level of the complexification follows already from `Poly.ext_upper`. -/
theorem Poly.real_upper (hp : Poly P) (hd : Upper D)
    (h : ∀ W ∈ D, conj (P W.mat) = P W.mat) : RealPoly P := by
  have e := hp.starComp.ext_upper hp hd (fun V hV => by
    rw [Width.star_mat]
    exact h V hV)
  intro W
  exact (congrFun e (star W)).symm.trans (by rw [star_star]; rfl)

end OAI.NumberTheory.Langlands.ED
