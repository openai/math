module

public import OAI.NumberTheory.Beal.Gauss.PolynomialFormula
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open Cone OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor

variable {A B K ν X : Type} [Field A] [Field B] [Field K] [NumberField K]

def signed {R : Type} [Neg R] (s : ν → Bool) (z : ν → R) : ν → R :=
  fun j => if s j then -z j else z j

section
variable (s : ν → Bool)
open MvPolynomial

private def reflect : MvPolynomial ν A →+* MvPolynomial ν A :=
  eval₂Hom C (signed s MvPolynomial.X)

private theorem reflect_eval (e : A →+* B) (z : ν → B) (f : MvPolynomial ν A) :
    eval₂Hom e z (reflect s f) = eval₂Hom e (signed s z) f := by
  apply DFunLike.congr_fun (f := (eval₂Hom e z).comp (reflect s)) _ f
  apply MvPolynomial.ringHom_ext
  · simp [reflect]
  · intro j
    cases h : s j <;> simp [reflect, signed, h]

private theorem reflect_twice (P : X → MvPolynomial ν A) :
    reflect s ∘ reflect s ∘ P = P := by
  have : (reflect (A := A) s).comp (reflect s) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · simp [reflect]
    · intro j
      cases h : s j <;> simp [reflect, signed, h]
  funext x
  exact DFunLike.congr_fun this (P x)

private theorem reflect_int {f : MvPolynomial ν A} (hf : f ∈ intPoly ν A) :
    reflect s f ∈ intPoly ν A := by
  rw [reflect, expand le_rfl]
  refine (intPoly ν A).sum_mem fun d _ => (intPoly ν A).mul_mem ?_
    (intPoly_C (intPoly_coeff hf _))
  refine (intPoly ν A).prod_mem fun j _ => (intPoly ν A).pow_mem ?_ _
  unfold signed
  split
  · exact (intPoly ν A).neg_mem (intPoly_X _)
  · exact intPoly_X _

variable {P : X → MvPolynomial ν A}

private theorem reflect_ne (hP : P ≠ 0) : reflect s ∘ P ≠ 0 := by
  intro h
  exact hP (by rw [← reflect_twice s P, h]; funext; exact map_zero _)

variable [Finite X] [Finite ν] {a : Arena A B} {p : PriceAt B}
    (hg : Good a p) (L : Layout Plane X) (w : ν → ℝ)
include hg

private theorem reflect_le (hP : P ≠ 0) (hi : ∀ x, P x ∈ intPoly ν A) :
    poly a p L (reflect s ∘ P) w ≤ poly a p L P w := by
  have e : a.eval w ∘ reflect s ∘ P =
      eval₂Hom a.emb (signed s (a.x w)) ∘ P := funext fun _ => reflect_eval ..
  rw [poly, e]
  have hd : Dominates a p a p := by intro _ _ _ _ _; exact le_rfl
  apply hd.eval hg L hi
  · intro j
    cases h : s j <;> simp [signed, h, hg.generic.av_x]
  · rw [← e]; exact eval_ne (hg.inj _) (reflect_ne s hP)

private theorem reflect_eq (hP : P ≠ 0) (hi : ∀ x, P x ∈ intPoly ν A) :
    poly a p L (reflect s ∘ P) w = poly a p L P w := by
  apply le_antisymm (reflect_le s hg L w hP hi)
  simpa only [reflect_twice] using reflect_le s hg L w (reflect_ne s hP)
    (fun x => reflect_int s (hi x))
end

variable [Fintype X] {J : Type} [Fintype J] {i : K →+* A}

def SignArch (i : K →+* A) (P : X → MvPolynomial ν A)
    (r : (K →+* ℂ) → ν → ℝ) (M : (K →+* ℂ) → ℝ) (sign : J → ν → Bool) :=
  ∀ σ z, (∀ j, ‖z j‖ = Real.exp (r (σ.comp i) j)) →
    ∏ j, anorm σ (signed (sign j) z) P ≤ Real.exp (Fintype.card J * M (σ.comp i))

theorem Core.pf_sign [Finite ν] [Nonempty J] {S : System i} (hs : Core S)
    (L : Layout Plane X) {P : X → MvPolynomial ν A}
    (hP : P ≠ 0) (hi : ∀ x, P x ∈ intPoly ν A)
    {d : Params K ν} {M} {sign : J → ν → Bool} (ha : SignArch i P d.radius M sign) :
    PolynomialFormula S d M (S.polyProf L P) (S.polyProf L P S.cold d.w) := by
  classical
  let R (j) := reflect (sign j) ∘ P
  let Q := tpi R
  let L' := Layout.pi (fun _ : J => L)
  have harch : PolyArch i Q d.radius (fun σ => Fintype.card J * M σ) := by
    intro σ z hz
    unfold Q
    rw [anorm_tpi]
    simpa only [R, anorm, Function.comp_apply, reflect_eval] using ha σ z hz
  have hne : Q ≠ 0 := by
    have hx (j) := Function.ne_iff.mp (show R j ≠ 0 from reflect_ne _ hP)
    choose x hx using hx
    exact Function.ne_iff.mpr ⟨x, Finset.prod_ne_zero_iff.mpr fun j _ => hx j⟩
  have hmul (p) (hg : Good S.arena p) (w) :
      S.polyProf L' Q p w = Fintype.card J * S.polyProf L P p w := by
    have e : S.arena.eval w ∘ Q = tpi (fun j => S.arena.eval w ∘ R j) := by
      funext x; simp [Q, tpi]
    rw [System.polyProf, poly, e,
      p.price.real_tpi _ (fun j => eval_ne (hg.inj _) (reflect_ne (sign j) hP))]
    change ∑ j, poly S.arena p L (reflect (sign j) ∘ P) w = _
    simp [reflect_eq _ hg L w hP hi, System.polyProf]
  have hq := hs.pf_poly L' hne
    (fun _ => (intPoly ν A).prod_mem fun _ _ => reflect_int _ (hi _)) harch
  refine hq.transfer hs (by positivity) (hs.bounded_poly _) (hs.bounded_poly _) ?_
  intro p hg w
  rw [hmul p hg, hmul _ hs.cold_good, mul_sub]

end OAI.NumberTheory.Beal.Gauss
