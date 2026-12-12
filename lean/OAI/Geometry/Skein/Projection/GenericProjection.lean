import OAI.Geometry.Skein.Projection.JetVariations

/-!
Polynomial perturbations prescribe jets at finitely many points. Apply the incidence bounds to
families of embedded slices.
-/

namespace OAI.Geometry.Skein.Projection

noncomputable section

namespace GenericProjection
open scoped ContDiff _root_.Topology Classical
open Set Filter Module

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
 {Θ : Type} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

abbrev PerturbationFamily (E Θ F : Type) [NormedAddCommGroup Θ] [NormedAddCommGroup F]
   [NormedSpace ℝ Θ] [NormedSpace ℝ F] := E→Θ→L[ℝ] F

namespace PerturbationFamily
variable {q : PerturbationFamily E Θ F} {n : ℕ}

def vanishingJets (q : PerturbationFamily E Θ F) (x : E) : Submodule ℝ Θ :=
   Submodule.span ℝ {θ|∃u a, TripleZero u x ∧ ∀y, q y θ=u y • a}

lemma deriv_smul_at_zero {r : E→ℝ} {a : E→F} {y : E}
   (h : ContDiff ℝ ∞ r) (s : ContDiff ℝ ∞ a) (d : r y = 0) :
   let u := fun x => r x • a x
   u y = 0 ∧ D u y = (D r y).smulRight (a y) := by
   refine ⟨by simp [d], ?_⟩
   change D (r • a) y = _
   rw [show D _ y = _ from ((h.differentiable (by simp) y).hasFDerivAt.smul
      (s.differentiable (by simp) y).hasFDerivAt).fderiv,d,zero_smul,zero_add]

lemma hessian_square_smul {r : E→ℝ} {a : E→F} {y : E}
   (h : ContDiff ℝ ∞ r) (s : ContDiff ℝ ∞ a) (d : r y = 0) :
   let u := fun x => r x • r x • a x
   u y = 0 ∧ D u y = 0 ∧
    ∀w v, D (D u) y w v = (D r y w*D r y v) • ((2 : ℝ) • a y) := by
   let l := fun x => r x•a x
   have i : ContDiff ℝ ∞ l := h.smul s
   obtain ⟨b, c⟩ := deriv_smul_at_zero h i d
   have z : l y = 0 := (deriv_smul_at_zero h s d).1
   change D (fun x => r x • r x • a x) y = (D r y).smulRight (l y) at c
   rw [z] at c
   refine ⟨b, ContinuousLinearMap.ext fun x => by rw [c];simp, ?_⟩
   intro w v
   let U := r • l
   have e (t : E) : D U t v = r t • D l t v + D r t v • l t := by
      unfold D U;rw [fderiv_smul (h.differentiable (by simp) t)
        (i.differentiable (by simp) t)];rfl
   have j (p : E→F) (S : ContDiff ℝ ∞ p) : SmoothNear p y :=
     Eventually.of_forall fun _ => S.contDiffAt
   have k := ((h.differentiable (by simp) y).hasFDerivAt.smul (derivative_apply (j _ i) v)).add
     ((derivative_apply (Eventually.of_forall fun _ => h.contDiffAt) v).smul
       (i.differentiable (by simp) y).hasFDerivAt)
   have g : D (D U) y w v = _ :=
      congrArg (fun B : E→L[ℝ]F => B w)
       ((derivative_apply (j _ (h.smul i)) v).unique
        (k.congr_of_eventuallyEq (Eventually.of_forall e)))
   change D (D U) y w v = _
   have r' : fderiv ℝ l y = (D r y).smulRight (a y) := (deriv_smul_at_zero h s d).2
   rw [g]; simp [d, z, r', D, two_smul ℝ, smul_add, mul_smul]
   rw [smul_comm (fderiv ℝ r y v)]

lemma add_jets {f g : E→F} {x : E} (a : ContDiff ℝ ∞ f) (b : ContDiff ℝ ∞ g) :
 D (f+g) x = D f x+D g x ∧ D (D (f+g)) x = D (D f) x+D (D g) x := by
 have n y := fderiv_add (a.differentiable (by simp) y) (b.differentiable (by simp) y)
 refine ⟨n x, ?_⟩
 unfold D
 rw [funext n]
 exact fderiv_fun_add (((a.fderiv_right (m:=∞) (by simp)).differentiable (by simp)) x)
   (((b.fderiv_right (m:=∞) (by simp)).differentiable (by simp)) x)

lemma smul_jets {g : E→F} (a : ContDiff ℝ ∞ g) {x : E} (t : ℝ) :
 D (t•g) x = t•D g x ∧ D (D (t•g)) x = t•D (D g) x := by
 have n y := fderiv_const_smul (a.differentiable (by simp) y) t
 unfold D
 exact ⟨n x, by rw [funext n]; exact fderiv_const_smul (((a.fderiv_right (m:=∞) (by simp)).differentiable (by simp)) x) t⟩

def displacement (q : PerturbationFamily E Θ F) (h : Space→E) (g : Space→ℝ) (v : Θ) : Space→F :=
  fun x => g x • q (h x) v

variable (i : InterpolatesPolynomials q n) {h : Space→E} (u : ContDiff ℝ ∞ h) {g : Space→ℝ}
  (l : ContDiff ℝ ∞ g)
include i u l
lemma smooth (v : Θ) :
    ContDiff ℝ ∞ (displacement q h g v) := l.smul (i.smooth.comp (u.prodMk contDiff_const))

lemma jets_vanish {p : Space} {v : Θ} (k : v ∈ vanishingJets q (h p)) :
    displacement q h g v p = 0 ∧ D (displacement q h g v) p = 0 ∧ D (D (displacement q h g v)) p =
      0 := by
 induction k using Submodule.span_induction with
 | mem v m=>
    obtain ⟨_, a, ⟨r, s, y, z, b, c⟩, t⟩ := m
    have o := y.comp u
    let f := ((g * ((r ∘ h) * (s ∘ h))) • (fun _ : Space => a))
    obtain ⟨u, w, j⟩ := hessian_square_smul o (show ContDiff ℝ ∞ f from
         (l.mul (o.mul (z.comp u))).smul contDiff_const) (show (r ∘ h) p = 0 from b)
    have f':f p=0:=by simp [f,b]
    rw [show displacement q h g v = (fun x => r (h x) • r (h x) • f x) from funext fun x => by
           simp [displacement, t, c, f, smul_smul];ring_nf]
    refine ⟨u, w, ContinuousLinearMap.ext fun e => ContinuousLinearMap.ext fun d => ?_⟩
    simpa [f'] using j e d
 | zero=>
    rw [show displacement q h g (0 : Θ) = 0 by funext; simp [displacement]]
    simp [D]
 | add x y _ _ d e=>
   have a := add_jets (x := p) (smooth i u l x) (smooth i u l y)
   rw [show q.displacement h g (x+y) = q.displacement h g x + q.displacement h g y by funext; simp [displacement, smul_add], a.2, a.1]
   simp [d, e]
 | smul t v _ e=>
   have a := smul_jets (x := p) (smooth i u l v) t
   rw [show q.displacement h g (t•v) = t • q.displacement h g v by funext; simp [displacement]; exact smul_comm .., a.2, a.1]
   simp [e]

abbrev perturb (h : Space→E) (base : Space→F) (g : Space→ℝ) (q : PerturbationFamily E Θ F)
    (θ : Θ) :=
    base+ q.displacement h g θ

variable {b : Space→F} (d : ContDiff ℝ ∞ b) (p : Space)
include d
lemma jets_add_smul (θ v : Θ) (t : ℝ) :
 let f := perturb h b g q
 (f (θ+t•v)) p = f θ p+t•q.displacement h g v p ∧
 D (f (θ+t•v)) p = D (f θ) p+t•D (q.displacement h g v) p ∧
 D (D (f (θ+t•v))) p = D (D (f θ)) p+t•D (D (q.displacement h g v)) p := by
 have a := smooth i u l v
 obtain ⟨w, x⟩ :=
   add_jets (x := p) (d.add (smooth i u l θ)) (show ContDiff ℝ ∞
       (t•q.displacement h g v) from contDiff_const.smul a)
 obtain ⟨y, z⟩ := smul_jets (x := p) a t
 have e : perturb h b g q (θ+t•v) = b+ q.displacement h g θ+t•q.displacement h g v := by
    funext; simp [perturb, displacement, smul_add, add_assoc];exact smul_comm ..
 dsimp only [perturb]
 unfold perturb at e
 rw [e];rw [y] at w; rw [z] at x
 exact ⟨rfl, w, x⟩

omit i u l d [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma perturb_cOne (θ : Θ) : IsCOneAt (fun w => perturb h b g q w p) θ :=
   contDiffAt_const.add (contDiffAt_const.smul (q _).contDiff.contDiffAt)

omit u l d in
lemma interpolate_fixing {r : E→ℝ} {k : ℕ} (y : AffineProduct r k) (v : k ≤ n)
  {S : Finset E} (s : ∀x ∈ S, TripleZero r x) (a : F) :
  ∃θ∈{z|∀x∈S,z∈vanishingJets q x}, displacement q h g θ=fun w=>r (h w) • g w • a:=by
 obtain ⟨θ, o⟩ := i.realizes y v a
 exact ⟨θ, fun x b => Submodule.subset_span (show θ ∈ _ from ⟨r, a, s x b, o⟩),
    funext fun w=>by rw [displacement,o]; exact smul_comm ..⟩

variable (θ : Θ)

theorem perturbationJets [FiniteDimensional ℝ E] (r : Function.Injective (D h p))
    (j : g p ≠ 0) (m : 23 ≤ n) :
    PerturbationJets (vanishingJets q) (h p) θ p (perturb h b g q) := by
 have c : IsCOneAt (fun w => perturb h b g q w p) θ := perturb_cOne _ _
 have e (v) (k : v ∈ vanishingJets q (h p)) (t : ℝ) :=
    jets_add_smul i u l d p θ v t
 have f (v) (k : v ∈ vanishingJets q (h p)) (t : ℝ) :
     (perturb h b g q (θ+t•v)) p = (perturb h b g q θ) p := by
    rw [(e v k t).1, (jets_vanish i u l k).1];simp

 have one (a : F) (S : Finset E) (o : h p ∉ S) (g' : S.card ≤ 7)
      (R : Space→L[ℝ] ℝ) :
   ∃φ t : Space→ℝ, ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ t ∧ φ p = 0 ∧ D φ p = R ∧ t p = 1 ∧
    ∃x y z : Θ, (∀w ∈ S, x ∈ vanishingJets q w) ∧ (∀w ∈ S, y ∈ vanishingJets q w) ∧ (∀w ∈ S, z ∈ vanishingJets q w) ∧
      displacement q h g x p = a ∧
      displacement q h g y = (fun v => φ v • t v • a) ∧
      displacement q h g z = (fun v => φ v • φ v • t v • a) := by
   obtain ⟨L, M⟩ := LinearMap.exists_leftInverse_of_injective (D h p).toLinearMap
      (LinearMap.ker_eq_bot.mpr r)
   let k := R ∘L (L.toContinuousLinearMap)
   let s := - k (h p)
   have φ := (k.contDiff.add (n:=∞) (contDiff_const (c := s))).comp u
   obtain ⟨r, w, v, t⟩ := exists_interpolating_product S o
   let b : ℝ := (r (h p)*g p)⁻¹
   have n : r (h p)*g p*b = 1 := mul_inv_cancel₀ (mul_ne_zero v j)
   obtain ⟨x, x', x''⟩ := interpolate_fixing (h := h) (g := g) i w (by omega) t (b•a)
   obtain ⟨y, y', y''⟩ := interpolate_fixing (h := h) (g := g) i (w.push k s)
      (by omega) (S := S)
      (fun _ i => (t _ i).times (k.contDiff.add contDiff_const)) (b•a)
   obtain ⟨z, z', z''⟩ := interpolate_fixing (h := h) (g := g) i ((w.push k s).push k s)
      (by omega) (S := S)
      (fun _ i => ((t _ i).times (k.contDiff.add contDiff_const)).times (k.contDiff.add contDiff_const)) (b•a)
   refine ⟨_, _, φ, ((w.smooth.comp u).mul l).mul (contDiff_const (c := b)),
      add_neg_cancel _, ?_, n, x, y, z, x', y', z', ?_, ?_, ?_⟩
   · unfold D; rw [fderiv_comp p ((k.contDiff.add (n:=∞) contDiff_const).differentiable (by simp) _)
       (u.differentiable (by simp) _), fderiv_add_const,k.fderiv]
     apply ContinuousLinearMap.ext;intro c
     change R ((L ∘ₗ (D h p).toLinearMap) c) = R c
     rw [M];rfl
   · rw [x'', ←one_smul ℝ a]
     simp [smul_smul, ←mul_assoc, n]
   · rw [y''];simp [smul_smul, mul_assoc]
   · rw [z''];simp [smul_smul, mul_assoc]
 refine ⟨fun z => Eventually.of_forall fun _ => (d.add (smooth i u l z)).contDiffAt,
     submersiveJet c f ?_, f, ?_, ?_, ?_, ?_⟩
 · intro S h d a
   obtain ⟨_, _, _, _, _, _, _, v, _, _, s, _, _, e, _⟩ := one a S h d 0
   exact ⟨_, s, fderiv_apply_eq c v a
       fun t => by rw [(jets_add_smul i u l (by assumption) p θ v t).1, e]⟩
 · intro v s t;unfold derivative;rw [(e v s t).2.1, (jets_vanish i u l s).2.1];simp
 · intro v s t;unfold hessian;rw [(e v s t).2.2, (jets_vanish i u l s).2.2];simp
 · intro S o y r a
   obtain ⟨φ, t, c, k, dφ, rφ, n, _, v, _, _, s, _, _, w, _⟩ := one a S o y r
   refine ⟨_, s, fun b => ?_⟩
   unfold derivative
   obtain ⟨g, b', _⟩ := jets_add_smul i u l d p θ v b
   obtain ⟨r, s⟩ := deriv_smul_at_zero (a := fun x => t x • a) c (k.smul contDiff_const) dφ
   rw [g, b', w, r, s, rφ, n, one_smul]
   simp
 · intro S o y a
   obtain ⟨φ, t, c, k, dφ, rφ, n, _, _, v, _, _, s, _, _, w⟩ := one ((2 : ℝ)⁻¹•a) S o y dr₂
   refine ⟨_, s, fun z => ?_⟩
   unfold hessian derivative
   obtain ⟨i, m, l⟩ := jets_add_smul i u l d p θ v z
   obtain ⟨r, s, L⟩ :=
     hessian_square_smul (a := fun x => t x • (2 : ℝ)⁻¹ •a) c (k.smul contDiff_const) dφ
   rw [i, m, l, w, r, s]
   simp [L, rφ, n, dr₂, smul_inv_smul₀]

end PerturbationFamily
end GenericProjection

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

namespace GenericProjection
open scoped ContDiff _root_.Topology Classical
open Set Filter Module

variable {X J Θ M Z : Type} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
 [NormedAddCommGroup J] [NormedSpace ℝ J]
namespace FiberFamily
variable (u : FiberFamily X J Θ) (ν : X→Submodule ℝ Θ)

structure LocalJetData (ν : X→Submodule ℝ Θ) (u : FiberFamily X J Θ) (j : J) (p : TransversePlane)
    (θ : Θ) where
 equations : ((J×TransversePlane)×Θ) → TransversePlane
 conormal : ((J×TransversePlane)×Θ) → Frame
 hessian : ((J×TransversePlane)×Θ) → Hessian
 equations_cOne : IsCOneAt equations ((j, p), θ)
 conormal_cOne : IsCOneAt conormal ((j, p), θ)
 hessian_cOne : IsCOneAt hessian ((j, p), θ)
 locally_agree : ∀ᶠ y in 𝓝 ((j, p), θ), u.valid y.1.1 y.2→y.1.2 ∈ u.fiber y.1.1 y.2→
     equations y = 0 ∧ conormal y = u.conormal y.1.1 y.2 y.1.2 ∧
     (¬(u.link y.1.1 y.2).simpleFold (u.pos y.1.1, y.1.2) → tangentDerivativeX (conormal y) (hessian y) = 0)
 jetVariations : JetVariations ν (u.tag j p) θ (fun v => equations ((j, p), v))
    (fun v => conormal ((j, p), v)) (fun v => hessian ((j, p), v))

def HasLocalJets :=
 ∀j p θ, u.valid j θ → p ∈ u.fiber j θ → Nonempty (LocalJetData ν u j p θ)

namespace HasLocalJets
variable {u ν} (h : HasLocalJets u ν)
include h

lemma incidence_bound : CodimensionBound ν 2 u.incidence := by
 apply LocalCodimension.codimensionBound
 rintro ⟨j, p⟩ θ _ ⟨g, l, rfl⟩
 obtain ⟨v⟩ := h j p θ g l
 exact ⟨TransversePlane,_,_,inferInstance,_,by simp [TransversePlane,finrank_prod],
   v.equations_cOne, v.locally_agree.mono (fun _ f _ d => (f d.1 d.2.1).1), v.jetVariations.independent⟩

lemma degeneracy_bound : CodimensionBound ν 6 u.degenerate := by
 apply LocalCodimension.codimensionBound
 rintro ⟨j, p⟩ θ _ ⟨⟨g, l, rfl⟩, _⟩
 obtain ⟨v⟩ := h j p θ g l
 refine ⟨(TransversePlane×TransversePlane)×TransversePlane,_,_,inferInstance,_,by simp [TransversePlane,finrank_prod],
    (v.equations_cOne.prodMk (v.conormal_cOne.clm_apply (contDiffAt_const (c := e₃)))).prodMk
      (v.conormal_cOne.clm_apply (contDiffAt_const (c := e₂))),
    v.locally_agree.mono ?_, v.jetVariations.jet_zy.independent⟩
 rintro _ f _ ⟨⟨c, a, _⟩, e, w⟩
 obtain ⟨i, s, _⟩ := f c a
 rw [i, s, e, w];rfl

def zeroZ (u : FiberFamily X J Θ) : Incidence X (J×TransversePlane) Θ :=
 fun z θ x => u.incidence z θ x ∧ u.conormal z.1 θ z.2 e₃ = 0

lemma zeroZ_bound : CodimensionBound ν 4 (zeroZ u) := by
 apply LocalCodimension.codimensionBound
 rintro ⟨j, p⟩ θ _ ⟨⟨g, l, rfl⟩, _⟩
 obtain ⟨v⟩ := h j p θ g l
 refine ⟨TransversePlane×TransversePlane,_,_,inferInstance,_,by simp [TransversePlane,finrank_prod],
    v.equations_cOne.prodMk (v.conormal_cOne.clm_apply (contDiffAt_const (c := e₃))),
    v.locally_agree.mono ?_, v.jetVariations.jet_z.independent⟩
 rintro _ f _ ⟨⟨c, a, _⟩, e⟩
 obtain ⟨i, s, _⟩ := f c a
 rw [i, s, e];rfl

def tangentNonzeroZ (u : FiberFamily X J Θ) : Incidence X (J×TransversePlane) Θ :=
 fun z θ x => u.tangentX z θ x ∧ u.conormal z.1 θ z.2 e₃ ≠ 0

lemma tangentNonzeroZ_bound : CodimensionBound ν 3 (tangentNonzeroZ u) := by
 apply LocalCodimension.codimensionBound
 rintro ⟨j, p⟩ θ _ ⟨⟨⟨g, l, rfl⟩, _⟩, n⟩
 obtain ⟨v⟩ := h j p θ g l
 have g': v.conormal ((j,p),θ) e₃≠0:=by rw [(v.locally_agree.self_of_nhds g l).2.1];exact n
 refine ⟨TransversePlane×ℝ,_,_,inferInstance,_,by simp [TransversePlane,finrank_prod],
    v.equations_cOne.prodMk (vx_contDiff v.conormal_cOne),
    v.locally_agree.mono ?_, (v.jetVariations.jet_vx g').independent⟩
 rintro _ f _ ⟨⟨⟨c, a, _⟩, e⟩, _⟩
 obtain ⟨i, s, _⟩ := f c a
 rw [i, s, e];rfl

def vertical (u : FiberFamily X J Θ) : Incidence X (J×TransversePlane) Θ :=
 fun z θ x => tangentNonzeroZ u z θ x ∧ vy (u.conormal z.1 θ z.2) = 0

lemma vertical_bound : CodimensionBound ν 4 (vertical u) := by
 apply LocalCodimension.codimensionBound
 rintro ⟨j, p⟩ θ _ ⟨⟨⟨⟨g, l, rfl⟩, _⟩, n⟩, _⟩
 obtain ⟨v⟩ := h j p θ g l
 have g': v.conormal ((j,p),θ) e₃≠0:=by rw [(v.locally_agree.self_of_nhds g l).2.1];exact n
 refine ⟨(TransversePlane×ℝ)×ℝ,_,_,inferInstance,_,by simp [TransversePlane,finrank_prod],
    (v.equations_cOne.prodMk (vx_contDiff v.conormal_cOne)).prodMk (JetVariations.slope_cOne v.conormal_cOne (r := fun _ => 0) contDiffAt_const),
    v.locally_agree.mono ?_,
    (v.jetVariations.jet_slope (v.jetVariations.jet_vx g') (fun _ e u => Prod.ext e u) g' 0).independent⟩
 rintro _ f _ ⟨⟨⟨⟨c, a, _⟩, e⟩, _⟩, n⟩
 obtain ⟨i, s, _⟩ := f c a
 rw [i, s, e, n, zero_mul, sub_self];rfl

def badNonverticalFold (u : FiberFamily X J Θ) : Incidence X (J×TransversePlane) Θ :=
 fun z θ x => u.badFold z θ x ∧ vy (u.conormal z.1 θ z.2) ≠ 0

lemma badNonverticalFold_bound : CodimensionBound ν 4 (badNonverticalFold u) := by
 apply LocalCodimension.codimensionBound
 rintro ⟨j, p⟩ θ _ ⟨⟨⟨⟨g, l, rfl⟩, _⟩, _⟩, n⟩
 obtain ⟨v⟩ := h j p θ g l
 have g': vy (v.conormal ((j,p),θ))≠0:=by rw [(v.locally_agree.self_of_nhds g l).2.1];exact n
 refine ⟨(TransversePlane×ℝ)×ℝ,_,_,inferInstance,_,by simp [TransversePlane,finrank_prod],
    (v.equations_cOne.prodMk (vx_contDiff v.conormal_cOne)).prodMk (JetVariations.tangentDerivative_cOne v.conormal_cOne v.hessian_cOne),
    v.locally_agree.mono ?_, (v.jetVariations.jet_tangentDerivative g').independent⟩
 rintro _ f _ ⟨⟨⟨⟨c, a, _⟩, e⟩, d⟩, t⟩
 obtain ⟨i, s, u⟩ := f c a
 exact Prod.ext (Prod.ext i ((congrArg vx s).trans e)) (u fun v => d ⟨t, v⟩)

lemma slope_bound : CodimensionBound ν 3 u.prescribedSlope := by
 apply LocalCodimension.codimensionBound
 rintro ⟨⟨j, p⟩, r⟩ θ _ ⟨⟨g, l, rfl⟩, n, _⟩
 obtain ⟨v⟩ := h j p θ g l
 have g' : v.conormal ((j, p), θ) e₃ ≠ 0 := by
    rw [(v.locally_agree.self_of_nhds g l).2.1];intro e;apply n; change vx (u.conormal j θ p) = 0; simp [vx, e, det]
 have a : IsCOneAt (fun z : ((J×TransversePlane)×ℝ)×Θ => (z.1.1, z.2)) (((j, p), r), θ) :=
    contDiffAt_fst.fst.prodMk contDiffAt_snd
 refine ⟨TransversePlane×ℝ,_,_,inferInstance,_,by simp [finrank_prod,TransversePlane],
   (v.equations_cOne.comp (((j, p), r), θ) a).prodMk
       (JetVariations.slope_cOne (v.conormal_cOne.comp (((j, p), r), θ) a) contDiffAt_fst.snd),
   (a.continuousAt.eventually v.locally_agree).mono ?_,
    (v.jetVariations.jet_slope v.jetVariations.toSubmersiveJet (fun _ e _ => e) g' r).independent⟩
 rintro _ k _ ⟨⟨c, b, _⟩, n, t⟩
 obtain ⟨i, s, _⟩ := k c b
 refine Prod.ext i ?_
 simp only [Function.comp_apply, Prod.snd_zero]
 rw [s]; exact sub_eq_zero.mpr ((div_eq_iff n).mp t).symm

theorem incidenceBounds (i : ∀j θ, u.valid j θ → Function.Injective (u.tag j)) :
    IncidenceBounds u ν where
  inj := i
  tags := h.incidence_bound
  poles := by
    apply (h.tangentNonzeroZ_bound.alt (h.zeroZ_bound.down (by decide : 3 ≤ 4))).mono
    intro j θ x t; by_cases e : u.conormal j.1 θ j.2 e₃ = 0
    · exact Or.inr ⟨t.1, e⟩
    exact Or.inl ⟨t, e⟩
  degeneracy_bound := h.degeneracy_bound
  badFold_bound := by
    apply (h.zeroZ_bound.alt (h.vertical_bound.alt h.badNonverticalFold_bound)).mono
    intro j θ x t; by_cases e : u.conormal j.1 θ j.2 e₃ = 0
    · exact Or.inl ⟨t.1.1, e⟩
    by_cases p : vy (u.conormal j.1 θ j.2) = 0
    · exact Or.inr (.inl ⟨⟨t.1, e⟩, p⟩)
    exact Or.inr (.inr ⟨t, p⟩)
  slope := h.slope_bound

end HasLocalJets
end FiberFamily
end GenericProjection

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

namespace GenericProjection
open scoped ContDiff _root_.Topology Classical
open Set Filter Module

variable {X F J Θ Y : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup J] [NormedSpace ℝ J]
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

lemma smoothNear_slice {f : J×F→Y} {j : J} {u : F} (h : SmoothNear f (j, u)) :
    SmoothNear (fun w => f (j, w)) u :=
  ((continuousAt_const.prodMk continuousAt_id).eventually h).mono fun _ e =>
     e.comp _ (contDiffAt_const.prodMk contDiffAt_id)

namespace FiberFamily
variable (u : FiberFamily X J Θ) (ν : X→Submodule ℝ Θ) (j : J) (p : TransversePlane) (θ : Θ)
  (ρ : (J×Θ)×Space→F)

def pullback (f : J×F→TransversePlane) : (J×Θ)×Space → TransversePlane := fun z => f (z.1.1, ρ z)

variable {u ν j p θ ρ}

lemma exists_localJetData (v : ContDiffAt ℝ 1 u.pos j) (l : SmoothNear ρ ((j, θ), u.pos j, p))
  (c : PerturbationJets ν (u.tag j p) θ (u.pos j, p) (fun w k => ρ ((j, w), k)))
  {f : J×F→TransversePlane} (h : SmoothNear f (j, ρ ((j, θ), u.pos j, p)))
  (s : Function.Surjective (fiberDeriv f (j, ρ ((j, θ), u.pos j, p))))
  (g : ∀ᶠ z in 𝓝 ((j, θ), u.pos j, p), u.valid z.1.1 z.1.2→ z.2 ∈ (u.link z.1.1 z.1.2).support →
    pullback ρ f z = 0 ∧ fiberDeriv (pullback ρ f) z = (u.link z.1.1 z.1.2).conormal z.2) :
  Nonempty (LocalJetData ν u j p θ) := by
 let a : (J×TransversePlane)×Θ → (J×Θ)×Space := fun z => ((z.1.1, z.2), u.pos z.1.1, z.1.2)
 have d:IsCOneAt a ((j,p),θ):=by unfold a IsCOneAt; fun_prop
 have t : SmoothNear (pullback ρ f) (a ((j, p), θ)) := by
    have e := contDiffAt_fst.fst.prodMk l.self_of_nhds
    exact (l.and (e.continuousAt.eventually h)).mono fun z k =>
        k.2.comp z (contDiffAt_fst.fst.prodMk k.1)
 have n := ((t.self_of_nhds.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp ((j, p), θ) d)
 have m := (continuous_fiberDeriv (n := 1) (t.self_of_nhds.of_le (by norm_cast))).comp ((j, p), θ) d
 have b : IsCOneAt (fiberDeriv (fiberDeriv (pullback ρ f)) ∘ a) ((j, p), θ) :=
    (continuous_fiberDeriv (n := 1) (continuous_fiberDeriv (t.self_of_nhds.of_le (by norm_cast)))).comp ((j, p), θ) d
 refine ⟨⟨_, _, _, n, m, b, ?_, c.jetVariations (g := fun w => f (j, w))
       (smoothNear_slice h) s ?_ ?_⟩⟩
 · filter_upwards [d.continuousAt.eventually g.eventually_nhds,
       d.continuousAt.eventually t.eventually_nhds] with z i e v y
   obtain ⟨u, r⟩ := i.self_of_nhds v y
   refine ⟨u, r, fun w => ?_⟩
   obtain ⟨a, s⟩ := derivative_vx (smoothNear_slice e)

   by_contra l
   apply w
   refine ⟨_, a, ?_, ?_⟩
   · exact ((continuousAt_const.prodMk continuousAt_id).eventually i).mono fun t k n =>
         congrArg vx ((k v n).2)
   · rw [←r]
     exact (s.trans_ne l)
 · exact m.comp θ (contDiffAt_const.prodMk contDiffAt_id)
 · exact b.comp θ (contDiffAt_const.prodMk contDiffAt_id)

end FiberFamily
end GenericProjection

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

namespace GenericProjection
open scoped ContDiff _root_.Topology Classical
open Set Filter Module

variable {E J Θ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup J] [NormedSpace ℝ J]
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

/-- Smooth perturbative setup. -/
structure SliceEmbedding (E J : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
 pos : J→ℝ
 loc : J→Space→E
 cutoff : J→Space→ℝ
 support : J→Set E
 conormal : J→E→ E →L[ℝ] TransversePlane

namespace SliceEmbedding
open PerturbationFamily
variable (u : SliceEmbedding E J) (q : PerturbationFamily E Θ E)

def perturb (j : J) (θ : Θ) : Space→E :=
  PerturbationFamily.perturb (u.loc j) (u.loc j) (u.cutoff j) q θ

def link (j : J) (θ : Θ) : FramedCurve where
 support := u.perturb q j θ ⁻¹' u.support j
 conormal x := u.conormal j (u.perturb q j θ x) ∘L D (u.perturb q j θ) x

def localSubmersion (j : J) (e : E) :=
  ∃f : J×E→TransversePlane, SmoothNear f (j, e) ∧ Function.Surjective (fiberDeriv f (j, e)) ∧
    ∀ᶠ z in 𝓝 (j, e), z.2 ∈ u.support z.1 →
     f z = 0 ∧ fiberDeriv f z = u.conormal z.1 z.2

def Active (j : J) (θ : Θ) : Prop :=
  ∀p ∈ (u.link q j θ).fiber (u.pos j),
    u.cutoff j (u.pos j, p) ≠ 0 ∧ u.localSubmersion j (u.perturb q j θ (u.pos j, p))

def fiberFamily : FiberFamily E J Θ where
 pos := u.pos
 tag j p := u.loc j (u.pos j, p)
 valid := u.Active q
 link := u.link q

structure SmoothEmbedding : Prop where
 smooth_position : ContDiff ℝ ∞ u.pos
 smooth_location : ContDiff ℝ ∞ (Function.uncurry u.loc)
 smooth_cutoff : ContDiff ℝ ∞ (Function.uncurry u.cutoff)
 injective (j : J) : Function.Injective (u.loc j)
 injective_deriv (j : J) (v : Space) : Function.Injective (D (u.loc j) v)

variable {u q}

omit [FiniteDimensional ℝ E] in
lemma SmoothEmbedding.hasLocalJets (i : InterpolatesPolynomials q 23) (h : u.SmoothEmbedding) :
    ContDiff ℝ ∞
   (fun z : (J×Θ)×Space => u.perturb q z.1.1 z.1.2 z.2) :=
 (h.smooth_location.comp (f:=fun z:(J×Θ)×Space=>(z.1.1,z.2)) <| contDiff_fst.fst.prodMk contDiff_snd).add
    ((h.smooth_cutoff.comp (f:=fun z:(J×Θ)×Space=>(z.1.1,z.2)) <| contDiff_fst.fst.prodMk contDiff_snd).smul
    (i.smooth.comp (f:=fun z:(J×Θ)×Space=>(u.loc z.1.1 z.2,z.1.2)) <|
     (h.smooth_location.comp (f:=fun z:(J×Θ)×Space=>(z.1.1,z.2)) <|
       contDiff_fst.fst.prodMk contDiff_snd).prodMk contDiff_fst.snd))

lemma SmoothEmbedding.incidenceBounds (i : InterpolatesPolynomials q 23) (h : u.SmoothEmbedding) :
 FiberFamily.IncidenceBounds (u.fiberFamily q) q.vanishingJets := by
 refine FiberFamily.HasLocalJets.incidenceBounds ?_ (fun j _ _ _ _ e => congrArg Prod.snd
     (h.injective j e))
 intro j p θ a s
 let r := fun z : (J×Θ)×Space => u.perturb q z.1.1 z.1.2 z.2
 obtain ⟨v, f, n, k, l⟩ := a p s
 apply FiberFamily.exists_localJetData ((h.smooth_position.of_le
       (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffAt)
      (ρ := r) (Eventually.of_forall fun _ => (h.hasLocalJets i).contDiffAt)
      (perturbationJets i (h.smooth_location.comp (f := Prod.mk j) (contDiff_const.prodMk contDiff_id))
          (h.smooth_cutoff.comp (f := Prod.mk j) (contDiff_const.prodMk contDiff_id))
          (h.smooth_location.comp (f := Prod.mk j) (contDiff_const.prodMk contDiff_id))
          _ _ (h.injective_deriv ..) v le_rfl)
      n k
 filter_upwards [((continuousAt_fst.fst).prodMk
       (h.hasLocalJets i).continuous.continuousAt).eventually n,
     ((continuousAt_fst.fst).prodMk (h.hasLocalJets i).continuous.continuousAt).eventually l] with z t Q _ c
 obtain ⟨d, y⟩ := Q c
 refine ⟨d, ?_⟩
 have w := hasFiberDeriv (t.differentiableAt (by simp))
 rw [y] at w
 exact (w.comp z.2 (hasFiberDeriv ((h.hasLocalJets i).differentiable (by simp) z))).fderiv

end SliceEmbedding

omit [FiniteDimensional ℝ E] in
lemma LowerDimensional.union {A B : Set E} (h : LowerDimensional A) (v : LowerDimensional B) :
    LowerDimensional (A ∪ B) := by
 apply (LowerDimensional.all (ι := Bool) (A := fun x => if x then A else B)
    (fun t=>by cases t; exact v; exact h)).mono
 rintro _ (d|d)
 · exact mem_iUnion.mpr ⟨true, d⟩
 · exact mem_iUnion.mpr ⟨false, d⟩

end GenericProjection

end

end OAI.Geometry.Skein.Projection
