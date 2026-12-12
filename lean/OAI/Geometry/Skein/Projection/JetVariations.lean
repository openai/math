import OAI.Geometry.Skein.Projection.IncidenceBounds

/-!
Vary the value, derivative and Hessian of the local equations independently to bound the locus of
nongeneric projections.
-/

namespace OAI.Geometry.Skein.Projection

noncomputable section

namespace GenericProjection
open scoped ContDiff _root_.Topology Classical
open Set Filter Module

variable {Θ J M K : Type} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
 [NormedAddCommGroup M] [NormedSpace ℝ M]
 [NormedAddCommGroup K] [NormedSpace ℝ K]
 {X : Type} {ν : X→Submodule ℝ Θ} {θ : Θ} {x : X}

def FixingOtherPoints (ν : X→Submodule ℝ Θ) (x : X) (D : Set Θ→Prop) :=
  ∀y:Finset X,x∉y→ y.card≤7 → D {v|∀a∈y,v∈ν a}

abbrev ConstantOnKernel (ν : X→Submodule ℝ Θ) (f : Θ→J) (θ : Θ) (x : X) :=
 ∀v ∈ ν x, ∀t : ℝ, f (θ+t•v) = f θ

structure SubmersiveJet (ν : X→Submodule ℝ Θ) (x : X) (θ : Θ) (f : Θ→M) : Prop where
 cOne : IsCOneAt f θ
 independent : IndependentVariations ν (fderiv ℝ f θ) {x}

variable {f : Θ→M} {g : Θ→K}

lemma fderiv_apply_eq (c : IsCOneAt f θ) (v : Θ) (y : M)
 (s : ∀t : ℝ, f (θ+t•v) = f θ+t•y) :
 fderiv ℝ f θ v = y := by
 have h {G} [NormedAddCommGroup G] [NormedSpace ℝ G] (a b : G) :
      HasDerivAt (fun t : ℝ => a+t•b) b 0 := by
    simpa using ((hasDerivAt_id' (x := (0 : ℝ))).smul_const b).const_add a
 have c':IsCOneAt f (θ+(0:ℝ)•v):=by simpa using c
 have d := ((c'.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt 0 (h θ v))
 rw [show f ∘ (fun t : ℝ => θ+t•v) = _ from funext s, zero_smul, add_zero] at d
 exact d.unique (h _ _)

lemma ConstantOnKernel.fderiv_eq_zero_on_kernel (e : ConstantOnKernel ν f θ x) (c : IsCOneAt f θ) (v : Θ)
    (s : v ∈ ν x) :
     fderiv ℝ f θ v = 0 := fderiv_apply_eq c _ _ fun t => (e _ s t).trans (by simp)

lemma submersiveJet (c : IsCOneAt f θ) (e : ConstantOnKernel ν f θ x)
 (z : FixingOtherPoints ν x (fun S => ∀m, ∃v ∈ S, fderiv ℝ f θ v = m)) : SubmersiveJet ν x θ f where
 cOne := c
 independent := ⟨fun v s => e.fderiv_eq_zero_on_kernel c _ (s _ (Finset.mem_singleton_self _)), fun y a b =>
   z y (fun i => Finset.disjoint_left.mp a (Finset.mem_singleton_self _) i)
     (by rw [Finset.card_singleton] at b;omega)⟩

lemma SubmersiveJet.prod (d : SubmersiveJet ν x θ f) (c : IsCOneAt g θ)
    (j : ConstantOnKernel ν g θ x)
 (z : FixingOtherPoints ν x (fun S => ∀m, ∃v ∈ S, ∀t : ℝ,
      f (θ+t•v) = f θ ∧ g (θ+t•v) = g θ+t•m)) :
    SubmersiveJet ν x θ (fun w => (f w, g w)) where
 cOne := d.cOne.prodMk c
 independent := by
   rw [((d.cOne.differentiableAt one_ne_zero).hasFDerivAt.prodMk
     (c.differentiableAt one_ne_zero).hasFDerivAt).fderiv]
   refine ⟨fun v e => Prod.ext (d.independent.vanishes v e)
       (j.fderiv_eq_zero_on_kernel c _ (e _ (Finset.mem_singleton_self _))), ?_⟩
   rintro u s h ⟨m, n⟩
   obtain ⟨a, y, g'⟩ := d.independent.surjective_fixing u s h m
   obtain ⟨b, i, p⟩ := z u (fun v => Finset.disjoint_left.mp s (Finset.mem_singleton_self _) v)
     (by rw [Finset.card_singleton] at h;omega) (n-fderiv ℝ g θ a)
   exact ⟨a+b, fun l v => (ν l).add_mem (y _ v) (i l v), by
      rw [ContinuousLinearMap.prod_apply, map_add, map_add, g',
         fderiv_apply_eq d.cOne b 0 (fun t => by simpa using (p t).1), add_zero,
         fderiv_apply_eq c b _ (fun t => (p t).2)]
      simp⟩

abbrev Hessian := Space→L[ℝ]Frame

def tangentDerivativeX (a : Frame) (b : Hessian) : ℝ :=
   det (b (tangent a) e₂) (a e₃) + det (a e₂) (b (tangent a) e₃)

variable {z : Θ→TransversePlane} {b : Θ→Hessian} {m : Θ→Frame}

structure JetVariations (ν : X→Submodule ℝ Θ) (x : X) (θ : Θ)
  (z : Θ→TransversePlane) (m : Θ→Frame) (b : Θ→Hessian) : Prop extends SubmersiveJet ν x θ z where
 derivative_cOne : IsCOneAt m θ
 hessian_cOne : IsCOneAt b θ
 derivative_constant : ConstantOnKernel ν m θ x
 hessian_constant : ConstantOnKernel ν b θ x
 prescribe_derivative : FixingOtherPoints ν x fun S => ∀(r : Space→L[ℝ] ℝ) (a : TransversePlane), ∃v ∈ S, ∀t : ℝ,
   z (θ+t•v) = z θ ∧ ∀w, m (θ+t•v) w = m θ w + t • (r w • a)
 prescribe_hessian : FixingOtherPoints ν x fun S => ∀a : TransversePlane, ∃v ∈ S, ∀t : ℝ,
   z (θ+t•v) = z θ ∧ m (θ+t•v) = m θ ∧
    ∀w w', b (θ+t•v) w w' = b θ w w'+t•((w.2.1*w'.2.1) • a)

lemma det_add_smul_left (p q r : TransversePlane) (t : ℝ) :
    det (p+t•r) q = det p q + t * det r q:=by simp [det];ring

lemma det_add_smul_right (p q r : TransversePlane) (t : ℝ) :
    det p (q+t•r)= det p q + t * det p r:=by simp [det];ring

lemma exists_det_eq {p : TransversePlane} (h : p ≠ 0) (y : ℝ) : ∃q, det q p = y := by
 by_cases w : p.1 = 0
 · exact ⟨(y/p.2, 0), by have : p.2 ≠ 0 := fun s => h (Prod.ext w s); simp [det, this]⟩
 exact ⟨(0, -y/p.1), by simp [det, w]⟩

abbrev dr₁ := ContinuousLinearMap.fst ℝ ℝ TransversePlane

abbrev dr₂ := ContinuousLinearMap.fst ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ TransversePlane

abbrev dr₃ := ContinuousLinearMap.snd ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ TransversePlane

namespace JetVariations
variable (h : JetVariations ν x θ z m b)
include h

lemma jet_z : SubmersiveJet ν x θ (fun w => (z w, m w e₃)) := by
 apply h.toSubmersiveJet.prod (h.derivative_cOne.clm_apply contDiffAt_const)
    (fun v s t => by rw [h.derivative_constant v s t])
 intro y d l a
 obtain ⟨v, s, c⟩ := h.prescribe_derivative y d l dr₃ a
 exact ⟨v, s, fun t => ⟨(c t).1, by rw [(c t).2 e₃, show dr₃ e₃ = 1 from rfl, one_smul]⟩⟩

lemma jet_zy : SubmersiveJet ν x θ (fun w => ((z w, m w e₃), m w e₂)) := by
 apply h.jet_z.prod (h.derivative_cOne.clm_apply contDiffAt_const)
    (fun v s t => by rw [h.derivative_constant v s t])
 intro y d l a
 obtain ⟨v, s, c⟩ := h.prescribe_derivative y d l dr₂ a
 refine ⟨v, s, fun t => ⟨Prod.ext (c t).1 ?_, ?_⟩⟩
 · simpa [e₃, dr₂] using (c t).2 e₃
 · simpa [e₂, dr₂] using (c t).2 e₂

lemma jet_vx (g : m θ e₃ ≠ 0) : SubmersiveJet ν x θ (fun w => (z w, vx (m w))) := by
 apply h.toSubmersiveJet.prod (vx_contDiff h.derivative_cOne)
   (fun v s t => by rw [h.derivative_constant v s t])
 intro y d l a
 obtain ⟨n, k⟩ := exists_det_eq g a
 obtain ⟨v, s, c⟩ := h.prescribe_derivative y d l dr₂ n
 refine ⟨v, s, fun t => ⟨(c t).1, ?_⟩⟩
 unfold vx; rw [(c t).2 e₂, (c t).2 e₃, show dr₂ e₃ = 0 from rfl, zero_smul, smul_zero, add_zero,
      show dr₂ e₂ = 1 from rfl, one_smul, det_add_smul_left, k, smul_eq_mul]

omit h in

lemma slope_cOne {I : Type} [NormedAddCommGroup I] [NormedSpace ℝ I] {a : I→Frame} {j : I}
   {r : I→ℝ} (u : IsCOneAt a j) (v : IsCOneAt r j) :
    IsCOneAt (fun w => r w * vx (a w)-vy (a w)) j := by
  refine (v.mul (vx_contDiff u)).sub ?_
  unfold vy det; fun_prop (disch := assumption)

lemma jet_slope {f : Θ→M} (n : SubmersiveJet ν x θ f)
   (k : ∀w, z w = z θ→vx (m w) = vx (m θ)→ f w = f θ)
   (g : m θ e₃ ≠ 0) (r : ℝ) :
    SubmersiveJet ν x θ (fun w => (f w, r*vx (m w)-vy (m w))) := by
 apply n.prod (slope_cOne h.derivative_cOne contDiffAt_const)
   (fun v s t => by rw [h.derivative_constant v s t])
 intro y d l a
 obtain ⟨q, u⟩ := exists_det_eq g a
 obtain ⟨v, s, c⟩ := h.prescribe_derivative y d l dr₁ q
 refine ⟨v, s, ?_⟩
 intro t
 have b:vx (m (θ+t•v))=vx (m θ):= by simp [vx,(c t).2,e₂,e₃,dr₁]
 refine ⟨k _ (c t).1 b, ?_⟩
 rw [b]; unfold vy
 rw [(c t).2 e₁, (c t).2 e₃, show dr₁ e₃ = 0 from rfl, zero_smul, smul_zero, add_zero,
    show dr₁ e₁ = 1 from rfl, one_smul, det_add_smul_right, smul_eq_mul, ←u]
 unfold det;ring

omit h in
lemma tangentDerivative_cOne {I : Type} [NormedAddCommGroup I] [NormedSpace ℝ I] {j : I}
 {a : I→Frame} {b : I→Hessian} (p : IsCOneAt a j) (d : IsCOneAt b j) :
    IsCOneAt (fun w => tangentDerivativeX (a w) (b w)) j := by
 have c : ContDiffAt ℝ 1 (fun w => tangent (a w)) j := by
    unfold tangent vx vy vz det; fun_prop
 have n := d.clm_apply c

 have u : ContDiff ℝ 1 (fun z : Frame×Frame => det (z.2 e₂) (z.1 e₃)+det (z.1 e₂) (z.2 e₃)) := by
    unfold det;fun_prop
 exact u.contDiffAt.comp j (p.prodMk n)

lemma jet_tangentDerivative (g : vy (m θ) ≠ 0) : SubmersiveJet ν x θ
   (fun w => ((z w, vx (m w)), tangentDerivativeX (m w) (b w))) := by
 have k:m θ e₃ ≠ 0:=by intro w; apply g; simp [vy,w,det]
 apply (h.jet_vx k).prod (tangentDerivative_cOne h.derivative_cOne h.hessian_cOne)
   (fun v s t => by rw [h.derivative_constant v s t, h.hessian_constant v s t])
 intro y d l a
 obtain ⟨r, p⟩ := exists_det_eq k (a/vy (m θ))
 obtain ⟨v, s, c⟩ := h.prescribe_hessian y d l r
 refine ⟨v, s, ?_⟩
 intro t
 obtain ⟨w, u, i⟩ := c t
 rw [w, u]
 unfold tangentDerivativeX
 have o : det (vy (m θ) • r) (m θ e₃) = a := by
    calc
      _ = vy (m θ)*det r (m θ e₃):=by simp [det];ring
      _ = _:=by rw [p];field_simp
 rw [i _ e₃, i _ e₂, show e₃.2.1 = 0 from rfl, show e₂.2.1 = 1 from rfl, mul_one, mul_zero,
     zero_smul, smul_zero,
    add_zero, show (tangent (m θ)).2.1 = vy _ from rfl, det_add_smul_left, o, smul_eq_mul]
 constructor; rfl; ring

end JetVariations
end GenericProjection

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

namespace GenericProjection
open scoped ContDiff _root_.Topology Classical
open Set Filter Module

open Function
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F]
 [NormedAddCommGroup G] [NormedSpace ℝ G]

abbrev D {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F]
  (f : E→F) := fderiv ℝ f

lemma derivative_apply {f : E→F} {x : E} (h : SmoothNear f x) (w : E) :
 HasFDerivAt (fun y => D f y w) ((D (D f) x).flip w) x := by
 have a :=
   (((h.self_of_nhds.fderiv_right (m:=∞) (by simp)).differentiableAt
         (by simp)).hasFDerivAt.clm_apply
    (hasFDerivAt_const w x))
 simpa using a

lemma second_derivative_comp {z : E→F} {g : F→G} {x : E} (c : SmoothNear z x)
    (e : SmoothNear g (z x)) (u v : E) :
   D (g ∘ z) x v = D g (z x) (D z x v) ∧
   D (D (g ∘ z)) x u v = D g (z x) (D (D z) x u v)+D (D g) (z x) (D z x u) (D z x v) := by
 have f : ∀ᶠ y in 𝓝 x, D (g ∘ z) y v = D g (z y) (D z y v) := by
   filter_upwards [c, c.self_of_nhds.continuousAt.eventually e] with y a b
   unfold D; rw [fderiv_comp _ (b.differentiableAt (by simp)) (a.differentiableAt (by simp))]
   rfl
 refine ⟨f.self_of_nhds, ?_⟩
 have h := (((e.self_of_nhds.fderiv_right (m:=∞) (by simp)).differentiableAt
    (by simp)).hasFDerivAt.comp x (c.self_of_nhds.differentiableAt (by simp)).hasFDerivAt).clm_apply
    (derivative_apply c v)
 have l : SmoothNear (g ∘ z) x :=
   (c.and (c.self_of_nhds.continuousAt.eventually e)).mono fun _ k => k.2.comp _ k.1
 exact congrArg (fun a : E→L[ℝ]G => a u) ((derivative_apply l v).unique (h.congr_of_eventuallyEq f))

lemma derivative_vx {g : Space→TransversePlane} {x : Space} (h : SmoothNear g x) :
 DifferentiableAt ℝ (fun y => vx (D g y)) x ∧
 D (fun y => vx (D g y)) x (tangent (D g x)) = tangentDerivativeX (D g x) (D (D g) x) := by
 have l := derivative_apply h e₂
 have k := derivative_apply h e₃
 have a := ((l.fst).mul k.snd).sub (l.snd.mul k.fst)
 refine ⟨a.differentiableAt, ?_⟩
 unfold vx det; rw [show D (fun y => (D g y e₂).1* (D g y e₃).2 - (D g y e₂).2*(D g y e₃).1) x = _ from a.fderiv]
 simp [tangentDerivativeX, det]; ring

variable {Θ : Type} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
 {X : Type}

abbrev derivative (ρ : Θ→Space→F) (x : Space) := fun w => D (ρ w) x

abbrev hessian (ρ : Θ→Space→F) (x : Space) := fun w => D (D (ρ w)) x

structure PerturbationJets (ν : X→Submodule ℝ Θ) (x : X) (θ : Θ) (p : Space) (ρ : Θ→Space→F) :
    Prop where
 smoothNear (w : Θ) : SmoothNear (ρ w) p
 base : SubmersiveJet ν x θ (fun w => ρ w p)
 value_constant : ConstantOnKernel ν (fun w => ρ w p) θ x
 derivative_constant : ConstantOnKernel ν (derivative ρ p) θ x
 hessian_constant : ConstantOnKernel ν (hessian ρ p) θ x
 prescribe_derivative : FixingOtherPoints ν x fun S => ∀(r : Space→L[ℝ] ℝ) (a : F), ∃v ∈ S, ∀t : ℝ,
    ρ (θ+t•v) p = ρ θ p ∧ ∀w, derivative ρ p (θ+t•v) w = derivative ρ p θ w + t • (r w • a)
 prescribe_hessian : FixingOtherPoints ν x fun S => ∀a : F, ∃v ∈ S, ∀t : ℝ,
    ρ (θ+t•v) p = ρ θ p ∧ derivative ρ p (θ+t•v) = derivative ρ p θ ∧
    ∀w w', hessian ρ p (θ+t•v) w w' = hessian ρ p θ w w'+t•((w.2.1*w'.2.1) • a)

variable {ν : X→Submodule ℝ Θ} {x : X} {θ : Θ} {p : Space} {ρ : Θ→Space→F} {g : F→TransversePlane}
 (s : PerturbationJets ν x θ p ρ) (e : SmoothNear g (ρ θ p))
 (r : Surjective (D g (ρ θ p)))
local notation "z" => (fun k=> g ∘ ρ k)
include s e r in
lemma PerturbationJets.jetVariations (m : IsCOneAt (derivative z p) θ)
    (d : IsCOneAt (hessian z p) θ) :
 JetVariations ν x θ (fun k => z k p) (derivative z p) (hessian z p) := by
 have a := s.base
 have q : ConstantOnKernel ν (fun k => z k p) θ x :=
   fun v b t => congrArg g (s.value_constant v b t)
 have h {u : Θ} (f : ρ u p = ρ θ p) := second_derivative_comp (s.smoothNear u) (f.symm ▸ e)
 have b' (v) (u : ρ v p = ρ θ p) (b : derivative ρ p v = derivative ρ p θ) :
     derivative z p v = derivative z p θ := by
    dsimp only [derivative] at *;apply ContinuousLinearMap.ext; intro w; rw [(h u 0 w).1, (h rfl 0 w).1, u, b]
 refine { toSubmersiveJet := submersiveJet ?_ q ?_, derivative_cOne := m, hessian_cOne := d, derivative_constant := ?_, hessian_constant := ?_, prescribe_derivative := ?_, prescribe_hessian := ?_ }
 · exact (e.self_of_nhds.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp θ a.cOne
 · intro y n b j
   obtain ⟨w, t⟩ := r j
   obtain ⟨v, n', c⟩ := a.independent.surjective_fixing y
     (by simpa only [Finset.disjoint_singleton_left]) (by rw [Finset.card_singleton];omega) w
   exact ⟨v, n', by
      change D (g ∘ fun k => ρ k p) θ v = _
      unfold D; rw [fderiv_comp θ (e.self_of_nhds.differentiableAt (by simp)) (a.cOne.differentiableAt one_ne_zero),
         ContinuousLinearMap.comp_apply, c];exact t⟩
 · exact fun v i t => b' _ (s.value_constant v i t) (s.derivative_constant v i t)
 · intro v i t
   have e := s.value_constant v i t
   have y := s.derivative_constant v i t
   have o := s.hessian_constant v i t
   dsimp only [derivative, hessian] at *
   apply ContinuousLinearMap.ext; intro w;apply ContinuousLinearMap.ext; intro u;rw [(h e w u).2, (h rfl w u).2, e, y, o]
 · intro y n b ℓ j
   obtain ⟨w, c⟩ := r j
   obtain ⟨v, f, l⟩ := s.prescribe_derivative y n b ℓ w
   refine ⟨v, f, fun t => ⟨congrArg g (l t).1, fun a => ?_⟩⟩
   dsimp only [derivative] at *
   rw [(h (l t).1 0 a).1, (h rfl 0 a).1, (l t).1, (l t).2 a, map_add, map_smul, map_smul, c]
 · intro y n b j
   obtain ⟨w, c⟩ := r j
   obtain ⟨v, f, l⟩ := s.prescribe_hessian y n b w
   refine ⟨v, f, ?_⟩
   intro t;obtain ⟨o, a, e'⟩ := l t
   refine ⟨congrArg g o, b' _ o a, fun m d => ?_⟩
   dsimp only [hessian, derivative] at *
   rw [(h o m d).2, (h rfl m d).2, o, a, e', map_add, map_smul, map_smul, c, add_right_comm]

end GenericProjection

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

namespace GenericProjection
open scoped ContDiff _root_.Topology Classical
open Set Filter Module

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
 {Θ : Type} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

inductive AffineProduct : (E→ℝ) → ℕ→Prop
  | start (a:ℝ): AffineProduct (fun _:E=>a) 0
  | push {u:E→ℝ} {n:ℕ}
     (r : E→L[ℝ]ℝ) (s : ℝ) (p : AffineProduct u n) : AffineProduct (fun x => (r x+s)*u x) (n+1)

lemma AffineProduct.smooth {u : E→ℝ} {n : ℕ} (h : AffineProduct u n) : ContDiff ℝ ∞ u := by
 induction h with
 | start=>exact contDiff_const
 | push r s _ ih=> exact (r.contDiff.add contDiff_const).mul ih

structure InterpolatesPolynomials (b : E→Θ→L[ℝ] F) (N : ℕ) : Prop where
 smooth : ContDiff ℝ ∞ (Function.uncurry fun e θ => b e θ)
 realizes {u : E→ℝ} {n : ℕ} (p : AffineProduct u n) (l : n ≤ N) (x : F) :
   ∃v : Θ, ∀e : E, b e v = u e • x

variable (E F) in
theorem InterpolatesPolynomials.exists_polynomial_family [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] (N : ℕ) :
   ∃(Θ : Type) (_ : NormedAddCommGroup Θ) (_ : NormedSpace ℝ Θ) (_ : FiniteDimensional ℝ Θ),
     ∃b : E→Θ→L[ℝ]F, InterpolatesPolynomials b N := by
 induction N with
 | zero=>
    refine ⟨F, _, _, inferInstance, fun _ => .id _ _, contDiff_snd, ?_⟩
    intro u n t l x;cases t
    · exact ⟨_, fun _ => rfl⟩
    omega
 | succ N ih=>
   obtain ⟨Θ, _, _, _, b, f⟩ := ih
   let M := Θ×(E→L[ℝ] Θ)
   let t : E→M→L[ℝ] F := fun e =>
      b e ∘L ((ContinuousLinearMap.fst ℝ Θ _) +
        ContinuousLinearMap.apply ℝ Θ e ∘L ContinuousLinearMap.snd ℝ Θ _)
   refine ⟨M, _, _, inferInstance, t, ?_, ?_⟩
   · exact f.smooth.comp (contDiff_fst.prodMk
      ((contDiff_snd.fst).add ((contDiff_snd.snd).clm_apply contDiff_fst)))
   rintro u n p d x
   cases p with
   | start a=>
      obtain ⟨v, t'⟩ := f.realizes (AffineProduct.start a) (Nat.zero_le _) x
      exact ⟨(v, 0), by intro e; change b e (v+(0 : E→L[ℝ]Θ) e) = _;simpa using t' e⟩
   | push r s p=>
      obtain ⟨v, e⟩ := f.realizes p (Nat.le_of_succ_le_succ d) x
      refine ⟨(s•v, r.smulRight v), ?_⟩
      intro y
      change b y (s•v+r y • v) = _
      rw [add_comm, ←add_smul, map_smul, e, mul_smul]

def TripleZero (u : E→ℝ) (x : E) :=
 ∃r s : E→ℝ, ContDiff ℝ ∞ r ∧ ContDiff ℝ ∞ s ∧ r x = 0 ∧ ∀y, u y = r y*r y*r y*s y

lemma TripleZero.times {u : E→ℝ} {x : E} (h : TripleZero u x) {v : E→ℝ} (c : ContDiff ℝ ∞ v) :
 TripleZero (fun y => v y*u y) x := by
 obtain ⟨r, s, h', d, n, f⟩ := h
 refine ⟨_, _, h', c.mul d, n, fun y => ?_⟩
 simp only [f];ring

lemma exists_interpolating_product {x : E} [FiniteDimensional ℝ E] (S : Finset E) (g : x ∉ S) :
    ∃u : E→ℝ, AffineProduct u (3*S.card) ∧ u x ≠ 0 ∧ ∀y ∈ S, TripleZero u y := by
 induction S using Finset.induction_on with
 | empty =>exact ⟨_,AffineProduct.start 1,one_ne_zero,by simp⟩
 | @insert a S d ih =>
   simp at g
   obtain ⟨u, k, t, w⟩ := ih g.2
   have y : x-a ≠ 0 := sub_ne_zero.mpr g.1
   let q : ℝ→ₗ[ℝ] E := LinearMap.id.smulRight (x-a)
   obtain ⟨l, m⟩ :=
     LinearMap.exists_leftInverse_of_injective q (LinearMap.ker_eq_bot'.mpr (fun r e => by
      exact (smul_eq_zero.mp (show r•(x-a) = 0 from e)).resolve_right y))
   let B := l.toContinuousLinearMap
   let v := - B a
   have s : ContDiff ℝ ∞ (fun z => B z+v) := B.contDiff.add contDiff_const
   have i : B x+v = 1 := by
      rw [show B x+v=B (x-a) by rw [map_sub,sub_eq_add_neg],
        show x-a=q 1 by simp [q],show B (q 1)=(l ∘ₗ q) 1 from rfl,m,LinearMap.id_apply]
   rw [Finset.card_insert_of_notMem d, mul_add, mul_one]
   refine ⟨_, ((k.push B v).push B v).push B v, by simp [i, t], ?_⟩
   intro r e
   by_cases h : r = a
   · subst r
     refine ⟨_, _, s, k.smooth, add_neg_cancel _, ?_⟩
     intro z;ring
   exact (((w _ ((Finset.mem_insert.mp e).resolve_left h)).times s).times s).times s

end GenericProjection

end

end OAI.Geometry.Skein.Projection
