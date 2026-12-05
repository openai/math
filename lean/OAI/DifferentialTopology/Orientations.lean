module

public import OAI.DifferentialTopology.Frames

/-! Orientations of tangent frames, their products and their transformation rules. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {X Y Z E F H : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y] [TopologicalSpace Z] [SmoothRetract Z]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
 [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

section
variable {x : X}

/-- Sign of a tangent frame relative to the reference coframe and orientation. -/
def frameSign (L:X→Ambient X→L[ℝ] E) (t:X→ℤˣ) (x:X)(A:E→L[ℝ] Ambient X):ℤˣ:=
 t x * detSign (L x ∘L A)

variable {L:X→Ambient X→L[ℝ] E}{t:X→ℤˣ}

lemma frameSign_comp {C:E→L[ℝ] Ambient X}
    (c : TangentFrame x C (L x)) (t : X → ℤˣ)
    {A:E→L[ℝ] Ambient X}{M:Ambient X→L[ℝ] E}{p:E→L[ℝ] E}
    (a : TangentFrame x A M) (r : p.IsInvertible) :
    frameSign L t x (A ∘L p)= frameSign L t x A * detSign p:=by
 rw[frameSign, frameSign, mul_assoc,←detSign_comp (c.link a) r]; rfl

omit [FiniteDimensional ℝ E] in
lemma frameSign_self {C:E→L[ℝ] Ambient X}
    (c : TangentFrame x C (L x)) (t : X → ℤˣ) : frameSign L t x C = t x := by
 rw[frameSign,show L x ∘L C=1 from ContinuousLinearMap.ext c.leftInverse,detSign_one,mul_one]

namespace Orientation

def productCoframe (b : Orientation X E) (c : Orientation Y F) (z : X×Y) :=
 ((b.exists_frame z.1).choose_spec.choose.prodMap (c.exists_frame z.2).choose_spec.choose)
def productSign (b : Orientation X E) (c : Orientation Y F) (z : X×Y) : ℤˣ :=
 b.frameSign z.1 ((b.exists_frame z.1).choose) * c.frameSign z.2 ((c.exists_frame z.2).choose)

variable (b : Orientation X E) (c : Orientation Y F)
lemma product_frame_sign {y:Y}{A:E→L[ℝ] Ambient X}{B:F→L[ℝ] Ambient Y}
    {M:Ambient X→L[ℝ] E}{N:Ambient Y→L[ℝ] F}
    (a : TangentFrame x A M) (d : TangentFrame y B N) :
    DifferentialTopology.frameSign (productCoframe b c) (productSign b c) (x, y) (A.prodMap B) =
       b.frameSign x A * c.frameSign y B := by
 have u := (b.exists_frame x).choose_spec.choose_spec
 have v := (c.exists_frame y).choose_spec.choose_spec
 rw[b.change_frame u a, c.change_frame v d, mul_mul_mul_comm,
    ←detSign_prod (u.link a) (v.link d)]
 rfl

def prod : Orientation (X×Y) (E×F) where
 frameSign := DifferentialTopology.frameSign (productCoframe b c) (productSign b c)
 transformationRule {x A L} d {p} h := frameSign_comp (x := x) (L := productCoframe b c)
   ((b.exists_frame x.1).choose_spec.choose_spec.sep (c.exists_frame x.2).choose_spec.choose_spec) _ d h
 localFrame z := by
    obtain ⟨A, M, e, f, g⟩ := b.localFrame z.1
    obtain ⟨B, N, r, s, t⟩ := c.localFrame z.2
    refine ⟨fun q => (A q.1).prodMap (B q.2),
            fun q => (M q.1).prodMap (N q.2),?_,?_,?_⟩
    · change ContinuousAt (fun q : X×Y => (ContinuousLinearMap.prodMapL ℝ _ _ _ _) (A q.1, B q.2)) _; fun_prop
    · change ContinuousAt (fun q : X×Y => (ContinuousLinearMap.prodMapL ℝ _ _ _ _) (M q.1, N q.2)) _; fun_prop
    filter_upwards[continuousAt_fst.eventually g, continuousAt_snd.eventually t] with q u v
    refine ⟨u.1.sep v.1,?_⟩
    cases q; cases z
    rw[product_frame_sign _ _ u.1 v.1, product_frame_sign _ _ g.self_of_nhds.1 t.self_of_nhds.1, u.2, v.2]

lemma sign_prod {y:Y}{A:E→L[ℝ] Ambient X}{B:F→L[ℝ] Ambient Y}
    {M:Ambient X→L[ℝ] E}{N:Ambient Y→L[ℝ] F}
    (a : TangentFrame x A M) (d : TangentFrame y B N) :
    (b.prod c).frameSign (x, y) (A.prodMap B) = b.frameSign x A * c.frameSign y B := product_frame_sign b c a d
end Orientation
end

section
variable {W : Type} [TopologicalSpace W][SmoothRetract W]

lemma differential_apply_split {x : X} {z : Z} {f : X → Y} {g : Z → W}
    (a : SmoothAt f x) (b : SmoothAt g z) (v : Ambient (X×Z)) :
    differential (Prod.map f g) (x, z) v = (differential f x v.1, differential g z v.2) := by
    rw [show Prod.map f g = (fun p : X×Z => (f p.1, g p.2)) from rfl]
    simp only[differentialProc, a.differential_project, b.differential_project]

lemma orientationSign_prod
    (a : Orientation X E) (b : Orientation Y E) (c : Orientation Z F) (d : Orientation W F)
    {x : X} {z : Z} {f : X → Y} {g : Z → W}
    (m : LocalDiffeoAt f x) (n : LocalDiffeoAt g z) :
    orientationSign (a.prod c) (b.prod d) (Prod.map f g) (x, z) = orientationSign a b f x * orientationSign c d g z := by
 obtain ⟨A, L, i⟩ := a.exists_frame x; obtain ⟨B, M, j⟩ := c.exists_frame z
 have e:differential (Prod.map f g) (x,z) ∘L (A.prodMap B)= (differential f x ∘L A).prodMap (differential g z ∘L B):=by
    have pf := m.smoothAt
    have pg := n.smoothAt
    refine ContinuousLinearMap.ext fun _ =>?_
    rw[ContinuousLinearMap.comp_apply, differential_apply_split pf pg]
    rfl
 rw [orientationSign_eq _ _ (m.prodMap n) (i.sep j), e]
 have t := (Orientation.sign_prod b d (i.forward m) (j.forward n))
 change ((b.prod d).frameSign (f x, g z) _) = _ at t
 rw [show Prod.map f g (x, z) = (f x, g z) from rfl, t, Orientation.sign_prod a c i j,
    orientationSign_eq _ _ m i, orientationSign_eq _ _ n j, mul_mul_mul_comm]
end

section

lemma isomorphismLocus_tri {P:E→L[ℝ] E}{Q:F→L[ℝ] F}
    {L:E×F→L[ℝ] E×F}
    (a : P.IsInvertible) (b : Q.IsInvertible)
    (v :∀ w, L (w, 0) = (P w, 0)) (q :∀ w, (L w).2 = Q w.2) : L.IsInvertible := by
 apply iso_inj
 intro u w r
 have s : L (u-w) = 0 := (map_sub _ _ _).trans (sub_eq_zero.mpr r)
 have e : (u-w).2 = 0 := b.injective (by rw[← q, s, map_zero]; rfl)
 have t : L ((u-w).1, 0) = 0 := (congrArg L (Prod.ext rfl e.symm : ((u-w).1, (0 : F)) = u-w)).trans s
 exact sub_eq_zero.mp (Prod.ext (a.injective
    (by rw[v] at t; rw[Prod.fst_zero, map_zero]; exact congrArg Prod.fst t)) e)

lemma detSign_tri {P:E→L[ℝ] E}{Q:F→L[ℝ] F}
    {L:E×F→L[ℝ] E×F}
    (a : P.IsInvertible) (b : Q.IsInvertible)
    (v :∀ w, L (w, 0) = (P w, 0)) (q :∀ w, (L w).2 = Q w.2) :
    detSign L = detSign P*detSign Q := by
 let B := P.prodMap Q
 let A(t:ℝ):=L+t • (B-L)
 have e (u : E×F) : (B u).2 = Q u.2 := rfl
 have r (t) : (A t).IsInvertible := by

    refine isomorphismLocus_tri a b (fun w =>?_) (fun w =>?_)
    · unfold A; rw[add_apply, smul_apply, sub_apply, v, show B (w, 0) = (P w, Q 0) from rfl,
       map_zero, sub_self, smul_zero, add_zero]
    unfold A; rw[add_apply, smul_apply, sub_apply]
    simp [q, e]
 have := detSign_along isPreconnected_Icc (f := A) (by unfold A; fun_prop)
    (fun _ _ => r _) zero_mem_timeInterval one_mem_timeInterval
 simp [A] at this
 rw[this]; exact detSign_prod a b

/-- Comparing orientation signs for two thickenings. -/
lemma orientationSign_frameTransition {x : X} {f : X → Y} {j h : X×F → Y}
    (u : Orientation (X×F) (E×F)) (w : Orientation Y (E×F))
    (a : ThickeningAt j f x) (b : ThickeningAt h f x) :
    orientationSign u w j (x, 0) = orientationSign u w h (x, 0) * detSign (frameTransition j h x) := by
 -- Obtain a tangent frame from equality of dimensions.
 have d : localDim x = finrank ℝ E := by
    have r := u.height (x, (0 : F))
    rw [localDim_split, localDim_eq_finrank, finrank_prod] at r
    exact Nat.add_right_cancel r
 obtain ⟨p, _, c⟩ := has_chart x E d
 let e := c.localDiffeoAt.coordinate
 let r := e.sep (tangentFrame_id (0 : F))
 have i := r.forward a.localDiffeoAt
 have t := r.forward b.localDiffeoAt
 rw [a.apply_zero] at i; rw[b.apply_zero] at t
 rw [orientationSign_eq _ _ a.localDiffeoAt r, orientationSign_eq _ _ b.localDiffeoAt r, a.apply_zero, b.apply_zero,
    w.change_frame t i, mul_assoc]
 congr 2

 rw [detSign_tri (iso_one E) (a.invert b), detSign_one, one_mul]
 · intro z
   have v (t : Ambient X) : differential j (x, 0) (t, 0) = differential h (x, 0) (t, 0) := by
     rw[a.der, b.der]; simp

   show Prod.map (differential p x) id (inverseDifferential h (x, 0) (differential j (x, 0) (inverseDifferential p x z, 0))) = (z, 0)
   rw[v, b.localDiffeoAt.inv_left, tangentProjection_mk]; exact Prod.ext
      ((c.localDiffeoAt.smoothAt.differential_project _).trans (e.leftInverse _)) (map_zero _)
 · intro z
   change normalCoordinate h x (differential j (x, 0) (inverseDifferential p x z.1, z.2)) = _
   rw[a.der, map_add, b.normalCoordinate_base, zero_add]
   rfl
end

end DifferentialTopology

end

end

end OAI
