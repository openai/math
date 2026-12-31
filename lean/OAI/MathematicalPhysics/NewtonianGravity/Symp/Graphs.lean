module

public import OAI.MathematicalPhysics.NewtonianGravity.Symp.Flow
import OAI.MathematicalPhysics.NewtonianGravity.Superpose

@[expose] public section

noncomputable section

open ContinuousLinearMap
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed RealInnerProductSpace Topology

set_option maxSynthPendingDepth 3

namespace OAI.MathematicalPhysics.NewtonianGravity.Symp

open Filter
open Function (uncurry)
open scoped ContDiff

variable {E P Q : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
  {Ω : Bil E} {p : P}

/-! ### Normalizing the linear pairing -/

section
variable [FiniteDimensional ℝ Q]

/-- Given dual frames, in a family, normalize the parametrization of the second to
keep duality. -/
theorem exists_dual_adjust {n : ℕ∞ω} {A B : P → Lin Q E}
    (ha : ContDiffAt ℝ n A p) (hb : ContDiffAt ℝ n B p)
    (h : ∀ x y, Ω (A p x) (B p y) = ⟪x, y⟫) :
    ∃ u : P → Lin Q Q, ContDiffAt ℝ n u p ∧ u p = 1 ∧
      ∀ᶠ z in 𝓝 p, ∀ x y, Ω (A z x) (B z (u z y)) = ⟪x, y⟫ := by
  have := FiniteDimensional.complete ℝ Q
  let T (z) := ((Ω.comp (A z)).flip).comp (B z)
  have ht : ContDiffAt ℝ n T p :=
    (contDiffAt_flip ((contDiffAt_const (c := Ω)).clm_comp ha)).clm_comp hb
  have he (x y) : T p y x = ⟪x, y⟫ := h x y
  have hi : (T p).IsInvertible := by
    apply isInvertible_of_injective _ (finrank_dual Q).symm
    refine (injective_iff_map_eq_zero (T p)).mpr fun y hy => ?_
    rw [← inner_self_eq_zero (𝕜 := ℝ), ← he, hy, zero_apply]
  refine ⟨fun z => (T z).inverse.comp (T p),
    (contDiffAt_inverse ht hi).clm_comp contDiffAt_const,
    ContinuousLinearMap.ext hi.inverse_apply_self, ?_⟩
  filter_upwards [ht.continuousAt.eventually (eventually_isInvertible hi)] with z hz x y
  change T z ((T z).inverse (T p y)) x = _
  rw [hz.self_apply_inverse, he]

end

/-! ### Differentiating a generating relation -/

section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The one-form B(f, dg). -/
def pair1 (B : Lin E (Lin F ℝ)) (f : P → E) (g : P → F) (z : P) : Lin P ℝ :=
  (B (f z)).comp (fderiv ℝ g z)

theorem pair1_apply (B : Lin E (Lin F ℝ)) (f : P → E) (g : P → F) (z v : P) :
    pair1 B f g z v = B (f z) (fderiv ℝ g z v) := rfl

theorem d1_pair1 (B : Lin E (Lin F ℝ)) {f : P → E} {g : P → F}
    (hf : DifferentiableAt ℝ f p) (hg : ContDiffAt ℝ 2 g p) (u v : P) :
    d1 (pair1 B f g) p u v =
      B (fderiv ℝ f p u) (fderiv ℝ g p v) - B (fderiv ℝ f p v) (fderiv ℝ g p u) := by
  refine (d1_along hg (B.differentiableAt.comp p hf) u v).trans ?_
  rw [fderiv_comp p B.differentiableAt hf, B.fderiv, comp_apply, comp_apply]

theorem d1_pair1_comm {f g : P → E}
    (hs : IsSkew Ω) (hf : ContDiffAt ℝ 2 f p) (hg : ContDiffAt ℝ 2 g p) :
    d1 (pair1 Ω f g) p = d1 (pair1 Ω g f) p := by
  refine bil_ext fun u v => ?_
  rw [d1_pair1 Ω (hf.differentiableAt two_ne_zero) hg,
      d1_pair1 Ω (hg.differentiableAt two_ne_zero) hf]
  rw [hs (fderiv ℝ f p u), hs (fderiv ℝ f p v), neg_sub_neg]

theorem pull_add_isotropic {f g : P → E}
    (hs : IsSkew Ω) (hf : ContDiffAt ℝ 2 f p) (hg : DifferentiableAt ℝ g p)
    (h₁ : Preserves 0 Ω (fderiv ℝ f p)) (h₂ : Preserves 0 Ω (fderiv ℝ g p)) :
    pull Ω (fderiv ℝ (f + g) p) = d1 (pair1 Ω g f) p := by
  rw [fderiv_add (hf.differentiableAt two_ne_zero) hg]
  refine bil_ext fun u v => ?_
  rw [pull_apply, d1_pair1 Ω hg hf]
  simp only [add_apply, map_add, h₁ _ _, h₂ _ _, zero_apply, zero_add, add_zero]
  rw [hs (fderiv ℝ f p u), sub_eq_add_neg]

theorem d1_pair1_canon (z : Q × Q) :
    d1 (pair1 (innerSL ℝ) Prod.fst Prod.snd) z = canon Q := by
  refine bil_ext fun x y =>
    (d1_pair1 _ differentiableAt_fst contDiffAt_snd x y).trans ?_
  rw [fderiv_fst, fderiv_snd]
  exact (canon_apply Q x y).symm

end

/-! ### Construction

Seek the chart in the form

`(q, w) ↦ a(u) + (b(v) - b(0))`,

so its mixed form, by isotropy of both summands, is the exterior derivative of

`Ω(b(v) - b(0), da(u))`.

Thus a covector dual to u can be read from the second axis parameter v. Normalize that
covector coordinate by w, the value the second axis parameter would take over u = 0,
so the above one-form becomes (writing A = a'(0))

`Ω(b(w) - b(0), A du)`.

Its exterior derivative is also that of `Ω(Au, db(w))`. Use the cotangent lift to q,
requiring this last one-form be q dw.

Here are the resulting implicit equations.
-/

private def residual (Ω : Bil E) (a b : Q → E) (z uv : Q × Q) :
    Lin Q ℝ × Lin Q ℝ :=
  ((Ω (fderiv ℝ a 0 uv.1)).comp (fderiv ℝ b z.2) - innerSL ℝ z.1,
   (Ω (b uv.2 - b 0)).comp (fderiv ℝ a uv.1) -
     (Ω (b z.2 - b 0)).comp (fderiv ℝ a 0))

private def result (a b : Q → E) (g : Q × Q → Q × Q) (z : Q × Q) : E :=
  a (g z).1 + (b (g z).2 - b 0)

section
variable {a b : Q → E} {z : Q × Q}

private theorem residual_inl
    (hd : ∀ x y, Ω (fderiv ℝ a 0 x) (fderiv ℝ b 0 y) = ⟪x, y⟫) (x : Q) :
    residual Ω a b (x, 0) (x, 0) = 0 := by
  simp only [residual, sub_self, Ω.map_zero, zero_comp]
  exact Prod.ext (sub_eq_zero.mpr (ContinuousLinearMap.ext fun y => hd x y)) rfl

private theorem residual_inr (Ω : Bil E) (a b : Q → E) (x : Q) :
    residual Ω a b (0, x) (0, x) = 0 := by
  simp only [residual, ContinuousLinearMap.map_zero, zero_comp, sub_self]
  rfl

private theorem derivative_axes {r : Q × Q → E × E} (hr : DifferentiableAt ℝ r (0, 0))
    {a b : Q → E} {A B : Lin Q E} (ha : HasFDerivAt a A 0) (hb : HasFDerivAt b B 0)
    (he : ∀ x, r (x, 0) = (a x, 0) ∧ r (0, x) = (0, b x)) (u v : Q) :
    fderiv ℝ r (0, 0) (u, v) = (A u, B v) := by
  have h₁ := (ha.prodMk (hasFDerivAt_const (0 : E) _)).fderiv
  have h₂ := ((hasFDerivAt_const (0 : E) _).prodMk hb).fderiv
  rw [← funext (fun x => (he x).1), fderiv_slice_left hr] at h₁
  rw [← funext (fun x => (he x).2), fderiv_slice_right hr] at h₂
  have hu : fderiv ℝ r (0, 0) (u, 0) = (A u, 0) := DFunLike.congr_fun h₁ u
  have hv : fderiv ℝ r (0, 0) (0, v) = (0, B v) := DFunLike.congr_fun h₂ v
  simpa only [← map_add, Prod.mk_add_mk, zero_add, add_zero] using congrArg₂ (· + ·) hu hv

/-- The residual, at zero input, linearized in (u, v), is block diagonal with
inner product and its negative on the diagonal. -/
private theorem residual_iso [FiniteDimensional ℝ Q]
    (hs : IsSkew Ω) (hd : ∀ x y, Ω (fderiv ℝ a 0 x) (fderiv ℝ b 0 y) = ⟪x, y⟫)
    (hb : DifferentiableAt ℝ b 0)
    (hr : DifferentiableAt ℝ (residual Ω a b 0) 0) :
    (fderiv ℝ (residual Ω a b 0) 0).IsInvertible := by
  refine isInvertible_of_injective ?_ ?dim
  case dim =>
    rw [Module.finrank_prod, Module.finrank_prod, finrank_dual]
  refine (injective_iff_map_eq_zero _).mpr ?_
  rintro ⟨u, v⟩ h
  let L := (precomp ℝ (fderiv ℝ a 0)).comp Ω
  have he x : residual Ω a b 0 (x, 0) = (innerSL ℝ x, 0) ∧
      residual Ω a b 0 (0, x) = (0, L (b x - b 0)) := by
    simp only [residual, Prod.fst_zero, Prod.snd_zero, sub_self,
      ContinuousLinearMap.map_zero, zero_comp, sub_zero]
    exact ⟨Prod.ext (ContinuousLinearMap.ext fun y => hd x y) rfl, rfl⟩
  have hz : (innerSL ℝ u, L (fderiv ℝ b 0 v)) = 0 :=
    (derivative_axes hr (innerSL ℝ).hasFDerivAt
      (L.hasFDerivAt.comp 0 (hb.hasFDerivAt.sub_const (b 0))) he u v).symm.trans h
  have hu : ⟪u, u⟫ = 0 := DFunLike.congr_fun (congrArg Prod.fst hz) u
  have hv : Ω (fderiv ℝ b 0 v) (fderiv ℝ a 0 v) = 0 :=
    DFunLike.congr_fun (congrArg Prod.snd hz) v
  rw [hs, hd, neg_eq_zero] at hv
  exact Prod.ext (inner_self_eq_zero.mp hu) (inner_self_eq_zero.mp hv)

private theorem residual_preserves {s : Q × Q → Q × Q}
    (hs : IsSkew Ω)
    (ha : ContDiffAt ℝ 2 a (s z).1) (hb : DifferentiableAt ℝ b (s z).2)
    (hb₂ : ContDiffAt ℝ 2 b z.2)
    (ia : Preserves 0 Ω (fderiv ℝ a (s z).1)) (ib : Preserves 0 Ω (fderiv ℝ b (s z).2))
    (hc : ContDiffAt ℝ 2 s z) (hr : ∀ᶠ y in 𝓝 z, residual Ω a b y (s y) = 0) :
    Preserves (canon Q) Ω (fderiv ℝ (result a b s) z) := by
  let u := fun y => (s y).1
  let v := fun y => (s y).2
  let A := fderiv ℝ a 0
  let f := a ∘ u
  let g := fun y => b (v y) - b 0
  let h := A ∘ u
  let k := fun y : Q × Q => b y.2 - b 0
  have cu : ContDiffAt ℝ 2 u z := hc.fst
  have cv : DifferentiableAt ℝ v z := (hc.differentiableAt two_ne_zero).snd
  have ch : ContDiffAt ℝ 2 h z := A.contDiff.contDiffAt.comp z cu
  have ck : ContDiffAt ℝ 2 k z :=
    (hb₂.comp z contDiffAt_snd).sub contDiffAt_const
  have pf : Preserves 0 Ω (fderiv ℝ f z) := by
    rw [show f = a ∘ u from rfl, fderiv_comp z (f := u)
      (ha.differentiableAt two_ne_zero) (cu.differentiableAt two_ne_zero)]
    exact ia.comp fun _ _ => rfl
  have pg : Preserves 0 Ω (fderiv ℝ g z) := by
    unfold g
    rw [fderiv_sub_const, fderiv_fun_comp z (f := v) hb cv]
    exact ib.comp fun _ _ => rfl
  rw [preserves_iff]
  calc
    _ = d1 (pair1 Ω g f) z :=
      pull_add_isotropic hs (ha.comp (f := u) z cu)
        ((hb.comp (f := v) z cv).sub_const _) pf pg
    _ = d1 (pair1 Ω k h) z := by
      apply d1_congr
      have ea := cu.continuousAt.eventually (eventually_diff ha (by decide))
      filter_upwards [hr, ea, eventually_diff cu (by decide)] with y hy da du
      rw [residual, Prod.ext_iff] at hy
      rw [pair1, pair1]
      dsimp only [f, h]
      rw [fderiv_comp y da du, fderiv_comp y A.differentiableAt du, A.fderiv]
      have he : (Ω (g y)).comp (fderiv ℝ a (u y)) = (Ω (k y)).comp A :=
        sub_eq_zero.mp hy.2
      rw [← comp_assoc, he, comp_assoc]
    _ = d1 (pair1 Ω h k) z := d1_pair1_comm hs ck ch
    _ = d1 (pair1 (innerSL ℝ) Prod.fst Prod.snd) z := by
      apply d1_congr
      have eb := (continuousAt_snd (p := z)).eventually (eventually_diff hb₂ (by decide))
      filter_upwards [hr, eb] with y hy db
      rw [residual, Prod.ext_iff] at hy
      have he : (Ω (h y)).comp (fderiv ℝ b y.2) = innerSL ℝ y.1 :=
        sub_eq_zero.mp hy.1
      rw [pair1, pair1]
      unfold k
      rw [fderiv_sub_const, fderiv_fun_comp y (f := Prod.snd) db differentiableAt_snd,
          ← comp_assoc, he]
    _ = canon Q := d1_pair1_canon z

end

section
variable {a b : P → Q → E}

private theorem residual_cd
    (ha : ContDiffAt ℝ ω (uncurry a) (p, 0))
    (hb : ContDiffAt ℝ ω (uncurry b) (p, 0)) :
    ContDiffAt ℝ ω (uncurry fun z : P × Q × Q => residual Ω (a z.1) (b z.1) z.2)
      ((p, 0), 0) := by
  have da := contDiffAt_slice_fderiv ha (m := ω) le_top
  have db := contDiffAt_slice_fderiv hb (m := ω) le_top
  let x : (P × Q × Q) × Q × Q := ((p, 0), 0)
  have cx : ContDiffAt ℝ ω id x := contDiffAt_id
  have r := cx.fst.fst
  have q := cx.fst.snd.fst
  have w := cx.fst.snd.snd
  have u := cx.snd.fst
  have v := cx.snd.snd
  have z : ContDiffAt ℝ ω (fun _ => (0 : Q)) x := contDiffAt_const
  have co : ContDiffAt ℝ ω (fun _ => Ω) x := contDiffAt_const
  have da₀ := da.comp₂ r z
  have b₀ := hb.comp₂ r z
  have fst :=
    ((co.clm_apply (da₀.clm_apply u)).clm_comp (db.comp₂ r w)).sub
      ((innerSL ℝ).contDiff.contDiffAt.comp x q)
  have snd :=
    ((co.clm_apply ((hb.comp₂ r v).sub b₀)).clm_comp (da.comp₂ r u)).sub
      ((co.clm_apply ((hb.comp₂ r w).sub b₀)).clm_comp da₀)
  have h := fst.prodMk snd
  exact h

private theorem exists_residual [CompleteSpace P] [FiniteDimensional ℝ Q]
    (hs : IsSkew Ω)
    (ha : ContDiffAt ℝ ω (uncurry a) (p, 0))
    (hb : ContDiffAt ℝ ω (uncurry b) (p, 0))
    (hd : ∀ᶠ r in 𝓝 p, ∀ x y, Ω (fderiv ℝ (a r) 0 x) (fderiv ℝ (b r) 0 y) = ⟪x, y⟫) :
    ∃ s : P → Q × Q → Q × Q, s p 0 = 0 ∧ ContDiffAt ℝ ω (uncurry s) (p, 0) ∧
      (∀ᶠ z in 𝓝 (p, 0), residual Ω (a z.1) (b z.1) z.2 (s z.1 z.2) = 0) ∧
      ∀ᶠ z in 𝓝 (p, 0), s z.1 (z.2, 0) = (z.2, 0) ∧ s z.1 (0, z.2) = (0, z.2) := by
  have := FiniteDimensional.complete ℝ Q
  let R (z : P × Q × Q) := residual Ω (a z.1) (b z.1) z.2
  have c : ContDiffAt ℝ ω (uncurry R) ((p, 0), 0) :=
    residual_cd ha hb
  have hi : (fderiv ℝ (R (p, 0)) 0).IsInvertible :=
    residual_iso hs hd.self_of_nhds (slice_diff (hb.differentiableAt (by simp)))
      (slice_diff (g := R) (x := (p, 0)) (c.differentiableAt (by simp)))
  obtain ⟨s, sz, cs, hr, hu⟩ := exists_implicit c (by simp) (residual_inr Ω _ _ 0) hi
  refine ⟨fun p z => s (p, z), sz, cs, hr, ?_⟩
  have r : Tendsto Prod.fst (𝓝 (p, (0 : Q))) (𝓝 p) := continuousAt_fst
  have q : Tendsto Prod.snd (𝓝 (p, (0 : Q))) (𝓝 (0 : Q)) := continuousAt_snd
  have z₀ : Tendsto (fun _ => (0 : Q)) (𝓝 (p, (0 : Q))) (𝓝 0) := tendsto_const_nhds
  have l := q.prodMk_nhds z₀
  have t := z₀.prodMk_nhds q
  filter_upwards [((r.prodMk_nhds l).prodMk_nhds l).eventually hu,
    ((r.prodMk_nhds t).prodMk_nhds t).eventually hu, r.eventually hd] with z hl ht hd
  exact ⟨hl.mp (residual_inl hd z.2), ht.mp (residual_inr Ω _ _ z.2)⟩

/-- Chart along a pair of Lagrangian axes.

Two analytic parametrizations of transverse Lagrangians through a common basepoint
can be extended to a symplectic chart provided their isolated linear data at the
basepoint induce the canonical pairing. Everything works in analytic families.
Actually neither dimension nor nondegeneracy hypotheses on the target are required:
under the isotropy and pairing hypotheses we give the extension and form
preservation (hence locally in each slice an embedding, an implication not
needed here).

Here the family parameter is in P, `(q, w) : Q × Q` are chart variables. -/
theorem exists_axes [CompleteSpace P] [FiniteDimensional ℝ Q]
    (hs : IsSkew Ω)
    (ha : ContDiffAt ℝ ω (uncurry a) (p, 0))
    (hb : ContDiffAt ℝ ω (uncurry b) (p, 0))
    (he : ∀ᶠ r in 𝓝 p, a r 0 = b r 0)
    (hd : ∀ᶠ r in 𝓝 p, ∀ x y, Ω (fderiv ℝ (a r) 0 x) (fderiv ℝ (b r) 0 y) = ⟪x, y⟫)
    (ia : ∀ᶠ z in 𝓝 (p, 0), Preserves 0 Ω (fderiv ℝ (a z.1) z.2))
    (ib : ∀ᶠ z in 𝓝 (p, 0), Preserves 0 Ω (fderiv ℝ (b z.1) z.2)) :
    ∃ c : P → Q × Q → E, ContDiffAt ℝ ω (uncurry c) (p, 0) ∧
      (∀ᶠ z in 𝓝 (p, 0), c z.1 (z.2, 0) = a z.1 z.2 ∧ c z.1 (0, z.2) = b z.1 z.2) ∧
      ∀ᶠ z in 𝓝 (p, 0), Preserves (canon Q) Ω (fderiv ℝ (c z.1) z.2) := by
  obtain ⟨s, sz, cs, hr, haxes⟩ := exists_residual hs ha hb hd
  have ds : uncurry s (p, 0) = 0 := sz
  have au : ContDiffAt ℝ ω (uncurry a) (p, (uncurry s (p, 0)).1) := by rw [ds]; exact ha
  have bv : ContDiffAt ℝ ω (uncurry b) (p, (uncurry s (p, 0)).2) := by rw [ds]; exact hb
  refine ⟨fun r => result (a r) (b r) (s r), ?_, ?_, ?_⟩
  · exact (au.comp₂ contDiffAt_fst cs.fst).add
      ((bv.comp₂ contDiffAt_fst cs.snd).sub (hb.comp₂ contDiffAt_fst contDiffAt_const))
  · have r : Tendsto Prod.fst (𝓝 (p, (0 : Q))) (𝓝 p) := continuousAt_fst
    filter_upwards [haxes, r.eventually he] with z h he
    simp only [result, h.1, h.2, he, sub_self, add_zero, add_sub_cancel, and_self]
  · have r : Tendsto Prod.fst (𝓝 (p, (0 : Q × Q))) (𝓝 p) := continuousAt_fst
    have t := r.prodMk_nhds cs.continuousAt.fst
    have t' := r.prodMk_nhds cs.continuousAt.snd
    simp only [ds] at t t'
    have w : Tendsto (fun z => (z.1, z.2.2)) (𝓝 (p, (0 : Q × Q))) (𝓝 (p, 0)) :=
      r.prodMk_nhds continuousAt_snd.snd
    have ca := ((ha.of_le (show (2 : ℕ∞ω) ≤ ω from le_top)).eventually (by decide))
    have cb := ((hb.of_le (show (2 : ℕ∞ω) ≤ ω from le_top)).eventually (by decide))
    have es := ((cs.of_le (show (2 : ℕ∞ω) ≤ ω from le_top)).eventually (by decide))
    filter_upwards [es, t.eventually (ca.and ia),
      t'.eventually (cb.and ib), w.eventually cb, hr.eventually_nhds]
      with z cs ca cb cw hr
    have hz : Tendsto (fun y => (z.1, y)) (𝓝 z.2) (𝓝 z) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    exact residual_preserves hs (slice_cd ca.1) ((slice_cd cb.1).differentiableAt two_ne_zero)
      (slice_cd cw) ca.2 cb.2 (slice_cd cs) (hz.eventually hr)

end

end OAI.MathematicalPhysics.NewtonianGravity.Symp
