module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Local
import OAI.MathematicalPhysics.NewtonianGravity.Analytic
import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic

/-!
# Estimates on analytic germs

This file wraps `AEst` (radius 1, at each fixed center). In particular
the germ estimate is independent of representative, preserved under
the basic algebraic operations on analytic germs with the expected
weights, and behaves well with respect to `aggregate`.
-/

public section
noncomputable section
open Filter Topology Asymptotics

namespace OAI.MathematicalPhysics.NewtonianGravity.Three
open scoped FastNormed

variable {ι κ : Type} {l : Filter ι} {u : Filter κ} {ρ : κ → ι}
  {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {S : Set E} {T : Set G}

variable {w v : ι → ℝ} {a b : LGerm l S F}

open Metric in
lemma Approaches.abound {S : Set E} {M : ι → Set E} {f : ι → E → F}
    {r : ι → ℝ} (h : Approaches l S M)
    (hf : LocEst l S w f)
    (hr : Tendsto r l (𝓝 0))
    (hw : ∀ C : ℝ, ∀ᶠ i in l, C * |w i| ≤ v i) :
    ∀ᶠ i in l, ∀ x ∈ M i, ABound (r i) (f i) x (v i) := by
  refine h.local (P := fun z => ABound (r z.1) (f z.1) z.2 (v z.1)) ?_
  refine ADom.eventually_local.mpr fun x hx => ?_
  obtain ⟨d, hd, C, -, h⟩ := (hf x hx).bound
  simp only [Pi.one_apply, mul_one] at h
  have h' := h.and ((hw C).and (hr.eventually (ge_mem_nhds (half_pos hd))))
  refine eventually_prod_iff.mpr ⟨_, h', _, closedBall_mem_nhds x (half_pos hd), ?_⟩
  rintro i ⟨g, t, u⟩ y hy
  exact (g.mono t).move ((add_le_add hy u).trans (add_halves d).le)

/-- Transfer estimates to any representative. -/
theorem AGerm.Rep.gest_iff {f} (h : a.Rep f) :
    GEst w a ↔ LocEst l S w f := by
  have e (x) (hx : x ∈ S) :
      ∀ᶠ z in near l (fun _ => x) (fun _ => 1), a.rep z.1 z.2 = f z.1 z.2 := by
    rw [near_const]
    exact ADom.eventually_local.mp h.rep_eq x hx
  exact ⟨fun ha x hx => (ha x hx).congr ((e x hx).mono fun _ => Eq.symm),
    fun ha x hx => (ha x hx).congr (e x hx)⟩

theorem AGerm.Rep.gest {f} (h : a.Rep f) (ha : LocEst l S w f) :
    GEst w a :=
  h.gest_iff.mpr ha

theorem GEst.loc (ha : GEst w a) {f} (h : a.Rep f) : LocEst l S w f :=
  h.gest_iff.mp ha

namespace LocEst

variable {f g : ι → E → F}

theorem analytic (h : LocEst l S w f) : (ADom.local l S).Analytic f :=
  ADom.eventually_local.mpr fun x hx =>
    (near_const x) ▸ (h x hx).analyticAt

theorem safe_rep (h : LocEst l S w f) :
    (AGerm.safe f : LGerm l S F).Rep f :=
  AGerm.safe_rep h.analytic

theorem gest (h : LocEst l S w f) :
    GEst w (AGerm.safe f : LGerm l S F) :=
  h.safe_rep.gest h

theorem mono (h : LocEst l S w f) (h' : w =O[l] v) : LocEst l S v f :=
  fun x hx => (h x hx).mono h'

theorem reindex (h : LocEst l S w f) (e : Tendsto ρ u l) :
    LocEst u S (w ∘ ρ) (f ∘ ρ) :=
  fun x hx => (h x hx).reindex e

theorem reidx_safe (h : LocEst l S w f) (e : Tendsto ρ u l) :
    (AGerm.safe f : LGerm l S F).reidx e = AGerm.safe (f ∘ ρ) :=
  (h.safe_rep.reidx e).eq' (h.reindex e).safe_rep

theorem congr (h : LocEst l S w f)
    (e : ∀ᶠ z in (ADom.local l S).filter, f z.1 z.2 = g z.1 z.2) :
    LocEst l S w g :=
  (h.safe_rep.congr e).gest_iff.mp h.gest

/-- Uniformity over all varying centers with compactness in the domain. -/
theorem move (h : LocEst l S w f)
    (e : Tendsto ρ u l) {y : κ → E} (hy : Lands y u S) :
    AEst u y 1 (f ∘ ρ) (w ∘ ρ) :=
  AEst.ultra fun v hv => by
    obtain ⟨x, hx, hy⟩ := hy v hv
    exact ((h x hx).reindex (e.mono_left hv)).move ((isLittleO_one_iff ℝ).mpr (by
      simpa only [sub_self] using hy.sub_const x))

theorem comp (h : LocEst l S w f) {φ : ι → G → E} (ha : LocEst l T 1 φ)
    (ht : ∀ z ∈ T, Lands (φ · z) l S) :
    LocEst l T w (fun i => f i ∘ φ i) :=
  fun z hz => (h.move tendsto_id (ht z hz)).comp (ha z hz)

end LocEst

namespace GEst

theorem aest {f} (ha : GEst w a) (h : a.Rep f) {x} (hx : x ∈ S) :
    AEst l (fun _ => x) 1 f w :=
  h.gest_iff.mp ha x hx

theorem mono (ha : GEst w a) (h : w =O[l] v) : GEst v a :=
  LocEst.mono ha h

theorem reidx (ha : GEst w a) (h : Tendsto ρ u l) :
    GEst (w ∘ ρ) (a.reidx h) :=
  (a.rep_ok.reidx h).gest (LocEst.reindex ha h)

theorem isBigO (ha : GEst w a) {x} (hx : x ∈ S) :
    (fun i => a.rep i x) =O[l] w :=
  (ha x hx).isBigO

theorem zero : GEst w (0 : LGerm l S F) :=
  AGerm.zero_rep.gest fun _ _ => AEst.zero (.of_forall fun _ => zero_lt_one)

theorem add (ha : GEst w a) (hb : GEst w b) : GEst w (a + b) :=
  (a.rep_ok.add b.rep_ok).gest fun x hx => (ha x hx).add (hb x hx)

theorem neg (ha : GEst w a) : GEst w (-a) :=
  a.rep_ok.neg.gest fun x hx => (ha x hx).neg

theorem sub (ha : GEst w a) (hb : GEst w b) : GEst w (a - b) :=
  (a.rep_ok.sub b.rep_ok).gest fun x hx => (ha x hx).sub (hb x hx)

theorem const {c : ι → F} (h : c =O[l] w) : GEst w (AGerm.const c : LGerm l S F) :=
  (AGerm.const_rep c).gest fun _ _ => AEst.const (.of_forall fun _ => zero_lt_one) h

theorem const_fixed (c : F) : GEst 1 (AGerm.const (fun _ => c) : LGerm l S F) :=
  const (isBigO_const_one ℝ c l)

theorem ident : GEst 1 (AGerm.ident (ADom.local l S)) :=
  AGerm.ident_rep.gest fun x _ =>
    AEst.id (.of_forall fun _ => zero_lt_one) (isBigO_const_one ℝ x l)

theorem pair (ha : GEst w a) {b : LGerm l S G} (hb : GEst w b) :
    GEst w (a.pair b) :=
  (a.rep_ok.pair b.rep_ok).gest fun x hx => (ha x hx).prodMk (hb x hx)

theorem map (ha : GEst w a) (A : F →L[ℝ] G) : GEst w (a.map A) :=
  (a.rep_ok.map A).gest fun x hx => (ha x hx).clm A

theorem app {f : LGerm l S (F →L[ℝ] G)} (hf : GEst w f) (ha : GEst v a) :
    GEst (w * v) (f.app a) :=
  (f.rep_ok.app a.rep_ok).gest fun x hx => (hf x hx).clm_apply (ha x hx)

theorem const_smul (ha : GEst w a) {R : Type} [NormedRing R]
    [Module R F] [IsBoundedSMul R F] [SMulCommClass ℝ R F] (r : R) :
    GEst w (r • a) :=
  (a.rep_ok.const_smul r).gest fun x hx =>
    (ha x hx).clm (r • ContinuousLinearMap.id ℝ F)

variable {R : Type} [NormedCommRing R] [NormedAlgebra ℝ R]

theorem smul {b : LGerm l S R} [Module R F] [IsBoundedSMul R F] [IsScalarTower ℝ R F]
    (hb : GEst w b) (ha : GEst v a) : GEst (w * v) (b • a) :=
  (b.rep_ok.smul a.rep_ok).gest fun x hx =>
    (hb x hx).bilin (ContinuousLinearMap.lsmul ℝ R) (ha x hx)

theorem one : GEst 1 (1 : LGerm l S R) :=
  AGerm.one_rep.gest fun _ _ =>
    AEst.const (.of_forall fun _ => zero_lt_one) (isBigO_const_one ℝ 1 l)

theorem mul {b c : LGerm l S R} (hb : GEst w b) (hc : GEst v c) :
    GEst (w * v) (b * c) :=
  (b.rep_ok.mul c.rep_ok).gest fun x hx => (hb x hx).mul (hc x hx)

theorem pow {b : LGerm l S R} (hb : GEst w b) (n : ℕ) : GEst (w ^ n) (b ^ n) :=
  (b.rep_ok.pow n).gest fun x hx => (hb x hx).pow n

theorem sum {K : Type*} {s : Finset K} {f : K → LGerm l S F}
    (h : ∀ i ∈ s, GEst w (f i)) : GEst w (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

theorem re {z : LGerm l S ℂ} (hz : GEst w z) : GEst w (AGerm.re z) := hz.map _
theorem im {z : LGerm l S ℂ} (hz : GEst w z) : GEst w (AGerm.im z) := hz.map _
theorem ofReal {x : LGerm l S ℝ} (hx : GEst w x) : GEst w (AGerm.ofReal x) := hx.map _

theorem der [CompleteSpace F] (ha : GEst w a) : GEst w a.der :=
  a.rep_ok.der.gest fun x hx => by
    rw [← div_one w]
    exact (ha x hx).fderiv

theorem dir [CompleteSpace F] (ha : GEst w a) {u : LGerm l S E} (hu : GEst v u) :
    GEst (w * v) (a.dir u) :=
  ha.der.app hu

variable {J : ι → Type} [∀ i, Fintype (J i)]

/-- Fiber sum estimate with summand-dependent weights. -/
theorem aggregate_sum {a : LGerm (widen l J) S F} {weight : (Σ i, J i) → ℝ}
    (ha : GEst weight a) (v : ι → ℝ) :
    GEst (fun i => v i * ∑ j, |weight ⟨i, j⟩|) (a.aggregate J v) :=
  (a.rep_ok.aggregate J v).gest fun x hx =>
    have pos : ∀ᶠ _i in l, (0 : ℝ) < 1 := .of_forall fun _ => zero_lt_one
    (AEst.const pos (isBigO_refl v l)).smul
      (AEst.sum_sigma (w := fun i j => weight ⟨i, j⟩) (f := fun i j => a.rep ⟨i, j⟩)
        pos (ha x hx))

/-- Fiber sum estimate with uniform weight `w`. -/
theorem aggregate {a : LGerm (widen l J) S F} {c : ι → ℝ}
    (ha : GEst (w ∘ Sigma.fst) a)
    (h : (fun i => v i * Fintype.card (J i)) =O[l] c) :
    GEst (w * c) (a.aggregate J v) := by
  apply (ha.aggregate_sum v).mono
  simp only [Function.comp_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  rw [mul_comm w]
  exact h.mul (isBigO_refl w l).norm_left

theorem aggregate_bdd {a : LGerm (widen l J) S F}
    (ha : GEst (w ∘ Sigma.fst) a)
    (h : (fun i => v i * Fintype.card (J i)) =O[l] (1 : ι → ℝ)) :
    GEst w (a.aggregate J v) :=
  mul_one w ▸ ha.aggregate h

theorem pull (ha : GEst w a) {φ : LGerm l T E} (hφ : GEst 1 φ)
    {f} (hf : φ.Rep f)
    (hy : ∀ x ∈ T, Lands (f · x) l S)
    (hinto : φ.Into id (ADom.local l S)) :
    GEst w (a.pull id φ hinto) :=
  (a.rep_ok.pull hf hinto).gest (LocEst.comp ha (hφ.loc hf) hy)

end GEst

namespace Cal

variable {s : Scale l} {p q : ℝ}

theorem Est.gest (ha : Est s p a) : GEst (s.w p) a := ha

theorem est_zero : Est s 0 a ↔ GEst 1 a := by rw [Est, s.w_zero]

namespace Est

theorem reidx (ha : Est s p a) (h : Tendsto ρ u l) :
    Est (s.reindex h) p (a.reidx h) := ha.gest.reidx h

theorem mono (ha : Est s p a) (h : p ≤ q) : Est s q a :=
  ha.gest.mono (s.big h)

theorem bdd (ha : Est s p a) (h : p ≤ 0) : GEst 1 a :=
  est_zero.mp (ha.mono h)

theorem zero : Est s p (0 : LGerm l S F) := GEst.zero

theorem const {c : ι → F} (h : c =O[l] s.w p) :
    Est s p (AGerm.const c : LGerm l S F) := GEst.const h

theorem ident : Est s 0 (AGerm.ident (ADom.local l S)) :=
  est_zero.mpr GEst.ident

theorem add (ha : Est s p a) (hb : Est s p b) : Est s p (a + b) := ha.gest.add hb
theorem neg (ha : Est s p a) : Est s p (-a) := ha.gest.neg
theorem sub (ha : Est s p a) (hb : Est s p b) : Est s p (a - b) := ha.gest.sub hb

theorem sum {K : Type*} {S' : Finset K} {f : K → LGerm l S F}
    (h : ∀ i ∈ S', Est s p (f i)) : Est s p (∑ i ∈ S', f i) :=
  GEst.sum h

theorem pair (ha : Est s p a) {b : LGerm l S G} (hb : Est s p b) :
    Est s p (a.pair b) := ha.gest.pair hb

theorem map (ha : Est s p a) (A : F →L[ℝ] G) : Est s p (a.map A) := ha.gest.map A

theorem app {f : LGerm l S (F →L[ℝ] G)} (hf : Est s p f) (ha : Est s q a) :
    Est s (p + q) (f.app a) := by
  rw [Est, s.w_add]
  exact hf.gest.app ha

theorem const_smul (ha : Est s p a) {R : Type} [NormedRing R]
    [Module R F] [IsBoundedSMul R F] [SMulCommClass ℝ R F] (r : R) :
    Est s p (r • a) := ha.gest.const_smul r

variable {R : Type} [NormedCommRing R] [NormedAlgebra ℝ R]

theorem one : Est s 0 (1 : LGerm l S R) := est_zero.mpr GEst.one

theorem mul {b c : LGerm l S R} (hb : Est s p b) (hc : Est s q c) :
    Est s (p + q) (b * c) := by
  rw [Est, s.w_add]
  exact hb.gest.mul hc

theorem smul {b : LGerm l S R} [Module R F] [IsBoundedSMul R F] [IsScalarTower ℝ R F]
    (hb : Est s p b) (ha : Est s q a) : Est s (p + q) (b • a) := by
  rw [Est, s.w_add]
  exact hb.gest.smul ha

theorem pow {b : LGerm l S R} (hb : Est s p b) (n : ℕ) : Est s (p * n) (b ^ n) := by
  rw [Est, s.w_mul_nat]
  exact hb.gest.pow n

theorem re {z : LGerm l S ℂ} (hz : Est s p z) : Est s p (AGerm.re z) := hz.map _
theorem im {z : LGerm l S ℂ} (hz : Est s p z) : Est s p (AGerm.im z) := hz.map _
theorem ofReal {x : LGerm l S ℝ} (hx : Est s p x) : Est s p (AGerm.ofReal x) := hx.map _

theorem der [CompleteSpace F] (ha : Est s p a) : Est s p a.der := ha.gest.der

theorem dir [CompleteSpace F] (ha : Est s p a) {u : LGerm l S E} (hu : Est s q u) :
    Est s (p + q) (a.dir u) :=
  ha.der.app hu

variable {J : ι → Type} [∀ i, Fintype (J i)]

theorem aggregate {a : LGerm (widen l J) S F}
    (ha : Est (s.reindex tendsto_widen_fst) p a)
    (h : (fun i => v i * Fintype.card (J i)) =O[l] s.w q) :
    Est s (p + q) (a.aggregate J v) := by
  rw [Est, s.w_add]
  exact GEst.aggregate ha h

theorem aggregate_bdd {a : LGerm (widen l J) S F}
    (ha : Est (s.reindex tendsto_widen_fst) p a)
    (h : (fun i => v i * Fintype.card (J i)) =O[l] (1 : ι → ℝ)) :
    Est s p (a.aggregate J v) :=
  GEst.aggregate_bdd ha h

end Est
end Cal

theorem GEst.est (ha : GEst 1 a) (s : Cal.Scale l) : Cal.Est s 0 a :=
  Cal.est_zero.mpr ha

end OAI.MathematicalPhysics.NewtonianGravity.Three
