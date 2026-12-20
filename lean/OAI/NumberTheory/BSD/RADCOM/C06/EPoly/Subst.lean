module
public import OAI.NumberTheory.BSD.RADCOM.C06.EPoly.Shell
public import OAI.NumberTheory.BSD.RADCOM.HMat.Support

/-!
# Substitution in width polynomials

* `Poly.pull P` evaluates at `W.pull P`.
* `DiffOp.via P` transports operator, e.g. row x to xP.
* Tinted substitution preserves pins and shells.
* `Poly.op_eq_on`: evaluation agreement on supported widths propagates
  to differential operators supported there.
* `Poly.split_on` etc: differentiate split identities.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Eul

variable {s t : Finset ℕ}

namespace DiffOp

variable (P R : QMat ℕ ℕ)

/-- Operator substitution: transport direction W to `W.pull P`,
and square/bracket row x to xP. -/
def via : DiffOp (HMat ℕ) →ₐ[ℝ] DiffOp (HMat ℕ) := push (HMat.pullL P)

lemma via_mul (A : DiffOp (HMat ℕ)) : via (P*R) A = via R (via P A) := by
  have e : HMat.pullL (P*R) = (HMat.pullL R).comp (HMat.pullL P) :=
    ContinuousLinearMap.ext fun W => HMat.pull_mul W P R
  rw [via, e, push_comp]
  rfl

@[simp] lemma via_d (W : HMat ℕ) : via P (d W) = d (W.pull P) := push_d ..

@[simp] lemma via_ux (x : QRow ℕ) : via P (ux x) = ux (x * P) := by
  rw [ux, ux, via_d, QMat.sq_mul]

@[simp] lemma via_bra (x y : QRow ℕ) : via P (bra x y) = bra (x*P) (y*P) := by
  simp [bra, QMat.sub_mul]

variable {A : DiffOp (HMat ℕ)}

lemma On.via_diagId (h : A.On s) : via (.diagId s) A = A :=
  h fun _ hw => hw.pull_diagId

lemma via_on {P : QMat ℕ ℕ} (hc : P.Cols t) (A : DiffOp (HMat ℕ)) :
    (via P A).On t := by
  intro f hf
  unfold via
  rw [← push_comp]
  congr 2
  exact ContinuousLinearMap.ext fun W => hf _ (W.on_pull hc)

lemma On.push_eq (ha : A.On s)
    {f g : HMat ℕ →L[ℝ] HMat ℕ} (h : ∀ W, W.On s → f W = g W) :
    push f A = push g A := by
  rw [← ha.via_diagId, via, ← push_comp, ← push_comp]
  congr 2
  exact ContinuousLinearMap.ext fun W => h _ (W.on_pull_diagId s)

lemma On.via_eq (ha : A.On s) (h : ∀ W : HMat ℕ, W.On s → W.pull P = W.pull R) :
    via P A = via R A := ha.push_eq h

lemma On.push (ha : A.On s)
    {f : HMat ℕ →L[ℝ] HMat ℕ} (h : ∀ W, W.On s → (f W).On t) :
    (push f A).On t := by
  intro g hg
  rw [← push_comp]
  exact ha.push_eq fun W hw => hg _ (h _ hw)

lemma On.via (ha : A.On s) (h : ∀ W : HMat ℕ, W.On s → (W.pull P).On t) :
    (via P A).On t := ha.push h

end DiffOp

namespace Poly

variable (P R : QMat ℕ ℕ)

/-- Polynomial substitution. -/
def pull : Poly (HMat ℕ) →ₐ[ℝ] Poly (HMat ℕ) := comp (HMat.pullL P)

@[simp] lemma pull_apply (p : Poly (HMat ℕ)) (W : HMat ℕ) :
    pull P p W = p (W.pull P) := comp_apply ..

lemma pull_mul (p : Poly (HMat ℕ)) : pull (P*R) p = pull P (pull R p) := by
  ext
  simp [HMat.pull_mul]

lemma smul_pull (p : Poly (HMat ℕ)) (A : DiffOp (HMat ℕ)) :
    A • pull P p = pull P (DiffOp.via P A • p) := smul_comp ..

variable {p q : Poly (HMat ℕ)} {A B : DiffOp (HMat ℕ)}
variable {W U : HMat ℕ}

/-- Equality on s propagates to supported operations. -/
lemma op_eq_on (h : ∀ W, W.On s → p W = q W) (ha : A.On s) (hw : W.On s) :
    (A • p) W = (A • q) W := by
  have hh : pull (.diagId s) p = pull (.diagId s) q := by
    ext
    rw [pull_apply, pull_apply]
    exact h _ (HMat.on_pull_diagId ..)
  rw [← hw.pull_diagId, ← pull_apply, ← pull_apply, ← ha.via_diagId,
    ← smul_pull, ← smul_pull, hh]

lemma op_eq_pull_on (b : HMat ℕ) (h : ∀ W, W.On s → p W = q (W.pull P + b))
    (ha : A.On s) (hw : W.On s) :
    (A • p) W = (DiffOp.via P A • q) (W.pull P + b) := by
  simpa [smul_pull, smul_shift] using
    op_eq_on (p := p) (q := pull P (shift b q)) (by simpa) ha hw

lemma op_eq_shift_on (b : HMat ℕ) (h : ∀ W, W.On s → p W = q (W + b))
    (ha : A.On s) (hw : W.On s) :
    (A • p) W = (A • q) (W + b) := by
  simpa [smul_shift] using
    op_eq_on (p := p) (q := shift b q) (by simpa) ha hw

variable {ι : Type*}

/-- Differentiate a split identity (finite sum version). -/
lemma split_sum_on (I : Finset ι) (l r : ι → Poly (HMat ℕ))
    (h : ∀ W U : HMat ℕ, W.On s → U.On t → p (W+U) = ∑ i ∈ I, l i W * r i U)
    (ha : A.On s) (hb : B.On t) (hw : W.On s) (hu : U.On t) :
    ((A*B) • p) (W+U) = ∑ i ∈ I, (A • l i) W * (B • r i) U := by
  have k := split_sum (p := p)
    (HMat.pullL (.diagId s)) (HMat.pullL (.diagId t)) 0 I
    (fun i => pull (.diagId s) (l i)) (fun i => pull (.diagId t) (r i))
    (by
      intro W U
      simp only [HMat.pullL_apply, zero_add, pull_apply]
      exact h _ _ (W.on_pull_diagId s) (U.on_pull_diagId t)) A B W U
  rw [← DiffOp.via, ← DiffOp.via] at k
  simpa only [smul_pull, ha.via_diagId, hb.via_diagId,
    HMat.pullL_apply, pull_apply, hw.pull_diagId, hu.pull_diagId, zero_add] using k

/-- Differentiate a split identity. -/
lemma split_on {l r : Poly (HMat ℕ)}
    (h : ∀ W U : HMat ℕ, W.On s → U.On t → p (W+U) = l W * r U)
    (ha : A.On s) (hb : B.On t) (hw : W.On s) (hu : U.On t) :
    ((A*B) • p) (W+U) = (A • l) W * (B • r) U := by
  simpa using split_sum_on (p := p) {()} (fun _ => l) (fun _ => r) (by simpa) ha hb hw hu

lemma split_left {l r : Poly (HMat ℕ)}
    (h : ∀ W U : HMat ℕ, W.On s → U.On t → p (W+U) = l W * r U)
    (ha : A.On s) (hw : W.On s) (hu : U.On t) :
    (A • p) (W+U) = (A • l) W * r U := by
  simpa using split_on h ha .one hw hu

lemma split_right {l r : Poly (HMat ℕ)}
    (h : ∀ W U : HMat ℕ, W.On s → U.On t → p (W+U) = l W * r U)
    (hb : B.On t) (hw : W.On s) (hu : U.On t) :
    (B • p) (W+U) = l W * (B • r) U := by
  simpa using split_on h .one hb hw hu

variable {P : QMat ℕ ℕ}

open scoped RealInnerProductSpace

lemma Pins.comp (h : p.Pins s) (L : HMat ℕ →L[ℝ] HMat ℕ)
    (hL : ∀ X : HMat ℕ, X.Tint → X.On s → ∃ Y : HMat ℕ, Y.Tint ∧ Y.On t ∧
      ∀ W, ⟪L W, X⟫ = ⟪W, Y⟫) :
    (comp L p).Pins t := by
  constructor
  intro W V he
  rw [comp_apply, comp_apply]
  apply h.same
  intro X hx hon
  obtain ⟨Y, hy, hon', he'⟩ := hL X hx hon
  rw [he', he', he Y hy hon']

lemma Pins.pull (h : p.Pins s) (hc : P.Tint) (hr : P.Rows t) :
    (pull P p).Pins t :=
  h.comp (HMat.pullL P) fun X hx _ =>
    ⟨X.push P, hx.push hc, X.on_push hr, fun W => W.inner_pull ..⟩

lemma Pins.apply_clip (h : p.Pins s) (W : HMat ℕ) :
    p (W.pull (.diagId s)) = p W :=
  h.same fun X _ hx => by
    rw [HMat.inner_pull, ← HMat.pull_adj, QMat.adj_diagId, hx.pull_diagId]

lemma Pins.pull_diagId (h : p.Pins s) : Poly.pull (.diagId s) p = p := by
  ext
  rw [pull_apply, h.apply_clip]

lemma Pins.ext_on (hp : p.Pins s) (hq : q.Pins s)
    (h : ∀ W, W.On s → p W = q W) : p = q := by
  ext W
  rw [← hp.apply_clip W, ← hq.apply_clip W]
  exact h _ (W.on_pull_diagId s)

lemma Shell.pull (h : p.Shell s) (hc : P.Tint) (hr : P.Rows t) :
    (pull P p).Shell t :=
  ⟨h.pins.pull hc hr, fun hx => Along.comp (L := HMat.pullL P)
    (by rw [HMat.pullL_apply, ← QMat.sq_mul]; exact h.along (hx.mul hc))⟩

lemma Sunny.pull (h : p.Sunny W) (hle : W ≤ U.pull P) :
    (pull P p).Sunny U := by
  intro V hV
  rw [pull_apply]
  exact h (hle.trans (HMat.pull_mono P hV))

lemma Sunny.shift (h : p.Sunny W) (V : HMat ℕ) (hle : W ≤ U+V) :
    (shift V p).Sunny U := by
  intro X hX
  rw [shift_apply]
  exact h (hle.trans (by gcongr))

variable {I : Finset ι} {f : ι → Poly (HMat ℕ)}

lemma Pins.sum (h : ∀ i ∈ I, (f i).Pins s) : (∑ i ∈ I, f i).Pins s := by
  constructor
  intro W V he
  rw [sum_apply, sum_apply]
  exact Finset.sum_congr rfl fun i hi => (h i hi).same he

lemma Pins.prod (h : ∀ i ∈ I, (f i).Pins s) : (∏ i ∈ I, f i).Pins s := by
  constructor
  intro W V he
  rw [prod_apply, prod_apply]
  exact Finset.prod_congr rfl fun i hi => (h i hi).same he

lemma Shell.sum (h : ∀ i ∈ I, (f i).Shell s) : (∑ i ∈ I, f i).Shell s :=
  (subspace s).sum_mem h

lemma Sunny.sum (h : ∀ i ∈ I, (f i).Sunny W) : (∑ i ∈ I, f i).Sunny W :=
  fun _ he => by rw [sum_apply]; exact Finset.sum_nonneg fun i hi => h i hi he

lemma Shell.algebraMap (x : ℝ) : (algebraMap _ _ x : Poly (HMat ℕ)).Shell s := by
  simpa only [Algebra.smul_def, mul_one] using (Shell.one (s := s)).smul x

lemma Pins.algebraMap (x : ℝ) : (algebraMap _ _ x : Poly (HMat ℕ)).Pins s :=
  (Shell.algebraMap x).pins

lemma Shell.lin (L : HMat ℕ →L[ℝ] ℝ) (h : (lin L).Pins s) : (lin L).Shell s :=
  ⟨h, fun _ => by rw [Along, sq, mul_smul, d_lin, d_const]⟩

lemma Shell.inner {X : HMat ℕ} (h : X.Tint) (hs : X.On s) :
    (Poly.lin (innerSL ℝ X)).Shell s :=
  .lin _ ⟨fun he => by
    rw [lin_apply, lin_apply, innerSL_apply_apply, innerSL_apply_apply,
      real_inner_comm, he X h hs, real_inner_comm]⟩

end Poly
end OAI.NumberTheory.BSD.RADCOM.Eul
