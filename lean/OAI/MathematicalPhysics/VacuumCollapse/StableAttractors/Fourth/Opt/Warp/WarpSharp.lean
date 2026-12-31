module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Warp.WarpMotor
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.GeoTensorSymBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParamInv

/-!
# The moved optical chart

The HJ graph shifts the label and preserves the other coordinates.
Here we implement that move on the underlying optical boxes, giving:

* the exact transformed-slot formulas and optical condition;
* the frame input estimates;
* the transverse force comparison.

The envelope step uses WarpMotor: organize with three main tariffs
(standard, strong, trace) charging slow and periodic components.
For the improved trace bound use the entire raw trace perturbation
as a pair, composing it as is (rather than trying to find identities
among the chosen envelopes).

Main result:
`Checkout.success` (additionally, `Setup.good` for the high estimates later).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Warp

set_option autoImplicit false

open scoped Dominance EO Est PD
open scoped Accelerate FastAdditive

open Opt.Frame Gauge Set Filter Topology

section Shift

variable {K : Scale} {p : ℋ Panel} {k : ℕ∞} {x : ℋ (X 4)}
variable {f g : ℋ (X 4 → ℝ)}
variable {t : Tariff}

/-! ## Graph and slope bills -/

/-- Differentiating the graph can cost Ω in the label derivative,
hence label slope has only the strong tariff instead of trace. -/
def slopeTariff (i : Fin 4) := if i = 0 then Tariff.strong else Tariff.trace

namespace Setup

variable (h : Setup K p k)
include h

lemma graph_bill : Pert K p k .deep (graph p) := by
  obtain ⟨g, l, hs⟩ := h.splitGraph
  refine Bill.core h g l hs.exactness ?_
  simp only [Tariff.edge, Tariff.carrier]
  intro x hx
  obtain ⟨ha, hl⟩ := hs.small x hx
  exact ⟨(ha.lower (by enat_omega)).mono (by dominance only [h.cash hx]),
    fun hb θ => ((hl θ).lower (by enat_omega)).mono (by dominance only [h.cash hx, hb])⟩

lemma gradient (i : Fin 4) : Pert K p k (slopeTariff i) (pd i (graph p)) := by
  obtain ⟨g, l, hs⟩ := h.splitGraph
  have hk : 1 ≤ k+6 := by enat_omega
  have hk' : k+1 ≤ k+6 := by enat_omega
  refine Bill.core h (pd i g) (highPD p i l) ?_ ?_
  · have hg : Ev (COn 1 g p.target) :=
      Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => (hs.small x hx).1.uc 1 hk
    have hl : Ev (∀ x ∈ p.target, ∀ θ, CAt 1 l (x, θ)) :=
      Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx =>
        Ev.forall_iff.mpr fun θ => ((hs.small x hx).2 θ).uc 1 hk
    evt [hs.exactness, h.valid, hg, hl] with he hv hg hl
    exact SplitAt.pd_pairwise he hv hg hl _
  · intro x hx
    obtain ⟨hg, hl⟩ := hs.small x hx
    have hv := h.price_val (h.dom hx) i
    refine ⟨(hg.pd i hk').mono ?_, fun hb θ => ?_⟩
    · dsimp only [slopeTariff]
      split <;> simp only [Tariff.edge] <;> dominance only [h.cash hx, hv]
    · refine Sym.add (((hl θ).pd (.inl i) hk').mono ?_)
        (((Sym.const .refl).mul ((hl θ).pd (.inr ()) hk')).mono ?_)
      · simp only [broad, Sum.elim_inl, slopeTariff]
        split <;> simp only [Tariff.carrier] <;> dominance only [h.cash hx, hv, hb]
      · simp only [Warp.phase, broad, Sum.elim_inr, slopeTariff]
        split <;> simp only [Tariff.carrier] <;> dominance only [h.cash hx, hb, h.phase]

lemma gradient_strong (i) : Pert K p k .strong (pd i (graph p)) := by
  have hs := h.gradient i
  unfold slopeTariff at hs
  split at hs
  · exact hs
  · exact h.strong hs

lemma slope_strong (i) : Pert K p k .strong (Warp.r p i) :=
  h.times (h.gradient_strong i) (h.quiet_mult (h.quiet_unit i))

lemma slope_trace (i : Fin 3) : Pert K p k .trace (Warp.r p i.succ) := by
  refine h.times ?_ (h.quiet_mult (h.quiet_unit _))
  simpa only [slopeTariff, ite_eq_right i.succ_ne_zero] using h.gradient i.succ

/-- Strong bill implies in particular bounded y derivative. -/
lemma transverse (hf : Pert K p k .strong f) (hx : Ev (x ∈ p.target)) (i) :
    K.g.Dom (pd (screen i) f x) 1 := by
  obtain ⟨g, l, he, hs⟩ := hf
  refine dom_pd (p := p) h.first ?_ (hs x hx).1 ((hs x hx).2 _) _ _ ?_ ?_ ?_
  · evt [he, h.valid, hx] with he hv hx
    filter_upwards [hv.open_target.mem_nhds hx] with y hy using (he _ hy).1
  · simp only [Tariff.edge, price_y]
    dominance only [h.cash hx]
  · simp only [Tariff.carrier, price_y]
    dominance only [h.cash hx]
  · simp only [Warp.phase, screen.ne_zero, ↓reduceIte, zero_mul]
    exact .zero

lemma value (hf : Pert K p k .strong f) (hx : Ev (x ∈ p.target)) :
    K.g.Dom (f x) (p.R ^ 16 * p.d x ^ 2 * p.ℓ) := by
  obtain ⟨g, l, he, hs⟩ := h.weaken hf
  obtain ⟨hg, hl⟩ := hs x hx
  refine (hg.val.add ((hl (p.Ω * x 0)).val.trans ?_)).congr ?_
  · simp only [Tariff.edge, Tariff.carrier]
    dominance only [h.cash hx]
  · evt [he, hx] with he hx; exact (he _ hx).1.symm

/-- Label derivative of the raw unshifted slot: the carrier
derivative is allowed an inverse square-root loss. -/
lemma raw_label (hx : Ev (x ∈ p.dom)) :
    K.g.Dom (pd 0 (m p p.act 0 0) x) (p.R ^ 5 / Real.sqrt p.ℓ) := by
  obtain ⟨g, l, he, hs⟩ := h.acquire .std h.m00
  obtain ⟨hg, hl⟩ := hs x hx
  simp only [Tariff.edge] at hg
  have low := (h.quiet_m 0 0 _ hx).add (hg.mono (by dominance only [h.wallet hx]))
  refine dom_pd (p := p) (by enat_omega) ?_ low (hl _) 0 _ ?_ ?_ ?_
  · evt [he, h.valid, hx] with he hv hx
    filter_upwards [hv.open_dom.mem_nhds hx] with y hy
    rw [add_assoc, ← (he _ hy).1, Pi.sub_apply, add_sub_cancel]
  · simp only [price_u]
    dominance only [h.wallet hx]
  · simp only [Tariff.carrier, price_u]
    dominance only [h.wallet hx]
  · simp only [Tariff.carrier, Warp.phase, ↓reduceIte]
    dominance only [h.wallet hx, h.phase]

end Setup

/-! ## Composition with the shift -/

lemma bump_b (p : Panel) (x s) : b p (bump x s) = b p x := by rw [b, bump_tail, b]
lemma bump_price (p : Panel) (x s) : price p (bump x s) = price p x := by
  funext i; simp only [price, ycost, bump_b]
lemma bump_zero (x) : bump x 0 = x := by simp [bump]

variable {l : ℋ (Wide → ℝ)} {θ : ℋ ℝ}

namespace Setup
open scoped Price

variable (h : Setup K p k)
include h

section
variable (hx : Ev (x ∈ p.target)) {s : ℋ ℝ}
include hx

lemma bump_service (hs : K.g.Dom s (width p x (p.d x))) :
    Ev (bump x s ∈ service p x) := by
  have hle : Ev (|s| ≤ p.R⁻¹) := by dominance only [h.cash hx, hs]
  evt [h.valid, hx, hle] with hv hx hs
  obtain ⟨ht, _, hy⟩ := hv.self_service hx
  exact ⟨by rwa [bump_t],
    by rwa [Real.dist_eq, bump_u, add_sub_cancel_left], by rwa [bump_tail]⟩

lemma bump_dom (hs : K.g.Dom s (width p x (p.d x))) : Ev (bump x s ∈ p.dom) := by
  evt [h.valid, hx, h.bump_service hx hs] with hv hx hb
  exact hv.fits x hx hb

lemma bump_fits (hl : K.g.Sym k l (x, θ) (broad p x) (width p x (p.d x))) :
    K.g.Fits k (fun z => bump z.1 (l z)) (x, θ) (broad p x) (price p x) := by
  refine Fits.of_inv fun i => ?_
  have hv := h.price_val (h.dom hx) i
  simp only [bump, map_add, map_smul, smul_eq_mul]
  refine (Drift.coord_self (E := Wide) (.inl i) ?_).add
    ((hl.mul (.fixed _)).drift.mono ?_)
  · simp only [broad, Sum.elim_inl]
    dominance only [hv]
  · dominance only [h.cash hx, hv]

private lemma increment (hf : Quiet K p k f p.R)
    {a : ℋ (Wide → ℝ)} (ha : K.g.Sym k a (x, θ) (broad p x) (width p x (p.d x)))
    (hl : K.g.Sym k l (x, θ) (broad p x) s)
    (hs : K.g.Dom s (width p x (p.d x))) :
    K.g.Sym k (fun z => f (bump z.1 (a z + l z)) - f (bump z.1 (a z)))
      (x, θ) (broad p x) (p.R ^ 4 * s) := by
  refine comp_gap (s := p.R) (h.bump_fits hx (ha.add (hl.mono hs)))
    (h.bump_fits hx ha) 0 hl ?_ ?_ ?_
  · intros
    simp [bump, add_smul, ← add_assoc]
  · intro t ht
    have ht' : K.g.Dom t 1 := by dominance only [ht.mono And.left, ht.mono And.right]
    have e (x : X 4) (a l t : ℝ) :
        bump x a + t • (bump x (a + l) - bump x a) = bump x (a + t * l) := by
      simp [bump, add_smul, ← add_assoc, mul_smul]
    simp only [e]
    have hy := h.bump_dom hx (s := a (x, θ) + t * l (x, θ))
      (by dominance only [ha.val, hl.val, hs, ht'])
    apply Sym.lower (k := k+8) _ (by enat_omega)
    simpa only [bump_price] using hf _ hy
  · simp only [price_u]
    dominance only

omit h in
lemma low_part (hs : SplitGraph K p k g l) (θ : ℋ ℝ) :
    K.g.Sym k (fun z : Wide => g z.1) (x, θ) (broad p x) (width p x (p.d x)) :=
  ((hs.small x hx).1.lower (by enat_omega)).comp (f := Prod.fst) Fits.id.fst

lemma lifted_graph (hs : SplitGraph K p k g l) (θ : ℋ ℝ) :
    K.g.Sym k (fun z => g z.1 + l z) (x, θ) (broad p x) (width p x (p.d x)) :=
  (low_part hx hs θ).add ((((hs.small x hx).2 θ).lower (by enat_omega)).mono
    (by dominance only [h.cash hx]))

end

/-- Even for symbols of size R, their change due to the shift
fits all tariffs. Compare compositions twice, for the low
part and then for the periodic part. -/
lemma change_quiet (hf : Quiet K p k f p.R) :
    Pert K p k t (fun x => f (shift p x) - f x) := by
  apply h.relax
  obtain ⟨g, l, hs⟩ := h.splitGraph
  refine Bill.core h (fun x => f (bump x (g x)) - f x)
    (fun z => f (bump z.1 (g z.1 + l z)) - f (bump z.1 (g z.1))) ?_ ?_
  · evt [hs.exactness] with he
    intro x hx
    obtain ⟨hg, hp, hb⟩ := he x hx
    dsimp only
    refine ⟨by rw [shift, hg]; ring, fun _ => by rw [hp],
      fun h θ => by rw [hb h, add_zero, sub_self]⟩
  · intro x hx
    constructor
    · have hg := h.increment hx hf .zero (low_part hx hs 0) .refl
      simp only [zero_add, bump_zero] at hg
      refine (hg.comp (f := fun y => (y, 0)) (Fits.id.prodMk (.const _))).mono ?_
      simp only [Tariff.edge]
      dominance only [h.cash hx]
    · intro hb θ
      have hl := ((hs.small x hx).2 θ).lower (show k ≤ k+6 by enat_omega)
      refine (h.increment hx hf (low_part hx hs θ) hl
        (by dominance only [h.cash hx])).mono ?_
      simp only [Tariff.carrier]
      dominance only [h.cash hx, hb]

/-- A raw perturbation shifted still has the same tariff. The carrier
composes as displayed (the graph bump becomes a phase shift too).
For the low envelope itself use `change_quiet`. -/
lemma shift_edge (hf : Edge K p (k+8) f (t.edge p) (t.carrier p)) :
    Pert K p k t (fun x => f (shift p x)) := by
  obtain ⟨u, v, he, hv⟩ := h.acquire t hf
  have hu : Quiet K p k u p.R := by
    intro x hx
    refine (hv x hx).1.mono ?_
    cases t <;> simp only [Tariff.edge] <;> dominance only [h.wallet hx]
  suffices hs : Pert K p k t (fun x => u x + (f (shift p x) - u (shift p x))) from
    (hs.add (h.change_quiet hu)).congr (by evt []; intros; ring)
  obtain ⟨g, l, hs⟩ := h.splitGraph
  refine Bill.core h u (fun z =>
    v (bump z.1 (g z.1 + l z), z.2 + p.Ω * (g z.1 + l z))) ?_ ?_
  · have hy : Ev (∀ x ∈ p.target, ∀ θ, bump x (g x + l (x, θ)) ∈ p.dom) :=
      Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => Ev.forall_iff.mpr fun θ =>
        h.bump_dom hx (h.lifted_graph hx hs θ).val
    evt [he, hy, hs.exactness, h.limits.1, h.limits.2.1] with he hy hs hℓ hr
    intro x hx
    obtain ⟨hg, hp, _⟩ := hs x hx
    dsimp only
    refine ⟨?_, fun θ => ?_, fun hb θ => ?_⟩
    · rw [shift, hg, (he _ (hy _ hx _)).1, bump_u, mul_add, add_sub_cancel_left]
    · rw [hp, add_right_comm θ, (he _ (hy _ hx _)).2.1]
    · exact (he _ (hy _ hx _)).2.2 (by rw [bump_b]; price) _
  · intro x hx
    constructor
    · exact ((hv x (h.dom hx)).1.lower (by enat_omega)).mono
        (by dominance only [h.limits])
    · intro hb θ
      have hg := h.lifted_graph hx hs θ
      have hd := h.prior _ _ hx (h.bump_service hx hg.val)
      have hv := (hv _ (h.bump_dom hx hg.val)).2 (θ + p.Ω * (g x + l (x, θ)))
      simp only [broad, bump_price] at hv
      -- In the core the phase correction is cheap.
      have hc : K.g.Fits k
          (fun z => (bump z.1 (g z.1 + l z), z.2 + p.Ω * (g z.1 + l z)))
          (x, θ) (broad p x) (broad p x) := by
        refine (h.bump_fits hx hg).prodMk ?_
        apply Drift.fits_inv
        refine (Drift.coord_self (E := Wide) (.inr ()) ?_).add
          (((Sym.const .refl).mul hg).drift.mono ?_)
        · simp only [broad, Sum.elim_inr]; dominance only [h.limits]
        · dominance only [h.cash hx, hb, h.phase]
      refine Sym.comp ?_ hc
      exact (hv.lower (by enat_omega)).mono (by dominance! only [h.limits, hd])

lemma quiet_one (hf : Quiet K p k f 1) : Quiet K p k f p.R :=
  fun x hx => (hf x hx).mono (by dominance only [h.limits])

lemma shift_pert (hg : Slow K p (k+8) g)
    (hf : Edge K p (k+8) (f - g) (t.edge p) (t.carrier p)) :
    Pert K p k t (fun x => f (shift p x) - g x) := by
  refine ((h.shift_edge hf).add (h.change_quiet (h.slow_quiet hg))).congr ?_
  evt []
  intros; rw [Pi.sub_apply]; ring

lemma pert_mult (hg : Quiet K p k g 1) (hf : Pert K p k .std (fun x => f x - g x)) :
    Mult K p k f :=
  ((h.mult hf).add (h.quiet_mult hg)).congr (by evt []; simp)

end Setup
end Shift

/-! ## Exact change of box -/

lemma reg_sigma (B : Box) (i x) : B.reg i B.σ x =
    fderiv ℝ B.σ x ((B.J x).inv.mv (axis (X 4) i)) := by
  rw [fderiv_eq_sum, Box.reg]
  simp [Mat.mv_axis_apply]

/-- Bare box conditions survive a smooth change into a subdomain. -/
lemma bare {B : Box} {s : Set (X 4)} {f g : X 4 → X 4}
    (h : Bare B) (hs : IsOpen s) (hs' : s ⊆ B.dom) (hf : COn ⊤ f s)
    (hm : MapsTo f s B.dom) (hd : ∀ x ∈ s, (jac f x).det ≠ 0) (hg : LeftInvOn g f s) :
    Bare { B with dom := s, y := B.y ∘ f, σ := B.σ ∘ f, inv := g ∘ B.inv } := by
  let C := { B with dom := s, y := B.y ∘ f, σ := B.σ ∘ f, inv := g ∘ B.inv }
  have hy : COn ⊤ C.y s := fun _ hx => (h.smooth_y _ (hm hx)).chain (hf _ hx)
  have hinv : LeftInvOn C.inv C.y s := by
    intro x hx
    change g (B.inv (B.y (f x))) = x
    rw [h.inv_y (hm hx)]
    exact hg hx
  have hJ (x) (hx : x ∈ s) : C.J x = (B.J (f x)).mm (jac f x) :=
    jac_comp ((h.smooth_y _ (hm hx)).diff le_top) ((hf _ hx).diff le_top)
  have hdet (x) (hx : x ∈ s) : (C.J x).det ≠ 0 := by
    rw [hJ x hx, Mat.det_mm]
    exact mul_ne_zero (h.det_J _ (hm hx)) (hd x hx)
  obtain ⟨ho, hi⟩ := inverse_on hs hy le_top (fun x hx => jac_det_ne_iff.mp (hdet x hx))
  have hp : C.patch ⊆ B.patch := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, hm hx, rfl⟩
  change Bare C
  refine {
    open_dom := hs
    smooth_y := hy
    smooth_σ := fun _ hx => (h.smooth_σ _ (hm hx)).chain (hf _ hx)
    smooth_depth := fun _ hx => h.smooth_depth _ (hs' hx)
    σ_pos := fun _ hx => h.σ_pos _ (hm hx)
    depth_pos := fun _ hx => h.depth_pos _ (hs' hx)
    inv_y := hinv
    det_J := hdet
    open_patch := ho
    smooth_inv := hi _ hinv
    smooth_g := fun _ hx => h.smooth_g _ (hp hx)
    smooth_a := fun _ hx => h.smooth_a _ (hp hx)
    det_g := fun _ hx => h.det_g _ (hp hx)
    temporal := fun _ hx => h.temporal _ (hp hx)
    scale := ?_ }
  intro i x hx
  refine Eq.trans ?_ (h.scale i _ (hm hx))
  have hσ : fderiv ℝ C.σ x = (fderiv ℝ B.σ (f x)).comp (fderiv ℝ f x) :=
    fderiv_comp x ((h.smooth_σ _ (hm hx)).diff le_top) ((hf x hx).diff le_top)
  rw [reg_sigma, reg_sigma, hσ, ContinuousLinearMap.comp_apply, ← jac_mv,
    hJ x hx, Mat.inv_mm, Mat.mm_mv, Mat.mv_inv_mv (hd x hx)]

private lemma close_id {f : X 4 → X 4} {s : Set (X 4)} (hs : Convex ℝ s) (hf : COn ⊤ f s)
    (hc : ∀ x ∈ s, ‖Mat.clm (jac f x - Mat.one 4)‖ ≤ 1/2) :
    InjOn f s ∧ ∀ x ∈ s, (jac f x).det ≠ 0 := by
  have zero {z : X 4} (h : ‖z‖ ≤ 1/2 * ‖z‖) : z = 0 :=
    norm_eq_zero.mp (by linarith only [norm_nonneg z, h])
  constructor
  · intro x hx y hy he
    have hd (z) (hz : z ∈ s) : ‖fderiv ℝ f z - (Mat.one 4).clm‖ ≤ 1/2 := by
      simpa only [← Mat.clmEquiv_apply, map_sub, ← jac_clm] using hc z hz
    have h := hs.norm_image_sub_le_of_norm_fderiv_le' (fun z hz => (hf z hz).diff le_top) hd hy hx
    rw [he, sub_self, zero_sub, norm_neg, Mat.clm_apply, Mat.one_mv] at h
    exact sub_eq_zero.mp (zero h)
  · intro x hx
    refine Mat.det_ne_of_ker fun y hy => ?_
    have h := ((Mat.clm (jac f x - Mat.one 4)).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right (hc x hx) (norm_nonneg _))
    rw [Mat.clm_apply, Mat.sub_mv, Mat.one_mv, hy, zero_sub, norm_neg] at h
    exact zero h

/-! ## Applying this to the graph -/

open scoped Classical in
/-- Package shift and an inverse on its image. If actual = host
then shift is globally the identity (because the graph vanishes
on target, and is defined as zero elsewhere). -/
def factory (p : Panel) : Move :=
  ⟨shift p, if p.act = p.host then id else Function.invFunOn (shift p) p.target⟩

def output (p : Panel) (s : Set (X 4)) (rate : ℝ) : Panel :=
  ⟨(factory p).pack p s rate, p.target, p.start⟩

/-- Actual box after moving (independent of rate and strong set). -/
def after (p : Panel) := (output p ∅ 1).act

lemma smooth_shift {p : Panel} {x : X 4} (h : CAt ⊤ (graph p) x) :
    CAt ⊤ (shift p) x := by
  delta shift bump
  est

lemma pd_shift {p : Panel} {x : X 4} (h : CAt ⊤ (graph p) x) (i) :
    pd i (shift p) x = axis (X 4) i + pd i (graph p) x • axis (X 4) 0 := by
  delta shift bump
  pdiff
  simp

/-- Pointwise (per panel) graph solution properties. -/
structure Good (p : Panel) : Prop extends Valid p where
  smooth : COn ⊤ (graph p) p.target
  zero (x) : (p.act = p.host ∨ p.w < |x 0|) → graph p x = 0
  solves (x) : x ∈ p.target →
    shift p x ∈ p.dom ∧ (finalGate p x).Safe ∧ r p 1 x = (finalGate p x).root
  iso : InjOn (shift p) p.target ∧ ∀ x ∈ p.target, (jac (shift p) x).det ≠ 0

variable {K : Scale} {p : ℋ Panel} {k : ℕ∞} {rate : ℋ ℝ} {x : ℋ (X 4)}

namespace Setup

variable (h : Setup K p k)
include h

lemma jac_near (hx : Ev (x ∈ p.target)) :
    K.g.Dom (jac (shift p) x - Mat.one 4) (p.d x ^ 2 * Real.sqrt p.ℓ) := by
  refine Dom.pi fun i => Dom.pi fun j => ?_
  by_cases hi : i = 0
  · subst i
    refine ((h.value (h.gradient_strong j) hx).trans (show K.g.Dom _
      (p.d x ^ 2 * Real.sqrt p.ℓ) by dominance only [h.cash hx])).congr ?_
    evt [h.graph_smooth hx] with hg
    simp [jac_apply, pd_shift hg, Mat.one_apply]
  · refine (Dom.zero (E := ℝ)).congr ?_
    evt [h.graph_smooth hx] with hg
    simp [jac_apply, pd_shift hg, Mat.one_apply, hi]

lemma good : Ev (Good p) := by
  have hs : Ev (COn ⊤ (graph p) p.target) :=
    Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr h.graph_smooth
  have ho : Ev (∀ x, (p.act = p.host ∨ p.w < |x 0|) → graph p x = 0) :=
    Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr h.off
  have he : Ev (∀ x ∈ p.target, shift p x ∈ p.dom ∧ (finalGate p x).Safe ∧
      Warp.r p 1 x = (finalGate p x).root) :=
    Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr h.solves
  have hc : Ev (∀ x ∈ p.target, ‖Mat.clm (jac (shift p) x - Mat.one 4)‖ ≤ 1/2) := by
    refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
    have hclm : K.g.Dom (Mat.clm (jac (shift p) x - Mat.one 4)) (p.d x ^ 2 * Real.sqrt p.ℓ) :=
      (h.jac_near hx).clm Mat.clmEquiv.toContinuousLinearMap
    dominance only [hclm, h.cash hx]
  evt [h.valid, hs, ho, he, hc] with hv hs ho he hc
  exact ⟨hv, hs, ho, he, close_id hv.convex (fun _ hx => smooth_shift (hs _ hx)) hc⟩

end Setup

/-- The three pullback corrections in a normalized metric slot. -/
def correction (p : Panel) (i j : Fin 4) (x : X 4) :=
  r p i x * m p p.act 0 j (shift p x) + r p j x * m p p.act 0 i (shift p x) +
    r p i x * r p j x * m p p.act 0 0 (shift p x)

namespace Good

variable {p : Panel} {x : X 4} (h : Good p)
include h

lemma place : InPlace p (factory p) where
  identity he := by
    have hs : shift p = id := by
      funext x
      rw [shift, h.zero x (.inl he), bump_zero]
      rfl
    rw [factory, ite_eq_left he, hs]
    rfl
  line _ _ := bump_tail _ _
  inside x hx := (h.solves x hx).1
  off x _ hw := by
    change shift p x = x
    rw [shift, h.zero x (.inr hw), bump_zero]

lemma bare_after : Bare (after p) := by
  refine bare h.act h.open_target h.toValid.sub
    (fun _ hx => smooth_shift (h.smooth _ hx))
    (fun _ hx => h.place.inside _ hx)
    h.iso.2 ?_
  by_cases he : p.act = p.host
  · rw [h.place.identity he]
    exact fun _ _ => rfl
  · rw [factory, ite_eq_right he]
    exact h.iso.1.leftInvOn_invFunOn

lemma jac_after (hx : x ∈ p.target) :
    (after p).J x = (p.act.J (shift p x)).mm (jac (shift p) x) :=
  jac_comp ((h.act.smooth_y _ (h.solves _ hx).1).diff le_top)
    ((smooth_shift (h.smooth x hx)).diff le_top)

lemma metric_after (hx : x ∈ p.target) :
    (after p).metric x = (p.act.metric (shift p x)).pull (jac (shift p) x) := by
  have hd : (after p).depth x = p.act.depth (shift p x) := by
    change p.act.depth x = _
    rw [h.same.2.2.2.2]
    exact h.depth _ _ (by rw [shift, bump_t])
  rw [Box.metric, hd, h.jac_after hx, Mat.pull_mm, Box.metric, Mat.smul_pull]
  rfl

lemma column (hx : x ∈ p.target) (i) :
    (jac (shift p) x).mv (axis (X 4) i) =
      axis (X 4) i + pd i (graph p) x • axis (X 4) 0 :=
  (jac_mv _ _ _).trans (pd_shift (h.smooth x hx) i)

lemma m_after (hx : x ∈ p.target) (i j) :
    m p (after p) i j x = m p p.act i j (shift p x) + correction p i j x := by
  have hs : (p.act.metric (shift p x)).Symm :=
    Mat.Symm.smul (Mat.Symm.pull (ER.unpack_swap _) _) _
  rw [m, ← Mat.bil_axis_axis ((after p).metric x), h.metric_after hx,
    Mat.pull_bil, h.column hx, h.column hx]
  simp only [Mat.bil_add_left, Mat.bil_add_right, Mat.bil_smul_left, Mat.bil_smul_right,
    Mat.bil_axis_axis, correction, r, m, unit_u, shift_unit, smul_eq_mul]
  rw [hs i 0]
  ring

lemma J_after (hx : x ∈ p.target) (i j) :
    J p (after p) i j x =
      J p p.host i j (shift p x) + r p j x * J p p.host i 0 (shift p x) := by
  have hJ : p.act.J = p.host.J := by rw [Box.J, h.same.2.1]; rfl
  rw [J, ← Mat.mv_axis_apply ((after p).J x), h.jac_after hx, hJ,
    Mat.mm_mv, h.column hx]
  simp only [Mat.mv_add, Mat.mv_smul, Pi.add_apply, Pi.smul_apply, Mat.mv_axis_apply,
    smul_eq_mul, r, J, unit_u, shift_unit]
  ring

lemma optical (hx : x ∈ p.target) (s : Set (X 4)) (rate : ℝ) :
    Frame.optical (output p s rate) x := by
  let a := finalGate p x
  obtain ⟨_, hs, he⟩ := h.solves x hx
  change a.Safe at hs
  change r p 1 x = a.root at he
  have hm : cut p (after p) x = a.metric := by
    funext i j
    simp only [cut, h.m_after hx, Gate.metric, Gate.adjust, correction, a, finalGate, Pi.add_apply]
    ring
  have hv : (fun i => m p (after p) 1 (screen i) x) = a.v + a.root • a.w := by
    rw [← he]
    funext i
    simp only [h.m_after hx, Gate.v, Gate.w, correction, a, finalGate, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  suffices H : m p (after p) 1 1 x = (cut p (after p) x).inv.bil
      (fun i => m p (after p) 1 (screen i) x) (fun i => m p (after p) 1 (screen i) x) from H
  rw [hm, hv, ← hs.solve, ← he, h.m_after hx]
  simp only [correction, a, finalGate]
  ring

lemma base (s : Set (X 4)) {rate} (hr : 1 ≤ rate) : Base (output p s rate) where
  host := by
    have hs : p.target ⊆ p.host.dom := h.same.1.symm ▸ h.toValid.sub
    exact bare (f := id) (g := id) h.host h.open_target hs
      (fun _ _ => contDiffAt_id) hs (by intros; simp [jac_id, Mat.det_one]) (fun _ _ => rfl)
  act := h.bare_after
  same := rfl
  flat _ hx := h.flat _ (h.toValid.sub hx)
  opt _ hx := h.optical hx s rate
  depth x _ := congrFun h.same.2.2.2.2 x
  scales _ hx := h.scales _ (h.toValid.sub hx)
  pos := ⟨h.pos.1, h.pos.2.1, hr, h.pos.2.2.2⟩

end Good

/-! ## Transformed perturbations -/

namespace Setup

variable (h : Setup K p k)
include h

/-! ### Metric slots -/

lemma shifted (i : Slot) :
    Pert K p k i.tariff (fun x => Slot.val p p.act i (shift p x) - Slot.val p p.host i x) :=
  h.shift_pert (h.m_host _ _) (h.allow i)

lemma mult_row (i) : Mult K p k (fun x => m p p.act 0 i (shift p x)) := by
  refine h.pert_mult (h.quiet_m 0 i) ?_
  induction i using Fin.cases with
  | zero => exact h.shifted .m00
  | succ i => exact h.weaken (h.shifted (.m0 i))

lemma corr {t : Tariff} {i j}
    (hi : Pert K p k t (Warp.r p i)) (hj : Pert K p k t (Warp.r p j)) :
    Pert K p k t (correction p i j) := by
  have hm := h.mult (h.weaken (h.slope_strong j))
  exact ((h.times hi (h.mult_row j)).add (h.times hj (h.mult_row i))).add
    (h.times (h.times hi hm) (h.mult_row 0))

lemma corr_strong (i j) : Pert K p k .strong (correction p i j) :=
  h.corr (h.slope_strong _) (h.slope_strong _)

lemma corr_trace (i j : Fin 3) : Pert K p k .trace (correction p i.succ j.succ) :=
  h.corr (h.slope_trace _) (h.slope_trace _)

lemma pert_m (i : Slot)
    (hc : Pert K p k i.tariff (correction p i.pair.1 i.pair.2)) :
    Pert K p k i.tariff (Slot.val p (after p) i - Slot.val p p.host i) := by
  refine ((h.shifted i).add hc).congr ?_
  evt [h.good] with hg
  intro x hx
  unfold Slot.val
  rw [Pi.sub_apply, hg.m_after hx]
  ring

lemma pert_1 (i) :
    Pert K p k .trace (m p (after p) 1 (screen i) - m p p.host 1 (screen i)) := by
  refine h.pert_m (.m1 i) ?_
  simp only [Slot.pair]
  rw [screen.eq_succ]
  exact h.corr_trace 0 _

/-! ### Trace

Take the shifted raw trace perturbation as a single pair. The remainder
has the same improved carrier size: changes due to shifting the host
cut metric and its inverse, plus the pullback correction.
-/

def against (p : Panel) (i j : Fin 2) (x : X 4) := (cut p p.host x).inv i j

lemma against_quiet (i j) : Quiet K p k (against p i j) 1 := by
  intro x hx
  have hc : K.g.Sym (k+8) (cut p p.host) x (price p x) 1 :=
    .pi fun _ => .pi fun _ => h.quiet_m _ _ _ hx
  have hd := (h.mild x hx).cutdet
  refine ((hc.mat_inv ?_ ?_).apply i).apply j
  · dominance only [hd]
  · simpa only [one_pow, one_mul] using
      hc.val.mat_inv (b := 1) (by dominance only [hd])

def traceError (p : Panel) (i j : Fin 2) (x : X 4) :=
  -((against p i j (shift p x) - against p i j x) *
    (cut p p.act (shift p x) i j - cut p p.host (shift p x) i j)) +
  (cut p p.host (shift p x) i j - cut p p.host x i j + correction p (screen i) (screen j) x) *
    against p i j x

lemma error (i j) : Pert K p k .trace (traceError p i j) := by
  have ha := h.against_quiet i j
  refine Bill.add (h.times (h.change_quiet (h.quiet_one ha)) ?_).neg
    (h.times ?_ (h.quiet_mult ha))
  · have hb := h.shift_edge (t := .strong) (h.scr i j)
    exact h.mult (h.weaken hb)
  · refine (h.change_quiet (h.slow_quiet (h.m_host _ _))).add ?_
    simp only [screen.eq_succ]
    exact h.corr_trace _ _

lemma pert_trace : Pert K p k .trace (tr p (after p) - tr p p.host) := by
  have he : Pert K p k .trace (fun x => ∑ i, ∑ j, traceError p i j x) :=
    Bill.sum fun i => Bill.sum (h.error i)
  refine ((h.shift_edge (t := .trace) h.trace).add he).congr ?_
  evt [h.good] with hg
  intro x hx
  simp only [Pi.sub_apply, tr, Mat.trace, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [traceError, against, cut, hg.m_after hx]
  ring

/-! ### Jacobian -/

lemma quiet_J (i j) : Quiet K p k (Frame.J p p.host i j) 1 :=
  h.sharpen_slow (h.J i j) fun x hx => ((h.mild x hx).jac i j).val

lemma pert_J (i j) : Pert K p k .std (Frame.J p (after p) i j - Frame.J p p.host i j) := by
  have hm : Mult K p k (fun x => Frame.J p p.host i 0 (shift p x)) :=
    h.pert_mult (h.quiet_J i 0) (h.change_quiet (h.slow_quiet (h.J i 0)))
  refine ((h.times (h.weaken (h.slope_strong j)) hm).add
    (h.change_quiet (h.slow_quiet (h.J i j)))).congr ?_
  evt [h.good] with hg
  intro x hx
  rw [Pi.sub_apply, hg.J_after hx]
  ring

/-! ### Cylinder fields -/

open Axial

lemma pert_aux (i) : Pert K p k .std (CF.aux i (after p) - CF.aux i p.host) := by
  refine (h.change_quiet (h.slow_quiet (h.a i))).congr ?_
  evt [h.valid] with hg
  intro x _
  simp only [Pi.sub_apply, CF.aux, ← hg.same.2.1, ← hg.same.2.2.1]
  rfl

lemma pert_daux (i j) : Pert K p k .std (daux i j (after p) - daux i j p.host) := by
  refine (h.change_quiet (h.slow_quiet (h.da i j))).congr ?_
  evt [h.valid] with hg
  intro x _
  simp only [Pi.sub_apply, daux, ← hg.same.2.1, ← hg.same.2.2.1]
  rfl

/-! ### Force -/

/-- Transverse force comparison. Derivative on correction is directly
controlled by its strong tariff; in the raw term a potentially
expensive label derivative is suppressed by the small angle. -/
lemma force (hx : Ev (x ∈ p.target)) (i) :
    K.g.Dom (pd (screen i) (m p (after p) 0 0) x)
      (1 + |pd (screen i) (m p p.act 0 0) (shift p x)|) := by
  have hy := (h.solves hx).mono And.left
  have he : Ev (pd (screen i) (m p (after p) 0 0) x =
      (pd (screen i) (m p p.act 0 0) (shift p x) +
       pd (screen i) (graph p) x * pd 0 (m p p.act 0 0) (shift p x)) +
      pd (screen i) (correction p 0 0) x) := by
    evt [h.good, hx, hy] with hg hx hy
    have hs := hg.smooth x hx
    have ht := smooth_shift hs
    have hm := hg.toValid.m_smooth hy 0 0
    have ha : CAt ⊤ (fun y => m p p.act 0 0 (shift p y)) x := hm.chain ht
    have hc : CAt ⊤ (correction p 0 0) x := by
      unfold correction
      simp only [Warp.r, unit_u]
      est
    have e : m p (after p) 0 0 =ᶠ[𝓝 x] fun y => m p p.act 0 0 (shift p y) + correction p 0 0 y := by
      filter_upwards [hg.open_target.mem_nhds hx] with y hy using hg.m_after hy _ _
    rw [pd_congr _ e, pd_add _ (ha.diff le_top) (hc.diff le_top),
      pd_chain _ (hm.diff le_top) (ht.diff le_top), pd_shift hs, map_add, map_smul]
    rfl
  dominance! only [he, h.transverse (h.corr_strong 0 0) hx i,
    h.value (h.gradient_strong (screen i)) hx, h.raw_label hy, h.cash hx]

end Setup

/-! ## Passing to frame prices -/

/-- Instantiate also the final rate for export to Frame. -/
structure Checkout (K : Scale) (p : ℋ Panel) (k : ℕ∞) (rate : ℋ ℝ) : Prop
    extends Setup K p k where
  rate_pos : Ev (1 ≤ rate)
  raise : K.g.Dom (p.R ^ 16) rate
  reserve : K.g.Dom (rate ^ (10^12) * p.ℓ) 1

namespace Checkout

open Axial

variable (h : Checkout K p k rate)
include h

section
variable {s : ℋ (Set (X 4))}
local notation "P" => output p s rate

lemma high_cap (hx : Ev (x ∈ p.target)) (i) : K.g.Dom rate (highCap P x i) := by
  change K.g.Dom _ (rate * (Frame.unit p i x)⁻¹)
  dominance only [h.unit_val (h.dom hx) i]

lemma edge_cap (hx : Ev (x ∈ p.target)) (i) : K.g.Dom (cap P x i) (edgeCap P x i) := by
  simp only [cap, edgeCap]
  split
  · exact .refl
  · change K.g.Dom (rate / b p x) (highCap P x i / b p x)
    dominance only [h.high_cap (s := s) hx i]

lemma price_cap (i) : K.g.Dom (price p x i) (cap P x i) := by
  simp only [price, cap]
  split
  · change K.g.Dom _ rate
    dominance only [h.limits, h.raise]
  · change K.g.Dom _ (rate / b p x)
    dominance only [h.limits, h.raise]

lemma edge {f : ℋ (X 4 → ℝ)} {t : Tariff} (hf : Pert K p k t f) :
    Edge K P k f (t.edge p) (t.carrier p) := by
  obtain ⟨g, l, he, hs⟩ := hf
  have hr : Ev (3 * p.R * p.ℓ < rate * p.ℓ) := by dominance only [h.rate_pos, h.limits, h.raise]
  refine ⟨g, l, ?_, ?_⟩
  · evt [he, hr] with he hr
    intro x hx
    obtain ⟨ha, hp, hb⟩ := he x hx
    exact ⟨ha, hp, fun hx => hb (hr.trans hx)⟩
  · intro x hx
    obtain ⟨ha, hl⟩ := hs x hx
    have hm (z : ℋ ℝ) : K.g.Dom (p.R ^ 16 * p.d x ^ 2 * z) (rate * p.d x ^ 2 * z) := by
      dominance only [h.limits, h.raise]
    refine ⟨(ha.cost h.price_cap).mono (hm _), fun θ => ((hl θ).cost ?_).mono (hm _)⟩
    rintro (i | _)
    · exact h.price_cap _
    · change K.g.Dom (p.R ^ 3) rate
      dominance only [h.limits, h.raise]

lemma split {f : ℋ (X 4 → ℝ)} {t : Tariff} (hf : Pert K p k t f) :
    Split K P k f (fun x => rate * p.d x ^ 2 * t.edge p x)
      (fun x => rate * p.d x ^ 2 * t.carrier p) := by
  obtain ⟨g, l, he, hs⟩ := h.edge (s := s) hf
  refine ⟨g, l, he, fun x hx => ?_⟩
  obtain ⟨ha, hl⟩ := hs x hx
  refine ⟨ha.cost (h.edge_cap hx), fun θ => (hl θ).cost ?_⟩
  rintro (i | _)
  · exact h.edge_cap hx _
  · exact .refl

lemma host_fact {f : ℋ (X 4 → ℝ)} {a b : ℋ ℝ} (hx : Ev (x ∈ p.target))
    (hf : K.g.Sym (k+8) f x (fun _ => p.R) a) (hab : K.g.Dom a b) :
    K.g.Sym k f x (highCap P x) b := by
  refine ((hf.lower (by enat_omega)).cost ?_).mono hab
  intro i
  dominance only [h.high_cap (s := s) hx i, h.limits, h.raise]

lemma record (t : Tariff) {f : ℋ CF} (hh : Slow K p (k+8) (f (P).host))
    (hp : Pert K p k t (f (P).act - f (P).host)) : Record K P k f (t.edge p) (t.carrier p) :=
  ⟨fun x hx => h.host_fact hx (hh x (h.dom hx)) (show K.g.Dom p.R rate by
    dominance only [h.limits, h.raise]), h.split hp⟩

lemma record_row (i : Fin 3) : Strong K P k (fun B => m P B 0 i.succ) :=
  h.record .strong (h.m_host _ _) (h.pert_m (.m0 i) (h.corr_strong _ _))

lemma input : Input K P k where
  base := by
    evt [h.good, h.rate_pos] with hg hr
    exact hg.base s hr
  mild x hx := by
    cases h.mild x (h.dom hx)
    constructor <;> assumption
  r := show ¬ K.g.Dom rate 1 by dominance only [h.limits, h.raise]
  margin := h.reserve
  phase := show K.g.Dom (p.Ω * p.ℓ ^ 2) rate by dominance only [h.phase, h.limits, h.raise]
  gain x hx :=
    ⟨(h.gain _ (h.dom hx)).1, fun i => ((h.gain _ (h.dom hx)).2 i).1⟩
  g i := h.record .std (h.g i) (h.shift_pert (f := CF.g i p.act) (h.g i) (h.gact i))
  aux i := h.record .std (h.a i) (h.pert_aux i)
  dg i j := h.record .wave (h.dg i j)
    (h.shift_pert (f := Frame.dg i j p.act) (h.dg i j) (h.dgact i j))
  daux i j := h.record .std (h.da i j) (h.pert_daux i j)
  jac i j := h.record .std (h.J i j) (h.pert_J i j)
  m00 := h.record .std (h.m_host _ _) (h.pert_m .m00 (h.weaken (h.corr_strong _ _)))
  m01 := h.record_row 0
  m0 i := by rw [screen.eq_succ]; exact h.record_row _
  m1 i := h.split (h.pert_1 i)
  screen i j := h.record .strong (h.m_host _ _) (h.pert_m (.scr i j) (h.corr_strong _ _))
  trace := h.split h.pert_trace
  unit i x hx := h.host_fact hx (h.unit i _ (h.dom hx))
    (by change K.g.Dom _ (rate * Frame.unit p i x); dominance only [h.limits, h.raise])
  depth x hx := h.host_fact hx (h.depth _ (h.dom hx))
    (by change K.g.Dom _ (rate * p.host.depth x); dominance only [h.limits, h.raise])

lemma envelope :
    Edge K P k (fun x => shift p x 0 - x 0)
      (fun x => p.ℓ * b p x ^ 2) (p.ℓ ^ 3 * Real.sqrt p.ℓ) := by
  simp only [shift, bump_u, add_sub_cancel_left]
  exact h.edge h.graph_bill

end

theorem success (s : ℋ (Set (X 4))) : Success K p k rate (factory p) s where
  in_place := by evt [h.good] with hg; exact hg.place
  input := h.input
  near x hx := by
    constructor
    · have hb := (h.value (h.relax h.graph_bill) hx).smul (.const (axis (X 4) 0))
      refine Dom.trans (hb.congr ?_) (by dominance only [h.cash hx])
      evt []; change _ = shift p x - x; rw [shift, bump, add_sub_cancel_left]
    · exact h.jac_near hx
  force _ hx := h.force hx
  envelope _ := h.envelope

end Checkout

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Warp
