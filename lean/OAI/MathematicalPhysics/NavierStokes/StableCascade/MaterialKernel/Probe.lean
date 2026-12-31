module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.MaterialKernel.KernelCalculus
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.MaterialKernel.AngularAndRadialCalculus
import OAI.MathematicalPhysics.NavierStokes.StableCascade.MaterialKernel.Geometry
import OAI.MathematicalPhysics.NavierStokes.StableCascade.MaterialKernel.Expansion


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace StableCascade.MaterialKernel

open Analysis.AsymptoticField Set
open Real (exp)
open scoped FastNormed Fast FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

attribute [local irreducible] K₀ dK₀ Motion.K Motion.dK Motion.B Motion.dB

variable {A : Aperture} {m : Motion} {w : Window A}

/-! ## One pass -/

variable {x y : AsymptoticVector3}

@[expose] public section

/-- Inputs to the two-pass argument (besides LowRank). -/
structure Scene (A : Aperture) (m : Motion) where
  R : Grid
  S : Grid
  M : AsymptoticVector3 → AsymptoticVector3 → AsymptoticMatrix3
  a : AsymptoticVector3 → Ops
  b : AsymptoticVector3 → Ops
  controls : Controls A m
  separates : Separates A m
  receiver : R.Valid A 1
  source : S.Valid A (-1)
  fit : Fit A m R S M a b

variable {D : Scene A m} {ε : ℝ}

/-- Needed receivers: near the center, or in a specified pool for far comparisons. -/
def rows (D : Scene A m) (w : Window A) (allowed : Set AsymptoticVector3) : Set AsymptoticVector3 :=
  D.R.sites ∩ (w.near ∪ allowed)

structure RowFit (D : Scene A m) (w : Window A) (ε : ℝ)
    (x : AsymptoticVector3) (r : 𝓡 → Ops) (T : Heats)
      (E : AsymptoticVector3 → AsymptoticMatrix3) : Prop where
  heat : HeatResponse A m x r T
  smooth : SmoothError A x E
  zero : x ∈ w.near → E = 0
  error {y : AsymptoticVector3} : y ∈ w.test → y ∈ D.S.sites →
    ‖m.total x y (fun t => D.a x + r t) (D.b y) + E y - D.M x y‖ ≤ ε

/-- Inputs for **one** smoothing + descent pass. The row
data are chosen with a uniform residual bound; from this point
until the end of the descent we can forget constant scalar shifts. -/
structure Pass (D : Scene A m) (w : Window A) (ε : ℝ) where
  allowed : Set AsymptoticVector3
  good : w.Good D.R D.S D.M allowed
  floor : exp (-1.24 * A.p) ≤ ε
  r : AsymptoticVector3 → 𝓡 → Ops
  T : AsymptoticVector3 → Heats
  E : AsymptoticVector3 → AsymptoticVector3 → AsymptoticMatrix3
  valid {x : AsymptoticVector3} : x ∈ rows D w allowed → RowFit D w ε x (r x) (T x) (E x)

namespace Pass
variable (P : Pass D w ε)

abbrev needed := rows D w P.allowed

include P in
lemma nonneg : 0 ≤ ε := (Real.exp_nonneg _).trans P.floor

lemma need (hx : x ∈ D.R.sites) (hx' : x ∈ w.test) : x ∈ P.needed :=
  ⟨hx, .inl (w.test_near hx')⟩

/-- Combined receiver operator, including heat response. -/
def q (x : AsymptoticVector3) (t : 𝓡) : Ops := D.a x + P.r x t

lemma timed (hx : x ∈ P.needed) : Timed m (P.q x) (exp (2 * A.p)) :=
  ⟨(RegularOn.const (D.a x)).add (P.valid hx).heat.reg, fun t ht => by
    unfold q
    trop [(P.valid hx).heat.bound t ht, (D.fit.receiver x hx.1).2, A.budget]⟩

end Pass
end

variable {D : Scene A m} {ε : ℝ}

/-! ## Cancellation -/

/-- The source response in a row. -/
def Motion.response (m : Motion) (x y : AsymptoticVector3) : Ops →ₗ[𝓡] AsymptoticMatrix3 where
  toFun z := ∑ j, m.back x y (z j)
  map_add' := by intros; simp [Finset.sum_add_distrib]
  map_smul' := by intros; simp [Finset.smul_sum]

lemma Motion.response_apply (x y) (z : Ops) :
    m.response x y z = ∑ j, m.back x y (z j) := rfl

namespace Pass
variable (P : Pass D w ε)

/-- Far-row basket. For probing we require a lower bound on depth. -/
abbrev basket (probe) := w.far D.R P.allowed probe

lemma far {probe} (i : P.basket probe) : i.val ∈ P.needed :=
  ⟨i.prop.1, .inr i.prop.2.1⟩

/-- The known term (everything besides the source operators). -/
def datum (x y : AsymptoticVector3) : AsymptoticMatrix3 :=
  m.changeK x y + (∑ j : Fin 4, m.front x y (fun t => P.q x t j)) + P.E x y

/-- Predicted reading with source operators set to z. -/
def predict (x y : AsymptoticVector3) (z : Ops) : AsymptoticMatrix3 :=
  P.datum x y + m.response x y z

lemma predict_eq (x y z) :
    P.predict x y z = m.total x y (P.q x) z + P.E x y := by
  simp only [predict, datum, Motion.total, Motion.response_apply, Finset.sum_add_distrib]
  abel

lemma residual (hx : x ∈ P.needed) (hy : y ∈ w.test) (hy' : y ∈ D.S.sites) :
    ‖P.predict x y (D.b y) - D.M x y‖ ≤ ε := by
  rw [predict_eq]
  exact (P.valid hx).error hy hy'

/-- Comparison of one receiver row to far rows. -/
structure Comparator (P : Pass D w ε) (probe : Bool) (x : AsymptoticVector3) where
  site : x ∈ D.R.sites
  near : x ∈ w.near
  L : (P.basket probe → AsymptoticMatrix3) →ₗ[𝓡] AsymptoticMatrix3
  pivot : ∀ y ∈ D.S.sites, L (fun i => D.M i y) = D.M x y
  gain : ∀ f r, 0 ≤ r → (∀ i, ‖f i‖ ≤ r) → ‖L f‖ ≤ exp (0.03 * A.q) * r

lemma compare (hx : x ∈ D.R.sites) (hx' : x ∈ w.near)
    (probe : Bool) (hd : probe = true → exp w.l ≤ ‖x 1‖) :
    Nonempty (P.Comparator probe x) := by
  obtain ⟨L, hL, h⟩ := P.good _ hx hx' probe hd
  exact ⟨hx, hx', L, hL, h⟩

namespace Comparator
variable {P : Pass D w ε} {probe} (C : P.Comparator probe x)

include C in
lemma need : x ∈ P.needed := ⟨C.site, .inl C.near⟩

/-- Row difference (near receiver against far receivers). -/
def diff : (AsymptoticVector3 → AsymptoticMatrix3) →ₗ[𝓡] AsymptoticMatrix3 :=
  let sample : AsymptoticVector3 →
    (AsymptoticVector3 → AsymptoticMatrix3) →ₗ[𝓡] AsymptoticMatrix3 := LinearMap.proj
  sample x - C.L.comp (LinearMap.pi fun i => sample i)

lemma diff_apply (f) : C.diff f = f x - C.L (fun i => f i) := rfl

lemma small {f : AsymptoticVector3 → AsymptoticMatrix3} {d} (hd : 0 ≤ d)
    (h : ∀ x ∈ P.needed, ‖f x‖ ≤ d) :
    ‖C.diff f‖ ≤ exp (0.03 * A.q) * d := by
  rw [diff_apply]
  trop [A.budget, h x C.need, C.gain (fun i => f i) d hd (fun i => h _ (P.far i))]

/-- Algebraic cancellation against the low-rank array for a grid column. -/
lemma cancellation {f : AsymptoticVector3 → AsymptoticMatrix3} {d} (hd : 0 ≤ d)
    (hy : y ∈ D.S.sites) (h : ∀ x ∈ P.needed, ‖f x - D.M x y‖ ≤ d) :
    ‖C.diff f‖ ≤ exp (0.03 * A.q) * d := by
  have hz : C.diff (D.M · y) = 0 := sub_eq_zero.mpr (C.pivot _ hy).symm
  rw [← sub_zero (C.diff f), ← hz, ← map_sub]
  exact C.small hd h

variable {d b : ℝ}

lemma disc_far {f : 𝓡 → P.basket probe → AsymptoticMatrix3} (hd : 0 ≤ d)
    (h : ∀ i, BDisc (fun t => f t i) d) :
    BDisc (fun t => C.L (f t)) (exp (0.03 * A.q) * d) := by
  have : CompleteSpace AsymptoticMatrix3 := ModelVectorSpace.complete
  exact .via_linear hd h C.L (Real.exp_pos _) C.gain

lemma disc {f : 𝓡 → AsymptoticVector3 → AsymptoticMatrix3}
    (hx : BDisc (fun t => f t x) b) (hd : 0 ≤ d)
    (h : ∀ i : P.basket probe, BDisc (fun t => f t i) d) :
    BDisc (fun t => C.diff (f t)) (max b (exp (0.03 * A.q) * d)) :=
  hx.sub (C.disc_far hd h)

end Comparator
end Pass

/-! ## Analytic estimates for the known factors

We vary the source on a single disc, keeping specified gaps.
-/

section
variable {v : AsymptoticVector3} {l g : ℝ}

/-- Vary source `y` in direction `v`, staying within the regime of estimates
specified by depth and possible transverse gap (`l`, `g`). -/
structure Lane (A : Aperture) (x y v : AsymptoticVector3) (l g : ℝ) : Prop extends A.Gap x y l g where
  step : v ∈ box (l - 100 * A.α) (g - 100 * A.α)

lemma Lane.gap (h : Lane A x y v l g) (t : 𝓡) (ht : ‖t‖ < 1) : A.Gap x (y + t • v) l g := by
  have hd := smul_mem_box h.step ht.le
  have : 0 < A.α := A.α_pos
  exact {
    rx := h.rx
    tx := add_mem_box h.tx (box_subset
      (le_trans (sub_le_self _ (by positivity)) h.toGap.normal_scale_le)
      (le_trans (sub_le_self _ (by positivity)) h.toGap.scale_le) hd)
    le := h.le
    lower := h.lower
    normal := by
      rw [Pi.add_apply, ← sub_sub]
      trop [A.budget, hd.2, h.normal]
    third := h.third.imp_right (fun h' => by
      rw [Pi.add_apply, ← sub_sub]
      trop [A.budget, (norm_le_pi_norm _ 2).trans hd.1, h'])
  }

lemma Aperture.Gap.lane (h : A.Gap x y l g) (hv : ‖v‖ ≤ exp (l - 100 * A.α)) :
    Lane A x y v l g :=
  ⟨h, hv.trans (by trop [lin% h.le]), (norm_le_pi_norm v 1).trans hv⟩

lemma Aperture.Gap.rest (h : A.Gap x y l g) : Lane A x y 0 l g := ⟨h, zero_mem_box⟩

lemma Lane.disc (h : Lane A x y v l g)
    {f : AsymptoticVector3 × AsymptoticVector3 → AsymptoticMatrix3} {b}
    (hf : RegularOn f A.pairs)
    (hj : ∀ y, A.Gap x y l g → JetBound (A.pairDirs l g) f (x, y) b) :
    BDisc (fun t : 𝓡 => f (x, y + t • v)) b :=
  ((Drift.const x).pair (.line y v)).disc A.isOpen_pairs hf
    (fun t ht => (h.gap t ht).pairs) (fun t ht => hj _ (h.gap t ht))
    ⟨zero_mem_box, h.step⟩

lemma Pass.datum_disc (P : Pass D w ε) (hx : x ∈ P.needed)
    (h : Lane A x y v l g) :
    BDisc (fun t : 𝓡 => P.datum x (y + t • v)) (exp (2.5 * A.p)) := by
  refine .add_same (.add_same ?_ (.sum (Real.exp_nonneg _) (fun j _ => ?_))) ?_
  · exact (h.disc D.controls.changeK.reg (fun _ => D.controls.jet_changeK)).weaken
      (by trop [A.budget])
  · have hj := (P.timed hx).order j
    exact (h.disc (D.controls.reg_front hj.reg) (fun _ => D.controls.jet_front hj)).weaken
      (by trop [cost_nonneg, cost_le h.toGap (show j.val ≤ 3 by omega), A.budget])
  · have hu : IsOpen {y | (x, y) ∈ A.pairs} := A.isOpen_pairs.preimage
      (continuous_const.prodMk continuous_id)
    exact ((Drift.line y v).disc hu (P.valid hx).smooth.reg (fun _ ht => (h.gap _ ht).pairs)
      (fun _ ht => (P.valid hx).smooth.jet _ _ _ (h.gap _ ht)) h.step).weaken
      (by trop [A.budget])

namespace Controls
variable (H : Controls A m) {b : ℝ}
include H

/-- Response of a single order (sharp bound). -/
lemma disc_back (h : Lane A x y v l g) {j} {z : 𝓡 → COp j} (hz : BDisc z b) :
    BDisc (fun t => m.back x (y + t • v) (z t)) (A.cost l g j * b) := by
  simp only [Motion.back_apply]
  exact .sum (mul_nonneg cost_nonneg hz.nonneg) fun s _ =>
    disc_mm (h.disc (H.reg_md_merge s) (fun _ h => H.jet_md_merge h s)) (disc_trans (hz.apply s))

lemma disc_back_coarse (h : Lane A x y v l g) {j} (hj : j ≤ 3) {z : 𝓡 → COp j} (hz : BDisc z b) :
    BDisc (fun t => m.back x (y + t • v) (z t)) (exp (20 * A.q) * b) :=
  (H.disc_back h hz).weaken (mul_le_mul_of_nonneg_right (cost_le h.toGap hj) hz.nonneg)

public lemma back_norm (h : A.Gap x y l g) {j} (hj : j ≤ 3) (z : COp j) :
    ‖m.back x y z‖ ≤ exp (20 * A.q) * ‖z‖ := by
  simpa using (H.disc_back_coarse h.rest hj (.const z)).norm_zero_le

lemma disc_response (h : Lane A x y v l g) {z : 𝓡 → Ops} (hz : BDisc z b) :
    BDisc (fun t => m.response x (y + t • v) (z t)) (exp (20 * A.q) * b) :=
  .sum (s := Finset.univ) (mul_nonneg (Real.exp_nonneg _) hz.nonneg) fun j _ =>
    H.disc_back_coarse h (by omega) (hz.apply j)

lemma response_le (h : A.Gap x y l g) (z : Ops) :
    ‖m.response x y z‖ ≤ exp (20 * A.q) * ‖z‖ := by
  simpa using (H.disc_response h.rest (.const z)).norm_zero_le

end Controls

/-! ## Choosing gaps -/

namespace Scene
variable (D)

public lemma pos (hx : x ∈ D.R.sites) : 0 < x 1 := by simpa using D.receiver.sign_pos x hx

public lemma band_gap (hx : x ∈ D.R.sites) (hy : y ∈ w.band (-1)) :
    A.Gap x y w.s w.s where
  rx := D.receiver.subset hx
  tx := w.near_domain (w.test_near hy.1)
  le := le_rfl
  lower := Real.exp_le_exp.mp (by trop [A.budget, w.scale])
  normal := by
    rw [← hy.2.1, ← norm_neg (y 1), sub_eq_add_neg]
    exact norm_mono (le_of_lt (by simpa only [neg_one_mul] using hy.2.2))
      (le_add_of_nonneg_left (D.pos hx).le)
  third := .inl rfl

lemma probe_gap (hx : x ∈ D.R.sites) (hy : y ∈ w.patch)
    (hl : w.l - A.β ≤ l) (hd : exp l ≤ ‖x 1‖) :
    A.Gap x y l l where
  rx := D.receiver.subset hx
  tx := w.near_domain (w.patch_near hy)
  le := le_rfl
  lower := Real.exp_le_exp.mp (by trop [A.budget, w.scale, lin% hl])
  normal := by
    have : ‖y 1‖ ≤ exp (w.s + A.β) := w.depth_le.trans hy
    trop [hd, this, lin% hl, w.scale, A.budget]
  third := .inl rfl

end Scene

lemma Pass.far_gap (P : Pass D w ε) {probe} (i : P.basket probe) (hy : y ∈ w.patch)
    (h : A.Gap i y l g) :
    A.Gap i y l (-0.5 * A.q) :=
  ⟨h.rx, h.tx, h.normal_scale_le.trans (Real.exp_le_exp.mp (by trop [A.budget])),
    h.lower, h.normal, .inr (by
      have h2 : ‖y 2 - w.z 2‖ ≤ exp (w.s + A.β) :=
        (norm_le_pi_norm (y - w.z) 2).trans hy
      rw [← sub_sub_sub_cancel_right _ _ (w.z 2)]
      trop [h2, i.prop.2.2.1, A.budget, w.scale])⟩

end

/-!
## Probes from the opposite side (IV, CO.e1–2)

A finite set of receiver rows samples a local system for the source
operators, analytic in the source position on a smaller patch. In
each row we subtract the comparison against far receiver rows as
above. Thanks to sharper kernel estimates, we don't need high
angular cancellations for *this* step: even with far contributions in
the system, its normalized response stays close to a coercive ideal
probe. At sources in the grid, the actual coefficients solve the
system up to small errors. Thus least squares provides an analytic
approximation.

We smooth only sources, simplifying both probing (no heat operators
among the unknowns) and the descent (which will be based at receiver
grid points).
-/

namespace Probe
variable {X : AsymptoticVector3} {d : ℝ}

def node (i : ℕ) : 𝓡 := ((i + 1 : ℕ) : 𝓡)

/-- Unit-Vandermonde bound, to separate orders. -/
lemma coefficients {n : ℕ} (c : Fin n → AsymptoticMatrix3) (hd : 0 ≤ d)
    (h : ∀ i : Fin n, ‖∑ j, node i ^ j.val • c j‖ ≤ d) :
    ∀ j, ‖c j‖ ≤ d := by
  intro j
  have hu : UnitNodes (fun i : Fin n => node i) := nodes_pos.comp Fin.val_injective
  rw [← hu.extract_fin c j]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hd fun i _ => ?_
  rw [norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hu.norm_vandermonde_inv_le j i)).trans (h i)

/-- Ideal response for a normalized probe.

We want to measure an order-normalized source symbol `z` against a receiver
placed at `x + rX` with `x` the patch center, `R = cpowN w.l` the probe scale
and `r = R / node i`. This would be the response if
* the source were exactly at `x`,
* we didn't round receiver location to grid,
* we froze the kernel,
* we didn't subtract a combination of far rows;

see `Aim.response` for the actual analytic system. -/
def ideal (m : Motion) (x X : AsymptoticVector3) (i : Fin 4) (z : Ops) : AsymptoticMatrix3 :=
  ∑ j : Fin 4, node i ^ j.val • ((z j).actMat (m.principal x) X)ᵀ

/-- A finite stencil of angles for which the ideal responses are coercive. -/
lemma stencil (H : Separates A m) (hx : x ∈ A.domain) :
    ∃ (ι : Type) (_ : Fintype ι) (X : ι → AsymptoticVector3),
      (∀ k, ‖X k‖ ≤ 1 ∧ X k 1 = 1) ∧
      ∀ z : Ops, z.Canon → ∀ e : ℝ, 0 ≤ e →
        (∀ k i, ‖ideal m x (X k) i z‖ ≤ e) → ‖z‖ ≤ e := by
  choose tests ht using fun j : Fin 4 => H.tests j (by omega) 0
  let p (τ : Test 0) i : AsymptoticVector3 := ![-τ.b, 1, τ.moment.pt i]
  -- Take every point from every separating moment for every order.
  refine ⟨(j : Fin 4) × (τ : tests j) × Fin τ.val.moment.size, inferInstance,
    (fun k => p k.2.1 k.2.2), ?_, ?_⟩
  · rintro ⟨j, ⟨τ, -⟩, i⟩
    exact ⟨slit_norm le_rfl τ.small (τ.moment.small i), rfl⟩
  -- Separation tests at single orders; Vandermonde to select that order in the probe.
  intro z hz e he hb
  refine (pi_norm_le_iff_of_nonneg he).mpr fun j => ?_
  obtain ⟨τ, hτ, hle⟩ := (ht j).left hx (hz j)
  unfold Test.apply Moment.apply at hle
  refine hle.trans (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg he fun k _ => ?_)
  rw [norm_smul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (τ.moment.bound k)).trans ?_
  rw [← Matrix.norm_transpose]
  exact coefficients (fun j => ((z j).actMat (m.principal x) (p τ k))ᵀ) he
    (hb ⟨j, ⟨τ, hτ⟩, k⟩) j

/-! ### Order normalization -/

def space : Submodule 𝓡 Ops where
  carrier := {z | z.Canon}
  zero_mem' := fun _ => Op.canon_zero
  add_mem' ha hb j := (ha j).add (hb j)
  smul_mem' c _ ha j := (ha j).smul c

def dilate (r : 𝓡) : Ops →ₗ[𝓡] Ops where
  toFun z j := r ^ j.val • z j
  map_add' _ _ := funext fun _ => smul_add ..
  map_smul' a z := funext fun j => smul_comm (r ^ j.val) a (z j)

/-- The normalization taking probe unknowns to ordinary operators:
multiply the order-`j` component by `(-R)^j`. -/
def restore (w : Window A) := dilate (-cpowN w.l)

lemma dilate_mem {z : Ops} (hz : z ∈ space) (r) :
    dilate r z ∈ space := fun j => (hz j).smul (r ^ j.val)

lemma restore_norm (w : Window A) (z) : ‖restore w z‖ ≤ ‖z‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
  change ‖(-cpowN w.l) ^ j.val • z j‖ ≤ _
  rw [norm_smul, norm_pow]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (by trop [A.budget, w.scale]))).trans (norm_le_pi_norm z j)

lemma preimage (w : Window A) {z} (hz : z ∈ space) :
    ∃ a ∈ space, restore w a = z := by
  refine ⟨_, dilate_mem hz (-cpowN w.l)⁻¹, funext fun j => ?_⟩
  change (-cpowN w.l) ^ j.val • (-cpowN w.l)⁻¹ ^ j.val • z j = z j
  rw [inv_pow, smul_inv_smul₀ (pow_ne_zero _ (neg_ne_zero.mpr (cpowN_pos _).ne'))]

/-- Normalized single-row response. Relative to probe depth (`w.l`), lose for
finer depth (`l`) and gain for third-coordinate separation (`g`). -/
lemma disc_scaled (H : Controls A m) {r : 𝓡} (hr : ‖r‖ = exp w.l)
    {v l g} (hl : l ≤ w.l) (h : Lane A x y v l g) (z : Ops) :
    BDisc (fun t : 𝓡 => r ^ 3 • m.response x (y + t • v) (restore w z))
      (exp (400 * A.α + l - g + 6 * (w.l - l)) * ‖z‖) := by
  simp only [Motion.response_apply, Finset.smul_sum]
  refine .sum (by positivity) fun j _ =>
    ((H.disc_back h (.const ((-cpowN w.l) ^ j.val • z j))).const_smul _).weaken ?_
  have hj : j.val ≤ 3 := by omega
  rw [norm_smul, norm_pow, norm_pow, norm_neg, norm_cpowN, hr]
  rw [Aperture.cost, mul_mul_mul_comm _ (exp _) (exp w.l ^ _), ← mul_pow, ← Real.exp_add]
  have hab : 1 ≤ exp (-(l - 100 * A.α) + w.l) := by trop [lin% hl, A.budget]
  trop [pow_le_pow_right₀ hab hj, norm_le_pi_norm z j]

/-! ### One sample -/

variable {P : Pass D w ε} {i : Fin 4}

/-- Sample at direction X, radius `R / node i`, rounded. -/
structure Aim (P : Pass D w ε) (X : AsymptoticVector3) (i : Fin 4) where
  angle : X ∈ A.angles
  r : 𝓡
  pos : 0 < r
  radius : ‖r‖ = exp w.l
  ratio : node i * r = cpowN w.l
  x : AsymptoticVector3
  depth : exp w.l ≤ ‖x 1‖
  rounding : ‖x - (w.z + r • X)‖ ≤ exp (-A.q - 100 * A.β)
  cmp : P.Comparator true x

lemma aim (P : Pass D w ε) (hX : ‖X‖ ≤ 1 ∧ X 1 = 1) (i : Fin 4) :
    Nonempty (Aim P X i) := by
  let r := cpowN w.l / node i
  have hn : 0 < node i := by unfold node; positivity
  have hr : 0 < r := div_pos (cpowN_pos _) hn
  have hr' : ‖r‖ = exp w.l := by unfold r; trop [show ‖node i‖ = 1 from nodes_norm i]
  let z := w.z + r • X
  have hz : ‖z - w.z‖ ≤ exp w.l := by
    rw [show z - w.z = r • X from add_sub_cancel_left ..]
    trop [hr', hX.1]
  have hz' : z 1 = r := by simp [z, w.center.2, hX.2]
  obtain ⟨x, hx, h⟩ := D.receiver.dense z (w.near_width hz)
    (by simpa [hz'] using hr) (by rw [hz']; trop [hr', A.budget, w.scale])
    (by rw [hz']; trop [hr', A.budget, w.scale])
  have hd : exp w.l ≤ ‖x 1‖ := by
    have he := norm_le_pi_norm (x - z) 1
    rw [Pi.sub_apply, hz'] at he
    trop [hr', he, h, A.budget, w.scale]
  have hx' : ‖x - w.z‖ ≤ exp w.l := by
    rw [← sub_add_sub_cancel _ z]
    trop [h, hz, A.budget, w.scale]
  obtain ⟨c⟩ := P.compare hx hx' true (fun _ => hd)
  have ha : X ∈ A.angles := ⟨by trop [hX.1, A.budget], by simp [hX.2]⟩
  exact ⟨ha, r, hr, hr', mul_div_cancel₀ _ hn.ne', x, hd, h, c⟩

namespace Aim
variable (p : Aim P X i)

/-- Actual response, comparing against far rows.
Far contribution is tiny even after paying for worse depth scale
and cost of pivot comparison. -/
def response (y : AsymptoticVector3) : Ops →ₗ[𝓡] AsymptoticMatrix3 :=
  p.cmp.diff.comp (LinearMap.pi fun u =>
    p.r ^ 3 • ((m.response u y).comp (restore w)))

lemma response_apply (y z) :
    p.response y z = p.cmp.diff (fun u => p.r ^ 3 • m.response u y (restore w z)) := rfl

def datum (y) := p.r ^ 3 • p.cmp.diff (P.datum · y)

/-- On grid, data plus response almost cancel, by the fit. -/
lemma residue (hy : y ∈ w.test) (hy' : y ∈ D.S.sites) {z} (hz : restore w z = D.b y) :
    ‖p.datum y + p.response y z‖ ≤ exp A.q * ε := by
  rw [datum, response_apply, hz]
  change ‖_ + p.cmp.diff (p.r ^ 3 • (m.response · y (D.b y)))‖ ≤ _
  rw [map_smul, ← smul_add, ← map_add]
  change ‖p.r ^ 3 • p.cmp.diff (P.predict · y (D.b y))‖ ≤ _
  have h := p.cmp.cancellation (f := (P.predict · y (D.b y))) P.nonneg hy'
    (fun _ hx => P.residual hx hy hy')
  trop [p.radius, w.scale, A.budget, P.nonneg, h]

/-! ### Analytic estimates with room to shrink -/

section
variable {v : AsymptoticVector3} (hy : y ∈ w.patch) (hv : ‖v‖ ≤ exp (w.s + 2 * A.β))
include hy hv

lemma lane : Lane A p.x y v w.l w.l :=
  (D.probe_gap p.cmp.site hy (sub_le_self _ A.β_pos.le) p.depth).lane
    (by trop [hv, w.scale, A.budget])

lemma lane_far (k : P.basket true) : Lane A k y v (w.l - A.β) (-0.5 * A.q) :=
  (P.far_gap k hy (D.probe_gap (P.far k).1 hy le_rfl (k.prop.2.2.2 rfl))).lane
    (by trop [hv, w.scale, A.budget])

lemma disc_datum :
    BDisc (fun t : 𝓡 => p.datum (y + t • v)) (exp (3 * A.p)) :=
  ((p.cmp.disc (P.datum_disc p.cmp.need (p.lane hy hv)) (Real.exp_nonneg _)
    (fun k => P.datum_disc (P.far k) (lane_far hy hv k))).const_smul _).weaken
      (by trop [p.radius, w.scale, A.budget])

lemma disc_far (z) :
    BDisc (fun t : 𝓡 => p.cmp.L
        (fun k => p.r ^ 3 • m.response k (y + t • v) (restore w z)))
      (exp (-0.4 * A.q) * ‖z‖) := by
  have h (k : P.basket true) := disc_scaled D.controls p.radius (sub_le_self _ A.β_pos.le)
    (lane_far hy hv k) z
  exact (p.cmp.disc_far (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) h).weaken
    (by trop [A.budget, w.scale])

lemma disc_response {z} (hz : ‖z‖ ≤ 1) :
    BDisc (fun t : 𝓡 => p.response (y + t • v) z) (exp A.β) := by
  simp only [response_apply]
  exact ((disc_scaled D.controls p.radius le_rfl (p.lane hy hv) z).sub
    (p.disc_far hy hv z)).weaken (by trop [A.budget, hz])

end

/-! ### Perturbation

Even after low-rank comparison, actual and ideal probe
responses differ by at most `exp(-β)` times input norm.
-/

lemma ray (hy : y ∈ w.patch) :
    ∃ U, ‖U - X‖ ≤ exp (-3 * A.β) ∧ p.x - p.r • U = y := by
  refine ⟨X + p.r⁻¹ • ((p.x - (w.z + p.r • X)) - (y - w.z)), ?_, ?_⟩
  · rw [add_sub_cancel_left]
    change ‖y - w.z‖ ≤ _ at hy
    trop [p.rounding, hy, p.radius, w.scale, A.budget]
  · rw [smul_add, smul_inv_smul₀ p.pos.ne']
    abel

lemma near_error (hy : y ∈ w.patch) (z) :
    ‖p.r ^ 3 • m.response p.x y (restore w z) - ideal m w.z X i z‖ ≤ exp (-A.β) * ‖z‖ := by
  obtain ⟨U, hu, rfl⟩ := p.ray hy
  rw [Motion.response_apply, Finset.smul_sum, ideal, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => ?_
  -- Normalize: coefficients are powers of the node R / r.
  rw [show restore w z j = (-cpowN w.l) ^ j.val • z j from rfl,
    ← p.ratio, ← mul_neg, mul_pow, map_smul, mul_smul, smul_comm,
    ← smul_sub, norm_smul, norm_pow, show ‖node i‖ = 1 from nodes_norm i, one_pow, one_mul]
  have hs : exp w.l ≤ exp (-A.q - 3 * A.β) := by trop [A.budget, w.scale]
  exact (D.controls.stable_imprint (by omega)
    (w.near_domain (w.test_near w.z_test)) p.angle p.pos
    (le_trans p.cmp.near hs) (p.radius.trans_le hs) hu (z j)).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm z j) (Real.exp_nonneg _))

/-- Approximation on the entire analytic patch, not just grid sites. -/
lemma error (hy : y ∈ w.patch) (z) :
    ‖p.response y z - ideal m w.z X i z‖ ≤ exp (-A.β) * ‖z‖ := by
  rw [response_apply, p.cmp.diff_apply, sub_right_comm]
  have h := (p.disc_far hy (v := 0) (by simp [Real.exp_nonneg]) z).norm_zero_le
  simp only [zero_smul, add_zero] at h
  trop [p.near_error hy z, h, A.budget]

end Aim

end Probe

/-! ### The least-squares probe solve -/

/-- Output of the probe step: smoothed source coefficients. -/
public structure Pass.Smoothing (P : Pass D w ε) (B : AsymptoticVector3 → Ops) : Prop where
  canon (y : AsymptoticVector3) : (B y).Canon
  disc : w.Local B (exp (3 * A.p))
  close : ∀ y ∈ w.test, y ∈ D.S.sites → ‖B y - D.b y‖ ≤ exp A.q * ε

open Probe in
/-- Analytic smoothing of source coefficients on a good window,
with error control on the testing-box grid. -/
public theorem Pass.smoothing (P : Pass D w ε) : ∃ B, P.Smoothing B := by
  obtain ⟨ι, _, X, hs, ideal_bound⟩ :=
    stencil D.separates (w.near_domain (w.test_near w.z_test))
  let p (k : ι × Fin 4) : Aim P (X k.1) k.2 := (aim P (hs k.1) k.2).some
  let g : Gauge space (ι × Fin 4) := {
    response := fun y k => (p k).response y
    datum := fun y k => (p k).datum y
  }
  -- Coercive everywhere on the patch, hence analytic estimates in least squares.
  have detect : ∀ y ∈ w.patch, g.Detects y := by
    intro y hy z hz d hd h
    have hb : ‖z‖ ≤ max d (exp (-A.β) * ‖z‖) := by
      refine ideal_bound z hz _ (le_max_of_le_left hd) fun k i => ?_
      have hr : ‖(p (k, i)).response y z‖ ≤ d := h _
      trop [hr, (p (k, i)).error hy z]
    trop [A.budget, hd, hb]
  have disc : w.Local g.estimate (exp (3 * A.p)) := by
    refine g.disc (P := {v | ‖v‖ ≤ exp (w.s + 2 * A.β)}) (a := A.β)
      detect (by trop [A.budget]) (Real.exp_nonneg _)
      (fun _ hz k _ hy _ hv => (p k).disc_response hy hv hz)
      (fun k _ hy _ hv => (p k).disc_datum hy hv)
      (fun v hv => ?_)
    change ‖cpowN A.β • v‖ ≤ _
    change ‖v‖ ≤ _ at hv
    trop [hv]
  -- Actual coefficients on the grid have low residual, so are close to our estimate.
  refine ⟨fun y => restore w (g.estimate y),
    fun _ => dilate_mem g.estimate_mem _,
    fun _ hy _ hv => (disc hy hv).contract (restore w) (restore_norm w),
    fun y hy hy' => ?_⟩
  obtain ⟨z, hz, h⟩ := preimage w (D.fit.source y hy').1
  rw [← h, ← map_sub]
  exact (restore_norm ..).trans (g.close (detect _ (w.test_patch hy)) hz
    (mul_nonneg (Real.exp_nonneg _) P.nonneg) (fun k => (p k).residue hy hy' h))


namespace Aperture

/-- Common angular degree, independent of window. -/
def Degree (A : Aperture) (n : ℕ) : Prop :=
  ∀ f : 𝓡 → AsymptoticMatrix3, BDisc (fun t => f (cpowN A.β * t)) (exp (4 * A.p)) →
    TateApprox n (exp (-2 * A.p)) f

lemma has_degree (A : Aperture) : ∃ n, A.Degree n := by
  have : CompleteSpace AsymptoticMatrix3 := ModelVectorSpace.complete
  have hr : ‖(cpowN A.β)⁻¹‖ < 1 := by trop [A.budget]
  obtain ⟨n, hn⟩ := BDisc.uniform_approx (E := AsymptoticMatrix3) (A := exp (4 * A.p)) hr
    (Real.exp_pos (-2 * A.p))
  exact ⟨n, fun _ hf => by
    simpa only [mul_inv_cancel_left₀ (cpowN_pos _).ne'] using hn _ hf⟩

/-- Common angular degree for recovering through local windows. -/
public def degree (A : Aperture) : ℕ := (A.has_degree).choose

lemma ready_degree (A : Aperture) : A.Degree A.degree := (A.has_degree).choose_spec

end Aperture

namespace Pass.Smoothing

variable {P : Pass D w ε} {B : AsymptoticVector3 → Ops}
variable (hB : P.Smoothing B)
include hB

lemma disc_predict (hx : x ∈ P.needed) (hy : y ∈ w.patch) {v l g}
    (hv : v ∈ w.steps) (h : Lane A x y v l g) :
    BDisc (fun t : 𝓡 => P.predict x (y + t • v) (B (y + t • v))) (exp (3.5 * A.p)) :=
  ((P.datum_disc hx h).add (D.controls.disc_response h (hB.disc hy hv))).weaken
    (by trop [A.budget])

lemma predicts (hx : x ∈ P.needed) (hy : y ∈ w.band (-1)) (hg : y ∈ D.S.sites) :
    ‖P.predict x y (B y) - D.M x y‖ ≤ exp (21 * A.q) * ε := by
  have h : ‖P.predict x y (B y) - P.predict x y (D.b y)‖ ≤ exp (21 * A.q) * ε := by
    rw [predict, predict, add_sub_add_left_eq_sub, ← map_sub]
    apply (D.controls.response_le (D.band_gap hx.1 hy) _).trans
    trop [P.nonneg, hB.close y hy.1 hg]
  rw [← sub_add_sub_cancel _ (P.predict x y (D.b y))]
  trop [A.budget, P.nonneg, h, P.residual hx hy.1 hg]

variable (C : P.Comparator false x)

lemma cancellation (hy : y ∈ w.band (-1)) :
    ‖C.diff (P.predict · y (B y))‖ ≤ exp (100 * A.q) * ε := by
  have : CompleteSpace AsymptoticMatrix3 := ModelVectorSpace.complete
  refine w.band_bound D.source (f := fun z => C.diff (P.predict · z (B z)))
    (B := exp (4 * A.p)) ?_ ?_ hy
  · intro z hz v hv
    change ‖v‖ ≤ _ at hv
    have f u (hu : u ∈ P.needed) :=
      hB.disc_predict hu (w.test_patch hz.1)
        (show ‖v‖ ≤ exp (w.s + A.β) by trop [hv, A.budget])
        ((D.band_gap hu.1 hz).lane (by trop [hv, A.budget]))
    exact (C.disc (f x C.need) (Real.exp_nonneg _) (fun i => f _ (P.far i))).weaken
      (by trop [A.budget])
  · intro z hz hg
    exact (C.cancellation (mul_nonneg (Real.exp_nonneg _) P.nonneg) hg
      (fun _ hu => hB.predicts hu hz hg)).trans (by trop [P.nonneg, A.budget])

variable {r : 𝓡}

lemma far_blur (hr : w.Sample x r) :
    Blur A A.degree (fun X => C.L (fun i => P.predict i (x - r • X) (B (x - r • X))))
      (exp (-2 * A.p)) := by
  intro X hX τ
  refine τ.norm_apply_approx (A.ready_degree _ ?_)
  let v : AsymptoticVector3 := (-(r * cpowN A.β)) • asymptoticUnitVec 2
  have hv : ‖v‖ ≤ exp (w.s + A.β) := by unfold v; trop [hr.depth, norm_asymptoticUnitVec (2 : Fin 3)]
  have he (t : 𝓡) :
      x - r • (X + (cpowN A.β * t) • asymptoticUnitVec 2) = x - r • X + t • v := by
    unfold v
    rw [smul_add, ← sub_sub, sub_eq_add_neg, smul_smul, smul_smul,
      mul_neg, neg_smul, ← mul_assoc, mul_comm _ t]
  simp only [he]
  refine (C.disc_far (Real.exp_nonneg (3.5 * A.p)) ?_).weaken (by trop [A.budget])
  intro i
  have hy := hr.band X hX
  have hp := w.test_patch hy.1
  have h := P.far_gap i hp (D.band_gap (P.far i).1 hy)
  refine hB.disc_predict (P.far i) hp hv ⟨h, ?_, ?_⟩
  · trop [hv, A.budget, w.scale]
  · simp [v, asymptoticUnitVec, Real.exp_nonneg]

/-- The angular estimate needed for conormal descent. -/
public theorem blur (hx : x ∈ D.R.sites) (hx' : x ∈ w.test)
    (hr : w.Sample x r) :
    Blur A A.degree (fun X => m.total x (x - r • X) (P.q x) (B (x - r • X)))
      (exp (100 * A.q) * ε) := by
  obtain ⟨C⟩ := P.compare hx (w.test_near hx') false (by simp)
  refine ((hB.far_blur C hr).mono (by trop [A.budget, P.floor])).of_close ?_
  intro X hX
  have h (y) : m.total x y (P.q x) (B y) = P.predict x y (B y) := by
    rw [predict_eq, (P.valid C.need).zero C.near, Pi.zero_apply, add_zero]
  rw [h]
  exact hB.cancellation C (hr.band X hX)

end Pass.Smoothing
end StableCascade.MaterialKernel

end

end OAI.MathematicalPhysics.NavierStokes
