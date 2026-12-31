module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Observer.Statement
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.MaterialKernel.Definition
import OAI.MathematicalPhysics.NavierStokes.StableCascade.Observer.EndpointExpansionsThroughHeatOrder
import OAI.MathematicalPhysics.NavierStokes.StableCascade.MaterialKernel.KernelCalculus
import OAI.MathematicalPhysics.NavierStokes.StableCascade.MaterialKernel.Recovery
import OAI.MathematicalPhysics.NavierStokes.StableCascade.MaterialKernel.Dwell.Focus
import OAI.Analysis.AsymptoticField.Tropical.NormRules


open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.Observer

open Analysis.AsymptoticField MaterialKernel Filter Set Metric
open Real (exp)
open scoped Matrix Matrix.Norms.Elementwise Topology
open scoped FastNormed FastCol FastMatrix MaterialKernel.Fast

variable [Scale]

section Fit

variable {L N : ℝ} {a : Aperture} {m : Motion} {c d γ t : 𝓡} {x y : AsymptoticVector3}
  {r : Probes} {s : Probes}

def readLeft (m : Motion) (t : 𝓡) (x y : AsymptoticVector3) (A : Ops) :=
  A.actMat (fun z => m.K t z y) x

def readRight (m : Motion) (t : 𝓡) (x y : AsymptoticVector3) (A : Ops) :=
  (A.actMat (fun z => (m.K t x z)ᵀ) y)ᵀ

def kernelRead (m : Motion) (x y : AsymptoticVector3) (A B : Ops) (r : 𝓡 → Ops) (t : 𝓡) :=
  J m t x y + readLeft m t x y (A + r t) + readRight m t x y B

/-- Nominal emission minus the bare kernel. We control this
sharply by isolating source heat. -/
def delta (m : Motion) (y : AsymptoticVector3) (s : Probes) (t : 𝓡) (x : AsymptoticVector3) :=
  emit m s t x - m.K t x y

/-- Shifted emission. -/
def plus (m : Motion) (s : Probes) (d t : 𝓡) (x : AsymptoticVector3) :=
  dotEmit m s t x + d • emit m s t x

def Probes.shift (s : Probes) (d : 𝓡) := s.var + d • s.nom

lemma Interpolates.shift {tx} (hr : Interpolates a m γ tx x r) (hd : ‖d‖ ≤ vpow a 1.05) :
    Admissible a m γ tx (vpow a 1.05) x (r.shift d) := by
  refine Admissible.add ?_ (hr.nominal.smul ((mul_one _).trans_le hd))
  simpa only [one_smul] using hr.variation.smul (c := 1) (C := vpow a 1.05)
    (by trop [lin% a.p_pos])

lemma Interpolates.shift_op {tx} (hr : Interpolates a m γ tx x r) :
    anchor m x (r.shift d) = anchor m x r.var + Ops.mult d := by
  unfold anchor Probes.shift
  rw [Pi.add_apply, Pi.smul_apply, map_add, map_smul, hr.exact.ordinary]
  congr 1
  funext j n
  simp only [Pi.smul_apply, Ops.mult]
  split
  · rw [one_smul]
  · rw [smul_zero]

lemma Interpolates.shift_neg_op {tx} (hr : Interpolates a m γ tx x r) :
    anchor m x (r.shift (-d)) = anchor m x r.var - Ops.mult d := by
  rw [hr.shift_op, sub_eq_add_neg]
  congr 1
  funext j n
  simp only [Pi.neg_apply, Ops.mult]
  split
  · rw [neg_smul]
  · rw [neg_zero]

namespace Venue

variable (h : Venue a m γ)
include h

/-! Nominal emission `K + delta`. -/

lemma delta_le (hs : Interpolates a m γ True y s) (f : Far a x y) (ht : t ∈ m.I) :
    ‖delta m y s t x‖ ≤ vpow a (-1.99) := by
  refine by_rows fun i => ?_
  have e := hs.eval_source h f.tx ht ((h.test_K ht f).row i) (h.sol_K ht f i)
  exact e.trans (by trop [a.budget])

lemma test_delta (hs : Interpolates a m γ True y s) (f : Far a x y)
    (g : Regular a m x r s) (ht : t ∈ m.I) :
    BallJet x (wide a) (delta m y s t) (vpow a (-1.99)) := by
  obtain ⟨_, j⟩ := g.slow t ht
  exact (j.sub (h.test_K_left ht f)).interp
    (fun _ hz => h.delta_le hs (f.left hz) ht)

lemma delta_error (hs : Interpolates a m γ True y s) (f : Far a x y) (ht : t ∈ m.I) :
    ‖delta m y s t x - γ • warm m t x y‖ ≤ vpow a (-2.33) := by
  rw [delta, sub_sub]
  refine by_rows fun i => ?_
  have e := hs.expand_source h f.tx ht ((h.test_K ht f).row i) (h.sol_K ht f i)
  exact e.trans (by trop [a.budget])

lemma readRight_row (f : Far a x y) (ht : t ∈ m.I) (A : Ops) (i) :
    (readRight m t x y A).row i = action y (fun z => (m.K t x z).row i) A := by
  have j := ((h.test_K ht f).transpose.centerJet).reg
  exact without_expected_type action_col j A i

lemma readLeft_col (f : Far a x y) (ht : t ∈ m.I) (A : Ops) (i) :
    (readLeft m t x y A).col i = action x (fun z => (m.K t z y).col i) A :=
  action_col ((h.test_K_left ht f).centerJet).reg A i

lemma right_bound (f : Far a x y) (ht : t ∈ m.I) (A : Ops) :
    ‖J m t x y + readRight m t x y A‖ ≤ vpow a 0.01 * max 1 ‖A‖ := by
  have j := (h.test_J ht f).norm (center vpos)
  have e : ‖readRight m t x y A‖ ≤ vpow a 0.001 * ‖A‖ * exp (7 * a.q) := by
    refine by_rows fun i => ?_
    rw [h.readRight_row f ht]
    exact action_wide A ((h.test_K ht f).row i)
  trop [j, e, a.budget]

end Venue

lemma plus_row (m : Motion) (s : Probes) (d t x) (i) :
    (plus m s d t x).row i =
      s.nom t (fun z => (J m t x z).row i) +
      s.shift d t (fun z => (m.K t x z).row i) := by
  rw [plus, dotEmit, row_add, row_add, add_assoc]
  rfl

namespace Venue

/-! Shifted emission `plus`. -/

variable (h : Venue a m γ) (hs : Interpolates a m γ True y s) (hd : ‖d‖ ≤ vpow a 1.05)
  (hl : 1 ≤ L) (he : ‖anchor m y (s.shift d)‖ ≤ L)
include h hs hd hl he

-- In the shifted emission the source heat is itself suppressed by
-- a better bound on the shifted operator; no need to split it off here.
lemma plus_error (f : Far a x y) (ht : t ∈ m.I) :
    ‖plus m s d t x - (J m t x y + readRight m t x y (anchor m y (s.shift d)))‖ ≤
      vpow a (-1.25) * L := by
  refine by_rows fun i => ?_
  rw [row_sub, row_add, plus_row, h.readRight_row f ht, add_sub_add_comm]
  have j := hs.eval_source h f.tx ht ((h.test_J ht f).row i) (h.sol_J ht f i)
  have e := (hs.shift hd).reduced h f.tx ht ((h.test_K ht f).row i) (h.sol_K ht f i)
  trop [j, e, hl, he, a.budget]

lemma test_plus (f : Far a x y) (ht : t ∈ m.I) (g : Regular a m x r s) :
    BallJet x (wide a) (plus m s d t) (vpow a 0.01 * L) := by
  obtain ⟨_, j⟩ := g.slow t ht
  obtain ⟨_, k⟩ := g.dot_slow t ht
  refine (k.add (j.const_smul d)).interp fun z hz => ?_
  change ‖plus m s d t z‖ ≤ _
  trop [h.plus_error hs hd hl he (f.left hz) ht,
    h.right_bound (f.left hz) ht (anchor m y (s.shift d)),
    hl, he, lin% a.p_pos]

end Venue

/-- A single pair and shifts, with `L` the local gauge bound. -/
structure Patch (a : Aperture) (m : Motion) (γ : 𝓡) (x y : AsymptoticVector3)
    (r s : Probes) (c d : 𝓡) (B : Two) (L : ℝ) : Prop where
  venue : Venue a m γ
  far : Far a x y
  rx : Interpolates a m γ False x r
  tx : Interpolates a m γ True y s
  law : RateLaw a m γ False (vpow a 1.05) x (r.shift (-d)) B
  reg : Regular a m x r s
  hc : ‖c‖ ≤ vpow a 1.05
  hd : ‖d‖ ≤ vpow a 1.05
  unit : 1 ≤ L
  gauge_rx : ‖anchor m x (r.shift (-c))‖ ≤ L
  gauge_tx : ‖anchor m y (s.shift d)‖ ≤ L

lemma Interpolates.mass_shift (hr : Interpolates a m γ False x r) (c d : 𝓡) (z) :
    mass (anchor m x (r.shift (-d))) *ᵥ z =
      mass (anchor m x (r.shift (-c))) *ᵥ z + (c - d) • z := by
  rw [hr.shift_neg_op, hr.shift_neg_op]
  simp only [mass, Pi.sub_apply, Ops.mult, ite_eq_left, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, sub_smul]
  abel

/-- Split the signal using opposite shifts `-d, d`. -/
lemma signal_col (m : Motion) (y) (r : Probes) (s : Probes) (d t) (i) :
    (signal m r s t).col i =
      r.nom t (fun z => (plus m s d t z).col i) +
      r.shift (-d) t (fun z => (m.K t z y).col i) +
      r.shift (-d) t (fun z => (delta m y s t z).col i) := by
  let E z := (emit m s t z).col i
  let V z := (dotEmit m s t z).col i
  let K z := (m.K t z y).col i
  simp only [signal, plus, delta, col_add, col_smul, col_sub]
  suffices ∀ (F G H : Velocity), r.nom t G + r.var t F =
    r.nom t (G + d • F) + r.shift (-d) t H + r.shift (-d) t (F - H) from
      without_expected_type this E V K
  intro F G H
  rw [map_add, map_smul, add_assoc _ (r.shift (-d) t H), ← map_add (r.shift (-d) t), add_sub_cancel]
  rw [Probes.shift, Pi.add_apply, LinearMap.add_apply,
    Pi.smul_apply, LinearMap.smul_apply, neg_smul]
  abel

namespace Patch
variable {B : Two} (p : Patch a m γ x y r s c d B L) (ht : t ∈ m.I)
include p ht

lemma offset (A : 𝓡 → Ops) :
    kernelRead m x y (anchor m x r.var) (anchor m y s.var) A t =
    J m t x y + readRight m t x y (anchor m y (s.shift d)) +
      readLeft m t x y (anchor m x (r.shift (-d)) + A t) := by
  rw [p.tx.shift_op, p.rx.shift_neg_op, sub_add_eq_add_sub]
  have l (D : Ops) :
      readLeft m t x y (D - Ops.mult d) = readLeft m t x y D - d • m.K t x y := by
    apply Matrix.ext_col
    intro i
    rw [col_sub, col_smul, p.venue.readLeft_col p.far ht, p.venue.readLeft_col p.far ht,
      map_sub, action_mult]
  have r (D : Ops) :
      readRight m t x y (D + Ops.mult d) = readRight m t x y D + d • m.K t x y := by
    apply Matrix.ext_row
    intro i
    rw [row_add, row_smul, p.venue.readRight_row p.far ht, p.venue.readRight_row p.far ht,
      map_add, action_mult]
  rw [kernelRead, l, r]
  abel

/-!
Approximate the three terms in that split:

1. On the shifted emission we can just use evaluation at x,
   so get J plus the shifted source operator term.
2. On the kernel we retain the ordinary part and receiver heat of
   the shifted receiver.
3. On delta we can freeze at x and replace the shifted receiver by
   `(c-d)` times evaluation. Indeed the other part of its mass is
   bounded by L. The resulting smooth kernel correction accounts
   for source heat; it vanishes if we have c = d.
-/

lemma first (i) :
    ‖r.nom t (fun z => (plus m s d t z).col i) -
      (J m t x y + readRight m t x y (anchor m y (s.shift d))).col i‖ ≤
      vpow a (-1.25) * L := by
  have j := p.venue.test_plus p.tx p.hd p.unit p.gauge_tx p.far ht p.reg
  refine um_trans ((p.rx.eval_receiver p.venue p.far.rx ht (j.col i)).trans
    (by trop [p.unit, lin% a.p_pos])) ?_
  rw [← col_sub]
  exact (col_le ..).trans (p.venue.plus_error p.tx p.hd p.unit p.gauge_tx p.far ht)

lemma second (i) :
    ‖r.shift (-d) t (fun z => (m.K t z y).col i) -
      (readLeft m t x y (anchor m x (r.shift (-d)) + (duo x B).response m x t)).col i‖ ≤
      vpow a (-1.25) * L := by
  rw [p.venue.readLeft_col p.far ht]
  have e := p.law.expand_receiver p.venue p.far.rx ht
    ((p.venue.test_K_left ht p.far).col i) (p.venue.sol_K_left ht p.far i)
  exact e.trans (by trop [p.unit, a.budget])

lemma third (i) :
    ‖r.shift (-d) t (fun z => (delta m y s t z).col i) -
      (((c - d) * γ) • warm m t x y).col i‖ ≤ vpow a (-1.25) * L := by
  have test := (p.venue.test_delta p.tx p.far p.reg ht).col i
  have hn := test.centerJet.norm
  have he := (col_le _ i).trans (p.venue.delta_error p.tx p.far ht)
  apply um_trans ((p.law.mass_error p.venue p.far.rx ht test).trans
    (by trop [p.unit, lin% a.p_pos]))
  rw [p.rx.mass_shift c, mul_smul, col_smul, add_sub_assoc, ← smul_sub, ← col_sub]
  have hm := norm_mulVec_le (mass (anchor m x (r.shift (-c)))) (delta m y s t x |>.col i)
  trop [p.unit, hn, he, p.hc, p.hd, hm, (mass_le _).trans p.gauge_rx, lin% a.p_pos]

lemma instant :
    ‖signal m r s t -
      (kernelRead m x y (anchor m x r.var) (anchor m y s.var) ((duo x B).response m x) t +
        ((c - d) * γ) • warm m t x y)‖ ≤ vpow a (-1.25) * L := by
  refine by_cols fun i => ?_
  rw [col_sub, signal_col m y r s d, col_add, p.offset ht, col_add, add_sub_add_comm,
    add_sub_add_comm]
  trop [p.first ht i, p.second ht i, p.third ht i]

omit ht in
lemma integrated {M : AsymptoticMatrix3}
    (he : ‖M - intervalIntegral m.t₀ m.t₁ (signal m r s)‖ ≤ vpow a (-1.25)) :
    ‖M - m.reading x y (anchor m x r.var) (anchor m y s.var) ((duo x B).response m x)
      - smooth m γ c d x y‖ ≤ vpow a (-1.25) * L := by
  rw [sub_sub]
  refine um_trans (he.trans (by trop [p.unit])) ?_
  have h := p.venue
  have reg : RegularOn ((duo x B).response m x) m.I :=
    ((duo x B).regular_response h).mono (subset_univ _)
  have rci a b : HasCI m.t₀ m.t₁ (kernelRead m x y a b ((duo x B).response m x))
      (m.reading x y a b ((duo x B).response m x)) :=
    (h.reading_ci p.far.pairs _ _ reg).ni.hasCI
  exact h.integral_le h.left h.right
    ((p.reg.ni.mono (uIcc_subset_Icc h.left h.right)).hasCI.sub
      ((rci _ _).add (h.ci_smooth p.far)))
    fun _ h' => p.instant h'

end Patch

lemma Interpolates.anchor_bound {tx} (hr : Interpolates a m γ tx x r) :
    (anchor m x r.var).Canon ∧ ‖anchor m x r.var‖ ≤ exp (1.04 * a.p) := by
  obtain ⟨_, law⟩ := hr.variation
  exact ⟨ordinary_canon _ _, law.cost.bound.trans (by trop [lin% a.p_pos])⟩

variable {R S : Grid}

/-- Endpoint expansion implies aperture fit at the stated accuracy. -/
public theorem fit_signal {m : Motion} (hc : Controls a m)
    (hr : R.Valid a 1) (hs : S.Valid a (-1)) {γ : 𝓡}
    (hγ : ‖γ‖ ≤ vpow a (-1.999))
    {r : AsymptoticVector3 → Probes} {s : AsymptoticVector3 → Probes}
    (hR : ∀ x ∈ R.sites, Interpolates a m γ False x (r x))
    (hS : ∀ y ∈ S.sites, Interpolates a m γ True y (s y))
    {M : AsymptoticVector3 → AsymptoticVector3 → AsymptoticMatrix3}
    (h : ∀ x ∈ R.sites, ∀ y ∈ S.sites,
      Regular a m x (r x) (s y) ∧
      ‖M x y - intervalIntegral m.t₀ m.t₁ (signal m (r x) (s y))‖ ≤ vpow a (-1.25)) :
    ∃ f g, Fit a m R S M f g := by
  have v : Venue a m γ := ⟨hc, hγ⟩
  refine ⟨fun x => anchor m x (r x).var, fun y => anchor m y (s y).var, ?_, ?_, ?_⟩
  · exact fun x hx => (hR x hx).anchor_bound
  · exact fun y hy => (hS y hy).anchor_bound
  intro x hx c d hc' hd
  have hrx := hR x hx
  obtain ⟨B, law⟩ := hrx.shift ((norm_neg _).trans_le hd)
  have q := law.heat_ok v (hr.subset hx) le_rfl
  refine ⟨_, _, smooth m γ c d x, q, v.smooth_ok hc' hd, ?_, ?_⟩
  · intro he
    funext y
    simp only [smooth, he, sub_self, zero_mul, zero_smul, Pi.zero_apply]
  · intro y hy
    have htx := hS y hy
    obtain ⟨g, he⟩ := h x hx y hy
    refine Patch.integrated ⟨v, far_sites hr hs hx hy, hrx, htx, law, g,
      hc', hd, le_max_left .., ?_, ?_⟩ he
    · rw [hrx.shift_neg_op]
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    · rw [htx.shift_op]
      exact le_trans (le_max_right _ _) (le_max_right _ _)

end Fit

/-! ## Rank preservation and conclusion -/

section

namespace Combinations
variable {a : Aperture} {I : ℕ → Type} {G : Grid}
variable (p : Combinations a I G)

def markers (k : p.Index) : ∀ i, G.Index i → I i :=
  (p.ni_marker k).choose

def coeffs (k : p.Index) (j : Fin 3) : ∀ i, G.Index i → ℝ :=
  (p.ni_coeff k j).choose

theorem represents_markers (k : p.Index) (r : ∀ i, G.Index i) :
    Represents (fun i => p.markers k i (r i)) (p.marker k (G.loc (Ultra.mk r))) :=
  (p.ni_marker k).choose_spec (mem_univ _) (Ultra.represents_mk r)

theorem represents_coeffs (k : p.Index) (j : Fin 3) (r : ∀ i, G.Index i) :
    Represents (fun i => p.coeffs k j i (r i)) (p.coeff k (G.loc (Ultra.mk r)) j) :=
  (p.ni_coeff k j).choose_spec (mem_univ _) (Ultra.represents_mk r)

def factor {K : ℕ → Type} (A : ∀ i, I i → K i → ℝ)
    (i) (r : G.Index i) (j : Fin 3) (l : K i) : ℝ :=
  ∑ k, A i (p.markers k i r) l * p.coeffs k j i r

end Combinations

omit [Scale] in
theorem factor_swap {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (a : I → ℝ) (b : J → ℝ) (A : I → K → ℝ) (B : J → K → ℝ) :
    ∑ k, (∑ i, A i k * a i) * (∑ j, B j k * b j) =
      ∑ i, ∑ j, (∑ k, A i k * B j k) * (a i * b j) := by
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp only [mul_mul_mul_comm (A i _) (a i)]

variable {a : Aperture} {C : SimultaneousObservation.Params} {R S : Grid}
variable (p : Combinations a C.Row R) (q : Combinations a C.ColIx S)

theorem lowRank_combine (hq : a.q = C.q) {M : C.Mat} (h : C.LowRank M) :
    LowRank a R S (combine a C p q M) := by
  obtain ⟨k, A, B, hk, hr⟩ := h
  refine ⟨k, p.factor A, q.factor B, hk.mono (fun i hi => hi.trans (scalePower_mono ?_ i)), ?_⟩
  · rw [hq]
    exact mul_le_mul_of_nonneg_right (by norm_num) C.q_pos.le
  intro r s u v
  unfold Combinations.factor
  simp_rw [fun i => factor_swap (fun l => p.coeffs l u i (r i)) (fun l => q.coeffs l v i (s i))
    (fun l => A i (p.markers l i (r i))) (fun l => B i (q.markers l i (s i)))]
  simp only [combine, Matrix.sum_apply]
  refine Represents.sum (fun k => Represents.sum (fun l => ?_) _) _
  exact ((hr.cget (p.represents_markers k r)).cget (q.represents_markers l s)).mul
    ((p.represents_coeffs k u r).mul (q.represents_coeffs l v s))

theorem combine_sub (M N : C.Mat) (x y : AsymptoticVector3) :
    combine a C p q (M - N) x y = combine a C p q M x y - combine a C p q N x y := by
  simp only [combine, SimultaneousObservation.Params.entry,
    cget_sub, sub_smul, Finset.sum_sub_distrib]

theorem norm_combine (M : C.Mat) {x y : AsymptoticVector3} (hx : x ∈ R.sites) (hy : y ∈ S.sites) :
    ‖combine a C p q M x y‖ ≤ vpow a 0.0006 * ‖M‖ := by
  have hb : 0 ≤ vpow a 0.0006 * ‖M‖ := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  unfold combine
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hb fun k _ =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hb fun l _ => ?_
  have h : ‖C.entry M (p.marker k x) (q.marker l y)‖ ≤ ‖M‖ :=
    (norm_cget_le _ _).trans (norm_cget_le _ _)
  trop [h, norm_vecMulVec_le (p.coeff k x) (q.coeff l y), p.bound k x hx, q.bound l y hy]

end

/-- Endpoint hypotheses ⇒ detection (rank defect of the reading matrix
forces the aperture signal to be null). -/
public theorem detect
    {a : Aperture} {m : Motion} {R S : Grid} {C : SimultaneousObservation.Params} {K V : C.Mat}
    (hp : a.p = C.p) (hq : a.q = C.q)
    (hc : Controls a m) (hi : Illuminates a m) (hr : R.Valid a 1) (hs : S.Valid a (-1))
    (he : ∀ α : C.Y, ‖α‖ ≤ vpow a 1.01 → Endpoints a m C R S (V - C.rowMul α K))
    (hrank : C.RawRank K V) : ∃ v h, NullSignal a m v h := by
  obtain ⟨α, M, hα, hM, hm⟩ := hrank
  rw [← hp] at hα hm
  obtain ⟨p, q, γ, r, s, hγ, hR, hS, hrs⟩ := he α hα
  have hl := lowRank_combine p q hq hM
  have hsep := Dwell.separates hi hc
  have hf : ∃ f g, Fit a m R S (combine a C p q M) f g := by
    refine fit_signal hc hr hs hγ hR hS fun x hx y hy => ?_
    obtain ⟨h, h'⟩ := hrs x hx y hy
    refine ⟨h, ?_⟩
    have hb := norm_combine p q (V - C.rowMul α K - M) hx hy
    rw [combine_sub] at hb
    rw [h', norm_sub_rev]
    trop [hb, hm, lin% a.p_pos]
  obtain ⟨_, _, hf⟩ := hf
  exact MaterialKernel.recover hc hsep hr hs hl hf

end StableCascade.Observer

end

end OAI.MathematicalPhysics.NavierStokes
