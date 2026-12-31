module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Deep.Commute
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev

/-!
# Multiplier current

Fixed `Scene`: multiplier, current and the Lyapunov pairing desired (`Form`),
followed by

* algebra;
* budget: initial error and source absorbed by subtracting a `sink`;
* divergence identity;
* spatial slopes: how to extract pointwise bounds from slice integrals
  (final step is in `Energy`).

The reduction `sum_prod` leaves the key bulk inequality to `Dissipation`,
where we also prove good boundary flux and construct the pairing.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Deep

set_option autoImplicit false

open scoped Dominance Est EvRW TensRing

open Gauge
open scoped Accelerate EstAuto

variable {ι : Type} {D : Deep ι}

variable [Fintype ι] {x : ℋ (X 4)}

/-! ## Current -/

abbrev Sq (ι : Type) := ι → ι → ℝ

def pair (P : Sq ι) (v w : ι → ℝ) : ℝ := ∑ i, ∑ j, P i j * v i * w j

/-- Pairing with two frame gradients. -/
def tensor {α : Type} [Fintype α] (h : Sq α) (P : Sq ι) (v : α → ι → ℝ) : ℝ :=
  ∑ a, ∑ b, h a b * pair P (v a) (v b)

def along (X : X 4) (v : Fin 4 → ι → ℝ) (i : ι) : ℝ := ∑ a, X a * v a i

/-- Wave part of frame current. -/
def stress (m : X 4) (h : Mat 4) (P : Sq ι) (v : Fin 4 → ι → ℝ) : X 4 :=
  fun a => 2 * (∑ b, h a b * pair P (along m v) (v b)) - m a * tensor h P v

def Symmetric (P : Sq ι) := ∀ i j, P i j = P j i

/-- Normalized derivative of coordinate coefficients. -/
def conn (D : Deep ι) [Cur] (x : X 4) (k a b : Fin 4) : ℝ :=
  D.s (x 0) k * pd k (D.second a b) x / (D.s (x 0) a * D.s (x 0) b)

def diverge {n : ℕ} (f : X n → X n) (x : X n) : ℝ := ∑ k, pd k (fun y => f y k) x

namespace Scene

variable (S : Scene D)

/-- Lyapunov pairing for use in the multiplier. -/
structure Form where
  P : ℋ (ℝ → Sq ι)
  P' : ℋ (ℝ → Sq ι)
  deriv {t : ℋ ℝ} : D.Time t →
    Ev (∀ i j, CAt 1 (fun r => P r i j) t ∧ HasDerivAt (fun r => P r i j) (P' t i j) t)
  bd {t : ℋ ℝ} : D.Time t → D.G.Dom (P t) 1
  bd' {t : ℋ ℝ} : D.Time t → D.G.Dom (P' t) 1
  sym {t : ℋ ℝ} : D.Time t → Ev (Symmetric (P t))
  sym' {t : ℋ ℝ} : D.Time t → Ev (Symmetric (P' t))
  low {t : ℋ ℝ} : D.Time t → Ev (∀ v, S.ε^2 * ‖v‖^2 ≤ pair (P t) v v)
  lyapunov {t : ℋ ℝ} : D.Time t →
    Ev (∀ v, ‖v‖^2/2 ≤ 2*D.N*D.b.κ * pair (P t) v v -
      pair (P' t) v v - 2 * pair (P t) v (matOp (D.M t) v))

section
variable [Cur]

/-- Current weight. -/
def density (x : X 4) : ℝ := D.d (x 0) ^ (-2*D.N) * Real.exp (-S.ε^2 * x 1)

/-- Subtract a time current with this size. -/
def sink (t₀ t : ℝ) : ℝ :=
  (D.w t₀ * D.d t₀ ^ (D.n-D.N))^2 / S.ε^60 * (D.d t / D.d t₀)

/-- Factor for comparing the final face current with mass. -/
def amp (t : ℝ) : ℝ :=
  Real.exp (-1) * D.d t ^ (-2*D.N) * S.ε^40

/-- Mass to all orders through k. -/
def mass (k : ℕ) (x : X 4) : ℝ :=
  ∑ I ∈ words k, dotProduct (S.U I x) (S.U I x)

/-- Multiplier vector in frame, also in coordinates. -/
def mult : X 4 := X.cons (S.ε^10) (X.cons 1 0)

@[simp] theorem mult_t : S.mult 0 = S.ε^10 := rfl
@[simp] theorem mult_z : S.mult 1 = 1 := rfl
@[simp] theorem mult_y (i) : S.mult (tr i) = 0 := by simp [mult, tr, X.cons]

/-- One summand of frame flux, without density. -/
def flux (P : Sq ι) (I : Word) (x : X 4) (a : Fin 4) : ℝ :=
  stress S.mult (D.h x) P (S.V I x) a +
  S.ε^30 * S.mult a * dotProduct (S.U I x) (S.U I x)

/-- Current summand in coordinate components. -/
def piece (P : ℝ → Sq ι) (I : Word) (x : X 4) (a : Fin 4) : ℝ :=
  D.s (x 0) a * (S.density x * S.flux (P (x 0)) I x a)

/-- Divergence of one piece, divided by density. -/
def production (P P' : Sq ι) (I : Word) (x : X 4) : ℝ :=
  2 * pair P (along S.mult (S.V I x)) (S.traceH I x) +
  stress S.mult (D.h x) P' (S.V I x) 0 +
  (∑ k, stress S.mult (D.conn x k) P (S.V I x) k) +
  (2 * D.τ I (x 0) - 2 * D.N * D.b.κ) * S.flux P I x 0 -
  S.ε^2 * S.flux P I x 1 +
  2 * S.ε^30 * dotProduct (S.U I x) (along S.mult (S.V I x))

/-- Coordinate current. -/
def current (P : ℝ → Sq ι) (x : X 4) (a : Fin 4) : ℝ :=
  ∑ I ∈ words S.J, S.piece P I x a

end
end Scene

/-! ## Some current algebra -/

theorem sq_norm_le_dot (u : ι → ℝ) : ‖u‖^2 ≤ dotProduct u u := by
  rw [← len_sq_dot]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_len _) _

theorem dot_nonneg (u : ι → ℝ) : 0 ≤ dotProduct u u := (sq_nonneg _).trans (sq_norm_le_dot _)

theorem Wave.conn_dom (hw : D.Wave) (hx : D.Region x) (ho : D.Ok) (k a b) :
    D.G.Dom (D.conn x k a b) 1 := by
  have b := (hw.second_sym hx ho a b).bound_one [k] le_top
  simp only [pds_cons, pds_nil] at b
  unfold conn
  dominance! only [b, ho.s_bd hx.time k]

theorem Wave.conn_small (hw : D.Wave) (hx : D.Region x) (ho : D.Ok)
    {k a b} (h : ¬ Active a b k) :
    D.G.Dom (D.conn x k a b) (D.rise (x 0)^2) := by
  have b := hw.second_small hx ho h []
  simp only [pds_cons, pds_nil] at b
  unfold conn
  dominance! only [b, ho.s_bd hx.time k]

theorem pair_symm {P : Sq ι} (h : Symmetric P) (u v) : pair P u v = pair P v u := by
  unfold pair
  tens_ring [h]

open Scene (across)

section Flat

variable (S : Scene D) [Cur]
variable (A : Mat 2) {P : Sq ι} (v : Fin 4 → ι → ℝ)

theorem along_eq :
    along S.mult v = v 1 + S.ε^10 • v 0 := by
  funext i
  simp [along, sum_slots, add_comm]

omit [Cur] in
theorem tensor_flat (h : Symmetric P) :
    tensor (flat A) P v = pair P (v 0) (v 1) - tensor A P (across v) := by
  unfold tensor across
  simp only [sum_slots, flat_tt, flat_tz, flat_ty, flat_zt, flat_zz, flat_zy,
    flat_yt, flat_yz, flat_yy, pair_symm h (v 1) (v 0)]
  tens_ring

theorem stress_t (h : Symmetric P) :
    stress S.mult (flat A) P v 0 =
      pair P (v 1) (v 1) + S.ε^10 * tensor A P (across v) := by
  rw [stress, tensor_flat _ _ h, along_eq]
  simp only [sum_slots, flat_tt, flat_tz, flat_ty, Scene.mult_t]
  simp only [pair, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  tens_ring

theorem stress_z (h : Symmetric P) :
    stress S.mult (flat A) P v 1 =
      S.ε^10 * pair P (v 0) (v 0) + tensor A P (across v) := by
  rw [stress, tensor_flat _ _ h, along_eq]
  simp only [sum_slots, flat_zt, flat_zz, flat_zy, Scene.mult_z]
  simp only [pair, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  tens_ring [h]

end Flat

section Estimates

variable {G : Gauge} {a b c d : ℋ ℝ} {P : ℋ (Sq ι)} {m : ℋ (X 4)}
variable {v : ℋ (Fin 4 → ι → ℝ)}

@[est]
theorem pair_dom {u w : ℋ (ι → ℝ)} (hp : G.Dom P a) (hu : G.Dom u b) (hw : G.Dom w c) :
    G.Dom (pair P u w) (a * b * c) := by
  unfold pair
  est

@[est]
theorem along_dom (hm : G.Dom m a) (hv : G.Dom v b) :
    G.Dom (along m v) (a * b) := by
  unfold along
  est

@[est]
theorem tensor_dom {α : Type} [Fintype α] {A : ℋ (Sq α)} {v : ℋ (α → ι → ℝ)}
    (ha : G.Dom A a) (hp : G.Dom P b) (hv : G.Dom v c) :
    G.Dom (tensor A P v) (a * b * c^2) := by
  unfold tensor
  est

@[est]
theorem stress_dom {A : ℋ (Mat 4)}
    (hm : G.Dom m a) (ha : G.Dom A b) (hp : G.Dom P c) (hv : G.Dom v d) :
    G.Dom (stress m A P v) (a * b * c * d^2) := by
  refine Dom.pi fun i => ?_
  simp only [stress]
  est

end Estimates

theorem tensor_diff {α : Type} [Fintype α] (A B : Sq α) (P : Sq ι) (v : α → ι → ℝ) :
    tensor A P v - tensor B P v = tensor (A - B) P v := by
  simp [tensor, sub_mul, Finset.sum_sub_distrib]

theorem stress_diff (m A B) (P : Sq ι) (v : Fin 4 → ι → ℝ) :
    stress m A P v - stress m B P v = stress m (A - B) P v := by
  funext i
  simp only [Pi.sub_apply, stress, ← tensor_diff]
  tens_ring

namespace Scene

variable (S : Scene D)

theorem mult_dom : D.G.Dom S.mult 1 := by
  refine Dom.pi ?_
  intro a
  cases a using slots <;>
    simp only [mult_t, mult_z, mult_y] <;> dominance only [S.gap]

end Scene

/-! ## Budget from initial to ending slice -/

theorem exp_line (a b t : ℝ) :
    CAt 1 (fun r => Real.exp (a * (r-b))) t ∧
    HasDerivAt (fun r => Real.exp (a * (r-b))) (Real.exp (a * (t-b)) * a) t :=
  ⟨by unfold CAt; fun_prop,
   by simpa using (((hasDerivAt_id' t).sub_const b).const_mul a).exp⟩

namespace Scene
variable (S : Scene D) {t : ℋ ℝ} {I : Word}

section
variable [Cur]

theorem density_pos (x : X 4) : 0 < S.density x :=
  mul_pos (Real.rpow_pos_of_pos (D.d_pos _) _) (Real.exp_pos _)

theorem mass_nonneg (k : ℕ) (x : X 4) : 0 ≤ S.mass k x :=
  Finset.sum_nonneg fun _ _ => dot_nonneg _

theorem sink_nonneg (t₀ t : ℝ) : 0 ≤ S.sink t₀ t :=
  mul_nonneg (by positivity) (div_pos (D.d_pos _) (D.d_pos _)).le

theorem sink_reg (t₀ t : ℝ) : CAt 1 (S.sink t₀) t := by
  unfold CAt sink d depth
  fun_prop

theorem sink_deriv (t₀ t : ℝ) :
    HasDerivAt (S.sink t₀) (D.b.κ * S.sink t₀ t) t := by
  have d' : HasDerivAt D.d (D.b.κ * D.d t) t := by
    rw [mul_comm]
    exact (exp_line ..).2
  unfold sink
  rw [mul_left_comm D.b.κ, ← mul_div_assoc D.b.κ]
  exact (d'.div_const _).const_mul _

end

variable {t₀ : ℋ ℝ}

theorem mass_U {k : ℕ} (h : I.length ≤ k) :
    Ev (‖S.U I x‖^2 ≤ S.mass k x) := by
  evt []
  exact (sq_norm_le_dot _).trans (Finset.single_le_sum
    (f := fun I => dotProduct (S.U I x) (S.U I x))
    (fun _ _ => dot_nonneg _) (mem_words.mpr h))

theorem amp_pos (t : ℋ ℝ) : Ev (0 < S.amp t) := by
  evt [S.ep, D.dp t] with he hd
  unfold amp
  positivity

theorem abs_z (hx : D.Region x) : Ev (|-S.ε^2 * x 1| ≤ 1) := by
  dominance only [S.gap, hx.z]

theorem amp_le (hx : D.Region x) : Ev (S.amp (x 0) ≤ S.density x * S.ε^40) := by
  evt [S.abs_z hx, D.dp (x 0)] with h hd
  unfold amp density
  rw [mul_comm (Real.exp _)]
  gcongr
  exact (abs_le.mp h).1

theorem density_dom (hx : D.Region x) :
    D.G.Dom (S.density x) (D.d (x 0) ^ (-2*D.N)) := by
  have h : Ev (Real.exp (-S.ε^2 * x 1) ≤ Real.exp 1) := by
    evt [S.abs_z hx] with h
    exact Real.exp_le_exp.mpr (abs_le.mp h).2
  unfold density
  dominance! only [h, D.dp (x 0)]

include S in
theorem past_size (h₀ : D.Time t₀) (le : Ev (t ≤ t₀)) :
    D.G.Dom (D.w t) (D.w t₀ * (D.d t₀ / D.d t)) :=
  (S.ok.past h₀ le).trans (by dominance only [D.d_split t₀ t, D.dp t])

theorem sink_rhs (h₀ : D.Time t₀) (hx : D.Region x) (le : Ev (x 0 ≤ t₀)) :
    Ev (S.density x * ((D.size D.n 0 (x 0))^2 / S.ε^40) ≤ D.b.κ * S.sink t₀ (x 0)) := by
  unfold size sink
  dominance! only [S.density_dom hx, S.past_size h₀ le, S.ok.d_mono le, D.dp (x 0), D.dp t₀,
    S.ok.n, S.ok.κ, S.gap, S.ep]

/-- Choose a sufficiently remote initial time for the weak estimate; the time
may depend on all parameters. Decay against depth is crucial here. -/
theorem initial (h₀ : D.Time t₀) :
    ∃ t : ℋ ℝ, Ev (t < t₀) ∧
      ∀ (x : ℋ (X 4)), D.Region x → Ev (x 0 = t) →
        D.G.Dom (S.density x * (D.size (D.N+5) 5 (x 0))^2)
          (S.ε * S.sink t₀ (x 0)) := by
  have ex : Ev (∃ t, t < t₀ ∧ D.d t ≤ D.d t₀ ^ D.n / D.R^5) := by
    evt [S.ok.Rp, D.dp t₀] with hr hd
    let a := D.d t₀ ^ D.n / D.R^5
    have ha : 0 < a := by unfold a; positivity
    let t := min (t₀-1) (D.c + Real.log a / D.b.κ)
    refine ⟨t, (min_le_left _ _).trans_lt (sub_one_lt _), ?_⟩
    change Real.exp _ ≤ a
    rw [← Real.le_log_iff_exp_le ha, ← le_div_iff₀' S.ok.κ]
    exact sub_le_iff_le_add'.mpr (min_le_right ..)
  obtain ⟨t, ht⟩ := Ev.exists_iff.mp ex
  refine ⟨t, ht.mono fun h => h.1, fun x hx h => ?_⟩
  have h' : Ev (x 0 < t₀ ∧ D.d (x 0) ≤ D.d t₀ ^ D.n / D.R^5) := by evrw [h]; exact ht
  unfold size sink
  dominance! only [S.density_dom hx, S.past_size h₀ (h'.mono fun h => h.1.le),
    h'.mono (fun h => h.2), D.dp (x 0), D.dp t₀, S.ok.N, S.ok.dt h₀, S.ok.dt hx.time,
    S.ok.R, S.gap, S.ep]

/-- What suffices after extraction at a slice. -/
theorem from_mass
    (h : D.G.Dom (S.mass I.length x)
      ((D.R / S.ε^400)^3 * (S.sink (x 0) (x 0) / S.amp (x 0)))) :
    D.G.Dom (pds I D.u x)
      (D.size D.n 4 (x 0) * D.bill I (x 0) / S.ε^(2000*(I.length+1))) := by
  let b : ℋ ℝ := D.size D.n 4 (x 0) / S.ε^1000
  have mh : D.G.Dom (S.mass I.length x) (b^2) := by
    refine h.trans ?_
    unfold b size sink amp
    dominance only [D.dp (x 0), S.ep, S.gap, S.ok.R]
  have u := S.mass_U (x := x) (I := I) le_rfl
  unfold U at u
  unfold b at mh
  dominance! only [u, mh, (S.wt_bounds (x 0) I).1, S.ep, S.gap]

end Scene

/-! ## Derivatives along a frame direction -/

/- `FD` is for proving identities like the divergence computation:
bundle C¹ and a derivative so both propagate together.
`est_core` can synthesize the expanded derivative expression; if the goal already
specifies a simplified form, the weakening rule leaves the equality as a goal.
Compare `Moves` for differentiability or `PD` for germ-level derivative
equalities with unscaled directions. -/

variable {n : ℕ}

/-- First derivative along r times axis k. -/
@[estimate f -d]
structure FD (x : X n) (k : Fin n) (r : ℝ) (f : X n → ℝ) (d : ℝ) : Prop where
  reg : CAt 1 f x
  eq : r * pd k f x = d

namespace FD
variable {y : X n} {k : Fin n} {r : ℝ} {f g : X n → ℝ} {a b : ℝ}

theorem congr (h : FD y k r f a) (e : a = b) : FD y k r f b := e ▸ h

theorem add (h : FD y k r f a) (h' : FD y k r g b) :
    FD y k r (fun z => f z + g z) (a + b) := by
  refine ⟨h.reg.add h'.reg, ?_⟩
  rw [pd_add _ (h.reg.diff le_rfl) (h'.reg.diff le_rfl), mul_add, h.eq, h'.eq]

theorem sub (h : FD y k r f a) (h' : FD y k r g b) :
    FD y k r (fun z => f z - g z) (a - b) := by
  refine ⟨h.reg.sub h'.reg, ?_⟩
  rw [pd_sub _ (h.reg.diff le_rfl) (h'.reg.diff le_rfl), mul_sub, h.eq, h'.eq]

theorem mul (h : FD y k r f a) (h' : FD y k r g b) :
    FD y k r (fun z => f z * g z) (a * g y + f y * b) := by
  refine ⟨h.reg.mul h'.reg, ?_⟩
  rw [pd_mul _ (h.reg.diff le_rfl) (h'.reg.diff le_rfl), ← h.eq, ← h'.eq]
  ring

theorem const (c : ℝ) : FD y k r (fun _ => c) 0 :=
  ⟨contDiffAt_const, by rw [pd_const, mul_zero]⟩

theorem cmul (c : ℝ) (h : FD y k r f a) : FD y k r (fun z => c * f z) (c * a) :=
  ((const c).mul h).congr (by simp)

theorem sum {α : Type} {s : Finset α} {f : α → X n → ℝ} {a : α → ℝ}
    (h : ∀ i ∈ s, FD y k r (f i) (a i)) :
    FD y k r (fun z => ∑ i ∈ s, f i z) (∑ i ∈ s, a i) := by
  rw [← Finset.sum_fn]
  exact sum_induction₂ _ add (const 0) h

attribute [est_weaken] congr
attribute [est] add sub mul sum
attribute [est 1010] const
attribute [est 1005] cmul

theorem slot (i : Fin n) {u : ℝ → ℝ} (hu : CAt 1 u (y i))
    (hd : HasDerivAt u a (y i)) :
    FD y k r (fun z => u (z i)) (r * (if k = i then 1 else 0) * a) := by
  let p : X n →L[ℝ] ℝ := Axes.coord i
  refine ⟨CAt.chain (f := p) hu p.contDiff.contDiffAt, ?_⟩
  change r * fderiv ℝ (u ∘ p) y (axis _ k) = _
  rw [(HasFDerivAt.comp y (show HasDerivAt u a (p y) from hd).hasFDerivAt
    p.hasFDerivAt).fderiv]
  simp [p, eq_comm]

private theorem square {u : X n → ι → ℝ} {u' : ι → ℝ}
    (hu : ∀ i, FD y k r (fun z => u z i) (u' i)) :
    FD y k r (fun z => dotProduct (u z) (u z)) (2 * dotProduct (u y) u') := by
  unfold dotProduct
  refine (sum fun i _ => (hu i).mul (hu i)).congr ?_
  tens_ring

end FD

section
variable (D) [Cur] (y : X 4) (k : Fin 4)
omit [Fintype ι]

theorem fd_clock {u : ℝ → ℝ} {d} (hu : CAt 1 u (y 0)) (hd : HasDerivAt u d (y 0)) :
    FD y k (D.s (y 0) k) (fun z => u (z 0)) (clock k * d) :=
  (FD.slot _ hu hd).congr (by by_cases h : k = 0 <;> simp [clock, h])

theorem fd_s (a) :
    FD y k (D.s (y 0) k) (fun z => D.s (z 0) a)
      (clock k * (D.s (y 0) a * D.bend a)) := by
  simp only [D.s_exp _ a]
  exact D.fd_clock _ _ (exp_line ..).1 (exp_line ..).2

private theorem fd_h (hh : CAt 1 D.h y) (a b) :
    FD y k (D.s (y 0) k) (fun z => D.h z a b)
      (D.conn y k a b - clock k * (D.bend a + D.bend b) * D.h y a b) := by
  have h : FD y k (D.s (y 0) k) (fun z => D.h z a b)
      (D.s (y 0) k * pd k (fun z => D.h z a b) y) :=
    ⟨(hh.clm (ContinuousLinearMap.proj a)).clm (ContinuousLinearMap.proj b), rfl⟩
  refine h.congr ?_
  unfold conn second
  rw [(((D.fd_s y k a).mul (D.fd_s y k b)).mul h).eq]
  have ha := (D.s_pos (y 0) a).ne'
  have hb := (D.s_pos (y 0) b).ne'
  field_simp
  ring

end

/-! ## Divergence -/

namespace Scene
variable (S : Scene D)
section
variable [Cur] (y : X 4) (k : Fin 4)

private theorem fd_density :
    FD y k (D.s (y 0) k) S.density
      (S.density y * (clock k * (-2 * D.N * D.b.κ) +
        (if k = 1 then 1 else 0) * (-S.ε^2))) := by
  have he (t) : D.d t ^ (-2*D.N) = Real.exp (-2 * D.N * D.b.κ * (t-D.c)) := by
    rw [mul_assoc, mul_comm (-2 * D.N), Real.exp_mul]
    rfl
  have hf := exp_line (-2 * D.N * D.b.κ) D.c (y 0)
  have hg := exp_line (-S.ε^2) 0 (y 1)
  simp only [sub_zero] at hg
  unfold density
  simp only [he]
  refine ((D.fd_clock y k hf.1 hf.2).mul (FD.slot 1 hg.1 hg.2)).congr ?_
  split
  · subst k; rw [s_z]; ring
  · ring

/-- For divergence with density, differentiate `F` in frame directions and add
log-density terms. -/
private theorem weighted_diverge (F : X 4 → X 4) {d : X 4} {p : ℝ}
    (hd : ∀ k, FD y k (D.s (y 0) k) (fun z => F z k) (d k))
    (hp : ∑ k, ((clock k * (-2 * D.N * D.b.κ) +
        (if k = 1 then 1 else 0) * (-S.ε^2)) * F y k + d k) = p) :
    let J z k := D.s (z 0) k * (S.density z * F z k)
    CAt 1 J y ∧ diverge J y = S.density y * p := by
  have h (k) := (D.fd_s y k k).mul ((S.fd_density y k).mul (hd k))
  refine ⟨contDiffAt_pi.mpr fun k => (h k).reg, ?_⟩
  rw [← hp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => mul_left_cancel₀ (D.s_pos (y 0) k).ne' ?_
  have z : clock k * (D.s (y 0) k * D.bend k) = 0 := by
    by_cases h : k = 0 <;> simp [clock, h]
  rw [(h k).eq, z]
  ring

private theorem fd_jet (I : Word) (h : CAt 1 (pds I D.u) y) (i : ι) :
    FD y k (D.s (y 0) k) (fun z => pds I D.u z i)
      (D.s (y 0) k * pds (k :: I) D.u y i) :=
  ⟨h.clm (ContinuousLinearMap.proj i), by rw [pd_apply k (h.diff le_rfl)]; rfl⟩

private theorem fd_letter (a) :
    FD y k (D.s (y 0) k) (fun z => S.letter (z 0) a)
      (clock k * (D.pitch (y 0) a * S.letter (y 0) a)) := by
  rw [pitch_letter]
  cases a using slots with
  | t => simp only [letter_t, bend_t, mul_zero]; exact .const _
  | z => simp only [letter_z, bend_z, mul_zero]; exact .const _
  | y i =>
    simp only [letter_y]
    refine (((D.fd_s y k (tr i)).add (.const _)).cmul _).congr ?_
    ring

private theorem fd_wt (I : Word) :
    FD y k (D.s (y 0) k) (fun z => S.wt I (z 0))
      (clock k * (D.τ I (y 0) * S.wt I (y 0))) := by
  induction I with
  | nil =>
    change FD _ _ _ (fun _ => 1) (clock k * (0 * 1))
    rw [zero_mul, mul_zero]
    exact .const _
  | cons a I ih =>
    simp only [wt_cons, τ_cons]
    exact ((S.fd_letter y k a).mul ih).congr (by ring)

variable (I : Word)

theorem fd_U (h : CAt 1 (pds I D.u) y) (i : ι) :
    FD y k (D.s (y 0) k) (fun z => S.U I z i)
      (S.V I y k i + clock k * D.τ I (y 0) * S.U I y i) := by
  refine ((S.fd_wt y k I).mul (fd_jet y k I h i)).congr ?_
  simp only [V, U, Pi.smul_apply, smul_eq_mul]
  ring

private theorem fd_V (h : CAt 2 (pds I D.u) y) (a) (i : ι) :
    FD y k (D.s (y 0) k) (fun z => S.V I z a i)
      (S.Hess I y k a i +
        clock k * (D.τ I (y 0) + D.bend a) * S.V I y a i) := by
  refine (((S.fd_wt y k I).mul (D.fd_s y k a)).mul
    (fd_jet y k (a :: I) (h.pd a (by decide)) i)).congr ?_
  simp only [V, Hess, Pi.smul_apply, smul_eq_mul]
  ring

private theorem identity {P : ℝ → Sq ι} {P' : Sq ι}
    (hu : CAt 2 (pds I D.u) y)
    (hh : CAt 1 D.h y) (hs : (D.h y).Symm)
    (hp : ∀ i j, CAt 1 (fun t => P t i j) (y 0) ∧ HasDerivAt (fun t => P t i j) (P' i j) (y 0))
    (hpw : ∀ i j, P (y 0) i j = P (y 0) j i) :
    CAt 1 (S.piece P I) y ∧
      diverge (S.piece P I) y = S.density y * S.production (P (y 0)) P' I y := by
  apply S.weighted_diverge y (fun z => S.flux (P (z 0)) I z)
  · -- Populate d by product rules with the frame-derivative identities.
    intro k
    have dP (i j) := D.fd_clock y k (hp i j).1 (hp i j).2
    unfold flux stress tensor pair along dotProduct
    est_core [D.fd_h y k hh, S.fd_V y k I hu, S.fd_U y k I (hu.lower (by decide))]
  · -- The remaining tensor identity (including cancellation of mixed partials).
    have swap (a b i) : S.Hess I y a b i = S.Hess I y b a i := by
      simp only [Hess, pds_cons, pd_comm a b hu, mul_right_comm]
    have mb (a) : S.mult a * D.bend a = 0 := by cases a using slots <;> simp
    unfold production flux stress tensor pair along dotProduct clock traceH
    tens_ring [hs, swap, hpw, D.bend_t, mb]

end

theorem ev_finset {α : Type} {s : Finset α} {p : ℋ (α → Prop)}
    (h : ∀ i ∈ s, Ev (p i)) : Ev (∀ i ∈ s, p i) :=
  (Filter.eventually_all_finset (p := fun i c => @p c i) s).mpr h

theorem divergence_identity (L : S.Form) (hx : D.Region x) :
    Ev (CAt 1 (S.current L.P) x ∧ diverge (S.current L.P) x =
      S.density x * (∑ I ∈ words S.J, S.production (L.P (x 0)) (L.P' (x 0)) I x)) := by
  have ids : Ev (∀ I ∈ words S.J, CAt 1 (S.piece L.P I) x ∧
      diverge (S.piece L.P I) x =
        S.density x * S.production (L.P (x 0)) (L.P' (x 0)) I x) := by
    refine ev_finset fun I _ => ?_
    evt [(S.field.uc hx).pds I (l := ⊤) le_top 2 le_top,
      (S.wave.h_sym hx S.ok).uc 1 le_top, h_symm S.wave hx, L.deriv hx.time, L.sym hx.time]
      with hu hh hs hp hpw
    exact S.identity x I hu hh hs hp hpw
  evt [ids]
  have h (k) (I : Word) (hi : I ∈ words S.J) : CAt 1 (fun y => S.piece L.P I y k) x :=
    contDiffAt_pi.mp (ids I hi).1 k
  refine ⟨contDiffAt_pi.mpr (fun k => ContDiffAt.sum (h k)), ?_⟩
  unfold diverge current
  rw [Finset.mul_sum, Finset.sum_congr rfl
    (fun k _ => pd_sum k (fun I hi => (h k I hi).diff le_rfl)), Finset.sum_comm]
  exact Finset.sum_congr rfl fun I hi => (ids I hi).2

theorem current_zero (hx : D.Region x) (hz : Ev (x 1 < -D.B)) (P : ℋ (ℝ → Sq ι)) :
    Ev (S.current P x = 0) := by
  have v : Ev (∀ I ∈ words S.J, S.U I x = 0 ∧ S.V I x = 0) := by
    refine ev_finset fun I _ => ?_
    have hj : Ev (∀ a : Fin 4, pds (a :: I) D.u x = 0) :=
      Ev.forall_finite.mpr fun _ => S.field.vanishes hx hz _
    evt [hj, S.field.vanishes hx hz I] with hj hi
    refine ⟨by simp [U, hi], ?_⟩
    funext a
    simp [V, hj]
  evt [v]
  funext a
  exact Finset.sum_eq_zero fun I hi => by
    simp [piece, flux, (v I hi).1, (v I hi).2, stress, tensor, pair, dotProduct]

theorem current_bd (L : S.Form) (hx : D.Region x) :
    D.G.Dom (S.current L.P x 0) (S.density x * D.size (D.N+5) 5 (x 0)^2) := by
  unfold current piece flux
  refine Dom.sum _ fun I h => ?_
  obtain ⟨hu, hv⟩ := S.weak_jet hx (mem_words.mp h)
  simp only [s_t, one_mul]
  refine Dom.mul .refl (Dom.add ?_ ?_)
  · exact ((stress_dom S.mult_dom (S.wave.h_sym hx S.ok).val
      (L.bd hx.time) hv).coord 0).trans (by dominance only)
  · simp only [mult_t]
    exact (Dom.refl.mul (Dom.dot hu hu)).trans (by dominance only [S.gap])

theorem current_reg (L : S.Form) (hx : D.Region x) :
    Ev (CAt 1 (S.current L.P) x) :=
  (S.divergence_identity L hx).mono (·.1)

theorem current_initial (L : S.Form) {t₀ : ℋ ℝ} (ht : D.Time t₀) :
    ∃ t : ℋ ℝ, Ev (t < t₀) ∧
      ∀ x : ℋ (X 4), D.Region x → Ev (x 0 = t) →
        Ev (S.current L.P x 0 ≤ S.sink t₀ (x 0)) := by
  obtain ⟨t, h, b⟩ := S.initial ht
  exact ⟨t, h, fun x hx e => by
    have hn : Ev (0 ≤ S.sink t₀ (x 0)) := .all (S.sink_nonneg ..)
    dominance only [S.current_bd L hx, b x hx e, S.gap, hn]⟩

/-- If divergence is controlled per piece, with charge dissipation,
total divergence is absorbed by sink. -/
theorem sum_prod (L : S.Form) {t₀ : ℋ ℝ} (ht : D.Time t₀)
    (hx : D.Region x) (le : Ev (x 0 ≤ t₀))
    (h : ∀ I : Word, I.length ≤ S.J →
      Ev (S.production (L.P (x 0)) (L.P' (x 0)) I x ≤ S.ε * S.bulk x ^ 2 - S.charge I x)) :
    Ev (diverge (S.current L.P) x ≤ D.b.κ * S.sink t₀ (x 0)) := by
  have b : Ev ((words S.J).card * S.ε ≤ 1) := by dominance only [S.gap]
  have hp : Ev (∀ I ∈ words S.J, S.production (L.P (x 0)) (L.P' (x 0)) I x ≤
      S.ε * S.bulk x ^ 2 - S.charge I x) :=
    ev_finset fun i hi => h i (mem_words.mp hi)
  evt [hp, S.divergence_identity L hx,
      b, S.sink_rhs ht hx le] with hp id b sink
  rw [id.2]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (S.density_pos _).le) sink
  refine (Finset.sum_le_sum hp).trans ?_
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
    sub_le_iff_le_add, ← S.bulk_sq x]
  exact mul_le_of_le_one_left (sq_nonneg _) b

/-! ## Mass spatial slopes -/

private def increase [Cur] (x : X 4) (k : Fin 4) (I : Word) : ℝ :=
  2 * dotProduct (S.U I x) (S.V I x k)

private theorem fd_mass (hx : D.Region x) (j : ℕ) (k : Fin 4) (hk : k ≠ 0) :
    Ev (FD x k (D.s (x 0) k) (S.mass j) (∑ I ∈ words j, S.increase x k I)) := by
  have diff : Ev (∀ I ∈ words j,
      FD x k (D.s (x 0) k) (fun y => dotProduct (S.U I y) (S.U I y)) (S.increase x k I)) := by
    refine ev_finset fun I _ => ?_
    evt [(S.field.uc hx).pds I (l := ⊤) le_top 1 le_top] with hu
    apply FD.square
    intro i
    simpa [clock, hk] using S.fd_U x k I hu i
  exact diff.mono fun h => FD.sum h

theorem mass_reg (hx : D.Region x) (j : ℕ) : Ev (CAt 1 (S.mass j) x) :=
  (S.fd_mass hx j 1 (by decide)).mono (·.reg)

theorem mass_slope (hx : D.Region x) (j : ℕ) (k : Fin 4) (hk : k ≠ 0) :
    D.G.Dom (D.s (x 0) k * pd k (S.mass j) x) (D.R / S.ε^300 * S.mass (j+1) x) := by
  evrw [(S.fd_mass hx j k hk).mono (·.eq)]
  refine Dom.sum _ fun I hi => ?_
  rw [mem_words] at hi
  have hu := S.mass_U (x := x) (I := I) (k := j+1) (by omega)
  have hv := S.mass_U (x := x) (I := k :: I) (k := j+1) (by simpa)
  simp only [U, wt_cons] at hv
  unfold increase
  est_core [show D.G.Dom (S.V I x k) ‖S.V I x k‖ from by dominance only]
  unfold V
  dominance! only [hu, hv, (S.letter_bounds (x 0) k).1, S.ok.cost_hi (t := x 0) k, S.ep]

end Scene

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Deep
