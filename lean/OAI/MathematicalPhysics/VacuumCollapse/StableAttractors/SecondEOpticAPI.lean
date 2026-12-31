module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEOptic
-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FlagBound
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SecondEPeriodCompact
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Action.FourthRaysActionAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Action.FourthRaysFlagAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymbolAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportPath
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportBounded
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc

-- end internal

/-!
# Long ray estimates and invariant splitting (V E1, G2)

See the public section below for theorems.

After removing the gain (including the secular log-scale
contribution), we have transport estimates on the graded pieces of
`gauge ⊂ Lorenz ⊂ all`. We first check these using Action forms.
The gauge subspace and non-Lorenz quotient decay rapidly forward.
On the middle (TT) quotient there is no exponential loss in either
direction.

Next we apply the abstract flag argument to obtain bounds on long rays,
and an invariant weak lift of TT on two-sided trapped rays.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

noncomputable section
open scoped Price
set_option autoImplicit false

-- begin internal

section
open Real Set ER ER.Raw Wave
open scoped Matrix Matrix.Norms.Elementwise
open Fourth (Shape)

/-! ## Converting exact transport laws to norm bounds

Estimate the graded transport for one step, using just pointwise
data at the ends and abstract Flag and Drops identities across
that step.

Each endpoint has a triple Q of Action forms (here, quadratic
forms on real amplitudes). Bounded conditioning gives uniform
equivalence to component energy (see `Place.valid`). Thus:
* On X and C, just one action, which drops (up to normalization).
* On symmetric tensors: three pieces of energy, one for each
  graded piece gauge / TT / non-Lorenz. Measure each quotient cost
  using the corresponding energy (`nearA`, `nearB`).
  Gauge and non-Lorenz transport intertwine X and C, respectively;
  to convert decay of Q there to decay of the corresponding energy
  here, pay a frequency ratio (squared). TT has conservation up to
  a scalar.
-/
section
variable {ι : Type} [Fintype ι]

lemma dot_bd (x y : ι → ℝ) :
    ‖x ⬝ᵥ y‖ ≤ Fintype.card ι * (‖x‖ * ‖y‖) :=
  (norm_sum_le_of_le _ (n := fun _ => ‖x‖ * ‖y‖) fun i _ =>
    (norm_mul_le ..).trans (mul_le_mul (norm_le_pi_norm x i) (norm_le_pi_norm y i)
      (norm_nonneg _) (norm_nonneg _))).trans (by simp)

lemma mv_bd (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    ‖M *ᵥ x‖ ≤ Fintype.card ι * (‖M‖ * ‖x‖) := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
    (dot_bd (M i) x).trans ?_
  have h : ‖M i‖ ≤ ‖M‖ := norm_le_pi_norm M i
  gcongr

lemma norm_sq_bd (x : ι → ℝ) : ‖x‖^2 ≤ x ⬝ᵥ x := by
  have h : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rw [← le_sqrt (norm_nonneg _) h, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [le_sqrt (norm_nonneg _) h, Real.norm_eq_abs, sq_abs, sq]
  exact Finset.single_le_sum (f := fun i => x i * x i)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
end

namespace Action

/-- Data at one end of a segment. -/
structure Place where
  g : Ten ℝ
  n : Norms
  ξ : X 4

namespace Place
variable (p : Place)

abbrev G := invTen p.g
abbrev η := timePartner p.G p.ξ
abbrev f := freq p.ξ
abbrev w := weight p.g p.ξ

def J := (symJ_linear p.g p.ξ).mk' _
def C := (symC_linear p.G p.ξ).mk' _
def A := LinearMap.range p.J
def B := LinearMap.ker p.C
abbrev Q (k : Shape) (b : Block) := q k b p.g p.n p.ξ

structure Valid (K : ℝ) : Prop where
  cone : Cone p.g p.ξ
  freq : 0 < p.f
  const : 0 < K
  upper (k b x) : p.Q k b x ≤ K * ‖x‖^2
  lower (k x) {R} : 0 ≤ R → (∀ b, p.Q k b x ≤ R) → ‖x‖^2 ≤ K * R

lemma valid (D : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ p : Place, Cone p.g p.ξ → 0 < p.f →
      Positive p.n → conditioning p.g p.n ≤ D → p.Valid K := by
  choose c hc bd using fun k => form_bounds k D
  obtain ⟨K, hK⟩ := Finite.exists_le fun k : Shape =>
    max (3 * c k) ((Fintype.card k.Idx : ℝ)^2 * c k)
  simp only [max_le_iff] at hK
  have kp := (mul_pos (by norm_num) (hc .red)).trans_le (hK .red).1
  refine ⟨K, kp, fun p hg hf hn hd => ⟨hg, hf, kp, ?_, ?_⟩⟩
  · intro k b x
    let n : ℝ := Fintype.card k.Idx
    calc
      _ ≤ n * (‖x‖ * ‖form k b p.g p.n p.ξ *ᵥ x‖) := (le_abs_self _).trans (dot_bd ..)
      _ ≤ n * (‖x‖ * (n * (c k * ‖x‖))) := by
        gcongr
        apply (mv_bd ..).trans
        gcongr
        exact (bd k hg hn hd).1 _
      _ = n^2 * c k * ‖x‖^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hK k).2 (sq_nonneg _)
  · intro k x R hR hx
    apply (norm_sq_bd x).trans (((bd k hg hn hd).2 x).trans _)
    calc
      _ ≤ c k * ∑ _b : Block, R := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (fun b _ => hx b)) (hc k).le
      _ = 3 * c k * R := by
        simp only [Block, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hK k).1 hR

abbrev Xr := readX p.G p.ξ p.η
abbrev T := projTT p.g p.G p.ξ p.η
abbrev L := liftC p.g p.G p.ξ p.η

lemma qx (b : Block) (x) : p.Q .x b x = p.w * quad p.n.1 x := q_eq ..
lemma qc (b : Block) (x) : p.Q .c b x = p.w * quad p.n.2 x := q_eq ..
lemma q0 (x) : p.Q .red 0 x = p.Q .x 0 (p.Xr x) * p.f^2 := by
  rw [p.qx, mul_assoc]
  exact q_eq ..

lemma q1 (x) : p.Q .red 1 x = p.w * deWitt p.G (p.T x) (p.T x) := q_eq ..

lemma q2 (x) : p.Q .red 2 x = p.Q .c 0 (p.C x) / p.f^2 := by
  rw [p.qc, mul_div_assoc]
  exact q_eq ..

lemma zero (k b) : p.Q k b 0 = 0 := by rw [Q, q, zero_dotProduct]

namespace Valid
variable {p} {K : ℝ} (h : p.Valid K)
include h

lemma weight : 0 ≤ p.w := div_nonneg (flux_pos h.cone).le h.freq.le
lemma inv : IsInv p.g p.G := invTen_isInv_temporal h.cone.temporal
lemma null : PairNull p.G p.ξ p.η := timePartner_pair h.cone.null h.cone.time_ne

lemma incl : p.A ≤ p.B := by
  rintro _ ⟨x, rfl⟩
  change symC p.G p.ξ (symJ _ _ _) = 0
  rw [symC_symJ h.inv, h.null.left, zero_smul]

variable {x : Ten ℝ}

omit h in
lemma T_lorenz (hx : x ∈ p.B) : p.T x = x - symJ p.g p.ξ (p.Xr x) := by
  change symC p.G p.ξ x = 0 at hx
  rw [T, projTT, hx, (liftC_linear ..).map_zero, sub_zero]

lemma tt (hx : x ∈ p.B) : p.Q .red 1 x = p.w * deWitt p.G x x := by
  rw [p.q1, T, deWitt_projTT h.inv h.null, projTT_idem h.inv h.null,
    show projTT _ _ _ _ x = _ from T_lorenz hx,
    (deWitt_linear p.G _).map_sub, deWitt_symJ h.inv,
    show symC _ _ _ = 0 from hx, zero_dotProduct, mul_zero, sub_zero]

lemma gauge0 (x) : p.Q .red 0 (p.J x) = p.Q .x 0 x * p.f^2 := by
  rw [p.q0, show p.Xr (p.J x) = x from readX_left h.inv h.null _]

omit h in
lemma block : ∀ b : Block, b = 0 ∨ b = 1 ∨ b = 2 := by decide

lemma gauge (hx : x ∈ p.A) (b : Block) : p.Q .red b x = 0 ∨ b = 0 := by
  have hc : p.C x = 0 := h.incl hx
  rcases block b with rfl | rfl | rfl
  · exact Or.inr rfl
  · left
    obtain ⟨v, rfl⟩ := hx
    rw [p.q1, show p.T (p.J v) = 0 from projTT_symJ h.inv h.null _,
      (deWitt_linear p.G _).map_zero, mul_zero]
  · left
    rw [p.q2, hc, p.zero, zero_div]

lemma nearA (hx : x ∈ p.B) :
    ∃ y ∈ p.A, ∀ b, p.Q .red b (x-y) = 0 ∨ p.Q .red b (x-y) = p.Q .red 1 x := by
  refine ⟨symJ p.g p.ξ (p.Xr x), ⟨_, rfl⟩, fun b => ?_⟩
  rw [← T_lorenz hx]
  rcases block b with rfl | rfl | rfl
  · left
    rw [p.q0, show p.Xr (p.T x) = 0 from readX_projTT h.inv h.null _, p.zero, zero_mul]
  · right
    rw [p.q1, p.q1, show p.T (p.T x) = _ from projTT_idem h.inv h.null _]
  · left
    rw [p.q2, show p.C (p.T x) = 0 from symC_projTT h.inv h.null _, p.zero, zero_div]

lemma nearB (x) :
    ∃ y ∈ p.B, ∀ b, p.Q .red b (x-y) = 0 ∨ p.Q .red b (x-y) = p.Q .red 2 x := by
  let z := p.L (p.C x)
  have hc : p.C z = p.C x := liftC_right h.inv h.null _
  refine ⟨x-z, ?_, fun b => ?_⟩
  · change p.C _ = 0
    rw [map_sub, hc, sub_self]
  rw [sub_sub_cancel]
  rcases block b with rfl | rfl | rfl
  · left
    rw [p.q0, show p.Xr z = 0 from readX_liftC h.inv h.null _, p.zero, zero_mul]
  · left
    rw [p.q1, show p.T z = 0 from projTT_liftC h.inv h.null _,
      (deWitt_linear p.G _).map_zero, mul_zero]
  · right
    rw [p.q2, p.q2, hc]

end Valid

/-- Bound the component norm of y at p' if each of its three
energies vanishes or is controlled by one energy for x at p. -/
lemma estimate {p p' : Place} {K r : ℝ} (hp : p.Valid K) (hp' : p'.Valid K) {k : Shape}
    {x y} (b : Block) (hr : 0 ≤ r)
    (h : ∀ i, p'.Q k i y = 0 ∨ p'.Q k i y ≤ r^2 * p.Q k b x) :
    ‖y‖ ≤ K * r * ‖x‖ := by
  have hK := hp.const
  apply le_of_sq_le_sq _ (by positivity)
  rw [show (K * r * ‖x‖)^2 = K * (r^2 * (K * ‖x‖^2)) by ring]
  refine hp'.lower k y (by positivity) fun i => ?_
  rcases h i with hz | hl
  · rw [hz]; positivity
  · exact hl.trans (mul_le_mul_of_nonneg_left (hp.upper ..) (sq_nonneg r))

abbrev MatE := Matrix IdS IdS ℝ

/-- Estimates for a step of duration t, after secular normalization. -/
structure Step (p p' : Place) (H t : ℝ) (E : MatE) (C X : M4) : Prop where
  incl : p.A ≤ p.B
  map_A : ∀ x ∈ p.A, E *ᵥ x ∈ p'.A
  map_B : ∀ x ∈ p.B, E *ᵥ x ∈ p'.B
  near_A : ∀ x ∈ p.B, ∃ y ∈ p'.A, ‖E *ᵥ x - y‖ ≤ H * ‖x‖
  fast_A : 0 ≤ t → ∀ x ∈ p.A, ‖E *ᵥ x‖ ≤ H * exp (-60*t) * ‖x‖
  near_B : 0 ≤ t → ∀ x, ∃ y ∈ p'.B, ‖E *ᵥ x - y‖ ≤ H * exp (-60*t) * ‖x‖
  x : 0 ≤ t → ∀ x, ‖X *ᵥ x‖ ≤ H * exp (-90*t) * ‖x‖
  c : 0 ≤ t → ∀ x, ‖C *ᵥ x‖ ≤ H * exp (-90*t) * ‖x‖

structure Falls (p p' : Place) (r : ℝ) (C X : M4) : Prop where
  c (x b) : p'.Q .c b (C *ᵥ x) ≤ r^2 * p.Q .c 0 x
  x (x b) : p'.Q .x b (X *ᵥ x) ≤ r^2 * p.Q .x 0 x

variable {p p' : Place} {E : MatE} {C X : M4} {r σ d K : ℝ} {M : Mat 4}

lemma falls (hw : 0 ≤ p'.w) (hn : p'.w * r^2 = σ^2 * p.w)
    (hd : Drops p.n p'.n (r*d) C X) : Falls p p' (σ*d) C X := by
  have aux {a b : ℝ} (h : b ≤ (r*d)^2 * a) :
      p'.w * b ≤ (σ*d)^2 * (p.w * a) := by
    refine (mul_le_mul_of_nonneg_left h hw).trans_eq ?_
    rw [mul_pow, ← mul_assoc, ← mul_assoc, hn]
    ring
  constructor
  · intro x b
    rw [qc, qc]
    exact aux (hd.le_c x)
  · intro x b
    rw [qx, qx]
    exact aux (hd.le_x x)

section
variable (hp : p.Valid K) (hp' : p'.Valid K)
  (flag : Flag p.g p'.g p.ξ p'.ξ M r E C X)
include hp hp' flag

lemma gauge_energy (hf : Falls p p' d C X) (x) (hx : x ∈ p.A) :
    p'.Q .red 0 (E *ᵥ x) ≤ (d * (p'.f/p.f))^2 * p.Q .red 0 x := by
  obtain ⟨v, rfl⟩ := hx
  rw [show E *ᵥ (p.J v) = p'.J (X *ᵥ v) from flag.intertwine_J _, hp'.gauge0, hp.gauge0]
  refine (mul_le_mul_of_nonneg_right (hf.x v _) (sq_nonneg _)).trans_eq ?_
  field_simp [hp.freq.ne']

lemma c_energy (hf : Falls p p' d C X) (x) :
    p'.Q .red 2 (E *ᵥ x) ≤ (d * (p.f/p'.f))^2 * p.Q .red 2 x := by
  rw [q2, q2, show p'.C (E *ᵥ x) = C *ᵥ p.C x from flag.intertwine_C _]
  refine (div_le_div_of_nonneg_right (hf.c _ _) (sq_nonneg _)).trans_eq ?_
  field_simp [hp.freq.ne', hp'.freq.ne']

/-- Core step estimate.

Here E,C,X are transports with the secular gain already removed.
In Flag, r² is the multiplier in the DeWitt identity; after switching
to Action form (weight w), this becomes σ², to be uniformly
bounded. For C and X we also have forward decay at rate 100. See
`step_true` below for realization. -/
lemma step {S F t : ℝ} (hn : p'.w * r^2 = σ^2 * p.w) (hs : 0 ≤ σ)
    (hu : σ ≤ exp S) (hf : 0 ≤ F)
    (fr : 0 ≤ t → p'.f/p.f ≤ exp (F+t) ∧ p.f/p'.f ≤ exp (F+t))
    (drops : 0 ≤ t → Drops p.n p'.n (r * exp (-100*t)) C X) :
    Step p p' (K * exp (S+F)) t E C X := by
  have ma : ∀ x ∈ p.A, E *ᵥ x ∈ p'.A := by
    rintro _ ⟨v, rfl⟩
    exact ⟨_, (flag.intertwine_J v).symm⟩
  have mb : ∀ x ∈ p.B, E *ᵥ x ∈ p'.B := by
    intro x hx
    change symC _ _ x = 0 at hx
    change symC _ _ _ = 0
    rw [flag.intertwine_C, hx, Matrix.mulVec_zero]
  have hk := hp.const.le
  have hp1 := hp.freq
  have hp2 := hp'.freq
  have hd := fun ht => falls hp'.weight hn (drops ht)

  -- Budget any extra frequency ratio f against loss of one in the rate.
  have fast (ht : 0 ≤ t) (k : Shape) {x y} (b : Block) {δ f : ℝ} (hδ : δ ≤ 99)
      (hf : f ≤ exp (F+t)) (hp0 : 0 ≤ f)
      (h : ∀ i, p'.Q k i y = 0 ∨ p'.Q k i y ≤
        (σ * exp (-100*t) * f)^2 * p.Q k b x) :
      ‖y‖ ≤ K * exp (S+F) * exp (-δ*t) * ‖x‖ := by
    refine (estimate hp hp' b (by positivity) h).trans ?_
    rw [mul_assoc K (exp _), ← exp_add]
    gcongr
    calc
      _ ≤ exp S * exp (-100*t) * exp (F+t) := by gcongr
      _ ≤ _ := by
        rw [← exp_add, ← exp_add, exp_le_exp]
        price only [hδ, ht]

  refine ⟨hp.incl, ma, mb, ?_, ?_, ?_, ?_, ?_⟩
  · -- B/A
    intro x hx
    have hx' := mb x hx
    have h : p'.Q .red 1 (E *ᵥ x) = σ^2 * p.Q .red 1 x := by
      rw [hp'.tt hx', hp.tt hx, flag.conserved hx hx, ← mul_assoc, hn, mul_assoc]
    obtain ⟨y, hy, e⟩ := hp'.nearA hx'
    refine ⟨y, hy, (estimate hp hp' (k := .red) 1 hs
      (fun b => (e b).imp_right fun h' => (h'.trans h).le)).trans ?_⟩
    gcongr
    exact hu.trans (exp_le_exp.mpr (le_add_of_nonneg_right hf))
  · -- A
    intro ht x hx
    refine fast ht .red 0 (by norm_num) (fr ht).1 (by positivity) fun b =>
      (hp'.gauge (ma x hx) b).imp_right ?_
    rintro rfl
    exact gauge_energy hp hp' flag (hd ht) x hx
  · -- ambient / B
    intro ht x
    obtain ⟨y, hy, e⟩ := hp'.nearB (E *ᵥ x)
    exact ⟨y, hy, fast ht .red 2 (by norm_num) (fr ht).2 (by positivity) fun b =>
      (e b).imp_right fun h => h.trans_le (c_energy hp hp' flag (hd ht) x)⟩
  · intro ht x
    refine fast ht .x 0 (by norm_num) (one_le_exp (by positivity)) zero_le_one ?_
    rw [mul_one]
    exact fun b => Or.inr ((hd ht).x x b)
  · intro ht x
    refine fast ht .c 0 (by norm_num) (one_le_exp (by positivity)) zero_le_one ?_
    rw [mul_one]
    exact fun b => Or.inr ((hd ht).c x b)

end
end Place
end Action

/-! ## Regular paths, periodic short bounds, and congruence

Write normalized transport as exp(c Δt) times order-1/2
weighted transport, i.e. weighted transport divided by gain (at
any j). Normalize this way consistently for all equations.
-/

open Ray (Phase event freq)
open Cyl

namespace Wave

variable {q : X 4 → WP} {e : Bool} {a b : ℝ} {z : Phase 3}
variable {ι : Type} [Fintype ι] {L : LinearEq ι}

structure Ready (q : X 4 → WP) : Prop where
  reg : COn 2 q (tube 1)
  good : ∀ x ∈ tube 1, (q x).Good

structure Able (L : LinearEq ι) : Prop where
  reg : COn 2 L (tube 1)
  good : ∀ x ∈ tube 1, (L.prin x).Good

lemma Able.ready (h : Able L) : Ready L.prin :=
  ⟨fun x hx => (h.reg x hx).fst, h.good⟩

/-- Regular path on a surviving (possibly backward) segment. -/
structure Arc (q : X 4 → WP) (e : Bool) (a b : ℝ) (z : Phase 3) : Prop
    extends RayPath q e a b z where
  stays : ∀ r ∈ uIcc a b, event r (traj q e a r z) ∈ tube 1

lemma Able.track (h : Able L) (hz : Arc L.prin e a b z) : Track L e a b z :=
  ⟨hz.toRayPath, fun _ hr => (h.reg _ (hz.stays _ hr)).lower (by decide)⟩

lemma event_tube {r : ℝ} : event r z ∈ tube 1 ↔ z.1 ∈ ball 1 := by
  change (X.cons r z.1).tail ∈ ball 1 ↔ _
  rw [X.tail_cons]

lemma Ready.of_flows (h : Ready q)
    (hf : Ode.Flows (fun r => Ray.hamil (ham q e r)) a b z)
    (hs : ∀ r ∈ uIcc a b, (traj q e a r z).1 ∈ ball 1) : Arc q e a b z := by
  have hs := fun r hr => (event_tube (r := r)).mpr (hs r hr)
  exact ⟨RayPath.of_flows hf (fun r hr => h.reg _ (hs r hr))
    (fun r hr => h.good _ (hs r hr)), hs⟩

lemma Ready.of_stays (h : Ready q) (hab : a ≤ b)
    (hs : RayStays q (ball 1) a b e z) : Arc q e a b z :=
  h.of_flows hs.2.1 (by rw [uIcc_of_le hab]; exact hs.2.2)

lemma Ready.of_trapped (h : Ready q) (hs : Trapped q e a z) (b) : Arc q e a b z :=
  h.of_flows (hs.2.1 _) (fun _ _ => hs.2.2 _)

lemma trapped_of_arc (h : ∀ b, Arc q e a b z) : Trapped q e a z :=
  ⟨(h a).start_ne, fun b => (h b).flows,
    fun b => event_tube.mp ((h b).stays b right_mem_uIcc)⟩

abbrev ratio (q : X 4 → WP) (e : Bool) (a b : ℝ) (z : Phase 3) :=
  freq (traj q e a b z) / freq z

namespace Arc

variable (h : Arc q e a b z)
include h

lemma rayStays (hab : a ≤ b) : RayStays q (ball 1) a b e z :=
  ⟨h.start_ne, h.flows, fun _ hr => event_tube.mp (h.stays _ (by rwa [uIcc_of_le hab]))⟩

lemma left : event a z ∈ tube 1 := by
  simpa only [traj_self] using h.stays a left_mem_uIcc

lemma right : event b (traj q e a b z) ∈ tube 1 := h.stays b right_mem_uIcc

lemma freq_l : 0 < freq z := len_pos.mpr h.start_ne
lemma freq_r : 0 < freq (traj q e a b z) := len_pos.mpr h.end_ne
lemma pos : 0 < ratio q e a b z := div_pos h.freq_r h.freq_l

lemma subarc {r} (hr : r ∈ uIcc a b) : Arc q e a r z :=
  ⟨h.toRayPath.mono hr, fun _ ht => h.stays _ (uIcc_subset_uIcc left_mem_uIcc hr ht)⟩

lemma gain_pos (c j) : 0 < gain c q e j a b z :=
  mul_pos (exp_pos _) (rpow_pos_of_pos h.pos _)

lemma gain_rev (c j) :
    gain c q e j b a (traj q e a b z) = (gain c q e j a b z)⁻¹ := by
  rw [gain, gain, h.traj_symm, ← inv_div (freq (traj ..)), inv_rpow h.pos.le,
    mul_inv, ← exp_neg]
  rw [← mul_neg, neg_sub]

end Arc

lemma arcs_change {I : Set ℝ} (hi : I.OrdConnected)
    (hz : ∀ r ∈ I, Arc q e a r z) {r t} (hr : r ∈ I) (ht : t ∈ I) :
    Arc q e r t (traj q e a r z) := by
  refine ⟨(hz r hr).toRayPath.change (hz t ht).toRayPath, fun u hu => ?_⟩
  have hz' := hz u (hi.uIcc_subset hr ht hu)
  rw [(hz r hr).traj_change hz'.toRayPath]
  exact hz'.right

variable [DecidableEq ι]

/-- Normalized transport. -/
def normalized (L : LinearEq ι) (c : ℝ) (e : Bool) (a b : ℝ) (z : Phase 3) :=
  exp (c*(b-a)) • weightedTransport L e (1/2) a b z

lemma Arc.weight (hz : Arc L.prin e a b z) (c j) :
    weightedTransport L e j a b z = gain c L.prin e j a b z • normalized L c e a b z := by
  unfold normalized weightedTransport gain
  rw [smul_smul, smul_smul]
  rw [mul_right_comm (exp _) _ (exp _), ← exp_add, neg_mul, neg_add_cancel, exp_zero, one_mul,
    ← rpow_add hz.pos, sub_add_cancel]

lemma normalized_id (hz : z.2 ≠ 0) (L : LinearEq ι) (c) :
    normalized L c e a a z = 1 := by simp [normalized, weight_self _ _ _ _ hz]

lemma Track.normalized_trans (hz : Track L e a b z) {r}
    (hw : Track L e b r (traj L.prin e a b z)) (c) :
    normalized L c e b r (traj L.prin e a b z) * normalized L c e a b z =
      normalized L c e a r z := by
  unfold normalized
  rw [smul_mul_assoc, mul_smul_comm, hz.weight_trans hw, smul_smul, ← exp_add]
  rw [← mul_add, sub_add_sub_cancel]

/-- Compact-duration bound (for starting the flag induction). -/
lemma Able.short (h : Able L) {P} (hp : Periodic L P) (hP : 0 < P) (c T : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ e a b z, Arc L.prin e a b z → a ≤ b → b-a ≤ T →
      ∀ x, ‖normalized L c e a b z *ᵥ x‖ ≤ K * ‖x‖ := by
  obtain ⟨D, hD, hbound⟩ := weight_bounded_periodic (ball_compact 1)
    h.reg h.good hP hp (1/2) T
  refine ⟨Fintype.card ι * (exp (|c| * T) * D), by positivity, ?_⟩
  intro e a b z hz hab ht x
  have hb := hbound (h.track hz) (fun _ hr => event_tube.mp (hz.stays _ hr))
    hab (sub_le_iff_le_add'.mp ht)
  refine (mv_bd _ _).trans ?_
  rw [normalized, norm_smul, Real.norm_of_nonneg (exp_pos _).le,
    mul_assoc (Fintype.card ι : ℝ)]
  have : 0 ≤ b-a := sub_nonneg.mpr hab
  gcongr
  exact le_abs_self _

lemma Ready.deriv {q'} {x} (h : Ready q) (h' : Ready q') (he : EqOn q q' (tube 1))
    (hx : x ∈ tube 1) : fderiv ℝ q x = fderiv ℝ q' x :=
  (tube_uniqueDiffOn zero_lt_one x hx).eq
    ((h.reg x hx).differentiableAt (by decide)).hasFDerivAt.hasFDerivWithinAt
    (((h'.reg x hx).differentiableAt (by decide)).hasFDerivAt.hasFDerivWithinAt.congr he (he hx))

-- Transfer estimates to an equation with the same effective
-- coefficients on the cylinder.

namespace LinearEq.OpticLike
variable {R : LinearEq ι} (he : L.OpticLike R) (h : Able R)
include he h

omit [DecidableEq ι] in
lemma able : Able L := ⟨he.reg, fun x hx => (he.prin hx).symm ▸ h.good x hx⟩

lemma congr (hz : Arc L.prin e a b z) :
    Arc R.prin e a b z ∧ traj L.prin e a b z = traj R.prin e a b z ∧
      ∀ j, weightedTransport L e j a b z = weightedTransport R e j a b z := by
  have hl := he.able h
  obtain ⟨hr, eq⟩ := (hl.track hz).congr (M := R) (fun _ ht => by
    have hx := hz.stays _ ht
    exact ⟨(h.reg _ hx).lower (by decide), h.ready.reg _ hx, (he.prin hx).symm,
      h.ready.deriv hl.ready he.prin.symm hx, (he.b _ hx).symm⟩)
  have end_ := eq b right_mem_uIcc
  exact ⟨⟨hr.toRayPath, fun r ht => by rw [(eq r ht).1]; exact hz.stays _ ht⟩,
    end_.1.symm, fun _ => (end_.2.2 _).symm⟩

lemma bound {c} (hb : GainBound R c) : GainBound L c := by
  obtain ⟨C, hc, bd⟩ := hb
  refine ⟨C, hc, fun e j a b z hab hs => ?_⟩
  obtain ⟨hz, ht, hw⟩ := he.congr h ((he.able h).ready.of_stays hab hs)
  rw [hw, gain, ht]
  exact bd e j a b z hab (hz.rayStays hab)

lemma trapped (hz : Trapped L.prin e a z) : Trapped R.prin e a z :=
  trapped_of_arc fun _ => (he.congr h ((he.able h).ready.of_trapped hz _)).1

end LinearEq.OpticLike

lemma LinearEq.OpticLike.split {L R : LinearEq IdS} {g P c C A}
    (he : L.OpticLike R) (h : Able R) (hs : Split R g e P c C A) : Split L g e P c C A := by
  refine ⟨hs.pos, hs.cont.mono (fun _ hz => he.trapped h hz), fun a z hz => ?_⟩
  have arcs := (he.able h).ready.of_trapped hz
  have s := hs.at_trap _ _ (he.trapped h hz)
  have eq := fun b => he.congr h (arcs b)
  refine ⟨s.idem, s.shift, s.dil, ?_, ?_, ?_, ?_⟩
  · rw [he.prin (arcs a).left]; exact s.tt
  · intro j b
    rw [(eq b).2.2, (eq b).2.1]
    exact s.transport j b
  · intro j b
    rw [(eq b).2.2, gain, (eq b).2.1]
    exact s.weak j b
  · intro j b
    rw [(eq b).2.2, gain, (eq b).2.1]
    exact s.fast j b

end Wave

/-! ## Verifying the estimates for each arc

We now have canonical, periodic equations and regular paths that match
metric rays. Action identities apply, giving all Step estimates with
constants uniform along the cylinder.
-/

namespace ER.Frozen.Optic

abbrev principal (g : TenF) := wp ∘ g

variable {s : Frozen} {g : TenF} {P c lo hi : ℝ}
  (h : s.Optic g P c lo hi) {x : X 4}
include h

lemma temporal (hx : x ∈ tube 1) : Temporal (unpack (g x)) :=
  (h.good x hx).eventually_temporal.self_of_nhds

lemma wp_good (x) (hx : x ∈ tube 1) : (wp (g x)).Good := ER.wp_good (h.temporal hx)

lemma field (hx : x ∈ tube 1) : CAt 4 g x := cAt_tensor_iff.mp (h.good x hx).smooth

lemma able_e : Able (s.eWave g) :=
  ⟨fun x hx => eWave_cAt (h.field hx) (h.temporal hx)
    (data_cAt ((h.a x hx).lower (by decide)) ((h.lam x hx).lower (by decide))
      ((h.f x hx).lower (by decide))), h.wp_good⟩

lemma able_x : Able (s.xWave g) :=
  ⟨fun x hx => xWave_cAt (h.field hx) (h.temporal hx)
    ((h.a x hx).lower (by decide)), h.wp_good⟩

lemma able_c : Able (s.cWave g) :=
  ⟨fun x hx => cWave_cAt ((h.field hx).lower (by decide)) (h.temporal hx)
    ((h.a x hx).lower (by decide)), h.wp_good⟩

lemma ready : Ready (principal g) := h.able_e.ready

section
omit h
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X 4 → E} (hp : Periodic f P)
include hp

lemma periodic_pd (i) : Periodic (pd i f) P := by
  intro x
  rw [pd, pd, ← fderiv_comp_add_right, funext hp]

lemma periodic_grad : Periodic (grad4 f) P := fun x => funext fun i => periodic_pd hp i x

lemma periodic_hes : Periodic (hes4 f) P :=
  fun x => funext fun i => funext fun j => periodic_pd (periodic_pd hp j) i x
end

lemma periodic_e : Periodic (s.eWave g) P := by
  intro x
  unfold eWave input data
  rw [h.periodic, periodic_grad h.periodic, periodic_hes h.periodic, h.periodic_a,
    periodic_grad h.periodic_a, h.periodic_lam, h.periodic_f]

variable {q : X 4 → WP} {e : Bool} {a b : ℝ} {z : Phase 3}

section
omit h

/-- Use the true-sign momentum, even on false-sign paths. -/
def ori : Bool → Phase 3 → Phase 3
  | true, z => z
  | false, z => (z.1, -z.2)

lemma ori_event : event a (ori e z) = event a z := by cases e <;> rfl

lemma ori_freq : Ray.freq (ori e z) = Ray.freq z := by
  cases e
  · exact len_neg _
  · rfl

lemma ori_traj (hz : Arc q e a b z) :
    traj q true a b (ori e z) = ori e (traj q e a b z) := by
  cases e
  · exact hz.traj_flip
  · rfl

lemma ori_arc (hz : Arc q e a b z) : Arc q true a b (ori e z) := by
  cases e
  · refine ⟨hz.flip, fun r hr => ?_⟩
    rw [ori_traj (hz.subarc hr), ori_event]
    exact hz.stays r hr
  · exact hz

lemma ori_normalized {ι : Type} [Fintype ι] [DecidableEq ι] {L : LinearEq ι}
    (hz : Track L e a b z) :
    normalized L c true a b (ori e z) = normalized L c e a b z := by
  cases e
  · exact congrArg (_ • ·) (hz.weight_flip _)
  · rfl

end

lemma segment (hp : EqOn q (principal g) (tube 1)) (hr : Ready q)
    (hz : Arc q true a b z) :
    Ray.Segment (tensor g) a b z (tube 1) ∧
    Ray.flow (tensor g) 0 a b z = traj q true a b z := by
  obtain ⟨hf, he⟩ := hz.to_ray (G := tensor g) (fun r hu => by
    have hx := hz.stays r hu
    have ht := h.good _ hx
    exact ⟨hr.reg _ hx, ⟨ht.smooth.lower (by decide), ht.eventually_temporal⟩,
      hp hx, hr.deriv h.ready hp hx⟩)
  exact ⟨⟨hf, fun _ hu => by rw [← he _ hu]; exact hz.stays _ hu⟩,
    (he _ right_mem_uIcc).symm⟩

lemma logs (hp : EqOn q (principal g) (tube 1)) (hr : Ready q) :
    ∃ l > lo, ∃ u < hi, ∃ B : ℝ, ∀ {e a b z}, a ≤ b → Arc q e a b z →
      l * (b-a) - B ≤ Real.log (ratio q e a b z) ∧
      Real.log (ratio q e a b z) ≤ u * (b-a) + B := by
  obtain ⟨l, hl, u, hu, B, hb⟩ := h.freq
  refine ⟨l, hl, u, hu, B, fun hab hz => ?_⟩
  obtain ⟨hs, he⟩ := h.segment hp hr (ori_arc hz)
  have hy := hb _ _ _ hab hs
  rw [Ray.factor, he, ori_traj hz, ori_freq, ori_freq] at hy
  exact hy

omit h in
/-- Both frequency ratios grow at worst like exp(duration). -/
def Crude (g : TenF) (F : ℝ) :=
  ∀ {e a b z}, Arc (principal g) e a b z → 0 ≤ b-a →
    ratio (principal g) e a b z ≤ exp (F + (b-a)) ∧
    (ratio (principal g) e a b z)⁻¹ ≤ exp (F + (b-a))

lemma ratio_bd : ∃ F, 0 ≤ F ∧ Crude g F := by
  obtain ⟨l, hl, u, hu, B, hb⟩ := h.logs (fun _ _ => rfl) h.ready
  refine ⟨|B|, abs_nonneg _, fun hz ht => ?_⟩
  have ha := hb (sub_nonneg.mp ht) hz
  have hi := mul_le_mul_of_nonneg_right (hu.le.trans h.high) ht
  have lo := mul_le_mul_of_nonneg_right (h.low.trans hl.le) ht
  rw [← exp_log hz.pos, ← exp_neg, exp_le_exp, exp_le_exp]
  constructor <;> price only [ha, hi, lo, le_abs_self B]

lemma periodic_bound {f : X 4 → ℝ} (hf : ContinuousOn f (tube 1))
    (hp : ∀ x ∈ tube 1, f (x + X.cons P 0) = f x) :
    ∃ B, ∀ x ∈ tube 1, |f x| ≤ B := by
  have hc := (PeriodCompact.tube h.period 1).image_of_mem hp hf
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn continuousOn_id
  exact ⟨C, fun x hx => hC _ ⟨x, hx, rfl⟩⟩

open Action (Place NormsF)

/-- Bundle the uniform constants for step estimates with their witnesses:
log scale l and its bounded deviation S from secular drift; damping
certificate n and cost K for endpoint comparisons; crude frequency
ratio cost F. -/
structure Controls (s : Frozen) (g : TenF) (c : ℝ) where
  l : X 4 → ℝ
  reg_l : COn 1 l (tube 1)
  grad : ∀ x ∈ tube 1, Raw.z (s.a x) = grad4 l x
  S : ℝ
  band : ∀ x ∈ tube 1, |l x - c * x 0| ≤ S
  n : NormsF
  reg_n : COn 1 n (tube 1)
  decay : ∀ x ∈ tube 1, Action.Decay s g n x (-100)
  K : ℝ
  kpos : 0 < K
  valid : ∀ x ∈ tube 1, ∀ ξ, Action.Cone (g x) ξ → 0 < Action.freq ξ →
    Place.Valid ⟨g x, n x, ξ⟩ K
  F : ℝ
  f_nn : 0 ≤ F
  ratio_bd : Crude g F

lemma controls : Nonempty (Controls s g c) := by
  obtain ⟨l, hl, pl, grad⟩ := h.log
  obtain ⟨n, hn, pn, damp⟩ := h.damp
  have dec := fun x hx => Action.decay_strict (damp x hx)
  obtain ⟨S, hS⟩ := h.periodic_bound (f := fun x => l x - c * x 0)
    (hl.continuousOn.sub (continuous_const.mul (continuous_apply 0)).continuousOn)
    (by intro x hx; rw [pl x hx, Pi.add_apply, X.cons_zero]; ring)
  have hc : ContinuousOn (fun x => Action.conditioning (g x) (n x)) (tube 1) := by
    intro x hx
    have hp := (dec x hx).pos
    have hn' := (hn x hx).continuousAt
    have tg := (h.temporal hx).temporalSize_cont.comp (f := tensor g)
      (h.good x hx).smooth.continuousAt
    have ni := (invTen_reg hp.1.det).continuousAt.comp (f := fun x => (n x).1) hn'.fst
    have nj := (invTen_reg hp.2.det).continuousAt.comp (f := fun x => (n x).2) hn'.snd
    exact (((tg.add hn'.norm).add ni.norm).add nj.norm).continuousWithinAt
  obtain ⟨D, hD⟩ := h.periodic_bound hc (by intro x _; rw [h.periodic, pn])
  obtain ⟨K, hK, v⟩ := Place.valid D
  obtain ⟨F, hF, bd⟩ := h.ratio_bd
  exact ⟨⟨l, hl, grad, S, hS, n, hn, dec, K, hK,
    fun x hx _ co fr => v _ co fr (dec x hx).pos ((le_abs_self _).trans (hD x hx)),
    F, hF, bd⟩⟩

namespace Controls
variable (k : Controls s g c)

section
omit h

def place (e : Bool) (a : ℝ) (z : Phase 3) : Place :=
  let y := ori e z
  ⟨g (event a y), k.n (event a y), Action.momentum g a y⟩

lemma freq_place (a) (z) : (k.place true a z).f = Ray.freq z := by
  change len ((Ray.cov _ _ _).tail) = len z.2
  rw [Ray.cov, X.tail_cons]; rfl

lemma weight_place (a) (z) : (k.place true a z).w =
    Action.rayFlux g a z / Ray.freq z := by
  rw [← k.freq_place a z]; rfl

lemma valid_place {a z} (hx : event a z ∈ tube 1)
    (hco : Action.Cone (g (event a z)) (Action.momentum g a z))
    (hf : 0 < Ray.freq z) : (k.place true a z).Valid k.K :=
  k.valid _ hx _ hco (hf.trans_eq (k.freq_place a z).symm)

def H := k.K * exp (2*k.S + k.F)

lemma hpos : 0 < k.H := mul_pos k.kpos (exp_pos _)

lemma gain_id {f₁ f₂ w₁ w₂ : ℝ}
    (h₁ : 0 < f₁) (h₂ : 0 < f₂) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (u v : ℝ) :
    w₂/f₂ * ((exp u * ((f₂/f₁) ^ (1/2 : ℝ))) * (exp v * √(w₁/w₂)))^2 =
      exp (u+v)^2 * (w₁/f₁) := by
  rw [← sqrt_eq_rpow, exp_add, mul_pow, mul_pow, mul_pow, sq_sqrt (by positivity),
    sq_sqrt (by positivity)]
  field_simp

lemma normalized_eq {ι : Type} [Fintype ι] [DecidableEq ι] (L : LinearEq ι) :
    normalized L c e a b z =
      (exp (c*(b-a)) * ((ratio L.prin e a b z) ^ (1/2 : ℝ))) • transport L e a b z := by
  rw [Wave.normalized, weightedTransport, smul_smul]

end

abbrev IsStep (e : Bool) (a b : ℝ) (z : Phase 3) :=
  Place.Step (k.place e a z) (k.place e b (traj (principal g) e a b z))
    k.H (b-a)
    (normalized (s.eWave g) c e a b z)
    (normalized (s.cWave g) c e a b z)
    (normalized (s.xWave g) c e a b z)

/-- Apply the action identities and decay, checking cancellation
of frequency/flux ratios per `gain_id` (there w₁,w₂ represent
flux). After normalization, only the bounded multiplier for
periodic fluctuations of log scale remains. -/
lemma step_true (hz : Arc (principal g) true a b z) : k.IsStep true a b z := by
  obtain ⟨seg, eq⟩ := h.segment (fun _ _ => rfl) h.ready hz
  let L := fun u => k.l (event u (Ray.flow (tensor g) 0 a u z))
  have law : Action.ScaleLaw s g L a b z := Action.scaleLaw_comp seg k.reg_l k.grad
  have reg := h.a.lower (show 0 ≤ (4 : ℕ∞) by decide)
  have flag := Action.flag seg reg law
  rw [eq] at flag
  let r := exp (c*(b-a)) * (ratio (principal g) true a b z ^ (1/2 : ℝ))
  let σ := exp (c*(b-a) + (L a - L b))
  have h₁ := k.valid_place hz.left flag.cone₁ hz.freq_l
  have h₂ := k.valid_place hz.right flag.cone₂ hz.freq_r
  unfold IsStep
  rw [normalized_eq, normalized_eq, normalized_eq]
  refine Place.step (σ := σ) h₁ h₂ (flag.scale r) ?_ (exp_pos _).le ?_ k.f_nn ?_ ?_
  · rw [k.weight_place, k.weight_place, Action.gain, eq]
    exact gain_id hz.freq_l hz.freq_r
      (Action.flux_pos flag.cone₁) (Action.flux_pos flag.cone₂) _ _
  · have eq0 := (h.segment (fun _ _ => rfl) h.ready (hz.subarc left_mem_uIcc)).2
    rw [traj_self] at eq0
    unfold σ L
    rw [eq0, eq, exp_le_exp]
    have band : ∀ t y, event t y ∈ tube 1 → |k.l (event t y) - c*t| ≤ k.S :=
      fun t y hx => by simpa [Ray.event] using k.band _ hx
    price only [abs_le.mp (band _ _ hz.left), abs_le.mp (band _ _ hz.right)]
  · rw [k.freq_place, k.freq_place]
    simpa only [ratio, inv_div] using k.ratio_bd hz
  · intro ht
    have hd := Action.drops seg reg law (sub_nonneg.mp ht) k.reg_n k.decay
    rw [eq] at hd
    rw [mul_assoc]
    exact hd.scale r

lemma step (hz : Arc (principal g) e a b z) : k.IsStep e a b z := by
  have hs := k.step_true h (ori_arc hz)
  rw [IsStep, ori_traj hz,
    ori_normalized (h.able_e.track hz), ori_normalized (h.able_c.track hz),
    ori_normalized (h.able_x.track hz)] at hs
  exact hs

end Controls

/-! ## Applying the flag argument on surviving segments -/

open FlagBound

section
omit h

structure Line (g : TenF) (I : Set ℝ) (e : Bool) (p : ℝ → Phase 3) : Prop where
  ord : I.OrdConnected
  arc : ∀ a ∈ I, ∀ b ∈ I, Arc (principal g) e a b (p a)
  traj : ∀ a ∈ I, ∀ b ∈ I, traj (principal g) e a b (p a) = p b

lemma line {I : Set ℝ} (hi : I.OrdConnected)
    (hz : ∀ b ∈ I, Arc (principal g) e a b z) :
    Line g I e (fun b => traj (principal g) e a b z) :=
  ⟨hi, fun _ hu _ hv => arcs_change hi hz hu hv,
    fun _ hu _ hv => (hz _ hu).traj_change (hz _ hv).toRayPath⟩

def U (s : Frozen) (g : TenF) (c : ℝ) (e : Bool) (p : ℝ → Phase 3) (a b : ℝ) :=
  Matrix.toLin' (Wave.normalized (s.eWave g) c e a b (p a))

def Uniform (k : Controls s g c) (K : ℝ) : Prop :=
  ∀ {I e p}, Line g I e p →
    FlagBound.Good I (U s g c e p)
      (fun a => (k.place e a (p a)).A) (fun a => (k.place e a (p a)).B) k.H K

end

/-- Flag hypotheses with fixed costs on any surviving line. -/
lemma uniform (k : Controls s g c) : ∃ K, 0 ≤ K ∧ Uniform k K := by
  obtain ⟨K, hK, short⟩ := h.able_e.short h.periodic_e h.period c (k.H+1)
  refine ⟨K, hK, ?_⟩
  intro I e p hp
  have step := fun a ha b hb => k.step h (hp.arc a ha b hb)
  simp +contextual only [Controls.IsStep, hp.traj] at step
  refine {
    ord := hp.ord
    id := ?_
    trans := ?_
    incl := fun a ha => (step a ha a ha).incl
    map_A := fun a ha b hb => (step a ha b hb).map_A
    map_B := fun a ha b hb => (step a ha b hb).map_B
    H_nn := k.hpos.le
    K_nn := hK
    fast_A := fun a ha b hb hab => (step a ha b hb).fast_A (sub_nonneg.mpr hab)
    near_A := fun a ha b hb => (step a ha b hb).near_A
    near_B := fun a ha b hb hab => (step a ha b hb).near_B (sub_nonneg.mpr hab)
    short := fun a ha b hb => short _ _ _ _ (hp.arc a ha b hb)
  }
  · intro a ha x
    rw [U, Matrix.toLin'_apply, normalized_id (hp.arc a ha a ha).start_ne, Matrix.one_mulVec]
  · intro a ha b hb d hd x
    have he : traj (s.eWave g).prin e a b (p a) = p b := hp.traj a ha b hb
    have trans := (h.able_e.track (hp.arc a ha b hb)).normalized_trans (r := d)
      (by rw [he]; exact h.able_e.track (hp.arc b hb d hd)) c
    rw [he] at trans
    simp only [U, Matrix.toLin'_apply, Matrix.mulVec_mulVec, trans]

section
omit h
variable {ι : Type} [Fintype ι]

lemma mat_bd {M : Matrix ι ι ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hb : ∀ x, ‖M *ᵥ x‖ ≤ r * ‖x‖) : ‖M‖ ≤ r := by
  classical
  refine (Matrix.norm_le_iff hr).mpr fun i j => (norm_le_pi_norm (M.col j) i).trans ?_
  simpa only [Matrix.mulVec_single_one, Pi.norm_single, norm_one, mul_one] using hb (Pi.single j 1)

lemma gain_of [DecidableEq ι] {L : LinearEq ι} (hl : Able L) {C : ℝ}
    (hc : 0 ≤ C) (r : ℝ) (bd : ∀ e a b z, a ≤ b → Arc L.prin e a b z →
      ∀ x, ‖Wave.normalized L c e a b z *ᵥ x‖ ≤ C * exp (-r*(b-a)) * ‖x‖) :
    GainBound L (c+r) := by
  refine ⟨C+1, by positivity, fun e j a b z hab hs => ?_⟩
  have hz := hl.ready.of_stays hab hs
  have hp := hz.gain_pos c j
  have hb := mat_bd (by positivity) (bd _ _ _ _ hab hz)
  rw [hz.weight c, norm_smul, Real.norm_of_nonneg hp.le]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hb hp.le
    _ = C * gain (c+r) L.prin e j a b z := by
      rw [gain, gain, neg_add, add_mul, exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (hz.gain_pos _ _).le

end

/-! ## Weak splitting

Along any bi-infinite trapped line we have the uniform dichotomy
of FlagBound. The projection at one point is read off just from the
outgoing and incoming transports W there. This gives the field and
its equivariances; continuity also follows, by compactness and
uniqueness.
-/

omit h in
lemma lifts_neg {g ξ M} (hl : LiftsTT g ξ M) : LiftsTT g (-ξ) M := by
  have mv' (g : Ten ℝ) (x) : mv g (-x) = -mv g x := by ext; simp [mv]
  have c (v) : symC (invTen g) (-ξ) v = 0 ↔ symC (invTen g) ξ v = 0 := by
    simp only [symC, mv', smul_neg, sub_eq_zero, neg_inj]
  have j (v) : symJ g (-ξ) v = symJ g ξ (-v) := by
    simp only [symJ, mv', symMul, Pi.neg_apply, neg_mul, mul_neg]
  refine ⟨fun v => (c _).mpr (hl.lorenz v), fun v => by rw [j, hl.kill], ?_⟩
  intro v hv
  obtain ⟨w, hw⟩ := hl.lift v ((c _).mp hv)
  exact ⟨-w, by rw [hw, j, neg_neg]⟩

lemma lifts_place (k : Controls s g c) (hx : event a z ∈ tube 1)
    {M} (hl : LiftsTT (k.place e a z).g (k.place e a z).ξ M) :
    LiftsTT (g (event a z)) (cov (principal g (event a z)) e z.2) M := by
  change LiftsTT (g (event a (ori ..))) (Ray.cov (unpack (g (event a (ori ..)))) 0 _) M at hl
  rw [ori_event, Ray.cov, ← (h.temporal hx).root_wpOf] at hl
  cases e
  · have hv := lifts_neg hl
    rw [← X.cons_neg, show (ori false z).2 = -z.2 from rfl,
      show true = !false from rfl, root_neg, neg_neg, neg_neg] at hv
    exact hv
  · exact hl

def W (s : Frozen) (g : TenF) (c : ℝ) (e : Bool) (a : ℝ) (z : Phase 3) (t : ℝ) :=
  Matrix.toLin' (Wave.normalized (s.eWave g) c e a (t+a) z)

def lift (s : Frozen) (g : TenF) (c : ℝ) (e : Bool) : WeakField :=
  fun a z => LinearMap.toMatrix' (proj (W s g c e a z))

lemma trapped_line (hz : Trapped (principal g) e a z) :
    ∃ p, Line g univ e p ∧ z = p a :=
  ⟨_, line ordConnected_univ (fun _ _ => h.ready.of_trapped hz _), (traj_self ..).symm⟩

lemma W_cont (hz : Trapped (principal g) e a z) (x : Ten ℝ) (t : ℝ) :
    ContinuousAt (fun p : (ℝ × Phase 3) × Ten ℝ => W s g c e p.1.1 p.1.2 t p.2) ((a, z), x) := by
  have tr := h.able_e.track (h.ready.of_trapped hz (t+a))
  have hc := (tr.weight_cAt (k := 1) tr.c2 tr.reg (1/2)).continuousAt
  simp only [W, Matrix.toLin'_apply, Wave.normalized, add_sub_cancel_right]
  have hc' := hc.comp (f := fun p : (ℝ × Phase 3) × Ten ℝ => (p.1.1, t+p.1.1, p.1.2))
    (x := ((a, z), x)) (continuousAt_fst.fst.prodMk
      ((continuousAt_const.add continuousAt_fst.fst).prodMk continuousAt_fst.snd))
  have hm := (continuousAt_const (y := exp (c*t))).smul hc'
  have hu := hm.prodMk continuousAt_snd
  exact ((continuous_fst.matrix_mulVec continuous_snd).continuousAt.comp hu :)

variable {k : Controls s g c} {K : ℝ} (hu : Uniform k K)
include hu

lemma lift_cont :
    ContinuousOn (Function.uncurry (lift s g c e)) {p | Trapped (principal g) e p.1 p.2} := by
  have hc := continuousOn_proj (w := Function.uncurry (W s g c e))
    (S := {p | Trapped (principal g) e p.1 p.2})
    (H := Good.slowCost k.H K) (K := Good.fastCost k.H K)
    (fun (a, z) hz => by
      obtain ⟨p, hp, rfl⟩ := h.trapped_line (a := a) (z := z) hz
      exact (hu hp).dichotomy a)
    (fun _ _ hx => (h.W_cont hx.1 _ _).continuousWithinAt)
  refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
  simp only [Function.uncurry, lift, LinearMap.toMatrix'_apply]
  exact continuousOn_pi.mp (hc _) i

omit hu in
lemma W_shift (hz : ∀ b, Arc (principal g) e a b z) :
    W s g c e (a+P) z = W s g c e a z := by
  funext t
  rw [W, W, ← add_assoc, normalized, normalized, add_sub_add_right_eq_sub,
    ((h.able_e.track (hz _)).period h.periodic_e).2.2]

omit hu in
lemma W_dilate (hz : ∀ b, Arc (principal g) e a b z) {r} (hr : 0 < r) :
    W s g c e a (Ray.dil r z) = W s g c e a z := by
  funext t
  unfold W Wave.normalized
  rw [(h.able_e.track (hz _)).weight_dil hr]

lemma lift_tt {p} (hp : Line g univ e p) (a : ℝ) :
    LiftsTT (g (event a (p a))) (cov (principal g (event a (p a))) e (p a).2)
      (lift s g c e a (p a)) := by
  apply h.lifts_place k (hp.arc a trivial a trivial).left
  constructor
  · intro v
    rw [lift, LinearMap.toMatrix'_mulVec]
    exact (hu hp).proj_B a v
  · intro v
    rw [lift, LinearMap.toMatrix'_mulVec]
    exact (hu hp).proj_kill (a := a) ⟨v, rfl⟩
  · intro v hv
    rw [lift, LinearMap.toMatrix'_mulVec]
    obtain ⟨x, hx⟩ := (hu hp).proj_lift (a := a) (x := v) hv
    exact ⟨x, hx.symm⟩

omit h in
lemma normalized_bounds {p} (hp : Line g univ e p) {C : ℝ} (hc : 0 < C)
    (hs : Good.slowCost k.H K ≤ C) (hf : Good.fastCost k.H K ≤ C)
    (a b : ℝ) :
    let T := Wave.normalized (s.eWave g) c e a b (p a)
    let M := lift s g c e a (p a)
    T*M = lift s g c e b (p b) * T ∧
      ‖T*M‖ ≤ C ∧
      (a ≤ b → ‖T*(1-M)‖ ≤ C*exp (-30*(b-a))) := by
  dsimp only [lift]
  have hd := (hu hp).dichotomy a
  refine ⟨?_, mat_bd hc.le ?_, fun hab => mat_bd (by positivity) ?_⟩
  · refine Matrix.ext_of_mulVec_single fun i => ?_
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
    exact ((hu hp).commute a b _).symm
  · intro x
    rw [← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec]
    have hb := hd.bound x (b-a)
    rw [run, sub_add_cancel] at hb
    exact hb.trans (by gcongr)
  · intro x
    rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      LinearMap.toMatrix'_mulVec]
    have hb := hd.decay x (b-a) (sub_nonneg.mpr hab)
    rw [run, sub_add_cancel] at hb
    exact hb.trans (by gcongr)

lemma lift_split {C : ℝ} (hc : 0 < C)
    (hs : Good.slowCost k.H K ≤ C) (hf : Good.fastCost k.H K ≤ C) :
    Split (s.eWave g) g e P c C (lift s g c e) := by
  refine ⟨hc, h.lift_cont hu, fun a z hz => ?_⟩
  obtain ⟨p, hp, rfl⟩ := h.trapped_line hz
  have harc : ∀ b, Arc (s.eWave g).prin e a b (p a) := h.ready.of_trapped hz
  have bd := normalized_bounds hu hp hc hs hf a
  refine ⟨?_, ?_, ?_, h.lift_tt hu hp a, ?_, ?_, ?_⟩
  · refine Matrix.ext_of_mulVec_single fun i => ?_
    rw [lift, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec,
      LinearMap.toMatrix'_mulVec]
    exact ((hu hp).dichotomy a).idem _
  · rw [lift, h.W_shift harc]; rfl
  · intro r hr
    rw [lift, h.W_dilate harc hr]; rfl
  · intro j b
    have he : traj (s.eWave g).prin e a b (p a) = p b := hp.traj a trivial b trivial
    rw [he, (harc b).weight c, smul_mul_assoc, mul_smul_comm, (bd b).1]
  · intro j b
    have hg := (harc b).gain_pos c j
    rw [(harc b).weight c, smul_mul_assoc, norm_smul, Real.norm_of_nonneg hg.le, mul_comm C]
    exact mul_le_mul_of_nonneg_left (bd b).2.1 hg.le
  · intro j b hab
    have hg := (harc b).gain_pos c j
    rw [(harc b).weight c, smul_mul_assoc, norm_smul, Real.norm_of_nonneg hg.le, mul_comm C,
      mul_assoc]
    exact mul_le_mul_of_nonneg_left ((bd b).2.2 hab) hg.le

end ER.Frozen.Optic
end

-- end internal

/-! ## Public API -/

public section

open Set Cyl ER Real
open scoped Matrix.Norms.Elementwise

namespace Wave

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : LinearEq ι} {j ρ ρ' : ℝ}

omit [DecidableEq ι] in
theorem LinearEq.OpticLike.refl (h : COn 2 L (tube 1)) : L.OpticLike L :=
  ⟨h, fun _ _ => rfl, fun _ _ => rfl⟩

theorem UpperRate.mono (h : UpperRate L j ρ) (hρ : ρ ≤ ρ') : UpperRate L j ρ' := by
  obtain ⟨_, hr, h⟩ := h
  exact ⟨_, hr.trans_le hρ, h⟩

open Filter in
theorem UpperRate.cylDecay {k : ℕ∞} {b : LinearBlock ι} {t u : ℝ}
    (h : UpperRate L j 0) (htu : t < u)
    (hl : COn k L (tube 1)) (hp : Cyl.Periodic L (u-t))
    (hb : EqOn b.eqn L (cyl (ball 1) t u)) :
    b.CylDecay k (ball 1) t u j := /-impl-/ by
  obtain ⟨r, hr, C, hc, bd⟩ := h
  refine ⟨L, hl, hp, hb, fun ε he => ?_⟩
  have ht := sub_pos.mpr htu
  have hx : Tendsto (fun n : ℕ => r*(n*(u-t))) atTop atBot :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const ht).const_mul_atTop_of_neg hr
  have hx' := (tendsto_exp_atBot.comp hx).const_mul C
  rw [mul_zero] at hx'
  filter_upwards [hx'.eventually (ge_mem_nhds he)] with n hn e z hz
  apply (bd e _ _ z (le_add_of_nonneg_right (by positivity)) hz).trans
  rw [add_sub_cancel_left]
  exact hn

end Wave

namespace ER.Frozen.Optic

open Wave

variable {s : Frozen} {g : TenF} {P c lo hi j : ℝ} (h : s.Optic g P c lo hi)
include h

section
variable {ι : Type} [Fintype ι] {L : LinearEq ι}

/-- Secular scalar gain, above and below (forward segments). -/
theorem gain_bounds (hp : ∀ x ∈ tube 1, L.prin x = wp (g x)) (hr : COn 2 L (tube 1))
    (hj : 1/2 < j) :
    ∃ u < (j - 1/2) * hi, ∃ l > (j - 1/2) * lo, ∃ C : ℝ, 0 < C ∧
    ∀ d e a b z, a ≤ b → RayStays L.prin (ball 1) a b e z →
      gain d L.prin e j a b z ≤ C * Real.exp ((u-d)*(b-a)) ∧
      Real.exp ((l-d)*(b-a)) ≤ C * gain d L.prin e j a b z := /-impl-/ by
  have hr' : Ready L.prin :=
    ⟨fun x hx => (hr x hx).fst, fun x hx => by rw [hp x hx]; exact h.wp_good x hx⟩
  obtain ⟨l, hl, u, hu, B, hb⟩ := h.logs (fun x => hp x) hr'
  have hpos := sub_pos.mpr hj
  refine ⟨_, mul_lt_mul_of_pos_left hu hpos, _, mul_lt_mul_of_pos_left hl hpos,
    exp ((j - 1/2)*B), exp_pos _, fun d e a b z hab hs => ?_⟩
  have hz := hr'.of_stays hab hs
  obtain ⟨h1, h2⟩ := hb hab hz
  rw [gain, rpow_def_of_pos hz.pos, ← exp_add, ← exp_add, ← exp_add, exp_le_exp, exp_le_exp]
  constructor
  · price only [mul_le_mul_of_nonneg_right h2 hpos.le]
  · price only [mul_le_mul_of_nonneg_right h1 hpos.le]

-- begin internal

private lemma rate_aux [DecidableEq ι] {r : ℝ}
    (hp : ∀ x ∈ tube 1, L.prin x = wp (g x)) (hr : COn 2 L (tube 1)) (hj : 1/2 < j)
    (hb : GainBound L r) : UpperRate L j ((j - 1/2) * hi - r) := by
  obtain ⟨u, hu, _, _, C, hc, bd⟩ := h.gain_bounds hp hr hj
  obtain ⟨D, hd, hb⟩ := hb
  refine ⟨u-r, by gcongr, D*C, mul_pos hd hc, fun e a b z hab hz => ?_⟩
  rw [mul_assoc]
  exact (hb e j a b z hab hz).trans
    (mul_le_mul_of_nonneg_left (bd r e a b z hab hz).1 hd.le)

-- end internal

end

open FlagBound -- internal

section
variable {L : LinearEq IdS}

theorem e_like : (s.eWave g).OpticLike (s.eWave g) := /-impl-/
  .refl h.able_e.reg

/-- Forward estimate for the full reduced system by the gain. -/
theorem e_bound (hL : L.OpticLike (s.eWave g)) :
    GainBound L c := /-impl-/ by
  obtain ⟨k⟩ := h.controls
  obtain ⟨K, hK, hun⟩ := h.uniform k
  apply hL.bound h.able_e
  rw [← add_zero c]
  refine gain_of h.able_e (cost_nonneg k.hpos.le hK) 0 (fun e a b z hab hz x => ?_)
  have hb := (hun (line ordConnected_uIcc (fun r hr => hz.subarc hr))).bound
    a left_mem_uIcc b right_mem_uIcc hab x
  rw [U, traj_self, Matrix.toLin'_apply] at hb
  simpa only [neg_zero, zero_mul, exp_zero, mul_one] using hb

theorem e_rate (hL : L.OpticLike (s.eWave g)) (hj : 1/2 < j) :
    UpperRate L j ((j - 1/2) * hi - c) := /-impl-/
  h.rate_aux (fun _ hx => hL.prin hx) hL.reg hj (h.e_bound hL)

/-- Continuous invariant splitting on the trapped set into fast and
weak parts (the latter lifting TT), with two-sided weighted bounds
on the weak part. -/
theorem split (hL : L.OpticLike (s.eWave g)) (e : Bool) :
    ∃ C A, Split L g e P c C A := /-impl-/ by
  obtain ⟨k⟩ := h.controls
  obtain ⟨K, _, hu⟩ := h.uniform k
  refine ⟨max 1 (max (Good.slowCost k.H K) (Good.fastCost k.H K)), _,
    hL.split h.able_e (h.lift_split hu ?_ ?_ ?_)⟩
  · exact zero_lt_one.trans_le (le_max_left _ _)
  · exact le_max_of_le_right (le_max_left _ _)
  · exact le_max_of_le_right (le_max_right _ _)

end

section
variable {L : LinearEq (Fin 4)}

theorem x_like : (s.xWave g).OpticLike (s.xWave g) := /-impl-/
  .refl h.able_x.reg

/-- Forward estimate for X, with extra exponential decay. -/
theorem x_bound (hL : L.OpticLike (s.xWave g)) :
    GainBound L (c + 90) := /-impl-/
  let ⟨k⟩ := h.controls
  hL.bound h.able_x (gain_of h.able_x k.hpos.le _ fun _ _ _ _ hab hz =>
    (k.step h hz).x (sub_nonneg.mpr hab))

theorem x_rate (hL : L.OpticLike (s.xWave g)) (hj : 1/2 < j) :
    UpperRate L j ((j - 1/2) * hi - c - 90) := /-impl-/ by
  rw [sub_sub]
  exact h.rate_aux (fun _ hx => hL.prin hx) hL.reg hj (h.x_bound hL)

theorem c_like : (s.cWave g).OpticLike (s.cWave g) := /-impl-/
  .refl h.able_c.reg

/-- Forward estimate for C, with extra exponential decay. -/
theorem c_bound (hL : L.OpticLike (s.cWave g)) :
    GainBound L (c + 90) := /-impl-/
  let ⟨k⟩ := h.controls
  hL.bound h.able_c (gain_of h.able_c k.hpos.le _ fun _ _ _ _ hab hz =>
    (k.step h hz).c (sub_nonneg.mpr hab))

theorem c_rate (hL : L.OpticLike (s.cWave g)) (hj : 1/2 < j) :
    UpperRate L j ((j - 1/2) * hi - c - 90) := /-impl-/ by
  rw [sub_sub]
  exact h.rate_aux (fun _ hx => hL.prin hx) hL.reg hj (h.c_bound hL)

end

end ER.Frozen.Optic

namespace ER.Frozen
open Wave

variable {s : Frozen} {g : TenF} {P κ : ℝ} {r : ℕ}
variable {L : LinearEq IdS} {L' : LinearEq (Fin 4)} {j : ℝ}

/-- Fast-part forward and weak-part backward rate estimates
(quantitative dichotomy in a subcritical redshift window). -/
theorem Optic.dichotomy {c lo hi : ℝ} (h : s.Optic g P c lo hi)
    (hL : L.OpticLike (s.eWave g))
    {e : Bool} {C} {A : WeakField} (hs : Split L g e P c C A)
    (hj : 1/2 < j) {rf rb : ℝ}
    (hf : (j - 1/2) * hi - c - 30 ≤ rf)
    (hb : c - (j - 1/2) * lo ≤ rb) :
    ∃ D : ℝ, 0 < D ∧ ∀ a b z, Trapped L.prin e a z →
      (a ≤ b → ‖weightedTransport L e j a b z * (1 - A a z)‖ ≤
        D * Real.exp (rf * (b-a))) ∧
      (b ≤ a → ‖weightedTransport L e j a b z * A a z‖ ≤
        D * Real.exp (rb * (a-b))) := /-impl-/ by
  obtain ⟨u, hu, l, hl, D, hd, bd⟩ :=
    h.gain_bounds (fun _ hx => hL.prin hx) hL.reg hj
  have hc := hs.pos
  refine ⟨C*D, mul_pos hc hd, fun a b z ht => ?_⟩
  have s := hs.at_trap _ _ ht
  have arcs := (hL.able h.able_e).ready.of_trapped ht
  have hz := arcs b
  constructor
  · intro hab
    refine (s.fast j b hab).trans ?_
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
      (bd c _ _ _ _ hab (hz.rayStays hab)).1 (exp_pos _).le).trans ?_) hc.le
    rw [mul_assoc, ← exp_add, ← add_mul]
    gcongr
    price only [hu, hf]
  · intro hba
    have hz' := arcs_change ordConnected_univ (fun r _ => arcs r)
      (mem_univ b) (mem_univ a)
    have bd' := (bd c _ _ _ _ hba (hz'.rayStays hba)).2
    rw [hz.gain_rev, ← div_eq_mul_inv, le_div_iff₀ (hz.gain_pos _ _),
      mul_comm, ← le_div_iff₀ (exp_pos _), div_eq_mul_inv, ← exp_neg, ← neg_mul] at bd'
    refine (s.weak j b).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (bd'.trans ?_) hc.le
    gcongr
    price only [hb, hl]

/-! ### Arithmetic: transport rates in the station windows -/

-- begin internal

/-- The crude window and two products used to bound the exponents. -/
private theorem costs (hp : 0 < κ) (hsm : κ < 0.001) (hw : |1 / κ - r| < 1/10) :
    1 - 0.1 * κ ≤ r * κ ∧ r * κ ≤ 1 + 0.1 * κ ∧
    r * κ ≤ 1.01 ∧ r * κ^2 ≤ 1.01 * κ := by
  price only [hp, hsm, hw]

-- end internal

namespace Red

variable (h : s.Red g P κ r)
include h

-- begin internal

private theorem neg : -κ + 0.02 * κ^2 ≤ 0 := by
  price only [h.pos, h.small]

-- end internal

/-- Above threshold, exponential decay. -/
theorem reduced (hL : L.OpticLike (s.eWave g)) (hj : r+1 ≤ j) :
    UpperRate L j (-0.30 * κ) := /-impl-/ by
  refine (h.toOptic.e_rate hL (by price only [hj])).mono ?_
  price only [costs h.pos h.small h.window, hj, h.pos, h.small, neg h]

/-- For comparison: bound on the low side of the threshold,
allowing growth. -/
theorem threshold (hL : L.OpticLike (s.eWave g)) :
    UpperRate L r (0.65 * κ) := /-impl-/ by
  have hcost := costs h.pos h.small h.window
  apply (h.toOptic.e_rate hL (by price only [hcost, h.pos, h.small])).mono
  price only [hcost, h.pos]

/-- Below threshold, on trapped rays fast components decay forward,
weak ones decay backward. -/
theorem dichotomy (hL : L.OpticLike (s.eWave g))
    {e : Bool} {C} {A : WeakField} (hs : Split L g e P (-1) C A)
    (hj : 1/2 < j) (hj' : j ≤ r) :
    ∃ D : ℝ, 0 < D ∧ ∀ a b z, Trapped L.prin e a z →
      (a ≤ b → ‖weightedTransport L e j a b z * (1 - A a z)‖ ≤
        D * Real.exp (-15 * (b-a))) ∧
      (b ≤ a → ‖weightedTransport L e j a b z * A a z‖ ≤
        D * Real.exp ((-0.30 * κ) * (a-b))) := /-impl-/ by
  refine h.toOptic.dichotomy hL hs hj ?_ ?_
  · price only [hj, neg h]
  · price only [costs h.pos h.small h.window, h.pos, hj']

-- begin internal

private theorem step (hj : 1/2 < j) :
    (j - 1/2) * (-κ + 0.02 * κ^2) - (-1) - 90 ≤ -50 := by
  price only [hj, neg h]

-- end internal

theorem gauge (hL : L'.OpticLike (s.xWave g)) (hj : 1/2 < j) :
    UpperRate L' j (-50) := /-impl-/
  (h.toOptic.x_rate hL hj).mono (step h hj)

theorem constraint (hL : L'.OpticLike (s.cWave g)) (hj : 1/2 < j) :
    UpperRate L' j (-50) := /-impl-/
  (h.toOptic.c_rate hL hj).mono (step h hj)

end Red

namespace Blue

variable (h : s.Blue g P κ r)
include h

-- begin internal

private theorem step (hj : j ≤ 2 * r) :
    (j - 1/2) * (0.02 * κ) - 1 ≤ -0.95 := by
  price only [costs h.pos h.small h.window, h.pos, hj]

-- end internal

/-- Exponential decay in a large window. -/
theorem reduced (hL : L.OpticLike (s.eWave g)) (hj : 1/2 < j) (hj' : j ≤ 2 * r) :
    UpperRate L j (-0.95) := /-impl-/
  (h.toOptic.e_rate hL hj).mono (step h hj')

theorem gauge (hL : L'.OpticLike (s.xWave g)) (hj : 1/2 < j) (hj' : j ≤ 2 * r) :
    UpperRate L' j (-50) := /-impl-/
  (h.toOptic.x_rate hL hj).mono (by price only [step h hj'])

theorem constraint (hL : L'.OpticLike (s.cWave g)) (hj : 1/2 < j) (hj' : j ≤ 2 * r) :
    UpperRate L' j (-50) := /-impl-/
  (h.toOptic.c_rate hL hj).mono (by price only [step h hj'])

end Blue
end ER.Frozen

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
