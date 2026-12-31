module

import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Principal.Proof
public import OAI.Analysis.AsymptoticField.Chain
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.CertifyingPrincipalInversion


open OAI.Analysis.AsymptoticField SeparatedParameters
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Vertical.Band

open PressureFeedback Analysis.AsymptoticField Set PolarPhase MovingDomain NonlinearStack Principal
open Wrapper
open Real (exp)
open scoped FastCol Matrix Matrix.Norms.Elementwise Principal.Fast

namespace Problem

variable [Scale] [par : Params] [Separated par]
  (r : Problem)

/-! ## Support and tubes -/

/-- Forbidden labels at carrier ξ, time t. -/
def off (ξ t : 𝓡) : Set AsymptoticVector3 :=
  (r.w.W \ r.w.core) ∪ {_x | t ∈ r.w.pause ∨ EqOn (r.input ξ) 0 r.w.sky}

lemma open_off (ξ t) : IsOpen (r.off ξ t) := r.rig.outside.union isOpen_const

/-- Point over the forbidden set at disk coordinate zero (real time). -/
def Forbidden (y : r.Point) : Prop := y.z = 0 ∧ y.x ∈ r.off y.ξ y.t

/-- The vanishing condition; imposed only at real times. -/
def Silent (a : r.R.A) : Prop := ∀ y, r.Forbidden y → ∀ θ, r.R.eval y θ a = 0

abbrev SilentV (a : Vec r.R.A) := ∀ i, r.Silent (a i)

lemma silentV (a) :
    r.SilentV a ↔ ∀ y, r.Forbidden y → ∀ θ, r.R.ve y θ a = 0 :=
  ⟨fun h y hy θ => funext fun i => h i y hy θ,
   fun h i y hy θ => congrFun (h y hy θ) i⟩

lemma closed_silent : IsClosed {a | r.SilentV a} := by
  simp only [SilentV, Silent, ofPred_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun y =>
    isClosed_iInter fun _ => isClosed_iInter fun θ =>
      isClosed_eq (Continuous.comp ?_ (continuous_apply i)) continuous_const
  exact ((r.R.eval y θ).toLinearMap.mkContinuous 1 (fun a => by
    rw [one_mul]; exact Realm.eval_norm_le a y θ)).continuous

lemma silent_sub {a b} (ha : r.SilentV a) (hb : r.SilentV b) : r.SilentV (a - b) :=
  fun i y hy θ => by rw [Pi.sub_apply, map_sub, ha i y hy, hb i y hy, sub_self]

/-- Forbidden point? Its whole tube stays forbidden. -/
lemma forbidden_tube {y} (hy : r.Forbidden y) (s) : r.Forbidden ((tube y).path s) where
  left := show tail y s = 0 by rw [tail, hy.1, zero_mul]
  right := hy.2.imp_right fun k =>
    k.imp_left fun a => r.rig.pause y.t ⟨y.time, a⟩ (leg_segment y s)

lemma silent_amp (a) : r.Silent a ↔
    ∀ ξ ∈ r.I, ∀ p ∈ r.w.sky, p.2.1 ∈ r.off ξ p.1 → r.amp a ξ p = 0 :=
  ⟨fun h _ hξ _ hp hm => (r.amp_eq hξ hp _).trans (h _ ⟨rfl, hm⟩ _),
   fun h y hy θ => (r.eval_zero _ _ hy.1 θ).trans
     (h _ y.mem _ ⟨y.time, y.site, trivial⟩ hy.2)⟩

lemma silent_dx {a} (h : r.Silent a) (i) : r.Silent (r.dx i a) := by
  rw [r.silent_amp] at *
  rintro ξ hξ ⟨t, p⟩ hp hm
  rw [dx, r.amp_spatial hξ hp, ← (r.regAt a hξ hp).dirDerivWithin_right]
  refine (dirDerivWithin_congr_near (x := p) (g := fun _ => 0) ?_
    (asymptoticUnitVec i, 0)).trans (dirDerivWithin_const ..)
  filter_upwards [
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (r.ok.sheet.open_dom.mem_nhds hp),
    continuous_fst.continuousAt.preimage_mem_nhds
      ((r.open_off ξ t).mem_nhds hm)] with q hq mq
  exact h ξ hξ (t, q) hq mq

/-- No weight needed here (all late). -/
def plain (y : r.Point) : (tube y).Weight := ⟨1, fun _ _ => one_pos, monotoneOn_const⟩

lemma plain_cost (y) (a : Vec r.R.A) (M : ℝ) :
    (r.plain y).Cost a M ↔
      ∀ t ∈ (tube y).I, ∀ θ, ‖r.R.ve ((tube y).path t) θ a‖ ≤ M := by
  simp [Tube.Weight.Cost, plain]

lemma cost_silent (a) : r.SilentV a ↔ ∀ y, r.Forbidden y → (r.plain y).Cost a 0 := by
  simp only [r.silentV, r.plain_cost, norm_le_zero_iff]
  exact ⟨fun h _ hy t _ => h _ (r.forbidden_tube hy t),
    fun h y hy => by rw [← tube_end y]; exact h y hy 1 (one_tube y)⟩

lemma cost_norm (a : Vec r.R.A) (y) : (r.plain y).Cost a ‖a‖ :=
  (r.plain_cost ..).mpr fun _ _ _ => r.R.norm_ve_le ..

lemma norm_cost {a : Vec r.R.A} {M} (nn : 0 ≤ M) (h : ∀ y, (r.plain y).Cost a M) :
    ‖a‖ ≤ M :=
  Realm.vec_norm_le nn fun y => by
    rw [← tube_end y]; exact (r.plain_cost ..).mp (h y) 1 (one_tube y)

lemma norm_prim (a : Vec r.R.A) : ‖vec r.R.P a‖ ≤ ‖a‖ :=
  r.norm_cost (norm_nonneg _) fun y => (r.cost_norm a y).prim (tube_mem y)

lemma silent_prim {a} (ha : r.SilentV a) :
    r.SilentV (vec r.R.P a) :=
  (r.cost_silent _).mpr fun y hy => ((r.cost_silent _).mp ha y hy).prim (tube_mem y)

/-! ## Leading and true coefficients -/

/-- Unknowns (Piola velocity, companion covector), as vectors of symbols. -/
abbrev Pair := Vec r.R.A × Vec r.R.A

/-- The impulse balance operator. -/
def balance (G B : Principal.Mat r.R.A) : r.Pair →ₗ[𝓒] Vec r.R.A :=
  LinearMap.coprod (G.mulVecLin.restrictScalars 𝓒 +
    (B.mulVecLin.restrictScalars 𝓒).comp (vec r.R.P)) LinearMap.id

lemma balance_apply (G B : Principal.Mat r.R.A) (x) :
    r.balance G B x = G *ᵥ x.1 + B *ᵥ vec r.R.P x.1 + x.2 := rfl

/-- The operator with true coefficients. -/
abbrev T := r.balance r.trueG r.trueB

/-- With leading coefficients. -/
abbrev L := r.balance r.top.G r.top.B

lemma norm_action {G B : Principal.Mat r.R.A} {K} (h0 : 0 ≤ K)
    (h : ∀ x θ, ‖r.R.me x θ G‖ ≤ K ∧ ‖r.R.me x θ B‖ ≤ K)
    (a : Vec r.R.A) :
    ‖G *ᵥ a + B *ᵥ vec r.R.P a‖ ≤ K * ‖a‖ :=
  Realm.vec_norm_le (by positivity) fun x θ => by
    rw [map_add, r.R.ve_mulVec, r.R.ve_mulVec]
    trop [(h x θ).1, (h x θ).2, r.R.norm_ve_le x θ a,
      (r.R.norm_ve_le x θ _).trans (r.norm_prim a), h0]

/-- Principal constraints, support. -/
structure Fields (x : r.Pair) : Prop where
  sol : r.p.Sol x.1
  grad : r.p.Grad x.2
  fst : r.SilentV x.1
  snd : r.SilentV x.2

lemma fields_sub {x y} (hx : r.Fields x) (hy : r.Fields y) : r.Fields (x - y) where
  sol q hq := by rw [Prod.fst_sub, map_sub, map_sub, hx.sol q hq, hy.sol q hq, sub_self]
  grad q hq := by rw [Prod.snd_sub, map_sub]; exact (hx.grad q hq).sub (hy.grad q hq)
  fst := r.silent_sub hx.fst hy.fst
  snd := r.silent_sub hx.snd hy.snd

lemma silent_balance (G B) (x : r.Pair)
    (ha : r.SilentV x.1) (hb : r.SilentV x.2) : r.SilentV (r.balance G B x) := by
  have hp := r.silent_prim ha
  rw [r.silentV] at *
  intro y hy θ
  simp [balance_apply, ha y hy, hp y hy, hb y hy]

lemma big : 1 < r.d.E := r.ready.room

/-- The leading solve, from principal inversion (`Packet.rx`).
Test stability on forbidden tubes for vanishing, all tubes for the bound. -/
lemma leading :
    (∀ ⦃x⦄, r.Fields x → ‖x‖ ≤ r.d.E * ‖r.L x‖) ∧
    ∀ ⦃f⦄, r.SilentV f → ∃ x, r.Fields x ∧ r.L x = f := by
  obtain ⟨total, stable⟩ := Packet.rx _ r.stage r.rx
  replace stable y := stable (tube y) (tube_mem y) (r.plain y)
  constructor
  · intro x hx
    have s : r.p.Solves r.stack (r.L x) x.1 x.2 := ⟨hx.sol, hx.grad, rfl⟩
    have b y := stable y _ _ _ s _ (r.cost_norm _ y)
    have nn : 0 ≤ r.p.price * ‖r.L x‖ := by
      unfold Packet.price
      have p := one_pos.trans r.stage.valid.price
      positivity
    exact (max_le (r.norm_cost nn fun y => (b y).1)
      (r.norm_cost nn fun y => (b y).2)).trans
      (mul_le_mul_of_nonneg_right r.ready.fee (norm_nonneg _))
  · intro f hf
    obtain ⟨a, b, s⟩ := total f
    rw [r.cost_silent] at hf
    have z y hy := stable y _ _ _ s 0 (hf y hy)
    simp only [mul_zero] at z
    exact ⟨(a, b), ⟨s.sol, s.grad,
      (r.cost_silent _).mpr fun y hy => (z y hy).1,
      (r.cost_silent _).mpr fun y hy => (z y hy).2⟩, s.eq⟩

/-- Correction lemma (used twice). Perturb the impulse operator on
`Fields` for a closed space of admissible right sides. It suffices
for the error to be admissible and small compared to the old right side
when that is admissible. Then use fixed point on that space. -/
lemma correct {A B : r.Pair →ₗ[𝓒] Vec r.R.A} {S : Vec r.R.A → Prop}
    (onto : ∀ ⦃y⦄, S y → ∃ x, r.Fields x ∧ A x = y)
    (sub : ∀ ⦃x y⦄, S x → S y → S (x - y))
    (closed : IsClosed {y | S y})
    (small : ∀ ⦃x⦄, r.Fields x → S (A x) →
      S ((B - A) x) ∧ ‖(B - A) x‖ ≤ r.d.E⁻¹ * ‖A x‖)
    {y} (hy : S y) : ∃ x, r.Fields x ∧ S (A x) ∧ B x = y := by
  choose! f df ef using onto
  let update z := y - (B - A) (@f z)
  have sf {z} (hz : S z) : S (A (@f z)) := by rw [ef hz]; exact hz
  have maps : MapsTo update {z | S z} {z | S z} :=
    fun _ hz => sub hy (small (df hz) (sf hz)).1
  obtain ⟨z, hz, eq, _⟩ := exists_fix_norm closed.isComplete hy maps
    (inv_lt_one_of_one_lt₀ r.big) (fun z hz w hw => by
      have d : S (A (@f z - @f w)) := by rw [map_sub]; exact sub (sf hz) (sf hw)
      unfold update
      rw [sub_sub_sub_cancel_left, norm_sub_rev]
      simpa only [map_sub, ef hz, ef hw] using (small (r.fields_sub (df hz) (df hw)) d).2)
  refine ⟨_, df hz, sf hz, ?_⟩
  symm
  simpa [update, ef hz, ← sub_add, sub_eq_zero] using eq

/-- The change in coefficients is cheap even with the inverse cost. -/
lemma small {x} (hx : r.Fields x) : ‖(r.T - r.L) x‖ ≤ r.d.E⁻¹ * ‖r.L x‖ := by
  rw [LinearMap.sub_apply, balance_apply, balance_apply, add_sub_add_right_eq_sub,
    add_sub_add_comm, ← Matrix.sub_mulVec, ← Matrix.sub_mulVec]
  refine (r.norm_action (by unfold pr; positivity) r.close x.1).trans ?_
  change _ ≤ r.d.E⁻¹ * ‖r.L x‖
  trop [show ‖x.1‖ ≤ ‖x‖ from le_max_left .., r.leading.1 hx]

/-- To estimate against the true right side. -/
lemma true_bound {x} (hx : r.Fields x) : ‖x‖ ≤ r.d.E * ‖r.T x‖ := by
  rw [show ‖r.T x‖ = ‖r.L x‖ from um_eq_rel (inv_lt_one_of_one_lt₀ r.big) (r.small hx)]
  exact r.leading.1 hx

/-- True coefficients with principal constraints. -/
lemma true_total {f} (hf : r.SilentV f) : ∃ x, r.Fields x ∧ r.T x = f := by
  obtain ⟨x, hx, _, e⟩ := r.correct (B := r.T) r.leading.2 (fun _ _ => r.silent_sub)
    r.closed_silent (fun x hx h => ⟨r.silent_sub (r.silent_balance _ _ x hx.fst hx.snd) h,
      r.small hx⟩) hf
  exact ⟨x, hx, e⟩

/-!
## The vertical bandwidth estimate

Restrict the true inverse to balls of symbols with
potentially sharper vertical bandwidth. The principal derivatives
commute with vertical differentiation (the angular frequencies do
not depend on vertical position). And the evolution coefficients,
now the true ones, are slow enough. Differentiate a solution and
estimate inductively.
-/

/-! ### Coefficient bounds -/

lemma size_coeff (x θ) : ‖r.R.me x θ r.trueG‖ ≤ r.d.E ^ 2 ∧
    ‖r.R.me x θ r.trueB‖ ≤ r.d.E ^ 2 := by
  have hn := r.stage.nodes _ ⟨r.stage.valid.b_lt.le, le_rfl⟩
  have e := r.close x θ
  rw [map_sub, map_sub] at e
  have small : (pr 363)⁻¹ ≤ r.d.E ^ 2 := by trop []
  exact ⟨um_transfer ((hn.sizeG x θ).trans (by trop [])) e.1 small,
    um_transfer ((hn.sizeB x θ).trans (by trop [])) e.2 small⟩

/-- The true coefficients are filed at even lower cost. So
they are sharp, and moreover one vertical derivative costs ≤ W/E. -/
abbrev Slow (a : r.R.A) :=
  ∀ n, Sharp n a (r.d.E ^ 2) ∧ Sharp n (r.z a) (r.W / r.d.E)

lemma slow {M : Principal.Mat r.R.A} {F : Pt KP → AsymptoticMatrix3}
    (hf : MovingDomain.HasLineExtensionBound (r.w.ledger (par.B 454.99)) F)
    (he : ∀ ξ ∈ r.I, ∀ p ∈ r.w.sky, ∀ i j, r.amp (M i j) ξ p = F p i j)
    (hm : ∀ x θ, ‖r.R.me x θ M‖ ≤ r.d.E ^ 2) (i j) : r.Slow (M i j) := by
  have hc : Wind.hLog ≤ par.B 454.99 := by unfold Wind.hLog; separate
  have loans ξ (hξ : ξ ∈ r.I) : MovingDomain.LineExtensionBound
    (r.w.ledger (par.B 454.99)) (r.amp (M i j) ξ) (r.d.E ^ 2) := by
    have f := (hf.loan.entry i j).filed.clm (algebraMapCLM 𝓡 𝓒)
    have ff := f.congr (g := r.amp (M i j) ξ) (fun p hp => he ξ hξ p hp i j)
    exact (r.price_on hξ hc ff).mono <| r.R.norm_le (sq_nonneg _) fun x θ =>
      (r.R.me x θ M).norm_entry_le_entrywise_sup_norm.trans (hm x θ)
  have sub : r.cheap.sheet.Sub (r.w.ledger (par.B 454.99)).sheet :=
    Wind.ledger_sub r.very_cheap
  intro n
  exact ⟨(r.vertical_iff _ (sq_nonneg _)).mpr (fun ξ hx => (loans ξ hx).restrict sub) n,
    (r.vertical_iff _ (div_nonneg (Real.exp_pos _).le (one_pos.trans r.big).le)).mpr
      (fun ξ hx => ((r.z_price hx hc (loans ξ hx)).restrict sub).mono
        (by trop [Real.exp_le_exp.mpr r.slack])) n⟩

lemma slowG : ∀ i j, r.Slow (r.trueG i j) :=
  r.slow r.filed.G (fun ξ hξ p hp i j => (r.actual ξ hξ p hp i j).1) (fun x θ => (r.size_coeff x θ).1)

lemma slowB : ∀ i j, r.Slow (r.trueB i j) :=
  r.slow r.filed.B (fun ξ hξ p hp i j => (r.actual ξ hξ p hp i j).2) (fun x θ => (r.size_coeff x θ).2)

/-! ### Sharp bounds through all orders -/

variable {r}

lemma Sharp.prim {a : r.R.A} {n A} (ha : Sharp n a A) : Sharp n (r.R.P a) A := by
  rw [← one_mul A]
  refine ha.op _ (r.spatial_prim _) zero_le_one fun x => ?_
  rw [one_mul]
  exact (norm_le_pi_norm (vec r.R.P (fun _ => x)) 0).trans
    ((r.norm_prim _).trans ((pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun _ => le_rfl))

abbrev SharpV (n : ℕ) (a : Vec r.R.A) (B : ℝ) := ∀ i, Sharp n (a i) B

lemma SharpV.bound {n} {a : Vec r.R.A} {B} (ha : SharpV n a B) : ‖a‖ ≤ B :=
  (pi_norm_le_iff_of_nonneg (ha 0).nn).mpr fun i => (ha i).norm

variable (r)

lemma action_sharp {G B : Principal.Mat r.R.A} {n} {K R : ℝ} {a}
    (hg : ∀ i j, Sharp n (G i j) K) (hb : ∀ i j, Sharp n (B i j) K)
    (ha : SharpV n a R) : SharpV n (G *ᵥ a + B *ᵥ vec r.R.P a) (K * R) := by
  intro i
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, vec_apply]
  exact (Sharp.sum (fun j => (hg i j).mul (ha j))).add
    (Sharp.sum (fun j => (hb i j).mul (ha j).prim))

def verticalPair (x : r.Pair) : r.Pair := (vec r.z x.1, vec r.z x.2)

/-- Criteria for commuting with principal derivatives and homotopy. -/
lemma preserves : r.d.Preserves r.z where
  da i a := by rw [r.angular]; exact r.commute ..
  k i j a := by rw [z, dx, r.spatial_mul, (r.quiet j).2, zero_mul, zero_add]
  z j a := by rw [z, dx, r.spatial_mul, (r.quiet j).1, zero_mul, zero_add]

lemma z_fields {x} (hx : r.Fields x) : r.Fields (r.verticalPair x) where
  sol := (r.ready.sol _).mpr (by
    change Principal.div _ (vec r.z x.1) = 0
    rw [← map_divergence _ r.preserves.main, (r.ready.sol _).mp hx.sol, map_zero])
  grad := (r.ready.grad _).mpr (((r.ready.grad _).mp hx.grad).map _ r.preserves.main)
  fst i := r.silent_dx (hx.fst i) 2
  snd i := r.silent_dx (hx.snd i) 2

lemma z_mv (A : Principal.Mat r.R.A) (a) : vec r.z (A *ᵥ a) =
    A.map r.z *ᵥ a + A *ᵥ vec r.z a := by
  funext i
  simp [Matrix.mulVec, dotProduct, z, dx, r.spatial_mul, Finset.sum_add_distrib]

lemma derivative (x : r.Pair) :
    r.T (r.verticalPair x) = vec r.z (r.T x) -
      (r.trueG.map r.z *ᵥ x.1 + r.trueB.map r.z *ᵥ vec r.R.P x.1) := by
  have zp : vec r.z (vec r.R.P x.1) = vec r.R.P (vec r.z x.1) :=
    funext fun _ => r.spatial_prim ..
  rw [balance_apply, balance_apply, map_add, map_add, r.z_mv, r.z_mv, zp,
    add_add_add_comm (_ *ᵥ x.1), add_assoc (_ + _), add_sub_cancel_left]
  rfl

/-- Stability through vertical derivatives. We only need the velocity
bound of the previous order to estimate the commutation error. -/
lemma bootstrap {n : ℕ} {x} (hx : r.Fields x) {B} (h : SharpV n (r.T x) B) :
    SharpV n x.1 (r.d.E * B) ∧ SharpV n x.2 (r.d.E * B) := by
  induction n generalizing x B with
  | zero =>
    have w := (r.true_bound hx).trans (mul_le_mul_of_nonneg_left
      h.bound (zero_le_one.trans r.big.le))
    exact ⟨fun i => .base (((norm_le_pi_norm _ i).trans (le_max_left ..)).trans w),
      fun i => .base (((norm_le_pi_norm _ i).trans (le_max_right ..)).trans w)⟩
  | succ n ih =>
    obtain ⟨a, b⟩ := ih hx (fun i => (h i).prev)
    have dz : SharpV n (r.T (r.verticalPair x)) (r.W * B) := by
      rw [r.derivative]
      refine fun i => (h i).d.sub ?_
      refine (r.action_sharp (G := r.trueG.map r.z) (B := r.trueB.map r.z)
        (fun i j => (r.slowG i j n).2) (fun i j => (r.slowB i j n).2) a i).mono ?_
      rw [← mul_assoc, div_mul_cancel₀ _ (one_pos.trans r.big).ne']
    obtain ⟨da, db⟩ := ih (r.z_fields hx) dz
    rw [mul_left_comm] at da db
    exact ⟨fun i => (a i).step (da i), fun i => (b i).step (db i)⟩

/-! ### Correction spaces: support and sharper price -/

structure Control (a : r.R.A) (A : ℝ) : Prop where
  silent : r.Silent a
  sharp : ∀ n, Sharp n a A

lemma control_sum {a : Vec r.R.A} {A} (h : ∀ i, r.Control (a i) A) :
    r.Control (∑ i, a i) A where
  silent y hy θ := by rw [map_sum]; exact Finset.sum_eq_zero fun i _ => (h i).silent _ hy θ
  sharp n := Sharp.sum (fun i => (h i).sharp n)

lemma Control.sub {r : Problem} {a b A} (ha : r.Control a A) (hb : r.Control b A) :
    r.Control (a - b) A where
  silent y hy θ := by rw [map_sub, ha.silent _ hy, hb.silent _ hy, sub_self]
  sharp n := (ha.sharp n).sub (hb.sharp n)

/-- The balls of admissible right sides for the final repair. -/
def Ball (A : ℝ) (a : Vec r.R.A) := ∀ i, r.Control (a i) A

variable {A B : ℝ}

lemma ball {a} : r.Ball A a ↔ r.SilentV a ∧ ∀ n, SharpV n a A :=
  ⟨fun h => ⟨fun i => (h i).silent, fun n i => (h i).sharp n⟩,
    fun h i => ⟨h.1 i, fun n => h.2 n i⟩⟩

lemma closed_ball (A) : IsClosed {a | r.Ball A a} := by
  simp only [r.ball, ofPred_and]
  refine r.closed_silent.inter ?_
  simp only [SharpV, Sharp, Module.End.pow_apply, ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun i => isClosed_iInter fun k =>
    isClosed_iInter fun _ =>
      isClosed_le ((r.z_continuous.iterate k).comp (continuous_apply i)).norm continuous_const

namespace Ball

variable {r} {a b : Vec r.R.A}

lemma silent (ha : r.Ball A a) : r.SilentV a := (r.ball.mp ha).1

lemma sharp (ha : r.Ball A a) : ∀ n, SharpV n a A := (r.ball.mp ha).2

lemma norm (ha : r.Ball A a) : ‖a‖ ≤ A := (ha.sharp 0).bound

lemma nn (ha : r.Ball A a) : 0 ≤ A := (norm_nonneg _).trans ha.norm

lemma mono (ha : r.Ball A a) (le : A ≤ B) : r.Ball B a :=
  r.ball.mpr ⟨ha.silent, fun n i => (ha.sharp n i).mono le⟩

lemma improve (ha : r.Ball A a) : r.Ball ‖a‖ a :=
  r.ball.mpr ⟨ha.silent, fun n i => (r.improve (ha i).sharp n).mono (norm_le_pi_norm a i)⟩

lemma sub (ha : r.Ball A a) (hb : r.Ball A b) : r.Ball A (a - b) :=
  fun i => (ha i).sub (hb i)

lemma add (ha : r.Ball A a) (hb : r.Ball A b) : r.Ball A (a + b) := by
  simpa using ha.sub ((ha.sub ha).sub hb)

lemma prim (ha : r.Ball A a) : r.Ball A (vec r.R.P a) :=
  r.ball.mpr ⟨r.silent_prim ha.silent, fun n i => (ha.sharp n i).prim⟩

end Ball

lemma forward {x : r.Pair} (ha : r.Ball A x.1) (hb : r.Ball A x.2) :
    r.Ball (r.d.E ^ 2 * A) (r.T x) := by
  refine r.ball.mpr ⟨r.silent_balance _ _ _ ha.silent hb.silent, fun n i => ?_⟩
  have h := r.action_sharp (fun i j => (r.slowG i j n).1)
    (fun i j => (r.slowB i j n).1) (ha.sharp n) i
  exact h.add ((hb.sharp n i).mono (by trop [hb.nn]))

lemma backward {x} (hx : r.Fields x) (h : r.Ball A (r.T x)) :
    r.Ball (r.d.E * A) x.1 ∧ r.Ball (r.d.E * A) x.2 := by
  have s n := r.bootstrap hx (h.sharp n)
  exact ⟨r.ball.mpr ⟨hx.fst, fun n => (s n).1⟩, r.ball.mpr ⟨hx.snd, fun n => (s n).2⟩⟩

end Problem
end PressureFeedback.Vertical.Band

end

end OAI.MathematicalPhysics.NavierStokes
