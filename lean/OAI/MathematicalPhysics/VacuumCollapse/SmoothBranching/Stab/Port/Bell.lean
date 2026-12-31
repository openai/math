module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JGrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.BudgetScale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Sky.Read
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsJet
public import Mathlib.Analysis.Calculus.Deriv.Inv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Hamilton
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Reading by compactification

Primitives for high regularity and low-order estimates in Hi. We
approach the past endpoint in zoom variables. On the compactified
arc we have an ordinary convergent integral; the Eulerian reading
differs by a corner term, even before taking any limits.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port

set_option autoImplicit false

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

/-!
## Proof of the reading API
-/

section
namespace Sky

open Filter Set Topology MeasureTheory Bichar EAlg intervalIntegral
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

variable {a : ℕ} {g : Met} {s : ℝ → Frame.Slot a} {w v : Vary a} {z : Sky}
variable {y y' u T : ℝ}

lemma add (h : Reads g s w z y) (h' : Reads g s v z y') :
    Reads g s (w + v) z (y + y') := by
  have hl (x : Sky) : corner s (w + v).2 x = corner s w.2 x + corner s v.2 x := by
    simp only [corner, Prod.snd_add, Pi.add_apply, (Frame.Slot.lin_X _).map_add, dotProduct_add]
  have hr (x : Sky) : rhs g (w + v).1 x = rhs g w.1 x + rhs g v.1 x := by
    simp only [rhs, Prod.fst_add, Pi.add_apply, dotProduct_add, neg_add]
  refine ⟨h.lives, fun u hu => ?_, (h.tendsto.add h'.tendsto).congr' ?_⟩
  · simp_rw [hr]
    exact (h.integrable u hu).add (h'.integrable u hu)
  · filter_upwards [eventually_le_atBot z.t] with u hu
    simp_rw [hl, hr, integral_add (h.integrable u hu) (h'.integrable u hu)]
    abel

lemma smul (h : Reads g s w z y) (c : ℝ) : Reads g s (c • w) z (c * y) := by
  have hl (x : Sky) : corner s (c • w).2 x = c * corner s w.2 x := by
    simp only [corner, Prod.smul_snd, Pi.smul_apply, (Frame.Slot.lin_X _).map_smul,
      dotProduct_smul, smul_eq_mul]
  have hr (x : Sky) : rhs g (c • w).1 x = c * rhs g w.1 x := by
    simp only [rhs, Prod.smul_fst, Pi.smul_apply, dotProduct_smul, smul_eq_mul, mul_neg]
  refine ⟨h.lives, fun u hu => ?_, (h.tendsto.const_mul c).congr fun u => ?_⟩
  · simp_rw [hr]
    exact (h.integrable u hu).const_mul c
  · simp_rw [hl, hr, intervalIntegral.integral_const_mul, mul_add, mul_neg]

lemma unique (h : Reads g s w z y) (h' : Reads g s w z y') : y = y' :=
  tendsto_nhds_unique h.tendsto h'.tendsto

lemma extend (z : Sky) :
    ∃ L : Vary a →ₗ[ℝ] ℝ, ∀ v d, Reads g s v z d → L v = d := by
  by_cases h : ∃ v d, Reads g s v z d
  · obtain ⟨v, d, h⟩ := h
    let M : Submodule ℝ (Vary a) := {
      carrier := {w | ∃ d, Reads g s w z d}
      zero_mem' := ⟨0, by simpa using smul h 0⟩
      add_mem' := by rintro _ _ ⟨_, h⟩ ⟨_, k⟩; exact ⟨_, add h k⟩
      smul_mem' := by rintro c _ ⟨_, h⟩; exact ⟨_, smul h c⟩
    }
    choose f hf using show ∀ x : M, ∃ d, Reads g s x z d from fun x => x.property
    let K : M →ₗ[ℝ] ℝ :=
      ⟨⟨f, fun x y => unique (hf _) (add (hf x) (hf y))⟩,
        fun c x => unique (hf _) (smul (hf x) c)⟩
    obtain ⟨L, e⟩ := K.exists_extend
    exact ⟨L, fun w d hw => (DFunLike.congr_fun e ⟨w, _, hw⟩).trans (unique (hf _) hw)⟩
  exact ⟨0, fun _ _ hw => (h ⟨_, _, hw⟩).elim⟩

lemma req (h : Reads g s w z y) : read g s w z = y := by
  choose L hL using extend (s := s) (g := g)
  have hr : ∃ R : Vary a →ₗ[ℝ] (Sky → ℝ), ∀ v x d, Reads g s v x d → R v x = d :=
    ⟨LinearMap.pi L, fun v x d => hL x v d⟩
  exact Classical.epsilon_spec hr w z y h

lemma phase_time : (z.atTime g u).phase = ray g z.t z.phase u := by
  simp only [phase, atTime, ofPhase, sp_tx]

/-- Glue a segment in either time direction. -/
lemma transfer
    (hz : Lives g z.t z.phase u)
    (hi : IntervalIntegrable (fun r => rhs g w.1 (atTime g z r)) volume u z.t)
    (h : Reads g s w (atTime g z u) y) :
    Reads g s w z (y + ∫ t in u..z.t, rhs g w.1 (atTime g z t)) := by
  let f (x : Sky) (t : ℝ) := rhs g w.1 (x.atTime g t)
  have l (r : ℝ) (hr : r ≤ u) : Lives g z.t z.phase r := by
    have a := h.lives r hr
    rw [phase_time] at a
    exact hz.trans a
  have eq (r : ℝ) (hr : r ≤ u) : (z.atTime g u).atTime g r = z.atTime g r := by
    rw [atTime, phase_time]
    exact congrArg (ofPhase r) (hz.comp (l r hr))
  have e (r : ℝ) (hr : r ≤ u) : EqOn (f (z.atTime g u)) (f z) (uIcc r u) :=
    fun v hv => congrArg (rhs g w.1) (eq v ((uIcc_of_le hr) ▸ hv : v ∈ Icc r u).2)
  have iv (r : ℝ) (hr : r ≤ u) : IntervalIntegrable (f z) volume r u :=
    IntervalIntegrable.congr ((e r hr).mono uIoc_subset_uIcc) (h.integrable r hr)
  constructor
  · intro r hr
    rcases le_total r u with hru | hur
    · exact l r hru
    exact hz.sub (mem_uIcc.mpr (Or.inr ⟨hur, hr⟩))
  · intro r hr
    rcases le_total r u with hru | hur
    · exact (iv r hru).trans hi
    exact hi.mono_set (by
      rw [uIcc_of_le hr, uIcc_of_le (hur.trans hr)]
      exact Icc_subset_Icc_left hur)
  · refine (h.tendsto.add_const _).congr' ?_
    filter_upwards [eventually_le_atBot u] with r hr
    change _ + (∫ t in r..u, f (z.atTime g u) t) + _ = _
    rw [eq r hr, integral_congr (e r hr), add_assoc,
      integral_add_adjacent_intervals (iv r hr) hi]

lemma past (h : Reads g s w z y) (hu : u ≤ z.t) :
    Reads g s w (atTime g z u) (y - ∫ t in u..z.t, rhs g w.1 (atTime g z t)) := by
  have hz := h.lives u hu
  have e : EqOn (fun t => rhs g w.1 (atTime g (z.atTime g u) t))
      (fun t => rhs g w.1 (z.atTime g t)) (uIcc z.t u) := by
    intro t ht
    dsimp only
    rw [atTime, phase_time]
    exact congrArg (fun p => rhs g w.1 (ofPhase t p)) (hz.comp (hz.sub ht))
  rw [sub_eq_add_neg, ← integral_symm, ← integral_congr e]
  apply transfer (u := z.t)
  · rw [phase_time]
    exact hz.rev
  · exact IntervalIntegrable.congr ((e.symm).mono uIoc_subset_uIcc) (h.integrable u hu).symm
  · rw [atTime, phase_time]
    change Reads _ _ _ (ofPhase _ (ray g u _ _)) _
    rw [hz.back]
    simpa only [ofPhase, phase, t, tx_sp] using h

lemma src_dot (hg : Sliced (g z.1)) (hne : z.2 ≠ 0) (h : Ten ℝ) :
    z.src g ⬝ᵥ h = hamVar (g z.1) z.2 (mat h) := by
  have prod (v : V 4) : dualTen (Matrix.vecMulVec v v) ⬝ᵥ h = bil (mat h) v v := by
    rw [dualTen_dot]
    simp only [Matrix.vecMulVec_apply, bil, dotProduct, Matrix.mulVec, mat_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [mul_assoc, mul_comm (v j)]
  have ha := (aff_neg hg hne).ne
  simp only [src, smul_dotProduct, smul_eq_mul, prod, hamVar, nullVec, cov, raise_wav hg hne,
    ← neg_smul, Pi.smul_apply, tang_time, mul_one, bil_smul_left, bil_smul_right]
  field_simp

lemma scale (r : ℝ) (h : Reads g s w z y) (hr : 0 < r) :
    Reads g s w (dilate r z) (r * y) := by
  have eq (t : ℝ) : (z.dilate r).atTime g t = (z.atTime g t).dilate r :=
    congrArg (ofPhase t) (ray_rescale hr (s := z.t) (e := z.phase) (t := t) (g := g))
  have n (x : Sky) : (x.dilate r).nullVec g = r • x.nullVec g := by
    simp only [nullVec, cov, dilate, wav_smul _ _ hr.le, Matrix.mulVec_smul, smul_neg]
  have f (x : Sky) : (x.dilate r).src g = r • x.src g := by
    simp only [src, n, Pi.smul_apply, smul_eq_mul, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul,
      map_smul, smul_smul, mul_inv]
    congr 1
    field_simp
  have R (x : Sky) : rhs g w.1 (x.dilate r) = r * rhs g w.1 x := by
    rw [rhs, f, smul_dotProduct, rhs, mul_neg]; rfl
  have C (x : Sky) : corner s w.2 (x.dilate r) = r * corner s w.2 x := by
    simp only [corner, dilate, t, smul_dotProduct, smul_eq_mul]
  constructor
  · exact fun u hu => (lives_rescale hr).mpr (h.lives u hu)
  · intro u hu
    simp_rw [eq, R]
    exact (h.integrable u hu).const_mul r
  · refine (h.tendsto.const_mul r).congr fun u => ?_
    simp_rw [eq, C, R, intervalIntegral.integral_const_mul, mul_add, mul_neg]; rfl

lemma shiftBack (hg : Function.Periodic g (tx T 0)) (hs : Function.Periodic s T)
    (h : Reads g s w (z.shift T) y) :
    Reads g s ((fun x => w.1 (x + tx T 0)), (fun t => w.2 (t + T))) z y := by
  have hp : Bichar.shift T g = g := funext hg
  have ht : (z.shift T).t = z.t + T := rfl
  have hm : (z.shift T).phase = z.phase := by simp only [phase, shift, sp_add, sp_tx, add_zero]
  have eq (t : ℝ) : (z.shift T).atTime g (t + T) = (z.atTime g t).shift T := by
    rw [atTime, ht, hm, ← ray_shift, hp]
    simp only [atTime, ofPhase, shift, tx_shift]
  have R : (fun t => rhs g (fun x => w.1 (x + tx T 0)) (z.atTime g t)) =
      (fun t => rhs g w.1 ((z.shift T).atTime g (t + T))) := by
    funext t
    rw [eq]
    simp only [rhs, src, nullVec, cov, shift, hg _]
  have C (x : Sky) : corner s w.2 (x.shift T) = corner s (fun t => w.2 (t + T)) x := by
    simp only [corner, shift, t, Pi.add_apply, sp_add, sp_tx, add_zero,
      show tx T (0 : V 3) 0 = T from rfl, hs _]
  constructor
  · intro u hu
    have l := h.lives _ (show u + T ≤ z.t + T from add_le_add_left hu _)
    rw [ht, hm, ← lives_shift, hp] at l
    exact l
  · intro u hu
    have i := h.integrable _ (show u + T ≤ z.t + T from add_le_add_left hu _)
    rw [ht] at i
    dsimp only
    rw [R]
    simpa only [add_sub_cancel_right] using i.comp_add_right T
  · have l : Tendsto (fun u => u + T) atBot atBot := tendsto_atBot_add_const_right _ _ tendsto_id
    refine (h.tendsto.comp l).congr fun u => ?_
    dsimp only [Function.comp_apply]
    rw [eq, C, R, ht, integral_comp_add_right (fun t => rhs g w.1 ((z.shift T).atTime g t))]

public section

theorem makeRead : ReadAPI where
  read_eq := req
  past := past
  future hz _ := transfer hz
  dilate := scale _
  add := add
  smul := smul
  src_dot := src_dot
  shift {a g s w z y T} hg hs := by
    refine ⟨shiftBack hg hs, fun h => ?_⟩
    have n : tx (-T) (0 : V 3) = -tx T 0 := by rw [← tx_neg, neg_zero]
    have hz : (z.shift T).shift (-T) = z := by
      simp only [shift, n, add_neg_cancel_right]
    rw [← hz] at h
    have l := shiftBack (n.symm ▸ hg.neg) hs.neg h
    simpa only [n, neg_add_cancel_right, Prod.mk.eta] using l

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stab.Port.Sky.makeRead

end

end Sky
end

/-!
## Reading a variation in moving coordinates: corner identity

The Eulerian and comoving Hamiltonian variations differ by the total
derivative along rays of momentum dotted into the variation of the chart.
(cf. Hi1.) This saves performing any conditionally convergent integrations
at the remote end. Here we establish the pointwise identity, using
ordinary first derivatives only.
-/

section
namespace Sky
open SmoothBranching.Extensions

open _root_.Filter _root_.Set Topology Bichar SmoothBranching.Frame EAlg
open scoped _root_.Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

variable {a : ℕ}

section static

variable {s w u v : Slot a} {x p : V 3}

lemma lin_DX (x e : V 3) :
    IsLinearMap ℝ (fun b : Slot a => b.DX x *ᵥ e) := by
  simp_rw [Slot.DX, jacmat_mulVec]
  constructor
  · intro b c
    rw [show (b + c).X = b.X + c.X from funext fun _ => (Slot.lin_X _).map_add ..,
      fderiv_add (b.diff_X x) (c.diff_X x)]
    rfl
  · intro d b
    rw [show (d • b).X = d • b.X from funext fun _ => (Slot.lin_X _).map_smul ..,
      fderiv_const_smul (b.diff_X x)]
    rfl

lemma momentum_curve {b : ℝ → Slot a} (hb : (b 0).OK) (x p : V 3)
    (db : DifferentiableAt ℝ b 0) :
    ∃ (P : ℝ → V 3) (d : V 3), P 0 = p ∧ HasDerivAt P d 0 ∧
      ∀ᶠ h in 𝓝 0, ((b h).DX x)ᵀ *ᵥ P h = ((b 0).DX x)ᵀ *ᵥ p := by
  have u {s : Slot a} (ho : s.OK) : (s.DX x)ᵀ.det ≠ 0 :=
    by rw [Matrix.det_transpose]; exact (ho.det_DX_pos x).ne'
  let F (s : Slot a) := ((s.DX x)ᵀ)⁻¹ *ᵥ ((b 0).DX x)ᵀ *ᵥ p
  have df : ContDiffAt ℝ 1 F (b 0) :=
    (((Slot.cd_DX contDiffAt_id contDiffAt_const).matrix_transpose).matrix_inv (u hb))
      |>.matrix_mulVec contDiffAt_const
  refine ⟨F ∘ b, _, inv_mulVec_mulVec₀ (u hb) p,
    ((df.differentiableAt one_ne_zero).comp 0 db).hasDerivAt, ?_⟩
  filter_upwards [db.continuousAt.eventually hb.eventually] with h oh
  exact mulVec_inv_mulVec₀ (u oh) _

def slotHam (G : Mat 4 4) (s u : Slot a) (x q : V 3) : ℝ :=
  ham (pull G (s.Xjet u x)) q

/-- Vary the Eulerian momentum so chart momentum is fixed.
`e` is spatial velocity in chart coordinates. -/
lemma static_rate
    {b U : ℝ → Slot a} {G : ℝ → Mat 4 4} {D : Mat 4 4} {e : V 3}
    (ho : (b 0).OK) (db : HasDerivAt b w 0) (du : HasDerivAt U v 0)
    (dg : HasDerivAt G D 0) (hg : ∀ᶠ h in 𝓝 0, Sliced (G h))
    (hp : p ≠ 0) (he : Bichar.vel (G 0) p = (U 0).X x + (b 0).DX x *ᵥ e) :
    HasDerivAt (fun h => slotHam (G h) (b h) (U h) x (((b 0).DX x)ᵀ *ᵥ p))
      (hamVar (G 0) p D - p ⬝ᵥ (v.X x + w.DX x *ᵥ e)) 0 := by
  obtain ⟨P, d, rfl, dp, eq⟩ := momentum_curve ho x p db.differentiableAt
  have hd : d ⬝ᵥ (b 0).DX x *ᵥ e + P 0 ⬝ᵥ w.DX x *ᵥ e = 0 := by
    apply (dp.dotProduct (lin_hasDerivAt (lin_DX x e) db)).unique
    refine (hasDerivAt_const 0 ((((b 0).DX x)ᵀ *ᵥ P 0) ⬝ᵥ e)).congr_of_eventuallyEq ?_
    filter_upwards [eq] with h eh
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, eh]
  have rate := (deriv_ham dg dp hg hp).sub (dp.dotProduct (lin_hasDerivAt (Slot.lin_X x) du))
  rw [he, dotProduct_add, eq_neg_of_add_eq_zero_left hd] at rate
  rw [dotProduct_add, add_comm]
  have id (a b c d : ℝ) : a + (b + -c) - (b + d) = a - (c + d) := by abel
  rw [id] at rate
  refine rate.congr_of_eventuallyEq ?_
  filter_upwards [eq, db.continuousAt.eventually ho.eventually, hg] with h eh ok sh
  exact eh ▸ ok.ham_map (t := 0) (x := x) (g := fun _ => G h) (U h) sh _

lemma dil_dil (r : Rates) (t : ℝ) (c : Phase) :
    r.dilPhase t (r.dilPhase (-t) c) = c := by
  have e : (r.dil t)⁻¹ * (r.dil (-t))⁻¹ = 1 := by
    rw [← r.dil_neg, ← r.dil_neg, ← r.dil_add, add_neg_cancel, r.dil_zero]
  simp only [Rates.dilPhase, ← mul_assoc, ← r.dil_add, e, add_neg_cancel, r.dil_zero, one_mul]

lemma hv_add (G : Mat 4 4) (p : V 3) (D F : Mat 4 4) :
    hamVar G p (D + F) = hamVar G p D + hamVar G p F := by
  simp only [hamVar, bil, Matrix.add_mulVec, dotProduct_add, mul_add]

variable {t : ℝ} {g g₀ k : Met} {e : V 3} {U : ℝ → Slot a}

lemma moving_rate (r : Rates) (ho : s.OK)
    (du : HasDerivAt U v 0)
    (hg : Regular g (tx t (s.X x)))
    (ag : g₀ =ᶠ[𝓝 (tx t (s.X x))] g)
    (dk : DifferentiableAt ℝ k (tx t (s.X x))) (sym : ∀ z, (k z).IsSymm)
    (hp : p ≠ 0)
    (he : Bichar.vel (g (tx t (s.X x))) p = (U 0).X x + s.DX x *ᵥ e) :
    let z := tx t (s.X x)
    let l := r.dilPhase (-t) (x, (s.DX x)ᵀ *ᵥ p)
    deriv (fun h => comovingHam (g₀ + h • k) r t (s + h • w) (U h) l) 0 =
      hamVar (g z) p (k z) -
        (force g z p ⬝ᵥ w.X x + p ⬝ᵥ (v.X x + w.DX x *ᵥ e)) := by
  intro z l
  simp only [l, comovingHam, dil_dil]
  let b (h : ℝ) : Slot a := s + h • w
  let X (h : ℝ) := tx t ((b h).X x)
  let G (h : ℝ) := g₀ (X h) + h • k (X h)
  have b0 : b 0 = s := by simp only [b, zero_smul, add_zero]
  have x0 : X 0 = z := by unfold X; rw [b0]
  have g0 : G 0 = g z := by unfold G; rw [x0, zero_smul, add_zero, ag.eq_of_nhds]
  have db : HasDerivAt b w 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (𝕜 := ℝ) 0).smul_const w).const_add s
  have dx : HasDerivAt X (tx 0 (w.X x)) 0 :=
    (hasDerivAt_const ..).tx (lin_hasDerivAt (Slot.lin_X x) db)
  have cx : Tendsto X (𝓝 0) (𝓝 z) := x0 ▸ dx.continuousAt
  have dg : HasDerivAt G (fderiv ℝ g z (tx 0 (w.X x)) + k z) 0 := by
    have dg₀ := (hg.cd.differentiableAt (by decide)).hasFDerivAt.congr_of_eventuallyEq ag
    change HasFDerivAt g₀ (fderiv ℝ g z) z at dg₀
    change DifferentiableAt ℝ k z at dk
    rw [← x0] at dk dg₀ ⊢
    refine (dg₀.comp_hasDerivAt 0 dx).add ?_
    simpa only [Function.comp_apply, zero_smul, one_smul, zero_add] using!
      (hasDerivAt_id' (𝕜 := ℝ) 0).smul (dk.hasFDerivAt.comp_hasDerivAt 0 dx)
  have sl : ∀ᶠ h in 𝓝 0, Sliced (G h) := by
    apply dg.continuousAt.eventually_sliced
    · rw [g0]; exact hg.sliced
    filter_upwards [cx.eventually hg.sliced_near, cx.eventually ag] with h sh eq
    unfold G; rw [eq]
    exact sh.isSymm.add ((sym _).smul _)
  have step := static_rate (x := x) (e := e) (b0.symm ▸ ho) db du dg sl hp
    (by rw [g0, b0]; exact he)
  rw [b0, g0, hv_add] at step
  change Regular g z at hg
  rw [hg.force hp, ← sub_sub, sub_neg_eq_add, add_comm (hamVar _ _ _)]
  exact (step.sub_const _).deriv

end static

section rays

variable {s w : ℝ → Slot a} {U : ℝ → Slot a} {v : Slot a} {g g₀ k : Met}
  {c : ℝ → Phase} {t : ℝ}

lemma dx {x : ℝ → V 3} {e : V 3} (ds : HasDerivAt s v t) (dx : HasDerivAt x e t) :
    HasDerivAt (fun r => (s r).X (x r)) (v.X (x t) + (s t).DX (x t) *ᵥ e) t := by
  have d : DifferentiableAt ℝ (chart s) (tx t (x t)) := diff_chart ds.differentiableAt
  have h := d.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).tx dx)
  simp only [← jacmat_mulVec, jac_chart_tx ds, Slot.Xjet_mulVec, tx_zero, one_smul, sp_tx] at h
  simpa only [Function.comp_apply, chart_tx, sp_tx] using h.sp

lemma rate_on_curve
    (r : Rates) (ho : (s t).OK) (ds : HasDerivAt s (U 0) t) (dw : HasDerivAt w v t)
    (du : HasDerivAt U v 0) (dc : HasDerivAt c (Bichar.field g (t, c t)) t)
    (hg : Regular g (tx t (c t).1))
    (ag : g₀ =ᶠ[𝓝 (tx t (c t).1)] g)
    (dk : DifferentiableAt ℝ k (tx t (c t).1)) (sym : ∀ z, (k z).IsSymm)
    (hp : (c t).2 ≠ 0) :
    let z := tx t (c t).1
    let l := comoving r s t (c t)
    HasDerivAt (fun b => corner s w (ofPhase b (c b)))
      (hamVar (g z) (c t).2 (k z) -
        deriv (fun h => comovingHam (g₀ + h • k) r t (s t + h • w t) (U h) l) 0) t := by
  let x (b : ℝ) := (s b).inv (c b).1
  obtain ⟨e, de⟩ : ∃ e, HasDerivAt x e t := by
    have d : DifferentiableAt ℝ (unchart s) (tx t (c t).1) :=
      diff_unchart ds.differentiableAt ho
    have h := (d.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).tx (deriv_fst dc))).sp
    simp only [Function.comp_apply, unchart_tx, sp_tx] at h
    exact ⟨_, h⟩
  have he := (deriv_fst dc).unique ((dx ds de).congr_of_eventuallyEq (by
    filter_upwards [ds.continuousAt.eventually ho.eventually] with b ob
    exact (ob.X_inv _).symm))
  have xe : (s t).X (x t) = (c t).1 := ho.X_inv _
  have rate := moving_rate (g₀ := g₀) (t := t) (x := x t) (w := w t) r ho du
    (by rw [xe]; exact hg) (by rw [xe]; exact ag) (by rw [xe]; exact dk) sym hp
    (by rw [xe]; exact he)
  rw [xe] at rate
  dsimp only [comoving, Slot.back]
  dsimp only [x] at rate
  rw [rate, sub_sub_cancel]
  simp only [corner, Sky.t, ofPhase, tx_zero, sp_tx]
  exact (deriv_snd dc).dotProduct (dx dw de)

/-- Corner law along a ray. `U` can be chosen freely off zero; for the
slot velocity only its first jet matters. Likewise the metric used for
the comoving lift need only agree near this point, and not globally.
-/
public theorem corner_deriv [ReadAPI]
    (r : Rates) {z : Sky} {h : V 4 → Ten ℝ} (lives : Lives g z.t z.phase t)
    (ho : (s t).OK) (ds : HasDerivAt s (U 0) t)
    (dw : HasDerivAt w v t) (du : HasDerivAt U v 0)
    (ag : g₀ =ᶠ[𝓝 (z.atTime g t).1] g)
    (dk : DifferentiableAt ℝ k (z.atTime g t).1)
    (sym : ∀ x, (k x).IsSymm) (eq : mat (h (z.atTime g t).1) = k (z.atTime g t).1) :
    let l := comoving r s t (ray g z.t z.phase t)
    HasDerivAt (fun b => corner s w (z.atTime g b))
      (-rhs g h (z.atTime g t) -
        deriv (fun a => comovingHam (g₀ + a • k) r t (s t + a • w t) (U a) l) 0) t := by
  intro l
  obtain ⟨hg, ne⟩ := lives.finish
  rw [rhs, neg_neg, ReadAPI.src_dot (z := z.atTime g t) hg.sliced ne, eq]
  exact rate_on_curve r ho ds dw du lives.deriv hg ag dk sym ne

end rays

end Sky
end

/-!
## Compactifying time at a remote endpoint

For incoming reading we use an inverse-time coordinate `s`, so −∞ is at zero.
The coefficients with exponential decay are then smoothly flat at zero.
Here we prove finite-order version on hyperfamilies, tracking arbitrary
budgets and costs.
-/

section
namespace Bell

open Filter Set Ultra
open scoped ContDiff Topology FastInstances FastInstances.Normed

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

@[expose] public section

def time (T s : ℝ) := T - s⁻¹
def tick (T t : ℝ) := (T - t)⁻¹

def fold (T : ℝ) (f : ℝ × E → F) (x : ℝ × E) : F :=
  if 0 < x.1 then (x.1⁻¹)^2 • f (time T x.1, x.2) else 0

variable {T s t : ℝ}

lemma time_tick : time T (tick T t) = t := by rw [time, tick, inv_inv, sub_sub_cancel]

lemma tick_time : tick T (time T s) = s := by rw [tick, time, sub_sub_cancel, inv_inv]

lemma tick_pos (ht : t < T) : 0 < tick T t := inv_pos.mpr (sub_pos.mpr ht)

lemma deriv_time (hs : s ≠ 0) : HasDerivAt (time T) ((s⁻¹)^2) s := by
  simpa only [neg_neg, inv_pow] using! (hasDerivAt_inv hs).const_sub T

lemma tendsto_tick : Tendsto (tick T) atBot (𝓝 0) :=
  tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_left _ _ tendsto_neg_atBot_atTop)

lemma tendsto_time : Tendsto (time T) (𝓝[>] 0) atBot :=
  tendsto_atBot_add_const_left _ _ (tendsto_neg_atTop_atBot.comp tendsto_inv_nhdsGT_zero)

lemma cd_time {k : ℕ∞ω} (hs : s ≠ 0) : ContDiffAt ℝ k (time T) s :=
  contDiffAt_const.sub (contDiffAt_id.inv hs)

lemma cd_tick {k : ℕ∞ω} (ht : t < T) : ContDiffAt ℝ k (tick T) t :=
  (contDiffAt_const.sub contDiffAt_id).inv (sub_pos.mpr ht).ne'

end

/-! ### Flat extension criterion -/

section

variable {k : ℕ} {f : ℝ × E → F} {C : ℝ} {x : ℝ × E}

def Flat (k : ℕ) (C : ℝ) (f : ℝ × E → F) (x : ℝ × E) : Prop :=
  if x.1 = 0 then f x = 0 else ContDiffAt ℝ k f x ∧ jnorm k f x ≤ C * x.1^2

lemma flat_diff (h : ∀ᶠ y in 𝓝 x, Flat k C f y) (hz : x.1 = 0) :
    HasFDerivAt f (0 : ℝ × E →L[ℝ] F) x := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have near : ∀ᶠ y in 𝓝 x, C * ‖y.1‖ ≤ c :=
    (continuousAt_const.mul continuousAt_fst.norm).eventually
      (ge_mem_nhds (by simpa [hz]))
  have fx : f x = 0 := by simpa only [Flat, ite_eq_left hz] using h.self_of_nhds
  filter_upwards [h, near] with y hy cy
  rw [zero_apply, fx, sub_zero, sub_zero]
  unfold Flat at hy
  split at hy
  · rw [hy, norm_zero]; exact mul_nonneg hc.le (norm_nonneg _)
  refine (norm_le_jnorm ..).trans (hy.2.trans ?_)
  rw [← sq_abs, ← Real.norm_eq_abs, pow_two, ← mul_assoc]
  exact mul_le_mul cy (by simpa only [Prod.fst_sub, hz, sub_zero] using norm_fst_le (y - x))
    (norm_nonneg _) hc.le

lemma flat_cd (h : ∀ᶠ y in 𝓝 x, Flat k C f y) (hz : x.1 = 0) :
    ContDiffAt ℝ k f x ∧ jnorm k f x = 0 := by
  have fx : f x = 0 := by simpa only [Flat, ite_eq_left hz] using h.self_of_nhds
  induction k generalizing F with
  | zero =>
    have cont : ∀ᶠ y in 𝓝 x, ContinuousAt f y := by
      filter_upwards [h, h.eventually_nhds] with y hy h'
      unfold Flat at hy
      split at hy
      · exact (flat_diff h' (by assumption)).continuousAt
      exact hy.1.continuousAt
    rw [Nat.cast_zero, contDiffAt_zero, jnorm_zero, fx, norm_zero]
    exact ⟨⟨_, cont, fun _ hc => ContinuousAt.continuousWithinAt hc⟩, rfl⟩
  | succ k ih =>
    have d : ∀ᶠ y in 𝓝 x, Flat k C (fderiv ℝ f) y ∧ DifferentiableAt ℝ f y := by
      filter_upwards [h, h.eventually_nhds] with y hy h'
      unfold Flat at hy ⊢
      split
      · have df := flat_diff h' (by assumption)
        exact ⟨df.fderiv, df.differentiableAt⟩
      · rename_i hn
        rw [ite_eq_right hn] at hy
        exact ⟨⟨hy.1.fderiv_right (Nat.cast_succ k).ge, jnorm_fderiv_le.trans hy.2⟩,
          hy.1.differentiableAt (by simp)⟩
    obtain ⟨cd, jd⟩ := ih (d.mono fun _ hy => hy.1) (flat_diff h hz).fderiv
    rw [Nat.cast_succ, contDiffAt_succ_iff_hasFDerivAt, jnorm_succ', fx, norm_zero, jd, max_self]
    exact ⟨⟨_, (d.mono fun y hy => hy.2.hasFDerivAt).exists_mem, cd⟩, rfl⟩

end

section
open scoped Ultra.JGrow

variable {k : ℕ} {b : Budget} {A : Hy ℝ} {f : Hy (ℝ × E → F)}
  {T : ℝ} {x : Hy (ℝ × E)} {x₀ : E}

public lemma huge {y : Hy ℝ} (h : Near atTop y) : Huge 0 y := by
  intro x hx
  obtain ⟨c, e⟩ := std_zero_iff.mp hx
  filter_upwards [e, h.ev (eventually_gt_atTop c)] with i e lt using e.trans_lt lt

open Real in
public lemma poly_decay {y : Hy ℝ} (h : Near atTop y) {a : ℝ} (ha : 0 < a) (T : ℝ) :
    exp (a * (T - y)) ≺[Budget.poly 0 y] 1 := by
  have ht : exp (-a * y) ≺[Budget.poly 0 y] 1 := by
    rw [(huge h).strict_poly_iff]
    intro d hd
    obtain ⟨c, e⟩ := std_zero_iff.mp hd
    filter_upwards [e, (h.map (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero c a ha)).ev
      (gt_mem_nhds zero_lt_one)] with i e lt
    rwa [e, Real.abs_exp, abs_one]
  simp_rw [mul_sub, sub_eq_add_neg, Real.exp_add, ← neg_mul]
  ugrow [ht]

public lemma pull_jet {x' : ℝ × E} (hx : Near (𝓝 x') x) (hp : Ev (0 < x.1))
    (hb : x.1 ≐[b] 1) (hf : JetAt b k A f (time T x.1, x.2)) :
    JetAt b k A (fold T f) x := by
  have ji : AllJetAt b 1 (fun y : ℝ × E => y) x := .of_near contDiffAt_id hx
  have j : AllJetAt b 1 (fun y => (time T y.1, y.2)) x := by
    unfold time
    jgrow [ji, ji.fst, ji.snd, hb]
  have p : AllJetAt b 1 (fun y => y.1⁻¹ ^ 2) x := by jgrow [ji.fst, hb]
  refine (((p k).smul ((j k).comp_left hf (.const _)) (.const _)).mono ?_).congr ?_
  · ugrow []
  filter_upwards [hp] with i hi
  filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hi)] with y hy
  rw [fold, ite_eq_left hy]

lemma pull_late {a : ℝ} (ha : 0 < a)
    (hx : Near (𝓝 ((0 : ℝ), x₀)) x) (hp : Ev (0 < x.1))
    (hf : JetAt b k (A * Real.exp (a * time T x.1)) f (time T x.1, x.2)) :
    JetAt b k (A * x.1 ^ 2) (fold T f) x := by
  have hy : Near atTop x.1⁻¹ :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hx.map continuousAt_fst, hp⟩)
  let p := Budget.poly 0 x.1⁻¹
  have hx' : x.1⁻¹ ≐[p] 1 := by
    simpa only [Real.rpow_one] using (huge hy).same_poly_rpow (.const 1)
  have hb : x.1 ≐[p] 1 := by ugrow [hx']
  have ht : Real.exp (a * time T x.1) ≺[p] 1 := poly_decay hy ha T
  rcases show p ≤ b ∨ b ≤ p from _root_.Std.Total.total .. with le | le
  · refine (pull_jet hx hp (by ugrow [hb, le]) hf).mono ?_
    ugrow [hb, ht, le]
  · have j := pull_jet hx hp hb (hf.mono_budget le)
    refine ⟨j.cd, ?_⟩
    ugrow [j.bound, hb, ht, le]

lemma extend_jet (zero : Ev (∀ y, y.1 = 0 → f y = 0))
    (reg : ∀ y : Hy (ℝ × E), Near (𝓝 ((0 : ℝ), x₀)) y → Ev (y.1 ≠ 0) →
      JetAt b k (A * y.1 ^ 2) f y)
    (hx : Near (𝓝 ((0 : ℝ), x₀)) x) :
    JetAt b k (A * x.1 ^ 2) f x := by
  by_cases hz : Ev (x.1 = 0)
  · obtain ⟨C, pos, hi⟩ := b.proper'
    have aux (y : Hy (ℝ × E)) (hy : Near (𝓝 ((0 : ℝ), x₀)) y) :
        Ev (Flat k (C * |A|) f y) := by
      by_cases e : Ev (y.1 = 0)
      · filter_upwards [zero, e] with i z h
        rw [Flat, ite_eq_left h]
        exact z y h
      have hn := ev_not.mpr e
      have j := reg y hy hn
      obtain ⟨D, ok, _, hb⟩ := j.bound
      have le : Ev (D ≤ C) := by
        by_contra h
        apply hi
        refine b.down ?_ ok
        filter_upwards [ev_not.mpr h, pos] with i h p
        exact (abs_of_pos p).le.trans ((not_le.mp h).le.trans (le_abs_self _))
      filter_upwards [j.cd, hn, hb, le] with i cd hn hb le
      rw [Flat, ite_eq_right hn, mul_assoc, ← abs_of_nonneg (sq_nonneg y.1), ← abs_mul]
      exact ⟨cd, (le_abs_self _).trans (hb.trans (mul_le_mul_of_nonneg_right le (abs_nonneg _)))⟩
    obtain ⟨p, hp, q, hq, e⟩ :=
      eventually_prod_iff.mp ((eventually_prod_near (Flat k (C * |A|) f)).mpr aux)
    apply JetAt.of_bound .zero
    filter_upwards [hp, hx.ev hq.eventually_nhds, hz] with i pi h hz
    have hh : ∀ᶠ y in 𝓝 (@x i), Flat k (C * |A|) f y := h.mono fun y qy => e pi qy
    obtain ⟨cd, j⟩ := flat_cd hh hz
    exact ⟨cd, j.le⟩
  exact reg x hx (ev_not.mpr hz)

public lemma fold_neg (hn : Ev (x.1 < 0)) :
    JetAt b k A (fold T f) x := by
  apply JetAt.zero.congr
  filter_upwards [hn] with i hi
  filter_upwards [continuousAt_fst.eventually (gt_mem_nhds hi)] with y hy
  rw [fold, ite_eq_right (not_lt_of_ge (le_of_lt hy))]

public lemma fold_tail {a : ℝ} (T : ℝ) (ha : 0 < a)
    (hf : ∀ (t : Hy ℝ), Near atBot t → ∀ (y : Hy E), Near (𝓝 x₀) y →
      JetAt b k (A * Real.exp (a * t)) f (t, y))
    (hx : Near (𝓝 ((0 : ℝ), x₀)) x) :
    JetAt b k (A * x.1 ^ 2) (fold T f) x := by
  refine extend_jet (.of_forall fun y h => ?_) ?_ hx
  · rw [fold, ite_eq_right (by simp only [h, lt_self_iff_false, not_false_eq_true])]
  · intro y hy hn
    rcases ev_or.mp (hn.mono fun h => lt_or_gt_of_ne h) with neg | pos
    · exact fold_neg neg
    exact pull_late ha hy pos (hf _ (tendsto_time.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hy.map continuousAt_fst, pos⟩)) _ (hy.map continuousAt_snd))

@[expose] public def Decays (b : Budget) (k : ℕ) (A : Hy ℝ) (f : Hy (ℝ × E → F))
    (x₀ : E) : Prop :=
  ∃ a > 0, ∀ (t : Hy ℝ), Near atBot t → ∀ (y : Hy E), Near (𝓝 x₀) y →
    JetAt b k (A * Real.exp (a * t)) f (t, y)

public section

lemma Decays.tail (hf : Decays b k A f x₀) (T : ℝ) (hx : Near (𝓝 ((0 : ℝ), x₀)) x) :
    JetAt b k (A * x.1 ^ 2) (fold T f) x := by
  obtain ⟨a, ha, h⟩ := hf
  exact fold_tail T ha h hx

lemma Decays.jet (hf : Decays b k A f x₀) (T : ℝ) (hx : Near (𝓝 ((0 : ℝ), x₀)) x) :
    JetAt b k A (fold T f) x :=
  (hf.tail T hx).mono (by ugrow [near_zero_iff.mp (hx.map continuousAt_fst)])

variable {g : ℝ × E → F}

lemma Decays.cd (hg : Decays b k A g x₀) (T : ℝ) :
    ContDiffAt ℝ k (fold T g) (0, x₀) :=
  ev_const.mp (hg.tail T (Near.const _)).cd

lemma Decays.flat (hf : Decays .base k 1 f x₀) (T : ℝ) (hx : Near (𝓝 ((0 : ℝ), x₀)) x)
    {n : ℕ} (hn : n ≤ k) :
    Near (𝓝 0) (iteratedFDeriv ℝ n (fold T f) x) := by
  rw [near_nhds_iff]
  simp only [dist_zero_right]
  ugrow [near_zero_iff.mp (hx.map continuousAt_fst), (hf.tail T hx).iter (.of_forall hn)]

lemma Decays.tends (hf : Decays .base k 1 f x₀) (hg : Decays .base k 1 g x₀) (T : ℝ) :
    TendsCAt k uf (fun i => fold T (@f i)) (fold T g) (0, x₀) := by
  refine .of_near_jet (hg.cd T) fun x hx => ⟨(hf.jet T hx).cd, fun n hn => ?_⟩
  have h : n ≤ k := by exact_mod_cast hn
  rw [tendsto_nhds_unique tendsto_const_nhds (hg.flat T (Near.const _) h).tendsto]
  exact hf.flat T hx h

end

end

end Bell
end

/-!
## Reading by compactified integral

Mechanism for both high regularity and mixed estimates. The compact arc on which
we will integrate starts at time −∞ in the original coordinates; it's
ordinary in comoving coordinates, and the would-be divergence has disappeared
into the corner term.
-/

set_option genSizeOf false

namespace Bell

open Filter Set Topology MeasureTheory intervalIntegral Bichar SmoothBranching.Frame EAlg
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

variable {a : ℕ}

@[expose] public section

def charge (T : ℝ) (J : ℝ × Phase → ℝ) (c : ℝ → Phase) (t : ℝ) :=
  ∫ b in 0..tick T t, fold T J (b, c b)

lemma tick_le {u t T : ℝ} (hu : u ≤ t) (ht : t < T) : tick T u ≤ tick T t :=
  inv_anti₀ (sub_pos.mpr ht) (sub_le_sub_left hu T)

lemma deriv_tick {t T : ℝ} (ht : t < T) : HasDerivAt (tick T) (tick T t ^ 2) t := by
  simpa only [neg_neg, one_div, tick, inv_pow] using!
    ((hasDerivAt_id' t).const_sub T).inv (sub_pos.mpr ht).ne'

structure Registers (T : ℝ) (g : Met) (s : ℝ → Slot a) (w : Sky.Vary a) (z : Sky)
    (J : ℝ × Phase → ℝ) (c : ℝ → Phase) : Prop where
  lt : z.t < T
  lives {t : ℝ} : t ≤ z.t → Lives g z.t z.phase t
  cont {t : ℝ} : t ≤ z.t → ContinuousAt (fun u => Sky.rhs g w.1 (z.atTime g u)) t
  cd {b : ℝ} : b ∈ Icc 0 (tick T z.t) → ContDiffAt ℝ 0 (fun v => fold T J (v, c v)) b
  corner {t : ℝ} : t ≤ z.t →
    HasDerivAt (fun u => Sky.corner s w.2 (z.atTime g u))
      (-Sky.rhs g w.1 (z.atTime g t) - J (t, c (tick T t))) t

end

namespace Registers

lemma prim {f : ℝ → ℝ} {a b : ℝ}
    (h : ∀ t ∈ uIcc a b, ContDiffAt ℝ 0 f t) :
    HasDerivAt (fun u => ∫ v in a..u, f v) (f b) b := by
  have h' := h _ right_mem_uIcc
  refine integral_hasDerivAt_right ?_ ?_ h'.continuousAt
  · exact ContinuousOn.intervalIntegrable fun _ ht => (h _ ht).continuousAt.continuousWithinAt
  · obtain ⟨U, hU, ho, hb⟩ := mem_nhds_iff.mp (h'.eventually (by simp))
    exact ContinuousAt.stronglyMeasurableAtFilter ho
      (fun _ ht => (show ContDiffAt ℝ 0 f _ from hU ht).continuousAt) _ hb

variable {T : ℝ} {g : Met} {s : ℝ → Slot a} {w : Sky.Vary a} {z : Sky}
  {J : ℝ × Phase → ℝ} {c : ℝ → Phase}
  (h : Registers T g s w z J c) {t : ℝ}

include h

lemma charge_zero : Tendsto (charge T J c) atBot (𝓝 0) := by
  have p := prim (a := 0) (b := 0) (fun v hv => h.cd (by
    rw [uIcc_self, mem_singleton_iff] at hv
    exact hv.symm ▸ left_mem_Icc.mpr (tick_pos h.lt).le))
  have pc := p.continuousAt.tendsto
  rw [integral_same] at pc
  exact pc.comp tendsto_tick

lemma charge_deriv (ht : t ≤ z.t) :
    HasDerivAt (charge T J c) (J (t, c (tick T t))) t := by
  have ht' := ht.trans_lt h.lt
  have hp := tick_pos ht'
  have p := prim (a := 0) (b := tick T t) (fun v hv => h.cd (by
    rw [uIcc_of_le hp.le] at hv
    exact ⟨hv.1, hv.2.trans (tick_le ht h.lt)⟩))
  have d := p.comp t (deriv_tick ht')
  rw [fold, ite_eq_left hp] at d
  dsimp only at d
  rw [time_tick, smul_eq_mul, mul_comm (_ * _), ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hp.ne',
    one_pow, one_mul] at d
  exact d

lemma int (ht : t ≤ z.t) :
    IntervalIntegrable (fun u => Sky.rhs g w.1 (z.atTime g u)) volume t z.t := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le ht]
  exact fun _ hu => (h.cont hu.2).continuousWithinAt

lemma eval (ht : t ≤ z.t) :
    (∫ u in t..z.t, Sky.rhs g w.1 (z.atTime g u)) =
      (-Sky.corner s w.2 z - charge T J c z.t) -
        (-Sky.corner s w.2 (z.atTime g t) - charge T J c t) := by
  let f u := -Sky.corner s w.2 (z.atTime g u) - charge T J c u
  have d (u) (hu : u ∈ uIcc t z.t) : HasDerivAt f (Sky.rhs g w.1 (z.atTime g u)) u := by
    rw [uIcc_of_le ht] at hu
    have hd := (h.corner hu.2).neg.sub (h.charge_deriv hu.2)
    rw [neg_sub, sub_neg_eq_add, add_comm, add_sub_cancel_right] at hd
    exact hd
  have zz : z.atTime g z.t = z := by
    rw [Sky.atTime, ray_self, Sky.ofPhase]
    simp only [Sky.phase, Sky.t, tx_sp]
  rw [integral_eq_sub_of_hasDerivAt d (h.int ht)]
  simp only [f, zz]

public theorem reads :
    Sky.Reads g s w z (-Sky.corner s w.2 z - charge T J c z.t) := by
  refine ⟨fun _ => h.lives, fun _ => h.int, ?_⟩
  rw [← add_zero (-Sky.corner s w.2 z - _)]
  refine (tendsto_const_nhds.add h.charge_zero).congr' ?_
  filter_upwards [eventually_le_atBot z.t] with t ht
  rw [h.eval ht]
  abel

public theorem reads_past [Sky.ReadAPI] (ht : t ≤ z.t) :
    Sky.Reads g s w (z.atTime g t)
      (-Sky.corner s w.2 (z.atTime g t) - charge T J c t) := by
  have d := Sky.ReadAPI.past h.reads ht
  rw [h.eval ht, sub_sub_cancel] at d
  exact d

end Registers

/-! ### Integral estimates -/

section

open Ultra

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

public lemma unit (f : ℝ → F) (u v : ℝ) :
    (∫ t in u..v, f t) = (v - u) • ∫ s in Icc (0 : ℝ) 1, f (u + (v - u) * s) := by
  rw [integral_Icc_eq_integral_Ioc, ← integral_of_le zero_le_one,
    smul_integral_comp_mul_left (fun s => f (u + s)), integral_comp_add_left,
    mul_zero, add_zero, mul_one, add_sub_cancel]

public lemma unit_mem (u v : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    u + (v - u) * s ∈ uIcc u v := by
  rw [← segment_eq_uIcc, segment_eq_image_lineMap]
  exact ⟨_, hs, by rw [AffineMap.lineMap_apply_ring]; ring⟩

variable {b : Budget} {k : ℕ} {u v : Hy (E → ℝ)} {A : Hy ℝ}
  {f : Hy (E → ℝ → F)} {x : Hy E}

/-- Jet bound through a compact interval with moving endpoints. -/
public lemma int_jet (hx : ‖x‖ ≲[b] 1) (hu : JetAt b k 1 u x) (hv : JetAt b k 1 v x)
    (hf : ∀ t : Hy ℝ, Ev (t ∈ uIcc (u x) (v x)) → JetAt b k A (Function.uncurry f) (x,t)) :
    JetAt b k A (fun y => ∫ t in u y..v y, f y t) x := by
  have j (s : Hy ℝ) (hs : Ev (s ∈ Icc 0 1)) :
      JetAt b k A (Function.uncurry (fun y r => f y (u y + (v y - u y) * r))) (x,s) := by
    have cost : ‖s‖ ≲[b] 1 :=
      (JetAt.of_compact (k := k) isCompact_Icc (fun _ _ => contDiffAt_id) hs).val
    have d := JetAt.id (k := k) (x := (x,s)) (hx.max cost)
    have p := d.fst.comp_left hu (.const _)
    have q := d.fst.comp_left hv (.const _)
    exact (d.fst.prodMk (p.add (((q.sub p).mul d.snd (.const _)).mono (by ugrow [])))).comp_left
      (hf _ (hs.mono fun h => unit_mem _ _ h)) (.const _)
  have d := JetAt.setIntegral_compact (μ := volume) (K := Icc (0 : ℝ) 1)
    (ev_const.mpr isCompact_Icc) j
  simp_rw [unit]
  exact ((hv.sub hu).smul d (.const _)).mono (by ugrow [])

public lemma int_all (hx : ‖x‖ ≲[b] 1) (hu : AllJetAt b 1 u x) (hv : AllJetAt b 1 v x)
    (hf : ∀ t : Hy ℝ, Ev (t ∈ uIcc (u x) (v x)) → AllJetAt b A (Function.uncurry f) (x,t)) :
    AllJetAt b A (fun y => ∫ t in u y..v y, f y t) x :=
  fun k => int_jet hx (hu k) (hv k) fun t ht => hf t ht k

end

end Bell

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port
