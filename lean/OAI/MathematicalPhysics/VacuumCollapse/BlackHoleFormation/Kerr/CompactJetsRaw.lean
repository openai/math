module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.CompactAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Caps
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.BillSmooth
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.Frame

/-!
# Pointwise estimates: raw recurrences
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false

noncomputable section
open scoped Extensions.Matrix

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise SmoothBranching.FastCLM
open scoped Matrix Matrix.Norms.Elementwise ContDiff Topology
sb_fix_matrix
open SmoothBranching.CEFE SmoothBranching.Ultra Filter
open C Jet

/-! ## Frame costs and raw recurrence remainders -/

@[expose] public section
open SmoothBranching
namespace Sheet

variable {d : Drum}

/-- Soft pointwise costs for the physical frame. The `diff` fields compare
with the instantaneous background frame. -/
structure FrameCost (s : Sheet d) (z : ∀ [UIdx], d.zone.Loc) (k : ℕ) (r : Hy ℝ) : Prop where
  θ : PCap z k false s.frame.θ 1
  e : PCap z k false s.frame.e 1
  Γ : PCap z k false s.frame.Γ 1
  dens : PCap z k false s.frame.dens 1
  diffθ : PCap z k true (s.frame.θ - s.kframe.θ) r
  diffe : PCap z k true (s.frame.e - s.kframe.e) r
  diffΓ : PCap z k true (s.frame.Γ - s.kframe.Γ) r

def rem (s : Sheet d) (j : ℕ) (i : Fin 4) : Jet d.zone (Tensor j) :=
  P i (s.errJ j) - bilin (pullAt j i) s.frame.θ (s.errJ (j+1)) +
    bilin (connAt j i) s.frame.Γ (s.errJ j)

end Sheet

def Ctx.rem (c : Ctx) (j : ℕ) (i : Fin 4) : Jet c.d.zone (Tensor j) :=
  P i (c.errJ j) - bilin (pullAt j i) c.s.frame.θ (c.errJ (j+1)) +
    bilin (connAt j i) c.s.frame.Γ (c.errJ j)

/-!
## Coordinate recurrence of the towers

For the actual tower this is just the definition. For the Kerr tower it holds
when differentiating the joint family at fixed parameter. The `Kj` recurrence
has one extra transport term from motion in parameter space.
-/

lemma C.pull_push_connection {j : ℕ} {θ e : Mat 4 4} (h : θ * e = 1)
    (Γ : Frm LorAlg) (w : Tensor j) (p : Frm (Tensor j)) (i : Fin 4) :
    pullAt j i θ (pushJet j e (p + connJet j Γ w)) - connAt j i Γ w = p i := by
  rw [sub_eq_iff_eq_add]
  exact congrFun (pull_pushJet h (p + connJet j Γ w)) i

namespace C.Frozen

def paramDeriv (j : ℕ) (q : Space) : V 4 →L[ℝ] Tensor j :=
  (fderiv ℝ (tower j) q).comp (ContinuousLinearMap.inl ℝ _ _)

lemma paramDeriv_cd (j : ℕ) {q : Space} (h : Reg q) :
    ContDiffAt ℝ ∞ (paramDeriv j) q :=
  (tower_cd j h).fderiv_right_succ.clm_comp contDiffAt_const

lemma tower_recurrence (j : ℕ) {q : Space} (h : Reg q) (i : Fin 4) :
    fderiv ℝ (tower j) q (0, e4 i) =
      pullAt j i (Phy.theta (raw q)) (tower (j+1) q) -
        connAt j i (Phy.gamma (raw q)) (tower j q) := by
  rw [tower_succ]
  unfold step
  rw [pull_push_connection h.phy.inv]

end C.Frozen

namespace Sheet

variable {d : Drum} (s : Sheet d)

def Kparam (j : ℕ) : Jet d.zone (V 4 →L[ℝ] Tensor j) :=
  s.phase.post (Frozen.paramDeriv j) fun y =>
    Frozen.paramDeriv_cd j (s.phase_reg y)

lemma P_J (j : ℕ) (i : Fin 4) [UIdx] (y : d.zone.Loc) :
    Jet.P i (s.J j) y =
      pullAt j i (s.frame.θ y) (s.J (j+1) y) -
      connAt j i (s.frame.Γ y) (s.J j y) :=
  (pull_push_connection (s.frame_inv y) (s.frame.Γ y) (s.J j y)
    (fun i => Jet.P i (s.J j) y) i).symm

private theorem P_Kj_chain (j : ℕ) (i : Fin 4) [UIdx] (y : d.zone.Loc) :
    Jet.P i (s.Kj j) y =
      fderiv ℝ (Frozen.tower j) (s.phase y) (Jet.P i s.p y, e4 i) := by
  let p := fun z : V 4 => s.h.p (z 0)
  let q := fun z : V 4 => (p z, z)
  have cd (z : d.zone.Loc) : ContDiffAt ℝ ∞ p z.val := s.valid.cd_param z.property
  have reg (z : d.zone.Loc) : ContDiffAt ℝ ∞ (Frozen.tower j) (q z.val) :=
    Frozen.tower_cd _ (s.phase_reg z)
  have rep : Zone.Represents (s.Kj j).run (Frozen.tower j ∘ q) :=
    ⟨fun z => (reg z).comp z.val ((cd z).prodMk contDiffAt_id), fun _ => rfl⟩
  have dp := ((cd y).differentiableAt (by simp)).hasFDerivAt
  have dq : HasFDerivAt q _ y.val := dp.prodMk (hasFDerivAt_id _)
  have dw := ((reg y).differentiableAt (by simp)).hasFDerivAt.comp y.val dq
  rw [← (rep.P i).eq y, ← (s.represents_p.P i).eq y]
  unfold pd
  rw [dw.fderiv]
  rfl

lemma P_Kj (j : ℕ) (i : Fin 4) [UIdx] (y : d.zone.Loc) :
    Jet.P i (s.Kj j) y =
      pullAt j i (s.kframe.θ y) (s.Kj (j+1) y) -
      connAt j i (s.kframe.Γ y) (s.Kj j y) +
      s.Kparam j y (Jet.P i s.p y) := by
  have v : (Jet.P i s.p y, e4 i) = (0, e4 i) + (Jet.P i s.p y, 0) := by
    rw [Prod.mk_add_mk, zero_add, add_zero]
  rw [P_Kj_chain, v, map_add, Frozen.tower_recurrence j (s.phase_reg y)]
  rfl

end Sheet

/-!
## Soft bounds and stationary composition

Internal estimates for the raw recurrence and jet identities.
Here we prepare estimates for pairs of bounded smooth fields (in particular,
the two backgrounds). `Close` expresses closeness up to some derivative order
at a point; it's stable under smooth maps near a common shadow.
-/

namespace C.Price
open scoped SmoothBranching.PolyFamily
section
section

variable {z : Zone} {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

structure Close (y : ∀ [UIdx], z.Loc) (k : ℕ) (b : Bool) (r : Hy ℝ)
    (u v : Jet z E) : Prop where
  left : PCap y k false u 1
  right : PCap y k false v 1
  sub : PCap y k b (u - v) r

variable {y : ∀ [UIdx], z.Loc} {k : ℕ} {b : Bool} {r : Hy ℝ} {u v : Jet z E}

lemma Close.mono (h : Close y k b r u v) {j : ℕ} (hj : j ≤ k) : Close y j b r u v :=
  ⟨h.left.mono hj, h.right.mono hj, h.sub.mono hj⟩

lemma Close.bound (h : Close y k b r u v) : Close y k false r u v :=
  ⟨h.left, h.right, h.sub.bound⟩

lemma Close.post [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (h : Close y k b r u v) {q : E}
    (hu : Near (𝓝 q) (u y)) (hv : Near (𝓝 q) (v y))
    (g : E → F) (cd : ∀ᶠ p in 𝓝 q, ContDiffAt ℝ ∞ g p) {f t : Jet z F}
    (hf : ∀ [UIdx] (x : z.Loc), f x = g (u x))
    (ht : ∀ [UIdx] (x : z.Loc), t x = g (v x)) :
    Close y k b r f t := by
  let := FiniteDimensional.complete ℝ F
  have a : Ev (∀ᶠ x in 𝓝 y, f x = g (u x)) :=
    Ev.of_forall (Filter.Eventually.of_forall hf)
  have b : Ev (∀ᶠ x in 𝓝 y, t x = g (v x)) :=
    Ev.of_forall (Filter.Eventually.of_forall ht)
  exact ⟨h.left.local_post hu cd a, h.right.local_post hv cd b,
    h.left.local_post_sub h.right h.sub hu hv cd cd a b⟩

end

lemma near_zero {E : Type} [NormedAddCommGroup E] {x : Hy E} (h : ‖x‖ ≺₀ 1) :
    Near (𝓝 0) x := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  show Ev (dist x 0 < ε)
  refine (h (half_pos hε)).mono fun h => ?_
  rw [dist_zero_right]
  rw [abs_norm, abs_one, mul_one] at h
  exact h.trans_lt (half_lt_self hε)

/-! #### Parameters -/

variable {c : Ctx} {y : ∀ [UIdx], c.d.zone.Loc} {r : Hy ℝ}

lemma scale (c : Ctx) (r : Hy ℝ) : c.ε * r ≲ r := by
  simpa only [one_mul] using c.tiny.bound.mul (Bound.refl r)

lemma P_param₂ (h : c.Tame y r) (k : ℕ) (i : Fin 4) :
    PCap y k true (P i c.s'.p) r := by
  have hp := h.cost'.pos i k
  change PCap y k true (D _ (c.s'.p - const _ c.s'.ref)) r at hp
  rwa [D_sub, D_const, sub_zero] at hp

lemma P_param_diff (h : c.Tame y r) (k : ℕ) (i : Fin 4) :
    PCap y k true (P i c.s.p - P i c.s'.p) (c.ε * r) := by
  unfold P
  rw [← D_sub, ← c.err_p]
  exact h.cost.pos i k

lemma param₂ (h : c.Tame y r) (k : ℕ) : PCap y k true c.s'.p 1 :=
  Cap.mono (Cap.step h.p' (fun i => P_param₂ h.one k i)) k.le_succ

lemma param_diff (h : c.Tame y r) (k : ℕ) :
    PCap y k true (c.s.p - c.s'.p) c.ε := by
  rw [← c.err_p]
  exact Cap.mono (Cap.step h.delta (fun i => h.unit.pos i k)) k.le_succ

lemma param (h : c.Tame y r) (k : ℕ) : PCap y k true c.s.p 1 :=
  sub_add_cancel c.s.p c.s'.p ▸
    ((param_diff h k).trans c.tiny.bound).add (param₂ h k)

lemma P_param (h : c.Tame y r) (k : ℕ) (i : Fin 4) :
    PCap y k true (P i c.s.p) r :=
  sub_add_cancel (P i c.s.p) (P i c.s'.p) ▸
    ((P_param_diff h k i).trans (scale c _)).add (P_param₂ h k i)

/-! #### The bounded argument of stationary families -/

def short {d : Drum} (s : Sheet d) : Jet d.zone Frozen.Space :=
  s.p.pair (base d.zone)

def center {d : Drum} (y : ∀ [UIdx], d.zone.Loc) : Frozen.Space :=
  (0, d.baseLim y)

lemma short_close (h : c.Tame y r) (k : ℕ) :
    Close y k true c.ε (short c.s) (short c.s') where
  left := (param h k).bound.pair (base_pCap y k)
  right := (param₂ h k).bound.pair (base_pCap y k)
  sub := by
    have e : short c.s - short c.s' = (c.s.p - c.s'.p).pair 0 := by
      refine Jet.ext fun x => Prod.ext rfl ?_
      exact sub_self (base c.d.zone x)
    rw [e]
    exact (param_diff h k).pair Cap.zero

lemma near_short (h : c.Tame y r) : Near (𝓝 (center y)) (short c.s y) :=
  (near_zero (param h 0).val).prodMk (c.d.near_baseLim y)

lemma near_short₂ (h : c.Tame y r) : Near (𝓝 (center y)) (short c.s' y) :=
  (near_zero (param₂ h 0).val).prodMk (c.d.near_baseLim y)

lemma regular (h : c.Tame y r) : ∀ᶠ p in 𝓝 (center y), Frozen.Reg p := by
  have xpos : 0 < x (center y).2 := c.d.x_baseLim_pos y h.far
  have hp : ‖(center y).1‖ < 1/100 := Model.zero_small
  have hz : x (center y).2 ∈ Model.band :=
    ⟨lt_trans (by norm_num) xpos, (c.d.x_baseLim_le y).trans_lt (by norm_num)⟩
  filter_upwards [
    (@continuous_fst (V 4) (V 4) _ _).norm.continuousAt.eventually (gt_mem_nhds hp),
    continuous_snd.continuousAt.eventually (Model.band_mem_nhds hz),
    (continuous_x.comp continuous_snd).continuousAt.eventually (lt_mem_nhds xpos)]
    with q hq hband hpos
  exact ⟨Model.contDiffAt_raw_joint hq hband, Model.det_raw hq hband, ne_of_gt hpos⟩

lemma raw_short {d : Drum} (s : Sheet d) [UIdx] (z : d.zone.Loc) :
    s.model z = Frozen.raw (short s z) :=
  Model.raw_eq_of_sp_eq (s.p z) (sp_tx 0 (sp z.val)).symm

lemma stationary {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (h : c.Tame y r) (k : ℕ) (g : Frozen.Space → E)
    (cd : ∀ q, Frozen.Reg q → ContDiffAt ℝ ∞ g q)
    {f : Sheet c.d → Jet c.d.zone E}
    (eq : ∀ s, ∀ [UIdx] (z : c.d.zone.Loc), f s z = g (short s z)) :
    Close y k false c.ε (f c.s) (f c.s') :=
  ((short_close h k).post (near_short h) (near_short₂ h) g
    ((regular h).mono cd) (eq _) (eq _)).bound

/-! #### Stationarity of the frozen tower -/

open C.Frozen

private def Static {E : Type} (f : Space → E) : Prop :=
  ∀ q p, q.1 = p.1 → sp q.2 = sp p.2 → f q = f p

private lemma Static.diff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space → E} (h : Static f) : Static (fderiv ℝ f) := by
  intro q p h₁ h₂
  have eq : (fun z => f (z + (q-p))) = f := by
    funext z
    apply h
    · simp [h₁]
    · simp [sp_add, sp_sub, h₂]
  have := congrArg (fun g => fderiv ℝ g p) eq
  rwa [fderiv_comp_add_right, add_sub_cancel] at this

private lemma tower_static (j : ℕ) : Static (tower j) := by
  have hr : Static raw := by
    rintro ⟨q,z⟩ ⟨p,v⟩ (h : q=p) h₂
    subst p
    exact Model.raw_eq_of_sp_eq q h₂
  induction j with
  | zero =>
      intro q p h₁ h₂
      rw [tower_zero, tower_zero, hr q p h₁ h₂]
  | succ j ih =>
      intro q p h₁ h₂
      rw [tower_succ, tower_succ]
      unfold step
      rw [hr q p h₁ h₂, ih q p h₁ h₂, ih.diff q p h₁ h₂]

lemma stationary_Kj (h : c.Tame y r) (j k : ℕ) :
    Close y k false c.ε (c.s.Kj j) (c.s'.Kj j) :=
  stationary h k (tower j) (fun _ => tower_cd j) (f := (·.Kj j))
    (fun s _ z => tower_static j (s.phase z) (short s z) rfl (sp_tx 0 (sp z.val)).symm)

lemma stationary_Kparam (h : c.Tame y r) (j k : ℕ) :
    Close y k false c.ε (c.s.Kparam j) (c.s'.Kparam j) := by
  refine stationary h k (paramDeriv j) (fun _ => paramDeriv_cd j) (f := (·.Kparam j)) ?_
  intro s _ z
  change paramDeriv j (s.phase z) = _
  unfold paramDeriv
  rw [(tower_static j).diff (s.phase z) (short s z) rfl (sp_tx 0 (sp z.val)).symm]

end

/-!
## Prices for the remainder in differencing a product

Here is the common calculation for connection errors and quadratic
curvature commutator errors. For a product of fields `u`,`v` over the four
worlds, single out the term

```
u(A1) times δv,
```

where δ denotes the four-way difference. We give conditions for the remainder
of δ(product) to have the desired price (e.g. be negligible). They involve
prices for both fields on the background and second solutions, and
on δu only.
-/

section

structure Rect (z : Zone) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  a₁ : Jet z E
  k₁ : Jet z E
  a₂ : Jet z E
  k₂ : Jet z E

variable {z : Zone}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

namespace Rect

def e₂ (u : Rect z E) := u.a₂ - u.k₂

def δ (u : Rect z E) := (u.a₁ - u.k₁) - u.e₂

def prod (B : E →L[ℝ] F →L[ℝ] G) (u : Rect z E) (v : Rect z F) : Rect z G :=
  ⟨bilin B u.a₁ v.a₁, bilin B u.k₁ v.k₁, bilin B u.a₂ v.a₂, bilin B u.k₂ v.k₂⟩

lemma δ_prod (B : E →L[ℝ] F →L[ℝ] G) (u : Rect z E) (v : Rect z F) :
    (prod B u v).δ - bilin B u.a₁ v.δ =
      bilin B u.δ (v.k₁ + v.e₂) +
        bilin B (u.k₁ - u.k₂) v.e₂ +
        bilin B u.e₂ (v.k₁ - v.k₂) := by
  refine Jet.ext fun y => ?_
  simp only [δ, prod, e₂, run_sub, run_add, run_bilin, map_sub, sub_apply, map_add]
  abel

lemma e₂_prod (B : E →L[ℝ] F →L[ℝ] G) (u : Rect z E) (v : Rect z F) :
    (prod B u v).e₂ - bilin B u.a₂ v.e₂ = bilin B u.e₂ v.k₂ := by
  refine Jet.ext fun y => ?_
  simp only [prod, e₂, run_sub, run_bilin, map_sub, sub_apply]
  abel

end Rect

structure Paid (c : Ctx) (y : ∀ [UIdx], c.d.zone.Loc) (k : ℕ) (r : Hy ℝ)
    (u : Rect c.d.zone E) : Prop where
  ref : Close y k false c.ε u.k₁ u.k₂
  second : PCap y k true u.e₂ r
  unit : PCap y k true u.e₂ 1

variable {c : Ctx} {y : ∀ [UIdx], c.d.zone.Loc} {r : Hy ℝ} {k : ℕ} {b : Bool}
  {u : Rect c.d.zone E} {v : Rect c.d.zone F}

lemma Paid.mono (h : Paid c y k r u) {j : ℕ} (hj : j ≤ k) :
    Paid c y j r u :=
  ⟨h.ref.mono hj, h.second.mono hj, h.unit.mono hj⟩

lemma Paid.δ_prod (hu : Paid c y k r u) (hv : Paid c y k r v)
    (hd : PCap y k b u.δ (c.ε * r)) (B : E →L[ℝ] F →L[ℝ] G) :
    PCap y k b ((u.prod B v).δ - bilin B u.a₁ v.δ) (c.ε * r) := by
  rw [Rect.δ_prod]
  refine Cap.add (Cap.add ?_ ?_) ?_
  · simpa only [mul_one, Bool.or_false] using
      hd.bilin B (hv.ref.left.add hv.unit.bound)
  · exact Cap.of_little (hu.ref.sub.bilin B hv.second)
  · apply Cap.of_little
    simpa only [mul_comm, Bool.or_false] using hu.second.bilin B hv.ref.sub

-- Does not require a price on v(A₂).

lemma Paid.e₂_prod (hu : Paid c y k r u) (hv : PCap y k false v.k₂ 1)
    (B : E →L[ℝ] F →L[ℝ] G) :
    PCap y k true ((u.prod B v).e₂ - bilin B u.a₂ v.e₂) r := by
  rw [Rect.e₂_prod]
  simpa only [mul_one, Bool.or_false] using hu.second.bilin B hv

lemma Paid.close₂ (h : Paid c y k r u) : Close y k true r u.a₂ u.k₂ where
  right := h.ref.right
  sub := h.second
  left := by
    have e : u.a₂ = u.e₂ + u.k₂ := (sub_add_cancel _ _).symm
    rw [e]
    exact h.unit.bound.add h.ref.right

lemma Paid.close₁ (h : Paid c y k r u)
    (hd : PCap y k true u.δ (c.ε * r))
    (hd' : PCap y k true u.δ (c.ε * 1)) :
    Close y k true r u.a₁ u.k₁ := by
  have e : u.a₁ - u.k₁ = u.δ + u.e₂ := (sub_add_cancel _ _).symm
  have e' : u.a₁ = u.δ + u.e₂ + u.k₁ := sub_eq_iff_eq_add.mp e
  refine ⟨?_, h.ref.left, ?_⟩
  · rw [e']
    exact ((hd'.trans (scale c 1)).add h.unit).bound.add h.ref.left
  · rw [e]
    exact (hd.trans (scale c r)).add h.second

lemma Paid.high (h : Paid c y k r u)
    (hd : PCap y k false u.δ (c.ε * r)) :
    PCap y k false u.a₁ (1 + |c.ε * r|) := by
  have h₁ : 1 ≲ 1 + |c.ε * r| :=
    Bound.of_le (Ev.of_forall zero_le_one) (Ev.of_forall (le_add_of_nonneg_right (abs_nonneg _)))
  have h₂ : c.ε * r ≲ 1 + |c.ε * r| :=
    Bound.of_abs_le (Ev.of_forall ((le_add_of_nonneg_left zero_le_one).trans (le_abs_self _)))
  have e : u.a₁ = u.δ + u.e₂ + u.k₁ := sub_eq_iff_eq_add.mp (sub_add_cancel _ _).symm
  rw [e]
  exact ((hd.trans h₂).add (h.unit.bound.trans h₁)).add (h.ref.left.trans h₁)

end

def JR (c : Ctx) (j : ℕ) : Rect c.d.zone (Tensor j) :=
  ⟨c.s.J j, c.s.Kj j, c.s'.J j, c.s'.Kj j⟩

/-!
### Prices for physical frame fields

At fixed scale tractor the coframe and Lorentz connection depend linearly on
the Cartan connection. This makes it easy to avoid derivative losses when
pricing frame errors; the coefficients in this map depend only on the spatial
coordinate.
-/

def θR (c : Ctx) : Rect c.d.zone (Mat 4 4) :=
  ⟨c.s.frame.θ, c.s.kframe.θ, c.s'.frame.θ, c.s'.kframe.θ⟩

def ΓR (c : Ctx) : Rect c.d.zone (Frm LorAlg) :=
  ⟨c.s.frame.Γ, c.s.kframe.Γ, c.s'.frame.Γ, c.s'.kframe.Γ⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {c : Ctx} {y : ∀ [UIdx], c.d.zone.Loc} {r : Hy ℝ}

structure Signal (c : Ctx) (y : ∀ [UIdx], c.d.zone.Loc) (r : Hy ℝ) (u : Rect c.d.zone E) :
    Prop where
  paid : Paid c y (c.N + 5) r u
  response {k : ℕ} {b : Bool} {s : Hy ℝ} :
    PCap y k b c.err.a s → PCap y k b u.δ s

private lemma signal_of_linear [FiniteDimensional ℝ E] (h : c.Tame y r)
    (a t : Sheet c.d → Jet c.d.zone E) (g : Raw → E)
    (gd : ∀ r, Phy.Reg r → ContDiffAt ℝ ∞ g r)
    (kerr : ∀ s, ∀ [UIdx] (z : c.d.zone.Loc), t s z = g (s.model z))
    (L : Tcr → (Frm TAlg →L[ℝ] E))
    (ld : ∀ I, I.Ω ≠ 0 → ContDiffAt ℝ ∞ L I)
    (lin : ∀ s, ∀ [UIdx] (z : c.d.zone.Loc),
      a s z - t s z = L (s.model z).I (s.err.a z)) :
    Signal c y r ⟨a c.s, t c.s, a c.s', t c.s'⟩ := by
  have ref : Close y (c.N + 5) false c.ε (t c.s) (t c.s') :=
    stationary h _ (g ∘ Frozen.raw)
      (fun q hq => (gd _ hq.phy).comp q hq.cd)
      (fun s _ z => (kerr s z).trans (congrArg _ (raw_short s z)))
  have ltd (w : Raw) (hw : Phy.Reg w) :
      ContDiffAt ℝ ∞ (fun w : Raw => L w.I) w :=
    (ld _ hw.omega).fun_comp w contDiff_fst.contDiffAt
  let coeff (s : Sheet c.d) :=
    s.model.post (fun w => L w.I) fun z => ltd _ (s.phyReg_model z)

  let u : Rect _ E := ⟨a c.s, t c.s, a c.s', t c.s'⟩
  change Signal c y r u
  have pay {k b m} {v} (hv : PCap y k b v m) :
      PCap y k b ((coeff c.s').ap v) m := by
    have cost := stationary h k (fun q => L (Frozen.raw q).I)
      (fun q hq => (ltd _ hq.phy).fun_comp q hq.cd) (f := coeff)
      (fun s _ z => congrArg (fun w : Raw => L w.I) (raw_short s z))
    simpa only [one_mul, Bool.false_or] using cost.right.ap hv
  have eu : u.e₂ = (coeff c.s').ap c.s'.err.a :=
    Jet.ext fun z => lin _ z
  have ed : u.δ = (coeff c.s').ap c.err.a := by
    refine Jet.ext fun z => ?_
    change (a c.s z - t c.s z) - (a c.s' z - t c.s' z) =
      L (c.s'.model z).I (c.s.err.a z - c.s'.err.a z)
    rw [lin, lin, map_sub, c.s.I_model, c.s'.I_model]
  refine ⟨⟨ref, ?_, ?_⟩, ?_⟩
  · rw [eu]; exact pay h.cost'.a
  · rw [eu]; exact pay h.unit'.a
  · intro k b m hv; rw [ed]; exact pay hv

lemma signal_θ (h : c.Tame y r) : Signal c y r (θR c) := by
  refine signal_of_linear h (·.frame.θ) (·.kframe.θ) Phy.theta
    (fun _ => Phy.theta_cd) (fun s _ => s.kframe_θ)
    Phy.θLin (fun _ => Phy.θLin_cd) ?_
  intro s _ z
  rw [s.frame_θ, s.kframe_θ, Phy.theta_eq, Phy.theta_eq, s.err_a, map_sub,
    s.I, s.I_model]

lemma signal_Γ (h : c.Tame y r) : Signal c y r (ΓR c) := by
  refine signal_of_linear h (·.frame.Γ) (·.kframe.Γ) Phy.gamma
    (fun _ => Phy.gamma_cd) (fun s _ => s.kframe_Γ)
    Phy.ΓLin (fun _ => Phy.ΓLin_cd) ?_
  intro s _ z
  rw [s.frame_Γ, s.kframe_Γ, Phy.gamma_eq, Phy.gamma_eq, s.err_a, map_sub,
    s.I, s.I_model]

lemma Signal.close_low (h : c.Tame y r) {u : Rect c.d.zone E} (s : Signal c y r u) :
    Close y (c.N - 25) true r u.a₁ u.k₁ :=
  (s.paid.mono (by omega)).close₁ (s.response h.cost.a) (s.response h.one.cost.a)

private lemma finishFrame {k : ℕ} (h : c.Tame y r) (s : Sheet c.d)
    (hs : Near (𝓝 (center y)) (short s y))
    (θ : Close y k true r s.frame.θ s.kframe.θ)
    (unit : Close y k true 1 s.frame.θ s.kframe.θ)
    (Γ : Close y k true r s.frame.Γ s.kframe.Γ) :
    s.FrameCost y k r := by
  let w := Frozen.raw (center y)
  have reg := (regular h).self_of_nhds
  have nk : Near (𝓝 (Phy.theta w)) (s.kframe.θ y) := by
    refine ((hs.map_nhds reg.cd.continuousAt).map_nhds
      (Phy.theta_cd reg.phy).continuousAt).congr ?_
    exact Ev.of_forall (congrArg Phy.theta (raw_short s y).symm)
  have na : Near (𝓝 (Phy.theta w)) (s.frame.θ y) := by
    have diff : Near (𝓝 0) (s.frame.θ y - s.kframe.θ y) := near_zero unit.sub.val
    simpa only [Pi.add_apply, zero_add, sub_add_cancel] using
      (diff.prodMk nk).map_nhds (continuous_fst.add continuous_snd).continuousAt
  have nz : ∀ᶠ A in 𝓝 (Phy.theta w), A.det ≠ 0 := by
    have ct : Continuous (Matrix.det : Mat 4 4 → ℝ) := by poly_fam
    exact ct.continuousAt.eventually_ne reg.phy.theta_det
  have e : Close y k true r s.frame.e s.kframe.e := by
    refine θ.post na nk (·⁻¹) (nz.mono fun A ha => ?_) (fun _ => rfl) (fun _ => rfl)
    poly_fam
    exact ha
  have v : Close y k true r s.frame.dens s.kframe.dens :=
    θ.post na nk vol (nz.mono Phy.vol_cd) (fun _ => rfl) (fun _ => rfl)
  exact ⟨θ.left, e.left, Γ.left, v.left, θ.sub, e.sub, Γ.sub⟩

lemma frame (h : c.Tame y r) : c.s.FrameCost y (c.N - 25) r :=
  finishFrame h c.s (near_short h) ((signal_θ h).close_low h)
    ((signal_θ h.one).close_low h.one) ((signal_Γ h).close_low h)

lemma frame' (h : c.Tame y r) : c.s'.FrameCost y (c.N + 5) r :=
  finishFrame h c.s' (near_short₂ h) (signal_θ h).paid.close₂
    (signal_θ h.one).paid.close₂ (signal_Γ h).paid.close₂

end C.Price
end

/-!
## Prices in the raw (unscaled) recurrence

These are pointwise results assuming soft control (`Ctx.Tame`). To price
the coordinate recurrence remainder to high derivative order `k`, we also
need estimates to order `k` on the differenced Cartan connection, and on
**second** solution curvature errors. The conversion argument uses these
results first for the second solution alone (the `rem'` estimate) and then
for the four-way difference. This order avoids any need to bootstrap
uncontrolled curvature derivatives.
-/

namespace C.Price

/-! Subtract the coordinate recurrences and isolate principal terms before
taking derivatives for estimates. We need this subtraction twice: on the
second solution vs its background, and on the four-way difference. -/

private def drift {d : Drum} (s : Sheet d) (j : ℕ) (i : Fin 4) : Jet d.zone (Tensor j) :=
  (s.Kparam j).ap (P i s.p)

private lemma P_err {d : Drum} (s : Sheet d) (j : ℕ) (i : Fin 4) :
    P i (s.errJ j) =
      (bilin (pullAt j i) s.frame.θ (s.J (j+1)) -
        bilin (pullAt j i) s.kframe.θ (s.Kj (j+1))) -
      (bilin (connAt j i) s.frame.Γ (s.J j) -
        bilin (connAt j i) s.kframe.Γ (s.Kj j)) -
      drift s j i := by
  have e : P i (s.errJ j) = P i (s.J j) - P i (s.Kj j) := D_sub ..
  rw [e]
  refine Jet.ext fun y => ?_
  simp only [drift, run_sub, run_bilin, run_ap, Sheet.P_J, Sheet.P_Kj]
  abel

private lemma e₂_rem (c : Ctx) (j : ℕ) (i : Fin 4) :
    c.s'.rem j i =
      (((θR c).prod (pullAt j i) (JR c (j+1))).e₂ -
        bilin (pullAt j i) c.s'.frame.θ (c.s'.errJ (j+1))) -
      (((ΓR c).prod (connAt j i) (JR c j)).e₂ -
        bilin (connAt j i) c.s'.frame.Γ (c.s'.errJ j)) -
      drift c.s' j i := by
  rw [Sheet.rem, P_err]
  simp only [Rect.e₂, Rect.prod, θR, ΓR, JR]
  abel

private lemma δ_rem (c : Ctx) (j : ℕ) (i : Fin 4) :
    c.rem j i =
      (((θR c).prod (pullAt j i) (JR c (j+1))).δ -
        bilin (pullAt j i) c.s.frame.θ (c.errJ (j+1))) -
      (((ΓR c).prod (connAt j i) (JR c j)).δ -
        bilin (connAt j i) c.s.frame.Γ (c.errJ j)) -
      (drift c.s j i - drift c.s' j i) := by
  have e : P i (c.errJ j) = P i (c.s.errJ j) - P i (c.s'.errJ j) := D_sub ..
  rw [Ctx.rem, e, P_err, P_err]
  simp only [Rect.δ, Rect.e₂, Rect.prod, θR, ΓR, JR]
  abel

variable {c : Ctx} {z : ∀ [UIdx], c.d.zone.Loc} {r : Hy ℝ}

private lemma drift₂ (h : c.Tame z r) (j k : ℕ) (i : Fin 4) :
    PCap z k true (drift c.s' j i) r := by
  unfold drift
  simpa only [one_mul, Bool.false_or] using
    (stationary_Kparam h j k).right.ap (P_param₂ h k i)

private lemma drift_diff (h : c.Tame z r) (j k : ℕ) (i : Fin 4) :
    PCap z k true (drift c.s j i - drift c.s' j i) (c.ε * r) := by
  have e : drift c.s j i - drift c.s' j i =
      (c.s.Kparam j).ap (P i c.s.p - P i c.s'.p) +
      (c.s.Kparam j - c.s'.Kparam j).ap (P i c.s'.p) := by
    refine Jet.ext fun y => ?_
    simp only [drift, run_sub, run_add, run_ap, map_sub, sub_apply]
    abel
  have a := stationary_Kparam h j k
  rw [e]
  refine Cap.add ?_ (a.sub.ap (P_param₂ h k i))
  simpa only [one_mul, Bool.false_or] using a.left.ap (P_param_diff h k i)

end C.Price

public lemma Ctx.rate_norm_le_one (c : Ctx) (l : Level) [UIdx] (z : c.d.zone.Loc) :
    ‖c.rate l z‖ ≤ 1 := by
  have ht : 0 ≤ z.val 0 := z.2.1.1
  have hd : 0 < 1 + z.val 0 := add_pos_of_pos_of_nonneg one_pos ht
  change |l.expo / 2 / (1 + z.val 0)| ≤ 1
  rw [abs_of_nonneg (div_nonneg (div_nonneg l.expo_nonneg zero_le_two) hd.le),
    div_le_one hd]
  linarith only [l.expo_le, ht]

namespace Ctx.Tame

open C.Price

public section

variable {c : Ctx} {z : ∀ [UIdx], c.d.zone.Loc} {r : Hy ℝ}

theorem param (h : c.Tame z r) (k : ℕ) :
    PCap z k true c.s.p 1 := Price.param h k

theorem P_param (h : c.Tame z r) (k : ℕ) (i : Fin 4) :
    PCap z k true (P i c.s.p) r := Price.P_param h k i

theorem frame (h : c.Tame z r) :
    c.s.FrameCost z (c.N-25) r := Price.frame h

theorem frame' (h : c.Tame z r) :
    c.s'.FrameCost z (c.N+5) r := Price.frame' h

theorem θ_high (h : c.Tame z r) {k : ℕ} (hk : k ≤ c.N + 5)
    (ha : PCap z k false c.err.a (c.ε * r)) :
    PCap z k false c.s.frame.θ (1 + |c.ε * r|) :=
  ((signal_θ h).paid.mono hk).high ((signal_θ h).response ha)

theorem Γ_high (h : c.Tame z r) {k : ℕ} (hk : k ≤ c.N + 5)
    (ha : PCap z k false c.err.a (c.ε * r)) :
    PCap z k false c.s.frame.Γ (1 + |c.ε * r|) :=
  ((signal_Γ h).paid.mono hk).high ((signal_Γ h).response ha)

theorem wt (h : c.Tame z r) (l : Level) :
    ‖c.wt l z‖ ≲ 1 := by
  refine Bound.trans ?_ h.frame.e.val
  refine Bound.of_le (Ev.of_forall (norm_nonneg _)) (Ev.of_forall ?_)
  intro
  change ‖c.rate l z • c.s.frame.e z 0‖ ≤ _
  rw [norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (c.rate_norm_le_one l z)).trans
    (norm_le_pi_norm _ 0)

/-- Raw recurrence remainder for the second solution. -/
theorem rem' (h : c.Tame z r) (j : ℕ) (i : Fin 4) :
    PCap z (c.N+5) true (c.s'.rem j i) r := by
  rw [e₂_rem]
  refine Cap.sub (Cap.sub ?_ ?_) (drift₂ h _ _ _)
  · exact (signal_θ h).paid.e₂_prod (v := JR c (j+1)) (stationary_Kj h _ _).right _
  · exact (signal_Γ h).paid.e₂_prod (v := JR c j) (stationary_Kj h _ _).right _

/-- Raw recurrence remainder for the four-way difference. The order
`k` of the needed gauge estimates doesn't include the tower level `j`;
in particular at high curvature orders only low gauge estimates are used
to control the low derivatives of the remainder. -/
theorem rem (h : c.Tame z r) {j k : ℕ} {b : Bool} (hk : k ≤ c.N + 5)
    (ha : PCap z k b c.err.a (c.ε * r))
    (hj : PCap z k true (c.s'.errJ j) r)
    (hj1 : PCap z k true (c.s'.errJ j) 1)
    (hs : PCap z k true (c.s'.errJ (j+1)) r)
    (hs1 : PCap z k true (c.s'.errJ (j+1)) 1)
    (i : Fin 4) :
    PCap z k b (c.rem j i) (c.ε * r) := by
  have up : Paid c z k r (JR c (j+1)) := ⟨stationary_Kj h _ _, hs, hs1⟩
  have low : Paid c z k r (JR c j) := ⟨stationary_Kj h _ _, hj, hj1⟩
  rw [δ_rem]
  refine Cap.sub (Cap.sub ?_ ?_) (drift_diff h _ _ _).of_little
  · exact ((signal_θ h).paid.mono hk).δ_prod up ((signal_θ h).response ha) _
  · exact ((signal_Γ h).paid.mono hk).δ_prod low ((signal_Γ h).response ha) _

end
end Ctx.Tame

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
