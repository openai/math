module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.D.Session
import OAI.MathematicalPhysics.NewtonianGravity.Two.D.Impulse
import OAI.MathematicalPhysics.NewtonianGravity.Two.Pass
import OAI.MathematicalPhysics.NewtonianGravity.Trop.Tactic
import OAI.MathematicalPhysics.NewtonianGravity.Two.D.Force.Scripts
import OAI.MathematicalPhysics.NewtonianGravity.Chains
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.D.Period

open Symp Metric Set Filter
open scoped Topology ContDiff
open scoped OAI.MathematicalPhysics.NewtonianGravity.Two.Fast

open Force

structure Event (p : Program) extends Trial where
  s : Setting
  m : Force.Model
  θ₀ : ℝ

variable {p : Program}

namespace Event

structure Ready (e : Event p) (r : ℕ) (buf cap : ℝ) : Prop
    extends e.toTrial.Good r p buf cap e.s e.m e.θ₀ where
  model : e.m.Works r p e.s
  precision : 2 ≤ e.s.N

variable (e : Event p)

/-- Fixed normal scale. -/
def α := e.d * p.sigma e.s

/-- Section using the full spatial dimension. -/
def sec := e.w.token.slice .space

/-- Fixed chart into the section, in depth coordinates. -/
def put (z : Space) : PC 3 :=
  e.w.coords (pcJoin (e.A z.1) (e.α • z.2))

def get (x : PC 3) : Space :=
  let z := pcSplit (e.w.coords.symm x)
  (e.A.symm z.1, e.α⁻¹ • z.2)

/-- One period. -/
def engine : Engine where
  through := e.get ∘ e.sec.step^[e.m.T] ∘ e.put
  dom := e.put ⁻¹' e.sec.dom e.m.T
  θ := e.w.θ
  ε := e.w.ε
  a := e.w.a

namespace Ready

variable {e} {r : ℕ} {buf cap : ℝ} (h : e.Ready r buf cap)
include h

lemma α_pos : 0 < e.α := mul_pos h.d_pos (p.sigma_pos _)

lemma ε_pos : 0 < e.w.ε := (Real.exp_pos _).trans_le h.valid.bounds.lower

lemma ε_le : e.w.ε ≤ (e.s.N ^ 2000)⁻¹ := h.valid.bounds.upper.trans h.err

lemma sec : e.sec.Valid := h.valid.valid.slice _

lemma get_put (z : Space) : e.get (e.put z) = z := by
  simp only [get, put, Equiv.symm_apply_apply, pcSplit_join,
    inv_smul_smul₀ h.α_pos.ne', Prod.mk.eta]

lemma put_get (x : PC 3) : e.put (e.get x) = x := by
  simp only [put, get, Equiv.apply_symm_apply, smul_inv_smul₀ h.α_pos.ne', pcJoin_split]

def equiv : Space ≃ PC 3 :=
  ⟨e.put, e.get, h.get_put, h.put_get⟩

lemma goes (z : Space) (hz : z ∈ e.engine.dom) :
    e.sec.Goes e.m.T (e.put z) (e.put (e.engine.through z)) :=
  ⟨hz, (h.put_get _).symm⟩

lemma intertwine (n : ℕ) (z : Space) :
    e.sec.step^[n * e.m.T] (e.put z) = e.put (e.engine.through^[n] z) := by
  induction n generalizing z with
  | zero => rw [zero_mul]; rfl
  | succ n ih =>
    rw [Nat.succ_mul, Function.iterate_add_apply, Function.iterate_succ_apply, ← ih]
    exact congrArg _ (h.put_get _).symm

lemma play_dom {n : ℕ} {z : Space} (hn : 0 < n)
    (hd : ∀ i < n, e.engine.through^[i] z ∈ e.engine.dom) :
    e.put z ∈ e.sec.dom (n * e.m.T) := by
  have hcut : e.put z ∈ e.sec.cut := (h.goes _ (hd 0 hn)).1.1
  suffices ∀ j ≤ n, e.sec.Goes (j * e.m.T) (e.put z) (e.put (e.engine.through^[j] z))
    from (this _ le_rfl).1
  intro j hj
  induction j with
  | zero => rw [zero_mul]; exact .zero hcut
  | succ j ih =>
    rw [Nat.succ_mul, Function.iterate_succ_apply']
    exact (ih (le_of_lt hj)).trans (h.goes _ (hd j hj))

end Ready

end Event

/-! ## Symplectic operations -/

lemma split_canAt (x : PC 3) : CanAt (std 3) form pcSplit x :=
  CanAt.linear (L := pcSplit.toContinuousLinearMap) (by
    intro y z
    change form (pcSplit y) (pcSplit z) = _
    rw [form, pull_apply]
    exact congrArg₂ (fun a b => std 3 a b) (pcSplit.symm_apply_apply y)
      (pcSplit.symm_apply_apply z))
    x

lemma join_canAt (z : Space) : CanAt form (std 3) pcSplit.symm z :=
  CanAt.linear (L := pcSplit.symm.toContinuousLinearMap)
    (fun _ _ => (pull_apply ..).symm) z

def spin (a φ : ℝ) : ℂ →L[ℝ] ℂ := a • ContinuousLinearMap.mul ℝ ℂ (cis φ)

lemma spin_apply (a φ : ℝ) (n : ℂ) : spin a φ n = a • (cis φ * n) := rfl

section

variable {a : ℝ}

lemma norm_spin (ha : 0 ≤ a) (φ : ℝ) (n : ℂ) :
    ‖spin a φ n‖ = a * ‖n‖ := by
  rw [spin_apply, norm_smul, norm_cis_mul, Real.norm_of_nonneg ha]

lemma norm_spin_le (ha : 0 ≤ a) (φ : ℝ) : ‖spin a φ‖ ≤ a :=
  (spin a φ).opNorm_le_bound ha (fun _ => (norm_spin ha _ _).le)

lemma spin_inv (ha : a ≠ 0) (φ : ℝ) (n : ℂ) :
    spin a⁻¹ (-φ) (spin a φ n) = n := by
  rw [spin_apply, spin_apply, mul_smul_comm, inv_smul_smul₀ ha, ← mul_assoc,
    ← cis_add, neg_add_cancel, cis_zero, one_mul]

lemma spin_det (φ : ℝ) (n m : ℂ) :
    (spin a φ n).re * (spin a φ m).im - (spin a φ m).re * (spin a φ n).im =
      a ^ 2 * (n.re * m.im - m.re * n.im) := by
  have eq (x : ℂ) : spin a φ x = (a * cis φ) * x := by
    rw [spin_apply, Complex.real_smul, mul_assoc]
  rw [eq, eq, detC_mul, norm_mul, norm_cis, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]

lemma spin_canAt {f : Plane → Plane} {z : Space}
    (hf : CanAt (a ^ 2 • std 2) (std 2) f z.1) (φ : ℝ) :
    CanAt (a ^ 2 • form) form (Prod.map f (spin a φ)) z := by
  let g := spin a φ
  refine ⟨(hf.analytic.comp z contDiffAt_fst).prodMk
    (g.contDiff.contDiffAt.comp z contDiffAt_snd), ?_⟩
  rw [(HasFDerivAt.prodMap z hf.differentiableAt.hasFDerivAt (spin a φ).hasFDerivAt).fderiv]
  intro x y
  change form (_, spin a φ x.2) (_, spin a φ y.2) = a ^ 2 * form x y
  rw [form_apply, form_apply, mul_add]
  exact congrArg₂ (· + ·) (hf.preserves _ _) (spin_det ..)

lemma dil_canAt (b : ℝ) (x : Plane) :
    CanAt (b ^ 2 • std 2) (std 2) (fun y => b • y) x := by
  refine CanAt.linear (L := b • ContinuousLinearMap.id ℝ Plane) ?_ x
  intro x y
  change std 2 (b • x) (b • y) = b ^ 2 * std 2 x y
  rw [map_smul, map_smul, smul_apply,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, sq]

end

/-! ## Moving chart -/

namespace Event

variable (e : Event p)

/-- At step `j` and current phase `φ`, map test coordinates into soft coordinates. -/
def post (f : Frame) (j : ℕ) (φ : ℝ) (z : Space) : PC 3 :=
  pcJoin (e.walk j (f.put z.1)) (spin e.α φ z.2)

lemma post_zero (f : Frame) (φ : ℝ) (z : Space) :
    e.w.coords (e.post f 0 φ z) = e.put (f.send φ z) := rfl

lemma post_canAt {f : Frame} (hf : f.Valid (p.sigma e.s))
    {z : Space} {j : ℕ}
    (hp : CanAt (e.d ^ 2 • std 2) (std 2) (e.walk j) (f.put z.1)) (φ : ℝ) :
    CanAt (e.α ^ 2 • form) (std 3) (e.post f j φ) z := by
  have hplane : CanAt (e.α ^ 2 • std 2) (std 2) (e.walk j ∘ f.put) z.1 := by
    rw [α, mul_pow]
    exact hp.comp_scaled ⟨f.contDiff_put.contDiffAt, hf.put_preserves z.1⟩
  exact (join_canAt _).comp (spin_canAt hplane φ)

namespace Ready

variable {e} {r : ℕ} {buf cap : ℝ} (h : e.Ready r buf cap)
include h

lemma spin_tube {y : Plane} {m : ℂ}
    (hp : y ∈ e.q.disk) (hz : ‖m‖ ≤ e.s.N ^ 2000) (φ : ℝ) :
    pcJoin y (spin e.α φ m) ∈ e.q.tube e.R e.K := by
  rw [Job.mem_tube, pcSplit_join, norm_spin h.α_pos.le]
  refine ⟨hp, ?_⟩
  have fits : e.α ≤ Real.exp (-e.R.C * e.K) * (e.w.ε * (e.s.N ^ 2000)⁻¹) := h.fits
  trop [fits, h.α_pos, hz, h.ε_le, h.ε_pos, h.precision]

lemma post_tube {f : Frame} {z : Space} {j : ℕ}
    (hp : e.walk j (f.put z.1) ∈ e.q.disk) (hz : ‖z.2‖ ≤ e.s.N ^ 2000) (φ : ℝ) :
    e.post f j φ z ∈ e.q.tube e.R e.K :=
  h.spin_tube hp hz φ

lemma lands {g : Gate} (hg : g ∈ p.gates) {x} (hx : x ∈ thickening buf g.dom)
    {j : ℕ} (hj : j < e.m.T) : Lands e.q.disk e.d (e.walk j) x := by
  have stay := h.stays g hg _ hx
  induction j with
  | zero => exact stay.1
  | succ j ih =>
    refine ⟨stay.2 _ hj, ?_⟩
    have l := ih (Nat.lt_of_succ_lt hj)
    have eq : e.walk (j + 1) = e.w.Q ∘ e.walk j :=
      funext fun _ => Function.iterate_succ_apply' ..
    rw [eq]
    exact (h.valid.near_Q l.mem).self_of_nhds.comp l.canAt

end Ready

end Event

/-! ## The map seen in one step

For each step with moving input coordinates, we feature the (scaled
and derotated) normal output. We include a scaling of the planar output
as well, just to use symplecticity transparently.

`transition_step`: if we have factorized as in the impulse lemma, we
get a step to a **new** moving coordinate, by that very impulse. Here it
matters that each chart is built from the *actual plane orbit*.
-/

namespace Event

variable (e : Event p)

/-- Rescale and derotate. -/
def readout (ψ : ℝ) : PC 3 → Space :=
  Prod.map (fun x => e.α⁻¹ • x) (spin e.α⁻¹ (-ψ)) ∘ pcSplit

def transition (f : Frame) (j : ℕ) (φ : ℝ) : Space → Space :=
  e.readout (φ + e.w.θ) ∘ e.w.P ∘ e.post f j φ

lemma readout_canAt (ψ : ℝ) (x : PC 3) :
    CanAt ((e.α⁻¹) ^ 2 • std 3) form (e.readout ψ) x :=
  (spin_canAt (dil_canAt _ _) _).comp ((split_canAt x).smul _)

lemma post_plane (f : Frame) (j : ℕ) (φ : ℝ) (y : Plane) :
    e.post f j φ (y, 0) = pcUp (e.walk j (f.put y)) := by
  rw [post, map_zero]; rfl

lemma transition_plane (f : Frame) (j : ℕ) (φ : ℝ) (y : Plane) :
    (e.transition f j φ (y, 0)).1 = e.α⁻¹ • e.walk (j + 1) (f.put y) := by
  simp only [transition, Function.comp_apply, post_plane, Trial.walk, orbit,
    Function.iterate_succ_apply']
  rfl

namespace Ready

variable {e} {r : ℕ} {buf cap : ℝ} (h : e.Ready r buf cap)
include h

lemma transition_canAt {f : Frame} (hf : f.Valid (p.sigma e.s)) {j : ℕ} {z : Space}
    (land : Lands e.q.disk e.d (e.walk j) (f.put z.1))
    (hz : ‖z.2‖ ≤ e.s.N ^ 2000) (φ : ℝ) :
    CanAt form form (e.transition f j φ) z := by
  have out := ((e.readout_canAt (φ + e.w.θ) _).comp_scaled
    ((h.valid.canAt (h.post_tube land.mem hz φ)).comp (e.post_canAt hf land.canAt φ)))
  rw [← mul_pow, inv_mul_cancel₀ h.α_pos.ne', one_pow, one_smul] at out
  exact out

lemma transition_normal_zero {f : Frame} {j : ℕ} {y : Plane}
    (land : e.walk j (f.put y) ∈ e.q.disk) (φ : ℝ) :
    (e.transition f j φ (y, 0)).2 = 0 := by
  simp only [transition, readout, Function.comp_apply, post_plane, ← h.valid.up_Q land,
    pcSplit_up, Prod.map_snd, map_zero]

end Ready

/-- Exact step between moving coordinates. -/
def Hop (f : Frame) (j : ℕ) (φ : ℝ) (z z' : Space) : Prop :=
  e.sec.Goes 1 (e.w.coords (e.post f j φ z))
    (e.w.coords (e.post f (j + 1) (φ + e.w.θ) z'))

namespace Ready

variable {e} {r : ℕ} {buf cap : ℝ} (h : e.Ready r buf cap)
include h

lemma readout_injective (ψ : ℝ) : Function.Injective (e.readout ψ) := by
  have g (x : PC 3) :
      (e.α • (e.readout ψ x).1, spin e.α ψ (e.readout ψ x).2) = pcSplit x := by
    refine Prod.ext (smul_inv_smul₀ h.α_pos.ne' _) ?_
    exact (show spin e.α ψ (spin e.α⁻¹ (-ψ) (pcSplit x).2) = _ by
      simpa only [inv_inv, neg_neg] using spin_inv (inv_ne_zero h.α_pos.ne') (-ψ) (pcSplit x).2)
  intro x y he
  apply pcSplit.injective
  rw [← g x, ← g y, he]

lemma transition_step {f : Frame} {j : ℕ} {φ : ℝ} {z z' : Space}
    (land : e.walk j (f.put z.1) ∈ e.q.disk)
    (hz : ‖z.2‖ ≤ e.s.N ^ 2000)
    (fac : e.transition f j φ z = ((e.transition f j φ (z'.1, 0)).1, z'.2)) :
    e.Hop f j φ z z' := by
  have move : e.post f (j + 1) (φ + e.w.θ) z' = e.w.P (e.post f j φ z) := by
    apply h.readout_injective (φ + e.w.θ)
    change _ = e.transition f j φ z
    rw [fac, transition_plane, readout, Function.comp_apply, post, pcSplit_join]
    exact Prod.ext rfl (spin_inv h.α_pos.ne' _ _)
  rw [Hop, move, Return.coords_P]
  exact h.sec.goes_step (h.valid.src (h.post_tube land hz φ))

end Ready

/-! ## Endpoints -/

def phase (φ : ℝ) (j : ℕ) := φ + j * e.w.θ

/-- Frame transition at the end of a period. -/
def finish (f f' : Frame) (z : Space) : Space :=
  (f'.get (e.A.symm (e.walk e.m.T (f.put z.1))), z.2)

lemma phase_zero (φ : ℝ) : e.phase φ 0 = φ := by simp [phase]

lemma phase_succ (φ : ℝ) (j : ℕ) : e.phase φ (j + 1) = e.phase φ j + e.w.θ := by
  rw [phase, Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc]; rfl

namespace Ready

variable {e} {r : ℕ} {buf cap : ℝ} (h : e.Ready r buf cap)
include h

lemma finish_eq (f f' : Frame) (ψ : ℝ) (z : Space) :
    f'.recv ψ (e.get (e.w.coords (e.post f e.m.T ψ z))) = e.finish f f' z := by
  simp only [Frame.recv, get, Equiv.symm_apply_apply, post, pcSplit_join, spin_apply,
    inv_smul_smul₀ h.α_pos.ne', ← mul_assoc, ← cis_add, neg_add_cancel, cis_zero, one_mul]
  rfl

/-- A chain of kicks realizes a period. In particular the endpoint
in outgoing coordinates is just the result of composing those kicks,
with an adjustment of planar coordinates. -/
lemma run {f : Frame} {φ : ℝ} {J : ℕ → Space → Space} {z : Space}
    (steps : ∀ j < e.m.T,
      e.Hop f j (e.phase φ j) (chain J j z) (J j (chain J j z))) :
    f.send φ z ∈ e.engine.dom ∧
      ∀ f', onePeriod e.m e.engine f f' φ z = e.finish f f' (chain J e.m.T z) := by
  let x j := e.w.coords (e.post f j (e.phase φ j) (chain J j z))
  have g j (hj : j < e.m.T) : e.sec.Goes 1 (x j) (x (j + 1)) := by
    unfold x
    rw [phase_succ, chain_succ]
    exact steps j hj
  have through j (hj : j ≤ e.m.T) : e.sec.Goes j (x 0) (x j) := by
    induction j with
    | zero => exact .zero (g 0 h.model.long).1.1
    | succ j ih => exact (ih (le_of_lt hj)).trans (g j hj)
  have final := through _ le_rfl
  have start : x 0 = e.put (f.send φ z) := by
    unfold x
    rw [phase_zero, chain_zero, post_zero]
  rw [start] at final
  refine ⟨final.1, fun f' => ?_⟩
  change f'.recv (e.phase φ e.m.T) (e.get (e.sec.step^[e.m.T] (e.put (f.send φ z)))) = _
  rw [final.2]
  exact h.finish_eq ..

end Ready
end Event

/-! ## Accuracy of endpoint frame adjustment -/

/-- CBound on positive derivatives retained by putting into a frame. -/
lemma frame_centered {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {g : E → Plane} {x : E} {B : ℝ}
    (hg : CBound k (fun y => g y - g x) x B)
    {σ : ℝ} {f : Frame} (hf : f.Valid σ) :
    CBound k (fun y => f.put (g y) - f.put (g x)) x B := by
  apply ((hg.clm _).mono (mul_le_of_le_one_left hg.nonneg hf.norm_diagL)).congr
  exact Eventually.of_forall fun _ => f.put_sub ..

lemma frame_mem {K : Set Plane} {σ buf : ℝ} {f : Frame} (hf : f.Valid σ)
    {x y : Plane} (hx : f.put x ∈ K) (hy : dist y x < buf) : f.put y ∈ thickening buf K :=
  mem_thickening_iff.mpr ⟨_, hx, (hf.put_dist ..).trans_lt hy⟩

/-- Even after a map `Y` (to account for the cumulative impulse),
we finish as requested, to high accuracy. -/
lemma Event.Ready.finish_error {e : Event p} {r : ℕ} {buf cap : ℝ} (h : e.Ready r buf cap)
    {f f' : Frame} (hf : f.Valid (p.sigma e.s)) (hf' : f'.Valid (p.sigma e.s))
    {g : Gate} (hg : g ∈ p.gates) {cmd : Plane → Plane}
    (req : g.go ∘ f.put = f'.put ∘ cmd)
    {Y : Space → Space} {z : Space} (hy : CBound (r + 1) (fun x => Y x - Y z) z 2)
    (hz : f.put (Y z).1 ∈ thickening buf g.dom) :
    CBound (r + 1) ((e.finish f f' - Prod.map cmd id) ∘ Y) z
      (((r + 1).factorial * 2 ^ (r + 1)) * (e.w.ε * (e.s.N ^ 2000)⁻¹)) := by
  let σ := p.sigma e.s
  have hs : 0 < σ := p.sigma_pos _
  let move (x : Space) := f.put (Y x).1
  have inner : CBound (r + 1) (fun x => move x - move z) z 2 :=
    frame_centered (g := fun x => (Y x).1) hy.fst hf
  have outer := (h.through g hg _ hz).of_le (by omega : r + 1 ≤ r + 6)
  let resid := e.A.symm ∘ e.walk e.m.T - g.go
  have b := CBound.comp' (g := resid) (f := move) outer inner
  rw [max_eq_right one_le_two] at b
  let R := diagL f'.diag⁻¹
  have hR : ‖R‖ ≤ (σ ^ 2)⁻¹ := (norm_diagL_le _).trans (hf'.norm_diag_inv hs.ne')
  have err := ((b.clm R).mono (mul_le_mul_of_nonneg_right hR b.nonneg)).prodMk
    (CBound.zero (F := ℂ))
  have eq (z : Space) :
      (e.finish f f' - Prod.map cmd id : Space → Space) z = (R (resid (f.put z.1)), 0) := by
    apply Prod.ext _ (sub_self _)
    let a := e.A.symm (e.walk e.m.T (f.put z.1))
    let w := g.go (f.put z.1)
    have wcmd : f'.get w = cmd z.1 :=
      (congrArg f'.get (congrFun req z.1)).trans (hf'.get_put hs.ne' _)
    change f'.get a - cmd z.1 = f'.diag⁻¹ * (a - w)
    rw [← wcmd, Frame.get, Frame.get, ← mul_sub, sub_sub_sub_cancel_right]
  apply (err.congr (Eventually.of_forall (fun x => eq (Y x)))).mono
  apply max_le
  · change (σ ^ 2)⁻¹ * (_ * (σ ^ 2 * (e.w.ε * (e.s.N ^ 2000)⁻¹)) * _) ≤ _
    trop [hs]
  · have := h.ε_pos
    positivity

/-- The engine analysis requirement. Uniform in the event for
sufficiently large precision parameter. -/
def Operational : Prop :=
  ∀ (r : ℕ) (l : Script) (p : Program), p.Valid →
  ∀ buf cap : ℝ, 0 < buf → 0 < cap →
    ∃ N₀ : ℝ, ∀ e : Event p, e.Ready r buf cap → N₀ ≤ e.s.N →
      Engine.Works r l p e.s e.m e.θ₀ e.engine

variable {r : ℕ} {buf cap : ℝ}

def late (p : Program) : Filter (Event p) :=
  comap (fun e => e.s.N) atTop

lemma large (c : ℝ) : ∀ᶠ e in late p, c ≤ e.s.N :=
  tendsto_comap (eventually_ge_atTop c)

section vertical

/-! ## Vertical estimate -/

lemma tube_convex (e : Event p) : Convex ℝ (e.q.tube e.R e.K) :=
  ((convex_closedBall (0 : Plane) e.q.radius).prod
    (convex_closedBall (0 : ℂ) (Real.exp (-e.R.C * e.K)))).linear_preimage pcSplit.toLinearMap

def vert (e : Event p) (u : PC 3) : ℂ :=
  (pcSplit (e.w.P u)).2

lemma vert_plane {e : Event p} (h : e.Ready r buf cap)
    {y : Plane} (hy : y ∈ e.q.disk) :
    vert e (pcUp y) = 0 := by
  rw [vert, ← h.valid.up_Q hy, pcSplit_up]

lemma join_diff (y : Plane) (n : ℂ) :
    pcJoin y n - pcUp y = pcJoin 0 n := by
  apply pcSplit.injective
  rw [map_sub, pcSplit_join, pcSplit_up, pcSplit_join]
  exact Prod.ext (sub_self _) (sub_zero _)

lemma deriv_plane {e : Event p} (h : e.Ready r buf cap)
    {y : Plane} (hy : y ∈ e.q.disk) (n : ℂ) :
    fderiv ℝ (vert e) (pcUp y) (pcJoin y n - pcUp y) = normal e.w.P y n := by
  have hv : DifferentiableAt ℝ (vert e) (pcJoin y 0) :=
    (pcSplit.differentiableAt.comp _
      (h.valid.canAt (Job.up_tube hy)).differentiableAt).snd
  have hj := pcSplit.symm.hasFDerivAt.comp (0 : ℂ)
    ((hasFDerivAt_const y 0).prodMk (hasFDerivAt_id _))
  have eq := (hv.hasFDerivAt.comp (f := pcJoin y) 0 hj).fderiv
  change normal e.w.P y = _ at eq
  rw [join_diff, eq]
  rfl

lemma snd_bound {k : ℕ} {z : Space} {L : ℝ} (hl : 1 ≤ L) (hz : ‖z.2‖ ≤ L) :
    CBound k Prod.snd z L :=
  CBound.of_sub_center ((CBound.sub_id.mono hl).snd) hz

lemma vertical (p : Program) (r : ℕ) (buf cap M : ℝ)
    {L : ℝ} (hL : 1 ≤ L) :
    ∀ᶠ e in late p, e.Ready r buf cap →
      ∀ (path : Space → Plane) (z : Space), ‖z.2‖ ≤ L →
        CBound (r + 3) path z M →
        (∀ᶠ x in 𝓝 z, path x ∈ e.q.disk) →
        ∀ φ, let n (x : Space) := spin e.α φ x.2
             CBound (r + 3)
               (fun x => vert e (pcJoin (path x) (n x)) - e.w.impl.lead (path x) (n x))
               z (e.α * (e.w.ε * (e.s.N ^ 1990)⁻¹)) := by
  let k := r + 3
  let A := pcSplit.toContinuousLinearMap
  let B := pcSplit.symm.toContinuousLinearMap
  let K := ‖B‖ * max M L
  filter_upwards [large L,
    large (2 ^ k * lipCoeff k K * ‖A‖ * (‖B‖ * L) ^ 2),
    large (2 ^ k * k.factorial * (max 1 M) ^ k * L)] with e big c₁ c₂
  intro h path z hz plane stays φ n
  have hk : k + 2 ≤ e.R.low := (by dsimp [k]; omega : k + 2 ≤ r + 10).trans h.low
  have hl : 0 ≤ L := zero_le_one.trans hL
  have hd : path z ∈ e.q.disk := stays.self_of_nhds
  have hα := h.α_pos
  have he := h.ε_pos
  have hp := h.precision
  have bn : CBound k n z (e.α * L) :=
    ((snd_bound hL hz).clm _).mono (mul_le_mul_of_nonneg_right (norm_spin_le hα.le _) hl)
  -- Taylor remainder.
  let a x := pcJoin (path x) (n x)
  let b x := pcUp (path x)
  let cost := e.α * (e.w.ε * (e.s.N ^ 1999)⁻¹)
  have rem : CBound k (fun x => vert e (a x) - normal e.w.P (path x) (n x)) z cost := by
    have ha : CBound k a z K :=
      (plane.prodMk (bn.mono (mul_le_of_le_one_left hl h.scale))).clm B
    have hb : CBound k b z K := (plane.prodMk (CBound.zero.mono hl)).clm B
    have diff : CBound k (fun x => a x - b x) z (‖B‖ * (e.α * L)) := by
      have bn' := ((CBound.zero.mono bn.nonneg).prodMk bn).clm B
      rw [max_self] at bn'
      exact bn'.congr (Eventually.of_forall (fun _ => join_diff ..))
    have seg : segment ℝ (a z) (b z) ⊆ e.q.tube e.R e.K :=
      (tube_convex e).segment_subset
        (h.spin_tube hd (by trop [big, hp, hz]) φ) (Job.up_tube hd)
    have outer (x) (hx : x ∈ segment ℝ (a z) (b z)) :
        CBound (k + 2) (vert e) x (‖A‖ * Real.exp (e.R.C * e.K)) :=
      (((h.valid.bounds.bound.bound (seg hx)).of_le hk).clm A).snd
    apply ((CBound.comp_sub_quad outer ha.sub_center hb.sub_center diff).congr ?_).mono
    · have fits : e.α ≤ Real.exp (- e.R.C * e.K) * (e.w.ε * (e.s.N ^ 2000)⁻¹) := h.fits
      rw [neg_mul, Real.exp_neg] at fits
      unfold cost
      trop [fits, c₁, hp, he, hα]
    · exact stays.mono fun x hx => by
        dsimp only [a, b]
        rw [vert_plane h hx, sub_zero, deriv_plane h hx]
  -- Normal derivative error.
  have diff : CBound k
      (fun x => normal e.w.P (path x) (n x) - e.w.impl.lead (path x) (n x)) z cost := by
    have hk' : k ≤ e.R.low := (Nat.le_add_right _ _).trans hk
    have bd : CBound k (normal e.w.P - e.w.impl.lead) (path z)
        (e.w.ε * (e.s.N ^ 2000)⁻¹) :=
      ((h.valid.bounds.normal.bound hd).of_le hk').mono
        (mul_le_mul_of_nonneg_left h.err he.le)
    apply ((bd.comp plane).clm_apply bn).mono
    unfold cost
    trop [c₂, hα, hp, he]
  apply ((rem.add diff).congr (Eventually.of_forall (fun _ => (sub_add_sub_cancel ..).symm))).mono
  unfold cost
  trop [hα, hp, he]

end vertical

/-! ## Derotation and model readout -/

namespace Event

def coeff (e : Event p) (f : Frame) (j : ℕ) (x : Plane) : ℝ :=
  e.w.ε * e.m.read j (f.put x)

def dir (e : Event p) (φ : ℝ) : ℂ :=
  e.w.a * cis (-2 * φ)

lemma Ready.unit {e : Event p} (h : e.Ready r buf cap) (φ : ℝ) :
    ‖e.dir φ‖ = 1 := by
  rw [dir, norm_mul, norm_cis, mul_one]
  exact h.valid.bounds.unit

end Event

open scoped ComplexConjugate

lemma spin_lead {e : Event p} (h : e.Ready r buf cap)
    (φ : ℝ) (y : Plane) (n : ℂ) :
    spin e.α⁻¹ (-(φ + e.w.θ)) (e.w.impl.lead y (spin e.α φ n)) =
      n + (e.w.ε * obsX y) • (e.dir φ * conj n) := by
  rw [spin_apply, spin_apply, map_smul, mul_smul_comm, inv_smul_smul₀ h.α_pos.ne',
    Impl.lead_apply]
  change cis _ * (cis e.w.θ * (cis φ * n + (e.w.ε * obsX y) • (e.w.a * conj (cis φ * n)))) = _
  rw [← mul_assoc, ← cis_add, neg_add, add_assoc, neg_add_cancel, add_zero, mul_add,
    ← mul_assoc, ← cis_add, neg_add_cancel, cis_zero, one_mul,
    mul_smul_comm, mul_left_comm, map_mul, conj_cis, ← mul_assoc (cis _), ← cis_add,
    ← two_mul, mul_neg, ← neg_mul, ← mul_assoc]
  rfl

lemma twist {k : ℕ} {z : Space} {L : ℝ} (hl : 1 ≤ L) (hz : ‖z.2‖ ≤ L)
    {a : ℂ} (ha : ‖a‖ = 1) :
    CBound k (fun x => a * conj x.2) z L := by
  let A := (ContinuousLinearMap.mul ℝ ℂ a).comp Complex.conjCLE.toContinuousLinearMap
  have hA : ‖A‖ ≤ 1 := A.opNorm_le_bound zero_le_one fun n => by
    change ‖a * conj n‖ ≤ _
    rw [norm_mul, Complex.norm_conj, ha]
  exact ((snd_bound hl hz).clm A).mono
    (mul_le_of_le_one_left (zero_le_one.trans hl) hA)

/-- The normal error is very small in a single step,
uniformly for each normal bound `L` as precision increases. -/
lemma normal_estimate (p : Program) (r : ℕ) (buf cap : ℝ)
    {L : ℝ} (hl : 1 ≤ L) :
    ∀ᶠ e in late p, e.Ready r buf cap →
      ∀ g ∈ p.gates, ∀ (f : Frame), f.Valid (p.sigma e.s) →
      ∀ z : Space, f.put z.1 ∈ thickening buf g.dom → ‖z.2‖ ≤ L →
      ∀ j < e.m.T, ∀ φ,
        CBound (r + 3)
          (Prod.snd ∘ e.transition f j φ - Impulse.signal (e.coeff f j) (e.dir φ))
          z (e.w.ε * (e.s.N ^ 1980)⁻¹) := by
  let k := r + 3
  let F : ℝ := k.factorial
  filter_upwards [vertical p r buf cap (F * cap) hl, large (2 ^ k * F * L)]
    with e vertical big
  intro h g hg f hf z gate hz j hj φ
  let path (x : Space) := e.walk j (f.put x.1)
  have stays : ∀ᶠ x in 𝓝 z, path x ∈ e.q.disk := by
    have cont : Continuous (fun x : Space => f.put x.1) :=
      (f.contDiff_put (r := ω)).continuous.comp continuous_fst
    exact (cont.continuousAt.eventually (isOpen_thickening.mem_nhds gate)).mono
      fun _ hx => (h.lands hg hx hj).mem
  have inner : CBound k (fun x => f.put x.1 - f.put z.1) z 1 :=
    frame_centered (g := Prod.fst) CBound.sub_id.fst hf
  obtain ⟨-, bw, err⟩ := h.bounds g hg _ gate _ hj
  have hk : k ≤ r + 6 := by dsimp [k]; omega
  have bp : CBound k path z (F * cap) := by
    have b := CBound.comp' (f := fun x : Space => f.put x.1) (bw.of_le hk) inner
    rwa [max_self, one_pow, mul_one] at b
  have be : CBound k (fun x => obsX (path x) - e.m.read j (f.put x.1)) z
      (F * (e.s.N ^ 2000)⁻¹) := by
    have b := CBound.comp' (f := fun x : Space => f.put x.1) (err.of_le hk) inner
    rwa [max_self, one_pow, mul_one] at b
  -- First compare with signal using actual traces,
  -- then replace observations by model reads.
  let ψ := -(φ + e.w.θ)
  have b₁ := (vertical h path z hz bp stays φ).clm (spin e.α⁻¹ ψ)
  have b₂ := (be.const_smul e.w.ε).smul (twist hl hz (h.unit φ))
  apply ((b₁.add b₂).congr (Eventually.of_forall ?_)).mono
  · trop [big, norm_spin_le (inv_nonneg.mpr h.α_pos.le) ψ, h.α_pos, h.precision, h.ε_pos]
  · intro x
    dsimp only [ψ]
    rw [map_sub, spin_lead h, smul_eq_mul, mul_sub, sub_smul, ← sub_sub,
      sub_add_sub_cancel, sub_sub]
    rfl

/-! ## Applying the impulse lemma -/

namespace Event

def single (e : Event p) (f : Frame) (j : ℕ) (φ : ℝ) : Space → Space :=
  vh (Impulse.H (e.coeff f j) (e.dir φ))

/-- A kick in moving test coordinates. -/
structure Kick (e : Event p) (r : ℕ) (f : Frame) (j : ℕ) (φ : ℝ)
    (J : Space → Space) (x : Space) : Prop where
  hop : e.Hop f j φ x (J x)
  size : CBound (r + 1) (J - id) x (e.w.ε * e.s.N ^ 4)
  single : CBound (r + 2) (e.single f j φ) x (e.w.ε * e.s.N ^ 4)
  residual : CBound (r + 1) (J - id - e.single f j φ) x (e.w.ε * (e.s.N ^ 1970)⁻¹)

lemma Ready.coeff {e : Event p} (h : e.Ready r buf cap)
    {g : Gate} (hg : g ∈ p.gates) {f : Frame} (hf : f.Valid (p.sigma e.s))
    {y : Plane} (hy : f.put y ∈ thickening buf g.dom)
    {j : ℕ} (hj : j < e.m.T) :
    CBound (r + 3) (e.coeff f j) y (e.w.ε * ((r + 3).factorial * cap)) := by
  have inner : CBound (r + 3) (fun x => f.put x - f.put y) y 1 :=
    frame_centered (g := id) CBound.sub_id hf
  have b := ((h.bounds g hg _ hy _ hj).1.of_le (by omega : r + 3 ≤ r + 6)).comp' inner
  rw [max_self, one_pow, mul_one] at b
  exact (b.const_smul _).mono (by rw [abs_of_pos h.ε_pos])

end Event

lemma step
    {R : ℝ} (hr : 0 < R) (hbuf : 2 * R < buf) :
    ∀ᶠ e in late p, e.Ready r buf cap →
      ∀ g ∈ p.gates, ∀ (f : Frame), f.Valid (p.sigma e.s) →
      ∀ z : Space, f.put z.1 ∈ g.dom → ‖z‖ ≤ p.radius →
      ∀ j < e.m.T, ∀ φ, ∃ J, ∀ x ∈ closedBall z R,
        e.Kick r f j φ J x := by
  let L := max 1 (R + p.radius)
  have hl : 0 < L := zero_lt_one.trans_le (le_max_left ..)
  have hl' : 1 ≤ 2 * L := by trop [show 1 ≤ L from le_max_left ..]
  obtain ⟨C, hC, δ₀, hd, impulse⟩ := Impulse.spec (r + 1) R L hr hl
  filter_upwards [normal_estimate p r buf cap hl', large (2 * L), large C, large δ₀⁻¹,
    large ((r + 3).factorial * cap)] with e estimate size coeff small cap_le
  intro h g hg f hf z gate hz j hj φ
  have hp' := h.precision
  have he := h.ε_pos
  have tin := h.ε_le
  have inside (y) (hy : y ∈ closedBall z.1 (2 * R)) :=
    frame_mem hf gate ((mem_closedBall.mp hy).trans_lt hbuf)
  have land (y) hy := h.lands hg (inside y hy) hj
  have wide : 2 * L ≤ e.s.N ^ 2000 := by trop [hp', size]
  obtain ⟨J, works⟩ := impulse (e.w.ε * e.s.N) (e.w.ε * (e.s.N ^ 1980)⁻¹)
    (by trop [he, hp']) (by trop [he, hp']) (by trop [tin, small, hd, hp'])
    z.1 (e.coeff f j) (e.dir φ) (h.unit φ)
    (fun y hy => (h.coeff hg hf (inside y hy) hj).mono
      (mul_le_mul_of_nonneg_left cap_le he.le))
    (e.transition f j φ)
    (fun y hy => h.transition_normal_zero (land y hy).mem φ)
    (by
      intro x hx
      have bound : ‖x.2‖ ≤ 2 * L := mem_closedBall_zero_iff.mp hx.2
      have c := h.transition_canAt hf (land _ hx.1) (bound.trans wide) φ
      exact ⟨c.analytic, c.preserves, estimate h g hg f hf x (inside _ hx.1) bound j hj φ⟩)
  refine ⟨J, fun x hx => ?_⟩
  have dx := mem_closedBall.mp hx
  have near : x.1 ∈ closedBall z.1 R :=
    mem_closedBall.mpr ((le_max_left ..).trans dx)
  have bound : ‖x.2‖ ≤ L :=
    (norm_snd_le x).trans (((norm_le_norm_sub_add x z).trans
      (by rw [← dist_eq_norm_sub]; exact add_le_add dx hz)).trans (le_max_right ..))
  obtain ⟨fac, resid, signal⟩ := works x ⟨near, mem_closedBall_zero_iff.mpr bound⟩
  rw [← sub_sub] at resid
  have lead : CBound (r + 2) (e.single f j φ) x (e.w.ε * e.s.N ^ 2) :=
    signal.mono (by trop [he, hp', coeff])
  have err : CBound (r + 1) (J - id - e.single f j φ) x (e.w.ε * (e.s.N ^ 1970)⁻¹) :=
    resid.mono (by trop [he, hp', tin, coeff, hC])
  refine ⟨?_, ?_, lead.mono (by trop [he, hp']), err⟩
  · have hit := land _ (closedBall_subset_closedBall (by trop [hr]) near)
    exact h.transition_step hit.mem (by trop [wide, bound, hl]) fac
  · rw [← sub_add_cancel (J - id) (e.single f j φ)]
    exact (err.add (lead.of_le (by omega))).mono (by trop [he, hp'])

/-! ## Accumulation -/

lemma Event.Ready.sum_single {e : Event p} (h : e.Ready r buf cap)
    {g : Gate} (hg : g ∈ p.gates) {f : Frame} {x : Space}
    (hx : f.put x.1 ∈ thickening buf g.dom) (φ : ℝ) :
    e.w.ε • (vh (leading e.m e.engine f φ) x) =
      ∑ j ∈ Finset.range e.m.T, e.single f j (e.phase φ j) x := by
  let H j (z : Space) := e.m.read j (f.put z.1) * Q (e.dir (e.phase φ j)) z.2
  have d j (hj : j ∈ Finset.range e.m.T) : DifferentiableAt ℝ (H j) x := by
    have b := (h.bounds g hg _ hx _ (Finset.mem_range.mp hj)).1
    apply ContDiffAt.differentiableAt (n := ↑(r + 6 : ℕ)) _ (by norm_cast)
    exact (b.contDiffAt.comp x (f.contDiff_put.contDiffAt.comp x contDiffAt_fst)).mul
      ((contDiff_Q _).contDiffAt.comp x contDiffAt_snd)
  change _ • (ContinuousLinearMap.inverse form)
    (fderiv ℝ (fun y => ∑ j ∈ Finset.range e.m.T, H j y) x) = _
  rw [fderiv_fun_sum d, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have eq : Impulse.H (e.coeff f j) (e.dir (e.phase φ j)) = fun y => e.w.ε • H j y :=
    funext fun _ => mul_assoc ..
  rw [single, eq, ← map_smul, ← fderiv_fun_const_smul (d j hj)]
  rfl

namespace Event

/-- Cumulative kick `Y` in moving coordinates. -/
structure Receipt (e : Event p) (r : ℕ) (g : Gate) (f : Frame)
    (z : Space) (φ : ℝ) (Y : Space → Space) : Prop where
  dom : f.send φ z ∈ e.engine.dom
  shift : CBound (r + 1) (Y - id) z (e.w.ε * e.s.N ^ 6)
  center : CBound (r + 1) (fun x => Y x - Y z) z 2
  signal : CBound (r + 1) (Y - (id + e.w.ε • vh (leading e.m e.engine f φ))) z
    (e.w.ε * (e.s.N ^ 1900)⁻¹)
  finish : ∀ (f' : Frame), f'.Valid (p.sigma e.s) →
    ∀ cmd : Plane → Plane, g.go ∘ f.put = f'.put ∘ cmd →
    CBound (r + 1) (onePeriod e.m e.engine f f' φ - Prod.map cmd id ∘ Y) z
      (e.w.ε * (e.s.N ^ 1900)⁻¹)

end Event

lemma receipts (hb : 0 < buf) :
    ∀ᶠ e in late p, e.Ready r buf cap →
      ∀ g ∈ p.gates, ∀ (f : Frame), f.Valid (p.sigma e.s) →
      ∀ z : Space, f.put z.1 ∈ g.dom → ‖z‖ ≤ p.radius →
      ∀ φ, ∃ Y, e.Receipt r g f z φ Y := by
  let R := buf / 4
  have hr : 0 < R := by unfold R; trop [hb]
  have hbuf : 2 * R < buf := by unfold R; trop [hb]
  filter_upwards [step (p := p) (r := r) (cap := cap) hr hbuf, large R⁻¹,
    large (chainCoeff (r + 1)), large ((r + 1).factorial * 2 ^ (r + 1))]
    with e steps scale coeff constant
  intro h g hg f hf z gate hz φ
  choose! J kicks using fun j hj => steps h g hg f hf z gate hz j hj (e.phase φ j)
  have size n (hn : n ≤ e.m.T) (j) (hj : j < n) (x) (hx : x ∈ closedBall z R) :=
    (kicks j (hj.trans_le hn) x hx).size
  have near (x) (hx : x ∈ closedBall z R) : f.put x.1 ∈ thickening buf g.dom :=
    frame_mem hf gate
      (((le_max_left ..).trans (mem_closedBall.mp hx)).trans_lt (by trop [hr, hbuf]))
  have prec := h.precision
  have he := h.ε_pos
  have tiny := h.ε_le
  have count := h.model.size
  -- Smallness for accumulation.
  have m₁ : e.w.ε * e.s.N ^ 6 ≤ R / 2 := by trop [prec, tiny, scale, hr]
  have m₂ : e.w.ε * e.s.N ^ 6 ≤ 1 := by trop [prec, tiny]
  have small n (hn : n ≤ e.m.T) :
      let s := ∑ _j ∈ Finset.range n, e.w.ε * e.s.N ^ 4
      s ≤ R / 2 ∧ chainCoeff (r + 1) * s ≤ e.w.ε * e.s.N ^ 6 := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    trop [prec, he, (Nat.cast_le (α := ℝ)).mpr hn, count, m₁, coeff, one_le_chainCoeff (r + 1)]
  -- Run to the end, as a germ.
  have shift n (hn : n ≤ e.m.T) (x) (hx : x ∈ closedBall z (R / 2)) :
      CBound (r + 1) (chain J n - id) x (e.w.ε * e.s.N ^ 6) := by
    obtain ⟨a, b⟩ := small n hn
    exact (CBound.chain_sub_id hr.le (size n hn) a (b.trans m₂) x hx).mono b
  have stays n (hn : n ≤ e.m.T) (x) (hx : x ∈ closedBall z (R / 2)) :
      chain J n x ∈ closedBall z R := by
    rw [mem_closedBall]
    refine (dist_triangle _ x _).trans ((add_le_add ?_ (mem_closedBall.mp hx)).trans
      (add_halves R).le)
    rw [dist_eq_norm_sub]
    exact (shift n hn x hx).norm_le.trans m₁
  have run x (hx : x ∈ closedBall z (R / 2)) :=
    h.run (fun j hj => (kicks j hj _ (stays j hj.le x hx)).hop)
  have zmid : z ∈ closedBall z (R / 2) := mem_closedBall_self (half_pos hr).le
  let Y := chain J e.m.T
  have s := shift _ le_rfl z zmid
  have center : CBound (r + 1) (fun x => Y x - Y z) z 2 := by
    have b : CBound (r + 1) (fun x => Y x - z) z 2 := by
      rw [← (one_add_one_eq_two : (1 : ℝ) + 1 = 2)]
      exact ((s.mono m₂).add CBound.sub_id).congr
        (Eventually.of_forall fun _ => (sub_add_sub_cancel ..).symm)
    exact b.sub_center.congr (Eventually.of_forall fun _ => (sub_sub_sub_cancel_right ..).symm)
  refine ⟨Y, (run z zmid).1, s, center, ?_, ?_⟩
  · -- First order is the sum.
    obtain ⟨a, b⟩ := small _ le_rfl
    have bd := CBound.chain_sub_signal (g := fun j => e.single f j (e.phase φ j))
      hr.le (size _ le_rfl)
      (fun j hj x hx => (kicks j hj x hx).single)
      (fun j hj x hx => (kicks j hj x hx).residual)
      a (b.trans m₂) z zmid
    rw [← sub_sub]
    apply (bd.congr ?_).mono
    · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      trop [prec, he, tiny, count, Nat.cast_nonneg (α := ℝ) e.m.T, coeff]
    · exact (eventually_mem_set.mpr (closedBall_mem_nhds z hr)).mono fun x hx =>
        congrArg (Y x - x - ·) (h.sum_single hg (near x hx) φ)
  · -- Finish any request.
    intro f' hf' cmd req
    have bd := h.finish_error hf hf' hg req center (near _ (stays _ le_rfl z zmid))
    apply (bd.congr ?_).mono
    · trop [constant, prec, he]
    · exact (eventually_mem_set.mpr (closedBall_mem_nhds z (half_pos hr))).mono fun x hx =>
        congrArg (· - Prod.map cmd id (Y x)) ((run x hx).2 f')

/-! ## Engine requirements -/

lemma cmd_cost (r : ℕ) (l : Script) (p : Program) :
    ∀ᶠ e in late p, ∀ a ∈ l, ∀ z ∈ closedBall 0 (p.radius + 1),
      CBound (r + 2) (a.1.step a.2) z e.s.N := by
  apply l.finite_toSet.eventually_all.mpr
  rintro ⟨cmd, t⟩ -
  have K := isCompact_closedBall (0 : Space) (p.radius + 1)
  exact tendsto_comap (eventually_cBound_compact (k := r + 2) K
    (fun _ _ => (cmd.contDiff_step' t).contDiffAt))

lemma combine {k : ℕ} {f g h : Space → Space} {z : Space} {a b c : ℝ}
    (ha : CBound k (f - g) z a) (hb : CBound k (g - h) z b) (hc : a + b ≤ c) :
    CBound k (f - h) z c := by
  rw [← sub_add_sub_cancel f g h]
  exact (ha.add hb).mono hc

theorem operational : Operational := by
  intro r l p _ buf cap hb _
  suffices ∀ᶠ e in late p, e.Ready r buf cap →
      Engine.Works r l p e.s e.m e.θ₀ e.engine by
    obtain ⟨N, h⟩ := eventually_atTop.mp (eventually_comap.mp this)
    exact ⟨N, fun e he hn => h _ hn e rfl he⟩
  filter_upwards [receipts (p := p) (r := r) (cap := cap) hb,
    cmd_cost r l p, large (lipCoeff (r + 1) 2)] with e receipts cost coeff
  intro h
  have prec := h.precision
  have he := h.ε_pos
  have tin := h.ε_le
  have weaken : (e.s.N ^ 2000)⁻¹ ≤ (e.s.N ^ 1000)⁻¹ := by trop [prec]
  refine ⟨h.valid.bounds.unit, h.band, tin.trans weaken,
    h.valid.bounds.angle.trans (h.err.trans weaken), ?_, ?_, ?_⟩
  · -- We can step: take any valid scale frame, center at input.
    intro g hg z gate hz
    let f := { rootFrame (p.sigma e.s) 0 with center := z.1 }
    have root := rootFrame_valid p e.s 0
    have hf : f.Valid (p.sigma e.s) := ⟨root.norm, root.factor⟩
    let x : Space := (0, z.2)
    have hx : ‖x‖ ≤ p.radius := by
      unfold x
      simpa only [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg z.2)]
    have start : f.put x.1 = z.1 := by simp only [x, Frame.put, mul_zero, add_zero, f]
    have eq : f.send 0 x = z := by rw [Frame.send, start, cis_zero, one_mul]
    obtain ⟨_, receipt⟩ := receipts h g hg f hf x (start.symm ▸ gate) hx 0
    exact eq ▸ receipt.dom
  · -- First order whenever instruction realizes identity.
    intro g hg f f' hf hf' req φ z hz gate
    obtain ⟨Y, receipt⟩ := receipts h g hg f hf z gate hz φ
    apply combine (receipt.finish f' hf' id req) receipt.signal
    change _ ≤ e.w.ε * (e.s.N ^ 1000)⁻¹
    trop [prec, he]
  · -- Cruder accuracy for sending planar instructions.
    intro g hg f f' hf hf' s t mem req φ z hz gate
    obtain ⟨Y, receipt⟩ := receipts h g hg f hf z gate hz φ
    have seg : segment ℝ (Y z) z ⊆ closedBall 0 (p.radius + 1) := by
      refine (convex_closedBall ..).segment_subset (mem_closedBall_zero_iff.mpr ?_)
        (mem_closedBall_zero_iff.mpr (hz.trans (le_add_of_nonneg_right zero_le_one)))
      rw [add_comm]
      exact (norm_le_norm_sub_add _ z).trans
        (add_le_add (receipt.shift.norm_le.trans (by trop [prec, tin])) hz)
    have coarse := CBound.comp_sub (a := Y) (b := id)
      (fun x hx => cost _ mem x (seg hx)) receipt.center (CBound.sub_id.mono one_le_two)
      receipt.shift
    apply combine (receipt.finish f' hf' _ req) coarse
    change _ ≤ (e.s.N ^ 1000)⁻¹
    trop [prec, he, tin, coeff]

/-! ## Initial test chart -/

lemma split_bound (x : PC 3) : ‖pcSplit x‖ ≤ 2 * ‖x‖ := by
  have px (i) : |x.1 i| ≤ ‖x‖ := (norm_le_pi_norm x.1 i).trans (norm_fst_le _)
  have py (i) : |x.2 i| ≤ ‖x‖ := (norm_le_pi_norm x.2 i).trans (norm_snd_le _)
  rw [Prod.norm_def, two_mul]
  exact max_le
    ((plane_norm_le_iff.mpr ⟨fun _ => px _, fun _ => py _⟩).trans
      (le_add_of_nonneg_right (norm_nonneg _)))
    ((Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (px _) (py _)))

namespace Event.Ready

variable {e : Event p} {r : ℕ} {buf cap : ℝ}

def test (h : e.Ready r buf cap) (mark φ : ℝ) : PC 3 ≃ PC 3 :=
  pcSplit.toEquiv.trans <|
    ((rootFrame_valid p e.s mark).equiv (p.sigma_pos e.s).ne' φ).trans h.equiv

lemma test_ok (h : e.Ready r buf cap) {mark : ℝ}
    (hm : |mark| ≤ 2 * p.sigma e.s) (φ : ℝ) :
    MirrorLocal (test h mark φ) ∧ MapsTo (test h mark φ) (ball 0 512) e.w.token.cut ∧
      Roads e.w.token (test h mark φ) := by
  let f := rootFrame (p.sigma e.s) mark
  have hf : f.Valid (p.sigma e.s) := rootFrame_valid ..
  obtain ⟨a, ha, coord⟩ := h.valid.chart.chart
  have good {x} (hx : x ∈ ball 0 (512 : ℝ)) :
      test h mark φ x ∈ e.w.token.cut ∧
      CanAt ((a * e.α ^ 2) • std 3) (std 3) (test h mark φ) x := by
    have hz : ‖pcSplit x‖ < 1024 := by trop [mem_ball_zero_iff.mp hx, split_bound x]
    have hc : ‖f.center‖ ≤ 2 := by
      change ‖mom 1 mark‖ ≤ _
      rw [mom_norm]
      trop [hm, p.sigma_le_one e.s]
    have hy : f.put (pcSplit x).1 ∈ ball 0 4096 :=
      mem_ball_zero_iff.mpr <|
        ((norm_add_le ..).trans
          (add_le_add hc ((hf.mul_bound _).trans ((norm_fst_le _).trans hz.le)))).trans_lt
          (by norm_num)
    have land : Lands e.q.disk e.d (e.walk 0) (f.put (pcSplit x).1) := h.chart _ hy
    have bound : ‖(pcSplit x).2‖ ≤ e.s.N ^ 2000 := by
      trop [h.precision, norm_snd_le (pcSplit x), hz]
    have tube := h.post_tube land.mem bound φ
    have cp := e.post_canAt hf land.canAt φ
    exact ⟨h.valid.valid.src_sub (h.valid.src tube),
      ((coord.canAt _).comp_scaled cp).comp ((split_canAt x).smul _)⟩
  refine ⟨⟨fun _ hx => (good hx).2.analytic,
    ⟨_, mul_pos ha (pow_pos h.α_pos 2), fun _ hx => (good hx).2.preserves⟩, ?_⟩,
    fun _ hx => (good hx).1, h.roads mark hm _ ?_⟩
  · intro x _
    change pcRefl (e.w.coords (e.post f 0 φ (pcSplit x))) =
      e.w.coords (e.post f 0 φ (pcSplit (pcRefl x)))
    rw [h.valid.chart.refl, pcSplit_refl, pcRefl_apply, post, post, pcSplit_join, map_neg]
  · intro x
    change e.w.coords (e.post f 0 φ (pcSplit (pcUp x))) = _
    rw [pcSplit_up, post, map_zero]
    rfl

end Event.Ready

/-! ## Reading the result -/

/-- Convert test-coordinate estimates through the fixed linear identification. -/
lemma split_tol (r : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ (K : Set Space) (f : Space → Space),
      (∀ z ∈ K, CBound r f z δ) →
      Small r (pcSplit ⁻¹' K) ε (pcSplit.symm ∘ f ∘ pcSplit) := by
  let A := pcSplit.toContinuousLinearMap
  let B := pcSplit.symm.toContinuousLinearMap
  let c (δ : ℝ) := ‖B‖ * (r.factorial * δ * max 1 (‖A‖ * 1) ^ r)
  have h0 : c 0 < ε := by simpa only [c, mul_zero, zero_mul]
  have hc : ContinuousAt c 0 :=
    continuousAt_const.mul ((continuousAt_const.mul continuousAt_id).mul continuousAt_const)
  obtain ⟨δ, hd, cheap⟩ := (show ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ c δ < ε from
    Eventually.and self_mem_nhdsWithin
      (eventually_nhdsWithin_of_eventually_nhds (hc.eventually (gt_mem_nhds h0)))).exists
  refine ⟨δ, hd, fun K f bound => small_of_bound cheap (fun x hx => ?_)⟩
  have centered : CBound r (fun y => pcSplit y - pcSplit x) x (‖A‖ * 1) :=
    (CBound.sub_id.clm A).congr (Eventually.of_forall fun _ => (map_sub A _ _).symm)
  exact (((bound _ hx).comp' centered).clm B)

/-- From forcing and planar sessions to actual spatial plays. -/
public theorem playback (force : Force.Spec)
    {av} (supply : Sessions av) : Play av := by
  intro r l hl ε he
  obtain ⟨δ, hd, conv⟩ := split_tol r he
  obtain ⟨p, hp, plan⟩ := force r l hl
  obtain ⟨w₀, ask⟩ := plan δ hd
  obtain ⟨buf, hb, cap, hc, sessions⟩ := supply r p hp
  obtain ⟨N₀, start⟩ := operational r l p hp buf cap hb hc
  obtain ⟨w₁, later⟩ := eventually_atTop.1 <| (eventually_ge_atTop w₀).and
    ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).eventually
      (eventually_ge_atTop (max 2 N₀)))
  obtain ⟨s, vs, big, m, model, request⟩ := sessions w₁
  obtain ⟨ws, ns⟩ := later _ big
  obtain ⟨θ₀, aim, program⟩ := ask s vs ws m model
  obtain ⟨t, ok, good⟩ := request θ₀ aim
  let e : Event p := ⟨t, s, m, θ₀⟩
  have h : e.Ready r buf cap := ⟨good, model, (max_le_iff.mp ns).1⟩
  obtain ⟨n, mark, φ, hn, hm, play⟩ := program e.engine (start e h (max_le_iff.mp ns).2)
  let f := rootFrame (p.sigma s) mark
  obtain ⟨mirror, cut, roads⟩ := h.test_ok hm φ
  refine ⟨e.w.token, ok, h.valid.valid, _, mirror, cut, roads, n * e.m.T,
    Nat.mul_pos hn h.model.long, ?_, ?_⟩
  · exact fun x hx => h.play_dom hn (play _ hx).1
  · let diff := f.recv φ ∘ e.engine.through^[n] ∘ f.send φ - l.act
    have eq : (h.test mark φ).symm ∘ e.w.token.step^[n * e.m.T] ∘ h.test mark φ - l.testMap =
        pcSplit.symm ∘ diff ∘ pcSplit := by
      funext x
      let z := f.send φ (pcSplit x)
      change pcSplit.symm (f.recv φ (e.get (e.sec.step^[n * e.m.T] (e.put z)))) -
        pcSplit.symm (l.act (pcSplit x)) = pcSplit.symm (diff (pcSplit x))
      rw [h.intertwine, h.get_put, ← map_sub]
      rfl
    rw [eq]
    exact conv (testDomain l) diff (fun z hz => (play z hz).2)

end OAI.MathematicalPhysics.NewtonianGravity.Two.D.Period
