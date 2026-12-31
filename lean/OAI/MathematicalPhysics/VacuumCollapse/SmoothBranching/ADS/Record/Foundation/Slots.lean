module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Foundation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Gauge.Lift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Change.ChangeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Symbol
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# Initial-state response through second-order slots

For wall records (ADp) we need to issue short pulses into the PEC
system by actual changes of vacuum data. We control in the cofactor
and momentum coordinates, in a region of physical gauge (defining
function set to one). Our first task is to display both the
constraint residual and the state encoding as smooth functions of
the same weighted-order slots.

This file gives:

* the slot operator and its linearization;
* incidence with the two systems (constraint solver, PEC initial data);
* top parts for geometric optics;
* polarized launch rank (`launch`);
* pointwise right inverse (`spread`) to set up the expansion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Foundation

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix VRing

open _root_.Set _root_.Filter Topology
open CEFE Sweep Constraint
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

local notation "M" => Mat 3 3

abbrev Color := M × M
abbrev SourceColor := ℝ × V 3

/-- Unknowns (H, K); first stage adds ∂H; second adds all derivatives. -/
abbrev Stage := Change.Jet
abbrev Slots := Stage × (Fin 3 → Stage)

abbrev stage := Change.jet

def slots (v : Pair) (x : V 3) : Slots :=
  (stage v x, grad (stage v) x)

def lead (b : Fin 3 → Stage) : SourceColor :=
  (∑ i, ∑ j, (b i).2 j i j, fun i => ∑ j, (b j).1.2 i j)

/-- Constraint residual. -/
def source (s : Slots) : SourceColor :=
  lead s.2 + Change.lower (-3) s.1

/-- h, k in terms of the stage. -/
abbrev hk (b : Stage) : Color := dec b.1

def dh (b : Stage) (i : Fin 3) : M :=
  fderiv ℝ fromH b.1.1 (b.2 i)

def connection (b : Stage) : Sp3 TAlg :=
  admASlot 1 (hk b).1 (hk b).2 (dh b)

def initial (s : Slots) : RawSp :=
  admFromA 1 (connection s.1) (fun i => fderiv ℝ connection s.1 (s.2 i))

def state (s : Slots) : State :=
  stateOf (initial s)

abbrev Phi (v : Pair) := source ∘ slots v
abbrev data (v : Pair) := state ∘ slots v

/-! ### A time column

The three coframe legs are spatial, so decoding the state is always
regular: we can test slicing with an artificial time column.
-/

lemma spatial_det {m : Mat 4 4} (h : ∀ i : Fin 3, m 0 i.succ = 0) :
    m.det = m 0 0 * (m.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [h]

lemma spatial_inv {m : Mat 4 4} (hd : m.det ≠ 0)
    (h : ∀ i : Fin 3, m 0 i.succ = 0) :
    m⁻¹ 0 = tx (m 0 0)⁻¹ 0 := by
  have eq := Matrix.mul_nonsing_inv m hd.isUnit
  rw [spatial_det h] at hd
  have ne := (mul_ne_zero_iff.mp hd).1
  funext i
  apply mul_left_cancel₀ ne
  have h' := congrFun (congrFun eq 0) i
  rw [Matrix.mul_apply, Fin.sum_univ_succ] at h'
  simp only [h, zero_mul, Finset.sum_const_zero, add_zero] at h'
  rw [h']
  cases i using Fin.cases <;> simp [Ne.symm (Fin.succ_ne_zero _), ne]

lemma state_column (s : Slots) (a : TAlg) (i : Fin 4) (j : Fin 3) :
    (state s).cof a i j.succ = admLeg (hk s.1).1 j i := by
  fin_cases j <;> rfl

lemma state_spatial (s : Slots) (a : TAlg) (j : Fin 3) :
    (state s).cof a 0 j.succ = 0 := by
  rw [state_column, admLeg, tx_zero]

def synthetic : TAlg := (0, tx 1 0, 0, 0)

lemma state_time {s : Slots} (hp : s.1.1.1.PosDef) :
    TimeFrame ((state s).cof synthetic) := by
  have h : ((state s).cof synthetic) 0 0 = 1 := rfl
  have hd : ((state s).cof synthetic).det ≠ 0 := by
    have hs : ((state s).cof synthetic).submatrix Fin.succ Fin.succ = cholesky (hk s.1).1 := by
      ext i j
      rw [Matrix.submatrix_apply, state_column, admLeg, tx_succ]
      rfl
    rw [spatial_det (state_spatial s synthetic), hs, h, one_mul]
    exact (det_cholesky_pos (Change.fromH_posDef hp)).ne'
  refine ⟨hd, ?_⟩
  rw [spatial_inv hd (state_spatial s synthetic), h, inv_one]
  have hm := timeFrame_one.dt
  rw [spatial_inv timeFrame_one.det (by simp [Ne.symm (Fin.succ_ne_zero _)]),
    Matrix.one_apply_eq, inv_one] at hm
  exact hm

/-! ### Smoothness -/

def leadL : (Fin 3 → Stage) →L[ℝ] SourceColor :=
  LinearMap.toContinuousLinearMap {
    toFun := lead
    map_add' := by
      intros
      unfold lead
      simp [Finset.sum_add_distrib]
      rfl
    map_smul' := by
      intros
      unfold lead
      simp [← Finset.mul_sum]
      rfl
  }

lemma cd_source [Change.API] {s : Slots} (hp : s.1.1.1.PosDef) :
    ContDiffAt ℝ ∞ source s :=
  (leadL.contDiff.contDiffAt.comp s contDiffAt_snd).add
    ((Change.API.lower _ hp.det_pos).comp s contDiffAt_fst)

lemma cd_hk [Change.API] {b : Stage} (hp : b.1.1.PosDef) :
    ContDiffAt ℝ ∞ hk b :=
  (Change.API.dec hp.det_pos).comp b contDiffAt_fst

lemma cd_fromH [Change.API] {a : M} (hp : a.PosDef) :
    ContDiffAt ℝ ∞ fromH a :=
  ((Change.API.dec (z := (a, 0)) hp.det_pos).comp a
    (contDiffAt_id.prodMk contDiffAt_const)).fst

lemma cd_dh [Change.API] {b : Stage} (hp : b.1.1.PosDef) :
    ContDiffAt ℝ ∞ dh b :=
  contDiffAt_pi.mpr fun i =>
    (((cd_fromH hp).fderiv_right (by simp)).comp b contDiffAt_fst.fst).clm_apply
      (contDiffAt_pi.mp contDiffAt_snd i)

lemma cd_connection [Change.API] [InitialAPI] {b : Stage} (hp : b.1.1.PosDef) :
    ContDiffAt ℝ ∞ connection b := by
  have h := cd_admASlot (k := ∞) (h := (hk b).1) (Change.fromH_posDef hp) (hk b).2 (dh b) 1
  have j := ((cd_hk hp).fst.prodMk ((cd_hk hp).snd.prodMk (cd_dh hp)))
  exact h.comp b j

lemma cd_initial [Change.API] [InitialAPI] {s : Slots} (hp : s.1.1.1.PosDef) :
    ContDiffAt ℝ ∞ initial s :=
  (cd_admFromA _).contDiffAt.comp s
    (((cd_connection hp).comp s contDiffAt_fst).prodMk
      (contDiffAt_pi.mpr fun i =>
        (((cd_connection hp).fderiv_right (by simp)).comp s contDiffAt_fst).clm_apply
          (contDiffAt_pi.mp contDiffAt_snd i)))

lemma cd_state [Change.API] [InitialAPI] [StateAPI] {s : Slots} (hp : s.1.1.1.PosDef) :
    ContDiffAt ℝ ∞ state s :=
  (cd_stateOf ∞ (state_time hp)).comp s (cd_initial hp)

/-! ### Locality -/

variable {u v : Pair} {x : V 3}

lemma stage_congr (h : u =ᶠ[𝓝 x] v) : stage u x = stage v x :=
  Prod.ext h.eq_of_nhds (grad_congr (h.fun_comp Prod.fst))

lemma slots_congr (h : u =ᶠ[𝓝 x] v) : slots u x = slots v x :=
  Prod.ext (stage_congr h)
    (grad_congr (h.eventuallyEq_nhds.mono fun _ hy => stage_congr hy))

lemma stage_zero : stage 0 = 0 :=
  funext fun _ => Prod.ext rfl (funext fun _ => pd_zero)

lemma slots_zero : slots 0 = 0 := by
  unfold slots; rw [stage_zero]
  exact funext fun _ => Prod.ext rfl (funext fun _ => pd_zero)

lemma per_grad {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : V 3 → E}
    (h : PDE.IsPeriodic f) : PDE.IsPeriodic (grad f) := by
  intro x n
  rw [← grad_translate, show (fun y => f (y + _)) = f from funext fun _ => h _ n]

lemma per_stage (h : PDE.IsPeriodic v) : PDE.IsPeriodic (stage v) :=
  h.prodMk (per_grad (h.comp Prod.fst))

lemma per_slots (h : PDE.IsPeriodic v) : PDE.IsPeriodic (slots v) :=
  (per_stage h).prodMk (per_grad (per_stage h))

/-! ### Filter calculus -/

section
open scoped PayGrade

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type} {l : Filter ι} {k : ℕ∞ω}

lemma cd_grad {f : V 3 → E} (h : ContDiffAt ℝ (k + 1) f x) :
    ContDiffAt ℝ k (grad f) x :=
  contDiffAt_pi.mpr fun _ => h.pd _ le_rfl

lemma cd_stage (h : ContDiffAt ℝ (k + 1) v x) :
    ContDiffAt ℝ k (stage v) x :=
  (h.of_le le_self_add).prodMk (cd_grad h.fst)

lemma cd_slots (h : ContDiffAt ℝ (k + 2) v x) :
    ContDiffAt ℝ k (slots v) x := by
  rw [show k + 2 = k + 1 + 1 by rw [add_assoc]; rfl] at h
  exact ((cd_stage h).of_le le_self_add).prodMk (cd_grad (cd_stage h))

@[elab_without_expected_type]
lemma tends_grad {f : ι → V 3 → E} {g}
    (h : TendsCAt (k + 1) l f g x) :
    TendsCAt k l (fun i => grad (f i)) (grad g) x :=
  .pi fun j => (h.fderiv_right le_rfl).clm_apply (tendsCAt_fixed (c := Pi.single j 1))

variable {f g : ι → Pair}

lemma tends_stage (h : TendsCAt (k + 1) l f v x) :
    TendsCAt k l (fun i => stage (f i)) (stage v) x :=
  (h.of_le le_self_add).prodMk (tends_grad h.fst)

lemma tends_slots (h : TendsCAt (k + 2) l f v x) :
    TendsCAt k l (fun i => slots (f i)) (slots v) x := by
  rw [show k + 2 = k + 1 + 1 by rw [add_assoc]; rfl] at h
  exact ((tends_stage h).of_le le_self_add).prodMk (tends_grad (tends_stage h))

variable {n : ℕ} {c : ι → ℝ}

lemma slope_grad {p q : ι → V 3 → E} {a b}
    (hp : TendsCAt (n+1:ℕ) l p a x) (hq : TendsCAt (n+1:ℕ) l q a x)
    (h : TendsCAt (n+1:ℕ) l (fun i => c i • (q i - p i)) b x) :
    TendsCAt n l (fun i => c i • (grad (q i) - grad (p i))) (grad b) x := by
  refine (tends_grad (k := n) h).congr ?_ .rfl
  filter_upwards [hp.eventually_differentiableAt (by paygrade),
    hq.eventually_differentiableAt (by paygrade)] with z hp hq
  funext j; rw [grad, pd_const_smul, pd_sub hq hp]; rfl

lemma slope_slots (hf : TendsCAt (n+2:ℕ) l f v x) (hg : TendsCAt (n+2:ℕ) l g v x)
    (h : TendsCAt (n+2:ℕ) l (fun i => c i • (g i - f i)) u x) :
    TendsCAt n l (fun i => c i • (slots (g i) - slots (f i))) (slots u) x := by
  have hs : TendsCAt (n+1:ℕ) l (fun i => c i • (stage (g i) - stage (f i))) (stage u) x :=
    (h.of_le (by paygrade)).prodMk (slope_grad (n := n+1) hf.fst hg.fst h.fst)
  exact (hs.of_le (by paygrade)).prodMk (slope_grad (tends_stage hf) (tends_stage hg) hs)

variable {F : Slots → E}

def linearization (F : Slots → E) (v u : Pair) (x : V 3) : E :=
  fderiv ℝ F (slots v x) (slots u x)

lemma linearization_zero (F : Slots → E) (v : Pair) : linearization F v 0 = 0 := by
  funext x; rw [linearization, slots_zero, Pi.zero_apply, map_zero]; rfl

lemma slope [CompleteSpace E]
    (hf : TendsCOn (n+2:ℕ) l f v univ) (hg : TendsCOn (n+2:ℕ) l g v univ)
    (h : TendsCOn (n+2:ℕ) l (fun i => c i • (g i - f i)) u univ)
    (hF : ∀ x, ContDiffAt ℝ ∞ F (slots v x)) :
    TendsCOn n l
      (fun i => c i • (F ∘ slots (g i) - F ∘ slots (f i)))
      (linearization F v u) univ :=
  fun x hx => (tends_slots (k := n) (hf x hx)).smul_sub_post
    (tends_slots (hg x hx)) (slope_slots (hf x hx) (hg x hx) (h x hx))
    (hF x).tendsCAt (by paygrade) (by paygrade)

end

/-! ### Identification -/

lemma Phi_eq (hc : ContDiff ℝ 2 v) :
    Phi v = Contract.phi (N (-3)) v := by
  funext x
  suffices h : lead (grad (stage v) x) = L v x from
    congrArg (· + N (-3) v x) h
  have hs := (cd_stage (k := 1) (x := x) hc.contDiffAt).differentiableAt one_ne_zero
  have h1 (i j) : (pd i (stage v) x).2 j = pd i (pd j (fst v)) x :=
    (congrFun (pd_snd hs) j).symm.trans (pd_apply hs.snd j).symm
  have h2 (i) : (pd i (stage v) x).1.2 = pd i (snd v) x :=
    (congrArg Prod.snd (pd_fst hs)).symm.trans (pd_snd hs.fst).symm
  simp only [lead, grad, h1, h2, L]

lemma decoded [Change.API] {k : ℕ∞ω} (hk : k ≤ ∞)
    (hv : Constraint.Valid v) (hc : ContDiff ℝ k v) :
    DataAt k (decode v) x := by
  have hd := Change.decode_valid hv
  exact ⟨((Change.API.dec (hv.2 x).det_pos).of_le hk).comp x hc.contDiffAt,
    .of_forall fun y => ⟨hd.2 y, (hd.1 y).2⟩⟩

lemma vac_iff [Change.API] (hv : Constraint.Valid v) (hc : ContDiff ℝ 2 v) :
    Data.VacAtΛ (decode v) (-3) x ↔ Phi v x = 0 := by
  have hd := decoded (x := x) (by decide) hv hc
  have e := Change.API.identity_at (-3) (hd.valid.mono fun _ hy => ⟨hy.pos, hy.symm⟩) hd.cd
  rw [Change.encode_decode hv] at e
  rw [Phi_eq hc]
  change _ ↔ L v x + N (-3) v x = 0
  rw [← e, res_zero _ (Change.decode_valid hv)]
  exact ⟨fun h => ⟨h.ham, h.mom⟩,
    fun h => ⟨hd.valid.self_of_nhds, h.1, h.2⟩⟩

lemma initial_eq [Change.API] [InitialAPI]
    (hv : Constraint.Valid v) (hc : ContDiff ℝ 2 v) :
    initial (slots v x) = adm 1 (decode v) x := by
  have h : connection ∘ stage v = admA 1 (decode v) := by
    funext y
    have hd : parts3 (Data.h (decode v)) y = dh (stage v y) :=
      funext fun _ => pd_comp (g := fromH) ((cd_fromH (hv.2 y)).differentiableAt (by simp))
        (hc.fst.differentiable (by decide) y)
    rw [admA, hd]
    rfl
  rw [adm, ← h]
  refine congrArg (admFromA 1 (connection (stage v x))) ?_
  have hs := (cd_stage (k := 1) (x := x) hc.contDiffAt).differentiableAt one_ne_zero
  have ha := cd_connection (b := stage v x) (hv.2 x)
  exact funext fun _ => (pd_comp (ha.differentiableAt (by simp)) hs).symm

lemma data_eq [Change.API] [InitialAPI]
    (hv : Constraint.Valid v) (hc : ContDiff ℝ 2 v) :
    data v = stateOf ∘ adm 1 (decode v) :=
  funext fun _ => congrArg stateOf (initial_eq hv hc)

lemma compatible [Change.API] [InitialAPI] [StateAPI]
    (hv : Constraint.Valid v) (hc : ContDiff ℝ 4 v)
    (hz : Phi v x = 0)
    {P : Problem} (hcP : P.c = 1) :
    P.Initial (data v) 1 x := by
  have hd := decoded (x := x) (by decide) hv hc
  have h₂ := hc.of_le (show (2 : ℕ∞ω) ≤ 4 by decide)
  have hz' : charge 1 (decode v) x = 0 := by
    rw [charge_zero_iff hd.valid.self_of_nhds, mul_one]
    exact (vac_iff hv h₂).mpr hz
  have he := exact_adm hd 1
  rw [hz'] at he
  rw [data_eq hv h₂]
  apply Gauge.initial_stateOf (a := synthetic) he _ _ hcP
  · exact (cd_adm (k := 2) hd.cd hd.valid.self_of_nhds.pos 1).continuousAt
  · rw [← initial_eq hv h₂]
    exact state_time (s := slots v x) (hv.2 x)

/-! ### Top parts

We use a one-derivative stagger (H one smoother than K). The top part
feeds into the last stage, so in particular changes of the coframe
itself do not contribute there.
-/

section

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma path (p u : E) : HasDerivAt (fun t : ℝ => p + t • u) u 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add p

private lemma response {f : E → F} {p} (h : ContDiffAt ℝ ∞ f p) (u : E) :
    HasDerivAt (fun t : ℝ => f (p + t • u)) (fderiv ℝ f p u) 0 :=
  HasFDerivAt.comp_hasDerivAt 0 (by
    rw [zero_smul, add_zero]
    exact (h.differentiableAt (by simp)).hasFDerivAt) (path p u)

private lemma response_eq {f : E → F} {p u a} (h : ContDiffAt ℝ ∞ f p)
    (he : ∀ t : ℝ, f (p + t • u) = f p + t • a) :
    fderiv ℝ f p u = a :=
  (response h u).unique (by rw [funext he]; exact path _ _)

end

def stripe (p : V 3) (u : Color) : Stage :=
  ((0, u.2), fun i => p i • u.1)

def edge (p : V 3) (u : Color) : Slots :=
  (0, fun i => p i • stripe p u)

def action (p : V 3) (u : Color) : SourceColor :=
  (p ⬝ᵥ (u.1 *ᵥ p), u.2 *ᵥ p)

lemma lead_edge (p : V 3) (u : Color) : lead (edge p u).2 = action p u := by
  ext
  · change ∑ i, ∑ j, (p i) * ((p j) * u.1 i j) = ∑ i, p i * ∑ j, u.1 i j * p j
    simp [Finset.mul_sum, mul_comm]
  · rename_i i
    change ∑ j, p j * u.2 i j = ∑ j, u.2 i j * p j
    simp [mul_comm]

lemma d_source_edge [Change.API] {s : Slots} (hp : s.1.1.1.PosDef) (p : V 3) (u : Color) :
    fderiv ℝ source s (edge p u) = action p u := by
  apply response_eq (cd_source hp)
  intro t
  rw [← lead_edge]
  change leadL (s.2 + t • (edge p u).2) + Change.lower (-3) (s.1 + t • 0) =
    leadL s.2 + Change.lower (-3) s.1 + t • leadL (edge p u).2
  rw [map_add, map_smul, smul_zero, add_zero, add_right_comm]

/-- Connection response to a K change only. -/
def boost (v : V 3) : TAlg := (0, 0, 0, v, 0)

def boostField (h K : M) (i : Fin 3) : TAlg :=
  boost ((cholesky h)⁻¹ᵀ *ᵥ fromK h K i)

lemma fromK_shift (h k K : M) (t : ℝ) :
    fromK h (k + t • K) = fromK h k + t • fromK h K := by
  rw [fromK, mul_add, mul_smul_comm, add_mul, smul_mul_assoc, Matrix.trace_add,
    Matrix.trace_smul, smul_eq_mul, add_div, mul_div_assoc, add_smul, mul_smul,
    fromK, fromK, smul_sub]
  abel

lemma A_shift (h k dK : M) (dh' : Sp3 M) (t : ℝ) (i) :
    admASlot 1 h (k + t • dK) dh' i =
    admASlot 1 h k dh' i + t • boost ((cholesky h)⁻¹ᵀ *ᵥ dK i) := by
  have h1 : (k + t • dK) i = k i + t • dK i := rfl
  dsimp only [admASlot, admGamma]
  rw [h1, Matrix.mulVec_add, Matrix.mulVec_smul]
  exact aux _ _ _ _ _
where
  aux (a d : V 4) (b c : V 3) (R : M) :
      (show TAlg from (0, a, d, spinSlots (b + t • c) R)) =
      (show TAlg from (0, a, d, spinSlots b R)) + t • boost c := by vring

lemma d_connection_stripe [Change.API] [InitialAPI]
    {b : Stage} (hp : b.1.1.PosDef) (p : V 3) (K : M) :
    fderiv ℝ connection b (stripe p (0, K)) = boostField (hk b).1 K := by
  apply response_eq (cd_connection hp)
  intro t
  have e : b + t • stripe p (0, K) = ((b.1.1, b.1.2 + t • K), b.2) := by
    ext
    · simp [stripe]
    · rfl
    · simp [stripe]
  rw [e]
  funext i
  change admASlot 1 (hk b).1 (fromK (hk b).1 (b.1.2 + t • K)) (dh b) i = _
  rw [fromK_shift, A_shift]
  rfl

def curlPart (da : Sp3 (Sp3 TAlg)) (i : Fin 3) : LorAlg :=
  (curl3 da i).γ

def responseR (p : V 3) (h K : M) : Sp3 LorAlg :=
  curlPart (fun i => p i • boostField h K)

lemma responseR_boost (p : V 3) (h K : M) :
    (fun i => (responseR p h K i).2) = 0 := by
  unfold responseR boostField
  exact aux _
where
  aux (v : Fin 3 → V 3) :
      (fun i => (curlPart (fun j => p j • (boost ∘ v)) i).2) = 0 := by vring

lemma curl_add (a : Sp3 TAlg) (da Z : Sp3 (Sp3 TAlg)) (t : ℝ) :
    (admFromA 1 a (da + t • Z)).r =
      (admFromA 1 a da).r + t • curlPart Z :=
  aux _
where
  aux (v : Sp3 TAlg) :
      (fun i => ((curl3 (da + t • Z) + v) i).γ) =
        (fun i => ((curl3 da + v) i).γ) + t • curlPart Z := by vring

lemma keep_base (s : Slots) (p : V 3) (u : Color) (t : ℝ) :
    (s + t • edge p u).1 = s.1 := by simp [edge]

lemma initial_shift [Change.API] [InitialAPI]
    {s : Slots} (hp : s.1.1.1.PosDef) (p : V 3) (K : M) (t : ℝ) :
    (initial (s + t • edge p (0, K))).r =
      (initial s).r + t • responseR p (hk s.1).1 K := by
  have h : (fun i => fderiv ℝ connection s.1 ((s + t • edge p (0, K)).2 i)) =
      (fun i => fderiv ℝ connection s.1 (s.2 i)) +
        t • (fun i => p i • boostField (hk s.1).1 K) := by
    funext i
    change fderiv ℝ connection s.1 (s.2 i + t • p i • stripe p (0, K)) = _
    rw [map_add, map_smul, map_smul, d_connection_stripe hp]; rfl
  unfold initial
  rw [keep_base, h, curl_add]; rfl

lemma state_cof_shift (s : Slots) (a : TAlg) (p : V 3) (u : Color) (t : ℝ) :
    (state (s + t • edge p u)).cof a = (state s).cof a := by
  change legsMat (legs (join a (connection _))) = _
  rw [keep_base]; rfl

private lemma get_add (r s : Two LorAlg) : (r + s).get = r.get + s.get := by vring
private lemma get_smul (t : ℝ) (r : Two LorAlg) : (t • r).get = t • r.get := by vring

private lemma cadd (m : Mat 4 4) (u v : Spin) :
    curvature m (u + v) = curvature m u + curvature m v := by
  have d : diagonal (tail (u + v)) = diagonal (tail u) + diagonal (tail v) := by vring
  refine Two.ext fun i j => ?_
  simp only [curvature, d, get_add, Pi.add_apply, pull₂_get, sum4_eq, smul_add,
    Finset.sum_add_distrib]

private lemma csmul (m : Mat 4 4) (t : ℝ) (u : Spin) :
    curvature m (t • u) = t • curvature m u := by
  have d : diagonal (tail (t • u)) = t • diagonal (tail u) := by vring
  refine Two.ext fun i j => ?_
  simp only [curvature, d, get_smul, Pi.smul_apply, pull₂_get, sum4_eq, Finset.smul_sum,
    smul_comm t]

/-- The part of a state used here at fixed coframe. -/
private def image (m : Mat 4 4) : State →L[ℝ] LorAlg × Sp3 LorAlg :=
  LinearMap.toContinuousLinearMap {
    toFun w := (w.ψ, (curvature m w.spin).2)
    map_add' u v :=
      have h := congrArg Prod.snd (cadd m u.spin v.spin)
      Prod.ext rfl h
    map_smul' t u :=
      have h := congrArg Prod.snd (csmul m t u.spin)
      Prod.ext rfl h
  }

private lemma image_state [StateAPI] {s : Slots} (hp : s.1.1.1.PosDef) (a : TAlg) :
    image ((state s).cof a) (state s) = (0, (initial s).r) := by
  refine Prod.ext rfl ?_
  have h : ((state s).raw 1 a).spatial = initial s :=
    (raw_spatial _ _).trans (spatialOf_stateOf (state_time hp))
  have h' : ((1:ℝ) • curvature ((state s).cof a) (state s).spin).2 = (initial s).r :=
    congrArg RawSp.r h
  rw [one_smul] at h'
  exact h'

private lemma d_image [Change.API] [InitialAPI] [StateAPI]
    {s : Slots} (hp : s.1.1.1.PosDef) (a : TAlg) (p : V 3) (K : M) :
    image ((state s).cof a) (fderiv ℝ state s (edge p (0, K))) =
      (0, responseR p (hk s.1).1 K) := by
  have h (t : ℝ) :
      image ((state s).cof a) (state (s + t • edge p (0, K))) =
        (0, (initial s).r) + t • (0, responseR p (hk s.1).1 K) := by
    rw [← state_cof_shift s a p (0, K) t, image_state (by rw [keep_base]; exact hp),
      initial_shift hp]
    simp
  have hd := (image ((state s).cof a)).hasFDerivAt.comp_hasDerivAt 0
    (response (cd_state hp) (edge p (0, K)))
  apply hd.unique
  rw [show (_ ∘ _) = _ from funext h]
  exact path _ _

/-! ### Projected rank test

The leading polarization produced by a K-only stripe carries only
a boost, not a rotation, in the spatial curvature. In our time-adapted
coframe this stays purely boost in coframe components. Thus if testing
against a null wave branch gives zero, Dirac algebra forces it all to
vanish. Finally curl has full rank here on transverse-traceless input.
-/

lemma boost_pull {q : Two LorAlg} {m : Mat 4 4}
    (hm : ∀ i : Fin 3, m 0 i.succ = 0)
    (hq : (fun i => (q.2 i).2) = 0) :
    (fun i => ((pull₂ m q).2 i).2) = 0 := by
  vring_mod [hm 0, hm 1, hm 2, hq]

open Sweep.Symbol

lemma co_injective {z : V 4} (hn : z 0 ≠ 0) {u : Spin}
    (ht : u 0 = 0) (hb : (fun i => (tail u i).2) = 0)
    (hz : coCliff z u = 0) : u = 0 := by
  suffices h : z 0 • u = 0 from (smul_eq_zero.mp h).resolve_left hn
  rw [coCliff_apply, cliff_apply] at hz
  vring_mod [ht, hb, hz]

attribute [local irreducible] Symbol.co cliff spin symbol

private lemma mdot_t (q : V 4) (b : ℝ) : mdot q (tx b 0) = -(q 0 * b) := by vring

private lemma cliff_t (b : ℝ) (u : Spin) : cliff (tx b 0) u = b • u := by
    rw [cliff_apply]; vring

lemma projection_boost {m : Mat 4 4} (ht : TimeFrame m)
    (hm : ∀ i : Fin 3, m 0 i.succ = 0) {ξ : V 4} (hne : ξ ≠ 0) (hn : g m ξ ξ = 0)
    {u v : State} (he : raySymbol m dt u = raySymbol m ξ v)
    (hz : u.spin 0 = 0)
    (hb : (fun i => ((curvature m u.spin).2 i).2) = 0) :
    u.spin = 0 := by
  have h0 : frame m dt = tx (m 0 0)⁻¹ 0 := by
    rw [frame_apply, dt, Matrix.mulVec_single_one]
    exact spatial_inv ht.det hm
  have h1 : frame m ξ 0 * (m 0 0)⁻¹ ≠ 0 := by
    have h := null_dt ht hn hne
    rwa [g_eq, h0, mdot_t, neg_ne_zero] at h
  have hi (i : Fin 3) : m⁻¹ 0 i.succ = 0 := by
    rw [spatial_inv ht.det hm, tx_succ]; rfl
  have h := boost_pull hi hb
  rw [curvature, ← pull₂_mul, Matrix.mul_nonsing_inv _ ht.det.isUnit, pull₂_one] at h
  apply co_injective (mul_ne_zero_iff.mp h1).1 hz h
  have he' : (m 0 0)⁻¹ • u.spin = spin m ξ v.spin := by
    rw [raySymbol, raySymbol, principal_rank, principal_rank, symbol_apply, symbol_apply,
      spin_eq m dt, h0, cliff_t] at he
    exact congrArg State.spin he
  have key : co m ξ (spin m ξ v.spin) = 0 := by
    rw [← mul_apply_eq_comp, co_spin, hn, zero_smul]; rfl
  rw [← he', map_smul, co_eq] at key
  exact (smul_eq_zero.mp key).resolve_left (mul_ne_zero_iff.mp h1).2

private lemma boost_curl {p : V 3} {v : Fin 3 → V 3}
    (h : curlPart (fun i => p i • (boost ∘ v)) = 0) (i j : Fin 3) :
    p i • v j = p j • v i := by
  have eq : (fun i j => p i • v j) = (fun i j => p j • v i) := by vring_mod [h]
  exact congrFun (congrFun eq i) j

lemma positive_dot {h : M} (hp : h.PosDef) {p : V 3} (hne : p ≠ 0) :
    0 < p ⬝ᵥ h *ᵥ p := by simpa using hp.dotProduct_mulVec_pos hne

lemma curl_zero {p w : V 3} {k : M}
    (hs : k.IsSymm) (ht : k *ᵥ w = 0) (hne : p ⬝ᵥ w ≠ 0)
    (hr : ∀ i j, p i • k j = p j • k i) :
    k = 0 := by
  ext j l
  have hj (i) : p i * k j l = p j * k l i := by
    rw [hs.apply i l]; exact congrFun (hr i j) l
  apply (mul_eq_zero.mp _).resolve_left hne
  calc
    p ⬝ᵥ w * k j l = ∑ i, p j * (k l i * w i) := by
      rw [dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_right_comm, hj i, mul_assoc]
    _ = p j * (k *ᵥ w) l := by rw [← Finset.mul_sum]; rfl
    _ = 0 := by rw [ht]; exact mul_zero _

structure TT (p : V 3) (h K : M) : Prop where
  symm : K.IsSymm
  transverse : K *ᵥ p = 0
  trace : (h * K).trace = 0

lemma responseR_injective {p : V 3} {h K : M}
    (hp : h.PosDef) (hne : p ≠ 0) (htt : TT p h K)
    (hz : responseR p h K = 0) :
    K = 0 := by
  have hc : IsUnit (cholesky h)⁻¹ᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv]
    exact (isUnit_det_cholesky hp).inv
  have hs : h.IsSymm := by simpa [Matrix.IsSymm] using hp.isHermitian.eq
  have ht : fromK h K *ᵥ (h⁻¹ *ᵥ p) = 0 := by
    rw [fromK, htt.trace, zero_div, zero_smul, sub_zero, ← Matrix.mulVec_mulVec,
      mulVec_inv_mulVec₀ hp.det_pos.ne', ← Matrix.mulVec_mulVec,
      htt.transverse, Matrix.mulVec_zero]
  have hk : fromK h K = 0 := by
    apply curl_zero (Change.fromK_symm hs htt.symm) ht (positive_dot hp.inv hne).ne'
    intro i j
    apply Matrix.mulVec_injective_of_isUnit hc
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul]
    exact boost_curl (v := fun i => _ *ᵥ fromK h K i) hz i j
  rw [← Change.toK_fromK hp.det_pos K, hk]
  simp [toK]

lemma test_edge [Change.API] [InitialAPI] [StateAPI]
    {s : Slots} (hp : s.1.1.1.PosDef) {a : TAlg} {ξ : V 4}
    (ht : TimeFrame ((state s).cof a)) (hn : g ((state s).cof a) ξ ξ = 0)
    (hne : sp ξ ≠ 0)
    {K : M} (htt : TT (sp ξ) (hk s.1).1 K) {w : State}
    (h : raySymbol ((state s).cof a) dt (fderiv ℝ state s (edge (sp ξ) (0, K))) =
      raySymbol ((state s).cof a) ξ w) :
    K = 0 := by
  have him := d_image hp a (sp ξ) K
  have hq : (curvature ((state s).cof a)
      (fderiv ℝ state s (edge (sp ξ) (0, K))).spin).2 =
      responseR (sp ξ) (hk s.1).1 K :=
    congrArg Prod.snd him
  have hξ : ξ ≠ 0 := by rintro rfl; exact hne rfl
  have hz := projection_boost ht (state_spatial s a) hξ hn h (congrArg Prod.fst him)
    (by rw [hq]; exact responseR_boost ..)
  apply responseR_injective (h := (hk s.1).1) (Change.fromH_posDef hp) hne htt
  rw [← hq, hz]
  exact congrArg Prod.snd ((image ((state s).cof a)).map_zero)

/-! ### Two inputs -/

variable {p : V 3} {h : M}

lemma TT.add {A B : M} (ha : TT p h A) (hb : TT p h B) :
    TT p h (A + B) where
  symm := ha.symm.add hb.symm
  transverse := by rw [Matrix.add_mulVec, ha.transverse, hb.transverse, add_zero]
  trace := by rw [mul_add, Matrix.trace_add, ha.trace, hb.trace, add_zero]

lemma TT.smul {A : M} (ha : TT p h A) (c : ℝ) :
    TT p h (c • A) where
  symm := ha.symm.smul c
  transverse := by rw [Matrix.smul_mulVec, ha.transverse, smul_zero]
  trace := by rw [mul_smul_comm, Matrix.trace_smul, ha.trace, smul_zero]

lemma transverse_basis (hne : p ≠ 0) :
    ∃ (i j : Fin 3) (e f : V 3),
      e i = 1 ∧ e j = 0 ∧ f i = 0 ∧ f j = 1 ∧ e ⬝ᵥ p = 0 ∧ f ⬝ᵥ p = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, p k ≠ 0 := by
    by_contra! hh; exact hne (funext hh)
  obtain ⟨i, j, hij, hi, hj⟩ : ∃ i j, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
    fin_cases k <;> decide
  let v r := (Pi.single r 1 : V 3) - (p r / p k) • Pi.single k 1
  have hv (r) : v r ⬝ᵥ p = 0 := by simp [v, smul_dotProduct, hk]
  exact ⟨i, j, v i, v j, by simp [v, hi], by simp [v, hij.symm, hj],
    by simp [v, hij, hi], by simp [v, hj], hv i, hv j⟩

lemma square_symm (f : V 3) : (Matrix.vecMulVec f f).IsSymm :=
  Matrix.transpose_vecMulVec ..

lemma mixed_symm (e f : V 3) :
    (Matrix.vecMulVec e f + Matrix.vecMulVec f e).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_vecMulVec,
    Matrix.transpose_vecMulVec, add_comm]

lemma kill_trace (hh : h.PosDef) {A : M} (ha : A.IsSymm) (hat : A *ᵥ p = 0)
    {i : Fin 3} {f : V 3} (hfi : f i = 0) (hf : f ≠ 0) (hfp : f ⬝ᵥ p = 0) :
    ∃ K, TT p h K ∧ K i = A i := by
  let B := Matrix.vecMulVec f f
  have ht : (h * B).trace ≠ 0 := by
    unfold B
    rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
    exact (positive_dot hh hf).ne'
  have hb : B *ᵥ p = 0 := by simp [B, Matrix.vecMulVec_mulVec, hfp]
  refine ⟨A - ((h * A).trace / (h * B).trace) • B,
    ⟨ha.sub ((square_symm f).smul _), ?_, ?_⟩, ?_⟩
  · rw [Matrix.sub_mulVec, Matrix.smul_mulVec, hat, hb, smul_zero, sub_zero]
  · rw [mul_sub, Matrix.trace_sub, mul_smul_comm, Matrix.trace_smul, smul_eq_mul,
      div_mul_cancel₀ _ ht, sub_self]
  · funext j; simp [B, Matrix.vecMulVec_apply, hfi]

structure PairTT (p : V 3) (h : M) (K : Part → M) : Prop where
  tt : ∀ i, TT p h (K i)
  independent : ∀ c : Part → ℝ, c 0 • K 0 + c 1 • K 1 = 0 → ∀ i, c i = 0

lemma pairTT_exists (hh : h.PosDef) (hne : p ≠ 0) : ∃ K, PairTT p h K := by
  obtain ⟨i, j, e, f, hei, hej, hfi, hfj, he, hf⟩ := transverse_basis hne
  have hf' : f ≠ 0 := by rintro rfl; simp at hfj
  obtain ⟨A, ha, hai⟩ := kill_trace hh (square_symm e)
    (by simp [Matrix.vecMulVec_mulVec, he]) hfi hf' hf
  obtain ⟨B, hb, hbi⟩ := kill_trace hh (mixed_symm e f)
    (by simp [Matrix.add_mulVec, Matrix.vecMulVec_mulVec, he, hf]) hfi hf' hf
  refine ⟨![A, B], Fin.forall_fin_two.mpr ⟨ha, hb⟩, ?_⟩
  intro c h
  change c 0 • A + c 1 • B = 0 at h
  refine Fin.forall_fin_two.mpr ⟨?_,?_⟩
  · simpa only [Matrix.add_apply, Matrix.smul_apply, hai, hbi, Matrix.vecMulVec_apply,
      hei, hfi, Matrix.zero_apply, mul_zero, zero_mul, mul_one, add_zero,
      smul_eq_mul] using congrFun (congrFun h i) i
  · simpa only [Matrix.add_apply, Matrix.smul_apply, hai, hbi, Matrix.vecMulVec_apply,
      hei, hej, hfi, hfj, Matrix.zero_apply, mul_zero, mul_one, add_zero, zero_add,
      smul_eq_mul] using congrFun (congrFun h i) j

lemma edge_linear (p : V 3) (s t : ℝ) (A B : M) :
    edge p (0, s • A + t • B) = s • edge p (0, A) + t • edge p (0, B) := by
  have e : stripe p (0, s • A + t • B) = s • stripe p (0, A) + t • stripe p (0, B) := by
    ext <;> simp [stripe]
  refine Prod.ext (by simp [edge]) ?_
  funext i
  change p i • stripe p (0, s • A + t • B) = s • p i • stripe p (0, A) + t • p i • stripe p (0, B)
  rw [e, smul_add, smul_comm _ s, smul_comm _ t]

lemma launch [Change.API] [InitialAPI] [StateAPI]
    {s : Slots} (hp : s.1.1.1.PosDef) {a : TAlg} {ξ : V 4}
    (ht : TimeFrame ((state s).cof a))
    (hn : g ((state s).cof a) ξ ξ = 0) (hne : sp ξ ≠ 0)
    {K} (hk : PairTT (sp ξ) (hk s.1).1 K) {amp : Part → Script}
    {n : ℕ} (hc : ∀ i j, ContDiff ℝ n (amp i j))
    (he : ∀ i, amp i 0 x = fderiv ℝ state s (edge (sp ξ) (0, K i))) :
    Launch n x ((state s).cof a) ξ amp := by
  refine ⟨hc, ?_⟩
  intro c w h
  apply hk.independent
  refine test_edge hp ht hn hne (((hk.tt 0).smul _).add ((hk.tt 1).smul _)) (w := w) ?_
  rw [edge_linear, map_add, map_smul, map_smul, ← he, ← he]
  rw [Fin.sum_univ_two] at h
  exact h

/-! ### Top right inverse -/

def dual (p : V 3) : V 3 :=
  (p ⬝ᵥ p)⁻¹ • p

def raise (p v : V 3) : M :=
  Matrix.vecMulVec v (dual p) + Matrix.vecMulVec (dual p) v -
    (v ⬝ᵥ p) • Matrix.vecMulVec (dual p) (dual p)

def spread (p : V 3) (b : SourceColor) : Color :=
  (b.1 • Matrix.vecMulVec (dual p) (dual p), raise p b.2)

lemma raise_symm (p v : V 3) : (raise p v).IsSymm :=
  (mixed_symm _ _).sub ((square_symm _).smul _)

lemma spread_symm (p : V 3) (b : SourceColor) :
    (spread p b).1.IsSymm ∧ (spread p b).2.IsSymm :=
  ⟨(square_symm _).smul _, raise_symm _ _⟩

lemma raise_zero (p : V 3) : raise p 0 = 0 := by simp [raise]

lemma spread_zero (p : V 3) : spread p 0 = 0 := by simp [spread, raise_zero]

lemma dual_dot (hne : p ≠ 0) : dual p ⬝ᵥ p = 1 := by
  rw [dual, smul_dotProduct, smul_eq_mul,
    inv_mul_cancel₀ (mt dotProduct_self_eq_zero.mp hne)]

lemma tensor_vec (u v w : V 3) : Matrix.vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  rw [Matrix.vecMulVec_mulVec]
  funext i; exact mul_comm ..

lemma raise_proj (hne : p ≠ 0) (v : V 3) : raise p v *ᵥ p = v := by
  rw [raise, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, tensor_vec, tensor_vec,
    tensor_vec, dual_dot hne, one_smul, one_smul, add_sub_cancel_right]

lemma spread_proj (hne : p ≠ 0) (b : SourceColor) : action p (spread p b) = b := by
  refine Prod.ext ?_ (raise_proj hne b.2)
  dsimp only [action, spread]
  rw [Matrix.smul_mulVec, tensor_vec, dual_dot hne, one_smul, dotProduct_smul,
    dotProduct_comm, dual_dot hne, smul_eq_mul, mul_one]

variable {k : ℕ∞ω} {f g : V 3 → V 3}

lemma cd_dual (hf : ContDiffAt ℝ k f x) (hne : f x ≠ 0) :
    ContDiffAt ℝ k (fun y => dual (f y)) x :=
  ((hf.dotProduct hf).inv (mt dotProduct_self_eq_zero.mp hne)).smul hf

lemma cd_tensor (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x) :
    ContDiffAt ℝ k (fun y => Matrix.vecMulVec (f y) (g y)) x :=
  contDiffAt_matrix.mpr fun i j =>
    (contDiffAt_pi.mp hf i).mul (contDiffAt_pi.mp hg j)

lemma cd_raise (hf : ContDiffAt ℝ k f x) (hne : f x ≠ 0)
    (hg : ContDiffAt ℝ k g x) :
    ContDiffAt ℝ k (fun y => raise (f y) (g y)) x :=
  have hd := cd_dual hf hne
  ((cd_tensor hg hd).add (cd_tensor hd hg)).sub ((hg.dotProduct hf).smul (cd_tensor hd hd))

lemma cd_spread (hf : ContDiffAt ℝ k f x) (hne : f x ≠ 0)
    {b : V 3 → SourceColor} (hb : ContDiffAt ℝ k b x) :
    ContDiffAt ℝ k (fun y => spread (f y) (b y)) x :=
  have hd := cd_dual hf hne
  (hb.fst.smul (cd_tensor hd hd)).prodMk (cd_raise hf hne hb.snd)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Foundation
