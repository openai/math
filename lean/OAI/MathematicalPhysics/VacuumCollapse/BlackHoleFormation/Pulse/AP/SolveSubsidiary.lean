module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveUniqueAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveAPUnique
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveShield
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveResidual
import OAI.MathematicalPhysics.VacuumCollapse.VIPulseAPSystemCalc
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Operator
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Syz.Identities

/-!
# Constraint propagation and AP uniqueness

We use the energy theorem `Operator.vanish` including for a
subsidiary system: a depth ODE coupled to a copy of the original
principal operator.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false

noncomputable section
open SmoothBranching

open Filter Set
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-! ## Coupling the system with pure depth transport -/

namespace Operator
namespace Pairing

abbrev Form (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E →L[ℝ] ℝ

variable {F E : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  (G : Form F)
  (H : Form E)
  (M : Fin 4 → Pt → E →L[ℝ] E)

open ContinuousLinearMap

def pair : Form (F × E) :=
  G.bilinearComp (fst ..) (fst ..) + H.bilinearComp (snd ..) (snd ..)

def weight (i : Fin 4) : ℝ := if i = 3 then 1 else 0

variable (F) in
def mat (i : Fin 4) (p : Pt) : F × E →L[ℝ] F × E :=
  (weight i • ContinuousLinearMap.id ℝ F).prodMap (M i p)

lemma pair_apply (x y) : pair G H x y = G x.1 y.1 + H x.2 y.2 := rfl

variable {p : Pt}

lemma mat_apply (x) (i) : mat F M i p x = (weight i • x.1, M i p x.2) := rfl

lemma graph_eq (x) (d) : graph (mat F M) p d x = (x.1, graph M p d x.2) := by
  simp [graph, mat_apply, weight]

lemma symbol_eq (x φ) :
    symbol (mat F M) p φ x = (fderiv ℝ φ p dw • x.1, symbol M p φ x.2) := by
  simp only [symbol, sum_apply, smul_apply, mat_apply]
  apply Prod.ext
  · simp [weight, Fin.sum_univ_four, leg]
  · rw [Prod.snd_sum]; rfl

lemma apply_eq {f : Pt → F} {u : Pt → E} (df : DifferentiableAt ℝ f p)
    (du : DifferentiableAt ℝ u p) :
    Operator.apply (mat F M) (fun q => (f q, u q)) p = (fderiv ℝ f p dw, Operator.apply M u p) := by
  simp only [Operator.apply, (df.hasFDerivAt.prodMk du.hasFDerivAt).fderiv, mat_apply]
  apply Prod.ext
  · simp [weight, Fin.sum_univ_four, leg]
  · rw [Prod.snd_sum]; rfl

variable {G H M} {K : Set Pt}

lemma regular [FiniteDimensional ℝ F] [FiniteDimensional ℝ E]
    (en : PDE.IsEnergy G) (r : Regular K H M) :
    Regular K (pair G H) (mat F M) where
  mats p hp i := by
    obtain ⟨_, mem, c⟩ := (r.mats p hp i).contDiffOn le_rfl (by simp)
    refine ContDiffOn.contDiffAt (contDiffOn_clm_apply.mpr fun v => ?_) mem
    exact contDiffOn_const.prodMk (c.clm_apply contDiffOn_const)
  sym p hp i x y := by
    simp only [pair_apply, mat_apply, map_smul, smul_apply]
    rw [en.1, r.sym p hp i]
  timely a b ha := by
    obtain ⟨d, pos⟩ := r.timely a b ha
    refine ⟨d, fun p hp x hx => ?_⟩
    rw [graph_eq, pair_apply]
    rcases eq_or_ne x.2 0 with z | nz
    · simp only [z, map_zero, add_zero]
      exact en.2 _ fun e => hx (Prod.ext e z)
    · exact add_pos_of_nonneg_of_pos (en.nonneg _) (pos p hp _ nz)

/-- Auxiliary block `f` differentiated only in depth. Accordingly we ask also
for the depth sign on boundary barriers when the unknowns don't both vanish. -/
lemma vanish [FiniteDimensional ℝ F] [FiniteDimensional ℝ E]
    {σ : ℝ} {f : Pt → F} {u : Pt → E}
    (hs : σ ≠ 0) (hk : RingCompact K) (r : Regular K H M)
    (cf : ∀ p ∈ K, ContDiffAt ℝ 1 f p)
    (cu : ∀ p ∈ K, ContDiffAt ℝ 1 u p)
    (bd : ∀ p ∈ K, ∃ C, ∀ᶠ q in 𝓝 p, q ∈ interior K →
      ∃ v, H (Operator.apply M u q) (u q) = H v (u q) ∧
        ‖(fderiv ℝ f q dw, v)‖ ≤ C * ‖(f q, u q)‖)
    (hb : ∀ p ∈ K, (f p, u p) = 0 ∨ Protected K p (fun φ =>
      0 ≤ σ * fderiv ℝ φ p dw ∧ 0 ≤ σ * H (symbol M p φ (u p)) (u p))) :
    ∀ p ∈ K, (f p, u p) = 0 := by
  obtain ⟨G, en⟩ := PDE.exists_isEnergy F
  refine Operator.vanish hs hk (regular en r) (fun p hp => (cf p hp).prodMk (cu p hp)) ?_ ?_
  · intro p hp
    obtain ⟨C, hC⟩ := bd p hp
    refine ⟨C, hC.mono fun q h hq => ?_⟩
    obtain ⟨v, e, low⟩ := h hq
    have hq := interior_subset hq
    refine ⟨(_, v), ?_, low⟩
    rw [apply_eq _ ((cf q hq).differentiableAt one_ne_zero)
      ((cu q hq).differentiableAt one_ne_zero), pair_apply, pair_apply, e]
  · intro p hp
    refine (hb p hp).imp_right fun h => h.imp fun φ _ k => ?_
    rw [symbol_eq, pair_apply]
    simp only [map_smul, smul_apply, smul_eq_mul]
    rw [mul_add, ← mul_assoc]
    exact add_nonneg (mul_nonneg k.1 (en.nonneg _)) k.2

end Pairing
end Operator

/-!
## Constraint propagation

Use the curvature residual and the Bianchi residuals. In a reduced
solution, curvature with a radial index vanishes. Moreover
`Bⱼ = -Aⱼ₊₁`, with the A-left and B-right endpoints zero. Thus put
`-A` in a five-slot field padded with zeros on both ends.
The curl estimates for A and B give a homogeneous equation for the
interior slots, with the same tridiagonal symbol as in the reduced
system. We can actually use the whole five-slot block in the energy
proof: the missing estimates for the endpoints aren't needed because
the corresponding fields are zero.
-/

namespace Subsidiary
open Operator

variable {e : ℝ} {l : Pt → ℝ} {s : Pt → State} {p : Pt}

structure AtPoint (e : ℝ) (l : Pt → ℝ) (s : Pt → State) (p : Pt) : Prop where
  cl : ContDiffAt ℝ 2 l p
  cs : ContDiffAt ℝ 2 s p
  inv : InvAt l p
  eqv : EquivAt s p
  rad : fderiv ℝ l p dw = 0
  red : ReducedAt e l s p

def five (e : ℝ) (s : Pt → State) (p : Pt) : State :=
  State.ofConn 0 fun j => if j.val < 4 then -A e s p j else 0

def error (e : ℝ) (l : Pt → ℝ) (s : Pt → State) (p : Pt) : Cur × State :=
  (F e l s p, five e s p)

lemma five_ψ {j} (hj : j < 5) :
    (five e s p).ψ j = if j < 4 then -A e s p j else 0 :=
  State.ofConn_ψ hj

lemma a_eq {j} (hj : j < 4) : A e s p j = -(five e s p).ψ j := by
  rw [five_ψ (hj.trans (by decide)), ite_eq_left hj, neg_neg]

lemma five_zero (ha : ∀ j, j < 4 → A e s p j = 0) : five e s p = 0 := by
  refine State.ext_ψ rfl (fun j hj => ?_)
  rw [five_ψ hj, State.zero_ψ]
  split_ifs with d
  · rw [ha j d, neg_zero]
  · rfl

lemma psi_le {j} (hj : j < 5) :
    ‖(five e s p).ψ j‖ ≤ ‖error e l s p‖ := by
  unfold State.ψ; rw [dite_eq_left hj]
  exact (norm_le_pi_norm _ _).trans ((norm_snd_le _).trans (norm_snd_le (error e l s p)))

namespace AtPoint
open FullAt.Extensions
variable (r : AtPoint e l s p)
include r

lemma dl : DifferentiableAt ℝ l p := r.cl.differentiableAt two_ne_zero
lemma ds : DifferentiableAt ℝ s p := r.cs.differentiableAt two_ne_zero

lemma b_eq {j} (hj : j < 4) : B e l s p j = (five e s p).ψ (j + 1) := by
  rw [five_ψ (Nat.succ_lt_succ hj), r.red.B_eq r.ds hj]
  split_ifs <;> simp

lemma endpoint (j : Fin 5) (h : ¬ (0 < j.val ∧ j.val < 4)) :
    (five e s p).psi j = 0 := by
  rw [← State.ψ_fin, five_ψ j.isLt]
  split_ifs with lt
  · rw [r.red.A_eq r.ds lt, ite_eq_right (fun pos => h ⟨pos, lt⟩), neg_neg]
  · rfl

lemma defect_le : defect e l s p ≤ 3 * ‖error e l s p‖ := by
  rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, add_mul, add_mul, one_mul]
  refine add_le_add (add_le_add (norm_fst_le (error ..))
    ((pi_norm_le_iff_of_nonempty _).mpr fun j => ?_))
    ((pi_norm_le_iff_of_nonempty _).mpr fun j => ?_)
  · rw [a_eq j.isLt, norm_neg]
    exact psi_le (j.isLt.trans (by decide))
  · rw [r.b_eq j.isLt]
    exact psi_le (Nat.succ_lt_succ j.isLt)

lemma full : FullAt e l s p ↔ error e l s p = 0 := by
  constructor
  · exact fun f => Prod.ext f.F_eq_zero (five_zero f.a)
  · intro z
    have zf : F e l s p = 0 := congrArg Prod.fst z
    have za : five e s p = 0 := congrArg Prod.snd z
    exact ⟨r.red.good, fun i j => by rw [zf]; rfl,
      fun j hj => by rw [a_eq hj, za, State.zero_ψ, neg_zero],
      fun j hj => by rw [r.b_eq hj, za, State.zero_ψ]⟩

lemma cdF : ContDiffAt ℝ 1 (F e l s) p :=
  r.cs.ap_F r.cl

lemma cdfive : ContDiffAt ℝ 1 (five e s) p := by
  refine contDiffAt_const.prodMk (contDiffAt_pi.mpr fun j => ?_)
  split_ifs
  · exact (r.cs.ap_A r.red.good.2.ne' _).neg
  · exact contDiffAt_const

lemma fzero (i) : F e l s p 3 i = 0 :=
  r.red.curv_radial r.ds r.dl r.rad i

end AtPoint

section Curl
variable (rr : ∀ᶠ q in 𝓝 p, AtPoint e l s q)
include rr

/-- Curvature curl with one depth index reduces to ODE principal part. -/
lemma fcurl (i j m) :
    Fcurl e l s p 3 i j m = fderiv ℝ (F e l s) p dw i j m := by
  have h₁ : (fun q => F e l s q j 3 m) =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [rr] with q r
    rw [F_comm, r.fzero, neg_zero]
    rfl
  have h₂ : (fun q => F e l s q 3 i m) =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [rr] with q r; rw [r.fzero]; rfl
  have df := rr.self_of_nhds.cdF.differentiableAt one_ne_zero
  have di := differentiableAt_pi.mp df i
  rw [Fcurl, D_congr h₁, D_congr h₂, D_const, Pi.zero_apply, Pi.zero_apply, add_zero,
    add_zero, D_3, fderiv_slot (differentiableAt_pi.mp di j), fderiv_slot di, fderiv_slot df]

/-- AB curl reduces to the three interior slots of the tridiagonal block. -/
lemma abcurl (j : ℕ) (hj : j < 3) :
    (Operator.apply (apMat e l s) (five e s) p).ψ (j + 1) = ABcurl e l s p j := by
  have da (i : ℕ) (hi : i < 4) :
      D e (fun q => A e s q i) p = -D e (fun q => (five e s q).ψ i) p := by
    simp only [a_eq hi]
    exact funext D_neg
  have db (i : ℕ) (hi : i < 4) :
      D e (fun q => B e l s q i) p = D e (fun q => (five e s q).ψ (i + 1)) p :=
    D_congr (rr.mono fun _ r => r.b_eq hi)
  have h₁ : j < 4 := by omega
  have h₂ : j + 1 < 4 := by omega
  have op : Operator.apply (apMat e l s) = apPrincipal e l s := by
    unfold Operator.apply apPrincipal apMat apLaw
    rfl
  simp only [op, apPrincipal_ψ _ _ _ (rr.self_of_nhds.cdfive.differentiableAt one_ne_zero)
    (show j + 1 < 5 by omega), ite_eq_left h₂, ite_eq_left (Nat.succ_pos _), ABcurl, da j h₁, da _ h₂,
    db j h₁, db _ h₂, pair_neg_left, Nat.add_sub_cancel]
  abel

end Curl

/-- Drop the components we don't control. This will make no difference
when pairing against the field. -/
def trim (x : State) : State :=
  State.ofConn 0 fun j => if 0 < j.val ∧ j.val < 4 then x.psi j else 0

lemma trim_eq (r : AtPoint e l s p) (x) :
    State.energy x (five e s p) = State.energy (trim x) (five e s p) := by
  have z : (five e s p).conn = 0 := rfl
  simp only [trim, State.energy_apply, z, map_zero, zero_add,
    TriDiag.psiDot, PDE.piEnergy_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [State.ofConn_psi]
  split_ifs with h
  · rfl
  · rw [r.endpoint j h]
    simp

lemma estimate (rr : ∀ᶠ q in 𝓝 p, AtPoint e l s q)
    {C : ℝ} (hc : 0 ≤ C)
    (f : ∀ i j k m, ‖Fcurl e l s p i j k m‖ ≤ C)
    (b : ∀ j < 3, ‖ABcurl e l s p j‖ ≤ C) :
    ‖(fderiv ℝ (F e l s) p dw, trim (Operator.apply (apMat e l s) (five e s) p))‖ ≤ C := by
  rw [trim, Prod.norm_def, max_le_iff]
  constructor
  · simp only [pi_norm_le_iff_of_nonempty]
    intro i j m; rw [← fcurl rr]; exact f ..
  · dsimp
    have aux (v : Fin 5 → ℂ) (hv : ∀ j, ‖v j‖ ≤ C) : ‖State.ofConn 0 v‖ ≤ C := by
      change max ‖(0 : Conn)‖ ‖v‖ ≤ C
      simpa only [max_le_iff, norm_zero, pi_norm_le_iff_of_nonempty] using And.intro hc hv
    refine aux _ (fun j => ?_)
    split_ifs with h
    · rw [← State.ψ_fin]
      have k := abcurl rr (j.val - 1) (by omega)
      rw [Nat.sub_add_cancel h.1] at k
      rw [k]
      exact b _ (by omega)
    · simpa using hc

variable {K : Set Pt} {σ : ℝ}

/-- Turn the curl bounds into a local homogeneous estimate (modulo
terms invisible to the energy argument). -/
lemma bound (r : ∀ p ∈ K, AtPoint e l s p) (p) (hp : p ∈ K) :
    ∃ C, ∀ᶠ q in 𝓝 p, q ∈ interior K →
      ∃ v, State.energy (Operator.apply (apMat e l s) (five e s) q) (five e s q) =
          State.energy v (five e s q) ∧
        ‖(fderiv ℝ (F e l s) q dw, v)‖ ≤ C * ‖error e l s q‖ := by
  obtain ⟨c, hc⟩ := Syz.curl_estimate e l s
  obtain ⟨L, big⟩ := exists_gt (max (c p) 0)
  have ll := (le_max_right _ _).trans big.le
  have cont := (hc p (r p hp).cs (r p hp).cl (r p hp).eqv (r p hp).inv (r p hp).red.good).1
  refine ⟨L * 3, ?_⟩
  filter_upwards [cont.eventually (ge_mem_nhds ((le_max_left ..).trans_lt big))] with q cq hq
  have rr := (eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp hq)).mono r
  have rq := rr.self_of_nhds
  obtain ⟨-, f, b⟩ := hc q rq.cs rq.cl rq.eqv rq.inv rq.red.good
  have lift : c q * defect e l s q ≤ L * 3 * ‖error e l s q‖ := by
    rw [mul_assoc]
    exact mul_le_mul cq rq.defect_le (by unfold defect; positivity) ll
  exact ⟨_, trim_eq rq _, estimate rr (by positivity)
    (fun i j k m => (f i j k m).trans lift) (fun j hj => (b j hj).trans lift)⟩

/-- Recover the full equations from the reduced by propagating the
residuals. The boundary condition has some extra flexibility:
on an active barrier we can use either normal causality, or
vanishing A and just ∂w outflow (e.g., data for A on the axis). -/
public theorem restore (hk : RingCompact K) (hs : σ ≠ 0)
    (cl : ∀ p ∈ K, ContDiffAt ℝ 2 l p)
    (cs : ∀ p ∈ K, ContDiffAt ℝ 2 s p)
    (inv : ∀ p ∈ K, InvAt l p)
    (eqv : ∀ p ∈ K, EquivAt s p)
    (rad : ∀ p ∈ K, fderiv ℝ l p dw = 0)
    (red : ∀ p ∈ K, ReducedAt e l s p)
    (hb : ∀ p ∈ K, FullAt e l s p ∨ Protected K p (fun φ =>
      OutNormal e l s σ p φ ∨
        ((∀ j, j < 4 → A e s p j = 0) ∧ 0 ≤ σ * fderiv ℝ φ p dw))) :
    ∀ p ∈ K, FullAt e l s p := by
  have r (p) (hp : p ∈ K) : AtPoint e l s p :=
    ⟨cl p hp, cs p hp, inv p hp, eqv p hp, rad p hp, red p hp⟩
  suffices ∀ p ∈ K, error e l s p = 0 from fun p hp => (r p hp).full.mpr (this p hp)
  have g : Operator.Regular K State.energy (apMat e l s) :=
    (ap_scene e hk (fun p hp => (cl p hp).of_le (by decide))
      (fun p hp => (cs p hp).of_le (by decide))
      (fun p hp => (red p hp).good)).regular apLaw_sound
  refine Pairing.vanish hs hk g (fun p hp => (r p hp).cdF) (fun p hp => (r p hp).cdfive) (bound r) ?_
  intro p hp
  refine (hb p hp).imp (r p hp).full.mp (fun h => h.imp fun φ hd sign => ?_)
  rcases sign with n | ⟨a, y⟩
  · exact ⟨n.depth hd, n.nonneg hd _⟩
  · exact ⟨y, by simp [five_zero a]⟩

end Subsidiary

/-- Uniqueness for solutions of the reduced equations. Outflow
condition in the geometry of the first solution. -/
public theorem Uniqueness.unique
    {D : Set Pt} {σ e : ℝ} {l : Pt → ℝ} {s t : Pt → State}
    (hD : RingCompact D) (hσ : σ ≠ 0)
    (cl : ∀ p ∈ D, ContDiffAt ℝ 1 l p)
    (cs : ∀ p ∈ D, ContDiffAt ℝ 1 s p)
    (ct : ∀ p ∈ D, ContDiffAt ℝ 1 t p)
    (rs : ∀ p ∈ D, ReducedAt e l s p)
    (rt : ∀ p ∈ D, ReducedAt e l t p)
    (bdry : ∀ p ∈ D, s p = t p ∨ Protected D p (OutNormal e l s σ p)) :
    EqOn s t D := by
  refine (ap_scene e hD cl cs (fun p hp => (rs p hp).good)).unique apLaw_sound hD hσ ct
    (fun p hp => (rt p hp).good) ?_ ?_
  · intro p hp
    have hp := interior_subset hp
    exact (rs p hp).res.trans (rt p hp).res.symm
  · have A : apLaw.matrix (apParam e l) s = apMat e l s := rfl
    have H : apLaw.H = State.energy := rfl
    rw [A, H]
    intro p hp
    exact (bdry p hp).imp_right fun h => h.imp fun _ hd n => n.nonneg hd _

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
