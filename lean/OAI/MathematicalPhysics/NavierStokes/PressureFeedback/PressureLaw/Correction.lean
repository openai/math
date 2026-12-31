module

public import OAI.LinearAlgebra.CrossProduct.Adjugate
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VacuumFrame
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Score
import OAI.Analysis.AsymptoticField.MatrixNorm

/-!
# Gauge reduction

Core local identities for stress reduction in Fields. Worked in label variables
(time derivative always material). After the pairing API and vacuum advective
equations:

* Horizontal reduction: the reduced tensor is tangential on the right,
  so its divergence uses only horizontal derivatives plus lower order.
  Both for vacuum reduction `red` and actual reduction `reduce`.
* Reduction identities: modulo the gauge corrections (K skew and D scalar,
  both initially zero), reduction has not changed the tensor.
  For `reduce` this is `Vie.OK.reduce_identity`.
* `Balance` and integrating factors to reason about the trace budget.
  In particular the crown operation fits this budget by prescribing
  a normal correction.
* Realizing an arbitrary `reduce` by a `bloom` (crown then vacuum reduction)
  on a crafted trace-free symmetric source. This constructive transfer
  between actual and vacuum reductions is what lets us treat the horizontal target
  in terms of the vacuum plane dictionary even in regions with vorticity.
-/

open OAI.LinearAlgebra.CrossProduct
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.PressureLaw
open Analysis.AsymptoticField Set Matrix
open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

variable [Scale]

/-!
## Pairing and screen
-/

section

theorem contract_comm (A B : AsymptoticMatrix3) : contract A B = contract B A := by
  rw [contract, ← trace_transpose, transpose_mul, transpose_transpose]
  rfl

theorem one_contract (A : AsymptoticMatrix3) : contract 1 A = A.trace := by
  rw [contract, transpose_one, one_mul]

theorem contract_one (A : AsymptoticMatrix3) : contract A 1 = A.trace := by
  rw [contract_comm, one_contract]

theorem contract_zero (A : AsymptoticMatrix3) : contract A 0 = 0 := by
  rw [contract, mul_zero, trace_zero]

theorem zero_contract (A : AsymptoticMatrix3) : contract 0 A = 0 := by
  rw [contract_comm, contract_zero]

theorem contract_add (A B C : AsymptoticMatrix3) :
    contract A (B + C) = contract A B + contract A C := by
  rw [contract, mul_add, trace_add]
  rfl

theorem contract_sub (A B C : AsymptoticMatrix3) :
    contract A (B - C) = contract A B - contract A C := by
  rw [contract, mul_sub, trace_sub]
  rfl

theorem contract_smul (A : AsymptoticMatrix3) (r : 𝓡)
    (B : AsymptoticMatrix3) : contract A (r • B) = r * contract A B := by
  rw [contract, mul_smul_comm, trace_smul]
  rfl

theorem add_contract (A B C : AsymptoticMatrix3) :
    contract (A + B) C = contract A C + contract B C := by
  rw [contract_comm, contract_add, contract_comm C A, contract_comm C B]

theorem sub_contract (A B C : AsymptoticMatrix3) :
    contract (A - B) C = contract A C - contract B C := by
  rw [contract_comm, contract_sub, contract_comm C A, contract_comm C B]

theorem smul_contract (r : 𝓡) (A B : AsymptoticMatrix3) : contract (r • A) B = r * contract A B := by
  rw [contract_comm, contract_smul, contract_comm]

theorem outer_contract (u v : AsymptoticVector3) (A : AsymptoticMatrix3) :
    contract (vecMulVec u v) A = (A *ᵥ v) ⬝ᵥ u := by
  rw [contract, transpose_vecMulVec, trace_mul_comm, mul_vecMulVec, trace_vecMulVec]

variable {A B : AsymptoticMatrix3} {d : AsymptoticVector3}

theorem STF.add (h : STF A) (k : STF B) : STF (A + B) :=
  ⟨by rw [transpose_add, h.1, k.1], by rw [trace_add, h.2, k.2, add_zero]⟩

theorem STF.smul (h : STF A) (r : 𝓡) : STF (r • A) :=
  ⟨by rw [transpose_smul, h.1], by rw [trace_smul, h.2, smul_zero]⟩

theorem screen_sym (d : AsymptoticVector3) : (screen d)ᵀ = screen d := by
  rw [screen, transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec]

theorem screen_kill (d : AsymptoticVector3) : screen d *ᵥ d = 0 := by
  by_cases h : d = 0
  · rw [h, mulVec_zero]
  rw [screen, sub_mulVec, one_mulVec, smul_mulVec, outer_mulVec,
    inv_smul_smul₀ (dot_ne h), sub_self]

theorem trace_screen (hd : d ≠ 0) : (screen d).trace = 2 := by
  rw [screen, trace_sub, trace_smul, trace_vecMulVec,
    smul_eq_mul, inv_mul_cancel₀ (dot_ne hd)]
  norm_num

/-- Growth of length as negative in-plane stretch. -/
theorem stretch_screen (h : A.trace = 0) (d : AsymptoticVector3) :
    ((A *ᵥ d) ⬝ᵥ d) / clen d = -clen d * contract (screen d) A := by
  by_cases hd : d = 0
  · rw [hd, clen_zero, div_zero, neg_zero, zero_mul]
  rw [screen, sub_contract, one_contract, h, smul_contract, outer_contract, ← sq_clen,
    zero_sub, neg_mul_neg, ← mul_assoc, sq, mul_inv, ← mul_assoc,
    mul_inv_cancel₀ (clen_pos.mpr hd).ne', one_mul, inv_mul_eq_div]

end

/-!
## Duality for sums of stresses
-/

section
variable {ι : Type} [Index ι]

lemma contract_ext {A B : AsymptoticMatrix3} (h : ∀ Z, contract A Z = contract B Z) : A = B := by
  refine ext_of_mulVec_single fun j => funext fun i => ?_
  have e := h (vecMulVec (Pi.single i 1) (Pi.single j 1))
  rw [contract_comm A, contract_comm B, outer_contract, outer_contract,
    dotProduct_single, dotProduct_single, mul_one, mul_one] at e
  exact e

lemma ni_contract {X : Type} {X₀ : ℕ → Type} [Model X X₀] {U : Set X} {f g : X → AsymptoticMatrix3}
    (hf : NearlyInternalOn f U) (hg : NearlyInternalOn g U) :
      NearlyInternalOn (fun x => contract (f x) (g x)) U :=
  (hf.transpose.matMul hg).trace

lemma contraction_ni (Z : AsymptoticMatrix3) : NearlyInternal (fun A => contract A Z) :=
  ni_contract NearlyInternalOn.id (.const Z)

lemma dual_sum {A : ι → AsymptoticMatrix3} (ha : Varies A) (Z) :
    contract (total A) Z = total fun i => contract (A i) Z :=
  (total_map ha (contraction_ni Z) (fun _ _ => sub_contract ..)).symm

end

/-!
## Vacuum advective equations

`Vie.OK.passive`, `Vie.OK.bay`: evolution of the passive response
and displacement.

`Vie.OK.passive_repr`, `Vie.OK.bay_repr`: variation of constants
in the vacuum frame, on a column.

`Vie.OK.twist`: `B` intertwines the two advective equations.
-/

section

open scoped Interval

theorem Lamp.OK.VG {l : Lamp} (h : l.OK) : l.V * l.Gᵀ = 1 := by
  rw [G, transpose_transpose, mul_adj_cancel h.det]

theorem Lamp.OK.GV {l : Lamp} (h : l.OK) : l.G * l.Vᵀ = 1 := by
  rw [G, ← transpose_mul, mul_adj_cancel h.det, transpose_one]

theorem Lamp.transpose_normal (l : Lamp) : l.normalᵀ = l.normal :=
  transpose_vecMulVec ..

theorem Spot.transpose_B (s : Spot) : s.Bᵀ = -s.B := by
  rw [B, transpose_sub, transpose_transpose, neg_sub]

namespace Spot.OK
variable {s : Spot}

theorem vac_left (h : s.OK) : s.L.Av = s.Aᵀ - s.L.normal * s.B := by
  rw [← h.lamp.sym, h.vacuum, transpose_add, transpose_mul, Lamp.transpose_normal,
    Spot.transpose_B, mul_neg, sub_eq_add_neg]

theorem vac_diff (h : s.OK) : s.Aᵀ - s.L.Av = s.B * s.L.proj := by
  rw [h.vacuum, sub_add_eq_sub_sub, Lamp.proj, mul_sub, mul_one]; rfl

theorem proj_mul_B (h : s.OK) : s.L.proj * s.B = s.B * s.L.normal := by
  have e : s.B * s.L.normal = s.L.Av - s.A := by rw [h.vacuum, add_sub_cancel_left]
  rw [e, h.vac_left, Lamp.proj, sub_mul, one_mul, sub_right_comm]; rfl

theorem cauchy_vac (h : s.OK) :
    s.Aᵀ * s.B + s.B * s.A = s.L.Av * s.B + s.B * s.L.Av := by
  rw [add_comm (s.L.Av * s.B), ← sub_eq_sub_iff_add_eq_add, ← sub_mul, ← mul_sub,
    h.vac_diff, Matrix.mul_assoc, h.proj_mul_B, h.vacuum,
    add_sub_cancel_left]

end Spot.OK

variable {g : Vie} {b : Board} {p : Event} {a : 𝓡}

section
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E] {f : FieldOn E}

theorem Board.OK.dot_at (hb : b.OK) (hf : RegularOn f b.dom) (hp : p ∈ b.dom) :
    HasRegularDerivAlongAt p (1, 0) f (dot f p) :=
  ⟨hf.regAt (hb.isOpen.mem_nhds hp), rfl⟩

theorem D_integrate [ModelVectorSpace E E₀]
    (hb : b.OK) (hf : RegularOn f b.dom) (ha : a ∈ b.U) (hp : p ∈ b.dom) :
    HasRegularDerivAlongAt p (1, 0) (integrate a f) (f p) :=
  (hb.dot_at (reg_integrate hb hf ha) hp).of_eq (dot_integrate hb hf ha hp)

end

theorem eq_integrate {E : Type} {E₀ : ℕ → Type} [Model E E₀]
    [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀] {f z : FieldOn E}
    (hb : b.OK) (ha : a ∈ b.U) (hz : RegularOn z b.dom)
    (hd : EqOn (dot z) f b.dom) (h₀ : ∀ x ∈ b.Ω, z (a, x) = 0) :
    EqOn z (integrate a f) b.dom := by
  intro q hq
  rw [integrate, interval_eq_sub hb hz ha hq.1 hq.2
    (fun _ ht => hd ⟨hb.interval.uIcc_subset ha hq.1 ht, hq.2⟩), h₀ _ hq.2, sub_zero]

variable {f z : FieldOn AsymptoticVector3}

@[simp] theorem Lantern.passive_init (L : Lantern) (a : 𝓡)
    (f : FieldOn AsymptoticVector3) (x : AsymptoticVector3) :
    L.passive a f (a, x) = 0 := by
  rw [passive, integrate_same, mulVec_zero]

@[simp] theorem Lantern.bay_init (L : Lantern) (a : 𝓡)
    (f : FieldOn AsymptoticVector3) (x : AsymptoticVector3) :
    L.bay a f (a, x) = 0 := by
  rw [bay, integrate_same, mulVec_zero]

namespace Vie.OK

/-- Recovery from the derivative in pulled frames. -/
private theorem recover {T : AsymptoticMatrix3}
    {U : FieldOn AsymptoticMatrix3} {r : FieldOn AsymptoticVector3}
    (hb : b.OK) (ha : a ∈ b.U) (hp : p ∈ b.dom) (hz : RegularOn z b.dom) (hU : RegularOn U b.dom)
    (hinv : T * U p = 1)
    (h : ∀ t ∈ [[a, p.1]], dot (fun q => U q *ᵥ z q) (t, p.2) = r (t, p.2)) :
    z p = T *ᵥ U (a, p.2) *ᵥ z (a, p.2) + T *ᵥ integrate a r p := by
  rw [integrate, interval_eq_sub hb (hU.mulVec hz) ha hp.1 hp.2 h,
    ← mulVec_add, add_sub_cancel, mulVec_mulVec, hinv, one_mulVec]

variable (hg : g.OK b)
include hg

theorem regV : RegularOn g.V b.dom := hg.regL.fst.fst

theorem regAv : RegularOn g.Av b.dom := hg.regL.fst.snd

theorem regG : RegularOn (fun q => (g.L q).G) b.dom :=
  hg.regV.adjugate.transpose

theorem regB : RegularOn g.B b.dom := hg.regA.transpose.sub hg.regA

variable (hb : b.OK)
include hb

theorem D_V (hp : p ∈ b.dom) :
    HasRegularDerivAlongAt p (1, 0) g.V (g.Av p * g.V p) :=
  (hb.dot_at hg.regV hp).of_eq (hg.frame p hp)

theorem D_B (hp : p ∈ b.dom) :
    HasRegularDerivAlongAt p (1, 0) g.B (-(g.Av p * g.B p + g.B p * g.Av p)) :=
  (hb.dot_at hg.regB hp).of_eq ((hg.cauchy p hp).trans (congrArg Neg.neg (hg.spot p hp).cauchy_vac))

/-- Vacuum displacement → passive momentum. -/
theorem twist (hp : p ∈ b.dom) {v : AsymptoticVector3}
    (hz : HasRegularDerivAlongAt p (1, 0) z (g.Av p *ᵥ z p + v)) :
    HasRegularDerivAlongAt p (1, 0) (fun q => g.B q *ᵥ z q)
      (-(g.Av p *ᵥ g.B p *ᵥ z p) + g.B p *ᵥ v) := by
  refine ((hg.D_B hb hp).mulVec hz).of_eq ?_
  rw [neg_mulVec, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_add,
    neg_add, add_assoc, neg_add_cancel_left]

theorem D_pull (hp : p ∈ b.dom) {v : AsymptoticVector3}
    (hz : HasRegularDerivAlongAt p (1, 0) z (-(g.Av p *ᵥ z p) + v)) :
    HasRegularDerivAlongAt p (1, 0) (fun q => (g.V q)ᵀ *ᵥ z q) ((g.V p)ᵀ *ᵥ v) := by
  refine ((hg.D_V hb hp).transpose.mulVec hz).of_eq ?_
  unfold Vie.Av
  rw [transpose_mul, (hg.spot p hp).lamp.sym, ← mulVec_mulVec,
    ← mulVec_add, add_neg_cancel_left]

theorem D_pull_dual (hp : p ∈ b.dom) {v : AsymptoticVector3}
    (hz : HasRegularDerivAlongAt p (1, 0) z (g.Av p *ᵥ z p + v)) :
    HasRegularDerivAlongAt p (1, 0) (fun q => (g.L q).Gᵀ *ᵥ z q) ((g.L p).Gᵀ *ᵥ v) := by
  refine ((hg.G hb hp).transpose.mulVec hz).of_eq ?_
  unfold Vie.Av Vie.L
  rw [transpose_neg, neg_mulVec, transpose_mul, (hg.spot p hp).lamp.sym, ← mulVec_mulVec,
    ← mulVec_neg, ← mulVec_add, neg_add_cancel_left]

variable (ha : a ∈ b.U)
include ha

theorem passive (hf : RegularOn f b.dom) (hp : p ∈ b.dom) :
    HasRegularDerivAlongAt p (1, 0) (g.L.passive a f) (-(g.Av p *ᵥ g.L.passive a f p) + f p) := by
  refine ((hg.G hb hp).mulVec (D_integrate hb (hg.regV.transpose.mulVec hf) ha hp)).of_eq ?_
  unfold Vie.V
  rw [neg_mulVec, mulVec_mulVec, (hg.spot p hp).lamp.GV, one_mulVec,
    ← mulVec_mulVec]
  rfl

theorem bay (hf : RegularOn f b.dom) (hp : p ∈ b.dom) :
    HasRegularDerivAlongAt p (1, 0) (g.L.bay a f) (g.Av p *ᵥ g.L.bay a f p + f p) := by
  refine ((hg.D_V hb hp).mulVec (D_integrate hb (hg.regG.transpose.mulVec hf) ha hp)).of_eq ?_
  unfold Vie.V Vie.L
  rw [mulVec_mulVec, (hg.spot p hp).lamp.VG, one_mulVec, ← mulVec_mulVec]
  rfl

variable (hp : p ∈ b.dom)
include hp

theorem passive_repr (hz : RegularOn z b.dom)
    (h : ∀ t ∈ [[a, p.1]], dot z (t, p.2) = -(g.Av (t, p.2) *ᵥ z (t, p.2)) + f (t, p.2)) :
    z p = (g.L p).G *ᵥ (g.V (a, p.2))ᵀ *ᵥ z (a, p.2) + g.L.passive a f p := by
  apply recover hb ha hp hz hg.regV.transpose (hg.spot p hp).lamp.GV
  intro t ht
  have hq : (t, p.2) ∈ b.dom := ⟨hb.interval.uIcc_subset ha hp.1 ht, hp.2⟩
  exact (hg.D_pull hb hq ((hb.dot_at hz hq).of_eq (h _ ht))).eqn

theorem eq_passive (hz : RegularOn z b.dom)
    (h : ∀ t ∈ [[a, p.1]], dot z (t, p.2) = -(g.Av (t, p.2) *ᵥ z (t, p.2)) + f (t, p.2))
    (hz₀ : z (a, p.2) = 0) :
    z p = g.L.passive a f p := by
  rw [hg.passive_repr hb ha hp hz h, hz₀, mulVec_zero, mulVec_zero, zero_add]

theorem bay_repr (hz : RegularOn z b.dom)
    (h : ∀ t ∈ [[a, p.1]], dot z (t, p.2) = g.Av (t, p.2) *ᵥ z (t, p.2) + f (t, p.2)) :
    z p = g.V p *ᵥ (g.L (a, p.2)).Gᵀ *ᵥ z (a, p.2) + g.L.bay a f p := by
  apply recover hb ha hp hz hg.regG.transpose (hg.spot p hp).lamp.VG
  intro t ht
  have hq : (t, p.2) ∈ b.dom := ⟨hb.interval.uIcc_subset ha hp.1 ht, hp.2⟩
  exact (hg.D_pull_dual hb hq ((hb.dot_at hz hq).of_eq (h _ ht))).eqn

theorem eq_bay (hz : RegularOn z b.dom)
    (h : ∀ t ∈ [[a, p.1]], dot z (t, p.2) = g.Av (t, p.2) *ᵥ z (t, p.2) + f (t, p.2))
    (hz₀ : z (a, p.2) = 0) :
    z p = g.L.bay a f p := by
  rw [hg.bay_repr hb ha hp hz h, hz₀, mulVec_zero, mulVec_zero, zero_add]

end Vie.OK

end

/-!
## Horizontal reduction and the skew correction

Two properties of the reduction in Paper III.N:

* The last (divergence) index is tangent. `Lamp.OK.red_mul_N`
  for vacuum and `Spot.OK.reduce_mul_N` for actual. Pointwise algebra,
  no regularity needed.
* Correction identity `Vie.OK.red_vac_identity` etc.: adding a special
  advective derivative of a skew tensor, and an isotropic term, to
  the original tensor. The correction tensors vanish initially.
  `Vie.OK.reduce_identity` includes preliminary symmetrization.
-/

section

/-! ### Last index -/

theorem transpose_wedge (u v : AsymptoticVector3) : (wedge u v)ᵀ = -wedge u v := by
  rw [wedge, transpose_sub, transpose_vecMulVec, transpose_vecMulVec, neg_sub]

theorem wedge_action (u v x : AsymptoticVector3) :
    wedge u v *ᵥ x = (v ⬝ᵥ x) • u - (u ⬝ᵥ x) • v := by
  rw [wedge, sub_mulVec, outer_mulVec, outer_mulVec]

namespace Lamp.OK

variable {l : Lamp}

theorem swap (h : l.OK) (u : AsymptoticVector3) :
    (u ⬝ᵥ l.N) • l.C = (u ⬝ᵥ l.C) • l.N := by
  rw [h.dual, dotProduct_smul, smul_smul, smul_eq_mul, mul_comm]

theorem wedge_mul_N (h : l.OK) (u : AsymptoticVector3) :
    wedge u l.C *ᵥ l.N = u - (u ⬝ᵥ l.C) • l.N := by
  rw [wedge_action, dotProduct_comm, h.NC, one_smul, h.swap]

theorem lead_mul_N (h : l.OK) (S : AsymptoticMatrix3) : l.lead S *ᵥ l.N = 0 := by
  rw [lead, sub_mulVec, sub_mulVec, h.wedge_mul_N, smul_mulVec, one_mulVec,
    sub_sub_cancel, dotProduct_comm, sub_self]

theorem dot_Av (h : l.OK) (u v : AsymptoticVector3) :
    u ⬝ᵥ (l.Av *ᵥ v) = (l.Av *ᵥ u) ⬝ᵥ v := by
  rw [dotProduct_mulVec, ← mulVec_transpose, h.sym]

theorem dC_dot (h : l.OK) : l.dC ⬝ᵥ l.N = contract l.Av l.normal := by
  rw [dC, dotProduct_comm, dotProduct_sub, dotProduct_smul, h.NC, ← h.contract_normal,
    smul_eq_mul, mul_one, two_mul, add_sub_cancel_right]

theorem lag_mul_N (h : l.OK) (u : AsymptoticVector3) : l.lag u *ᵥ l.N = 0 := by
  have r : l.C ⬝ᵥ (l.Av *ᵥ l.N) = contract l.Av l.normal := by
    rw [h.dot_Av, dotProduct_comm, ← h.contract_normal]
  simp only [lag, termR, add_mulVec, sub_mulVec, ← mulVec_mulVec]
  rw [wedge_action, h.dC_dot, h.wedge_mul_N, h.wedge_mul_N, mulVec_sub, mulVec_smul, h.sym,
    wedge_action, r, h.dot_Av, h.swap, smul_mulVec, one_mulVec]
  rw [dC, dotProduct_sub, dotProduct_smul, h.dot_Av, smul_eq_mul, h.dual, mulVec_smul]
  simp only [dotProduct_smul, smul_eq_mul]
  module

theorem red_mul_N {L : Lantern} {p : Event} (h : (L p).OK) (a : 𝓡) (S : FieldOn AsymptoticMatrix3) :
    L.red a S p *ᵥ (L p).N = 0 := by
  rw [Lantern.red, add_mulVec, h.lead_mul_N, h.lag_mul_N, add_zero]

end Lamp.OK

theorem skew_form_zero {K : AsymptoticMatrix3} (h : Kᵀ = -K)
    (u : AsymptoticVector3) : u ⬝ᵥ (K *ᵥ u) = 0 := by
  apply neg_eq_self.mp
  nth_rw 2 [dotProduct_mulVec]
  rw [← mulVec_transpose, h, neg_mulVec, neg_dotProduct, dotProduct_comm]

namespace Spot.OK
variable {s : Spot}

theorem correction_mul_N (h : s.OK) {K : AsymptoticMatrix3} (hK : Kᵀ = -K) :
    termR (s.A - s.L.Av) K *ᵥ s.L.N = 0 := by
  rw [termR, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
    sub_mulVec, h.Av_flat (skew_form_zero hK _), sub_self, transpose_sub, sub_mulVec,
    h.lamp.sym, h.Av_N, sub_self, mulVec_zero, sub_self]

theorem rebate_mul_N {g : Vie} {p : Event} (h : (g p).OK) (a : 𝓡) (S : FieldOn AsymptoticMatrix3) :
    g.rebate a S p *ᵥ (g p).L.N = 0 :=
  h.correction_mul_N (transpose_wedge ..)

theorem reduce_mul_N {g : Vie} {p : Event} (h : (g p).OK) (a : 𝓡) (S : FieldOn AsymptoticMatrix3) :
    g.reduce a S p *ᵥ (g p).L.N = 0 := by
  simp only [Vie.reduce, add_mulVec, h.rebate_mul_N, add_zero]
  exact Lamp.OK.red_mul_N (L := g.L) h.lamp _ _

end Spot.OK

/-! ### Correction -/

namespace Lantern

variable (L : Lantern) (a : 𝓡) (S : FieldOn AsymptoticMatrix3) (x : AsymptoticVector3)

@[simp] theorem carry_init : L.carry a S (a, x) = 0 := L.passive_init ..

@[simp] theorem redK_init : L.redK a S (a, x) = 0 := by
  rw [redK, carry_init, wedge, zero_vecMulVec, vecMulVec_zero, sub_self]

@[simp] theorem redD_init : L.redD a S (a, x) = 0 := by
  rw [redD, carry_init, zero_dotProduct, neg_zero]

theorem redK_skew (p : Event) : (L.redK a S p)ᵀ = -(L.redK a S p) :=
  transpose_wedge ..

end Lantern

variable {b : Board} {g : Vie} {p : Event} {a : 𝓡} {S : FieldOn AsymptoticMatrix3}

/-! ### Wedge and skew algebra -/

theorem add_wedge (u v w : AsymptoticVector3) : wedge (u + v) w = wedge u w + wedge v w := by
  rw [wedge, wedge, wedge, add_vecMulVec, vecMulVec_add, add_sub_add_comm]

theorem neg_wedge (u w : AsymptoticVector3) : wedge (-u) w = -wedge u w := by
  rw [wedge, wedge, neg_vecMulVec, vecMulVec_neg, neg_sub_neg, neg_sub]

private theorem dot_wedge {u v : FieldOn AsymptoticVector3} {du dv : AsymptoticVector3}
    (h : HasRegularDerivAlongAt p (1, 0) u du) (j : HasRegularDerivAlongAt p (1, 0) v dv) :
    HasRegularDerivAlongAt p (1, 0) (fun q => wedge (u q) (v q)) (wedge du (v p) + wedge (u p) dv) :=
  ((h.vecMulVec j).sub (j.vecMulVec h)).of_eq (by unfold wedge; abel)

theorem termR_sub_left (A B K : AsymptoticMatrix3) : termR (A - B) K = termR A K - termR B K := by
  rw [termR, termR, termR, sub_mul, transpose_sub, mul_sub, sub_sub_sub_comm]

theorem termR_add (A K L : AsymptoticMatrix3) : termR A (K + L) = termR A K + termR A L := by
  rw [termR, termR, termR, mul_add, add_mul, add_sub_add_comm]

theorem termR_sym (A : AsymptoticMatrix3) {K : AsymptoticMatrix3} (hK : Kᵀ = -K) :
    (termR A K)ᵀ = termR A K := by
  rw [termR, transpose_sub, transpose_mul, transpose_mul, transpose_transpose, hK,
    neg_mul, mul_neg, neg_sub_neg]

theorem transpose_skew (M : AsymptoticMatrix3) : (skew M)ᵀ = -skew M := by
  rw [skew, transpose_smul, transpose_sub, transpose_transpose, ← smul_neg, neg_sub]

theorem sub_skew_sym (M : AsymptoticMatrix3) : (M - skew M)ᵀ = M - skew M := by
  rw [transpose_sub, transpose_skew, skew]
  module

/-! ### Composite -/

@[simp] theorem symK_init (a : 𝓡) (S : FieldOn AsymptoticMatrix3) (x : AsymptoticVector3) :
    symK a S (a, x) = 0 := integrate_same ..

section
variable (hb : b.OK) (ha : a ∈ b.U) (hS : RegularOn S b.dom)

include hS in
theorem reg_skew : RegularOn (fun q => skew (S q)) b.dom :=
  .smul (.const _) (hS.sub hS.transpose)

include hb ha hS

theorem reg_symK : RegularOn (symK a S) b.dom := reg_integrate hb (reg_skew hS).neg ha

theorem D_symK (hp : p ∈ b.dom) : HasRegularDerivAlongAt p (1, 0) (symK a S) (-skew (S p)) :=
  D_integrate hb (reg_skew hS).neg ha hp

theorem symK_skew (hp : p ∈ b.dom) : (symK a S p)ᵀ = -symK a S p := by
  rw [← neg_eq_iff_eq_neg]
  refine eq_integrate hb ha (reg_symK hb ha hS).transpose.neg ?_ ?_ hp
  · intro q hq
    exact ((D_symK hb ha hS hq).transpose.neg.of_eq
      (by rw [transpose_neg, transpose_skew, neg_neg])).eqn
  · intro x _
    rw [symK_init, transpose_zero, neg_zero]

end

namespace Vie
variable (g)

@[simp] theorem reduceK_init (a : 𝓡) (S : FieldOn AsymptoticMatrix3) (x : AsymptoticVector3) :
    g.reduceK a S (a, x) = 0 := by
  rw [reduceK, symK_init, Lantern.redK_init, add_zero]

@[simp] theorem reduceD_init (a : 𝓡) (S : FieldOn AsymptoticMatrix3) (x : AsymptoticVector3) :
    g.reduceD a S (a, x) = 0 := Lantern.redD_init ..

theorem symmetrize_sym (hb : b.OK) (ha : a ∈ b.U) (hS : RegularOn S b.dom) (hp : p ∈ b.dom) :
    (g.symmetrize a S p)ᵀ = g.symmetrize a S p := by
  rw [symmetrize, transpose_add, sub_skew_sym, termR_sym _ (symK_skew hb ha hS hp)]

theorem reduceK_skew (hb : b.OK) (ha : a ∈ b.U) (hS : RegularOn S b.dom) (hp : p ∈ b.dom) :
    (g.reduceK a S p)ᵀ = -g.reduceK a S p := by
  rw [reduceK, transpose_add, symK_skew hb ha hS hp, Lantern.redK_skew, neg_add]

end Vie

namespace Vie.OK

variable (hg : g.OK b) (hb : b.OK) (ha : a ∈ b.U) (hS : RegularOn S b.dom) (hp : p ∈ b.dom)
include hg hb ha hS hp

theorem D_carry :
    HasRegularDerivAlongAt p (1, 0) (g.L.carry a S)
      (-((g.L p).Av *ᵥ g.L.carry a S p) + -(S p *ᵥ (g.L p).N)) :=
  hg.passive hb ha (hS.mulVec hg.regL.snd.fst).neg hp

theorem red_vac_identity :
    g.L.red a S p =
      S p + dot (g.L.redK a S) p + termR (g.Av p) (g.L.redK a S p)
        - dot (g.L.redD a S) p • 1 := by
  have c : HasRegularDerivAlongAt p (1, 0) (fun q => (g.L q).C) (g.L p).dC := (hg.face hb hp).C
  have u := hg.D_carry hb ha hS hp
  unfold Lantern.redK Lantern.redD dot
  rw [(dot_wedge u c).eqn, (u.dot c).neg.eqn]
  rw [add_wedge, neg_wedge, neg_wedge, add_dotProduct, neg_dotProduct, neg_dotProduct]
  simp only [Lantern.red, Lamp.lead, Lamp.lag, Vie.L, Vie.Av]
  rw [dotProduct_comm]
  simp only [sub_smul, add_smul, neg_smul]
  abel

theorem reduce_identity :
    g.reduce a S p =
      S p + dot (g.reduceK a S) p + termR (g.A p) (g.reduceK a S p)
        - dot (g.reduceD a S) p • 1 := by
  have hT := (Performs.symmetrize.natural hb ha hg.reg_scene).reg hS
  have hK := (Performs.redK.natural hb ha hg.regL).reg hT
  have dK : dot (g.reduceK a S) p =
      -skew (S p) + dot (g.L.redK a (g.symmetrize a S)) p :=
    ((D_symK hb ha hS hp).add (hb.dot_at hK hp)).eqn
  simp only [reduce, rebate]
  rw [hg.red_vac_identity hb ha hT hp, termR_sub_left, dK, reduceK, termR_add, reduceD,
    symmetrize]
  abel

end Vie.OK

end

/-!
## The trace budget and the craft right inverse

`Balance`: trace budget in vacuum frame. `Balance.trace_eq`:
integrating-factor criterion used both here (normal adjustment)
and for plane-TF extension.

`Vie.OK.bloom_craft`: any reduction is a bloom of trace-free
symmetric input. To arrive at the same reduced tensor, we

* switch from actual to vacuum reduction, compensating for the switch;
* add an isotropic term to meet the budget (vacuum reduction of any
  isotropic tensor is zero).

The compensated balanced tensor is the crown of the crafted input.
-/

section

/-- Budget equation obtained by taking the trace, with zero datum. -/
structure Balance (g : Vie) (b : Board) (a : 𝓡) (S : FieldOn AsymptoticMatrix3) : Prop where
  reg : RegularOn (fun q => (S q).trace) b.dom
  init : ∀ x ∈ b.Ω, (S (a, x)).trace = 0
  slope : ∀ p ∈ b.dom,
    HasRegularDerivAlongAt p (1, 0) (fun q => (S q).trace) (-2 * contract (g.Av p) (S p))

variable {g : Vie} {b : Board} {a : 𝓡} {p : Event} {S M : FieldOn AsymptoticMatrix3}

/-- Trace recovery with integrating factor Q. Choose G a contribution to
the contract rate per unit trace (e.g. contract Av with a prescribed
unit-trace tensor); divide the excess rate by Q to obtain F. -/
theorem Balance.trace_eq (h : Balance g b a S)
    (hb : b.OK) (ha : a ∈ b.U) {Q G F : FieldOn 𝓡}
    (hq : RegularOn Q b.dom) (hn : ∀ p ∈ b.dom, Q p ≠ 0)
    (dq : ∀ p ∈ b.dom, HasRegularDerivAlongAt p (1, 0) Q (-2 * G p * Q p))
    (hfq : ∀ p ∈ b.dom, contract (g.Av p) (S p) - (S p).trace * G p = Q p * F p)
    (hp : p ∈ b.dom) :
    (S p).trace = -2 * Q p * integrate a F p := by
  have ne (q) (hq : q ∈ b.dom) : -2 * Q q ≠ 0 := mul_ne_zero (by norm_num) (hn q hq)
  rw [mul_comm _ (integrate ..), ← div_eq_iff (ne p hp)]
  refine eq_integrate hb ha (h.reg.div (.mul (.const _) hq) ne) ?_ ?_ hp
  · intro q hq
    have r := (h.slope q hq).div ((HasRegularDerivAlongAt.const (-2)).mul (dq q hq)) (ne q hq)
    refine r.eqn.trans ((div_eq_iff (pow_ne_zero 2 (ne q hq))).mpr ?_)
    rw [sub_eq_iff_eq_add.mp (hfq q hq)]
    ring
  · intro x hx
    rw [h.init x hx, zero_div]

namespace Lamp.OK
variable {l : Lamp}

theorem trace_normal (h : l.OK) : l.normal.trace = 1 := by
  rw [normal, trace_vecMulVec, h.n_dot]

theorem weight (h : l.OK) (x : 𝓡) :
    (l.N ⬝ᵥ l.N) * ((l.C ⬝ᵥ l.C) * x) = x := by
  nth_rw 1 [h.dual]
  rw [smul_dotProduct, h.NC, smul_eq_mul, mul_one, mul_inv_cancel_left₀ (dot_ne h.ne)]

theorem stretch (h : l.OK) :
    contract l.Av l.normal * (l.N ⬝ᵥ l.N) = l.N ⬝ᵥ (l.Av *ᵥ l.N) := by
  rw [h.contract_normal, h.dual, mulVec_smul, dotProduct_smul, smul_eq_mul,
    mul_comm _ (l.N ⬝ᵥ l.N), mul_inv_cancel_left₀ (dot_ne h.ne)]

end Lamp.OK

theorem reg_contract (hS : RegularOn S b.dom) (hM : RegularOn M b.dom) :
    RegularOn (fun q => contract (S q) (M q)) b.dom :=
  (hS.transpose.matMul hM).trace

namespace Vie.OK

theorem trace_furnish (g : Vie) (a : 𝓡) (S : FieldOn AsymptoticMatrix3) (p : Event) :
    (g.furnish a S p).trace =
      -2 * integrate a (fun q => contract (g.Av q) (g.compensate a S q)) p := by
  simp only [furnish, trace_sub, trace_smul, smul_eq_mul]
  rw [show (1 : AsymptoticMatrix3).trace = 3 by norm_num, div_mul_cancel₀ _ (by norm_num), neg_mul,
    sub_add_cancel_left]

variable {f : FieldOn 𝓡}

variable (hg : g.OK b)
include hg

private theorem furnish_contract (hp : p ∈ b.dom) :
    contract (g.Av p) (g.furnish a S p) = contract (g.Av p) (g.compensate a S p) := by
  simp only [furnish, contract_sub, contract_smul, contract_one, Vie.Av,
    (hg.spot p hp).lamp.trace, mul_zero, sub_zero]

private theorem compensate_mul (hp : p ∈ b.dom) :
    g.compensate a S p *ᵥ (g.L p).N = g.symmetrize a S p *ᵥ (g.L p).N := by
  simp only [compensate, L, add_mulVec, (hg.spot p hp).rebate_mul_N, add_zero]

theorem craft_trace (hp : p ∈ b.dom) :
    (g.craft a S p).trace = 0 := by
  simp only [craft, L, trace_sub, trace_smul, (hg.spot p hp).lamp.trace_normal]
  rw [smul_eq_mul, mul_one, sub_self]

/-! ### Crown -/

variable (hb : b.OK) (ha : a ∈ b.U)
include hb ha

omit ha in
theorem D_area (p) (hp : p ∈ b.dom) :
    let Q := fun q => (g.L q).N ⬝ᵥ (g.L q).N
    HasRegularDerivAlongAt p (1, 0) Q (-2 * contract (g.Av p) (g.L p).normal * Q p) := by
  have d := (hg.face hb hp).N
  refine (d.dot d).of_eq ?_
  unfold Vie.Av Vie.L
  rw [mul_assoc, (hg.spot p hp).lamp.stretch, dotProduct_comm, dotProduct_neg,
    neg_mul, two_mul, neg_add]

theorem recover_crown (h : Balance g b a S) :
    EqOn (g.L.crown a (fun q => S q - (S q).trace • (g.L q).normal)) S b.dom := by
  have n : RegularOn (fun x => (g.L x).N) b.dom := hg.regL.snd.fst
  intro p hp
  have fee : (S p).trace = g.L.traceCost a (fun q => S q - (S q).trace • (g.L q).normal) p := by
    refine h.trace_eq hb ha (n.dot n) (fun q hq => dot_ne (hg.spot q hq).lamp.ne)
      (hg.D_area hb) ?_ hp
    intro q hq
    unfold Vie.Av Vie.L
    rw [(hg.spot q hq).lamp.weight, contract_sub, contract_smul]
  rw [Lantern.crown, ← fee, sub_add_cancel]

theorem balance_crown (hM : RegularOn M b.dom)
    (ht : ∀ p ∈ b.dom, (M p).trace = 0) :
    Balance g b a (g.L.crown a M) := by
  have t (p) (hp : p ∈ b.dom) : (g.L.crown a M p).trace = g.L.traceCost a M p := by
    rw [Lantern.crown, trace_add, ht p hp, zero_add, trace_smul, L,
      (hg.spot p hp).lamp.trace_normal, smul_eq_mul, mul_one]
  refine ⟨((Performs.crown.natural hb ha hg.regL).reg hM).trace, ?_, ?_⟩
  · intro x hx
    rw [t _ ⟨ha, hx⟩, Lantern.traceCost, integrate_same, mul_zero]
  · intro p hp
    have c : RegularOn (fun x => (g.L x).C) b.dom := hg.regL.snd.snd.fst
    have u := D_integrate hb ((c.dot c).mul (reg_contract hg.regAv hM)) ha hp
    refine Asymptotic.CDAt.of_germ
      ((((HasRegularDerivAlongAt.const (-2)).mul (hg.D_area hb p hp)).mul u).of_eq ?_) ?_
    · rw [Lantern.crown, contract_add, contract_smul]
      simp only [Vie.L, Lantern.traceCost, Vie.Av]
      rw [mul_assoc (-2) ((g p).L.N ⬝ᵥ (g p).L.N), (hg.spot p hp).lamp.weight]
      ring
    · filter_upwards [hb.isOpen.mem_nhds hp] with q hq using (t q hq).symm

/-! ### Craft -/

theorem craft_stf (hS : RegularOn S b.dom) (hp : p ∈ b.dom) :
    STF (g.craft a S p) := by
  refine ⟨?_, hg.craft_trace hp⟩
  have hs : (g.compensate a S p)ᵀ = g.compensate a S p := by
    simp only [compensate, rebate]
    rw [transpose_add, g.symmetrize_sym hb ha hS hp, termR_sym _ (Lantern.redK_skew ..)]
  simp only [craft, furnish, transpose_sub, hs, transpose_smul, transpose_one,
    Lamp.transpose_normal]

theorem crown_craft (hS : RegularOn S b.dom) :
    EqOn (g.L.crown a (g.craft a S)) (g.furnish a S) b.dom := by
  apply hg.recover_crown hb ha
  refine ⟨((Performs.furnish.natural hb ha hg.reg_scene).reg hS).trace, ?_, ?_⟩
  · intro x _
    rw [trace_furnish, integrate_same, mul_zero]
  · intro p hp
    have r := (Performs.compensate.natural hb ha hg.reg_scene).reg hS
    simp only [trace_furnish, hg.furnish_contract hp]
    exact ((HasRegularDerivAlongAt.const _).mul
      (D_integrate hb (reg_contract hg.regAv r) ha hp)).of_eq
      (by rw [zero_mul, zero_add])

/-! ### Switch to vacuum reduction -/

theorem red_compensate (S : FieldOn AsymptoticMatrix3) :
    EqOn (g.L.red a (g.compensate a S)) (g.reduce a S) b.dom := by
  intro p hp
  have c : g.L.carry a (g.compensate a S) p = g.L.carry a (g.symmetrize a S) p :=
    (Performs.passive.natural hb ha hg.regL).eq hp.1 hp.2 fun _ ht =>
      congrArg Neg.neg (hg.compensate_mul ⟨hb.interval.uIcc_subset ha hp.1 ht, hp.2⟩)
  simp only [reduce, Lantern.red, Lamp.lead, hg.compensate_mul hp, c]
  simp only [compensate]
  abel

/-! ### Isotropic terms -/

theorem carry_iso (hf : RegularOn f b.dom) :
    EqOn (g.L.carry a (fun q => f q • 1))
      (fun q => (-integrate a f q) • (g.L q).N) b.dom := by
  intro p hp
  symm
  refine hg.eq_passive hb ha hp ((reg_integrate hb hf ha).neg.smul hg.regL.snd.fst) ?_ ?_
  · intro t ht
    have hq : (t, p.2) ∈ b.dom := ⟨hb.interval.uIcc_subset ha hp.1 ht, hp.2⟩
    refine ((D_integrate hb hf ha hq).neg.smul (hg.face hb hq).N).eqn.trans ?_
    rw [mulVec_smul, smul_mulVec, one_mulVec, smul_neg, neg_smul (f _), add_comm]
    rfl
  · rw [integrate_same, neg_zero, zero_smul]

/-- An isotropic input carries along the normal, hence zero skew
correction; the isotropic time-derivative correction cancels it. -/
theorem red_iso (hf : RegularOn f b.dom) :
    EqOn (g.L.red a (fun q => f q • 1)) 0 b.dom := by
  let S := fun q => f q • (1 : AsymptoticMatrix3)
  have d : EqOn (g.L.redD a S) (integrate a f) b.dom := by
    intro q hq
    dsimp only [S]
    rw [Lantern.redD, hg.carry_iso hb ha hf hq, smul_dotProduct, L,
      (hg.spot q hq).lamp.NC, smul_eq_mul, mul_one, neg_neg]
  have k : EqOn (g.L.redK a S) (fun _ => 0) b.dom := by
    intro q hq
    dsimp only [S]
    rw [Lantern.redK, hg.carry_iso hb ha hf hq, wedge, smul_vecMulVec, vecMulVec_smul, L,
      (hg.spot q hq).lamp.dual, smul_vecMulVec, vecMulVec_smul, sub_self]
  intro p hp
  have nh := hb.isOpen.mem_nhds hp
  have dd : dot (g.L.redD a S) p = f p :=
    (Asymptotic.CDAt.of_germ (D_integrate hb hf ha hp) (Filter.eventually_of_mem nh d.symm)).eqn
  have dk : dot (g.L.redK a S) p = 0 :=
    (Asymptotic.CDAt.of_germ (HasRegularDerivAlongAt.const 0)
      (Filter.eventually_of_mem nh k.symm)).eqn
  change g.L.red a S p = 0
  rw [hg.red_vac_identity hb ha (show RegularOn S b.dom from hf.smul (.const _)) hp,
    k hp, dk, dd, termR, mul_zero, zero_mul, sub_self, add_zero, add_zero]
  exact sub_self _

theorem red_sub_iso (hS : RegularOn S b.dom) (hf : RegularOn f b.dom) :
    EqOn (g.L.red a (fun q => S q - f q • 1)) (g.L.red a S) b.dom := by
  refine ((Performs.red.natural hb ha hg.regL).sub hS (hf.smul (.const _))).trans ?_
  intro p hp
  exact (congrArg (_ - ·) (hg.red_iso hb ha hf hp)).trans (sub_zero _)

/-- A bloom realizing any reduction. The crafted input is trace-free and
symmetric (`craft_stf`). -/
theorem bloom_craft (hS : RegularOn S b.dom) :
    EqOn (g.L.bloom a (g.craft a S)) (g.reduce a S) b.dom := by
  have hT := (Performs.compensate.natural hb ha hg.reg_scene).reg hS
  refine ((Performs.red.natural hb ha hg.regL).congr (hg.crown_craft hb ha hS)).trans ?_
  refine EqOn.trans ?_ (hg.red_compensate hb ha S)
  apply hg.red_sub_iso hb ha hT
  exact (hT.trace.add (.mul (.const _) (reg_integrate hb (reg_contract hg.regAv hT) ha))).div
    (.const _) (by intros; norm_num)

end Vie.OK

end

end PressureFeedback.PressureLaw

end

end OAI.MathematicalPhysics.NavierStokes
