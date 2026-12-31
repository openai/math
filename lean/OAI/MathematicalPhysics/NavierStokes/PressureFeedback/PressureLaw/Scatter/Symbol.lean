module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.FramesAndStationMoments
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.PhysicalSignalFormula


open OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.PotentialTheory.BiotSavart
open OAI.LinearAlgebra.CrossProduct
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.PressureLaw
open Analysis.AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

variable [Scale]

namespace Scatter.Symbol
open Matrix

/-- Normalization of the two emitter modes D, M at the hub. -/
def duo (l : Lamp) : Fin 2 → Duo :=
  ![(l.size⁻¹ ^ 2, 0), (0, l.size⁻¹)]

def birth (l : Lamp) (m : Fin 2) : AsymptoticMatrix3 :=
  l.birth (fixed 0) (duo l m)

/-- Reading tensor of mode D. -/
def E (l : Lamp) : AsymptoticMatrix3 :=
  (2 : 𝓡) • vecMulVec l.p l.p + vecMulVec l.q l.q

/-- Effective writing tensors of D, M. -/
def writer (l : Lamp) : Fin 2 → AsymptoticMatrix3 :=
  ![E l, vecMulVec l.p l.n + vecMulVec l.n l.p]

/-- Symbol for an input Hessian H as a quadratic form on commutator axes. -/
def form (l : Lamp) (m : Fin 2) (H : AsymptoticMatrix3) : AsymptoticMatrix3 :=
  let T := writer l m
  (-2 : 𝓡) • (contract T H • E l + contract (E l) H • T +
    (4 : 𝓡) • (E l * H * T))

def score (F : AsymptoticMatrix3) (e : AsymptoticVector3) : 𝓡 :=
  e ⬝ᵥ (F *ᵥ e)

/-- Suffixes p, q in the first slot, p, q, n in the second. -/
def entry (l : Lamp) (H : AsymptoticMatrix3) (i : Fin 2) (j : Fin 3) : 𝓡 :=
  (![l.p, l.q] i) ⬝ᵥ (H *ᵥ (![l.p, l.q, l.n] j))

private theorem symm_pair {H : AsymptoticMatrix3} (hh : Hᵀ = H) (u v : AsymptoticVector3) :
    u ⬝ᵥ (H *ᵥ v) = v ⬝ᵥ (H *ᵥ u) :=
  pairM_comm hh u v

private theorem outer (u v : AsymptoticVector3) (H : AsymptoticMatrix3) :
    contract (vecMulVec u v) H = u ⬝ᵥ (H *ᵥ v) :=
  (outer_contract ..).trans (dotProduct_comm ..)

private theorem E_symm (l : Lamp) : (E l)ᵀ = E l := by
  simp [E, transpose_vecMulVec]

private theorem writer_symm (l : Lamp) (m) : (writer l m)ᵀ = writer l m := by
  fin_cases m
  · exact E_symm _
  · simp [writer, transpose_vecMulVec, add_comm]

private theorem score_form (l : Lamp) (m H e) :
    score (form l m H) e =
      -2 * (contract (writer l m) H * score (E l) e +
        contract (E l) H * score (writer l m) e +
        4 * ((E l *ᵥ e) ⬝ᵥ (H *ᵥ (writer l m *ᵥ e)))) := by
  have swap x : e ⬝ᵥ (E l *ᵥ x) = (E l *ᵥ e) ⬝ᵥ x :=
    (symm_pair (E_symm l) e x).trans (dotProduct_comm ..)
  simp only [score, form, smul_mulVec, add_mulVec, ← mulVec_mulVec, dotProduct_smul,
    dotProduct_add, smul_eq_mul]
  rw [swap (H *ᵥ _)]

section
variable {l : Lamp} (hl : l.OK)
include hl

private theorem bornD : birth l 0 = vecMulVec l.p l.p - l.normal := by
  simp [birth, duo, Lamp.birth, Lamp.modeD, Lamp.station_eq, ← hl.size_p, smul_vecMulVec,
    vecMulVec_smul, hl.p_dot, smul_sub, smul_smul, ← sq, inv_pow, hl.size_ne]

omit hl in
private theorem bornM : birth l 1 = vecMulVec l.p l.n + vecMulVec l.n l.p := by
  simp [birth, duo, Lamp.birth, Lamp.modeM, Lamp.station_eq, Lamp.p, smul_vecMulVec,
    vecMulVec_smul, smul_add]

private theorem writer_eq (m) :
    writer l m = birth l m - (l.C ⬝ᵥ (birth l m *ᵥ l.N)) • (1 : AsymptoticMatrix3) := by
  rw [← outer, ← hl.normal_eq, Lamp.normal, outer]
  revert m; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · change E l = birth l 0 - _
    rw [bornD hl, Lamp.normal, sub_mulVec, outer_mulVec, outer_mulVec, l.p_dot_n, hl.n_dot,
      zero_smul, one_smul, zero_sub, dotProduct_neg, hl.n_dot, neg_one_smul, sub_neg_eq_add,
      ← hl.basis_p, E, two_smul]
    abel
  · rw [bornM, add_mulVec, outer_mulVec, outer_mulVec, l.p_dot_n, hl.n_dot, zero_smul, one_smul,
      add_zero, dotProduct_comm, l.p_dot_n, zero_smul, sub_zero]
    rfl

private theorem read : l.lead (birth l 0) = E l := by
  have n : clen l.N • l.n = l.N := by
    rw [hl.unit, smul_inv_smul₀ (clen_pos.mpr hl.ne).ne']
  have p : l.p ⬝ᵥ l.N = 0 := by rw [← n, dotProduct_smul, l.p_dot_n, smul_zero]
  have w : wedge (birth l 0 *ᵥ l.N) l.C = 0 := by
    rw [bornD hl, sub_mulVec, outer_mulVec, p, hl.normal_N, zero_smul, zero_sub, hl.dual,
      wedge, smul_vecMulVec, vecMulVec_smul, neg_vecMulVec, vecMulVec_neg, sub_self]
  rw [Lamp.lead, w, sub_zero, ← writer_eq hl]
  rfl

end

section Extraction

omit [Scale] in
private theorem all3 {p : Fin 3 → Prop} : (∀ i, p i) ↔ p 0 ∧ p 1 ∧ p 2 :=
  Fin.forall_fin_succ.trans (and_congr_right' Fin.forall_fin_two)

private def rows (pp pq pn qq qn : 𝓡) : Fin 2 → Fin 3 → 𝓡 :=
  ![![pp, pq, pn], ![pq, qq, qn]]

private def data (pp pq pn qq qn : 𝓡) : Fin 2 → Fin 3 → 𝓡 :=
  ![![24 * pp + 4 * qq, 4 * pp + 6 * qq, 28 * pp + 10 * qq + 16 * pq],
    ![12 * pn, 2 * pn, 14 * pn + 4 * qn]]

private theorem evaluate {l : Lamp} (hl : l.OK) {H} (h : Hᵀ = H) :
    ∃ pp pq pn qq qn,
      entry l H = rows pp pq pn qq qn ∧
      ∀ m k, score (form l m H) (![l.p, l.q, l.p + l.q] k) =
        -2 * data pp pq pn qq qn m k := by
  have qp : l.q ⬝ᵥ l.p = 0 := (dotProduct_comm ..).trans l.p_dot_q
  have np : l.n ⬝ᵥ l.p = 0 := (dotProduct_comm ..).trans l.p_dot_n
  have qn : l.q ⬝ᵥ l.n = 0 := (dotProduct_comm ..).trans l.n_dot_q
  let b u v := u ⬝ᵥ (H *ᵥ v)
  refine ⟨b l.p l.p, b l.p l.q, b l.p l.n, b l.q l.q, b l.q l.n, ?_, ?_⟩
  · funext i j
    fin_cases i <;> fin_cases j <;> first | rfl | exact symm_pair h l.q l.p
  · simp only [Fin.forall_fin_two, all3, score_form]
    simp [-mulVec_mulVec, smul_mulVec, mulVec_smul, score, writer, E,
      data, add_contract, smul_contract, outer,
      add_mulVec, outer_mulVec, mulVec_add, hl.p_dot, hl.q_dot, l.p_dot_q, qp, l.p_dot_n, np,
      l.n_dot_q, qn, b, symm_pair h l.q l.p, symm_pair h l.n l.p]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> ring

private theorem recover :
    ∀ i j, ∃ m, ∃ a b c : ℤ, ∀ pp pq pn qq qn : 𝓡,
      let y k := -2 * data pp pq pn qq qn m k
      128 * rows pp pq pn qq qn i j = a * y 0 + b * y 1 + c * y 2 := by
  simp only [Fin.forall_fin_two, all3]
  refine ⟨⟨⟨0, -3, 2, 0, ?_⟩, ⟨0, 4, 4, -4, ?_⟩, ⟨1, 0, -32, 0, ?_⟩⟩,
    ⟨0, 4, 4, -4, ?_⟩, ⟨0, 2, -12, 0, ?_⟩, ⟨1, 16, 16, -16, ?_⟩⟩
  all_goals
    intro pp pq pn qq qn
    simp [rows, data]
    ring

/-- Extracting the five components. -/
theorem invert (i : Fin 2) (j : Fin 3) :
    ∃ m, ∃ a b c : ℤ, ∀ {l : Lamp}, l.OK → ∀ {H}, Hᵀ = H →
      let s := score (form l m H)
      128 * entry l H i j = a * s l.p + b * s l.q + c * s (l.p + l.q) := by
  obtain ⟨m, a, b, c, r⟩ := recover i j
  refine ⟨m, a, b, c, fun hl _ h => ?_⟩
  obtain ⟨pp, pq, pn, qq, qn, e, s⟩ := evaluate hl h
  simp only [e, r, ← s]
  rfl

end Extraction

/-! ## Fourth derivatives -/

/-- Six terms of D⁴(square × amplitude) for a Hessian H.
First two derivative slots fixed. -/
private def six (e : AsymptoticVector3) (H : AsymptoticMatrix3) (i j : Fin 3) : AsymptoticMatrix3 :=
  (2 : 𝓡) • ((e i * e j) • H + H i j • vecMulVec e e +
    e i • twins e (H j) + e j • twins e (H i))

/-- Pair the last two slots with writer T. -/
private def pair (e : AsymptoticVector3) (H T : AsymptoticMatrix3) : AsymptoticMatrix3 :=
  of fun i j => contract (six e H i j) T

private theorem twins_pair {T : AsymptoticMatrix3} (ht : Tᵀ = T) (e v) :
    contract (twins e v) T = 2 * (v ⬝ᵥ (T *ᵥ e)) := by
  rw [twins, add_contract, outer, outer, symm_pair ht e v, two_mul]

private theorem pair_eq (e H) {T} (ht : Tᵀ = T) :
    pair e H T =
      (2 : 𝓡) • (contract T H • vecMulVec e e + score T e • H +
        (2 : 𝓡) • twins e (H *ᵥ (T *ᵥ e))) := by
  ext i j
  rw [pair, of_apply, six]
  simp only [smul_contract, add_contract, outer, twins_pair ht, contract_comm H T]
  simp only [twins, score, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, vecMulVec_apply]
  change _ = 2 * (_ + 2 * (e i * ((H j) ⬝ᵥ _) + ((H i) ⬝ᵥ _) * e j))
  ring

private theorem pair_score (l m H e) :
    -contract (E l) (pair e H (writer l m)) = score (form l m H) e := by
  rw [score_form, contract_comm, pair_eq _ _ (writer_symm _ _)]
  simp only [smul_contract, add_contract, outer, twins_pair (E_symm l), contract_comm H (E l)]
  rw [dotProduct_comm (H *ᵥ _)]
  unfold score
  ring

section Product

variable {x : AsymptoticVector3} {f g : AsymptoticVector3 → 𝓡}

theorem prodTwo (hf : FlatAt 1 f x) (hg : FlatAt 1 g x) (a b) :
    cds univ [a, b] (fun y => f y • g y) x =
      dirDerivWithin univ b f x * dirDerivWithin univ a g x +
        dirDerivWithin univ a f x * dirDerivWithin univ b g x := by
  refine (hf.reg.cds_smul_append hg.reg [a] b).trans ?_
  rw [hg.top_left_smul (hf.reg.cd b) le_rfl, hf.top_right_smul (hg.reg.cd b) le_rfl]
  rfl

private theorem prodThree (hf : FlatAt 1 f x) (hg : FlatAt 2 g x) (a b c) :
    cds univ [a, b, c] (fun y => f y • g y) x =
      dirDerivWithin univ c f x * cds univ [a, b] g x +
        (dirDerivWithin univ b f x * cds univ [a, c] g x +
          dirDerivWithin univ a f x * cds univ [b, c] g x) := by
  refine (hf.reg.cds_smul_append hg.reg [a, b] c).trans ?_
  rw [hg.top_left_smul (hf.reg.cd c) le_rfl, prodTwo hf (hg.lower c)]
  rfl

private def trio (F G : AsymptoticMatrix3) (i j k l : Fin 3) : 𝓡 :=
  F k l * G i j + (F j l * G i k + F i l * G j k)

private theorem prodFour (hf : FlatAt 2 f x) (hg : FlatAt 2 g x) (i j k l) :
    cds univ [asymptoticUnitVec i, asymptoticUnitVec j, asymptoticUnitVec k, asymptoticUnitVec l]
      (fun y => f y * g y) x =
      trio (hess f x) (hess g x) i j k l + trio (hess g x) (hess f x) i j k l := by
  refine (hf.reg.cds_smul_append hg.reg [asymptoticUnitVec i,
    asymptoticUnitVec j, asymptoticUnitVec k] (asymptoticUnitVec l)).trans ?_
  have e : (fun y => f y • dirDerivWithin univ (asymptoticUnitVec l) g y) =
    (fun y => dirDerivWithin univ (asymptoticUnitVec l) g y • f y) :=
    funext fun _ => mul_comm _ _
  rw [prodThree (hf.lower _) hg, e, prodThree (hg.lower _) hf]
  simp only [trio, hess_apply hf.reg, hess_apply hg.reg]
  rfl

end Product

open Console

def square (e x y : AsymptoticVector3) : 𝓡 := (chord x e y) ^ 2

section
variable (e x : AsymptoticVector3)

theorem flat_square : FlatAt 2 (square e x) x :=
  (flat_chord x e).pow_one 2

theorem regular_square : Regular (square e x) :=
  (reg_chord x e).pow 2

theorem hess_square (i j) : hess (square e x) x i j = 2 * (e i * e j) := by
  have h := flat_chord x e
  rw [hess_apply (flat_square e x).reg,
    show square e x = fun y => chord x e y • chord x e y from funext fun _ => sq _,
    prodTwo h h, dirDerivWithin_chord, dirDerivWithin_chord,
      dotProduct_asymptoticUnitVec, dotProduct_asymptoticUnitVec]
  ring

private theorem fourth {h} (hf : FlatAt 2 h x) (i j k l) :
    cds univ [asymptoticUnitVec i, asymptoticUnitVec j, asymptoticUnitVec k, asymptoticUnitVec l]
      (fun y => square e x y * h y) x =
      six e (hess h x) i j k l := by
  rw [prodFour (flat_square e x) hf]
  simp only [trio, hess_square, six, twins, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
    vecMulVec_apply]
  ring

end

/-! ## Physical calculation -/

set_option backward.isDefEq.respectTransparency false in
private theorem newton [NearlyInternal.ColKernelTheory]
    {F : AsymptoticVector3 → AsymptoticMatrix3} (r : Regular F) (b : BoundedSupport F)
    (i j) :
    NearlyInternal.cNewton (fun y => (-clap univ F) y i j) = (fun y => F y i j) := by
  let f y := F y i j
  have eq : (fun y => (-clap univ F) y i j) = (-1 : 𝓡) • clap univ f := by
    rw [neg_one_smul]
    funext y
    have g : RegularAt (fun y i => F y i) y := RegularOn.regAt r Filter.univ_mem
    change -_ = -clap univ (fun y => F y i j) y
    rw [(g.apply i).clap_apply, g.clap_apply]
  have rf : Regular f := (RegularOn.rowApply r i).apply j
  have bf : BoundedSupport f := (b.rowApply i).apply j
  rw [eq, NearlyInternal.cNewton_op.smul _ (RegularOn.clap_univ rf isOpen_univ)
    (bf.clap _), NearlyInternal.cNewton_clap rf bf,
    neg_one_smul, neg_neg]

section
variable {s : Shot} {Ω : Set AsymptoticVector3}
  {x : AsymptoticVector3} {C F : AsymptoticVector3 → AsymptoticMatrix3}
variable (hs : s.OK Ω) (ho : OpenRep Ω)
include hs ho

private theorem vanish (hx : x ∈ Ω) (hc : Source Ω C)
    (hf : FlatAt 2 (s.push Ω C) (s.Y x))
    {T : AsymptoticMatrix3} (ht : Tᵀ = T) (hk : T *ᵥ (s x).L.N = 0) :
    contract T (jacobianWithin univ (s.shield Ω C) (s.Y x)) = 0 := by
  -- At s.Y x the shield Jacobian has image in the normal line.
  have a := hs.flat_current ho (hs.reduce_source hc) (hs.flat_reduce ho hx hf)
  have b : jacobianWithin univ (s.shield Ω C) (s.Y x) =
      s.normalPart Ω (s.Y x) * jacobianWithin univ (s.current Ω (s.reduce C)) (s.Y x) := by
    ext i j
    exact congrFun (a.top_left_mulVec (hs.reg_normalPart ho hx)
      (ds := [asymptoticUnitVec j]) le_rfl) i
  have n : T *ᵥ (s x).L.n = 0 := by
    rw [(hs.spot _ hx).lamp.unit, mulVec_smul, hk, smul_zero]
  rw [contract, b, Shot.normalPart, hs.push_apply ho _ hx, ht, ← Matrix.mul_assoc,
    Lamp.normal, mul_vecMulVec, n, zero_vecMulVec, zero_mul, trace_zero]

variable (hc : Source Ω C)
include hc

variable (hp : s.push Ω C = -clap univ F)
    (i j : Fin 3) {D B : AsymptoticMatrix3}
    (hD : ∀ k l, cds univ [asymptoticUnitVec i, asymptoticUnitVec j,
      asymptoticUnitVec k, asymptoticUnitVec l] F (s.Y x) = D k l • B)
include hp hD

private theorem pressure [NearlyInternal.ColKernelTheory] (r : Regular F) (b : BoundedSupport F) :
    hess (s.psi Ω C) (s.Y x) i j = contract D B := by
  rw [hess_apply (RegularOn.regAt (hs.regular_psi ho hc) Filter.univ_mem), hs.cds_psi ho hc,
    contract_sum, hp]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  have f : RegularAt (fun y i => F y i) (s.Y x) := RegularOn.regAt r Filter.univ_mem
  rw [newton r b, (f.apply k).cdr.cds_apply, f.cdr.cds_apply]
  exact congrArg (fun A : AsymptoticMatrix3 => A k l) (hD k l)

private theorem glaze (hx : x ∈ Ω) (r : RegularAt F (s.Y x))
    (hf : FlatAt 2 (s.push Ω C) (s.Y x)) :
    hess (s.glaze Ω C) (s.Y x) i j = -(D.trace * ((s x).L.C ⬝ᵥ (B *ᵥ (s x).L.N))) := by
  have a : cds univ [asymptoticUnitVec i, asymptoticUnitVec j]
    (clap univ F) (s.Y x) = D.trace • B := by
    rw [trace, Finset.sum_smul]
    refine (cds_sum (fun k _ => (r.cds [asymptoticUnitVec k, asymptoticUnitVec k]).cdr) _).trans ?_
    exact Finset.sum_congr rfl fun k _ => hD k k
  have d : cds univ [asymptoticUnitVec i, asymptoticUnitVec j]
    (s.push Ω C) (s.Y x) = -(D.trace • B) := by
    rw [hp, ← a]
    exact r.clap.cdr.cds_neg _
  rw [hess_apply (RegularOn.regAt (hs.regular_glaze ho hc) Filter.univ_mem),
    hs.top_glaze ho hx hf le_rfl, d, neg_mulVec, dotProduct_neg, smul_mulVec, dotProduct_smul]
  rfl

end

/-- The response to the product-rule test stress, for amplitude vanishing
through one derivative, is the symbol applied to its Hessian. -/
theorem symbol [NearlyInternal.ColKernelTheory] [Projection]
    {s : Shot} {Ω} (hs : s.OK Ω) (ho : OpenRep Ω)
    {x} (hx : x ∈ Ω) {A C W : AsymptoticVector3 → AsymptoticMatrix3}
      (ha : Source Ω A) (hc : Source Ω C)
    (m : Fin 2) (hw : W x = (s x).L.lead (birth (s x).L 0)) (hb : A x = birth (s x).L m)
    (e : AsymptoticVector3) {h : AsymptoticVector3 → 𝓡} (hr : Regular h) (hf : FlatAt 2 h (s.Y x))
    (hp : s.push Ω C = -clap univ (fun y =>
      ((e ⬝ᵥ (s.Y x - y)) ^ 2 * h y) • s.push Ω A y)) :
    s.signal Ω W (s.reduce C) x = score (form (s x).L m (hess h (s.Y x))) e := by
  have hl := (hs.spot _ hx).lamp
  have hk : W x *ᵥ (s x).L.N = 0 := by rw [hw, hl.lead_mul_N]
  rw [read hl] at hw
  have ht : (W x)ᵀ = W x := by rw [hw, E_symm]

  let F y := (square e (s.Y x) y * h y) • s.push Ω A y
  change _ = -clap univ F at hp
  have ra := hs.regular_push ho ha
  have r : Regular F := (RegularOn.mul (regular_square e _) hr).smul ra
  have b : BoundedSupport F := (hs.bounded_push ho ha).smul_left _
  have g := (flat_square e _).mul hf
  have a := RegularOn.regAt ra (x := s.Y x) Filter.univ_mem
  have z : FlatAt 2 (s.push Ω C) (s.Y x) := by
    rw [hp]
    exact (g.right_smul a).clap.neg

  rw [hs.resonance_formula ho hc hx hk, Shot.resonance, contract_add, vanish hs ho hx hc z ht hk,
    zero_add, hw, ← pair_score]
  congr 2
  ext i j
  have d k l : cds univ [asymptoticUnitVec i, asymptoticUnitVec j,
    asymptoticUnitVec k, asymptoticUnitVec l] F (s.Y x) =
      six e (hess h (s.Y x)) i j k l • birth (s x).L m := by
    refine (g.top_right_smul a le_rfl).trans ?_
    rw [fourth e _ hf, hs.push_apply ho _ hx, hb]
  rw [Matrix.add_apply, pressure hs ho hc hp i j d r b,
    glaze hs ho hc hp i j d hx (RegularOn.regAt r Filter.univ_mem) z, pair, of_apply,
    writer_eq hl, contract_sub, contract_smul, contract_one, mul_comm, sub_eq_add_neg]

end Scatter.Symbol
end PressureFeedback.PressureLaw

end

end OAI.MathematicalPhysics.NavierStokes
