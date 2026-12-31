module

import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Syz.Context.Forms
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.GradeTurnBasic
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemSyzygy

/-! # AP syzygy identities -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Syz

set_option autoImplicit false
noncomputable section

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed ComplexConjugate

/-! ## Cartan equations -/

namespace Context
open scoped Normalize

open Adj
variable (o : Context)

/-- Vanishing of the curvature residuals in the quotient. -/
def OnF : Prop := ∀ n, (o.F n).v = 0

/-- A curvature equation and its exterior derivative. -/
structure Equation (n : Fin 6) (spin : ℤ) (field lower : o.J) : Prop where
  d : o.OnF → field.d = -lower.v
  dd : (o.F n).d = 2 * spin * o.H.v * field.v + lower.d

private theorem transfer {n spin} {u : Pt → Row} {lower}
    (hu : o.Reg 2 u) (he : o.SpinRow spin u)
    (h : o.F n = o.two (curl o.e u) + lower) :
    o.Equation n spin (o.row u) lower where
  d hf := by
    rw [o.d_row (by sy_reg), ← add_eq_zero_iff_eq_neg, ← v_add, ← h]
    exact hf n
  dd := by rw [h, d_add, d_two_curl _ _ hu he]

theorem two_chi (j) :
    o.two (fun p => (o.s p).chi p.w (o.l p) j) = o.χ j := by
  unfold State.chi χ ψ E₀ E₁ E₂ y x z
  simp (disch := sy_reg) only [two_add, two_mul, two_sub, two_wed, row_conj]

private theorem two_chi_conj (j) :
    o.two (fun p i k => conj ((o.s p).chi p.w (o.l p) j (flip i) (flip k))) = (o.χ j)ᴶ := by
  rw [← two_chi]
  exact o.two_conj (by sy_reg) (fun _ _ _ => State.chi_comm ..)

local macro "eval_lower" : tactic =>
  `(tactic|
    simp (disch := sy_reg) only [
      Pi.add_def, Pi.sub_def, a, b, c, y, t, q, H, w, pow_two,
      two_add, two_sub, two_neg, two_mul, two_wed, row_add, row_sub, row_conj, row_basis,
      jet_mul, jet_const, two_chi, two_chi_conj, map_ofNat, map_neg])

local macro "field_eq " o:ident spin:ident full:ident low:ident : tactic =>
  `(tactic|
    (apply transfer _ (by sy_reg)
     · intro p hp z hz
       dsimp only
       rw [he $o hp z hz]
       exact funext ($spin _ _)
     · change two $o ($full (e $o) (l $o) (s $o)) = _
       unfold $full:ident $low:ident
       eval_lower))

theorem eq_a : o.Equation 0 0 o.a (o.H + o.b * o.c + o.w * o.χ 1) := by
  field_eq o State.turn_a Fa State.fa

theorem eq_b : o.Equation 1 1 o.b (2 * (o.a * o.b) + o.w * o.w * o.χ 2) := by
  field_eq o State.turn_b Fb State.fb

theorem eq_c : o.Equation 2 (-1) o.c (-2 * (o.a * o.c) - o.χ 0) := by
  field_eq o State.turn_c Fc State.fc

theorem eq_t : o.Equation 3 1 o.t
    ((o.a - o.aᴶ) * o.t + o.b * o.q + o.cᴶ * o.y + o.w * o.χ 2) := by
  field_eq o State.turn_t Ft State.ft

theorem eq_q : o.Equation 4 0 o.q
    (-((o.a + o.aᴶ) * o.q) + o.c * o.t + o.cᴶ * o.tᴶ - o.χ 1 - (o.χ 1)ᴶ) := by
  field_eq o State.turn_q Fq State.fq

theorem eq_y : o.Equation 5 0 o.y ((o.a + o.aᴶ) * o.y + o.b * o.tᴶ + o.bᴶ * o.t) := by
  apply transfer _ (by sy_reg)
  · intro p hp z hz
    dsimp only
    rw [o.hi hp z hz]
    funext i
    cases i using quadCases <;> simp [AP.y, turn, wt]
  · change o.two (Fy o.e o.l o.s) = _
    unfold Fy State.fy
    eval_lower

/-- Substitute for derivatives from the structure equations. -/
local macro "structure_eq " hf:term:max : tactic =>
  `(tactic|
    project_forms [
      (eq_a _).d $hf, (eq_b _).d $hf, (eq_c _).d $hf, (eq_t _).d $hf,
      (eq_q _).d $hf, (eq_y _).d $hf])

/-! ## Regular conformal connection

Writing the coframe as the Hermitian matrix
`[[y,z],[conj z,x]]`, the torsion equations correspond to
a connection `[[a,t],[r,−a+k]]`. Here, as usual, the round
background is not included explicitly; with it understood,
the trace is the real form `k`. -/

section

variable (hf : o.OnF)
include hf

theorem d_y :
    o.y.d = (-(o.a + o.aᴶ) * o.y - o.t * o.zᴶ - o.tᴶ * o.z).v := by
  structure_eq hf
  project_forms [z_eq]
  super_ring

theorem d_z :
    o.z.d = (-(o.a - o.aᴶ + o.k) * o.z - o.t * o.x - o.rᴶ * o.y).v := by
  rw [z_eq]
  structure_eq hf
  project_forms [x_eq, k_eq, r]
  super_ring

theorem d_k :
    o.k.d = (o.z * o.c + o.zᴶ * o.cᴶ + o.x * o.q).v := by
  rw [k_eq]
  structure_eq hf
  project_forms [x_eq, z_eq, k_eq]
  super_ring

theorem d_x :
    o.x.d = ((o.a + o.aᴶ - 2 * o.k) * o.x - o.r * o.z - o.rᴶ * o.zᴶ).v := by
  rw [x_eq]
  project_forms [d_k _ hf, x_eq, r]
  project_forms [k_eq]
  super_ring

theorem d_E₀ : o.E₀.d = (-(2 * o.a + o.k) * o.E₀ - o.t * o.E₁).v := by
  project_forms [E₀, E₁, d_y _ hf, d_z _ hf]
  super_ring

theorem d_E₁ : o.E₁.d = (-2 * o.r * o.E₀ - 2 * o.k * o.E₁ - 2 * o.t * o.E₂).v := by
  project_forms [E₀, E₁, E₂, d_y _ hf, d_z _ hf, d_x _ hf]
  super_ring

theorem d_E₂ : o.E₂.d = (-o.r * o.E₁ + (2 * o.a - 3 * o.k) * o.E₂).v := by
  project_forms [E₁, E₂, d_z _ hf, d_x _ hf]
  super_ring

omit hf
def K11 := o.a.d + (o.H + o.t * o.r).v
def K12 := o.t.d + ((2 * o.a - o.k) * o.t).v
def K21 := o.r.d - ((2 * o.a - o.k) * o.r).v

-- fourth curvature component via the trace d k

include hf

theorem K11_eq : o.K11 = (o.z * o.c - o.w * o.χ 1).v := by
  project_forms [K11, r, z_eq, o.eq_a.d hf]
  super_ring

theorem K12_eq : o.K12 = (o.z * o.q + o.y * o.cᴶ - o.w * o.χ 2).v := by
  project_forms [K12, z_eq, k_eq, o.eq_t.d hf]
  super_ring

theorem K21_eq : o.K21 = (o.x * o.c + o.w * o.χ 0).v := by
  project_forms [K21, x_eq, r, o.eq_c.d hf]
  super_ring

end

/-! ## Spinor calculus

Exterior covariant derivatives for the conformal connection:
* δ4 on fourth symmetric power of the dual, twisted by
  inverse determinant;
* δ2 on second symmetric power of the dual. -/

/-- Lie algebra action for δ4; connection entries or curvature
entries, with fourth entry specified via trace. -/
def act4 {S} [Super S] (a t r k : S) (u : ℕ → S) (j : ℕ) : S :=
  -(4 - 2 * (j : S)) * a * u j -
  (1 + (j : S)) * k * u j -
  (4 - (j : S)) * r * u (j + 1) -
  (j : S) * t * u (j - 1)

def δ4 (u : ℕ → o.J) (j : ℕ) : o.G :=
  (u j).d + (act4 o.a o.t o.r o.k u j).v

def δ2 (u : ℕ → o.J) (j : ℕ) : o.G :=
  (u j).d -
    ((2 - 2 * (j : o.J)) * o.a * u j +
    (j : o.J) * o.k * u j +
    (2 - (j : o.J)) * o.r * u (j + 1) +
    (j : o.J) * o.t * u (j - 1)).v

/-- The uncorrected part of N. -/
def W (j : ℕ) := o.row (D o.e (fun p => (o.s p).ψ j))

local instance (j) : Parity (o.W j) true := by unfold W; infer_instance

theorem v_W (j) : (o.W j).v = (o.ψ j).d := rfl

theorem d_W (j) : (o.W j).d = 2 * ((j : o.G) - 2) * o.H.v * (o.ψ j).v := by
  unfold W ψ
  rw [d_row_D _ ((j : ℤ) - 2) (by sy_reg)]
  · simp
  intro p hp z hz
  dsimp only
  rw [o.he hp z hz, State.turn_ψ]

theorem N_eq (j) : o.N j = o.W j + act4 o.a o.t o.r o.k o.ψ j := by
  unfold N nab W State.nabLow act4 a t r w c k ψ
  simp (disch := sy_reg) only [Pi.add_def, row_add, row_sub, row_mul, row_mul',
    jet_const, map_neg, map_sub, map_add, map_mul, map_ofNat, map_one, map_natCast, mul_assoc]

theorem δψ (j) : o.δ4 o.ψ j = (o.N j).v := by rw [δ4, N_eq, v_add, v_W]

/-- Second derivative gives curvature. -/
theorem δN (j) :
    o.δ4 o.N j =
      act4 o.K11 o.K12 o.K21 o.k.d (fun i => (o.ψ i).v) j := by
  cases j <;>
    project_forms [δ4, act4, K11, K12, K21, N_eq, v_W, d_W, Nat.succ_sub_one,
      Nat.add_sub_cancel, Nat.zero_sub, Nat.cast_succ, Nat.cast_zero, Nat.cast_add,
      Nat.cast_one] <;>
    super_ring

/-- Compatibility with contraction by E. -/
theorem δcontract (hf : o.OnF) (u : ℕ → o.J) (p : Bool) [∀ i, Parity (u i) p] (j) :
    o.δ2 (fun i => u i * o.E₀ + u (i + 1) * o.E₁ + u (i + 2) * o.E₂) j =
      o.δ4 u j * o.E₀.v + o.δ4 u (j + 1) * o.E₁.v + o.δ4 u (j + 2) * o.E₂.v := by
  cases j <;>
    project_forms [δ2, δ4, act4, d_E₀ _ hf, d_E₁ _ hf, d_E₂ _ hf,
      Nat.succ_sub_one, Nat.add_sub_cancel, Nat.zero_sub,
      Nat.cast_succ, Nat.cast_zero, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] <;>
    cases p <;> super_ring

theorem δχ (hf : o.OnF) (j) : o.δ2 o.χ j = (o.T j).v := by
  unfold χ T
  rw [δcontract _ hf _ false, δψ, δψ, δψ]
  rfl

/-- The algebraic integrability condition vanishes. The curvature terms
with c and q drop out of the contraction by wedge identities, and
the contracted Weyl-times-Weyl terms cancel. -/
theorem δT (hf : o.OnF) (j : ℕ) (hj : j < 3) : o.δ2 o.T j = 0 := by
  unfold T
  rw [δcontract _ hf _ true, δN, δN, δN,
    K11_eq _ hf, K12_eq _ hf, K21_eq _ hf, d_k _ hf]
  project_forms [act4, χ, E₀, E₁, E₂, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases this with rfl | rfl | rfl <;> super_ring

theorem d_T_zero (hf : o.OnF) (h : ∀ i < 3, (o.T i).v = 0) (j : ℕ) (hj : j < 3) :
    (o.T j).d = 0 := by
  have e := o.δT hf j hj
  unfold δ2 at e
  rw [sub_eq_zero] at e
  rw [e]
  project_forms [h j hj, h (j - 1) (by omega)]
  by_cases hn : j + 1 < 3
  · rw [h _ hn]; super_ring
  · have : j = 2 := by omega
    subst j; super_ring

/-! ## Bianchi identity for the Cartan curvature

In our quotient, its right hand side is just built out of
`δ2 χ`. The only algebraic property of χ we need for this
conclusion is the pair of wedge identities below. -/

section

private def U (j : ℕ) := o.z * o.χ j + o.x * o.χ (j + 1)
private def V (j : ℕ) := o.y * o.χ j + o.zᴶ * o.χ (j + 1)

private theorem wedge_U (j) : o.U j = 0 := by
  unfold U χ E₀ E₁ E₂
  super_ring

private theorem wedge_V (j) : o.V j = 0 := by
  unfold V χ E₀ E₁ E₂
  super_ring

variable (hf : o.OnF)
include hf

theorem dFa : (o.F 0).d = o.w.v * (o.T 1).v := by
  calc
    _ = o.w.v * o.δ2 o.χ 1 + (o.U 0).v := by
      rw [o.eq_a.dd]
      structure_eq hf
      project_forms [U, δ2, r, z_eq, x_eq]
      super_ring
    _ = _ := by rw [δχ _ hf, wedge_U, v_zero, add_zero]

theorem dFb : (o.F 1).d = o.w.v * (o.w.v * (o.T 2).v) := by
  calc
    _ = o.w.v * (o.w.v * o.δ2 o.χ 2 + 2 * (o.U 1).v) := by
      rw [o.eq_b.dd]
      structure_eq hf
      project_forms [U, δ2, r, z_eq, x_eq]
      super_ring
    _ = _ := by rw [δχ _ hf, wedge_U, v_zero, mul_zero, add_zero]

theorem dFc : (o.F 2).d = -(o.T 0).v := by
  rw [o.eq_c.dd, ← δχ _ hf]
  structure_eq hf
  project_forms [δ2, r]
  super_ring

theorem dFt : (o.F 3).d = o.w.v * (o.T 2).v := by
  calc
    _ = o.w.v * o.δ2 o.χ 2 + (o.U 1 + (o.V 0)ᴶ).v := by
      rw [o.eq_t.dd]
      structure_eq hf
      project_forms [U, V, δ2, r, z_eq, x_eq, k_eq]
      super_ring
    _ = _ := by rw [δχ _ hf, wedge_U, wedge_V, map_zero, add_zero, v_zero, add_zero]

theorem dFq : (o.F 4).d = -((o.T 1).v + (o.T 1).vᴳ) := by
  rw [o.eq_q.dd, ← δχ _ hf]
  structure_eq hf
  project_forms [δ2, r, k_eq]
  super_ring

theorem dFy : (o.F 5).d = 0 := by
  calc
    _ = (-o.w * (o.V 1 + (o.V 1)ᴶ)).v := by
      rw [o.eq_y.dd]
      structure_eq hf
      project_forms [V, z_eq]
      super_ring
    _ = 0 := by rw [wedge_V, map_zero, add_zero, mul_zero, v_zero]

theorem dF_zero (ht : ∀ j < 3, (o.T j).v = 0) (n) : (o.F n).d = 0 := by
  cases n using FslotCases
  · rw [dFa _ hf, ht _ (by decide), mul_zero]
  · rw [dFb _ hf, ht _ (by decide), mul_zero, mul_zero]
  · rw [dFc _ hf, ht _ (by decide), neg_zero]
  · rw [dFt _ hf, ht _ (by decide), mul_zero]
  · rw [dFq _ hf, ht _ (by decide), map_zero, add_zero, neg_zero]
  · exact o.dFy hf

theorem T_zero_of_dF (hw : ∀ p, o.P p → p.w ≠ 0)
    (hd : ∀ n, (o.F n).d = 0) (j : ℕ) (hj : j < 3) :
    (o.T j).v = 0 := by
  have cancel (x : o.G) : o.w.v * x = 0 → x = 0 :=
    o.val_cancel (f := fun p => (p.w : ℂ)) (by sy_reg) (fun p hp => by exact_mod_cast hw p hp)
  have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases this with rfl | rfl | rfl
  · rw [← neg_eq_zero, ← dFc _ hf, hd]
  · apply cancel; rw [← dFa _ hf, hd]
  · apply cancel; rw [← dFt _ hf, hd]

end

/-! ## The subsidiary field T in the moving frame -/

def μ := (o.y * o.z * o.zᴶ * o.x).v

def density (p : Pt) : ℂ := o.l p * ((o.s p).det p.w : ℂ)

theorem μ_eq : o.μ = o.val o.density * o.vol := by
  unfold μ y z x
  rw [← row_conj _ (by sy_reg)]
  unfold density State.det
  simp only [v_mul, v_row, vec, AP.y, quad_0, quad_1, quad_2, quad_3, rc_1, rc_2, rc_3,
    State.z_3, State.x_3, map_zero, val_const, map_one, zero_mul, add_zero, vol,
    Complex.ofReal_sub, Complex.normSq_eq_conj_mul_self]
  simp (disch := sy_reg) only [val_mul, val_sub]
  super_ring

theorem small_of_μ {f : Pt → ℂ} (hf : o.Reg 0 f) (h : o.μ * o.val f = 0) : o.Small f := by
  have hn (p) (hp : o.P p) : o.density p ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (o.hg hp).1.ne') (by exact_mod_cast (o.hg hp).2.ne')
  rw [μ_eq, mul_assoc] at h
  exact o.small_of_vol hf (o.val_cancel (by unfold density; sy_reg) hn h)

private def expRow (u : Pt → Row) (p : Pt) : Row := fun i =>
  pair (u p) ((o.s p).Y p.w (o.l p)) * AP.y (o.l p) i +
  pair (u p) ((o.s p).Z p.w) * (o.s p).z p.w i +
  pair (u p) (rc ((o.s p).Z p.w)) * rc ((o.s p).z p.w) i +
  u p 3 * (o.s p).x p.w i

private theorem exp_row (u p) (h : (o.s p).Good p.w (o.l p)) :
    u p = o.expRow u p := by
  have e := h.row_expand (u p)
  rw [pair_X_right] at e
  exact e.symm

variable {u : Pt → Row}

theorem resolve (hu : o.Reg 1 u) :
    o.row u =
      o.jet (fun p => pair (u p) ((o.s p).Y p.w (o.l p))) * o.y +
      o.jet (fun p => pair (u p) ((o.s p).Z p.w)) * o.z +
      o.jet (fun p => pair (u p) (rc ((o.s p).Z p.w))) * o.zᴶ +
      o.jet (fun p => u p 3) * o.x := by
  calc
    _ = o.row (o.expRow u) := by
      apply o.row_congr hu (by unfold expRow; sy_reg)
      intro p hp
      have e := (o.hg hp).eventually (o.hs hp).continuousAt
        (w := Pt.w) continuousAt_fst.snd (o.hl hp).continuousAt
      exact e.mono (o.exp_row u)
    _ = _ := by
      unfold expRow y z x
      simp (disch := with_unfolding_all sy_reg) only [row_add, row_mul, row_conj]

theorem resolve_value (hu : o.Reg 0 u) :
    o.vec u =
      o.val (fun p => pair (u p) ((o.s p).Y p.w (o.l p))) * o.y.v +
      o.val (fun p => pair (u p) ((o.s p).Z p.w)) * o.z.v +
      o.val (fun p => pair (u p) (rc ((o.s p).Z p.w))) * (o.zᴶ).v +
      o.val (fun p => u p 3) * o.x.v := by
  calc
    _ = o.vec (o.expRow u) :=
      o.vec_congr hu (by unfold expRow; sy_reg) (fun _ hp => o.exp_row _ _ (o.hg hp))
    _ = _ := by
      unfold expRow y z x
      rw [← row_conj _ (by sy_reg)]
      simp (disch := with_unfolding_all sy_reg) only [vec_add, vec_mul, v_row]

theorem T_frame (j) :
    o.T j = -o.B j * (o.y * o.z * o.zᴶ) +
      o.A j * (o.y * o.z * o.x) +
      o.B (j + 1) * (o.y * o.zᴶ * o.x) -
      o.A (j + 1) * (o.z * o.zᴶ * o.x) := by
  unfold T N E₀ E₁ E₂ A B AP.A AP.B
  simp (disch := with_unfolding_all sy_reg) only [jet_sub]
  rw [resolve _ (by sy_reg), resolve _ (by sy_reg), resolve _ (by sy_reg)]
  super_ring

def OnAB : Prop := ∀ j < 4,
  o.Small (fun p => AP.A o.e o.s p j) ∧ o.Small (fun p => AP.B o.e o.l o.s p j)

theorem v_A (h : o.OnAB) (j) (hj : j < 4) : (o.A j).v = 0 :=
  o.val_small (h j hj).1

theorem v_B (h : o.OnAB) (j) (hj : j < 4) : (o.B j).v = 0 :=
  o.val_small (h j hj).2

theorem v_T (h : o.OnAB) (j) (hj : j < 3) : (o.T j).v = 0 := by
  have hj' : j < 4 := by omega
  have hj1 : j + 1 < 4 := by omega
  project_forms [T_frame, v_A _ h _ hj', v_B _ h _ hj', v_A _ h _ hj1, v_B _ h _ hj1]
  super_ring

theorem onAB_of_T (h : ∀ j < 3, (o.T j).v = 0) : o.OnAB := by
  intro j hj
  suffices o.μ * (o.A j).v = 0 ∧ o.μ * (o.B j).v = 0 from
    ⟨o.small_of_μ (by sy_reg) this.1, o.small_of_μ (by sy_reg) this.2⟩
  have extract (i : ℕ) (hi : i < 3) (v w : o.J)
      (a : o.μ * (o.A j).v = v.v * (o.T i).v)
      (b : o.μ * (o.B j).v = w.v * (o.T i).v) :=
    show o.μ * (o.A j).v = 0 ∧ o.μ * (o.B j).v = 0 from by rw [a, b, h _ hi]; simp
  cases j with
  | zero =>
    apply extract 0 (by decide) (o.zᴶ) o.x <;>
      project_forms [μ, T_frame] <;> super_ring
  | succ i =>
    apply extract i (by omega) (-o.y) (-o.z) <;>
      project_forms [μ, T_frame] <;> super_ring

/-! ## Both subsidiary identities -/

theorem d_T (h : o.OnAB) (j : ℕ) (hj : j < 3) :
    (o.T j).d = o.μ * o.val (fun p => ABcurl o.e o.l o.s p j) := by
  rw [T_frame]
  have hj' : j < 4 := by omega
  have hj1 : j + 1 < 4 := by omega
  -- Differentiate only the coefficient fields: all other terms
  -- already contain an A or B factor.
  simp only [d_add, d_sub, d_neg, d_mul, v_neg,
    v_A _ h _ hj', v_B _ h _ hj', v_A _ h _ hj1, v_B _ h _ hj1,
    neg_zero, σ_zero, zero_mul, add_zero]
  -- Resolve each exterior derivative and wedge to extract curl.
  unfold A B ABcurl μ
  simp (disch := with_unfolding_all sy_reg) only [d_jet, val_sub, val_add, resolve_value, v_mul]
  super_ring

theorem ABcurl_small (hf : o.OnF) (h : o.OnAB) (j) (hj : j < 3) :
    o.Small (fun p => ABcurl o.e o.l o.s p j) := by
  apply o.small_of_μ (by unfold ABcurl; sy_reg)
  rw [← d_T _ h _ hj]
  exact o.d_T_zero hf (o.v_T h) j hj

theorem Fcurl_small (hf : o.OnF) (h : o.OnAB) (i j k n) :
    o.Small (fun p => Fcurl o.e o.l o.s p i j k n) :=
  o.cyc_small (m := fun p a b => AP.F o.e o.l o.s p a b n)
    (by sy_reg) (fun _ _ _ => congrFun (F_comm ..) n)
    (o.dF_zero hf (o.v_T h) n) i j k

open Filter Topology

theorem onAB_of_flat (hw : ∀ p, o.P p → p.w ≠ 0)
    (hf : ∀ p, o.P p → ∀ᶠ q in 𝓝 p, AP.F o.e o.l o.s q = 0) :
    o.OnAB := by
  have van (n) : o.F n = 0 := by
    have e (i j) : o.jet (fun p => AP.F o.e o.l o.s p i j n) = 0 := by
      rw [← map_zero o.jc, ← jet_const]
      refine o.jet_congr (by sy_reg) (o.reg_const _) (fun p hp => ?_)
      exact (hf p hp).mono (fun _ h => congrFun (congrFun (congrFun h i) j) n)
    simp [F, two, e]
  have onF : o.OnF := by intro n; rw [van, v_zero]
  have dF (n) : (o.F n).d = 0 := by rw [van, d_zero]
  exact o.onAB_of_T (o.T_zero_of_dF onF hw dF)

end Context

/-! ## Conclusions in AP variables -/

open Filter Topology

/-- Curvature equations imply all equations away from scri. -/
public theorem fullAt_of_F_zero {e : ℝ} {l : Pt → ℝ} {s : Pt → State} {p : Pt}
    (hw : p.w ≠ 0) (he : EquivAt s p) (hi : InvAt l p)
    (hs : ContDiffAt ℝ 2 s p) (hl : ContDiffAt ℝ 2 l p)
    (hg : (s p).Good p.w (l p))
    (hf : ∀ᶠ q in 𝓝 p, F e l s q = 0) : FullAt e l s p := by
  let o : Context := {
    e, l, s, P := Eq p, err := fun _ => 0
    hs := by rintro _ rfl; exact hs
    hl := by rintro _ rfl; exact hl
    he := by rintro _ rfl; exact he
    hi := by rintro _ rfl; exact hi
    hg := by rintro _ rfl; exact hg
  }
  have h := o.onAB_of_flat (by rintro _ rfl; exact hw) (by rintro _ rfl; exact hf)
  have zero {f} (h : o.Small f) : f p = 0 := by
    obtain ⟨C, hC⟩ := h
    have : ‖f p‖ ≤ C p * 0 := (hC p rfl).2
    simpa using this
  exact ⟨hg,
    fun i j => congrFun (congrFun hf.self_of_nhds i) j,
    fun j hj => zero (h j hj).1,
    fun j hj => zero (h j hj).2⟩

private theorem uniform (o : Context) (he : ∀ p, 0 ≤ o.err p)
    {ι : Type} [Fintype ι] (f : ι → Pt → ℂ) (h : ∀ i, o.Small (f i)) :
    ∃ C : Pt → ℝ, ∀ p, o.P p →
      ContinuousAt C p ∧ ∀ i, ‖f i p‖ ≤ C p * o.err p := by
  choose C hC using h
  refine ⟨fun p => ‖fun i => C i p‖, fun p hp => ⟨?_, fun i => ?_⟩⟩
  · exact (continuousAt_pi.mpr (fun i => (hC i p hp).1)).norm
  · refine (hC i p hp).2.trans (mul_le_mul_of_nonneg_right ?_ (he p))
    exact (le_abs_self _).trans (norm_le_pi_norm (fun j => C j p) i)

variable (e : ℝ) (l : Pt → ℝ) (s : Pt → State)

private def ctx : Context where
  e := e
  l := l
  s := s
  P p := ContDiffAt ℝ 2 s p ∧ ContDiffAt ℝ 2 l p ∧
    EquivAt s p ∧ InvAt l p ∧ (s p).Good p.w (l p)
  err := defect e l s
  hs h := h.1
  hl h := h.2.1
  he h := h.2.2.1
  hi h := h.2.2.2.1
  hg h := h.2.2.2.2

private theorem small {f} (h : ∀ p, ‖f p‖ ≤ defect e l s p) :
    (ctx e l s).Small f :=
  ⟨fun _ => 1, fun p _ => ⟨continuousAt_const, by rw [one_mul]; exact h p⟩⟩

private theorem onF : (ctx e l s).OnF := by
  intro n
  apply Context.v_two_small
  intro i j
  apply small
  intro p
  let f := F e l s p
  have h := (norm_le_pi_norm (f i j) n).trans
    ((norm_le_pi_norm (f i) j).trans (norm_le_pi_norm f i))
  exact h.trans ((le_add_of_nonneg_right (norm_nonneg _)).trans
    (le_add_of_nonneg_right (norm_nonneg _)))

private theorem onAB : (ctx e l s).OnAB := by
  intro j hj
  constructor
  · apply small
    intro p
    have h := norm_le_pi_norm (fun k : Fin 4 => A e s p k) ⟨j, hj⟩
    exact h.trans ((le_add_of_nonneg_left (norm_nonneg _)).trans
      (le_add_of_nonneg_right (norm_nonneg _)))
  · apply small
    intro p
    have h := norm_le_pi_norm (fun k : Fin 4 => B e l s p k) ⟨j, hj⟩
    exact h.trans (le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (norm_nonneg _)))

public theorem curl_estimate :
    ∃ C : Pt → ℝ, ∀ p, ContDiffAt ℝ 2 s p → ContDiffAt ℝ 2 l p →
      EquivAt s p → InvAt l p → (s p).Good p.w (l p) →
      ContinuousAt C p ∧
      (∀ i j k m, ‖Fcurl e l s p i j k m‖ ≤ C p * defect e l s p) ∧
      ∀ j < 3, ‖ABcurl e l s p j‖ ≤ C p * defect e l s p := by
  let f : ((Fin 4 × Fin 4 × Fin 4 × Fin 6) ⊕ Fin 3) → Pt → ℂ :=
    Sum.elim (fun t p => Fcurl e l s p t.1 t.2.1 t.2.2.1 t.2.2.2)
      (fun j p => ABcurl e l s p j)
  let o := ctx e l s
  have hf := onF e l s
  have ha := onAB e l s
  have h i : o.Small (f i) := by
    cases i with
    | inl t => exact o.Fcurl_small hf ha ..
    | inr j => exact o.ABcurl_small hf ha j j.isLt
  have he (p) : 0 ≤ o.err p :=
    add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
  obtain ⟨C, hC⟩ := uniform o he f h
  refine ⟨C, ?_⟩
  intro p hs hl he hi hg
  obtain ⟨hc, hb⟩ := hC p ⟨hs, hl, he, hi, hg⟩
  exact ⟨hc, fun i j k n => hb (.inl (i, j, k, n)), fun j hj => hb (.inr ⟨j, hj⟩)⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Syz
