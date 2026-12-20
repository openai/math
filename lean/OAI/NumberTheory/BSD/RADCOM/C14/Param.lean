module

public import OAI.NumberTheory.ShaFiniteness.Base

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Param

open Filter

variable (p : Param)

@[money_unfold] def T : ℝ := p.X ^ 30

@[money_unfold] def alpha : ℝ := p.T * p.L

def Pn : ℕ := pow2Aux (100 * p.t)

def A0 : ℕ := pow2Aux ((100 * C) * p.t)

theorem T_pos : 0 < p.T := pow_pos p.X_pos _

theorem alpha_pos : 0 < p.alpha := mul_pos p.T_pos p.L_pos

theorem log_P : Real.log p.P = p.L := by
  rw [P, L, h, Real.log_pow, mul_comm]
  norm_num

theorem Pn_dyadic : p.Pn = 2 ^ (100 * p.t) := (pow2Aux _).2

theorem A0_dyadic : p.A0 = 2 ^ ((100 * C) * p.t) := (pow2Aux _).2

@[money_add Pn] theorem Pn_real : (p.Pn : ℝ) = p.P := by
  rw [Pn_dyadic, P, X, r_eq, Nat.cast_pow, Nat.cast_pow, ← pow_mul,
    Nat.mul_comm 100 p.t]

@[money_add A0] theorem A0_real : (p.A0 : ℝ) = p.P ^ C := by
  rw [A0_dyadic, P, ← pow_mul, X, r_eq, Nat.cast_pow, Nat.cast_pow, ← pow_mul,
    Nat.mul_comm (100 * C) p.t]

theorem Pn_pos : 0 < p.Pn := by rw [Pn_dyadic]; exact Nat.two_pow_pos _

theorem A0_pos : 0 < p.A0 := by rw [A0_dyadic]; exact Nat.two_pow_pos _

instance : NeZero p.Pn := ⟨p.Pn_pos.ne'⟩
instance : NeZero p.A0 := ⟨p.A0_pos.ne'⟩

theorem tendsto_T : Tendsto T large atTop :=
  (tendsto_pow_atTop (by decide : 30 ≠ 0)).comp tendsto_X

instance : large.NeBot := by
  apply comap_neBot
  intro s hs
  obtain ⟨a,ha⟩ := eventually_atTop.1 hs
  obtain ⟨b,hb⟩ := exists_nat_gt (Real.exp 1e100)
  exact ⟨⟨max a b, hb.le.trans (by exact_mod_cast le_max_right a b)⟩, ha _ (le_max_left _ _)⟩

abbrev Digits := Fin p.d → ZMod p.W
abbrev Pkt (G : Type*) := p.Digits × G
abbrev Labels (G : Type*) := Fin p.d → G

variable {G : Type*} [AddCommGroup G]

def dotE (e : Fin p.d → ℤ) (g : p.Labels G) : G := ∑ i, e i • g i

def dotX (x : p.Digits) (g : p.Labels G) : G :=
  p.dotE (fun i => (x i).val) g

/-- Ignores auxiliary y-letter. -/
def dotPkt (w : p.Pkt G) (g : p.Labels G) : G := p.dotX w.1 g

theorem dotE_add (e : Fin p.d → ℤ) (g h : p.Labels G) :
    p.dotE e (g+h) = p.dotE e g + p.dotE e h := by
  simp only [dotE, Pi.add_apply, smul_add, Finset.sum_add_distrib]

theorem dotX_add (x : p.Digits) (g h : p.Labels G) :
    p.dotX x (g+h) = p.dotX x g + p.dotX x h :=
  p.dotE_add _ _ _

theorem dotPkt_add (w : p.Pkt G) (g h : p.Labels G) :
    p.dotPkt w (g+h) = p.dotPkt w g + p.dotPkt w h :=
  p.dotX_add _ _ _

end OAI.NumberTheory.ShaFiniteness.Param
