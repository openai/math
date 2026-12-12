module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Saturation
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Splitting
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.MatrixSplitting

/-!
# Splitting the analytic integral lattice
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice
open Polynomial Matrix OAI.NumberTheory.Transcendence

open Filter _root_.Topology Coefficients PurePeriod Function.Periodic
open scoped Matrix.Norms.Operator

variable {A n : Type} [CommRing A] [DecidableEq n] [Fintype n]

/-- New exponential-frame coordinates for gauge B/u. -/
def twist (p : A →+* ℂ) (u : A[X]) (D : ℂ → ℂ → GL n ℂ) (B : Matrix n n A[X]) (c z : ℂ) :=
  (germ p c z u)⁻¹ • ((D c z).val * B.map (germ p c z))

lemma twist_map {S : Type} [CommRing S] (φ : A →+* S) (p : S →+* ℂ) (u : A[X]) D
    (B : Matrix n n A[X]) :
    twist p (u.map φ) D (B.map (mapRingHom φ)) = twist (p.comp φ) u D B := by
  funext c z
  unfold twist germ
  rw [ev_map, mat_ev_map]

variable (p : A →+* ℂ) (g u : A[X]) (D : ℂ → ℂ → GL n ℂ)

lemma twist_smul (a : A[X]) (B : Matrix n n A[X]) (c z) :
    twist p u D (a • B) c z = germ p c z a • twist p u D B c z := by
  rw [twist, twist, mat_map_smul, Matrix.mul_smul,smul_comm]

lemma twist_mul (B T : Matrix n n A[X]) (c z) :
    twist p u D (B*T) c z = twist p u D B c z * T.map (germ p c z) := by
  rw [twist, twist, Matrix.map_mul, Matrix.smul_mul, mul_assoc]

/-- Simultaneous denominator bounds. -/
structure Clearing : Prop where
  pos (c : ℂ) (hc : ev p c g = 0) :
    Ext (fun z => germ p c z u • (D c z).val)
  neg (c : ℂ) (hc : ev p c g = 0) :
    Ext (fun z => germ p c z u • ((D c z)⁻¹).val)

lemma Clearing.map {S : Type} [CommRing S] (φ : A →+* S) (q : S →+* ℂ)
    (h : Clearing (q.comp φ) g u D) :
    Clearing q (g.map φ) (u.map φ) D := by
  constructor
  · simp only [germ,ev_map]; exact h.pos
  · simp only [germ,ev_map]; exact h.neg

private def integral : Submodule A[X] (Matrix n n A[X]) where
  carrier := {B | ∀ c, ev p c g = 0 → Ext (twist p u D B c)}
  zero_mem' _ _ := (Ext.const 0).cong (.of_forall fun _ => by simp [twist])
  add_mem' h k c hc := ((h c hc).add (k c hc)).cong
    (.of_forall fun _ => by simp [twist, Matrix.map_add, mul_add,smul_add])
  smul_mem' a _ h c hc := ((reg_germ a).ext.smul (h c hc)).cong
    (.of_forall fun z => (twist_smul _ _ _ _ _ c z).symm)

variable {p g u D}

/-- A section with zero corrected value divides by g in the lattice. -/
private lemma divides (l : Line p g) (clr : Clearing p g u D) (ne : u.map p ≠ 0)
    {B : Matrix n n A[X]} (z : ∀ c, ev p c g = 0 → Reg (twist p u D B c) 0) :
    ∃ B' ∈ integral p g u D, B = g • B' := by
  have h (c) (hc : ev p c g = 0) : B.map (ev p c) = 0 := by
    obtain ⟨_,k⟩ := clr.neg c hc
    have w := k.mul (z c hc)
    rw [mul_zero] at w
    refine (reg_germ_mat B).unique (w.congr ?_)
    filter_upwards [germ_ne (c := c) ne] with x hx
    rw [twist, Matrix.smul_mul, Matrix.mul_smul,smul_inv_smul₀ hx,
      ← mul_assoc,← Units.val_mul,inv_mul_cancel,Units.val_one,one_mul]
  obtain ⟨B',rfl⟩ := l.dvd_mat h
  exact ⟨B',fun c hc => l.cancel hc ((z c hc).congr (.of_forall (twist_smul _ _ _ _ _ _))),rfl⟩

private lemma inside (clr : Clearing p g u D) (ne : u.map p ≠ 0) (B) :
    u ^ 2 • B ∈ integral p g u D := by
  intro c hc
  refine ((clr.pos c hc).mul (reg_germ_mat (p := p) (c := c) B).ext).cong ?_
  filter_upwards [germ_ne (c := c) ne] with x hx
  rw [twist_smul, twist, map_pow, pow_two, mul_smul, smul_inv_smul₀ hx,
    Matrix.smul_mul]

variable {K : Type} [Field K]

theorem integral_split {i : K →+* ℂ} {g u : K[X]} {D : ℂ → ℂ → GL n ℂ}
    (l : Line i g) (clr : Clearing i g u D) (hu : u.eval 0 ≠ 0) (ω : n → ℤ) :
    ∃ δ B H F, Split u u.natDegree ω δ B H ∧
      (∀ c, ev i c g = 0 → Reg (twist i u D B c) (F c)) ∧ Sat i g F := by
  have une : u ≠ 0 := fun e => hu (by rw [e,eval_zero])
  have ne := (Polynomial.map_ne_zero_iff l.inj).mpr une
  obtain ⟨δ,B,H,s,r,span⟩ := splitting_mat (integral i g u D) ω u hu (inside clr ne)
    (fun A h T c hc => ((h c hc).mul (reg_germ_mat T).ext).cong
      (.of_forall fun z => (twist_mul _ _ _ _ _ _ _).symm))
  choose! F hf using (show ∀ c, ev i c g = 0 → Ext (twist i u D B c) from r)

  refine ⟨δ,B,H,F,s,hf,fun T test => ?_⟩
  have z c (hc : ev i c g = 0) : Reg (twist i u D (B*T) c) 0 := by
    rw [← test c hc]
    exact ((hf c hc).mul (reg_germ_mat T)).congr
      (.of_forall fun _ => (twist_mul ..).symm)
  obtain ⟨B',hB',e⟩ := divides l clr ne z
  obtain ⟨X,rfl⟩ := span _ hB'
  rw [← Matrix.mul_smul] at e
  have e' := congrArg (H * ·) e
  simp only [← mul_assoc,s.inv_mul,Matrix.smul_mul,one_mul] at e'
  have eq : T = g • X := Matrix.ext fun a b => mul_left_cancel₀ (pow_ne_zero _ une)
    (congrFun (congrFun e' a) b)
  intro c hc
  rw [eq,mat_map_smul,hc,zero_smul]
