module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Scope.Rotor
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Pact

/-!
# Installing a rotor from a pact

Use an auxiliary scalar ring R acting on the common paid cap. We only require
the x,y realizations to agree on a finite list of coefficients.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab


variable {L R V : Type} [CommRing L] [CommRing R] [AddCommGroup V]

lemma act_pow_eq {a : Act L V} {b : Act R V} {x y} (e : a x = b y) (n : ℕ) :
    a (x ^ n) = b (y ^ n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero,act_one,act_one]
  | succ n h =>
    rw [pow_succ,pow_succ]
    exact AddMonoidHom.ext fun _ => by rw [act_mul,act_mul,h,e]

namespace Scope

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (s : Scope ι L) (m : Mesh L V)
variable (a : Act R V) (x y : L →+* R) (N : ℕ) (C : Matrix ι ι R)

structure Fit : Prop where
  X : m.x s.X = a (x s.X)
  Y : m.y s.X = a (y s.X)
  H : m.x s.H = a (x s.H)
  Z : m.x s.z = a (x s.z)
  DR : mv m.x s.DR = mv a (s.DR.map x)
  DH : mv m.x s.high.D = mv a (s.high.D.map x)
  DY : mv m.y s.low.D = mv a (s.low.D.map y)
  U : s.up m.x = mv a (s.high.up.map x)

abbrev Agreement : Prop :=
  Pact s.w s.e s.k (x s.X) (y s.X) (x s.H) ((x s.z)^N)
    (s.DR.map x) (s.high.D.map x) (s.low.D.map y) C

abbrev install : Rotor ι V := ⟨N,mv a C⟩

variable {s m a x y N C}

theorem Fit.link (f : s.Fit m a x y) (p : s.Agreement x y N C) :
    s.Link m (install a N C) where
  low v i := by
    have := row_mem_pair a _ v i (p.low i)
    rw [mv_sub,mv_mul,mv_smul,Pi.sub_apply,col_apply,act_mul] at this
    rw [act_mul,act_pow_eq f.H,act_pow_eq f.Z,Mesh.pair,act_pow_eq f.X,act_pow_eq f.Y,
        f.DR,f.DY]
    exact this
  high {v} hv := by
    rw [mem_kernel,f.DY] at hv
    rw [mem_cross,f.DH]
    intro i
    obtain ⟨g,d,e⟩ := p.high i
    have k := hv i
    rw [act_pow_eq f.Y] at k
    have j := row_mem a (s.high.D.map x * C - g • (s.low.D.map y)) v i e
    rw [mv_sub,mv_smul,mv_mul,Pi.sub_apply,col_apply] at j
    have both := add_mem j (ran_le a d (ran_act_left a g k))
    rw [sub_add_cancel] at both
    rw [act_pow_eq f.H]
    exact both
  x v := by rw [f.X]; exact mv_col a C _ v
  y v := by rw [f.Y]; exact mv_col a C _ v
  surge v := by
    obtain ⟨D,d⟩ := p.surge
    refine ⟨mv a D v,?_⟩
    have := col_range.mpr fun i => row_mem a _ v i (d i)
    rw [mv_sub,mv_mul,mv_one] at this
    rw [f.X]
    exact this

variable {κ : Type} [Fintype κ]
variable (s m)

/-- Table movement approximately horizontal, up to the fee. -/
def Approx (r : Rotor ι V) (T : Matrix ι κ L) (d : ℕ) :=
  ∀ v : κ → V,
    r.C (mv m.y T v) -
      col (m.x (s.z ^ r.N)) (s.up m.x (mv m.x T v))
    ∈ ran (col (m.x (s.z ^ d)))

variable {s m}

omit [DecidableEq ι] in
lemma Fit.approx (f : s.Fit m a x y) {T : Matrix ι κ L} {d : ℕ}
    (tx : mv m.x T = mv a (T.map x)) (ty : mv m.y T = mv a (T.map y))
    (e : ∀ i j, x s.z ^ d ∣
      (C * T.map y - x s.z ^ N • (s.high.up.map x * T.map x)) i j) :
    s.Approx m (install a N C) T d := by
  intro v
  have := col_range.mpr fun i => row_mem a _ v i (e i)
  rw [mv_sub,mv_smul,mv_mul,mv_mul] at this
  rw [act_pow_eq f.Z,act_pow_eq f.Z,f.U,tx,ty]
  exact this

end Scope

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab
