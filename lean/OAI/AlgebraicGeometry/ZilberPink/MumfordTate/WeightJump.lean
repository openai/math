module

public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.HodgeRange
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FlagCalculus

/-! # Twisting to center a jump -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open scoped Matrix.Norms.Elementwise

open FlagInterpolation AffineSystem

variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]

def JumpBound (F : Tape ℂ I) (p : ℤ) (v : I → ℂ) : Prop :=
  v ∈ F p ∧ v ∉ F (p+1)

variable {F : Tape ℂ I} {v : I → ℂ} {p : ℤ}

omit [DecidableEq I] [Fintype I] in
lemma break_std {d : I → ℤ} :
    JumpBound (std d) p v ↔
      (∀ i, v i ≠ 0 → p ≤ d i) ∧ ∃ i, v i ≠ 0 ∧ d i = p := by
  simp only [JumpBound, mem_std]
  push Not
  refine ⟨fun ⟨h,i,l,n⟩ => ⟨fun j ne => le_of_not_gt fun lt => ne (h _ lt),
    i,n,le_antisymm (by omega) (le_of_not_gt fun lt => n (h _ lt))⟩,
    fun ⟨h,i,n,e⟩ => ⟨fun j lt => of_not_not (fun ne => lt.not_ge (h j ne)),i,by omega,n⟩⟩

lemma break_push (g : GL I ℂ) :
    JumpBound (push g.val F) p v ↔ JumpBound F p (g⁻¹.val *ᵥ v) := by
  unfold JumpBound
  simp only [←mem_glSub, glSub_eq_map]
  rfl

lemma break_piece {M : MHS I} {z} (h : v ∈ M.piece z) (hv : v ≠ 0) :
    JumpBound M.F z.1 v := by
  rw [JumpBound,M.F_eq,M.F_eq]
  refine ⟨DirectSum.le_part M.piece (p := fun i => z.1 ≤ i.1) z le_rfl h,
    fun e => hv ((M.internal.proj_same h).symm.trans (M.internal.mem_part.mp e z (by omega)))⟩

omit [DecidableEq I] [Fintype I] in
lemma break_exists {d} (h : Fits d F) (ne : v ≠ 0) :
    ∃ a : ℤ, a.natAbs ≤ d ∧ JumpBound F a v := by
  have lo : v ∈ F (-d) := by rw [h.lo]; trivial
  have hi a (ha : v ∈ F a) : a ≤ d := by
    by_contra! gt
    rw [h.bot gt] at ha
    exact ne ha
  obtain ⟨a,h,m⟩ := Int.exists_greatest_of_bdd ⟨_,hi⟩ ⟨_,lo⟩
  have := hi a h
  have := m _ lo
  exact ⟨a,by omega,h,fun e => (lt_add_one a).not_ge (m _ e)⟩

def tie (v : I → ℤ) (j : J) : I × J → ℤ :=
  vecTensor v (Pi.single j 1)

omit [DecidableEq I] [Fintype I] [Fintype J] in
lemma cast_tie {R : Type} [CommRing R] (v : I → ℤ) (j : J) :
    (Int.cast ∘ tie v j : _ → R) = vecTensor (Int.cast ∘ v) (Pi.single j 1) := by
  ext ⟨a,b⟩
  simp [tie, vecTensor_apply, Pi.single_apply]

omit [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J] in
lemma break_vecTensor {d : I → ℤ} {e : J → ℤ} {w}
    (h : JumpBound (std d) p v) (g : JumpBound (std e) (-p) w) :
    JumpBound (std (fun ij : I × J => d ij.1 + e ij.2)) 0 (vecTensor v w) := by
  rw [break_std] at *
  rcases h with ⟨h,i,u,a⟩
  rcases g with ⟨g,j,t,b⟩
  refine ⟨fun ⟨i,j⟩ n => ?_, (i,j), mul_ne_zero u t, by simp [a,b]⟩
  rw [vecTensor_apply, mul_ne_zero_iff] at n
  simpa using add_le_add (h i n.1) (g j n.2)

variable {i : FI} {X : AffineSystem i} {e : TensorExpr} {s : X.H.Mark}

def offset (X : AffineSystem i) (e : TensorExpr) := cost e * X.bud

def bandEnd (X : AffineSystem i) (e : TensorExpr) := e.tens (tateExpression (offset X e))

lemma fits_eval (h : X.Good) (s e) :
    Fits (offset X e) ((X.V.fiber s).eval e).F := by
  rw [eval_F_push (h.F s)]
  exact (inScale_wt h.grade e).fits.push (Units.isUnit _)

lemma break_tie (h : X.Good) {k} (pk : TateCoordinate (X.V.fiber s) k)
    {v : e.idx X.n → ℤ} {a : ℤ} (le : a.natAbs ≤ offset X e)
    (b : JumpBound ((X.V.fiber s).eval e).F a (Int.cast ∘ v)) :
    JumpBound ((X.V.fiber s).eval (bandEnd X e)).F 0 (Int.cast ∘ tie v (tip k (offset X e) a)) := by
  let f := tateExpression (offset X e)
  let j := tip k (offset X e) a
  have t : JumpBound ((X.V.fiber s).eval f).F (-a) (Pi.single j 1) := by
    refine break_piece (z := (-a,-a)) ?_ (fun e => by simpa using congrFun e j)
    simp only [MHS.mem_piece, MHS.eval_action]
    exact tip_action pk le
  unfold bandEnd
  rw [eval_F_push (h.F s), break_push, ← map_inv] at b t ⊢
  rw [wt_tens, TensorExpr.eval_tens, cast_tie, glTens_val, kronecker_mulVec_vecTensor]
  exact break_vecTensor b t

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
