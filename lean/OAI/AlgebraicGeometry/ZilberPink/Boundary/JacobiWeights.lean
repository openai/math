module

public import OAI.AlgebraicGeometry.ZilberPink.Boundary.Structure
public import OAI.AlgebraicGeometry.ZilberPink.Boundary.Weight
public import OAI.AlgebraicGeometry.ZilberPink.Boundary.InitialConditions
import OAI.NumberTheory.Transcendence.Exponential.Flow.GradeComplex
import OAI.NumberTheory.Transcendence.Groups.Lie.Cochar

/-!
# Jacobi weights

Analyze an eigenvector in the Lie algebra by exponentiating. The resulting
one-parameter group has the weight property w.r.t. conjugation by w(2).
Project to G, then (if zero) to vector part V, then to central line U.
This detects that the eigenvalue must be 1, 2 or 4 respectively.

The computation of bounds on indices uses the faithful representation on
the triples.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed
open OAI.NumberTheory.Transcendence Groups
open Pink Matrix Set
open scoped ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n]
variable (S : Seed n)
open Tri
attribute [local instance 100] LieRing.ofAssociativeRing

def jacH : Hodge S.J := S.hG.map S.L

lemma jacH_diag (t) : S.jacH (t,t) = S.w t := rfl

lemma run_jacH (s x v y) :
    run (S.jacH s).val (tri x v y) =
    tri x (run (S.hG s).val v) ((s.1:ℂ) * s.2 * y) := by
  change run (S.L _).val _ = _
  rw [S.run_L, S.m_hG, Units.val_mul]

lemma spans_jac :
    Spans S.jacH (fun p q => -1 ≤ p ∧ p ≤ 0 ∧ -1 ≤ q ∧ q ≤ 0) := by
  intro W hw w _
  induction w using casesTri with | _ x v y =>
  obtain ⟨a,b,rfl,ha,hb⟩ := S.types v
  change ∀ s, run (S.hG s).val a = _ at ha
  change ∀ s, run (S.hG s).val b = _ at hb
  rw [show tri x (a+b) y = tri x 0 0 + tri 0 a 0 + tri 0 b 0 + tri 0 0 y by simp]
  refine W.add_mem (W.add_mem (W.add_mem
    (hw 0 0 (by omega) _ ?_) (hw (-1) 0 (by omega) _ ?_))
    (hw 0 (-1) (by omega) _ ?_)) (hw (-1) (-1) (by omega) _ ?_)
  all_goals
    intro s
    change run (S.jacH s).val _ = _
    rw [S.run_jacH,tri_smul]
    simp [char,ha,hb]

/-- Elementary weight test on a one-parameter subgroup. -/
private lemma probe (t : ℂˣ) (ht : (t:ℂ) = 2) (e : ℂ)
    (f : ℂ → S.J) (ha : ∀ x y, f (x+y) = f x * f y)
    (hn : ¬ ∀ x, f x = 1)
    (hc : ∀ x, S.w t * f x * (S.w t)⁻¹ = f (x*e)) :
    ((∀ x, (f x).val ∈ S.J.W) → ((∀ x, (f x).val ∈ S.U) → e = 4) ∧
      (¬(∀ x, (f x).val ∈ S.U) → e = 2)) ∧
    (¬(∀ x, (f x).val ∈ S.J.W) → e = 1) := by
  -- f(x*(e-k)) = difference at e and at k
  have step (k y : ℂ) (h : e ≠ k) :
      ∃ x, S.w t * f x * (S.w t)⁻¹ = f y * f (x*k) := by
    let x := y/(e-k)
    have hx : x*(e-k) = y := div_mul_cancel₀ _ (sub_ne_zero.mpr h)
    exact ⟨x,by rw [hc, ← ha, show x*e = y+x*k by linear_combination hx]⟩
  constructor
  case right =>
    contrapose!
    intro h y
    obtain ⟨x,hx⟩ := step 1 y h
    have hp := congrArg S.P.hom hx
    rw [mul_one,map_mul,map_mul,map_inv,S.P_w,(S.commute_scal ..).eq,
      mul_inv_cancel_right, map_mul] at hp
    exact (S.quotient.2 _).mp (mul_right_cancel (hp.symm.trans (one_mul _).symm))

  intro hw
  constructor
  · intro hu
    by_contra h
    refine hn (fun y => ?_)
    obtain ⟨x,hx⟩ := step 4 y h
    suffices S.w t * f x * (S.w t)⁻¹ = f (x*4) from
      mul_right_cancel (hx.symm.trans (this.trans (one_mul _).symm))
    obtain ⟨z,hz⟩ := (S.mem_U _).mp (hu x)
    rw [show x*4 = (x+x)+(x+x) by ring, ha, ha, ← hz, S.conj_u, ← S.u_add, ← S.u_add,
      S.mj_w, Units.val_pow_eq_pow_val, ht]
    congr 1
    ring
  · contrapose!
    intro h y
    obtain ⟨x,hx⟩ := step 2 y h
    have hf (b) := S.eq_N ((S.lev_W _).mpr (hw b))
    rw [mul_two,ha,hf x,hf y,S.w_conj,S.N_mul,S.N_mul,S.N_eq,ht,two_smul] at hx
    have hv : S.V (f y) = 0 := add_right_cancel (hx.1.symm.trans (zero_add _).symm)
    exact (S.mem_U _).mpr ⟨_,(hv ▸ hf y).symm⟩

open OAI.NumberTheory.Transcendence.Exponential.Flow.Bridge Filter Topology

private lemma exp_test {G : Subgroup (GL n ℂ)} (hG : ZClosed (G : Set (GL n ℂ)))
    (A : Matrix n n ℂ) :
    (∀ x : ℂ, cexp (x • A) ∈ G) ↔ A ∈ lieOf G := by
  refine ⟨fun h => ?_, fun h _ => cexp_mem hG ((lieOf G).smul_mem _ h)⟩
  have ht : Tendsto (fun x : ℂ => x • A) (𝓝[≠] 0) (𝓝 0) := by
    simpa using! ((continuous_id.smul (continuous_const (y := A))).tendsto (0:ℂ)).mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))
  obtain ⟨x,hx,h0⟩ := ((ht.eventually (cexp_local hG)).and self_mem_nhdsWithin).exists
  exact ((lieOf G).toSubmodule.smul_mem_iff h0).mp (hx (h x))

private lemma powinj : Function.Injective (fun z : ℤ => (2:ℂ)^z) := by
  intro a b h
  simpa using congrArg norm h

lemma types_jac : Types S.jacH S.U := by
  intro p q A hA hn hc
  obtain ⟨a,b,hab,hpq⟩ := S.spans_jac.adj hn hc
  refine ⟨by omega, by omega, ?_⟩

  let t := Units.mk0 (2:ℂ) (by norm_num)
  let f : ℂ → S.J := fun x =>
    ⟨cexp (x • A), cexp_mem S.J.closed (S.J.lie.smul_mem _ hA)⟩
  have plus (x y) : f (x+y) = f x * f y := by
    refine Subtype.ext (Units.ext ?_)
    change NormedSpace.exp ((x+y) • A) = NormedSpace.exp (x • A) * NormedSpace.exp (y • A)
    rw [add_smul,Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left x).smul_right y)]
  have nontriv (h : ∀ x, f x = 1) : False := by
    have := (exp_test zClosed_subgroup_bot A).mp (fun x => congrArg Subtype.val (h x))
    rw [lieOf_bot] at this
    exact hn this

  let e := (2:ℂ)^(-(p+q))
  have hc' : (S.w t).val.val * A * ((S.w t).val⁻¹).val = e • A := by
    have hh := hc (t,t)
    rw [jacH_diag,char,← zpow_add₀ t.ne_zero,← neg_add] at hh
    exact hh
  have conj (x) : S.w t * f x * (S.w t)⁻¹ = f (x*e) := by
    refine Subtype.ext (Units.ext ?_)
    change (S.w t).val.val * NormedSpace.exp (x • A) * ((S.w t).val⁻¹).val =
      NormedSpace.exp ((x*e) • A)
    rw [← Matrix.exp_units_conj, mul_smul_comm, smul_mul_assoc, hc', smul_smul]

  have probe := S.probe t rfl e f plus nontriv conj
  have hw : (∀ x, (f x).val ∈ S.J.W) ↔ A ∈ lieOf S.J.W := exp_test S.W_closed A
  have hu : (∀ x, (f x).val ∈ S.U) ↔ A ∈ lieOf S.U := exp_test S.U_closed A
  rw [hw,hu] at probe
  by_cases u : A ∈ lieOf S.U
  · have w := lieOf_mono S.U_le_W u
    have : -(p+q) = 2 := powinj ((probe.1 w).1 u |>.trans (by norm_num))
    exact ⟨by omega, iff_of_true w (by omega), iff_of_true u (by omega)⟩

  by_cases w : A ∈ lieOf S.J.W
  · have : -(p+q) = 1 := powinj ((probe.1 w).2 u |>.trans (by norm_num))
    exact ⟨by omega, iff_of_true w (by omega), iff_of_false u (by omega)⟩
  · have : -(p+q) = 0 := powinj ((probe.2 w).trans (by norm_num))
    exact ⟨by omega, iff_of_false w (by omega), iff_of_false u (by omega)⟩

end OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed
