module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.CartanProof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# Cartan identities II: physical gauge

In the physical interior we rewrite the equations in terms of
physical coframe and Lorentz connection: the usual Poincaré
equations. We also identify the Killing connection.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

open scoped Extensions.Matrix

set_option autoImplicit false

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
open scoped Matrix Matrix.Norms.Elementwise ContDiff
sb_fix_matrix

noncomputable section
section
namespace Kerr
open SmoothBranching.CEFE Lin

namespace CartanProof
open SmoothBranching SmoothBranching.Extensions
open scoped SmoothBranching.PolyFamily SmoothBranching.VRing
open _root_.Filter Topology

/-! ## Projection calculus

Projection onto the Poincaré algebra converts the Lie bracket
compatibly with the change in projection induced by action on I.
This also handles connection curvature by the chain rule.
-/

def br (p q : PA) : PA := (p.2.act q.1 - q.2.act p.1, p.2.br q.2)

def dP (I dI : Tcr) (a : TAlg) : PA :=
  let dv := (- (I.Ω⁻¹ ^ 2) * dI.Ω) • a.e
  (dv, -skew dv I.n - skew (I.Ω⁻¹ • a.e) dI.n)

lemma proj_br {I : Tcr} (hn : I.dot I = 0) (hx : I.Ω ≠ 0) (a b : TAlg) :
    pproj I (a.br b) =
      br (pproj I a) (pproj I b) + dP I (-a.act I) b - dP I (-b.act I) a := by
  vring_mod [inv_mul_cancel₀ hx, hn]

lemma dP_zero (I : Tcr) (a : TAlg) : dP I 0 a = 0 :=
  (plin% (fun x => dP I x a)).map_zero

variable {z : V 4}

lemma pd_inv {f : V 4 → ℝ} (hf : DifferentiableAt ℝ f z) (hx : f z ≠ 0) (i : Fin 4) :
    pd i (fun y => (f y)⁻¹) z = - ((f z)⁻¹ ^ 2) * pd i f z := by
  have e : (fun y => f y * (f y)⁻¹) =ᶠ[𝓝 z] (fun _ => 1) :=
    (hf.continuousAt.eventually_ne hx).mono fun _ => mul_inv_cancel₀
  have d : DifferentiableAt ℝ (fun y => (f y)⁻¹) z := by poly_fam <;> assumption
  have eq := e.pd_eq (i := i)
  rw [pd_fun_mul hf d, pd_const, add_comm, add_eq_zero_iff_eq_neg] at eq
  rw [← inv_mul_cancel_left₀ hx (pd i (fun y => (f y)⁻¹) z), eq]
  ring

lemma pd_proj {I : V 4 → Tcr} {a : V 4 → TAlg}
    (hI : DifferentiableAt ℝ I z) (ha : DifferentiableAt ℝ a z)
    (hx : (I z).Ω ≠ 0) (i : Fin 4) :
    pd i (fun y => pproj (I y) (a y)) z =
      pproj (I z) (pd i a z) + dP (I z) (pd i I z) (a z) := by
  have dΩ : DifferentiableAt ℝ (fun y => (I y).Ω) z := by poly_fam; exact hI
  let v y := (I y).Ω⁻¹ • (a y).e
  have dv : DifferentiableAt ℝ v z := by unfold v; poly_fam <;> assumption
  dsimp only [pproj, dP]
  rw [pd_prodMk dv, pd_fun_sub, pd_bilin skew (by poly_fam) dv,
    pd_fun_smul (c := fun y => (I y).Ω⁻¹), pd_inv dΩ hx, pd_lin Ω₁ hI,
    pd_lin e₁ ha, pd_lin γ₁ ha, pd_lin n₁ hI, Prod.mk_add_mk, skew₁_add]
  · unfold v
    exact Prod.ext (add_comm ..) (by simp only; abel)
  all_goals poly_fam <;> assumption

lemma pw_on {r : Raw} (hx : r.I.Ω ≠ 0) (a b : TAlg) :
    on₂ (pweyl r) (pproj r.I a).1 (pproj r.I b).1 =
      r.I.Ω • on₂ (weyl r) a.e b.e := by
  dsimp only [pweyl, pproj]
  rw [on₂₁_smul, on₂₂_smul, on₂₃_smul, smul_smul, smul_smul, pow_succ,
    mul_inv_cancel_right₀ hx, sq, mul_inv_cancel_right₀ hx]

variable {u : V 4 → Raw}

def pa (r : Raw) (i : Fin 4) : PA := pproj r.I (r.A i)

lemma dpa (h : RawVac u z) (hx : (u z).I.Ω ≠ 0) (i : Fin 4) :
    DifferentiableAt ℝ (fun y => pa (u y) i) z := by
  poly_fam
  · exact h.diff
  · exact hx

lemma proj_curv (h : RawVac u z) (hx : (u z).I.Ω ≠ 0) (i j : Fin 4) :
    pd i (fun y => pa (u y) j) z - pd j (fun y => pa (u y) i) z +
      br (pa (u z) i) (pa (u z) j) =
      (0, on₂ (pweyl (u z)) (pa (u z) i).1 (pa (u z) j).1) := by
  unfold pa
  rw [pd_proj h.dI (h.dAi j) hx, pd_proj h.dI (h.dAi i) hx,
    add_eq_zero_iff_eq_neg.mp (par h i), add_eq_zero_iff_eq_neg.mp (par h j),
    pw_on hx, ← pproj_insertJ, ← curvature h, pproj₂_add, pproj₂_sub, proj_br h.null hx]
  abel

lemma pa_fst (r : Raw) (i : Fin 4) : (pa r i).1 = pcof r i := rfl
lemma pa_snd (r : Raw) (i : Fin 4) : (pa r i).2 = pconn r i := rfl

public lemma ptorsion (h : RawVac u z)
      (hx : (u z).I.Ω ≠ 0) (i j : Fin 4) :
    pd i (fun y => pcof (u y) j) z + (pconn (u z) i).act (pcof (u z) j) =
    pd j (fun y => pcof (u y) i) z + (pconn (u z) j).act (pcof (u z) i) := by
  have q := congrArg Prod.fst (proj_curv h hx i j)
  rw [Prod.fst_add, Prod.fst_sub, ← pd_fst (dpa h hx j), ← pd_fst (dpa h hx i)] at q
  simp only [br, pa_fst, pa_snd] at q
  apply sub_eq_zero.mp
  rw [← q]
  abel

public lemma pcurvature (h : RawVac u z)
      (hx : (u z).I.Ω ≠ 0) (i j : Fin 4) :
    pd i (fun y => pconn (u y) j) z - pd j (fun y => pconn (u y) i) z +
      (pconn (u z) i).br (pconn (u z) j) =
      on₂ (pweyl (u z)) (pcof (u z) i) (pcof (u z) j) := by
  have q := congrArg Prod.snd (proj_curv h hx i j)
  rw [Prod.snd_add, Prod.snd_sub, ← pd_snd (dpa h hx j), ← pd_snd (dpa h hx i)] at q
  simpa only [br, pa_fst, pa_snd] using q

lemma pkconn_apply (r : Raw) (i : Fin 4) (q : PA) :
    pkconn r i q =
      br (pproj r.I (r.A i)) q + (0, on₂ (pweyl r) q.1 (pproj r.I (r.A i)).1) := by
  rw [br, Prod.mk_add_mk, add_zero]
  rfl

public lemma pproj_conn (h : RawVac u z)
      (hx : (u z).I.Ω ≠ 0) {v : V 4 → TAlg} (dv : DifferentiableAt ℝ v z)
      (hv : (v z).act (u z).I = 0) (i : Fin 4) :
    pproj (u z).I (connPd (kconn ∘ u) i v z) =
      connPd (pkconn ∘ u) i (fun y => pproj (u y).I (v y)) z := by
  rw [connPd, Function.comp_apply, kconn_apply, kw, pproj₂_add, pproj₂_add, proj_br h.null hx,
    pproj_insertJ, hv, neg_zero, dP_zero, connPd, Function.comp_apply, pkconn_apply,
    pd_proj h.dI dv hx, add_eq_zero_iff_eq_neg.mp (par h i), pw_on hx]
  abel

/-! ## Physical Bianchi

Under conformal rescaling there's a correction term in the
covariant derivative; at weight 3 this drops out of the cyclic
sum, by the two sets of algebraic Weyl equations.
-/

def correction (n : V 4) (w : Two LorAlg) (a : V 4) : Two LorAlg :=
  (3 * mdot a n) • w - infrot (skew a n) w

def s (n a b : V 4) := (skew a n).act b + mdot a n • b

lemma s_comm (n a b : V 4) : s n a b = s n b a := by vring

lemma br_eq (n a : V 4) (M : LorAlg) :
    (skew a n).br M =
      mdot a n • M - skew (M.act a) n - (skew n (M.dual.act a)).dual := by vring

lemma correction_eq (n : V 4) (w : Two LorAlg) (a b c : V 4) :
    on₂ (correction n w a) b c =
      skew ((on₂ w b c).act a) n + (skew n ((on₂ w b c).dual.act a)).dual +
      on₂ w (s n a b) c - on₂ w (s n a c) b := by
  rw [on₂_flip w (s n a c)]
  simp only [correction, s, OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Cartan.cartan_lin, on₂_infrot, br_eq]
  rw [show (3 : ℝ) = 1+1+1 by norm_num, add_mul, add_mul, one_mul, add_smul, add_smul]
  abel

lemma correction_cyc (n : V 4) {w : Two LorAlg} (h : IsWeyl w) (a b c : V 4) :
    on₂ (correction n w a) b c +
      on₂ (correction n w b) c a +
      on₂ (correction n w c) a b = 0 := by
  rw [correction_eq, correction_eq, correction_eq, s_comm n a b, s_comm n b c, s_comm n c a]
  have z : 0 = skew 0 n + (skew n 0).dual := by simp only [OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Cartan.cartan_lin, add_zero]
  rw [z]
  conv_rhs =>
    lhs
    rw [← h.cyc b c a]
  rw [← h.cyc_dual b c a]
  simp only [OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Cartan.cartan_lin]
  abel

lemma pd_cube {f : V 4 → ℝ} (hf : DifferentiableAt ℝ f z) (i : Fin 4) :
    pd i (fun y => f y ^ 3) z = 3 * f z ^ 2 * pd i f z := by
  simp only [pow_succ, pow_zero, one_mul]
  rw [pd_fun_mul _ hf, pd_fun_mul hf hf]
  · ring
  · poly_fam; exact hf

lemma pd_cubeΩ (h : RawVac u z) (hx : (u z).I.Ω ≠ 0) (i : Fin 4) :
    pd i (fun y => (u y).I.Ω ^ 3) z =
      (u z).I.Ω ^ 3 * (3 * mdot (pcof (u z) i) (u z).I.n - 3 * ((u z).A i).lam) := by
  rw [pd_cube, pd_lin Ω₁ h.dI, add_eq_zero_iff_eq_neg.mp (par h i), Ω₁_neg,
    pcof, mdot₁_smul, smul_eq_mul]
  · vring_mod [inv_mul_cancel₀ hx]
  · poly_fam; exact h.diff

lemma pbw_eq (h : RawVac u z) (hx : (u z).I.Ω ≠ 0) (i : Fin 4) :
    pbw u z i = (u z).I.Ω ^ 3 •
      (bw u z i + correction (u z).I.n (weyl (u z)) (pcof (u z) i)) := by
  dsimp only [pbw, Function.comp_def, pweyl, bw, correction, twist, pconn]
  rw [pd_fun_smul, pd_cubeΩ h hx, mul_smul, infrot₂_smul, ← smul_add, ← smul_add,
    sub_smul, infrot₁_sub]
  · congr 1
    abel
  · poly_fam; exact h.diff
  · exact h.dw

public lemma pbianchi (h : RawVac u z)
      (hx : (u z).I.Ω ≠ 0) (i j k : Fin 4) :
    let θ := pcof (u z)
    on₂ (pbw u z i) (θ j) (θ k) +
      on₂ (pbw u z j) (θ k) (θ i) +
      on₂ (pbw u z k) (θ i) (θ j) = 0 := by
  intro θ
  have hb :
      on₂ (bw u z i) (θ j) (θ k) +
      on₂ (bw u z j) (θ k) (θ i) +
      on₂ (bw u z k) (θ i) (θ j) = 0 := by
    simp only [θ, pcof, OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Cartan.cartan_lin, ← smul_add]
    have q := bianchi h i j k
    dsimp only [legs] at q
    rw [q, smul_zero, smul_zero]
  simp only [pbw_eq h hx, OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Cartan.cartan_lin, ← smul_add]
  rw [add_add_add_comm (on₂ (bw u z i) _ _), add_add_add_comm (_ + _), hb, zero_add,
    correction_cyc _ (isWeyl h) (θ i) (θ j) (θ k), smul_zero]

end CartanProof

public theorem cartanAPI : CartanAPI where
  par := CartanProof.par
  curvature := CartanProof.curvature
  isWeyl := CartanProof.isWeyl
  bianchi := CartanProof.bianchi
  difference := CartanProof.difference
  kconn_act := CartanProof.kconn_act
  ptorsion := CartanProof.ptorsion
  pcurvature := CartanProof.pcurvature
  pbianchi := CartanProof.pbianchi
  pproj_conn := CartanProof.pproj_conn

end Kerr
end

public section
namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.Kerr.cartanAPI
end Assembly.Main

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
