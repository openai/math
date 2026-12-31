module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.CartanDiff

/-!
# Cartan identities I: conformal gauge

Here we rewrite the equations as the parallel section and curvature
equations for a conformal connection, plus Bianchi in frame
variables. We also derive the connection difference formula.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.CartanProof

open scoped Extensions.Matrix

set_option autoImplicit false

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
open scoped Matrix Matrix.Norms.Elementwise ContDiff
sb_fix_matrix

noncomputable section

open SmoothBranching.CEFE Lin

open SmoothBranching
open scoped SmoothBranching.PolyFamily
open Filter Topology

public lemma par {u : V 4 → Raw} {z : V 4} (h : RawVac u z) (i : Fin 4) :
    pd i (fun y => (u y).I) z + ((u z).A i).act (u z).I = 0 := by
  exact congrFun (congrArg Res.E h.eqn) i

public lemma isWeyl {u : V 4 → Raw} {z : V 4} (h : RawVac u z) :
    IsWeyl (weyl (u z)) := by
  have hv : resH (u z).I.Ω (legs (u z).A) (u z).r 0 = 0 := congrArg Res.H h.eqn
  rw [resH, (plin% (hTarget (u z).I.Ω)).map_zero, sub_zero] at hv
  unfold IsWeyl weyl Raw.cof
  rw [← pull₁_legs (legs (u z).A) h.det, hWedge_pull, hv]
  exact (plin% (pull₃ (E := HP) (u z).cof⁻¹)).map_zero

lemma get_J (I : Tcr) (r : Two LorAlg) (i j : Fin 4) :
    (map₂ (insertJ I) r).get i j = insertJ I (r.get i j) := by
  have e : map₂ (insertJ I) r = two fun i j => insertJ I (r.get i j) := by
    refine Prod.ext (funext ?_) (funext ?_) <;> intro i <;> fin_cases i <;> rfl
  rw [e]
  apply get_two
  intro i j
  rw [Two.get_flip, insJ₂_neg]

public lemma curvature {u : V 4 → Raw} {z : V 4} (h : RawVac u z) (i j : Fin 4) :
    pd i (fun y => (u y).A j) z - pd j (fun y => (u y).A i) z +
      ((u z).A i).br ((u z).A j) =
      insertJ (u z).I (on₂ (weyl (u z)) ((u z).A i).e ((u z).A j).e) := by
  let d := parts (fun y => (u y).A) z
  have hc : d₁ d + tSquare (u z).A = map₂ (insertJ (u z).I) (u z).r :=
    sub_eq_zero.mp (congrArg Res.F h.eqn)
  have e₁ : (d₁ d).get i j = d i j - d j i := by
    apply get_two
    intro _ _
    rw [neg_sub]
  have e₂ : (tSquare (u z).A).get i j = ((u z).A i).br ((u z).A j) :=
    get_two (fun i j => tbr_flip ((u z).A i) ((u z).A j)) i j
  rw [pd_apply h.dA, pd_apply h.dA, on₂_weyl h.det, ← get_J, ← hc, get₁_add, e₁, e₂]
  rfl

public lemma kconn_apply (r : Raw) (i : Fin 4) (v : TAlg) :
    kconn r i v = kw r.I (weyl r) (r.A i) v := rfl

public lemma kconn_act {u : V 4 → Raw} {z : V 4} (h : RawVac u z) (i : Fin 4) (v : TAlg) :
    (kconn (u z) i v).act (u z).I =
      ((u z).A i).act (v.act (u z).I) + v.act (pd i (fun y => (u y).I) z) := by
  rw [kconn_apply, kw, tAct₁_add, insertJ_act, add_zero, tbr_act,
    add_eq_zero_iff_eq_neg.mp (par h i), tAct₂_neg]
  rfl

/-! ## Difference equation -/

public lemma difference {u u' : V 4 → Raw} {z : V 4}
      (h : RawVac u z) (h' : RawVac u' z) (hI : (u' z).I = (u z).I)
      (i j : Fin 4) :
    let α := fun y => (u' y).A - (u y).A
    let e' := legs (u' z).A
    connCurl (kconn ∘ u) i j α z =
      insertJ (u z).I
        (on₂ (weyl (u' z) - weyl (u z)) (e' i) (e' j) +
         on₂ (weyl (u z)) (α z i).e (α z j).e) - (α z i).br (α z j) := by
  dsimp only [connCurl, connPd, Pi.sub_apply, Function.comp_apply, legs]
  rw [pd_fun_sub (h'.dAi _) (h.dAi _), pd_fun_sub (h'.dAi _) (h.dAi _),
    kconn_apply, kconn_apply, kw, kw]
  have c' := curvature h' i j
  rw [hI] at c'
  rw [on₂_flip, tbr_flip ((u z).A j)]
  simp only [OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Cartan.cartan_lin]
  rw [← c', ← curvature h i j]
  abel

/-! ## Bianchi -/

section
variable {E : Type} [AddCommGroup E]

lemma cyc_add (f g : Fin 4 → Fin 4 → Fin 4 → E) :
    cyc (fun i j k => f i j k + g i j k) = cyc f + cyc g := by
  have q (i j k) :
      f i j k + g i j k + (f j k i + g j k i) + (f k i j + g k i j) =
      (f i j k + f j k i + f k i j) + (g i j k + g j k i + g k i j) := by abel
  unfold cyc
  simp_rw [q]
  funext i; fin_cases i <;> rfl

set_option synthInstance.maxSize 1024 in
public lemma cyc_zero [Module ℝ E]
    (f : Fin 4 → Fin 4 → Fin 4 → E) (ha : ∀ i j k, f i j k = -f i k j)
    (h : cyc f = 0) (i j k : Fin 4) :
    f i j k + f j k i + f k i j = 0 := by
  let P i j k := f i j k + f j k i + f k i j = 0
  have rot {i j k} (p : P j k i) : P i j k := by
    unfold P at *
    rw [← p]
    abel
  have flip {i j k} (p : P i k j) : P i j k := by
    unfold P
    rw [ha, ha j, ha k, ← neg_zero, ← p]
    abel
  have diag (i j) : P i j j := by
    have q : (2 : ℝ) • f i j j = 0 := by
      rw [two_smul, add_eq_zero_iff_eq_neg]; exact ha ..
    unfold P
    rw [(smul_eq_zero.mp q).resolve_left (by norm_num), zero_add, ha, neg_add_cancel]
  let S (i j k : Fin 4) :=
    j = k ∨ (i = 1 ∧ j = 2 ∧ k = 3) ∨ (i = 0 ∧ j = 3 ∧ k = 2) ∨
    (i = 0 ∧ j = 1 ∧ k = 3) ∨ (i = 0 ∧ j = 2 ∧ k = 1)
  have base {i j k} (s : S i j k) : P i j k := by
    rcases s with rfl | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact diag ..
    · exact congrFun h 0
    · exact congrFun h 1
    · exact congrFun h 2
    · exact congrFun h 3
  let R i j k := S i j k ∨ S j k i ∨ S k i j
  have pos {i j k} (r : R i j k) : P i j k := by
    rcases r with r | r | r
    · exact base r
    · exact rot (base r)
    · exact rot (rot (base r))
  have cover : ∀ i j k, R i j k ∨ R i k j := by unfold R S; decide
  exact (cover i j k).elim pos (fun r => flip (pos r))

end

section
open SmoothBranching.Extensions
variable (u : V 4 → Raw) (z : V 4)

/-- Summand of the cyclic G equation. -/
def g (i j k : Fin 4) : LorAlg :=
  (pd i (fun y => (u y).r) z).get j k + ((u z).A i).op ((u z).r.get j k)

/-- Covariant derivative of coframe (symmetric by torsion equation). -/
def C (i j : Fin 4) : V 4 :=
  (pd i (fun y => (u y).A j) z).e +
    ((u z).A i).γ.act ((u z).A j).e +
    ((u z).A i).lam • ((u z).A j).e

variable {u z} (h : RawVac u z)
include h

lemma C_comm (i j : Fin 4) : C u z i j = C u z j i := by
  have e := congrArg TAlg.e (curvature h i j)
  rw [e₁_add, e₁_sub] at e
  have br (a b : TAlg) :
      (a.br b).e = a.γ.act b.e - b.γ.act a.e + a.lam • b.e - b.lam • a.e := rfl
  have J (I : Tcr) (m : LorAlg) : (insertJ I m).e = 0 := rfl
  rw [br, J] at e
  unfold C
  apply sub_eq_zero.mp
  rw [← e]
  abel

lemma g_zero (i j k : Fin 4) :
    g u z i j k + g u z j k i + g u z k i j = 0 := by
  apply cyc_zero
  · intro i j k
    unfold g
    rw [Two.get_flip, (u z).r.get_flip,
      (plin% (((u z).A i).op)).map_neg, neg_add]
  · have eq : resG (u z).I (u z).A (u z).r
        (d₂ (parts (fun y => (u y).r) z)) 0 = 0 :=
      congrArg Res.G h.eqn
    rw [resG, (plin% (gSource (u z).I)).map_zero, add_zero] at eq
    unfold g
    rw [cyc_add]
    exact eq

lemma bw_eq (i j k : Fin 4) :
    on₂ (bw u z i) ((u z).A j).e ((u z).A k).e =
      g u z i j k -
        on₂ (weyl (u z)) (C u z i j) ((u z).A k).e -
        on₂ (weyl (u z)) ((u z).A j).e (C u z i k) := by
  have he (j) : DifferentiableAt ℝ (fun y => ((u y).A j).e) z := by
    poly_fam; exact h.diff
  have ee : (fun y => on₂ ((weyl ∘ u) y) ((u y).A j).e ((u y).A k).e)
      =ᶠ[𝓝 z] (fun y => (u y).r.get j k) :=
    h.eventual_det.mono fun _ d => on₂_weyl d j k
  rw [g, ← pd_lin (get₁ j k) h.dr, ← ee.pd_eq, ← on₂_weyl h.det,
    pd_on₂ h.dw (he j) (he k), pd_lin e₁ (h.dAi j), pd_lin e₁ (h.dAi k)]
  simp only [bw, twist, C, Function.comp_apply, OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Cartan.cartan_lin, on₂_infrot, TAlg.op]
  rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, add_mul, add_mul, one_mul, add_smul, add_smul]
  abel

end

public lemma bianchi {u : V 4 → Raw} {z : V 4} (h : RawVac u z) (i j k : Fin 4) :
    let e := legs (u z).A
    on₂ (bw u z i) (e j) (e k) +
      on₂ (bw u z j) (e k) (e i) +
      on₂ (bw u z k) (e i) (e j) = 0 := by
  dsimp only [legs]
  rw [bw_eq h, bw_eq h, bw_eq h,
    on₂_flip _ ((u z).A j).e, on₂_flip _ ((u z).A k).e, on₂_flip _ ((u z).A i).e,
    C_comm h i j, C_comm h i k, C_comm h j k, ← g_zero h i j k]
  abel

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.CartanProof
