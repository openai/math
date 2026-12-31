module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectPastTubeWardPrism
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectPastTubeWardLines
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.ProfileModes
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Symbol laws at a charge

Algebraic part of constructing the symbol rows. In particular,
given the regular geometry for the symbol rows over each active
sheet, we obtain the single-sheet and mixed identities at the charge.
We also collect elementary exterior symbol identities.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Lines

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open CEFE
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise Fleet

sb_fix_matrix
open Ultra

open scoped PolyFamily

/-! ## Exterior symbols -/

open Tube.Sym (ctr₂)

namespace Cartan
open scoped Toll.Tactic VRing

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

def one (L : E →ₗ[ℝ] F) : Frm E →ₗ[ℝ] Frm F where
  toFun z := L ∘ z
  map_add' _ _ := funext fun _ => L.map_add _ _
  map_smul' _ _ := funext fun _ => L.map_smul _ _

def two (L : E →ₗ[ℝ] F) : Two E →ₗ[ℝ] Two F where
  toFun := map₂ L
  map_add' _ _ := Prod.ext (funext fun _ => L.map_add _ _) (funext fun _ => L.map_add _ _)
  map_smul' _ _ := Prod.ext (funext fun _ => L.map_smul _ _) (funext fun _ => L.map_smul _ _)

section
variable (L : E →ₗ[ℝ] F)

lemma one_val (z : Frm E) (i) : one L z i = L (z i) := rfl
lemma two_get (z : Two E) (i j) : (two L z).get i j = L (z.get i j) :=
  FormCalc.get_map L.isLinear z i j

lemma map_contract (v : V 4) (x : Frm E) :
    L (contract4 v x) = contract4 v (one L x) := by
  simp only [contract4, sum4, map_add, map_smul, one_val]

lemma map_long (p : V 4) (x : E) :
    one L (long4 p x) = long4 p (L x) :=
  funext fun _ => L.map_smul _ _

lemma map_ctr₂ (v : V 4) (x : Two E) :
    one L (ctr₂ v x) = ctr₂ v (two L x) := by
  funext i
  rw [one_val]
  unfold ctr₂
  rw [map_contract]
  simp only [two_get]; rfl

lemma map_wedgeK (p : V 4) (x : Frm E) :
    two L (wedgeK p x) = wedgeK p (one L x) := by
  apply Two.ext
  intro i j
  simp only [two_get, wedgeK, FormCalc.get_w11, map_sub, map_smul, one_val]

lemma map_wedge₂ (p : V 4) (x : Two E) :
    one L (wedge₂ p x) = wedge₂ p (two L x) := by
  have ot (f : Fin 4 → Fin 4 → Fin 4 → E) :
      one L (tri f) = tri (fun i j k => L (f i j k)) := by
    funext i; fin_cases i <;> rfl
  simp only [wedge₂, w12, cyc, ot, two_get, map_add, map_smul]

lemma map_ctr₃ (v : V 4) (x : Tri E) :
    two L (ctr₃ v x) = ctr₃ v (one L x) := by
  apply Prod.ext
  · funext i
    change L (-cross3 _ _ i) = -cross3 _ _ i
    have h (j k : Fin 4) :
        L (-(v j • x k - v k • x j)) = -(v j • one L x k - v k • one L x j) := by
      simp only [map_neg, map_sub, map_smul, one_val]
    fin_cases i
    · exact h 2 3
    · exact h 3 1
    · exact h 1 2
  · funext i
    change L (v i.succ • x 0 - v 0 • x i.succ) = _
    rw [map_sub, map_smul, map_smul]; rfl

end

lemma eq₀ {x y : E} (h : ∀ L : E →ₗ[ℝ] ℝ, L x = L y) : x = y :=
  sub_eq_zero.mp <| (Module.forall_dual_apply_eq_zero_iff ℝ _).mp (fun l => by rw [map_sub, h, sub_self])

lemma eq₁ {x y : Frm E}
    (h : ∀ L : E →ₗ[ℝ] ℝ, one L x = one L y) : x = y :=
  funext fun i => eq₀ fun L => congrFun (h L) i

lemma eq₂ {x y : Two E}
    (h : ∀ L : E →ₗ[ℝ] ℝ, two L x = two L y) : x = y := by
  apply Prod.ext
  · exact funext fun i => eq₀ fun L => congrFun (congrArg Prod.fst (h L)) i
  · exact funext fun i => eq₀ fun L => congrFun (congrArg Prod.snd (h L)) i

variable (p v : V 4)

lemma on_one (x : Frm E) :
    ctr₂ v (wedgeK p x) =
      dot4 p v • x - long4 p (contract4 v x) := by
  apply eq₁; intro L
  simp only [map_ctr₂, map_wedgeK, map_sub, map_smul, map_long, map_contract]
  generalize one L x = y
  vring

lemma on_two (x : Two E) :
    ctr₃ v (wedge₂ p x) =
      dot4 p v • x - wedgeK p (ctr₂ v x) := by
  apply eq₂; intro L
  simp only [map_ctr₃, map_wedge₂, map_sub, map_smul, map_wedgeK, map_ctr₂]
  generalize two L x = y
  vring

lemma on_three (x : Tri E) :
    wedge₂ p (ctr₃ v x) =
      dot4 p v • x - long4 v (contract4 p x) := by
  apply eq₁; intro L
  simp only [map_ctr₃, map_wedge₂, map_sub, map_smul, map_long, map_contract]
  generalize one L x = y
  vring

lemma ctr₂_ctr₃ (x : Tri E) : ctr₂ v (ctr₃ v x) = 0 := by
  apply eq₁; intro L
  simp only [map_ctr₂, map_ctr₃, map_zero]
  generalize one L x = y
  vring

lemma ctr₁_ctr₂ (x : Two E) : contract4 v (ctr₂ v x) = 0 := by
  apply eq₀; intro L
  simp only [map_contract, map_ctr₂, map_zero]
  generalize two L x = y
  vring

lemma wedge_long (x : E) : wedgeK p (long4 p x) = 0 := by
  apply eq₂; intro L
  simp only [map_wedgeK, map_long, map_zero]
  generalize L x = y
  vring

lemma wedge_wedge (x : Frm E) : wedge₂ p (wedgeK p x) = 0 := by
  apply eq₁; intro L
  simp only [map_wedge₂, map_wedgeK, map_zero]
  generalize one L x = y
  vring

@[toll_rule] lemma bi_ctr₂ : IsBilinearMap ℝ (ctr₂ (E := E)) := by poly_fam

end Cartan

/-! ## Shape -/

section
variable {α : Type} {k : Charge} (single : Bool → α) (mixed : α)

lemma pick_single {s : Bool} (hs : Single s k) :
    pickBranch k single mixed = single s := by
  cases s
  · simp [pickBranch, hs.1, hs.2 true (by decide)]
  · simp [pickBranch, hs.1, hs.2 false (by decide)]

lemma pick_mixed (hm : Mixed k) :
    pickBranch k single mixed = mixed := by
  simp [pickBranch, hm false, hm true]

lemma pick_neg : pickBranch (-k) single mixed = pickBranch k single mixed := by
  simp [pickBranch]

lemma pick_flip [Neg α] (k : Charge) {s t : Bool → α} {m n : α}
    (hs : ∀ i, s i = -t i) (hm : m = -n) :
    pickBranch k s m = -pickBranch k t n := by
  unfold pickBranch
  split
  · exact hs _
  split
  · exact hs _
  · exact hm

end

lemma asCL_apply {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (h : IsLinearMap ℝ f) (x : E) :
    asCL f h x = f x := rfl

variable [Setup]

open CEFE.Wave (kin pole quad)

section
variable [UIdx] [Load] (k : Charge)

lemma probe_neg : probe (-k) = -probe k := by
  rw [probe, probe, pick_neg]
  apply pick_flip
  · intro s
    rw [beat_neg, inv_neg, neg_smul]
  · funext x
    rw [Pi.neg_apply, beat_neg, inv_neg, neg_mul, neg_mul, neg_smul]

lemma cmpE_neg : cmpE (-k) = -cmpE k := by
  funext x; apply ContinuousLinearMap.ext; intro y
  simp only [cmpE, asCL_apply, probe_neg, Pi.neg_apply, neg_apply]
  exact (plin% (fun p => contract4 p y)).map_neg _

lemma cmpF_neg : cmpF (-k) = -cmpF k := by
  funext x; apply ContinuousLinearMap.ext; intro y
  simp only [cmpF, asCL_apply, probe_neg, Pi.neg_apply, neg_apply]
  exact (plin% (fun p => ctr₂ p y)).map_neg _

lemma cmpG_neg : cmpG (-k) = -cmpG k := by
  funext x; apply ContinuousLinearMap.ext; intro y
  simp only [cmpG, asCL_apply, probe_neg, Pi.neg_apply, neg_apply]
  exact (plin% (fun p => ctr₃ p y)).map_neg _

set_option backward.isDefEq.respectTransparency.types false in
lemma symbol_neg : symbol (-k) = -symbol k := by
  funext x; apply ContinuousLinearMap.ext; intro u
  have L : IsLinearMap ℝ (fun p => princ (frame x) p u) := by
    simp only [princ, asCL_apply]
    poly_fam
  simp only [symbol, moment_neg, Pi.neg_apply, neg_apply]
  exact L.map_neg _

lemma gauge_neg_aux {E : Type} [AddCommGroup E] [Module ℝ E]
    (x : V 4) (u : Frm E) :
    long4 (moment (-k) x) (contract4 (probe (-k) x) u) =
      long4 (moment k x) (contract4 (probe k x) u) := by
  have L := plin% (fun p => long4 p (contract4 (probe k x) u))
  rw [moment_neg, probe_neg, Pi.neg_apply, Pi.neg_apply,
    (plin% (fun p => contract4 p u)).map_neg, (Sym.linear_long E _).map_neg,
    L.map_neg, neg_neg]

lemma gaugeU_neg : gaugeU (-k) = gaugeU k := by
  funext x
  rw [gaugeU, gaugeU]
  exact ContinuousLinearMap.ext fun z => gauge_neg_aux k x z

lemma gaugeE_neg : gaugeE (-k) = gaugeE k := by
  funext x
  rw [gaugeE, gaugeE]
  exact ContinuousLinearMap.ext fun z => gauge_neg_aux k x z

lemma gaugeA_neg : gaugeA (-k) = gaugeA k := by
  funext x
  rw [gaugeA, gaugeA]
  exact ContinuousLinearMap.ext fun z => gauge_neg_aux k x z

lemma gaugeB_neg : gaugeB (-k) = gaugeB k := by
  funext x; apply ContinuousLinearMap.ext; intro b
  simp only [gaugeB, moment_neg, probe_neg, asCL_apply, Function.comp_apply, Pi.neg_apply]
  rw [(plin% (fun p => ctr₂ p b)).map_neg,
    (plin% (wedgeK (E := LorAlg) (-moment k x))).map_neg,
    (plin% (fun p => wedgeK p (ctr₂ (probe k x) b))).map_neg, neg_neg]

set_option backward.isDefEq.respectTransparency.types false in
lemma gauge_neg : gauge (-k) = gauge k := by
  funext x
  simp only [gauge, gaugeU_neg, gaugeB_neg, gaugeA_neg]

lemma cmpH_neg : cmpH (-k) = -cmpH k := by
  simp only [cmpH, pick_neg]
  apply pick_flip
  · intro s
    rw [beat_neg, inv_neg, neg_smul]
  · funext x; apply ContinuousLinearMap.ext; intro h
    simp only [beat_neg, moment_neg, gaugeA_neg, Pi.neg_apply, map_neg, mul_neg, ← neg_sub', smul_neg,
      neg_mul, neg_neg, neg_apply, smul_apply, sub_apply, ContinuousLinearMap.comp_apply]

lemma cmp_eq (x : V 4) (y : Res) :
    cmp k x y = (cmpE k x y.E, cmpF k x y.F, cmpG k x y.G, cmpH k x y.H) := by
  unfold cmp; rfl

lemma cmp_neg : cmp (-k) = -cmp k := by
  funext x; apply ContinuousLinearMap.ext; intro y
  simp only [Pi.neg_apply, neg_apply, cmp_eq, cmpE_neg, cmpF_neg, cmpG_neg, cmpH_neg]
  rfl

lemma shape : Shape k where
  symbol_neg := symbol_neg k
  probe_neg := probe_neg k
  cmpE_neg := cmpE_neg k
  cmpF_neg := cmpF_neg k
  cmpG_neg := cmpG_neg k
  cmpH_neg := cmpH_neg k
  cmp_neg := cmp_neg k
  gaugeU_neg := gaugeU_neg k
  gaugeE_neg := gaugeE_neg k
  gaugeB_neg := gaugeB_neg k
  gaugeA_neg := gaugeA_neg k
  gauge_neg := gauge_neg k
  tt_neg := by rw [tt, tt, pick_neg]
  cok_neg := by rw [cok, cok, pick_neg]

  symbol_eq _ _ := by unfold symbol; rfl
  cmp_eq := cmp_eq k
  gauge_eq _ _ := by unfold gauge; rfl
  gauge_e _ _ := by unfold gauge gaugeE gaugeU; rfl

  cmpE_eq _ _ := by unfold cmpE; rfl
  cmpF_eq _ _ := by unfold cmpF; rfl
  cmpG_eq _ _ := by unfold cmpG; rfl
  gaugeU_eq _ _ := by unfold gaugeU; rfl
  gaugeE_eq _ _ := by unfold gaugeE; rfl
  gaugeB_eq _ _ := by unfold gaugeB; rfl
  gaugeA_eq _ _ := by unfold gaugeA; rfl

  probe_single hs _ := by rw [probe, pick_single _ _ hs]; rfl
  cmpH_single hs _ _ := by rw [cmpH, pick_single _ _ hs]; rfl
  tt_single hs _ _ := by rw [tt, pick_single _ _ hs]; rfl
  cok_single hs := by rw [cok, pick_single _ _ hs]
  tt_mixed hm := by rw [tt, pick_mixed _ _ hm]
  cok_mixed hm := by rw [cok, pick_mixed _ _ hm]

end

/-! ## Active charge geometry -/

section
variable [UIdx] [Load] {k : Charge} {x : V 4} {s : Bool}

/-- Adequate geometry and field extensions at a point in the joint
support of a charge. -/
structure Lit (k : Charge) (x : V 4) : Prop where
  ne : k ≠ 0
  beat_ne {s : Bool} (hs : k s ≠ 0) : beat s k ≠ 0
  illum {s : Bool} (hs : k s ≠ 0) : Illuminated s x
  cross (hm : Mixed k) : crossTerm x ≠ 0
  crossInv_eq (hm : Mixed k) : crossInv x = (crossTerm x)⁻¹
  pole_eq : blanket port.range biPole (frame x) = biPole (frame x)

lemma moment_pair (k : Charge) (x : V 4) :
    moment k x = beat false k • optic false x + beat true k • optic true x := by
  rw [moment, Fintype.sum_bool, add_comm]
  rfl

lemma moment_single (hs : Single s k) (x : V 4) :
    moment k x = beat s k • optic s x :=
  congrFun hs.moment x

namespace Lit

lemma cases (h : Lit k x) : (∃ s, Single s k) ∨ Mixed k := by
  obtain ⟨s,hs⟩ := active_sheet h.ne
  exact (single_or_mixed hs).imp (fun hs => ⟨s,hs⟩) id

lemma det (h : Lit k x) : (frame x).det ≠ 0 := by
  obtain ⟨s,hs⟩ := active_sheet h.ne
  exact (h.illum hs).light.det

lemma null (h : Lit k x) (hs : k s ≠ 0) :
    Sym.dotQ (frame x) (optic s x) (optic s x) = 0 := by
  rw [Sym.dotQ_self, (h.illum hs).light.2.2]

lemma dot_cross (h : Lit k x) (hm : Mixed k) :
    Sym.dotQ (frame x) (optic true x) (optic false x) = crossTerm x := by
  rw [Sym.dotQ, (h.illum (hm false)).vec_eq]
  rfl

lemma quad_mixed (h : Lit k x) (hm : Mixed k) :
    quad (frame x) (moment k x) = 2 * beat false k * beat true k * crossTerm x := by
  rw [← Sym.dotQ_self, moment_pair]
  simp only [(Sym.dotQL ..).map_add, (Sym.dotQL ..).map_smul, (Sym.dotQR ..).map_add,
    (Sym.dotQR ..).map_smul, smul_eq_mul, h.null (hm true), h.null (hm false),
    Sym.dotQ_symm (frame x) (optic false x) (optic true x), h.dot_cross hm]
  ring

lemma quad_ne (h : Lit k x) (hm : Mixed k) :
    quad (frame x) (moment k x) ≠ 0 := by
  rw [h.quad_mixed hm]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
    (h.beat_ne (hm false))) (h.beat_ne (hm true))) (h.cross hm)

lemma probe_mixed (h : Lit k x) (hm : Mixed k) :
    probe k x = (beat true k * crossTerm x)⁻¹ • Sym.vec (frame x) (optic false x) := by
  simp only [probe, pick_mixed _ _ hm, h.crossInv_eq hm, mul_inv,
    (h.illum (hm false)).vec_eq, smul_smul]

lemma probe_dot (h : Lit k x) :
    dot4 (moment k x) (probe k x) = 1 := by
  have D : IsBilinearMap ℝ dot4 := by poly_fam
  rcases h.cases with ⟨s,hs⟩ | hm
  · rw [moment_single hs, (shape k).probe_single hs, D.smul_right, D.smul_left,
      (h.illum hs.1).axis_dot, inv_smul_smul₀ (h.beat_ne hs.1)]
  · rw [h.probe_mixed hm, D.smul_right, moment_pair, ← Sym.dotQ]
    simp only [(Sym.dotQR ..).map_add, (Sym.dotQR ..).map_smul,
      h.null (hm false), mul_zero, zero_add, h.dot_cross hm, smul_eq_mul]
    exact inv_mul_cancel₀ (mul_ne_zero (h.beat_ne (hm true)) (h.cross hm))

lemma gaugeA_single (h : Lit k x) (hs : Single s k) (a : Pot) :
    gaugeA k x a = long4 (optic s x) (contract4 (axis s x) a) := by
  rw [(shape k).gaugeA_eq, moment_single hs, (shape k).probe_single hs,
    Rules.bi.contract4.smul_left, Rules.bi.long4.smul_right, Rules.bi.long4.smul_left,
    inv_smul_smul₀ (h.beat_ne hs.1)]

lemma speed_gauge (h : Lit k x) (hs : Single s k) (e : Frm (V 4)) :
    speed s x (gaugeE k x e) = 0 := by
  rw [(shape k).gaugeE_eq, moment_single hs, Rules.bi.long4.smul_left, map_smul,
    (h.illum hs.1).speed_long, smul_zero]

lemma cmpH_mixed (h : Lit k x) (hm : Mixed k) (z : Tri HP) :
    cmpH k x z = Sym.oblique (frame x) (moment k x) (probe k x) z := by
  simp only [cmpH, pick_mixed _ _ hm, h.pole_eq, h.crossInv_eq hm, Sym.oblique,
    h.quad_mixed hm, mul_inv, smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
    (shape k).gaugeA_eq]
  rfl

lemma cmpH_kin [Wave.KineticAPI] (h : Lit k x) (a : Pot) :
    cmpH k x (kin (frame x) (moment k x) a) = a - gaugeA k x a - tt k x a := by
  rcases h.cases with ⟨s,hs⟩ | hm
  · rw [(shape k).cmpH_single hs, moment_single hs, (Sym.kinQ ..).map_smul, map_smul,
      inv_smul_smul₀ (h.beat_ne hs.1), (h.illum hs.1).clear_kin,
      h.gaugeA_single hs, (shape k).tt_single hs]
  · simp only [h.cmpH_mixed hm, Sym.oblique_kin h.det (h.quad_ne hm) h.probe_dot,
      (shape k).gaugeA_eq, (shape k).tt_mixed hm, Pi.zero_apply, zero_apply, sub_zero]

lemma cok_kin (h : Lit k x) (a : Pot) :
    cok k x (kin (frame x) (moment k x) a) = 0 := by
  rcases h.cases with ⟨s,hs⟩ | hm
  · rw [(shape k).cok_single hs, moment_single hs, (Sym.kinQ ..).map_smul, map_smul,
      (h.illum hs.1).soundOut_kin, smul_zero]
  · simp only [(shape k).cok_mixed hm, Pi.zero_apply, zero_apply]

lemma gaugeA_cmpH (h : Lit k x) (z : Tri HP) :
    gaugeA k x (cmpH k x z) = 0 := by
  rcases h.cases with ⟨s,hs⟩ | hm
  · rw [(shape k).cmpH_single hs, map_smul, h.gaugeA_single hs, (h.illum hs.1).axis_clear,
      (Sym.linear_long LorAlg _).map_zero, smul_zero]
  · rw [(shape k).gaugeA_eq, h.cmpH_mixed hm, Sym.test_oblique _ h.probe_dot,
      (Sym.linear_long LorAlg _).map_zero]

lemma tt_cmpH (h : Lit k x) (z : Tri HP) :
    tt k x (cmpH k x z) = 0 := by
  rcases h.cases with ⟨s,hs⟩ | hm
  · rw [(shape k).cmpH_single hs, map_smul, (shape k).tt_single hs,
      (h.illum hs.1).hear_clear, map_zero, smul_zero]
  · simp only [(shape k).tt_mixed hm, Pi.zero_apply, zero_apply]

lemma tt_idem (h : Lit k x) (a : Pot) :
    tt k x (tt k x a) = tt k x a := by
  rcases h.cases with ⟨s,hs⟩ | hm
  · simp only [(shape k).tt_single hs, (h.illum hs.1).hear_send]
  · simp only [(shape k).tt_mixed hm, Pi.zero_apply, zero_apply]

lemma tt_gaugeA (h : Lit k x) (a : Pot) :
    tt k x (gaugeA k x a) = 0 := by
  rcases h.cases with ⟨s,hs⟩ | hm
  · simp only [(shape k).tt_single hs, h.gaugeA_single hs, (h.illum hs.1).hear_long, map_zero]
  · simp only [(shape k).tt_mixed hm, Pi.zero_apply, zero_apply]

lemma gaugeA_tt (h : Lit k x) (a : Pot) :
    gaugeA k x (tt k x a) = 0 := by
  rcases h.cases with ⟨s,hs⟩ | hm
  · simp only [(shape k).tt_single hs, h.gaugeA_single hs, (h.illum hs.1).axis_send,
      (Sym.linear_long LorAlg _).map_zero]
  · simp only [(shape k).tt_mixed hm, Pi.zero_apply, zero_apply, map_zero]

lemma kin_tt (h : Lit k x) (a : Pot) :
    kin (frame x) (moment k x) (tt k x a) = 0 := by
  rcases h.cases with ⟨s,hs⟩ | hm
  · rw [(shape k).tt_single hs, moment_single hs, (Sym.kinQ ..).map_smul]
    rw [show kin (frame x) (optic s x) (send s x (hear s x a)) = 0 from
      (h.illum hs.1).kin_send _, smul_zero]
  · simp only [(shape k).tt_mixed hm, Pi.zero_apply, zero_apply, (Sym.kinA ..).map_zero]

lemma gaugeA_idem (h : Lit k x) (a : Pot) : gaugeA k x (gaugeA k x a) = gaugeA k x a := by
  simp only [(shape k).gaugeA_eq, Sym.contract_long, h.probe_dot, one_smul]

lemma gaugeU_idem (h : Lit k x) (u : Frm TAlg) : gaugeU k x (gaugeU k x u) = gaugeU k x u := by
  simp only [(shape k).gaugeU_eq, Sym.contract_long, h.probe_dot, one_smul]

lemma gaugeB_idem (h : Lit k x) (z : Two LorAlg) :
    gaugeB k x (gaugeB k x z) = gaugeB k x z := by
  simp only [(shape k).gaugeB_eq, Cartan.on_one, h.probe_dot, one_smul, Cartan.ctr₁_ctr₂,
    (Sym.linear_long LorAlg _).map_zero, sub_zero]

set_option backward.isDefEq.respectTransparency.types false in
lemma gauge_idem (h : Lit k x) (u : Split) :
    gauge k x (gauge k x u) = gauge k x u := by
  simp only [(shape k).gauge_eq, Split.U, Split.b, Split.a, h.gaugeU_idem, h.gaugeB_idem, h.gaugeA_idem]

set_option backward.isDefEq.respectTransparency.types false in
lemma gauge_cmp (h : Lit k x) (y : Res) :
    gauge k x (cmp k x y) = 0 := by
  have L := plin% (wedgeK (E := LorAlg) (moment k x))
  simp only [cmp_eq, (shape k).gauge_eq, Split.U, Split.b, Split.a, h.gaugeA_cmpH,
    (shape k).gaugeU_eq, (shape k).gaugeB_eq, (shape k).cmpF_eq, (shape k).cmpG_eq,
    Cartan.ctr₁_ctr₂, Cartan.ctr₂_ctr₃, L.map_zero, (Sym.linear_long TAlg _).map_zero]
  rfl

lemma kin_gaugeA (k : Charge) (x : V 4) (a : Pot) :
    kin (frame x) (moment k x) (gaugeA k x a) = 0 := by
  rw [(shape k).gaugeA_eq, Wave.kin_long]

set_option backward.isDefEq.respectTransparency.types false in
lemma symbol_gauge (k : Charge) (x : V 4) (u : Split) :
    symbol k x (gauge k x u) = 0 := by
  simp only [(shape k).symbol_eq, (shape k).gauge_eq, Split.I, Split.U, Split.b, Split.a, kin_gaugeA,
    (shape k).gaugeU_eq, (shape k).gaugeB_eq, Cartan.wedge_long, Cartan.wedge_wedge,
    (Sym.linear_long Tcr _).map_zero]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma cmp_symbol [Wave.KineticAPI] (h : Lit k x) (u : Split) :
    cmp k x (symbol k x u) =
      u - gauge k x u - (show Split from (0, 0, 0, tt k x u.a)) := by
  simp only [cmp_eq, (shape k).symbol_eq, Res.E, Res.F, Res.G, Res.H, h.cmpH_kin,
    (shape k).gauge_eq, (shape k).cmpE_eq, (shape k).cmpF_eq, (shape k).cmpG_eq,
    (shape k).gaugeU_eq, (shape k).gaugeB_eq,
    Sym.contract_long, Cartan.on_one, Cartan.on_two, h.probe_dot, one_smul]
  exact Prod.ext
    ((sub_zero _).trans (sub_zero _)).symm
    (Prod.ext (sub_zero _).symm (Prod.ext (sub_zero _).symm rfl))

lemma torsion [EngineAPI] (h : Lit k x) (hs : Single s k)
    {a : Pot} (ha : Polar s x a) (I : Tcr) :
    let F := Fℓ I (kinetic (refSol x).e a)
    let e := legs (cmpF k x F)
    wedgeK (moment k x) e = de F ∧ speed s x e = 0 := by
  intro F e
  have slope := h.illum hs.1
  have src : de F = I.Ω • Sym.torsionSrc (frame x) a := EngineAPI.Fℓ_de ..
  have e_eq : e = ctr₂ (probe k x) (de F) := by
    unfold e
    rw [(shape k).cmpF_eq]
    exact Cartan.map_ctr₂ (IsLinearMap.mk' TAlg.e (by poly_fam)) _ _
  have ha' : kin (frame x) (moment k x) a = 0 := by
    rw [moment_single hs, (Sym.kinQ ..).map_smul,
      show kin (frame x) (optic s x) a = 0 from ha, smul_zero]
  have L := plin% (wedgeK (E := V 4) (moment k x))
  have hw : wedgeK (moment k x) e = de F := by
    rw [e_eq, src, Cartan.bi_ctr₂.smul_right, L.map_smul]
    exact congrArg (I.Ω • ·)
      (Sym.torsion_exact _ _ h.probe_dot (Sym.torsion_closed ha'))
  refine ⟨hw, slope.speed_zero ha ((beat s k)⁻¹ * I.Ω) ?_⟩
  rw [← smul_smul, ← src, ← hw, moment_single hs,
    (plin% (fun p => wedgeK p e)).map_smul, inv_smul_smul₀ (h.beat_ne hs.1)]

theorem rows [EngineAPI] [Wave.KineticAPI] (h : Lit k x) : Rows k x where
  probe_dot := h.probe_dot
  gauge_idem := h.gauge_idem
  gauge_cmp := h.gauge_cmp
  symbol_gauge := symbol_gauge k x
  cmp_symbol := h.cmp_symbol
  gaugeA_idem := h.gaugeA_idem
  gaugeA_tt := h.gaugeA_tt
  tt_gaugeA := h.tt_gaugeA
  tt_idem := h.tt_idem
  kin_gaugeA := kin_gaugeA k x
  kin_tt := h.kin_tt
  cok_kin := h.cok_kin
  cmpH_kin := h.cmpH_kin
  gaugeA_cmpH := h.gaugeA_cmpH
  tt_cmpH := h.tt_cmpH
  gaugeA_single := h.gaugeA_single
  speed_gauge := h.speed_gauge
  torsion := h.torsion

end Lit
end

/-! ## Single-sheet identities on a bright collar -/

section
omit [Setup]
open Filter Topology

/-- Nonvanishing margins needed for the polarization formulas. -/
def margins : Set Sym.Prism :=
  {d | d.m.det ≠ 0 ∧ d.t ≠ 0 ∧ quad d.m d.v ≠ 0 ∧
       Sym.vec d.m d.p 0 ≠ 0 ∧ Sym.pp d.m d.p 0 0 ≠ 0}

lemma open_margins : IsOpen margins := by
  rw [isOpen_iff_mem_nhds]; intro d hd
  obtain ⟨hm,ht,hq,hv,hp⟩ := hd
  have step (f : Sym.Prism → ℝ) (hn : f d ≠ 0) (hc : ContDiffAt ℝ ∞ f d) :
      ∀ᶠ x in 𝓝 d, f x ≠ 0 := hc.continuousAt.eventually_ne hn
  exact ((step (fun x => x.m.det) hm (by poly_fam)).and
    ((step (fun x => x.t) ht (by poly_fam; exact hm)).and
     ((step (fun x => quad x.m x.v) hq (by poly_fam; exact hm)).and
      ((step (fun x => Sym.vec x.m x.p 0) hv (by poly_fam; exact hm)).and
       (step (fun x => Sym.pp x.m x.p 0 0) hp (by poly_fam; exact hm))))))

lemma bright_margin [Wave.KineticAPI] {d : Sym.Prism} (hd : Sym.Bright d) :
    d ∈ margins :=
  ⟨hd.light.det, hd.t_ne, hd.spacelike.ne', hd.light.vec_time_ne, hd.light.pp_time.ne'⟩

lemma pole_blanket {K : Set Mtx} (hk : IsCompact K) (h : ∀ m ∈ K, m.det ≠ 0)
    {m : Mtx} (hm : m ∈ K) :
    blanket K biPole m = biPole m := by
  let U := {g : Mtx | g.det ≠ 0}
  have hu : IsOpen U :=
    isOpen_ne_fun (show ContDiff ℝ ∞ (fun m : Mtx => m.det) by poly_fam).continuous continuous_const
  have hc : ContDiffOn ℝ ∞ biPole U := by
    apply contDiffOn_clm_apply.mpr; intro p
    apply contDiffOn_clm_apply.mpr; intro z
    apply hu.contDiffOn_iff.mpr; intro g hg
    change ContDiffAt ℝ ∞ (fun m => pole m p z) g
    poly_fam; exact hg
  exact (blanket_agree hk hu (fun _ hm => h _ hm)
    (fun _ hm => hc.contDiffAt (hu.mem_nhds hm)) m hm).eq_of_nhds

end

section
open Filter Topology
variable [Load]

lemma lay_eq {s : Bool} {x : V 4} (hk : IsCompact shell) (hm : shell ⊆ margins)
    (hx : prism s x ∈ shell)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Sym.Prism → F} (hf : ContDiffOn ℝ ∞ f margins) :
    lay s f x = f (prism s x) :=
  (blanket_agree hk open_margins hm (fun _ hd =>
    hf.contDiffAt (open_margins.mem_nhds hd)) _ hx).eq_of_nhds

lemma lay_as {s : Bool} {x : V 4} (hk : IsCompact shell) (hm : shell ⊆ margins)
    (hx : prism s x ∈ shell)
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Sym.Prism → E → F} {h : ∀ d, IsLinearMap ℝ (f d)}
    (hf : ∀ y : E, ContDiffOn ℝ ∞ (fun d => f d y) margins)
    (y : E) :
    lay s (fun d => asCL (f d) (h d)) x y = f (prism s x) y := by
  rw [lay_eq hk hm hx (contDiffOn_clm_apply.mpr hf), asCL_apply]

local macro "margin_cd" : tactic =>
  `(tactic|
    (apply open_margins.contDiffOn_iff.mpr
     rintro d ⟨h₁,h₂,h₃,h₄,h₅⟩
     poly_fam <;> first | exact h₁ | exact h₂ | exact h₃ | exact h₄ | exact h₅))

/-- Identify the fields on a collar. -/
lemma illuminated [EngineAPI] [Wave.KineticAPI] [Wave.LiftAPI]
    (hk : IsCompact shell) (hb : ∀ d ∈ shell, Sym.Bright d)
    {s : Bool} {x : V 4} (hx : prism s x ∈ shell)
    (hv : Sym.vec (frame x) (optic s x) = Sym.vec (frame x) (optic s x) 0 • beam s x) :
    Illuminated s x := by
  have hm : shell ⊆ margins := fun d hd => bright_margin (hb d hd)
  have h := hb _ hx
  have send_eq (t) : send s x t = Sym.castTT (prism s x) t := by
    unfold send
    apply lay_as hk hm hx
    intro; margin_cd
  have speed_eq (e) :
      speed s x e = Sym.speed (frame x) (optic s x) (legsMat e) := by
    unfold speed
    apply lay_as hk hm hx
    intro; margin_cd
  have time_eq : time s x = Sym.vec (frame x) (optic s x) 0 := by
    unfold time; apply lay_eq hk hm hx; margin_cd
  have hear_eq (a) : hear s x a = Sym.readTT (prism s x) a := by
    unfold hear; apply lay_as hk hm hx; intro; margin_cd
  have clear_eq (z) : clear s x z = Sym.cmp (prism s x) z := by
    unfold clear; apply lay_as hk hm hx; intro; margin_cd
  have soundOut_eq (z) : soundOut s x z = Sym.cok (prism s x) z := by
    unfold soundOut; apply lay_as hk hm hx; intro; margin_cd
  have readPP_eq (j) : readPP s x j = Sym.readPP (frame x) (optic s x) j := by
    unfold readPP; apply lay_as hk hm hx; intro; margin_cd
  have whole_eq : whole s x = Sym.pp (frame x) (optic s x) := by
    unfold whole; apply lay_eq hk hm hx; margin_cd
  have axis_eq : axis s x = Sym.test₀ (frame x) (optic s x) := by
    unfold axis; apply lay_eq hk hm hx; margin_cd
  have inside_eq : inside s x = Sym.inside (frame x) (optic s x) := by
    unfold inside; apply lay_eq hk hm hx; margin_cd
  have invTime_eq : invTime s x = (time s x)⁻¹ := by
    rw [time_eq]
    unfold invTime; apply lay_eq hk hm hx; margin_cd
  have light : Sym.Light (frame x) (optic s x) := h.light
  have tn : Sym.vec (frame x) (optic s x) 0 ≠ 0 := light.vec_time_ne
  have time_ne : time s x ≠ 0 := time_eq ▸ tn
  have vec_eq : Sym.vec (frame x) (optic s x) = time s x • beam s x := by
    rw [time_eq]; exact hv
  have angle (ζ : V 4) :
      Sym.dotQ (frame x) ζ (optic s x) =
        Sym.vec (frame x) (optic s x) 0 * dot4 ζ (beam s x) := by
    calc _
      _ = dot4 ζ (Sym.vec (frame x) (optic s x) 0 • beam s x) := congrArg _ hv
      _ = _ := (plin% (dot4 ζ)).map_smul _ _
  have zspeed {a : Pot} {e} (ha : Polar s x a) (ρ : ℝ)
      (he : wedgeK (optic s x) e = ρ • Sym.torsionSrc (frame x) a) :
      speed s x e = 0 := by
    rw [speed_eq, Sym.speed, light.sweep_zero (f := legsMat e) ha ρ he, zero_div]
  refine {
    bright := h
    light, vec_eq, time_ne, invTime_eq, send_eq, hear_eq, clear_eq,
    soundOut_eq, speed_eq, whole_eq, readPP_eq, inside_eq, axis_eq, time_eq
    axis_dot := by rw [axis_eq]; exact light.dot_test₀
    kin_send t := by rw [send_eq]; exact h.kin_castTT _
    kin_long _ := Wave.kin_long ..
    axis_send t := by rw [axis_eq, send_eq]; exact h.test_castTT _
    hear_send t := by rw [hear_eq, send_eq]; exact h.read_castTT _
    hear_long z := by rw [hear_eq]; exact h.read_long z
    hear_clear z := by rw [hear_eq, clear_eq]; exact h.read_cmp _
    axis_clear z := by rw [axis_eq, clear_eq]; exact h.test_cmp _
    clear_kin a := by
      rw [clear_eq, axis_eq, send_eq, hear_eq]
      exact h.cmp_kin a
    soundOut_kin a := by rw [soundOut_eq]; exact h.cok_kin _
    soundOut_angle ha ζ := by
      rw [soundOut_eq, hear_eq]
      have ang := angle ζ
      calc _
        _ = (Sym.dotQ (frame x) ζ (optic s x) / Sym.vec (frame x) (optic s x) 0) • _ :=
          h.cok_angle ha ζ
        _ = _ := by rw [ang, mul_div_cancel_left₀ _ tn]
    soundOut_speed ha e := by
      rw [soundOut_eq, speed_eq, hear_eq]
      exact h.cok_speed ha _
    dispersion := ?_
    whole := by
      rw [whole_eq, Sym.pp, inside_eq, vec_eq, Rules.bi.long4.smul_left]
    readPP_whole := by
      rw [readPP_eq, whole_eq, Sym.readPP, div_self light.pp_time.ne']
    JC_whole ha hc := by
      rw [whole_eq, readPP_eq]
      exact light.JC_pp ha hc
    soundOut_whole := ?_
    speed_long z := by
      apply zspeed (a := 0) _ 0
      · rw [zero_smul, Cartan.wedge_long]
      · exact (Sym.kinA ..).map_zero
    speed_zero := zspeed
  }
  · intro a ha ζ hζ
    have hz : Sym.dotQ (frame x) ζ (optic s x) = 0 := by rw [angle, hζ, mul_zero]
    rw [soundOut_eq, clear_eq, invTime_eq, hear_eq, time_eq]
    apply smul_right_injective _ (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) tn)
    dsimp only
    rw [smul_smul, (show ∀ t y : ℝ, t ≠ 0 → 2 * t * -(t⁻¹ * y / 2) = -y by
          intro t y ht; field_simp) _ _ tn]
    exact h.reduced_quad ha hz
  · intro I
    have he : HJ I (whole s x) = -I.Ω • Sym.ppH (frame x) (optic s x) := by
      rw [whole_eq]
      funext i
      change (0, -I.Ω • _) = (-I.Ω • 0, _)
      rw [smul_zero]; rfl
    rw [he, map_smul, soundOut_eq,
      show Sym.cok (prism s x) (Sym.ppH (frame x) (optic s x)) = 0 from h.cok_pp, smul_zero]

end

/-! ## Aligned rows -/

section
variable [Load] {s : Bool} {x : V 4}

lemma whole_slot (h : Illuminated s x) (i : Fin 4) :
    whole s x i = beam s x i • (time s x • inside s x) := by
  rw [h.whole, Pi.smul_apply]
  exact smul_comm ..

lemma mdot_inside (h : Illuminated s x) :
    mdot (inside s x) (inside s x) = 0 := by
  rw [h.inside_eq, ← Sym.dotQ_inside, Sym.dotQ_self, h.light.2.2]

lemma mdot_cross (h : Illuminated s x) (h' : Illuminated (!s) x) :
    mdot (inside (!s) x) (inside s x) = crossTerm x := by
  rw [h'.inside_eq, h.inside_eq, ← Sym.dotQ_inside]
  cases s
  · rw [Sym.dotQ, h.vec_eq]; rfl
  · rw [Sym.dotQ_symm, Sym.dotQ, h'.vec_eq]; rfl

lemma isolate_apply (s : Bool) (x v : V 4) :
    isolate s x v =
      readPP s x (long4 (beam s x) v) +
        viaRay (!s) (rayCut (r * 0.65) (r * 0.75)) x *
          ((invTime s x * crossInv x) * mdot (inside (!s) x) v -
            readPP s x (long4 (beam s x) v)) := by
  simp only [isolate, add_apply, smul_apply, sub_apply,
    ContinuousLinearMap.comp_apply, asCL_apply, smul_eq_mul]

lemma isolate_self (h : Illuminated s x)
    (h' : viaRay (!s) (rayCut (r * 0.65) (r * 0.75)) x ≠ 0 →
      Illuminated (!s) x ∧ crossTerm x ≠ 0 ∧ crossInv x = (crossTerm x)⁻¹)
    (i : Fin 4) :
    isolate s x (whole s x i) = beam s x i := by
  suffices hi : isolate s x (time s x • inside s x) = 1 by
    rw [whole_slot h, map_smul, hi, smul_eq_mul, mul_one]
  rw [isolate_apply, Rules.bi.long4.smul_right, ← h.whole, h.readPP_whole, add_eq_left]
  by_cases ht : viaRay (!s) (rayCut (r * 0.65) (r * 0.75)) x = 0
  · exact mul_eq_zero_of_left ht _
  · obtain ⟨h₂,hn,hc⟩ := h' ht
    have ne := h.time_ne
    apply mul_eq_zero_of_right
    rw [h.invTime_eq, hc, (plin% (mdot (inside (!s) x))).map_smul, mdot_cross h h₂, smul_eq_mul]
    field_simp
    simp

lemma isolate_other (h : Illuminated (!s) x)
    (hc : viaRay (!s) (rayCut (r * 0.65) (r * 0.75)) x = 1) (i : Fin 4) :
    isolate s x (whole (!s) x i) = 0 := by
  have L := plin% (mdot (inside (!s) x))
  rw [isolate_apply, hc, one_mul, whole_slot h, L.map_smul, L.map_smul, mdot_inside h,
    smul_zero, smul_zero, mul_zero, zero_sub, add_neg_cancel]

omit [Setup] [Load] in
def sideDir (k : V 3) : V 2 :=
  if sp k = 0 then tx 1 0 else ‖sp k‖⁻¹ • sp k

omit [Setup] [Load] in
lemma sideDir_norm (k : V 3) : ‖sideDir k‖ = 1 := by
  unfold sideDir
  split
  · simp [norm_tx]
  · rename_i h
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

omit [Setup] [Load] in
lemma k_decomp (k : V 3) :
    k = k 0 • tx 1 0 + ‖sp k‖ • tx 0 (sideDir k) := by
  have hk : ‖sp k‖ • sideDir k = sp k := by
    unfold sideDir
    split
    · rename_i h
      simp [h]
    · rename_i h
      exact smul_inv_smul₀ (norm_ne_zero_iff.mpr h) _
  funext i
  cases i using Fin.cases with
  | zero => simp
  | succ i => simpa [sp] using (congrFun hk i).symm

lemma spatialCov_1 (s : Bool) (x : V 4) : spatialCov s (tx 1 0) x = optic s x := by
  change (1:ℝ) • _ + (0:ℝ) • _ + (0:ℝ) • _ = _
  rw [one_smul, zero_smul, zero_smul, add_zero, add_zero]; rfl

lemma spatialCov_2 (s : Bool) (x : V 4) :
    spatialCov s (tx 0 (tx 1 0)) x = across s 2 x := by
  change (0:ℝ) • _ + (1:ℝ) • _ + (0:ℝ) • _ = _
  rw [one_smul, zero_smul, zero_smul, zero_add, add_zero]; rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma sidePrism_eq (s : Bool) (k : V 3) (x : V 4) :
    sidePrism s k x = (frame x, optic s x, spatialCov s (tx 0 (sideDir k)) x) := by
  unfold sidePrism sideDir
  by_cases h : sp k = 0
  · simp only [ite_eq_left h, spatialCov_2]
  · simp only [ite_eq_right h]

lemma side_span (s : Bool) (k : V 3) (x : V 4) :
    spatialCov s k x =
      k 0 • (sidePrism s k x).p + ‖sp k‖ • (sidePrism s k x).v := by
  have L : IsLinearMap ℝ (fun k => spatialCov s k x) := by
    unfold spatialCov
    poly_fam
  nth_rw 1 [k_decomp k]
  rw [L.map_add, L.map_smul, L.map_smul, spatialCov_1, sidePrism_eq]
  rfl

lemma kin_strike_at [Wave.KineticAPI] (h : Illuminated s x) {k : V 3}
    (hk : IsCompact sideShell)
    (hb : ∀ z ∈ sideShell, Sym.Bright z.1 ∧ z.2 ≠ 0)
    (hx : (sidePrism s k x, spatialCov s k x) ∈ sideShell) :
    kin (frame x) (spatialCov s k x) (strike s k x) =
      fun i => (0, whole s x i) := by
  have op : IsOpen (margins ×ˢ {ζ : V 4 | ζ ≠ 0}) :=
    open_margins.prod (isOpen_ne_fun continuous_id continuous_const)
  have sub : sideShell ⊆ margins ×ˢ {ζ : V 4 | ζ ≠ 0} :=
    fun z hz => ⟨bright_margin (hb z hz).1, (hb z hz).2⟩
  have cd (z : Sym.Prism × V 4) (hz : z ∈ margins ×ˢ {ζ : V 4 | ζ ≠ 0}) :
      ContDiffAt ℝ ∞ (Function.uncurry Sym.strike) z := by
    obtain ⟨⟨hm,_,hq,_,_⟩,hz⟩ := hz
    have hn := (Sym.dot4_pos hz).ne'
    unfold Function.uncurry
    poly_fam <;> first | exact hm | exact hn | exact mul_ne_zero hq hm
  rw [strike, (blanket_agree hk op sub cd _ hx).eq_of_nhds, h.whole_eq]
  exact (hb _ hx).1.strike_kin (hb _ hx).2 _ _ (side_span ..)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Lines
