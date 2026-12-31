module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIAlgebraEuler
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectPastActionAlgebraStabilizer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyGeoCartanAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# Euler–Lagrange identity for the regular action

See ADS `xlocal` §§1–2. The connection equation of the regular action,
upon restricting to the physical fields (canonical moment and
stabilized fields), is exactly the b-coordinate of the wave residual.
The b-equation is exactly the curvature residual. No equations remain
from the other variation slots on these fields.

To see this we use Leibniz on the kinetic plane: p- and b-coordinates
commute with the corresponding covariant derivatives, assuming the
tractor parallel. The potential low-slot obstruction is killed by the
kinetic constraint.

We give the first variation identity both as density = exact + defect
and with the kinetic term already integrated by parts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix PolyFamily RealArith
open CEFE Matrix Filter
open scoped ContDiff Topology
open scoped FastInstances FastInstances.Normed Matrix.Norms.Elementwise
open scoped FastInstances.Elementwise

sb_fix_matrix

namespace Internal
open scoped VRing
open Generator CEFE.FormCalc
attribute [local instance] makePairingAPI

/-! ## Leibniz -/

structure Equivariant (b : Tcr → CEFE.Slot → TAlg) (l : Tcr → LorAlg → TAlg) : Prop where
  bil : IsBilinearMap ℝ b
  low_lin (I) : IsLinearMap ℝ (l I)
  eqn (a I m) :
    TAlg.br a (b I m) = b (a.act I) m + b I (slotAct a m) + l I (lowBit a.e m.2)

def low (I : Tcr) (L : LorAlg) : TAlg :=
  (0, -L.act I.n, 0, I.s • L)

lemma equivariant_couple : Equivariant couple low where
  bil := by poly_fam
  low_lin _ := by poly_fam
  eqn _ _ _ := by vring

lemma equivariant_bCouple :
    Equivariant bCouple (fun I L => low I (-L.dual)) where
  bil := by poly_fam
  low_lin _ := by poly_fam
  eqn _ _ _ := by vring

def triIndex : Tri (Fin 4 × Fin 4 × Fin 4) := tri fun i j k => (i,j,k)

lemma cyc_eq {E : Type} [Add E] (r : Fin 4 → Fin 4 → Fin 4 → E) :
    cyc r = fun i =>
      let t := triIndex i
      r t.1 t.2.1 t.2.2 + r t.2.1 t.2.2 t.1 + r t.2.2 t.1 t.2.1 := by
  funext i
  fin_cases i <;> rfl

lemma cyc_add {E : Type} [AddCommGroup E] (r s : Fin 4 → Fin 4 → Fin 4 → E) (i) :
    cyc r i + cyc s i = cyc (fun a b c => r a b c + s a b c) i := by
  rw [cyc_eq, cyc_eq, cyc_eq]
  dsimp only
  rw [add_add_add_comm, add_add_add_comm (r ..) (r ..)]

lemma cyc_map {E F : Type} [AddCommGroup E] [AddCommGroup F]
    [Module ℝ E] [Module ℝ F] {f : E → F} (hf : IsLinearMap ℝ f)
    (r : Fin 4 → Fin 4 → Fin 4 → E) (i) :
    f (cyc r i) = cyc (fun a b c => f (r a b c)) i := by
  rw [cyc_eq, cyc_eq]
  dsimp only
  rw [hf.map_add, hf.map_add]

lemma Equivariant.bracket {b l} (H : Equivariant b l) (I U m i) :
    w12 TAlg.br U (map₂ (b I) m) i =
      w12 b (tAct U I) m i + b I (w12 slotAct U m i) +
        l I (w12 lowBit (legs U) (map₂ Prod.snd m) i) := by
  have hb := rgt H.bil I
  rw [w12, w12, w12, w12, cyc_map hb, cyc_map (H.low_lin I), cyc_add, cyc_add]
  refine congrArg (cyc · i) (funext fun i => funext fun j => funext fun k => ?_)
  have h : IsLinearMap ℝ (Prod.snd : CEFE.Slot → HP) := by poly_fam
  rw [get_map₂ hb, get_map₂ h]
  exact H.eqn ..

lemma w12_neg_left
    {E F G : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G] {b : E → F → G} (hb : IsBilinearMap ℝ b)
    (x y) : w12 b (-x) y = -w12 b x y := by
  funext i
  rw [w12, Pi.neg_apply, w12]
  have h : IsLinearMap ℝ (fun z : G => -z) := ⟨neg_add, fun c z => (smul_neg c z).symm⟩
  rw [cyc_map h]
  exact congrArg (cyc · i) (funext fun _ => funext fun _ => funext fun _ =>
    (lft hb _).map_neg _)

lemma Equivariant.leibniz [GeoExterior]
    {b l} (H : Equivariant b l)
    {p : ESU} {I : ESU → Tcr} {m : ESU → Two CEFE.Slot}
    (hI : CmAt ESU 1 I p) (hm : CmAt ESU 1 m p)
    (U : Frm TAlg) (c)
    (h : map₂ Prod.snd (m p) = kinetic (legs U) c)
    (hp : par (I p) U (Ed I p) = 0) :
    Ed₂ (fun x => map₂ (b (I x)) (m x)) p + w12 TAlg.br U (map₂ (b (I p)) (m p)) =
      fun i => b (I p) ((Ed₂ m p + w12 slotAct U (m p)) i) := by
  have hz : w12 lowBit (legs U) (map₂ Prod.snd (m p)) = 0 := by rw [h, lowBit_kinetic]
  have hp' : Ed I p = -tAct U (I p) := eq_neg_of_add_eq_zero_left hp
  rw [Ed₂_bilinear H.bil hI hm]
  funext i
  simp only [Pi.add_apply]
  rw [H.bracket, hz, Pi.zero_apply, (H.low_lin _).map_zero, add_zero,
    hp', w12_neg_left H.bil, Pi.neg_apply,
    H.bil.add_right, add_add_add_comm, neg_add_cancel, zero_add]

/-! ## Split wave residual -/

section
variable [GeoExterior] {p : ESU} {x : ESU → Split}

lemma Ed₂_ell (hx : CmAt ESU 1 x p) :
    Ed₂ (fun y => (x y).ell) p = (x p).dEll (splitDeriv x p) := by
  have hu : CmAt ESU 1 (fun y => (x y).U) p := hx.snd.fst
  have ha : CmAt ESU 1 (fun y => (x y).a) p := hx.snd.snd.snd
  have he : CmAt ESU 1 (fun y => (x y).e) p :=
    hx.postcomp (p := Split.e) (by poly_fam)
  have h : Ed₁ (fun y => (x y).e) p = de (splitDeriv x p).dU :=
    Ed₁_linear (plin% TAlg.e) hu
  unfold Split.ell kinetic
  rw [Ed₂_w11 packAct_bil ha he, h]
  rfl

omit [GeoExterior] in
lemma cm_m (hx : CmAt ESU 1 x p) : CmAt ESU 1 (fun y => (x y).m) p :=
  hx.postcomp (p := Split.m) (by poly_fam)

lemma Ed₂_m (hx : CmAt ESU 1 x p) (i) :
    Ed₂ (fun y => (x y).m) p i =
      ((splitDeriv x p).db i, (x p).dEll (splitDeriv x p) i) := by
  rw [← Ed₂_ell hx]
  have hp := cm_m hx
  have h : IsLinearMap ℝ (Prod.fst : CEFE.Slot → LorAlg) := by poly_fam
  have k : IsLinearMap ℝ (Prod.snd : CEFE.Slot → HP) := by poly_fam
  have HF := Ed₂_linear h hp
  have HS := Ed₂_linear k hp
  rw [show (fun y => map₂ Prod.fst (x y).m) = (fun y => (x y).b) from rfl] at HF
  rw [show (fun y => map₂ Prod.snd (x y).m) = (fun y => (x y).ell) from rfl] at HS
  erw [HS, splitDeriv, SplitD.db]
  dsimp only
  rw [HF]

lemma wave_residual (hx : CmAt ESU 1 x p) (Y i) :
    let r := (x p).resDiv (splitDeriv x p) Y
    (r.G i, r.H i) = (Ed₂ (fun y => (x y).m) p + w12 slotAct (x p).U (x p).m) i +
        feed (x p).I ((Y + (x p).J) i) := by
  dsimp only
  rw [Pi.add_apply, Ed₂_m hx, add_assoc]
  rfl

lemma defectB_eq (hx : CmAt ESU 1 x p)
    (hp : par (x p).I (x p).U (splitDeriv x p).dI = 0) (Y) :
    AtI.defectB (x p).I ((x p).resDiv (splitDeriv x p) Y) =
      Ed₂ (fun y => conjugateB (x y)) p + w12 TAlg.br (x p).U (conjugateB (x p)) +
        fun i => bCouple (x p).I (feed (x p).I ((Y + (x p).J) i)) := by
  have hI : CmAt ESU 1 (fun y => (x y).I) p := hx.fst
  change _ =
    Ed₂ (fun y => map₂ (bCouple (x y).I) (x y).m) p +
      w12 TAlg.br (x p).U (map₂ (bCouple (x p).I) (x p).m) + _
  rw [equivariant_bCouple.leibniz hI (cm_m hx) _ (x p).a rfl hp]
  funext i
  rw [AtI.defectB, wave_residual hx, (bCouple_lin _).map_add]
  rfl

lemma Ed₂_conjugateB (hx : CmAt ESU 1 x p)
    (hp : par (x p).I (x p).U (splitDeriv x p).dI = 0) :
    Ed₂ (fun y => conjugateB (x y)) p + w12 TAlg.br (x p).U (conjugateB (x p)) =
      AtI.defectB (x p).I ((x p).resDiv (splitDeriv x p) (-(x p).J)) := by
  rw [defectB_eq hx hp, neg_add_cancel]
  have h : IsLinearMap ℝ (feed (x p).I) := by
    unfold feed
    poly_fam
  simp only [Pi.zero_apply, h.map_zero, (bCouple_lin (x p).I).map_zero]
  exact (add_zero _).symm

end

end Internal
open Internal

theorem makePlaneAPI [GeoExterior] : PlaneAPI where
  pair := plane_pair
  Ed₂_pCoord := equivariant_couple.leibniz
  Ed₂_bCoord := equivariant_bCouple.leibniz
  Ed₂_conjugateB := Ed₂_conjugateB

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Action.makePlaneAPI

namespace Internal
open Generator CEFE.FormCalc
attribute [local instance] makePairingAPI

/-! ## The kinetic term -/

lemma br_bil : IsBilinearMap ℝ TAlg.br := by poly_fam

lemma pair22_br (x y z) :
    pair22 (w11 TAlg.br x y) z =
      w13 algPair y (w12 TAlg.br x z) := by
  rw [w11_br_comm]
  exact w22_assoc (g := TAlg.br) PairingAPI.algPair_bil PairingAPI.algPair_bil br_bil algPair_br ..

lemma Ed₃_moment [GeoExterior] {p : ESU} {a : ESU → Frm TAlg} {b : ESU → Two TAlg}
    (ha : CmAt ESU 1 a p) (hb : CmAt ESU 1 b p) :
    Ed₃ (fun x => moment (a x) (b x)) p =
      pair22 (connDiff a p) (b p) - w13 algPair (a p) (connDiff₂ b p) := by
  unfold moment
  rw [Ed₃_w12 PairingAPI.algPair_bil ha hb,
    connDiff, connDiff₂, PairingAPI.pair22_bil.add_left, PairingAPI.pair13_bil.add_right,
    pair22_br, add_sub_add_right_eq_sub]
  rfl

/-! ## The pointwise Euler defect -/

lemma w11_br_bil : IsBilinearMap ℝ (w11 TAlg.br) := by poly_fam
lemma w12_br_bil : IsBilinearMap ℝ (w12 TAlg.br) := by poly_fam

lemma tSquare_add (A B : Frm TAlg) :
    tSquare (A + B) = tSquare A + w11 TAlg.br A B + tSquare B := by
  rw [tSquare_eq, tSquare_eq, tSquare_eq, w11_br_bil.add_left, w11_br_bil.add_right,
    w11_br_bil.add_right, w11_br_comm B A, ← add_assoc, add_assoc (w11 _ A A),
    ← two_smul ℝ, smul_add, smul_add, inv_smul_smul₀ (by norm_num)]

section
variable {p : ESU} {f : ESU → Phase}

lemma cm_a (hf : CmAt ESU 1 f p) : CmAt ESU 1 (fun x => (f x).a) p := hf.fst
lemma cm_b (hf : CmAt ESU 1 f p) : CmAt ESU 1 (fun x => (f x).b) p := hf.snd.fst

variable [GeoExterior]

lemma cm_toSplit (hf : CmAt ESU 1 f p) : CmAt ESU 1 (toSplit f) p := by
  have hi := (cm_I₀ p).of_le (show 1 ≤ ∞ by simp)
  exact hi.prodMk (((cmAt_const.add (cm_a hf))).prodMk
    (hf.snd.snd.snd.prodMk hf.snd.snd.fst))

lemma par_toSplit (h : (f p).Good p) :
    par (toSplit f p).I (toSplit f p).U (splitDeriv (toSplit f) p).dI = 0 := by
  have he : tAct (f p).a (ESU.I₀ p) = 0 := funext h.fixes
  change Ed ESU.I₀ p + tAct (ESU.A₀ + (f p).a) (ESU.I₀ p) = 0
  rw [(plin% (fun A => tAct A (ESU.I₀ p))).map_add, he, add_zero]
  exact par_I₀ p

lemma residual_F (hf : CmAt ESU 1 f p) :
    (residual f p).F =
      connDiff (fun x => (f x).a) p + tSquare (f p).a + coupling p (f p).solder (f p) := by
  let A : ESU → Frm TAlg := fun _ => ESU.A₀
  have hA : CmAt ESU 1 A p := cmAt_const
  have tu : (fun y => (toSplit f y).U) = A + (fun y => (f y).a) := rfl
  have cu : map₂ (couple (toSplit f p).I) (toSplit f p).m =
      coupling p (f p).solder (f p) := by
    unfold coupling pCoord
    rfl
  unfold residual Res.F connDiff
  dsimp only [Split.resDiv, Split.fLow, splitDeriv, SplitD.dU]
  rw [cu, tu, show (toSplit f p).U = ESU.A₀ + (f p).a from rfl,
    Ed₁_add hA (cm_a hf), tSquare_add, ← add_assoc, ← add_assoc, ← add_assoc,
    add_right_comm (Ed₁ A p) _ (tSquare ESU.A₀), flat_A₀ p, zero_add]

lemma defectB_residual (hf : CmAt ESU 1 f p)
    (h : ∀ᶠ x in 𝓝 p, (f x).Good x) :
    defectB p (residual f p) =
      connDiff₂ (fun x => (f x).b) p + w12 TAlg.br (f p).a (f p).b +
        fun i => bCouple (ESU.I₀ p) (feed (ESU.I₀ p) ((toSplit f p).J i)) := by
  have e : (fun x => conjugateB (toSplit f x)) =ᶠ[𝓝 p] (fun x => (f x).b) :=
    h.mono fun _ hx => hx.dual.symm
  have hb : conjugateB (toSplit f p) = (f p).b := e.self_of_nhds
  have hu : (toSplit f p).U = ESU.A₀ + (f p).a := rfl
  have hi : (toSplit f p).I = ESU.I₀ p := rfl
  have ht := defectB_eq (cm_toSplit hf) (par_toSplit h.self_of_nhds) 0
  rw [zero_add, Ed₂_congr e, hb, hu, hi, w12_br_bil.add_left, ← add_assoc] at ht
  unfold connDiff₂ defectB residual
  exact ht

omit [GeoExterior] in
lemma w13_feed {a} (ha : FixOne p a) (J) :
    w13 algPair a (fun i => bCouple (ESU.I₀ p) (feed (ESU.I₀ p) (J i))) =
      w13 mdot (legPart a).col J := by
  unfold w13
  exact congrArg sum4 (funext fun i => pair_feed p (ha i) _)

omit [GeoExterior] in
lemma current_eq_J (h : (f p).Good p) (d) :
    current p (f p).solder d (f p) (f p) / 2 = w13 mdot d.col (toSplit f p).J := by
  rw [current_self (good_canonical h)]
  rfl

omit [GeoExterior] in
lemma defect_eq (p r v) :
    defect p r v = pair22 v.b r.F + w13 algPair v.a (defectB p r) := rfl

lemma first_euler (hf : CmAt ESU 1 f p)
    (h : ∀ᶠ x in 𝓝 p, (f x).Good x)
    {v} (hv : Admissible p v) (η) :
    first p (f p) (connDiff (fun x => (f x).a) p) v η =
      pair22 η (f p).b - w13 algPair v.a (connDiff₂ (fun x => (f x).b) p) +
        defect p (residual f p) v := by
  have h₀ := h.self_of_nhds
  rw [defect_eq, residual_F hf, defectB_residual hf h,
    PairingAPI.pair13_bil.add_right, PairingAPI.pair13_bil.add_right,
    w13_feed (fixOne hv), ← pair22_br,
    PairingAPI.pair22_bil.add_right,
    first, quadratic_of_canonical p (good_canonical h₀), current_eq_J h₀,
    pair22_comm (f p).b, PairingAPI.pair22_bil.add_left]
  rarith

end

lemma connDiff_add [GeoExterior] {p : ESU} {a b : ESU → Frm TAlg}
    (ha : CmAt ESU 1 a p) (hb : CmAt ESU 1 b p) :
    connDiff (a + b) p = connDiff a p + connDiff b p := by
  unfold connDiff
  rw [Ed₁_add ha hb, Pi.add_apply, w11_br_bil.add_right, add_add_add_comm]

lemma connDiff₂_add [GeoExterior] {p : ESU} {a b : ESU → Two TAlg}
    (ha : CmAt ESU 1 a p) (hb : CmAt ESU 1 b p) :
    connDiff₂ (a + b) p = connDiff₂ a p + connDiff₂ b p := by
  unfold connDiff₂
  rw [Ed₂_add ha hb, Pi.add_apply, w12_br_bil.add_right, add_add_add_comm]

lemma increment_euler [GeoExterior] {p : ESU} {P u : ESU → Phase} {v : Phase}
    (hP : CmAt ESU 1 P p) (hu : CmAt ESU 1 u p)
    (h₀ : ∀ᶠ x in 𝓝 p, (P x).Good x)
    (h : ∀ᶠ x in 𝓝 p, (P x + u x).Good x)
    (hc : (P p).c = 0) (hv : Admissible p v) (η) :
    increment p (P p) (u p) (connDiff (fun x => (u x).a) p) v η =
      pair22 η (u p).b - w13 algPair v.a (connDiff₂ (fun x => (u x).b) p) +
        defect p (residual (P + u) p - residual P p) v := by
  have ta : (fun x => ((P + u) x).a) = (fun x => (P x).a) + (fun x => (u x).a) := rfl
  have tb : (fun x => ((P + u) x).b) = (fun x => (P x).b) + (fun x => (u x).b) := rfl
  have h₁ := first_euler (f := P + u) (hP.add hu) h hv η
  rw [ta, tb, connDiff_add (cm_a hP) (cm_a hu), connDiff₂_add (cm_b hP) (cm_b hu),
    congrFun tb p, Pi.add_apply, Pi.add_apply,
    first_increment h₀.self_of_nhds hc, first_euler hP h₀ hv,
    PairingAPI.pair22_bil.add_right, PairingAPI.pair13_bil.add_right] at h₁
  rw [(lft (PairingAPI.defect_bil p) v).map_sub]
  rarith [h₁]

end Internal

theorem makeEulerLagrangeAPI [GeoExterior] : EulerLagrangeAPI where
  Ed₃_moment := Ed₃_moment
  increment hP hu h₀ h hc hv := by
    rw [increment_euler hP hu h₀ h hc hv, pair22_zero_left]
    rarith

theorem makeVariationAPI [GeoExterior] : VariationAPI where
  density_deriv := density_deriv
  density_increment := density_increment
  first_increment := first_increment
  first_good hf hv h hvp := by rw [first_euler hf h hvp, Ed₃_moment hv (cm_b hf)]
  increment_good hP hu hv h₀ h hc hvp := by
    rw [increment_euler hP hu h₀ h hc hvp, Ed₃_moment hv (cm_b hu)]

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Action.makeEulerLagrangeAPI
  SmoothBranching.ADS.Action.makeVariationAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action
