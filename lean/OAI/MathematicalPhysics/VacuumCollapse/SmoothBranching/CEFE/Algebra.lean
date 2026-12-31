module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.DivAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.MaxwellAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.FormPull
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
Proofs of `DivAPI` and `MaxwellAPI`: compatibility of the exterior
systems (transformation, current, Bianchi), and Maxwell reduction
at the symbol level.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE

open scoped PolyFamily VRing

set_option autoImplicit false

/-!
# Transformation of residuals under splitting

Proofs of `toDiv_res`, `unsplit_raw`, `d_ell` from `DivAPI`. See
[CV], "A potential for the rescaled curvature", and [ADS],
"A divergence formulation...". Here we prove directly by
the Leibniz rule and pointwise algebra.
-/

noncomputable section
open Filter
open scoped FastInstances FastInstances.Normed ContDiff Topology
open FormCalc
namespace Bianchi

/-! ## Some bookkeeping -/

@[expose] public section

section
variable {A B : Type}

def fst3 := row4 (α := Fin 4) 1 0 0 0
def snd3 := row4 (α := Fin 4) 2 3 1 2
def thd3 := row4 (α := Fin 4) 3 2 3 1

lemma tri_apply (f : Fin 4 → Fin 4 → Fin 4 → A) (i) :
    tri f i = f (fst3 i) (snd3 i) (thd3 i) := by fin_cases i <;> rfl

variable [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]

lemma get_add (x y : Two A) (i j) :
    (x + y).get i j = x.get i j + y.get i j :=
  (plin% (fun z : Two A => Two.get z i j)).map_add x y

lemma get_sub (x y : Two A) (i j) :
    (x - y).get i j = x.get i j - y.get i j :=
  (plin% (fun z : Two A => Two.get z i j)).map_sub x y

lemma get_smul (c : ℝ) (x : Two A) (i j) :
    (c • x).get i j = c • x.get i j :=
  (plin% (fun z : Two A => Two.get z i j)).map_smul c x

omit [Module ℝ A] [Module ℝ B] in
lemma get_pair (x : Two A) (y : Two B) (i j) :
    (pair₂ x y).get i j = (x.get i j, y.get i j) := by
  fin_cases i <;> fin_cases j <;> rfl

end

lemma flip_t (x y : TAlg) : x.br y = -y.br x := by vring

lemma flip_l (x y : LorAlg) : x.br y = -y.br x := by vring

lemma get_tSq (u : Frm TAlg) (i j) : (tSquare u).get i j = (u i).br (u j) :=
  get_two (fun _ _ => flip_t ..) ..

lemma get_lSq (a : Frm LorAlg) (i j) : (lSquare a).get i j = (a i).br (a j) :=
  get_two (fun _ _ => flip_l ..) ..

lemma get_couple (I : Tcr) (m : Two Slot) (i j) :
    (map₂ (couple I) m).get i j = couple I (m.get i j) :=
  get_map (plin% (couple I)) ..

lemma get_insert (I : Tcr) (r : Two LorAlg) (i j) :
    (map₂ (insertJ I) r).get i j = insertJ I (r.get i j) :=
  get_map (plin% (insertJ I)) ..

lemma get_de (r : Two TAlg) (i j) : (de r).get i j = (r.get i j).e :=
  get_map (plin% TAlg.e) ..

end

/-! ## Changing splitting -/

section
variable (u : Split) (d : SplitD) (Y : Current)

/-- Derivative of the recovered connection -/
def dA :=
  d.dU + (w11 insertJ d.dI u.a + map₂ (insertJ u.I) d.da)

/-- Derivative of the recovered rescaled curvature -/
def dr :=
  let weight (I : Tcr) (b : LorAlg) := I.Ω • b
  (w21 TAlg.op d.dU u.a - w12 TAlg.op u.U d.da) +
    (w12 weight d.dI (lSquare u.a) -
      fun i => weight u.I (w12 LorAlg.br u.a d.da i)) + d.db

lemma E :
    par u.I u.A d.dI = par u.I u.U d.dI := by
  funext; vring

lemma F :
    resF u.I u.A (u.r d.da) (dA u d) =
      d.dU + u.fLow + w11 insertJ (par u.I u.U d.dI) u.a := by
  -- Check on a single pair.
  refine Two.ext fun i j => ?_
  simp only [resF, curv, dA, Split.r, Split.rLow, rShift, Split.fLow, Split.m, Split.ell,
    kinetic, get_sub, get_add, get_tSq, get_insert, get_couple, get_pair, get_smul, get_lSq,
    get_w11]
  generalize Two.get u.b = b, Two.get d.da = a, Two.get d.dU = dU
  vring

-- For each three-form identity below we verify on one generic
-- triple of indices. We leave this finite check to Horner normalization;
-- these are the larger algebraic checks in the transformation proof.

lemma G :
    resG u.I u.A (u.r d.da) (dr u d) Y =
      d.db + u.gLow Y +
      w21 TAlg.op (d.dU + u.fLow) u.a +
      w12 (fun I b => I.Ω • b) (par u.I u.U d.dI) (lSquare u.a) := by
  funext i
  simp only [resG, opWedge, Split.r, Split.rLow, rShift, dr,
    Split.gLow, Split.wLow, wLow, Split.J, waveCurrent,
    Split.fLow, Split.m, Split.ell, kinetic,
    w12, w21, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    cyc, tri_apply, get_add, get_smul, get_w11, get_couple, get_tSq, get_lSq, get_pair]
  -- Abstract the pair indices and form lookups for faster normalization.
  generalize fst3 i = j, snd3 i = k, thd3 i = l
  generalize Two.get u.b = b, Two.get d.da = a, Two.get d.dU = dU
  vring

public lemma H :
    u.resH d.da Y - w12 packAct u.a (de (d.dU + u.fLow)) =
      u.dEll d + u.hLowDiv Y := by
  funext i
  simp only [Split.resH, resH, Split.r, Split.rLow, rShift, Split.dEll, hWedge,
    Split.hLowDiv, Split.wLow, wLow, Split.J, waveCurrent,
    Split.fLow, Split.m, Split.ell, kinetic, w12,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, cyc, tri_apply, get_de, get_add,
    get_smul, get_w11, get_couple, get_tSq, get_lSq, get_pair]
  -- Abstract the pair indices and form lookups for faster normalization.
  generalize fst3 i = j, snd3 i = k, thd3 i = l
  generalize Two.get u.b = b, Two.get d.da = a, Two.get d.dU = dU
  vring

public lemma toDiv_res :
    toDiv u.a (u.res d Y) = u.resDiv d Y := by
  change ((_, _, _, u.resH d.da Y - w12 packAct u.a (de (d.dU + u.fLow))) : Res) = _
  rw [H]
  rfl

lemma transformed :
    unsplit (u.raw d.da) d.dI (dA u d) (dr u d) Y =
      toUnsplit u.a (u.res d Y) := by
  refine Prod.ext (E ..) (Prod.ext (F ..) (Prod.ext (G ..) ?_))
  exact congrArg (fun e => resH u.I.Ω e (u.r d.da) Y) u.legs_A
end

/-! ## Exterior derivatives -/

variable {u : V 4 → Split} {z : V 4}

section
variable (hu : DifferentiableAt ℝ u z)
include hu

public lemma hasI : HasD alt₀ (fun y => (u y).I) z (splitD u z).dI :=
  HasD.linear hu alt₀ (plin% Split.I)

public lemma hasU : HasD alt₁ (fun y => (u y).U) z (splitD u z).dU :=
  HasD.linear hu alt₁ (plin% Split.U)

public lemma hasB : HasD alt₂ (fun y => (u y).b) z (splitD u z).db :=
  HasD.linear hu alt₂ (plin% Split.b)

public lemma hasPotential : HasD alt₁ (fun y => (u y).a) z (splitD u z).da :=
  HasD.linear hu alt₁ (plin% Split.a)

public lemma hasEll : HasD alt₂ (fun y => (u y).ell) z ((u z).dEll (splitD u z)) :=
  (hasPotential hu).wedge11 ((hasU hu).map1 (plin% TAlg.e))
    (show IsBilinearMap ℝ packAct from by poly_fam)

lemma hasA : HasD alt₁ (fun y => (u y).A) z (dA (u z) (splitD u z)) :=
  (hasU hu).add <| (hasI hu).wedge01 (hasPotential hu)
    (show IsBilinearMap ℝ insertJ from by poly_fam)
end

lemma hasR
    (hu : ContDiffAt ℝ 1 u z) (ha : ContDiffAt ℝ 2 (fun y => (u y).a) z) :
    HasD alt₂ (fun y => (raw u y).r) z (dr (u z) (splitD u z)) := by
  have h := hu.differentiableAt one_ne_zero
  have q := hasPotential h
  let w (I : Tcr) (b : LorAlg) := I.Ω • b
  have bw : IsBilinearMap ℝ w := by unfold w; poly_fam
  have D : HasD alt₂ (fun y => (splitD u y).da) z 0 := by
    refine (HasD.dd1 ha).congr ?_
    filter_upwards [hu.eventually (by decide)] with y hy
    exact (hasPotential (hy.differentiableAt one_ne_zero)).val
  have op := (hasU h).wedge11 q (show IsBilinearMap ℝ TAlg.op from by poly_fam)
  have sq := (hasI h).wedge02 (q.square (b := LorAlg.br) (by poly_fam) flip_l) bw
  apply (D.add ((op.add sq).add (hasB h))).val_eq
  rw [zero_add]
  have e (I) (g : Tri LorAlg) : (fun i => w I ((-g) i)) = -(fun i => w I (g i)) :=
    funext fun _ => (rgt bw I).map_neg _
  rw [e]
  rw [← sub_eq_add_neg]
  rfl

public lemma unsplit_raw
    (hu : ContDiffAt ℝ 1 u z)
    (ha : ContDiffAt ℝ 2 (fun y => (u y).a) z) (Y : Current) :
    unsplitAt (raw u) z Y = toUnsplit (u z).a (resAt u z Y) := by
  have h := hu.differentiableAt one_ne_zero
  change unsplit _ (alt₀ (parts (fun y => (u y).I) z))
    (alt₁ (parts (fun y => (u y).A) z))
    (alt₂ (parts (fun y => (raw u y).r) z)) Y = _
  rw [(hasI h).val, (hasA h).val, (hasR hu ha).val]
  exact transformed ..

end Bianchi

end

/-!
# Current identity

Proof of `DivAPI.d_current` ([ADS], "A divergence formulation...",
current identity; here including sources). For the calculation we
write
```
P(b,v) = (bv,(Sb)v),     -- packAct
B(b,x,y) = (Sb)x − by    -- pairCurrent
ℓ = (ℓ₁,ℓ₂) = P(a,e)
J = ½ B(a,ℓ).
```

First prove a quadratic and a cubic identity, in particular
`B(aa,ℓ) = a J`. Then apply Leibniz:
```
δJ = ½ (B(δa,ℓ) − B(a,∇ℓ))
```
(δ has a −λ term, ∇ does not). Substitute for δa and ∇ℓ and
use the two identities.
-/

noncomputable section
open scoped FastInstances FastInstances.Normed
open FormCalc
namespace Bianchi

local notation "P" => packAct
local notation "B" => pairCurrent

section
variable (e : Frm (V 4)) (a : Frm LorAlg)

/-- P(aa,e)=P(a,ℓ₁)−(0,J) -/
public lemma quadratic :
    hWedge e (lSquare a) =
      w12 P a (map₂ Prod.fst (kinetic e a)) - hTarget 1 (waveCurrent e a) := by
  funext i
  simp only [hWedge, Pi.sub_apply, w12, hTarget, waveCurrent, Pi.smul_apply, kinetic,
    cyc, tri_apply, get_lSq, get_map (plin% (Prod.fst : HP → V 4)), get_w11]
  generalize fst3 i = j, snd3 i = k, thd3 i = l
  vring

public lemma wedge_swap (r : Two LorAlg) :
    hWedge e r = w12 (fun v x => P x v) e r := by
  unfold hWedge w12 cyc packAct
  apply tri_congr; intros; abel

/-- B(b,P(a,v)) is skew in a,b, here with forms attached. -/
lemma skew_form (b : Two LorAlg) :
    w13 B a (hWedge e b) + w22 B b (kinetic e a) = 0 := by
  rw [wedge_swap, faces112 _ _ (by poly_fam) (by poly_fam)]
  rw [faces22, faces_swap (fun i => B (face b i) (face (kinetic e a) i.opp)), faces_add]
  have z : faces (fun _ => (0 : V 4)) = 0 := by simp [faces, sum3]
  rw [← z]
  apply faces_congr
  intro i
  rw [show i.opp.opp = i by cases i <;> rfl, kinetic, w11, face_two]
  generalize face b i.opp = x
  vring

lemma target_pair (Ω : ℝ) (Y : Current) :
    w13 B a (hTarget Ω Y) = -(Ω • w13 LorAlg.act a Y) := by vring

/-- Cubic identity. -/
lemma cubic :
    w22 B (lSquare a) (kinetic e a) = w13 LorAlg.act a (waveCurrent e a) := by
  have h (m : Two HP) :
      w13 B a (w12 P a (map₂ Prod.fst m)) =
        let v := w22 B (lSquare a) m - w13 LorAlg.act a (w12 B a m)
        v + v := by
    dsimp only
    rw [faces112 _ _ (by poly_fam) (by poly_fam), faces22,
      faces112 _ _ (by poly_fam) (by poly_fam), faces_sub, faces_add]
    apply faces_congr; intro i
    rw [face_map, lSquare, face_two]
    generalize face m i.opp = x
    vring
  -- Skew with b=aa now gives 3 B(aa,ℓ) = 3 a J.
  have q := skew_form e a (lSquare a)
  rw [quadratic, (plin% (w13 B a)).map_sub, target_pair, h, waveCurrent,
    (plin% (w13 LorAlg.act a)).map_smul] at q
  rw [waveCurrent, (plin% (w13 LorAlg.act a)).map_smul]
  revert q
  generalize w22 B (lSquare a) (kinetic e a) = x, w13 LorAlg.act a (w12 B a (kinetic e a)) = y
  intro q
  show x = (2:ℝ)⁻¹ • y
  vring_mod [q]

end

/-! ## Covariant Leibniz rule -/

@[expose] public def onCurrent (p : TAlg) (v : V 4) : V 4 :=
  p.γ.act v - p.lam • v

def onEll (p : TAlg) (x : HP) : HP :=
  (p.γ.act x.1, p.γ.act x.2)

lemma equiv (U : Frm TAlg) (a : Frm LorAlg) (m : Two HP) :
    w13 onCurrent U (w12 B a m) =
      w22 B (w11 TAlg.op U a) m - w13 B a (w12 onEll U m) := by
  rw [faces112 _ _ (by poly_fam) (by poly_fam), faces22,
    faces112 _ _ (by poly_fam) (by poly_fam), faces_sub]
  apply faces_congr; intro i
  rw [w11, face_two]
  generalize face m i.opp = x, i.fst = j, i.snd = k
  vring

def rhs (u : Split) (d : SplitD) :=
  (2:ℝ)⁻¹ • (w22 B (d.da + w11 TAlg.op u.U u.a) u.ell -
    w13 B u.a (u.dEll d + w12 onEll u.U u.ell))

lemma current_derivative {u : V 4 → Split} {z : V 4}
    (hu : DifferentiableAt ℝ u z) :
    consError (u z).I (u z).U (u z).J 0 (d₃ (parts (fun y => (u y).J) z)) =
      rhs (u z) (splitD u z) := by
  let D := (((hasPotential hu).wedge12 (hasEll hu) (b := B) (by poly_fam)).smul (2:ℝ)⁻¹).val
  change d₃ (parts (fun y => (u y).J) z) = _ at D
  rw [D]
  generalize u z = x, splitD u z = d
  rw [consError, zero_smul, add_zero]
  change _ + w13 onCurrent x.U ((2:ℝ)⁻¹ • w12 B x.a x.ell) = _
  have L := (plin% (fun b => w22 B b x.ell)).map_add d.da (w11 TAlg.op x.U x.a)
  rw [(plin% (w13 onCurrent x.U)).map_smul, equiv, rhs, L,
    (plin% (w13 B x.a)).map_add, ← smul_add]
  congr 1
  abel

section
variable (u : Split) (d : SplitD) (Y : Current)

lemma delta_a :
    d.da + w11 TAlg.op u.U u.a = u.r d.da - u.b - u.I.Ω • lSquare u.a := by
  unfold Split.r Split.rLow rShift; abel

lemma nabla_ell :
    u.dEll d + w12 onEll u.U u.ell =
      (u.resDiv d Y).H - hWedge u.e u.b + hTarget u.I.Ω Y + hTarget u.I.Ω u.J := by
  rw [wedge_swap]
  change _ = u.dEll d + u.hLowDiv Y - _ + _ + _
  unfold Split.hLowDiv Split.wLow Split.m wLow
  generalize u.dEll d = x, u.J = j, u.ell = m
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, w12, cyc, tri_apply, get_pair]
  generalize Two.get m = f, Two.get u.b = g
  vring

lemma r_ell :
    w22 B (u.r d.da) u.ell =
      -w13 B u.a ((u.resDiv d Y).H + w12 P u.a (de (u.resDiv d Y).F)
        + hTarget u.I.Ω Y) := by
  rw [← toDiv_res]
  change _ = -w13 B u.a (u.resH d.da Y - _ + w12 P u.a (de (u.res d Y).F) + _)
  rw [sub_add_cancel, Split.resH, resH, sub_add_cancel, eq_neg_iff_add_eq_zero, add_comm]
  exact skew_form ..

lemma current_algebra :
    rhs u d + w22 B u.b u.ell =
      currentLeak u.a (u.resDiv d Y) + u.I.Ω • w13 LorAlg.act u.a Y := by
  have sq : w22 B (lSquare u.a) u.ell = w13 LorAlg.act u.a u.J := cubic ..
  have b : w13 B u.a (hWedge u.e u.b) = -w22 B u.b u.ell :=
    eq_neg_iff_add_eq_zero.mpr (skew_form ..)
  have L := plin% (w13 B u.a)
  have L' := plin% (fun x => w22 B x u.ell)
  rw [rhs, delta_a, nabla_ell u d Y, currentLeak]
  simp only [L.map_add, L.map_sub, L.map_smul, L'.map_sub, L'.map_smul, r_ell u d Y,
    sq, b, target_pair]
  module

end

public lemma d_current {u : V 4 → Split} {z : V 4}
    (hu : DifferentiableAt ℝ u z) (Y : Current) :
    consError (u z).I (u z).U (u z).J 0 (d₃ (parts (fun y => (u y).J) z)) +
      w22 pairCurrent (u z).b (u z).ell =
    currentLeak (u z).a (resDivAt u z Y) +
      (u z).I.Ω • w13 LorAlg.act (u z).a Y := by
  rw [current_derivative hu]
  exact current_algebra ..

end Bianchi

end

/-!
# Bianchi identities

Verification in divergence form. Cf. Zc2 and the divergence
formulation of [ADS]. We need only the algebra on the particular
slots involved, not e.g. a full graded Lie algebra. Suppressing
form degrees we use the notation
```
E = dI + UI
F = dU + ½[U,U] + j(I,m)
W = dm + L(U,m) + S(I,T)
```
where j=`couple`, L=`slotAct`, S=`feed`, m=`Split.m`,
and T=Y+J. For calculating `dF`, j enjoys an equivariance identity
with L; for `dW`, L acts like a Lie representation. Strictly,
each of these properties holds modulo a low-slot error term,
which vanishes here by the structure of m.

The remaining errors split into a quadratic expression in m,
and terms in the symmetry, trace and conservation errors of T.
It is through these last errors on T=Y+J that the quadratic
expression cancels, by algebraic identities and by the current
identity. Only terms in the errors of Y itself and in the residuals
E,F,W remain.
-/

noncomputable section

open Filter
open scoped FastInstances FastInstances.Normed ContDiff Topology
open FormCalc

section
namespace Bianchi

local notation "L" => slotAct
local notation "S" => feed

/-! ## Low slot and representation identities -/

def low (q : TAlg) (v : Slot) : LorAlg := lowBit q.e v.2

def lowCouple (I : Tcr) (z : LorAlg) : TAlg :=
  (0, -z.act I.n, 0, I.s • z)

def lowAct (q : TAlg) (z : LorAlg) : Slot :=
  (0, -z.act q.p, z.dual.act q.p)

lemma low_kinetic (e : Frm (V 4)) (a : Frm LorAlg) :
    w12 lowBit e (kinetic e a) = 0 := by
  simp only [w12, kinetic, cyc, get_w11]
  rw [← tri_zero]
  refine tri_congr fun i j k => ?_
  vring

lemma low_split (u : Split) : w12 low u.U u.m = 0 := by
  simp only [w12, low, Split.m, get_pair]
  exact low_kinetic u.e u.a

lemma equivariance (I : Tcr) (q : TAlg) (v : Slot) :
    q.br (couple I v) =
      couple (q.act I) v + couple I (L q v) + lowCouple I (low q v) := by vring

lemma couple_rep (I : Tcr) (U : Frm TAlg) (m : Two Slot) (h : w12 low U m = 0) :
    w12 TAlg.br U (map₂ (couple I) m) =
      w12 couple (tAct U I) m + fun i => couple I (w12 L U m i) := by
  have z : (fun i => lowCouple I (w12 low U m i)) = (0 : Tri TAlg) := by
    rw [h]
    exact funext fun _ => (plin% (lowCouple I)).map_zero
  refine Eq.trans ?_ (add_zero _)
  rw [← z]
  simp only [w12, get_couple, equivariance, tAct]
  rw [tri_lin (plin% (couple I)), tri_lin (plin% (lowCouple I))]
  simp only [cyc, tri_add]
  apply tri_congr; intros; abel

lemma slot_rep (U : Frm TAlg) (m : Two Slot) (h : w12 low U m = 0) :
    w13 L U (w12 L U m) = w22 L (tSquare U) m := by
  have z : w13 lowAct U (w12 low U m) = 0 := by
    rw [h]
    exact (plin% (w13 lowAct U)).map_zero
  refine Eq.trans ?_ (add_zero _)
  rw [← z, faces112 _ _ (by poly_fam) (by poly_fam), faces22,
    faces112 _ _ (by poly_fam) (by poly_fam), faces_add]
  apply faces_congr
  intro i; rw [tSquare, face_two]
  generalize face m i.opp = v, U i.fst = q, U i.snd = r
  vring

/-! ## Quadratic error -/

def xCross (p q : Slot) := skew p.2.1 q.2.2
def bPair (p q : Slot) := pairCurrent p.1 q.2

lemma quad_error (I : Tcr) (m : Two Slot) :
    w22 L (map₂ (couple I) m) m + S I (w22 bPair m m) +
    algErr I (w22 xCross m m) 0 = 0 := by
  have f := faces_map (plin% (fun z => algErr I z 0))
  rw [faces22, faces22, faces22, faces_map (plin% (S I)), f, faces_add, faces_add]
  have z : faces (fun _ => (0 : Slot)) = 0 := by simp [faces, sum3]
  rw [← z]
  apply faces_congr_sym
  intro i
  rw [face_map, face_map, show i.opp.opp = i by cases i <;> rfl]
  generalize face m i = p, face m i.opp = q
  vring

lemma source_error (I : Tcr) (U : Frm TAlg) (T : Current) (dT : V 4) (c : ℝ) :
    w13 S (tAct U I) T + S I (consError I U T c dT) +
    algErr I (asymSource (legs U) T) (traceSource (legs U) T - I.Ω * c) =
    w13 L U (fun i => S I (T i)) + S I dT := by vring

/-! ## Symmetry and trace identities for J -/

section
variable (e : Frm (V 4)) (a : Frm LorAlg)

def skewPair (p q : HP) := skew p.2 q.1 - skew p.1 q.2
def tracePair (p q : HP) := mdot p.2 q.1 - mdot p.1 q.2
def lowBr (x y : LorAlg) := x.dual.br y

lemma asym_J :
    asymSource e (waveCurrent e a) =
      -w22 (fun x y => skew x.1 y.2) (kinetic e a) (kinetic e a) := by
  have h (m : Two HP) :
      w13 skew e (w12 pairCurrent a m) =
        w22 skewPair (kinetic e a) m - w13 lowBr a (w12 lowBit e m) := by
    rw [faces112 _ _ (by poly_fam) (by poly_fam), faces22,
      faces112 _ _ (by poly_fam) (by poly_fam), faces_sub]
    apply faces_congr; intro i
    rw [kinetic, w11, face_two]
    generalize face m i.opp = p, i.fst = j, i.snd = k
    vring
  change w13 skew e _ = _
  rw [waveCurrent, (plin% (w13 skew e)).map_smul, h, low_kinetic,
    (plin% (w13 lowBr a)).map_zero, sub_zero]
  generalize kinetic e a = m
  vring

lemma trace_J : traceSource e (waveCurrent e a) = 0 := by
  have h (m : Two HP) :
      w13 mdot e (w12 pairCurrent a m) =
        w22 tracePair (kinetic e a) m := by
    rw [faces112 _ _ (by poly_fam) (by poly_fam), faces22]
    apply faces_congr; intro i
    rw [kinetic, w11, face_two]
    generalize face m i.opp = p, i.fst = j, i.snd = k
    vring
  change w13 mdot e _ = _
  rw [waveCurrent, (plin% (w13 mdot e)).map_smul, h]
  generalize kinetic e a = m
  vring
end

/-! ## Bianchi after applying Leibniz -/

structure Fits (I : Tcr) (U : Frm TAlg) (m : Two Slot) (T : Current)
    (dI : Frm Tcr) (dU : Two TAlg) (dm : Tri Slot) (r : Res) : Prop where
  E : r.E = dI + tAct U I
  F : r.F = dU + (tSquare U + map₂ (couple I) m)
  W : r.W = dm + wLow I U m T

def errors (I : Tcr) (U : Frm TAlg) (m : Two Slot) (T : Current) (c : ℝ) (dT : V 4) : SrcErr :=
  (asymSource (legs U) T + w22 xCross m m,
   traceSource (legs U) T - I.Ω * c,
   consError I U T c dT + w22 bPair m m)

def DivW (dr : DivRes) : Slot := dr.2.2

def rtAct (I : Tcr) (q : TAlg) := q.act I

section
variable {I : Tcr} {U : Frm TAlg} {m : Two Slot} {T : Current}
    {dI : Frm Tcr} {dU : Two TAlg} {dm : Tri Slot} {r : Res}
    (hr : Fits I U m T dI dU dm r)
include hr

lemma dE_calc (err : SrcErr) :
    w11 rtAct dI U + map₂ (rtAct I) dU = (divModel I U m T r err).dE := by
  change _ = map₂ (rtAct I) r.F - w11 TAlg.act U r.E
  rw [hr.E, hr.F]
  refine Two.ext fun i j => ?_
  simp only [get_add, get_sub, get_w11, get_map (plin% (rtAct I)), get_tSq, get_couple]
  generalize m.get i j = v, dU.get i j = q
  vring

variable (hl : w12 low U m = 0)
include hl

lemma dF_calc (err : SrcErr) :
    -w12 TAlg.br U dU + (w12 couple dI m + fun i => couple I (dm i)) =
      (divModel I U m T r err).dF := by
  have jac : w12 TAlg.br U (tSquare U) = 0 := by
    simp only [w12, cyc, get_tSq]
    rw [← tri_zero]
    refine tri_congr fun i j k => ?_
    vring
  have cs (y : V 4) : couple I (S I y) = 0 := by vring
  change _ = w12 couple r.E m + (fun i => couple I (r.W i)) - w12 TAlg.br U r.F
  rw [hr.E, hr.F, hr.W]
  have add := (plin% (fun a => w12 couple a m)).map_add dI (tAct U I)
  rw [add, (plin% (w12 TAlg.br U)).map_add, (plin% (w12 TAlg.br U)).map_add,
    jac, zero_add, couple_rep I U m hl]
  funext i
  simp only [wLow, Pi.add_apply, Pi.neg_apply, Pi.sub_apply, (plin% (couple I)).map_add,
    cs, add_zero]
  abel

lemma dW_calc (c : ℝ) (dT : V 4) :
    (w22 L dU m - w13 L U dm) + (w13 S dI T + S I dT) =
      DivW (divModel I U m T r (errors I U m T c dT)) := by
  rw [divModel]
  simp only [DivW, errors]
  rw [hr.F, hr.W, hr.E, wLow]
  have alg (b b' t) : algErr I (b + b') t = algErr I b t + algErr I b' 0 := by vring
  have add (x y) : w22 L (x + y) m = w22 L x m + w22 L y m :=
    (plin% (fun x => w22 L x m)).map_add x y
  have add' := (plin% (fun x => w13 S x T)).map_add dI (tAct U I)
  simp only [add, (plin% (w13 L U)).map_add, (plin% (S I)).map_add, slot_rep U m hl,
    add', alg]
  have s := source_error I U T dT c
  have q := quad_error I m
  -- eliminate the final error term in each
  rw [eq_sub_of_add_eq' s, eq_sub_of_add_eq' q]
  abel
end

/-! ## Differentiation -/

variable {z : V 4}

lemma components {r : V 4 → Res} (hr : DifferentiableAt ℝ r z) {dr : DivRes}
    (he : HasD alt₁ (fun y => (r y).E) z dr.dE)
    (hf : HasD alt₂ (fun y => (r y).F) z dr.dF)
    (hw : HasD alt₃ (fun y => (r y).W) z (DivW dr)) :
    divRes r z = dr := by
  have e := HasD.linear hr alt₁ (plin% Res.E)
  have f := HasD.linear hr alt₂ (plin% Res.F)
  have w := HasD.linear hr alt₃ (plin% Res.W)
  exact Prod.ext (e.val.symm.trans he.val) (Prod.ext (f.val.symm.trans hf.val)
    (w.val.symm.trans hw.val))

lemma model {I : V 4 → Tcr} {U : V 4 → Frm TAlg} {m : V 4 → Two Slot}
    {T : V 4 → Current} {r : V 4 → Res}
    (hi : ContDiffAt ℝ 2 I z) (hu : ContDiffAt ℝ 2 U z) (hm : ContDiffAt ℝ 2 m z)
    (ht : DifferentiableAt ℝ T z) (hr : DifferentiableAt ℝ r z)
    (heq : ∀ᶠ y in 𝓝 z,
      Fits (I y) (U y) (m y) (T y) (parts I y) (d₁ (parts U y)) (d₂ (parts m y)) (r y))
    (hl : w12 low (U z) (m z) = 0) (c : ℝ) :
    divRes r z =
      divModel (I z) (U z) (m z) (T z) (r z)
        (errors (I z) (U z) (m z) (T z) c (d₃ (parts T z))) := by
  have i := HasD.parts₀ (hi.differentiableAt (by decide))
  have u : HasD alt₁ U z (d₁ (parts U z)) := ⟨hu.differentiableAt (by decide), rfl⟩
  have v : HasD alt₂ m z (d₂ (parts m z)) := ⟨hm.differentiableAt (by decide), rfl⟩
  have t : HasD alt₃ T z (d₃ (parts T z)) := ⟨ht, rfl⟩
  have h := heq.self_of_nhds
  apply components hr
  · have q := (HasD.dd0 hi).add (i.wedge01 u (b := rtAct) (by poly_fam))
    rw [zero_add, dE_calc h (errors (I z) (U z) (m z) (T z) c (d₃ (parts T z)))] at q
    exact q.congr (heq.mono fun _ a => a.E.symm)
  · have q := (HasD.dd1 hu).add <| (u.square (by poly_fam) flip_t).add
      (i.wedge02 v (b := couple) (by poly_fam))
    rw [zero_add] at q
    exact (q.val_eq (dF_calc h hl _)).congr (heq.mono fun _ a => a.F.symm)
  · have q := (HasD.dd2 hm).add <| (u.wedge12 v (b := L) (by poly_fam)).add
      (i.wedge03 t (b := S) (by poly_fam))
    rw [zero_add] at q
    exact (q.val_eq (dW_calc h hl c _)).congr (heq.mono fun _ a => a.W.symm)

/-! ## The split system in divergence form -/

section
variable {u : V 4 → Split}

lemma dm_split (hu : DifferentiableAt ℝ u z) :
    d₂ (parts (fun y => (u y).m) z) =
      fun i => ((splitD u z).db i, (u z).dEll (splitD u z) i) := by
  let f (y) := (u y).m
  have h : HasD alt₂ f z (d₂ (parts f z)) := ⟨by unfold f; poly_fam; exact hu, rfl⟩
  have hb := (h.map2 (plin% (Prod.fst : Slot → LorAlg))).val
  have he := (h.map2 (plin% (Prod.snd : Slot → HP))).val
  exact funext fun i => Prod.ext
    (congrFun (hb.symm.trans (hasB hu).val) i)
    (congrFun (he.symm.trans (hasEll hu).val) i)

lemma fits_split (hu : DifferentiableAt ℝ u z) (Y : Current) :
    Fits (u z).I (u z).U (u z).m (Y + (u z).J) (parts (fun y => (u y).I) z)
      (d₁ (parts (fun y => (u y).U) z)) (d₂ (parts (fun y => (u y).m) z))
      (resDivAt u z Y) := by
  rw [dm_split hu, ← alt₁_eq, (hasU hu).val, show parts (fun y => (u y).I) z = _ from (hasI hu).val]
  exact ⟨rfl, rfl, rfl⟩

lemma cons_shift (x : Split) (Y J : Current) (c : ℝ) (dY dJ : V 4) :
    consError x.I x.U (Y + J) c (dY + dJ) =
      consError x.I x.A Y c dY + consError x.I x.U J 0 dJ -
        x.I.Ω • w13 LorAlg.act x.a Y := by vring

lemma errors_split
    (hu : DifferentiableAt ℝ u z) {Y : V 4 → Current} (hy : DifferentiableAt ℝ Y z) (c : ℝ) :
    errors (u z).I (u z).U (u z).m (Y z + (u z).J) c (d₃ (parts (fun y => Y y + (u y).J) z)) =
      srcErrAt (u z).I (u z).A Y z c + (0, 0, currentLeak (u z).a (resDivAt u z (Y z))) := by
  let J (y) := (u y).J
  have dj : HasD alt₃ J z (d₃ (parts J z)) := ⟨by unfold J; poly_fam; exact hu, rfl⟩
  have dy : HasD alt₃ Y z (d₃ (parts Y z)) := ⟨hy, rfl⟩
  have d := (dy.add dj).val
  unfold J at d
  rw [← alt₃_eq, d, errors, cons_shift, srcErrAt, srcErr, Split.legs_A]
  rw [(plin% (asymSource _)).map_add, (plin% (traceSource _)).map_add]
  have h : asymSource (legs (u z).U) (u z).J = -w22 xCross (u z).m (u z).m :=
    asym_J (u z).e (u z).a
  have t : traceSource (legs (u z).U) (u z).J = 0 := trace_J (u z).e (u z).a
  rw [h, t, show w22 bPair (u z).m (u z).m = w22 pairCurrent (u z).b (u z).ell from rfl,
    eq_sub_of_add_eq (d_current hu (Y z))]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [Prod.fst_add, Prod.snd_add, Split.e] <;> abel

variable (hu : ContDiffAt ℝ 2 u z)
    {Y : V 4 → Current} (hy : DifferentiableAt ℝ Y z)
include hu hy

lemma div_split_div (c : ℝ) :
    divRes (fun y => resDivAt u y (Y y)) z =
      (u z).divDiv (Y z) (resDivAt u z (Y z)) (srcErrAt (u z).I (u z).A Y z c) := by
  have h := hu.differentiableAt (by decide)
  have hi : ContDiffAt ℝ 2 (fun y => (u y).I) z := hu.fst
  have hU : ContDiffAt ℝ 2 (fun y => (u y).U) z := hu.snd.fst
  have hm : ContDiffAt ℝ 2 (fun y => (u y).m) z := by poly_fam; exact hu
  have ht : DifferentiableAt ℝ (fun y => Y y + (u y).J) z := by poly_fam <;> assumption
  have hr : DifferentiableAt ℝ (fun y => resDivAt u y (Y y)) z := by
    have := (cd_splitD (k := 1) hu).differentiableAt one_ne_zero
    poly_fam [splitD] <;> assumption
  refine (model hi hU hm ht hr ?_ (low_split _) c).trans ?_
  · exact (hu.eventually (by decide)).mono fun _ g =>
      fits_split (g.differentiableAt (by decide)) _
  · rw [errors_split h hy, Split.divDiv]
    congr 1
    exact Prod.ext (add_zero _) (Prod.ext (add_zero _) rfl)

end

/-! ## With original H -/

public lemma divRes_components {r : V 4 → Res} (hr : DifferentiableAt ℝ r z) :
    divRes r z =
      (d₁ (parts (fun y => (r y).E) z), d₂ (parts (fun y => (r y).F) z),
        d₃ (parts (fun y => (r y).G) z), d₃ (parts (fun y => (r y).H) z)) :=
  Prod.ext (HasD.linear hr alt₁ (plin% Res.E)).val.symm <|
    Prod.ext (HasD.linear hr alt₂ (plin% Res.F)).val.symm <|
      Prod.ext (HasD.linear hr alt₃ (plin% Res.G)).val.symm
        (HasD.linear hr alt₃ (plin% Res.H)).val.symm

lemma correction {r : V 4 → Res} {a : V 4 → Frm LorAlg} {da dr}
    (hr : DifferentiableAt ℝ r z) (ha : HasD alt₁ a z da)
    (e : divRes (fun y => toDiv (a y) (r y)) z = dr) :
    divRes r z =
      (dr.dE, dr.dF, dr.dG,
        dr.dH + (w22 packAct da (de (r z).F) - w13 packAct (a z) (fun i => (dr.dF i).e))) := by
  have hd : DifferentiableAt ℝ (fun y => toDiv (a y) (r y)) z := by
    have := ha.diff
    poly_fam <;> assumption
  rw [divRes_components hd] at e
  rw [← e, divRes_components hr]
  have hf : HasD alt₂ (fun y => (r y).F) z _ := ⟨hr.snd.fst, rfl⟩
  have hh : HasD alt₃ (fun y => (r y).H) z _ := ⟨hr.snd.snd.snd, rfl⟩
  have h := hh.sub (ha.wedge12 (hf.map2 (plin% TAlg.e)) (b := packAct) (by poly_fam))
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (eq_sub_iff_add_eq.mp h.val).symm))

lemma correction' {r : V 4 → Res} {a : V 4 → Frm LorAlg} {da}
    (hr : DifferentiableAt ℝ r z) (ha : HasD alt₁ a z da)
    {u : Split} {Y : Current} {err : SrcErr} (haz : a z = u.a)
    (e : divRes (fun y => toDiv (a y) (r y)) z =
      u.divDiv Y (toDiv u.a (r z)) err) :
    divRes r z = u.div da Y (r z) err := by
  have h := correction hr ha e
  rw [haz] at h
  exact h

lemma div_split {u : V 4 → Split} (hu : ContDiffAt ℝ 2 u z)
    {Y : V 4 → Current} (hy : DifferentiableAt ℝ Y z) (c : ℝ) :
    divRes (fun y => resAt u y (Y y)) z =
      (u z).div (splitD u z).da (Y z) (resAt u z (Y z)) (srcErrAt (u z).I (u z).A Y z c) := by
  have h := hu.differentiableAt (by decide)
  have hr : DifferentiableAt ℝ (fun y => resAt u y (Y y)) z := by
    have := (cd_splitD (k := 1) hu).differentiableAt one_ne_zero
    poly_fam [splitD] <;> assumption
  refine correction' hr (hasPotential h) rfl ?_
  have e (y) : toDiv (u y).a (resAt u y (Y y)) = resDivAt u y (Y y) := toDiv_res ..
  simp only [e]
  exact div_split_div hu hy c

/-! ## Unsplit, by specialization -/

lemma at_zero (r : Res) : toDiv 0 r = r ∧ toUnsplit 0 r = r := by
  constructor <;> vring

lemma parts_congr {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f g : V 4 → A}
    (e : f =ᶠ[𝓝 z] g) : parts f z = parts g z := by
  funext
  simp only [parts, pd, e.fderiv_eq]

lemma unsplit_congr {X X' : V 4 → Raw} (e : X =ᶠ[𝓝 z] X') (Y : Current) :
    unsplitAt X z Y = unsplitAt X' z Y := by
  have p {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (b : Raw → A) :
      parts (fun y => b (X y)) z = parts (fun y => b (X' y)) z :=
    parts_congr (e.fun_comp b)
  rw [unsplitAt, unsplitAt, p, p, p, e.self_of_nhds]

lemma unsplit_eq_split {X : V 4 → Raw}
    (hx : ContDiffAt ℝ 1 X z) (Y : Current) :
    unsplitAt X z Y = resDivAt (fun y => (X y).toSplit) z Y := by
  let u y := (X y).toSplit
  have hu : ContDiffAt ℝ 1 u z := by unfold u; poly_fam; exact hx
  have e : raw u =ᶠ[𝓝 z] X :=
    (hx.eventually (by decide)).mono fun _ h => raw_toSplit (h.differentiableAt one_ne_zero)
  rw [← unsplit_congr e, unsplit_raw hu contDiffAt_const]
  change toUnsplit (u z).a _ = (u z).resDiv _ _
  rw [← toDiv_res, resAt, show (u z).a = 0 from rfl, (at_zero _).1, (at_zero _).2]

lemma div_zero (x : Raw) (Y : Current) (r : Res) (err : SrcErr) :
    x.toSplit.divDiv Y r err = x.div Y r err := by
  have hm : x.toSplit.m = pair₂ x.r 0 := by vring
  have hj : x.toSplit.J = 0 := by vring
  have hl : currentLeak x.toSplit.a r = 0 := by vring
  rw [Split.divDiv, hm, hj, hl, add_zero, add_zero]; rfl

lemma div_raw {X : V 4 → Raw} (hX : ContDiffAt ℝ 2 X z)
    {Y : V 4 → Current} (hY : DifferentiableAt ℝ Y z) (c : ℝ) :
    divRes (fun y => unsplitAt X y (Y y)) z =
      (X z).div (Y z) (unsplitAt X z (Y z)) (srcErrAt (X z).I (X z).A Y z c) := by
  let u y := (X y).toSplit
  have hu : ContDiffAt ℝ 2 u z := by unfold u; poly_fam; exact hX
  have e : (fun y => unsplitAt X y (Y y)) =ᶠ[𝓝 z] (fun y => resDivAt u y (Y y)) :=
    (hX.eventually (by decide)).mono fun _ g => unsplit_eq_split (g.of_le (by decide)) _
  refine (congrArg divOf (parts_congr e)).trans ((div_split_div hu hY c).trans ?_)
  have ha : (u z).A = (X z).A := by vring
  have eq : unsplitAt X z (Y z) = _ := e.self_of_nhds
  rw [ha, eq]
  exact div_zero ..

end Bianchi
end

open Bianchi in
public theorem provideDiv : DivAPI where
  toDiv_res := toDiv_res
  unsplit_raw := unsplit_raw
  d_ell hu := (hasEll hu).val
  d_current := d_current
  div_raw := div_raw
  div_split_div := div_split_div
  div_split := div_split

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CEFE.provideDiv

end
end

/-!
# Inversion and energy of the Maxwell symbol

Proof of `MaxwellAPI`. For symmetric energy we exhibit **two**
commuting Clifford symbols. Their product gives the symmetric
Maxwell form in a timelike threading gauge.
-/

noncomputable section
open scoped Extensions.Matrix

open scoped FastInstances FastInstances.Normed Matrix
open scoped Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix
section
namespace Maxwell

/-! ## Algebraic inversion -/

lemma solve_antiAt {m : Mat 4 4} (hm : TimeFrame m) (x : MaxA) :
    timeSolve m (antiAt m (x,0)) = x := by
  let L := (plin% (fun y : MaxA => antiAt m (y,0))).mk'
  have hL : Function.Surjective L := fun w => ⟨_, hm.antiAt_timeSolve w⟩
  exact L.injective_iff_surjective.mpr hL (hm.antiAt_timeSolve _)

lemma anti_sum (m : Mat 4 4) (x y : MaxA) :
    antiAt m (x,y) = antiAt m (x,0) + antiAt m (0,y) := by
  rw [← (plin% (antiAt m)).map_add]
  congr 1
  simp

lemma anti_complete {m : Mat 4 4} (hm : TimeFrame m) (w z : MaxA) :
    antiAt m (completeR m w z) = w := by
  rw [completeR, anti_sum, hm.antiAt_timeSolve, sub_add_cancel]

lemma complete_anti {m : Mat 4 4} (hm : TimeFrame m) (r : Two LorAlg) :
    completeR m (antiAt m r) r.2 = r := by
  obtain ⟨x,y⟩ := r
  rw [anti_sum]
  change (timeSolve m (_ - antiAt m (0,y)), y) = _
  rw [add_sub_cancel_right, solve_antiAt hm]

public lemma pull₃_inv {m : Mat 4 4} (hm : m.det ≠ 0)
    {E : Type} [AddCommGroup E] [Module ℝ E] (h : Tri E) :
    pull₃ m⁻¹ h = m.det⁻¹ • push m h := by
  have : m⁻¹.det = m.det⁻¹ := by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  have hn : m⁻¹.det ≠ 0 := by rw [this]; exact inv_ne_zero hm
  rw [pull₃_inv_formula _ hn, this, Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hm)]

lemma read_push {m : Mat 4 4} (hm : m.det ≠ 0) (h : Tri HP) :
    readAt m h = m.det⁻¹ • readH (push m h) := by
  rw [readAt, pull₃_inv hm, (plin% readH).map_smul]

lemma dColumn_build (p : HP) : dColumn p = hBuild 0 p := by vring

section
variable {m : Mat 4 4} (hm : TimeFrame m)
include hm

lemma push_flux (p : HP) :
    push m (diracFlux m p) = hBuild 0 (diracInv (m⁻¹ 0) p) := by
  have hf : diracFlux m p = push m⁻¹ (dColumn (diracInv (m⁻¹ 0) p)) :=
    funext fun _ => (contract_dColumn ..).symm
  rw [hf, ← push_mul, hm.mul_inv, push_one, dColumn_build]

lemma charge (w : MaxA) (p : HP) : buildAt m w p 0 = p := by
  have h (v : MaxA) : hWedge (colegs m) (v,0) 0 = 0 := by vring
  rw [buildAt, Pi.add_apply, h, add_zero]
  exact dirac_right hm.dt.2.ne p

lemma read_build (w : MaxA) (p : HP) : readAt m (buildAt m w p) = w := by
  rw [buildAt, (plin% (readAt m)).map_add, readAt_hWedge hm.det, hm.antiAt_timeSolve,
    read_push hm.det, push_flux hm, readH_hBuild, smul_zero, zero_add]

lemma low_build (w : MaxA) (p : HP) : lowSlot (colegs m) (buildAt m w p) = 0 := by
  rw [buildAt, (plin% (lowSlot (colegs m))).map_add, lowSlot_hWedge, add_zero,
    lowSlot_colegs, push_flux hm, lowSlot_hBuild]

lemma vanishing {h : Tri HP} (hc : h 0 = 0) (hr : readAt m h = 0)
    (hl : lowSlot (colegs m) h = 0) : h = 0 := by
  rw [read_push hm.det, smul_eq_zero] at hr
  rw [lowSlot_colegs] at hl
  let p := push m h 0
  have he : dColumn p = push m h := by
    have := hBuild_of_lowSlot hl
    rw [hr.resolve_left (inv_ne_zero hm.det), ← dColumn_build] at this
    exact this
  have hd (i) : dirac (m⁻¹ i) p = h i := by
    rw [← contract_dColumn, he]
    change push m⁻¹ (push m h) i = _
    rw [← push_mul, hm.inv_mul, push_one]
  have hp : p = 0 := by
    rw [← dirac_left hm.dt.2.ne p, hd, hc, (plin% (diracInv _)).map_zero]
  funext i
  rw [← hd, hp, (plin% (dirac _)).map_zero]
  rfl

lemma build_read {h : Tri HP} (hh : lowSlot (colegs m) h = 0) :
    buildAt m (readAt m h) (h 0) = h := by
  apply sub_eq_zero.mp
  apply vanishing hm
  · rw [Pi.sub_apply, charge hm, sub_self]
  · rw [(plin% (readAt m)).map_sub, read_build hm, sub_self]
  · rw [(plin% (lowSlot (colegs m))).map_sub, low_build hm, hh, sub_self]

end

/-! ## Commuting Clifford actions -/

section
variable {E F : Type} [Zero E] [Zero F]

structure Definite (f : E → ℝ) : Prop where
  nonneg (x) : 0 ≤ f x
  pos {x} : x ≠ 0 → 0 < f x

lemma Definite.prod {f : E → ℝ} {g : F → ℝ} (hf : Definite f) (hg : Definite g) :
    Definite (fun x : E × F => f x.1 + g x.2) where
  nonneg _ := add_nonneg (hf.nonneg _) (hg.nonneg _)
  pos {x} hx := by
    rcases eq_or_ne x.1 0 with h | h
    · exact add_pos_of_nonneg_of_pos (hf.nonneg _) (hg.pos fun e => hx (Prod.ext h e))
    · exact add_pos_of_pos_of_nonneg (hf.pos h) (hg.nonneg _)

lemma Definite.sum {f : E → ℝ} (hf : Definite f) (n : ℕ) :
    Definite (fun x : Fin n → E => ∑ i, f (x i)) where
  nonneg _ := Finset.sum_nonneg fun _ _ => hf.nonneg _
  pos {x} hx := by
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
    exact Finset.sum_pos' (fun _ _ => hf.nonneg _) ⟨i, Finset.mem_univ _, hf.pos hi⟩

lemma def_sq : Definite (fun x : ℝ => x*x) :=
  ⟨mul_self_nonneg, fun h => mul_self_pos.mpr h⟩

lemma def_dot : Definite (fun x => dot x x) := by
  simp only [dot, sum3_eq]
  exact def_sq.sum _

lemma def_dot4 : Definite (fun x => dot4 x x) := by
  convert def_sq.sum 4 using 1
  funext
  rw [← sum4_eq]
  vring

/-- Positivity of Clifford action against a compatible form.
Here f x = B(x,x), g x = B(Dx,x) with B positive
and D self-adjoint, D² = 2k₀D + k². -/
lemma Definite.cliff {f g : E → ℝ} (hf : Definite f)
    {k : V 4} (hk : timelike k) (D : E → E)
    (h : ∀ x, 2 * k 0 * g x = f (D x) + -mdot k k * f x) :
    Definite g := by
  have p : 0 < 2 * k 0 := mul_pos zero_lt_two hk.1
  have q := neg_pos.mpr hk.2
  constructor
  · intro x
    rw [← mul_nonneg_iff_of_pos_left p, h]
    exact add_nonneg (hf.nonneg _) (mul_nonneg q.le (hf.nonneg _))
  · intro x hx
    rw [← mul_pos_iff_of_pos_left p, h]
    exact add_pos_of_nonneg_of_pos (hf.nonneg _) (mul_pos q (hf.pos hx))
end

lemma dirac_def {k : V 4} (hk : timelike k) :
    Definite (fun x => dotHP (dirac k x) x) := by
  have : Definite (fun x => dotHP x x) := def_dot4.prod def_dot4
  apply this.cliff hk (dirac k)
  intro x; vring

abbrev Space := Frm LorAlg

def pair (a b : Space) := sum4 fun i => dotLor (a i) (b i)

def D (k : V 4) (a : Space) : Space :=
  join (k 0 • a 0 - contract3 (tail k) (tail a)) (maxSymb k a)

def K (t : V 4) (a : Space) : Space :=
  join (contract4 t a) (maxTest t a)

lemma self_D (k : V 4) (a b : Space) :
    pair (D k a) b = pair a (D k b) := by vring

lemma sym_K (t : V 4) (a b : Space) :
    pair a (K t b) = pair b (K t a) := by vring

lemma commute (t k : V 4) (a : Space) :
    D k (K t a) = K t (D k a) := by vring

lemma def_K {t : V 4} (ht : timelike t) :
    Definite (fun a => pair a (K t a)) := by
  have : Definite (fun a => pair a a) := by
    simp only [pair, sum4_eq]
    exact (def_dot.prod def_dot).sum 4
  apply this.cliff ht (K t)
  intro a; vring

lemma def_DK {t k : V 4} (ht : timelike t) (hk : timelike k) :
    Definite (fun a => pair (D k a) (K t a)) := by
  apply (def_K ht).cliff hk (D k)
  intro a
  rw [← commute]
  generalize K t a = b
  vring

lemma gauge {t : V 4} {b : Space} (hb : contract4 t b = 0) (k : V 4) (a : Space) :
    dotA (maxSymb k a) (maxTest t b) = pair (D k a) (K t b) := by
  rw [D, K, hb]
  generalize maxSymb k a = x
  generalize maxTest t b = y
  vring

/-! ## Regularity -/

open scoped Topology ContDiff
open Filter

lemma open_timeFrame : IsOpen {m | TimeFrame m} := by
  apply isOpen_iff_mem_nhds.mpr
  intro m hm
  change TimeFrame m at hm
  have d := hm.det
  have det : ContinuousAt (fun x => x.det) m := by poly_fam
  have a : ContinuousAt (fun x => x⁻¹ 0 0) m := by poly_fam; exact d
  have b : ContinuousAt (fun x => mdot (x⁻¹ 0) (x⁻¹ 0)) m := by poly_fam; exact d
  filter_upwards [det.eventually_ne d, a.eventually (lt_mem_nhds hm.dt.1),
    b.eventually (gt_mem_nhds hm.dt.2)] with _ h i j
  exact ⟨h,i,j⟩

lemma open_thread : IsOpen {x : Mat 4 4 × V 3 | Thread x.1 x.2} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  change Thread .. at hx
  have ct : ContinuousAt Prod.fst x := continuous_fst.continuousAt
  have a : ContinuousAt (fun y => (y.1 *ᵥ join 1 y.2) 0) x := by poly_fam
  have b : ContinuousAt (fun y => mdot (y.1 *ᵥ join 1 y.2) (y.1 *ᵥ join 1 y.2)) x := by poly_fam
  filter_upwards [ct (open_timeFrame.mem_nhds hx.toTimeFrame),
    a.eventually (lt_mem_nhds hx.time.1), b.eventually (gt_mem_nhds hx.time.2)] with _ h i j
  exact ⟨h,i,j⟩

end Maxwell

public lemma TimeFrame.den {m : Mat 4 4} (hm : TimeFrame m) : denA (m⁻¹ 0) ≠ 0 :=
  mul_ne_zero hm.dt.1.ne' (neg_ne_zero.mpr hm.dt.2.ne)

public lemma TimeFrame.norm {m : Mat 4 4} (hm : TimeFrame m) : -mdot (m⁻¹ 0) (m⁻¹ 0) ≠ 0 :=
  neg_ne_zero.mpr hm.dt.2.ne

open Maxwell in
public theorem provideMaxwell : MaxwellAPI where
  timeSolve_antiAt := solve_antiAt
  antiAt_complete := anti_complete
  complete_antiAt := complete_anti
  buildAt_zero m p := by
    rw [buildAt, (plin% (timeSolve m)).map_zero,
      show hWedge (colegs m) (0,0) = 0 from (plin% (hWedge (colegs m))).map_zero, add_zero]
  buildAt_charge := charge
  readAt_build := read_build
  lowSlot_build := low_build
  build_readAt := build_read
  maxTest_sym ha hb k := by rw [gauge ha, gauge hb, self_D, commute, sym_K]
  maxTest_pos ht hk _ ha hne := by
    rw [gauge ha]
    exact (def_DK ht hk).pos hne
  dirac_sym _ _ _ := by vring
  dirac_pos hk _ hne := (dirac_def hk).pos hne
  open_timeFrame := open_timeFrame
  open_thread := open_thread
  linear_antiAt _ := by poly_fam
  cd_antiAt _ _ h := by poly_fam; exact h
  linear_readAt _ := by poly_fam
  cd_readAt _ _ h := by poly_fam; exact h
  linear_lowLiftAt _ := by poly_fam
  cd_lowLiftAt _ _ h := by poly_fam; exact h
  linear_timeSolve _ := by poly_fam
  cd_timeSolve _ _ h := by poly_fam <;> first | exact h.det | exact h.den
  linear_diracFlux _ := by poly_fam
  cd_diracFlux _ _ h := by poly_fam <;> first | exact h.det | exact h.norm
  linear_completeR _ := by poly_fam
  cd_completeR _ _ h := by poly_fam <;> first | exact h.det | exact h.den
  linear_buildAt _ := by poly_fam
  cd_buildAt _ _ h := by poly_fam <;> first | exact h.det | exact h.den | exact h.norm

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CEFE.provideMaxwell

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE
