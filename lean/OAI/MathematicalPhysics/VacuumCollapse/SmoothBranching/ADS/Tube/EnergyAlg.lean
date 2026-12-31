module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectPastTubeWardEngine
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.FormPull

/-!
# Tube Ward identities

This file proves `EngineAPI`. It includes:
* exterior algebra of the kinetic term and cross current;
* polarization of split equations;
* coefficient extraction for the current identities through order two.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.EnergyAlg

set_option autoImplicit false

noncomputable section

open scoped Extensions.Matrix
open CEFE
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise Fleet

sb_fix_matrix

open scoped PolyFamily VRing

/-! ## Exterior algebra -/

open Rules CEFE.FormCalc

def turn (v : V 4) (z : LorAlg) : HP := -packAct z v

lemma twist (a : LorAlg) (v : V 4) (c : LorAlg) :
    pairCurrent c (packAct a v) = pairCurrent a (turn v c) := by vring

lemma kinetic_turn (e : Frm (V 4)) (a : Pot) : kinetic e a = w11 turn e a := by
  unfold kinetic w11 turn
  refine congrArg two ?_
  funext i j
  rw [neg_sub_neg]

lemma JC_symm (e : Frm (V 4)) (a c : Pot) :
    JC e a c = JC e c a := by
  rw [JC, kinetic_turn]
  unfold JC pair12 kinetic
  exact w12_rotate (g := turn) (k := packAct) bi.pairCurrent bi.pairCurrent
    (fun _ _ _ => (twist ..).symm) a e c

lemma pair22_flip (z : Two LorAlg) (k : Two HP) :
    pair22 z k = w22 (fun h a => pairCurrent a h) k z := by
  unfold pair22 w22
  apply congrArg sum3
  funext i
  exact add_comm _ _

lemma wedge_turn (e : Frm (V 4)) (z : Two LorAlg) :
    w12 turn e z = -hWedge e z := by
  unfold w12 hWedge cyc turn packAct
  rw [Pi.neg_def, tri_map Neg.neg]
  apply tri_congr
  intro i j k
  abel_nf

lemma pair22_kinetic (z : Two LorAlg) (e : Frm (V 4)) (a : Pot) :
    pair22 z (kinetic e a) = -pair13 a (hWedge e z) := by
  rw [pair22_flip, kinetic, w22_assoc (by poly_fam) bi.pairCurrent
    (show IsBilinearMap ℝ turn by poly_fam) twist, wedge_turn]
  exact (rgt bi.pair13 a).map_neg _

lemma pair22_wedgeK (p : V 4) (a : Pot) (k : Two HP) :
    pair22 (wedgeK p a) k = contract4 p (pair12 a k) := by
  unfold pair22 wedgeK pair12 contract4
  exact w22_assoc bi.pairCurrent biSMul bi.pairCurrent bi.pairCurrent.smul_left p a k

lemma pair13_kin (a : Pot) (m : Mat 4 4) (p : V 4) (c : Pot) :
    pair13 a (Wave.kin m p c) = -contract4 p (JC (colegs m) a c) := by
  rw [Wave.kin, ← neg_neg (pair13 _ _), ← pair22_kinetic, pair22_wedgeK, JC_symm]
  rfl

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
variable {x : V 4}

lemma d_kinetic {e : Fld (Frm (V 4))} {a : Fld Pot} {x : V 4}
    (he : DifferentiableAt ℝ e x) (ha : DifferentiableAt ℝ a x) :
    d₂ (parts (fun y => kinetic (e y) (a y)) x) =
      hWedge (e x) (d₁ (parts a x)) - pack12 (a x) (d₁ (parts e x)) :=
  (HasD.wedge11 ⟨ha, rfl⟩ ⟨he, rfl⟩ bi.packAct).val

lemma d_pair12 {a : Fld Pot} {k : Fld (Two HP)}
    (ha : DifferentiableAt ℝ a x) (hk : DifferentiableAt ℝ k x) :
    d₃ (parts (fun y => pair12 (a y) (k y)) x) =
      pair22 (d₁ (parts a x)) (k x) - pair13 (a x) (d₂ (parts k x)) :=
  (HasD.wedge12 ⟨ha, rfl⟩ ⟨hk, rfl⟩ bi.pairCurrent).val

lemma d_JC {e : Fld (Frm (V 4))} {a c : Fld Pot} {x : V 4}
    (he : DifferentiableAt ℝ e x) (ha : DifferentiableAt ℝ a x)
    (hc : DifferentiableAt ℝ c x) :
    d₃ (parts (fun y => JC (e y) (a y) (c y)) x) =
      -pair13 (c x) (d₂ (parts (fun y => kinetic (e y) (a y)) x) +
        pack12 (a x) (d₁ (parts e x))) -
      pair13 (a x) (d₂ (parts (fun y => kinetic (e y) (c y)) x)) := by
  have hk : DifferentiableAt ℝ (fun y => kinetic (e y) (c y)) x := by
    poly_fam <;> assumption
  rw [d_kinetic he ha, sub_add_cancel]
  unfold JC
  rw [d_pair12 ha hk, pair22_kinetic]

lemma Fb_de (I : Tcr) (z : Two LorAlg) :
    de (Fb I z) = 0 := by
  vring

lemma Fℓ_de (I : Tcr) (k : Two HP) :
    de (Fℓ I k) = I.Ω • map₂ Prod.fst k := by
  vring

/-! ## Form of the residual -/

lemma couple_pair (I : Tcr) (z : LorAlg) (k : HP) :
    couple I (z,k) = - insertJ I z + couple I (0,k) := by vring

lemma insert_pair (I : Tcr) (z : Two LorAlg) (k : Two HP) :
    map₂ (couple I) (pair₂ z k) = Fb I z + Fℓ I k :=
  Prod.ext (funext fun _ => couple_pair ..) (funext fun _ => couple_pair ..)

lemma br_pair (u v : TAlg) :
    u.br v = (2:ℝ)⁻¹ • (u.br v - v.br u) := by vring

lemma conn_pair (U : Frm TAlg) : tSquare U = Fc U U :=
  Prod.ext
    (funext fun _ => br_pair ..)
    (funext fun i => by fin_cases i <;> exact br_pair ..)

-- Projecting the mixed (G,H) residual over a cyclic triple gives a
-- separated sum, rotated in the H-algebraic part.

lemma cyc_g {A : Type} [AddCommGroup A] (x y z a b c t : A) :
    x+a + (y+b) + (z+c) + t = x+y+z + (a+b+c) + t := by abel

lemma cyc_h {A : Type} [AddCommGroup A] (x y z a b c t : A) :
    x+a + (y+b) + (z+c) + t = z+x+y + (a+b+c) + t := by abel

lemma glow (u : Split) :
    u.gLow 0 = Gb u.U u.b + Gℓ u.U u.ell + GJ u.I u.J := by
  unfold Split.gLow Split.wLow
  rw [Split.m, zero_add]
  generalize u.ell = k, u.J = t
  funext i
  fin_cases i <;> exact cyc_g ..

lemma hlow (u : Split) :
    u.hLowDiv 0 = Hb u.U u.b + Hℓ u.U u.ell + HJ u.I u.J := by
  unfold Split.hLowDiv Split.wLow
  rw [Split.m, zero_add]
  generalize u.ell = k, u.J = t
  funext i
  fin_cases i <;> exact cyc_h ..

lemma parts_linear [FiniteDimensional ℝ E] {f : E → G} (hf : IsLinearMap ℝ f)
    {u : Fld E} (hu : DifferentiableAt ℝ u x) :
    parts (f ∘ u) x = fun i => f (parts u x i) :=
  funext fun _ => pd_clm_comp hf.mk'.toContinuousLinearMap hu

lemma form [DivAPI] {u : Fld Split} {x : V 4} (hu : DifferentiableAt ℝ u x) :
    T u x = dHigh u (Split.ell ∘ u) x + low₀ (u x) := by
  have hell : d₂ (parts (Split.ell ∘ u) x) = _ := DivAPI.d_ell hu
  unfold T resDivAt Split.resDiv Split.fLow Split.m dHigh
  rw [hell, parts_linear linear.Split.I hu, parts_linear linear.Split.U hu,
    parts_linear linear.Split.b hu, glow, hlow, insert_pair, conn_pair, ← add_assoc (Fc _ _)]
  rfl

/-! ## Polarization -/

lemma bi13 {L : E → F → G} (h : IsBilinearMap ℝ L)
    (u v : E) (a b c d : F) (t : ℝ) :
    L (u + t • v) (a + t • b + t^2 • c + t^3 • d) =
      L u a + t • (L v a + L u b) + t^2 • (L v b + L u c) +
      t^3 • (L v c + L u d) + t^4 • L v d := by
  simp only [h.add_left, h.add_right, h.smul_left, h.smul_right]
  module

lemma ell_poly (u v : Split) (z : ℝ) :
    (u + z • v).ell = u.ell + z • ell₁ u v + z^2 • v.ell := by
  have h := bi.kinetic
  simp only [Split.ell, ell₁, linear.Split.e.map_add, linear.Split.a.map_add,
    linear.Split.e.map_smul, linear.Split.a.map_smul,
    h.add_left, h.add_right, h.smul_left, h.smul_right]
  module

lemma wave_diag (e : Frm (V 4)) (a : Pot) :
    waveCurrent e a = (2:ℝ)⁻¹ • JC e a a := rfl

lemma wave_poly (e : Frm (V 4)) (a b : Pot) (t : ℝ) :
    waveCurrent e (a + t • b) =
      waveCurrent e a + t • JC e a b + t^2 • waveCurrent e b := by
  have h := bi.JC e
  simp only [wave_diag, h.add_left, h.add_right, h.smul_left, h.smul_right]
  rw [JC_symm _ b a]
  module

lemma wave_line (e f : Frm (V 4)) (a : Pot) (t : ℝ) :
    waveCurrent (e + t • f) a = waveCurrent e a + t • waveCurrent f a := by
  have h : IsLinearMap ℝ (fun g => waveCurrent g a) := by poly_fam
  exact (h.map_add ..).trans (congrArg (_ + ·) (h.map_smul ..))

lemma J_poly (u v : Split) (z : ℝ) :
    (u + z • v).J = u.J + z • J₁ u v + z^2 • J₂ u v + z^3 • v.J := by
  unfold Split.J J₁ J₂
  rw [linear.Split.e.map_add, linear.Split.a.map_add,
      linear.Split.e.map_smul, linear.Split.a.map_smul, wave_line,
      wave_poly, wave_poly v.e]
  module

lemma low_poly (u v : Split) (z : ℝ) :
    low₀ (u + z • v) = low₀ u + z • low₁ u v + z^2 • low₂ u v +
      z^3 • low₃ u v + z^4 • low₄ v := by
  have h : (u + z • v, (u + z • v).ell, (u + z • v).J) =
      (u, u.ell, u.J) + z • (v, ell₁ u v, J₁ u v) +
      z^2 • (0, v.ell, J₂ u v) + z^3 • (0, 0, v.J) := by
    rw [ell_poly, J_poly]
    simp
  have eqn := bi13 bi.linger u v (u, u.ell, u.J) (v, ell₁ u v, J₁ u v)
    (0, v.ell, J₂ u v) (0, 0, v.J) z
  rw [← h] at eqn
  dsimp only at eqn
  unfold low₀ low₁ low₂ low₃ low₄
  exact eqn

lemma parts_add {f g : Fld E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    parts (f + g) x = parts f x + parts g x :=
  funext fun _ => pd_add hf hg

lemma parts_line {f g : Fld E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (t : ℝ) :
    parts (f + t • g) x = parts f x + t • parts g x :=
  funext fun _ => (pd_add hf (hg.const_smul t)).trans
    (congrArg (_ + ·) (pd_const_smul t))

def principal (z : Frm Split × Frm (Two HP)) : Res :=
  (fun i => (z.1 i).I,
   d₁ (fun i => (z.1 i).U),
   d₂ (fun i => (z.1 i).b),
   d₂ z.2)

lemma principal_linear : IsLinearMap ℝ principal := by poly_fam

variable {u v : Fld Split}

lemma principal_high (hu : DifferentiableAt ℝ u x) (k : Fld (Two HP)) :
    dHigh u k x = principal (parts u x, parts k x) := by
  rw [dHigh, parts_linear linear.Split.I hu, parts_linear linear.Split.U hu,
    parts_linear linear.Split.b hu]
  rfl

lemma diff_ell (hu : DifferentiableAt ℝ u x) :
    DifferentiableAt ℝ (Split.ell ∘ u) x := by
  unfold Function.comp
  poly_fam
  assumption

lemma high_poly (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (t : ℝ) :
    dHigh (u + t • v) (Split.ell ∘ (u + t • v)) x =
      dHigh u (Split.ell ∘ u) x + t • dHigh v (fun y => ell₁ (u y) (v y)) x +
      t^2 • dHigh 0 (Split.ell ∘ v) x := by
  have h : Split.ell ∘ (u + t • v) =
      Split.ell ∘ u + t • (fun y => ell₁ (u y) (v y)) + t^2 • (Split.ell ∘ v) :=
    funext fun _ => ell_poly ..
  have hk : DifferentiableAt ℝ (fun y => ell₁ (u y) (v y)) x := by
    poly_fam <;> assumption
  have h0 : DifferentiableAt ℝ (0 : Fld Split) x := differentiableAt_const _
  rw [principal_high (hu.add (hv.const_smul t)), principal_high hu, principal_high hv,
    principal_high h0, parts_line hu hv, h,
    parts_line ((diff_ell hu).add (hk.const_smul t)) (diff_ell hv),
    parts_line (diff_ell hu) hk, ← principal_linear.map_smul,
    ← principal_linear.map_smul, ← principal_linear.map_add, ← principal_linear.map_add]
  have z : parts (0 : Fld Split) x = 0 := funext fun _ => pd_const _
  simp [z]

lemma T_poly [DivAPI] {u v : Fld Split} {x : V 4} (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) (z : ℝ) :
    T (u + z • v) x =
      T u x + z • linT u v x +
      z^2 • (dHigh 0 (Split.ell ∘ v) x + low₂ (u x) (v x)) +
      z^3 • low₃ (u x) (v x) + z^4 • low₄ (v x) := by
  rw [form (hu.add (hv.const_smul z)), form hu, Pi.add_apply, Pi.smul_apply, low_poly,
    high_poly hu hv]
  unfold linT
  simp only [smul_add]
  abel

/-! ## Coefficient extraction through order two -/

def Coeff (f : ℝ → E) (x y z : E) : Prop :=
  ∃ r : ℝ → E, Continuous r ∧ ∀ t, f t = x + t • (y + t • (z + t • r t))

namespace Coeff
variable {f g : ℝ → E} {a b c a' b' c' : E}

lemma step_zero {f : ℝ → E} (hf : Continuous f) (h : ∀ t, a + t • f t = 0) :
    a = 0 ∧ ∀ t, f t = 0 := by
  have ha : a = 0 := by simpa using h 0
  refine ⟨ha, congrFun (show f = (fun _ => 0) from ?_)⟩
  apply Continuous.ext_on (dense_compl_singleton 0) hf continuous_const
  intro t (ht : t ≠ 0)
  apply smul_right_injective E ht
  simpa [ha] using h t

lemma zero (h : Coeff f a b c) (hf : ∀ t, f t = 0) :
    b = 0 ∧ c = 0 := by
  obtain ⟨r, hr, eqn⟩ := h
  obtain ⟨-, h₁⟩ := step_zero (by fun_prop) (fun t => (eqn t).symm.trans (hf t))
  obtain ⟨hb, h₂⟩ := step_zero (by fun_prop) h₁
  exact ⟨hb, (step_zero hr h₂).1⟩

lemma add (hf : Coeff f a b c) (hg : Coeff g a' b' c') :
    Coeff (fun t => f t + g t) (a+a') (b+b') (c+c') := by
  obtain ⟨r, hr, h⟩ := hf
  obtain ⟨s, hs, k⟩ := hg
  refine ⟨fun t => r t + s t, hr.add hs, fun t => ?_⟩
  dsimp only
  rw [h, k]
  simp only [smul_add]
  abel

lemma linear [FiniteDimensional ℝ E] (hf : Coeff f a b c)
    {L : E → F} (hL : IsLinearMap ℝ L) :
    Coeff (fun t => L (f t)) (L a) (L b) (L c) := by
  obtain ⟨r, hr, h⟩ := hf
  refine ⟨L ∘ r, hL.mk'.toContinuousLinearMap.continuous.comp hr, fun t => ?_⟩
  simp only [h, hL.map_add, hL.map_smul, Function.comp_apply]

lemma bi [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (hf : Coeff f a b c)
    {L : F → E → G} (hL : IsBilinearMap ℝ L)
    {z : ℝ → F} {u v : F} (hz : ∀ t, z t = u + t • v) :
    Coeff (fun t => L (z t) (f t)) (L u a) (L u b + L v a) (L u c + L v b) := by
  obtain ⟨r, hr, h⟩ := hf
  have cont (w : F) : Continuous (fun t => L w (r t)) :=
    (hL.toContinuousBilinearMap w).continuous.comp hr
  refine ⟨fun t => L u (r t) + L v c + t • L v (r t),
    ((cont u).add continuous_const).add (continuous_id'.smul (cont v)), fun t => ?_⟩
  simp only [hz, h, hL.add_left, hL.add_right, hL.smul_left, hL.smul_right, smul_add]
  abel

lemma of_four {d e : E}
    (h : ∀ t, f t = a + t • b + t^2 • c + t^3 • d + t^4 • e) :
    Coeff f a b c := by
  refine ⟨fun t => d + t • e, by fun_prop, fun t => ?_⟩
  dsimp only
  rw [h]
  module

lemma of_three {d : E}
    (h : ∀ t, f t = a + t • b + t^2 • c + t^3 • d) :
    Coeff f a b c := by
  apply of_four (d := d) (e := 0)
  simpa using h

lemma of_two (h : ∀ t, f t = a + t • b + t^2 • c) :
    Coeff f a b c := by
  apply of_three (d := 0)
  simpa using h

end Coeff

/-! ## Coefficients of the current identities -/

lemma current_jet (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    Coeff (fun t => d₃ (parts (fun y => (u y + t • v y).J) x))
      (d₃ (parts (fun y => (u y).J) x))
      (d₃ (parts (fun y => J₁ (u y) (v y)) x))
      (d₃ (parts (fun y => J₂ (u y) (v y)) x)) := by
  refine Coeff.linear ?_ linear.d₃
  refine Coeff.of_three (d := parts (fun y => (v y).J) x) ?_
  intro t
  have h : (fun y => (u y + t • v y).J) =
      (fun y => (u y).J) + t • (fun y => J₁ (u y) (v y)) +
      t^2 • (fun y => J₂ (u y) (v y)) + t^3 • (fun y => (v y).J) :=
    funext fun _ => J_poly ..
  rw [h, parts_line, parts_line, parts_line]
  all_goals poly_fam <;> assumption

def loss (u : Split) (r : Res) : V 4 :=
  connJ u.U u.J + pair22 u.b u.ell + pair13 u.a (r.H + leakF u.a r)

def loss₁ (u v : Split) (r s : Res) : V 4 :=
  (connJ u.U (J₁ u v) + connJ v.U u.J) +
  (pair22 u.b (ell₁ u v) + pair22 v.b u.ell) +
  (pair13 u.a (s.H + (leakF u.a s + leakF v.a r)) + pair13 v.a (r.H + leakF u.a r))

def loss₂ (u v : Split) (r s q : Res) : V 4 :=
  (connJ u.U (J₂ u v) + connJ v.U (J₁ u v)) +
  (pair22 u.b v.ell + pair22 v.b (ell₁ u v)) +
  (pair13 u.a (q.H + (leakF u.a q + leakF v.a s)) +
   pair13 v.a (s.H + (leakF u.a s + leakF v.a r)))

lemma loss_jet (u v : Split) {R : ℝ → Res} {r s q : Res} (h : Coeff R r s q) :
    Coeff (fun t => loss (u + t • v) (R t))
      (loss u r) (loss₁ u v r s) (loss₂ u v r s q) := by
  have he : Coeff (fun t => (u + t • v).ell) u.ell (ell₁ u v) v.ell :=
    .of_two (ell_poly u v)
  have hj : Coeff (fun t => (u + t • v).J) u.J (J₁ u v) (J₂ u v) :=
    .of_three (J_poly u v)
  have hu : ∀ t : ℝ, (u + t • v).U = u.U + t • v.U := fun _ => rfl
  have hb : ∀ t : ℝ, (u + t • v).b = u.b + t • v.b := fun _ => rfl
  have ha : ∀ t : ℝ, (u + t • v).a = u.a + t • v.a := fun _ => rfl
  have corr := (h.linear linear.Res.H).add (h.bi bi.leakF ha)
  exact ((hj.bi bi.connJ hu).add (he.bi bi.pair22 hb)).add (corr.bi bi.pair13 ha)

lemma div_current [DivAPI] (hu : DifferentiableAt ℝ u x) :
    d₃ (parts (fun y => (u y).J) x) + loss (u x) (T u x) = 0 := by
  have z : w13 LorAlg.act (u x).a 0 = 0 := by
    generalize (u x).a = a
    vring
  have h := DivAPI.d_current hu 0
  rw [consError, zero_smul, add_zero, z, smul_zero, add_zero] at h
  rw [loss, ← add_assoc, ← add_assoc, add_eq_zero_iff_eq_neg]
  exact h

def dEll (u : Fld Split) (x : V 4) :=
  d₂ (parts (Split.ell ∘ u) x)

def secondT (u v : Fld Split) (x : V 4) :=
  dHigh 0 (Split.ell ∘ v) x + low₂ (u x) (v x)

lemma loss_coeff [DivAPI] (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    d₃ (parts (fun y => J₁ (u y) (v y)) x) +
      loss₁ (u x) (v x) (T u x) (linT u v x) = 0 ∧
    d₃ (parts (fun y => J₂ (u y) (v y)) x) +
      loss₂ (u x) (v x) (T u x) (linT u v x) (secondT u v x) = 0 := by
  have tjet : Coeff (fun t => T (u + t • v) x) (T u x) (linT u v x) (secondT u v x) :=
    .of_four (T_poly hu hv)
  exact ((current_jet hu hv).add (loss_jet (u x) (v x) tjet)).zero fun t =>
    div_current (hu.add (hv.const_smul t))

lemma d_J₁ [DivAPI] {u v : Fld Split} {x : V 4} (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) :
    d₃ (parts (fun y => J₁ (u y) (v y)) x) =
      leak₁ (u x) (v x) (T u x) (linT u v x) := by
  rw [add_eq_zero_iff_eq_neg.mp (loss_coeff hu hv).1]
  rw [loss₁, leak₁, add_assoc (Res.H _)]
  abel

/-
Compared to the target energy current, J₂ contains a cross current
pairing the background potential with the quadratic kinetic term.
Compared to the target leak, loss₂ contains a derivative pairing
from the H component of secondT. The cancellation leaves just an
exterior derivative on the background potential.
-/

lemma d_J₂ (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    d₃ (parts (fun y => J₂ (u y) (v y)) x) =
      d₃ (parts (fun y => waveCurrent (u y).e (v y).a) x) +
      (pair22 (d₁ (parts (Split.a ∘ u) x)) (v x).ell -
        pair13 (u x).a (dEll v x)) := by
  have ha : DifferentiableAt ℝ (Split.a ∘ u) x :=
    Split.aCL.differentiableAt.comp x hu
  have hw : DifferentiableAt ℝ (fun y => waveCurrent (u y).e (v y).a) x := by
    poly_fam <;> assumption
  have hc : DifferentiableAt ℝ (fun y => JC (v y).e (u y).a (v y).a) x := by
    poly_fam <;> assumption
  have h := parts_add hw hc
  rw [show parts (fun y => J₂ (u y) (v y)) x = _ from h, linear.d₃.map_add]
  exact congrArg (_ + ·) (d_pair12 ha (diff_ell hv))

lemma secondT_F :
    (secondT u v x).F = (low₂ (u x) (v x)).F := by
  have hz : parts (Split.U ∘ (0 : Fld Split)) x = 0 :=
    funext fun _ => pd_const _
  rw [secondT, linear.Res.F.map_add]
  change d₁ _ + _ = _
  rw [hz, linear.d₁.map_zero, zero_add]

lemma secondT_H :
    (secondT u v x).H = dEll v x + (low₂ (u x) (v x)).H := rfl

lemma second_pack (a : Pot) :
    leakF a (secondT u v x) = leakF a (low₂ (u x) (v x)) := by
  unfold leakF
  rw [secondT_F]

lemma energy [DivAPI] {u v : Fld Split} {x : V 4} (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) :
    d₃ (parts (fun y => waveCurrent (u y).e (v y).a) x) =
      leak₂ (u x) (v x) (T u x) (linT u v x) (d₁ (parts (Split.a ∘ u) x)) := by
  have h := (loss_coeff hu hv).2
  rw [d_J₂ hu hv, add_assoc, add_eq_zero_iff_eq_neg] at h
  rw [h, loss₂, secondT_H, second_pack, add_assoc (dEll _ _),
    bi.pair13.add_right, leak₂]
  simp only [add_assoc]
  abel

public theorem makeEngineAPI [DivAPI] : EngineAPI where
  form := form
  ell_poly := ell_poly
  J_poly := J_poly
  low_poly := low_poly
  T_poly := T_poly
  Fb_de := Fb_de
  Fℓ_de := Fℓ_de
  JC_symm := JC_symm
  pair22_kinetic := pair22_kinetic
  pair13_kin := pair13_kin
  d_kinetic := d_kinetic
  d_JC := d_JC
  d_J₁ := d_J₁
  energy := energy

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Tube.EnergyAlg.makeEngineAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.EnergyAlg
