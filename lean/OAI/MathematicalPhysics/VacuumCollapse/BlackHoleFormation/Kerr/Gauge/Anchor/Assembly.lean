module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.Solution
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge.Anchor.API
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge.Anchor.Angular
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.API
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.CartanDiff
import OAI.MathematicalPhysics.VacuumCollapse.VIKerrGaugeAnchorRank
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# The anchor measurement

Apply second-jet compatibility, the rank calculation, and the explicit
global symmetries to obtain homogeneous rigidity, then descend.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology ContDiff Matrix SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastCLM
section
namespace Kerr.Gauge.Anchor
open SmoothBranching SmoothBranching.Extensions
open scoped SmoothBranching.PolyFamily
open SmoothBranching.CEFE Rotations

/-!
## Physical fields in Poincaré notation

The anchor analysis is local to the physical region. We use unrescaled
variables there, simplifying the rank calculation significantly.
-/

section
open Lin

def Good (v : V 4) : Prop := 0 < x v ∧ x v ∈ Model.band

lemma small : ‖(0 : V 4)‖ < 1/100 := by norm_num

variable {v : V 4}

namespace Good
lemma lt (h : Good v) : x v < 2 := Model.band_lt h.2
lemma Ω (h : Good v) : (Model.I v).Ω ≠ 0 := h.1.ne'
lemma Ω' (h : Good v) : (Model.raw 0 v).I.Ω ≠ 0 := h.Ω
lemma vac [Model.Solution] (h : Good v) : RawVac (Model.raw 0) v :=
  Model.rawVac small h.2

lemma rot (h : Good v) (R : Rotation) : Good (R.r4 v) := by
  rw [Good, R.x_r]
  exact h

lemma eventually (h : Good v) : ∀ᶠ v in 𝓝 v, Good v :=
  continuous_x.continuousAt.eventually
    ((lt_mem_nhds h.1).and (Model.isOpen_band.mem_nhds h.2))

lemma cdI (h : Good v) : ContDiffAt ℝ ∞ Model.I v := Model.contDiffAt_I h.lt

end Good

def proj (v : V 4) : TAlg →L[ℝ] PA :=
  ((pproj₂ (Model.I v)).mk' _).toContinuousLinearMap

lemma proj_apply (v : V 4) (w : TAlg) : proj v w = pproj (Model.I v) w := rfl

-- Cf. `contDiffOn_clm_apply`: applications suffice in finite dimensions.

lemma cd_of_apply {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ∞ω}
    {f : E → F →L[ℝ] G} {x : E}
    (h : ∀ b, ContDiffAt ℝ n (fun y => f y b) x) : ContDiffAt ℝ n f x := by
  let ι := Fin (Module.finrank ℝ F)
  let d : F ≃L[ℝ] (ι → ℝ) := .ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  let c := (d.arrowCongr (1 : G ≃L[ℝ] G)).trans (.piRing ι)
  rw [← Function.id_comp f, ← c.symm_comp_self]
  exact c.symm.contDiff.comp_contDiffAt x (contDiffAt_pi.mpr fun i => h _)

lemma Good.cd_proj (h : Good v) : ContDiffAt ℝ ∞ proj v := by
  refine cd_of_apply fun w => ?_
  simp_rw [proj_apply]
  poly_fam [Model.I]
  · exact h.cdI
  · exact h.Ω

/-- The physical coframe-connection form. -/
def B (p v : V 4) : V 4 →L[ℝ] PA :=
  (proj v).comp (((Model.conn_linear p v).mk' _).toContinuousLinearMap)

def dB (v : V 4) : V 4 →L[ℝ] V 4 →L[ℝ] PA := fderiv ℝ (fun p => B p v) 0

lemma B_apply (p v u : V 4) :
    B p v u = pproj (Model.I v) (Model.conn p v u) := rfl

lemma B_e4 (p v) (i) :
    B p v (e4 i) = (pcof (Model.raw p v) i, pconn (Model.raw p v) i) := rfl

lemma B_stationary (p) {w} (h : sp v = sp w) : B p v = B p w := by
  refine ContinuousLinearMap.ext (eq_of_e4 (B p v).isLinear (B p w).isLinear fun i => ?_)
  rw [B_e4, B_e4, Model.raw_eq_of_sp_eq p h]

lemma path_rule {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {γ : ℝ → E} {x y}
    (h : DifferentiableAt ℝ f x) (h₀ : γ 0 = x) (d : HasDerivAt γ y 0) :
    HasDerivAt (fun t => f (γ t)) (fderiv ℝ f x y) 0 := by
  subst x
  exact h.hasFDerivAt.comp_hasDerivAt 0 d

lemma line (p : V 4) : HasDerivAt (fun t : ℝ => t • p) p 0 := by
  simpa using (hasDerivAt_id' (0 : ℝ)).smul_const p

namespace Good

lemma joint (h : Good v) :
    ContDiffAt ℝ ∞ (Function.uncurry fun z p => B p z) (v, 0) := by
  have r : Model.Safe Prod.snd Prod.fst (v, 0) :=
    ⟨⟨contDiffAt_snd, contDiffAt_fst, h.lt⟩, small, h.2⟩
  exact cd_of_apply fun u =>
    (h.cd_proj.comp (g := proj) (v, (0 : V 4)) contDiffAt_fst).clm_apply (r.cconn u)

lemma cdB (h : Good v) : ContDiffAt ℝ ∞ (B 0) v :=
  h.joint.comp v (contDiffAt_id.prodMk contDiffAt_const)

lemma diffB (h : Good v) : DifferentiableAt ℝ (B 0) v := h.cdB.differentiableAt (by simp)

lemma cd_dB (h : Good v) : ContDiffAt ℝ ∞ dB v :=
  h.joint.fderiv contDiffAt_const (by simp)

lemma hasDeriv (h : Good v) (p u) : HasDerivAt (fun t : ℝ => B (t • p) v u) (dB v p u) 0 := by
  have r : DifferentiableAt ℝ (fun p => B p v) 0 :=
    (h.joint.comp 0 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  exact ((ContinuousLinearMap.apply ℝ PA) u).hasFDerivAt.comp_hasDerivAt 0
    (path_rule r (zero_smul ℝ p) (line p))

lemma dB_e4 (h : Good v) (p) (i) :
    dB v p (e4 i) = proj v (Model.derA v p i) := by
  have r : Model.Safe id (fun _ => v) 0 :=
    ⟨⟨contDiffAt_id, contDiffAt_const, h.lt⟩, small, h.2⟩
  have d : DifferentiableAt ℝ (fun p => (Model.raw p v).A) 0 :=
    (r.craw.differentiableAt (by simp)).snd.fst
  let L := (proj v).comp (ContinuousLinearMap.proj (φ := fun _ => TAlg) i)
  exact (h.hasDeriv p (e4 i)).unique
    (L.hasFDerivAt.comp_hasDerivAt 0 (path_rule d (zero_smul ℝ p) (line p)))

lemma B_r_all (h : Good v) (R : Rotation) (p u) :
    B (R.r4 p) (R.r4 v) (R.r4 u) = R.rp (B p v u) :=
  R.pconn_r p v u h.lt

lemma B_r (h : Good v) (R : Rotation) (u) :
    B 0 (R.r4 v) (R.r4 u) = R.rp (B 0 v u) := by
  simpa only [map_zero] using h.B_r_all R 0 u

lemma dB_r (h : Good v) (R : Rotation) (p u) :
    dB (R.r4 v) (R.r4 p) (R.r4 u) = R.rp (dB v p u) := by
  apply ((h.rot R).hasDeriv _ _).unique
  simp_rw [← map_smul, h.B_r_all]
  exact R.rp.hasFDerivAt.comp_hasDerivAt 0 (h.hasDeriv p u)

end Good

def W (v : V 4) : Two LorAlg := pweyl (Model.raw 0 v)

lemma Good.W_apply (h : Good v) (u w) :
    on₂ (W v) u w = x v ^ 3 • Model.psi 0 v (skew u w) := by
  rw [W, pweyl, on₂₁_smul, Model.raw_I, Model.I_Ω, Model.on₂_weyl_raw small h.2]

lemma Good.W_r (h : Good v) (R : Rotation) (u w) :
    on₂ (W (R.r4 v)) (R.r4 u) (R.r4 w) = R.rl (on₂ (W v) u w) := by
  have e := R.psi_r 0 v (skew u w)
  rw [map_zero] at e
  rw [(h.rot R).W_apply, R.skew_r, e, R.x_r, h.W_apply, map_smul]

lemma Good.cdW (h : Good v) : ContDiffAt ℝ ∞ W v := by
  unfold W
  poly_fam [Model.raw]
  · exact Model.contDiffAt_raw small h.2
  · exact Model.det_raw small h.2

def pkAux (S : Two LorAlg) (b c : PA) : PA := pbr b c + (0, on₂ S c.1 b.1)

def pk (v : V 4) : PA →L[ℝ] PA →L[ℝ] PA :=
  let h : IsBilinearMap ℝ (pkAux (W v)) := by poly_fam
  (LinearMap.toContinuousLinearMap.toLinearMap.comp h.toLinearMap).toContinuousLinearMap

lemma pk_apply (v b c) : pk v b c = pbr b c + (0, on₂ (W v) c.1 b.1) := rfl

lemma pk_e4 (v) (i) (w) :
    pk v (B 0 v (e4 i)) w = pkconn (Model.raw 0 v) i w := by
  rw [pk_apply, B_e4, pbr, Prod.mk_add_mk, add_zero]
  rfl

lemma pk_vert (v b s) : pk v b (vertical s) = -rotor s b := by
  rw [pk_apply, pbr_anti, pbr_vertical, show (vertical s).1 = 0 from rfl,
    on₂₂_zero, Prod.mk_zero_zero, add_zero]

lemma Good.cd_pk (h : Good v) : ContDiffAt ℝ ∞ pk v := by
  refine cd_of_apply fun b => cd_of_apply fun c => ?_
  change ContDiffAt ℝ ∞ (fun v => pkAux (W v) b c) _
  poly_fam [W]; exact h.cdW

lemma Good.pk_r (h : Good v) (R : Rotation) (b c) :
    pk (R.r4 v) (R.rp b) (R.rp c) = R.rp (pk v b c) := by
  rw [pk_apply, pbr_r, pk_apply, map_add]
  simp only [Rotation.rp_apply, h.W_r, map_zero]

end

/-!
## Global Killing fields from model symmetries

Lift rotation and time symmetry to parallel sections of the Killing
connection.
-/

section

variable (a : ℝ) (s : V 3)

def X (v : V 4) := a • e4 0 + rot4 s v
def killP (v : V 4) := B 0 v (X a s v) + vertical s
def kill (v : V 4) := plift (Model.I v) (killP a s v)

variable {v : V 4}

lemma cdX : ContDiffAt ℝ ∞ (X a s) v :=
  contDiffAt_const.add (rot4 s).contDiff.contDiffAt

lemma pdX (i : Fin 4) : pd i (X a s) v = rot4 s (e4 i) := by
  unfold X; rw [pd_const_add, pd_clm, e4]

lemma cd_killP (h : Good v) : ContDiffAt ℝ ∞ (killP a s) v :=
  (h.cdB.clm_apply (cdX a s)).add contDiffAt_const

lemma cd_kill (h : Good v) : ContDiffAt ℝ ∞ (kill a s) v := by
  unfold kill
  poly_fam [Model.I, killP]
  · exact h.cdI
  · exact cd_killP a s h
  · exact h.Ω

lemma equiv_B (h : Good v) (u : V 4) :
    fderiv ℝ (B 0) v (X a s v) u + B 0 v (rot4 s u) = rotor s (B 0 v u) := by
  obtain ⟨g, hg⟩ := rotations s
  let γ (t : ℝ) := t • (a • e4 0) + (g t).r4 v
  have start : γ 0 = v := by simp only [γ, zero_smul, hg.start4, zero_add]
  have deriv : HasDerivAt γ (X a s v) 0 := (line _).add (hg.deriv4 v)
  have path (t) : B 0 (γ t) ((g t).r4 u) = (g t).rp (B 0 v u) := by
    have p : sp (γ t) = sp ((g t).r4 v) := by
      simp only [γ, sp_add, sp_smul, e4, sp_single_zero, smul_zero, zero_add]
    rw [B_stationary 0 p, h.B_r]
  have d := (path_rule h.diffB start deriv).clm_apply (hg.deriv4 u)
  simp only [path, hg.start4, start] at d
  exact d.unique (hg.derivP _)

lemma pd_components (h : Good v) (i j) :
    pd i (B 0) v (e4 j) =
      (pd i (fun v => pcof (Model.raw 0 v) j) v, pd i (fun v => pconn (Model.raw 0 v) j) v) := by
  let L := ContinuousLinearMap.apply ℝ PA (e4 j)
  refine Prod.ext ?_ ?_
  · exact (pd_clm_comp ((ContinuousLinearMap.fst ..).comp L) h.diffB).symm
  · exact (pd_clm_comp ((ContinuousLinearMap.snd ..).comp L) h.diffB).symm

variable [CartanAPI] [Model.Solution]

lemma curvature (h : Good v) (i : Fin 4) (u : V 4) :
    pd i (B 0) v u + pk v (B 0 v (e4 i)) (B 0 v u) =
      fderiv ℝ (B 0) v u (e4 i) := by
  refine eq_of_e4
    ((pd i (B 0) v) + (pk v (B 0 v (e4 i))).comp (B 0 v)).isLinear
    ((fderiv ℝ (B 0) v).flip (e4 i)).isLinear (fun j => ?_) u
  change pd i (B 0) v (e4 j) + pk v (B 0 v (e4 i)) (B 0 v (e4 j)) = pd j (B 0) v (e4 i)
  simp only [pd_components h, pk_apply, B_e4, pbr, W, Prod.mk_add_mk, add_zero, Prod.mk.injEq]
  constructor
  · rw [← add_sub_assoc, CartanAPI.ptorsion h.vac h.Ω', add_sub_cancel_right]
  · rw [on₂_flip, ← CartanAPI.pcurvature h.vac h.Ω']
    abel

lemma parP (h : Good v) (i : Fin 4) :
    pd i (killP a s) v + pkconn (Model.raw 0 v) i (killP a s v) = 0 := by
  unfold killP
  have dx := (cdX (v := v) a s).differentiableAt (by simp)
  rw [pd_add_const, pd_clm_apply h.diffB dx, pdX, ← pk_e4, map_add, pk_vert,
    ← equiv_B a s h, ← curvature h]
  abel

lemma par (h : Good v) (i : Fin 4) : connPd Model.K i (kill a s) v = 0 := by
  have diff := (cd_kill a s h).differentiableAt (by simp)
  have stab : ∀ᶠ w in 𝓝 v, (kill a s w).act (Model.raw 0 w).I = 0 :=
    h.eventually.mono fun _ hw => plift_act hw.Ω' _
  have e : (fun w => pproj (Model.raw 0 w).I (kill a s w)) =ᶠ[𝓝 v] killP a s :=
    h.eventually.mono fun _ hw => pproj_plift hw.Ω' _
  have z : pproj (Model.raw 0 v).I (connPd (kconn ∘ Model.raw 0) i (kill a s) v) = 0 := by
    rw [CartanAPI.pproj_conn h.vac h.Ω' diff stab.self_of_nhds, connPd, e.pd_eq, e.eq_of_nhds]
    exact parP a s h i
  exact (plift_pproj h.Ω' (CartanAPI.connPd_stab h.vac diff stab)).symm.trans
    ((congrArg _ z).trans (Lin.plift₂_zero _))

lemma kill_killing : Killing (kill a s) where
  stationary h := by
    unfold kill killP X
    simp only [rot4_apply, Model.I_eq_of_sp_eq h, B_stationary 0 h, h]
  cd hx hb := cd_kill a s ⟨hx, hb⟩
  stab hx hb := plift_act (Good.Ω ⟨hx, hb⟩) _
  par hx hb := par a s ⟨hx, hb⟩

end

/-!
## Angular operator for the model

In physical variables the angular operator consists of the Killing
connection with an additional term, the parametric derivative of the
model. Finite rotation covariance implies infinitesimal covariance by
differentiating.
-/

section
open scoped SmoothBranching.VRing

def drift (v : V 4) (g : Fiber) : V 4 →L[ℝ] PA :=
  ((pk v).flip g.2).comp (B 0 v) + dB v g.1

lemma drift_apply (v g u) : drift v g u = pk v (B 0 v u) g.2 + dB v g.1 u := by
  simp only [drift, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]

def act (s : V 3) : Fiber →L[ℝ] Fiber := (rot4 s).prodMap (rotor s)

lemma act_apply (s g) : act s g = (rot4 s g.1, rotor s g.2) := rfl

lemma act_add (s t g) : act (s+t) g = act s g + act t g := by vring
lemma act_smul (a : ℝ) (s g) : act (a • s) g = a • act s g := by vring

lemma rot4_add (s t v) : rot4 (s+t) v = rot4 s v + rot4 t v := by vring
lemma rot4_smul (a : ℝ) (s v) : rot4 (a • s) v = a • rot4 s v := by vring

def Caux (v : V 4) (s : V 3) (g : Fiber) : Fiber :=
  act s g + ContinuousLinearMap.inr ℝ _ _ (drift v g (rot4 s v))

lemma Caux_bil (v) : IsBilinearMap ℝ (Caux v) := by
  unfold Caux
  constructor
  · intros; rw [act_add, rot4_add, map_add, map_add, add_add_add_comm]
  · intros; rw [act_smul, rot4_smul, map_smul, map_smul, smul_add]
  · intros
    simp only [drift_apply, Prod.snd_add, Prod.fst_add, map_add, add_apply]
    abel
  · intros
    simp only [drift_apply, Prod.smul_snd, Prod.smul_fst, map_smul,
      smul_apply, ← smul_add]

def C (y : V 3) : V 3 →L[ℝ] Fiber →L[ℝ] Fiber :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp
    (Caux_bil (tx 0 y)).toLinearMap).toContinuousLinearMap

lemma C_apply (y s g) :
    C y s g = act s g + (0, drift (tx 0 y) g (rot4 s (tx 0 y))) := rfl

def A : Angular (V 3) (V 3) Fiber where
  br s t := s ⨯₃ t
  rot := rot
  act := act
  rot_br _ _ _ := by vring
  act_br _ _ _ := by vring
  C s y := C y s

variable {y : V 3}

lemma cd_tx : ContDiffAt ℝ ∞ (tx 0) y := contDiffAt_const.tx contDiffAt_id

lemma cdC (h : Good (tx 0 y)) : ContDiffAt ℝ ∞ C y := by
  refine cd_of_apply fun s => cd_of_apply fun g => ?_
  simp only [C_apply, drift_apply]
  have r := (rot4 s).contDiff.comp_contDiffAt y cd_tx
  refine contDiffAt_const.add (contDiffAt_const.prodMk (ContDiffAt.add ?_ ?_))
  · exact ((h.cd_pk.comp y cd_tx).clm_apply ((h.cdB.comp y cd_tx).clm_apply r)).clm_apply
      contDiffAt_const
  · exact ((h.cd_dB.comp y cd_tx).clm_apply contDiffAt_const).clm_apply r

def rf (R : Rotation) (g : Fiber) : Fiber := (R.r4 g.1, R.rp g.2)

lemma C_r (h : Good (tx 0 y)) (R : Rotation) (t g) :
    C (R.r y) (R.r t) (rf R g) = rf R (C y t g) := by
  simp only [C_apply, rf, act_apply, drift_apply, R.rot4_r, R.rotor_r, R.tx_r,
    h.B_r, h.pk_r, h.dB_r, Prod.mk_add_mk, add_zero, map_add]

lemma C_equiv (h : Good (tx 0 y)) (s t g) :
    fderiv ℝ (fun y => C y t g) y (rot s y) =
      act s (C y t g) - C y t (act s g) - C y (s ⨯₃ t) g := by
  obtain ⟨R, o⟩ := rotations s
  have start : rf (R 0) g = g := Prod.ext (o.start4 _) (o.startP _)
  have deriv (g) : HasDerivAt (fun z => rf (R z) g) (act s g) 0 :=
    (o.deriv4 _).prodMk (o.derivP _)
  have d := (cdC h).differentiableAt (by simp)
  have p := ((path_rule d (o.start y) (o.deriv y)).clm_apply (o.deriv t)).clm_apply (deriv g)
  simp only [C_r h, o.start, start, add_apply] at p
  have e := p.unique (deriv _)
  rw [← e, add_sub_cancel_right, add_sub_cancel_right]
  let L := (ContinuousLinearMap.apply ℝ Fiber g).comp (ContinuousLinearMap.apply ℝ _ t)
  exact DFunLike.congr_fun (L.hasFDerivAt.comp y d.hasFDerivAt).fderiv (rot s y)

lemma AC : A.C = fun s y => C y s := rfl
lemma Abr : A.br = fun s t => s ⨯₃ t := rfl
lemma Aact : A.act = act := rfl
lemma Arot : A.rot = rot := rfl

lemma goodAt (h : Good (tx 0 y)) : A.GoodAt y where
  reg t := ((cdC h).of_le (by decide : (2 : ℕ∞ω) ≤ ∞)).clm_apply (contDiffAt_const (c := t))
  anti s t g := by
    simp only [AC, Abr]
    rw [← cross_anticomm, map_neg, neg_apply]
  equiv := by
    simp only [AC, Abr, Aact, Arot]
    exact C_equiv h

end

/-! ## The anchor measurement -/

lemma good : Good (tx 0 y0) := by
  rw [Good, x_y0]
  norm_num [Model.band]

lemma eventual : ∀ᶠ y in 𝓝 y0, Good (tx 0 y) :=
  cd_tx.continuousAt.eventually good.eventually

lemma good0 : Good v0 := good

/-! ## Mode equation in physical variables -/

def coeff : (V 3 →L[ℝ] TAlg) ≃L[ℝ] (Fin 3 → TAlg) := .piRing _

lemma coeff_single (a) (i) : coeff.symm a (Pi.single i 1) = a i :=
  congrFun (coeff.apply_symm_apply a) i

def spatial : V 3 →L[ℝ] V 4 :=
  (txCLE 3).toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ _ _)

lemma from_basis {f : V 3 →L[ℝ] PA} {b : V 4 →L[ℝ] PA} {π : TAlg →L[ℝ] PA}
    {a : Fin 3 → TAlg}
    (h : ∀ i, f (Pi.single i 1) + b (e4 i.succ) = π (a i)) (u) :
    f u + b (tx 0 u) = π (coeff.symm a u) := by
  have e : f + b.comp spatial = π.comp (coeff.symm a) := by
    let L : (V 3 →L[ℝ] PA) ≃L[ℝ] (Fin 3 → PA) := .piRing _
    refine L.injective (funext fun i => ?_)
    change f (Pi.single i 1) + b (tx 0 (Pi.single i 1)) = π (coeff.symm a (Pi.single i 1))
    rw [tx_single_succ, coeff_single]
    exact h i
  exact DFunLike.congr_fun e u

def phys (z : V 3 → TAlg) (y : V 3) : PA := proj (tx 0 y) (z y)

def field (p : V 4) (z : V 3 → TAlg) (y : V 3) : Fiber := (p, phys z y)

variable {α : V 3 → Fin 3 → TAlg} {p : V 4} {z : V 3 → TAlg} {y : V 3}

lemma cd_phys (g : Good (tx 0 y)) (cz : ContDiffAt ℝ 2 z y) :
    ContDiffAt ℝ 2 (phys z) y :=
  ((g.cd_proj.comp y cd_tx).of_le (by decide)).clm_apply cz

lemma cd_field (h : Mode α p z) : ContDiffAt ℝ 2 (field p z) y0 :=
  contDiffAt_const.prodMk (cd_phys good h.cd_z)

section
variable [CartanAPI] [Model.Solution]

lemma pd_phys (g : Good (tx 0 y)) (d : DifferentiableAt ℝ z y)
    (hz : (z y).act (Model.I (tx 0 y)) = 0) (i) :
    proj (tx 0 y) (pd i z y + Model.K (tx 0 y) i.succ (z y)) =
      pd i (phys z) y + pkconn (Model.raw 0 (tx 0 y)) i.succ (phys z y) := by
  let f (v : V 4) := z (sp v)
  have d1 : DifferentiableAt ℝ f (tx 0 y) := d.comp (tx 0 y) (spCLM 3).differentiableAt
  have d2 := (g.cd_proj.differentiableAt (by simp)).clm_apply d1
  have a : pd i z y = _ := pd_tx_right d1 i
  have b : pd i (phys z) y = _ := pd_tx_right d2 i
  rw [a, b]
  have k := CartanAPI.pproj_conn g.vac g.Ω' d1 hz i.succ
  simpa only [phys, proj_apply, connPd, Model.raw_I, f, sp_tx, Function.comp_apply, Model.K] using k

lemma Q_eq (h : Mode α p z) (s : V 3) :
    A.Q s (field p z) =ᶠ[𝓝 y0]
      fun y => (0, proj (tx 0 y) (coeff.symm (α y) (rot s y))) := by
  filter_upwards [eventual, h.cd_z.eventually (by simp), h.stab, h.eqn]
    with y g cz hz eqn
  have e (u) :
      fderiv ℝ (phys z) y u + drift (tx 0 y) (field p z y) (tx 0 u) =
      proj (tx 0 y) (coeff.symm (α y) u) := by
    refine from_basis (fun i => ?_) u
    rw [eqn, map_add, pd_phys g (cz.differentiableAt two_ne_zero) hz,
      field, drift_apply, pk_e4, g.dB_e4, add_assoc]
    rfl
  have d := (cd_phys g cz).differentiableAt two_ne_zero
  have df (u) : fderiv ℝ (field p z) y u = (0, fderiv ℝ (phys z) y u) :=
    DFunLike.congr_fun ((hasFDerivAt_const p y).prodMk d.hasFDerivAt).fderiv u
  simp only [Angular.Q, Angular.P, AC, Aact, Arot]
  rw [df, C_apply, ← add_assoc, sub_add_cancel, Prod.mk_add_mk, add_zero, ← e]
  rw [rot4_apply, rot_apply, sp_tx]

end

lemma app_flat {X E F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : X} {n : ℕ} {c : X → E →L[ℝ] F} {f : X → E} (k : ContDiffAt ℝ n c x)
    (h : Flat n f x) : Flat n (fun x => c x (f x)) x :=
  ⟨k.clm_apply h.reg, le_antisymm ((jnorm_clm_apply k h.reg).trans_eq
    (by rw [h.zero, mul_zero])) (jnorm_nonneg ..)⟩

lemma flat [CartanAPI] [Model.Solution] (h : Mode α p z) (j : jnorm 2 α y0 = 0) (s : V 3) :
    Flat 2 (A.Q s (field p z)) y0 := by
  have a : Flat 2 α y0 := ⟨by norm_num; exact h.cd, j⟩
  have b := (a.map coeff.symm.toContinuousLinearMap).app (rot s).contDiff.contDiffAt
  have c := app_flat ((good.cd_proj.comp y0 cd_tx).of_le (by decide)) b
  exact (c.map (ContinuousLinearMap.inr ℝ (V 4) PA)).congr (Q_eq h s)

/-! ## Identification with rank calculation -/

lemma B0 (s) : B 0 v0 (rot4 s v0) = Table.rotVal s := Table.rotVal_eq s

lemma dB0 (s p) : dB v0 p (rot4 s v0) = Table.rotDer s p :=
  (good0.hasDeriv p (rot4 s v0)).unique (Table.rotDer_eq s p)

lemma C0 (s g) : A.C s y0 g = Table.C s g := by
  change C y0 s g = _
  rw [C_apply, act_apply, Prod.mk_add_mk, add_zero, ← v0,
    drift_apply, pk_apply, B0, good0.W_apply, Table.weyl_eq, dB0, Table.C]

lemma R0 (s t g) : A.R s t y0 g = Table.R s t g := by
  simp only [Angular.R, C0]; rfl

lemma kill0 (a s) : killP a s v0 = a • Table.time + Table.rotVal s + vertical s := by
  rw [killP, X, map_add, map_smul, B0, B_apply, Table.time_eq]

variable [CartanAPI] [Model.Solution]

lemma compat (h : Mode α p z) (j : jnorm 2 α y0 = 0) :
    ∃ a s, field p z y0 = (0, killP a s v0) := by
  simp only [kill0]
  apply Table.kernel
  · intro s t
    rw [← R0]
    exact A.compat s t (goodAt good) (cd_field h) (fun k => (flat h j k).mono (by decide))
  · intro s t k
    rw [← R0, ← C0]
    exact A.compat_C s t k (eventual.mono fun _ => goodAt) (cd_field h) (flat h j)

public theorem exists_api : Nonempty API := by
  apply descend
  intro α p z h j
  obtain ⟨a, s, e⟩ := compat h j
  refine ⟨congrArg Prod.fst e, kill a s, kill_killing a s, ?_⟩
  exact (plift_pproj good.Ω h.stab.self_of_nhds).symm.trans
    (congrArg (plift _) (congrArg Prod.snd e))

@[expose, instance_reducible] public def api : API := Classical.choice exists_api

end Kerr.Gauge.Anchor
end

public section
namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.Kerr.Gauge.Anchor.api
end Assembly.Main

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
