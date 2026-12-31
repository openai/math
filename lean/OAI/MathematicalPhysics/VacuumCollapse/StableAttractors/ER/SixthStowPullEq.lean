module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPull
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLinear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTapeFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorNaturality -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinFieldAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLocality

-- internal

/-!
# Naturality of the local operator (V E1)

These results concern a local diffeomorphism germ. No global assumptions.
All hold even for nonintegrable scale-gradient slot `z`, unless specified.

Strategy: evaluate Einstein via local scalar potential matching z
and the symmetric part of its derivative at the point (a condition
preserved under pullback); lower-order operations only need the value
of z. This allows naturality of the geometric quantities to apply.
For C we use the Christoffel transformation in this way. Finally
linearize at fixed settings by differentiating the identities.

* `B_pull` (previous file)
* `C_pull`, `J_pull`, `stress_pull`
* `F_pull` assumes the time covector is preserved, for the acceleration
  normalization. For general maps use `stress_pull` or `reduce_pull`.
* Auxiliary C-wave and (in the integrable case) X-wave, with
  normalization (`cF_pull`, `xF_pull`) and without.
* Also at the linearized level (in particular `linC_pull`, `linF_pull`).

For coherence this packages some more naturality than needed for A–C.
See [V] E1 for the operators.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER

open scoped Accelerate FastAdditive
set_option autoImplicit false

public section
noncomputable section

variable {φ v : VecF} {g : TenF} {A : AuxF} {Γ : ConnF} {s : Frozen}
  {x : X 4} {k : ℕ∞}

/-! ## Regularity -/

lemma cAt_pullVec (hφ : CAt (k + 1) φ x) (hj : (jac φ x).det ≠ 0)
    (hv : CAt k v (φ x)) : CAt k (pullVec φ v) x := /-impl-/
  ((jac_reg hφ).matInv hj).mv (hv.chain (hφ.lower le_self_add))

lemma cAt_pullTen (hφ : CAt (k + 1) φ x) (hg : CAt k g (φ x)) :
    CAt k (pullTen φ g) x := /-impl-/
  ((hg.tensor.chain (hφ.lower le_self_add)).pull (jac_reg hφ)).pack

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : E → X 4} {z : E}

lemma cAt_pullConn_param (hφ : CAt (k+2) φ (p z)) (hj : (jac φ (p z)).det ≠ 0)
    (hp : CAt k p z) {Γ : E → Four (Ten ℝ)} (hΓ : CAt k Γ z) :
    CAt k (fun y => pullConn φ (fun _ => Γ y) (p y)) z := /-impl-/ by
  have h1 := (jac_reg (hφ.lower (by gcongr; decide))).chain hp
  have h2 i j := (hφ.pds [i, j] le_rfl).chain hp
  have h3 := CAt.pi_iff.mp hΓ
  refine CAt.pi_iff.mpr fun m => CAt.pack (CAt.mat_iff.mpr fun i j =>
    ContDiffAt.sum fun a _ => ?_)
  exact ((h1.matInv hj).entry m a).mul
    ((((h3 a).unpack.pull h1).entry i j).add (CAt.pi_iff.mp (h2 i j) a))

lemma cAt_aux_param_iff {A : E → Aux ℝ} {x : E} :
    CAt k A x ↔ CAt k (Raw.z ∘ A) x ∧ CAt k (Raw.conn ∘ A) x ∧
      CAt k (Raw.T ∘ A) x ∧ CAt k (Raw.b ∘ A) x := /-impl-/ by
  simp only [CAt.pi_iff]
  constructor
  · exact fun h =>
      ⟨fun i => h (.z i), fun i j => h (.conn i j), fun i => h (.T i), fun i => h (.b i)⟩
  · rintro ⟨z, c, t, b⟩ (_ | _ | _ | _)
    · exact z _
    · exact c _ _
    · exact t _
    · exact b _

lemma cAt_pullAux_param (hφ : CAt (k+2) φ (p z)) (hj : (jac φ (p z)).det ≠ 0)
    (hp : CAt k p z) {A : E → Aux ℝ} (hA : CAt k A z) :
    CAt k (fun y => pullAux φ (fun _ => A y) (p y)) z := /-impl-/ by
  have h1 := (jac_reg (hφ.lower (by gcongr; decide))).chain hp
  obtain ⟨hz, c, t, b⟩ := cAt_aux_param_iff.mp hA
  exact cAt_aux_param_iff.mpr
    ⟨h1.tp.mv hz, cAt_pullConn_param hφ hj hp c, (h1.matInv hj).mv t, h1.tp.mv b⟩

end

lemma cAt_pullConn (hφ : CAt (k + 2) φ x) (hj : (jac φ x).det ≠ 0)
    (hΓ : CAt k Γ (φ x)) : CAt k (pullConn φ Γ) x := /-impl-/
  cAt_pullConn_param (p := id) hφ hj contDiffAt_id (hΓ.chain (hφ.lower le_self_add))

lemma cAt_aux_iff :
    CAt k A x ↔ CAt k (Raw.z ∘ A) x ∧ CAt k (Raw.conn ∘ A) x ∧
      CAt k (Raw.T ∘ A) x ∧ CAt k (Raw.b ∘ A) x := /-impl-/
  cAt_aux_param_iff

lemma cAt_pullAux (hφ : CAt (k + 2) φ x) (hj : (jac φ x).det ≠ 0)
    (hA : CAt k A (φ x)) : CAt k (pullAux φ A) x := /-impl-/
  cAt_pullAux_param (p := id) hφ hj contDiffAt_id (hA.chain (hφ.lower le_self_add))

/-! ## Potential for the scale slot -/

open Filter Topology
variable {l : ScalF}

-- begin internal

/-- Primitive at the point realizes an arbitrary symmetric covector jet. -/
private lemma primitive (x z : X 4) (m : Mat 4) (hm : m.Symm) :
    ∃ l : ScalF, CAt 2 l x ∧ grad4 l x = z ∧ hes4 l x = m := by
  let t : Tape (Fin 4) ℝ 2 := fun
    | ⟨[i], _⟩ => z i
    | ⟨[i, j], _⟩ => m i j
    | _ => 0
  have ht : t.Symm := by
    rintro ⟨w, _⟩ ⟨w', hw⟩ (hp : w.Perm w')
    match w' with
    | [] => obtain rfl := hp.eq_nil; rfl
    | [_] => obtain rfl := List.perm_singleton.mp hp; rfl
    | [i, j] =>
      rcases List.perm_pair.mp hp with rfl | rfl
      · rfl
      · exact hm j i
    | _ :: _ :: _ :: _ => simp at hw
  have h := Tape.tape_evalAt ht x
  refine ⟨t.evalAt x, t.cAt_evalAt x x, ?_, ?_⟩
  · exact funext fun i => congrFun h ⟨[i], by simp⟩
  · exact funext fun i => funext fun j => congrFun h ⟨[i, j], by simp⟩

private abbrev Z (s : Frozen) := Raw.z ∘ s.a

private structure Potential (s : Frozen) (x : X 4) (l : ScalF) : Prop where
  reg : CAt 2 l x
  eq : Z s x = grad4 l x

private structure StrongPotential (s : Frozen) (x : X 4) (l : ScalF) : Prop
    extends Potential s x l where
  aux : CAt 1 s.a x
  sym : pack (grad4 (Z s) x) = pack (grad4 (grad4 l) x)

private lemma potential (s : Frozen) (x : X 4) : ∃ l, Potential s x l := by
  obtain ⟨_, h, e, _⟩ := primitive x (Z s x) _ (unpack_symm 0)
  exact ⟨_, h, e.symm⟩

private lemma grad_hes (h : CAt 2 l x) : grad4 (grad4 l) x = hes4 l x :=
  funext fun i => funext fun j => (pd_apply i (grad4_cAt (k := 1) h).diff1 j).symm

private lemma strong_potential (hs : CAt 1 s.a x) : ∃ l, StrongPotential s x l := by
  obtain ⟨_, h, e, f⟩ := primitive x (Z s x) _ (unpack_symm (pack (grad4 (Z s) x)))
  exact ⟨_, ⟨h, e.symm⟩, hs, by rw [grad_hes h, f, pack_unpack]⟩

private lemma pull_z (φ : VecF) (s : Frozen) :
    Z (pullFrozen φ s) = pullCov φ (Z s) := rfl

private lemma grad_germ (hφ : CAt 2 φ x) (hl : CAt 2 l (φ x)) :
    pullCov φ (grad4 l) =ᶠ[𝓝 x] grad4 (l ∘ φ) := by
  filter_upwards [hφ.ev (by decide), hφ.continuousAt.eventually (hl.ev (by decide))]
    with y fy ly
  exact (pull_cov_grad (fy.diff (by decide)) (ly.diff (by decide))).symm

private lemma Potential.pull (u : Potential s (φ x) l) (hφ : CAt 2 φ x) :
    Potential (pullFrozen φ s) x (l ∘ φ) :=
  ⟨u.reg.chain hφ, by
    rw [pull_z, ← (grad_germ hφ u.reg).self_of_nhds]
    unfold pullCov
    rw [u.eq]⟩

private lemma StrongPotential.pull (u : StrongPotential s (φ x) l)
    (hφ : CAt 3 φ x) (hj : (jac φ x).det ≠ 0) :
    StrongPotential (pullFrozen φ s) x (l ∘ φ) := by
  have h₂ := hφ.lower (by decide : (2 : ℕ∞) ≤ 3)
  have v' := u.toPotential.pull h₂
  refine ⟨v', cAt_pullAux hφ hj u.aux, ?_⟩
  have e : symGrad (pullConn φ 0) (Z (pullFrozen φ s)) x =
      symGrad (pullConn φ 0) (grad4 (l ∘ φ)) x := by
    rw [pull_z, ← symGrad_congr rfl (grad_germ h₂ u.reg), symGrad_pull (v := Z s) h₂ hj
      ((cAt_aux_iff.mp u.aux).1), symGrad_pull h₂ hj (grad4_cAt u.reg)]
    rw [symGrad, symGrad, u.eq, u.sym]
  rw [symGrad, symGrad, v'.eq] at e
  exact sub_left_inj.mp e

private abbrev metric (l : ScalF) (g : TenF) := tensor (physical l g)

private lemma metric_pull (φ : VecF) (l : ScalF) (g : TenF) :
    metric (l ∘ φ) (pullTen φ g) = pullMetric φ (metric l g) := by
  funext y
  rw [metric, pullMetric, tensor, physical, unpack_smul, pullTen_eq, unpack_pullSym,
    metric, tensor, physical, unpack_smul, Mat.smul_pull]
  rfl

private lemma pull_det (hj : (jac φ x).det ≠ 0)
    (hd : (tensor g (φ x)).det ≠ 0) : (tensor (pullTen φ g) x).det ≠ 0 := by
  rw [tensor_pullTen, Mat.det_pull]
  exact mul_ne_zero hd (pow_ne_zero _ hj)

private lemma jac_ne (hφ : CAt 2 φ x) (hj : (jac φ x).det ≠ 0) :
    ∀ᶠ y in 𝓝 x, (jac φ y).det ≠ 0 :=
  (jac_reg (k := 1) hφ).det.continuousAt.eventually_ne hj

/-! ## Christoffels through stress

For C we use only the connection transformation and
the algebraic readout of the C operator from a connection trace. -/

private abbrev gam (s : Frozen) (g : TenF) (y : X 4) :=
  Raw.gamma (invTen (g y)) (Raw.physD (g y) (grad4 g y) (Z s y))

private lemma Potential.gam_eq (u : Potential s x l) (hg : CAt 1 g x)
    (hd : (tensor g x).det ≠ 0) (i) :
    unpack (gam s g x i) = christ (metric l g) x i := by
  rw [gam, u.eq]
  exact unpack_gammaPhys hg hd (u.reg.lower (by decide)) i

private lemma gam_pull (hφ : CAt 2 φ x) (hj : (jac φ x).det ≠ 0)
    (hg : CAt 1 g (φ x)) (hd : (tensor g (φ x)).det ≠ 0) :
    gam (pullFrozen φ s) (pullTen φ g) x = pullConn φ (gam s g) x := by
  obtain ⟨l, u⟩ := potential s (φ x)
  have hm : MetricAt 1 (metric l g) (φ x) := physical_metricAt hg hd (u.reg.lower (by decide))
  funext k
  rw [← pack_unpack (gam _ _ x k), (u.pull hφ).gam_eq (cAt_pullTen hφ hg) (pull_det hj hd),
    metric_pull, christ_pull hm hφ hj]
  refine congrArg pack (funext fun i => funext fun j => ?_)
  apply Finset.sum_congr rfl
  intro a _
  rw [u.gam_eq hg hd, ← Mat.bil_axis_axis (Mat.pull _ _) i j,
    Mat.pull_bil, jac_mv, jac_mv, add_comm]
  rfl

private def traceMap (g : Ten ℝ) : Ten ℝ →ₗ[ℝ] ℝ where
  toFun := Raw.tr (invTen g)
  map_add' _ _ := by simp only [Raw.tr, unpack_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c _ := by
    simp only [Raw.tr, unpack_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm ..

set_option backward.isDefEq.respectTransparency.types false in
private lemma trace_pull {M : Mat 4} (hm : M.det ≠ 0) (g h : Ten ℝ) :
    traceMap (pullSym M g) (pullSym M h) = traceMap g h := by
  simp only [traceMap, LinearMap.coe_mk, AddHom.coe_mk, invTen_pullSym, pullSym_tr hm]

private abbrev trace (g : Ten ℝ) (c d : Four (Ten ℝ)) (i : Fin 4) :=
  traceMap g (c i - d i)

private lemma trace_conn (hj : (jac φ x).det ≠ 0) (g : TenF) (Γ Δ : ConnF) :
    trace (pullTen φ g x) (pullConn φ Γ x) (pullConn φ Δ x) =
      (jac φ x).inv.mv (trace (g (φ x)) (Γ (φ x)) (Δ (φ x))) := by
  funext i
  rw [trace, pullConn_eq, pullConn_eq, ← Finset.sum_sub_distrib, map_sum, pullTen_eq]
  apply Finset.sum_congr rfl
  intro _ _
  rw [← smul_sub, add_sub_add_right_eq_sub, ← map_sub, map_smul, trace_pull hj]
  rfl

private lemma read_C (s : Frozen) (hd : (tensor g x).det ≠ 0) :
    s.C g x = Raw.mv (g x)
      (trace (g x) (gam s g x) (Raw.conn (s.a x)) - Raw.T (s.a x)) + Raw.b (s.a x) := by
  have row (i) :
      traceMap (g x) (Raw.conn (s.a x) i) + Raw.T (s.a x) i +
        Mat.mv (unpack (invTen (g x))) (s.C g x - Raw.b (s.a x)) i =
      traceMap (g x) (gam s g x i) :=
    Raw.trConn_C (invTen_isInv hd) _ _ i
  have e : trace (g x) (gam s g x) (Raw.conn (s.a x)) - Raw.T (s.a x) =
      Mat.mv (unpack (invTen (g x))) (s.C g x - Raw.b (s.a x)) := by
    funext i
    rw [Pi.sub_apply, trace, map_sub, ← row]
    abel
  rw [e, invTen_unpack]
  change _ = Mat.mv (unpack (g x)) _ + _
  unfold tensor at hd
  rw [Mat.mv_inv_mv hd, sub_add_cancel]

private lemma sharp {M : Mat 4} (hm : M.det ≠ 0) (g : Ten ℝ) (w : X 4) :
    Raw.mv (invTen (pullSym M g)) (M.tp.mv w) = M.inv.mv (Raw.mv (invTen g) w) := by
  change Mat.mv (unpack _) _ = M.inv.mv (Mat.mv (unpack _) w)
  rw [invTen_unpack, invTen_unpack, unpack_pullSym, Mat.inv_pull_mv _ hm]

-- end internal

lemma C_pull (hφ : CAt 2 φ x) (hj : (jac φ x).det ≠ 0)
    (hg : CAt 1 g (φ x)) (hd : (tensor g (φ x)).det ≠ 0)
    (s : Frozen) :
    (pullFrozen φ s).C (pullTen φ g) x = pullCov φ (s.C g) x := /-impl-/ by
  rw [read_C _ (pull_det hj hd), pullCov, read_C _ hd, gam_pull hφ hj hg hd]
  have c : Raw.conn ((pullFrozen φ s).a x) = pullConn φ (Raw.conn ∘ s.a) x := rfl
  have t : Raw.T ((pullFrozen φ s).a x) = (jac φ x).inv.mv (Raw.T (s.a (φ x))) := rfl
  rw [c, t, trace_conn hj, ← Mat.mv_sub, pullTen_eq, pullVec_flat hj, Mat.mv_add]
  rfl

-- begin internal

private lemma Potential.lie (u : Potential s x l) (hg : CAt 1 g x) (v : VecF) :
    Real.exp (2 * l x) • unpack (s.J g v x) = lie v (metric l g) x := by
  rw [s.J_eq u.eq, ← unpack_smul]
  exact JPhys_eq_lie hg (u.reg.lower (by decide)) _

private lemma Potential.div (u : Potential s x l) (hg : CAt 1 g x)
    (hd : (tensor g x).det ≠ 0) (h : TenF) :
    s.div g h x = Real.exp (2 * l x) • div2 (metric l g) (tensor h) x :=
  (s.div_eq u.eq).trans (divPhys_eq_div2 hg hd (u.reg.lower (by decide)) h)

-- end internal

lemma J_pull (hφ : CAt 2 φ x) (hj : (jac φ x).det ≠ 0)
    (hg : CAt 1 g (φ x)) (hd : (tensor g (φ x)).det ≠ 0)
    (hv : CAt 1 v (φ x)) (s : Frozen) :
    (pullFrozen φ s).J (pullTen φ g) (pullVec φ v) x = pullTen φ (s.J g v) x := /-impl-/ by
  obtain ⟨l, u⟩ := potential s (φ x)
  have hm : MetricAt 1 (metric l g) (φ x) := physical_metricAt hg hd (u.reg.lower (by decide))
  apply unpack_injective
  apply smul_right_injective _ (Real.exp_pos (2 * (l ∘ φ) x)).ne'
  have e : pullVec φ v = pullVector φ v := rfl
  dsimp only
  rw [(u.pull hφ).lie (cAt_pullTen hφ hg), metric_pull, e, lie_pull hv hm.reg hφ hj,
    ← u.lie hg, pullTen_eq, unpack_pullSym, Mat.smul_pull]
  rfl

-- begin internal

private lemma ein_sym (hd : (tensor g x).det ≠ 0) (hs : CAt 1 s.a x) :
    s.ein g x = Raw.einPhys (g x) (invTen (g x)) (grad4 g x) (hes4 g x)
      (Z s x) (unpack (pack (grad4 (Z s) x))) := by
  have dz : (s.input g x).dz = grad4 (Z s) x := by
    funext i j
    change pd i s.a x (.z j) = pd i (Z s) x j
    rw [← pd_apply i hs.diff1, ← pd_apply i (cAt_aux_iff.mp hs).1.diff1]
    rfl
  change Raw.einPhys (g x) (invTen (g x)) _ _ _ (s.input g x).dz = _
  rw [dz, Raw.einPhys, Raw.ricPhys_symmDZ (invTen_isInv hd)]
  rfl

private lemma StrongPotential.ein_eq (u : StrongPotential s x l)
    (hg : CAt 2 g x) (hd : (tensor g x).det ≠ 0) :
    unpack (s.ein g x) = ein (metric l g) x := by
  have e : s.ein g x = einPhys l g x := by
    rw [ein_sym hd u.aux, u.sym, u.eq, einPhys,
      ein_sym hd (Frozen.ofScale_a u.reg)]
    rfl
  rw [e]
  exact unpack_einPhys hg hd u.reg

private lemma ein_natural (hφ : CAt 3 φ x) (hj : (jac φ x).det ≠ 0)
    (hg : CAt 2 g (φ x)) (hd : (tensor g (φ x)).det ≠ 0) (hs : CAt 1 s.a (φ x)) :
    (pullFrozen φ s).ein (pullTen φ g) x = pullTen φ (s.ein g) x := by
  obtain ⟨l, u⟩ := strong_potential hs
  have hm : MetricAt 2 (metric l g) (φ x) := physical_metricAt hg hd u.reg
  apply unpack_injective
  rw [(u.pull hφ hj).ein_eq (cAt_pullTen hφ hg) (pull_det hj hd), metric_pull,
    ein_pull hm hφ hj, pullTen_eq, unpack_pullSym, u.ein_eq hg hd]

private lemma C_germ (hφ : CAt 2 φ x) (hj : (jac φ x).det ≠ 0)
    (hg : CAt 1 g (φ x)) (hd : (tensor g (φ x)).det ≠ 0) :
    (pullFrozen φ s).C (pullTen φ g) =ᶠ[𝓝 x] pullCov φ (s.C g) := by
  filter_upwards [hφ.ev (by decide), jac_ne hφ hj, hφ.continuousAt.eventually
    ((hg.ev (by decide)).and (ev_tensor_det hg hd))] with _ fy dj h
  exact C_pull fy dj h.1 h.2 _

private lemma B_congr (s : Frozen) (g : TenF) {w : VecF} (e : v =ᶠ[𝓝 x] w) :
    s.B g v x = s.B g w x := by
  rw [Frozen.B, Frozen.B, e.self_of_nhds, grad4_congr e]

-- end internal

lemma stress_pull (hφ : CAt 3 φ x) (hj : (jac φ x).det ≠ 0)
    (hg : CAt 2 g (φ x)) (hd : (tensor g (φ x)).det ≠ 0)
    (hs : CAt 1 s.a (φ x)) :
    (pullFrozen φ s).stress (pullTen φ g) x = pullTen φ (s.stress g) x := /-impl-/ by
  have h₂ := hφ.lower (by decide : (2 : ℕ∞) ≤ 3)
  rw [pullTen_eq _ (s.stress g),
    Frozen.stress_eq (cAt_pullTen hφ hg) (pull_det hj hd) (cAt_pullAux hφ hj hs),
    Frozen.stress_eq hg hd hs, ein_natural hφ hj hg hd hs,
    B_congr _ _ (C_germ h₂ hj (hg.lower (by decide)) hd),
    B_pull h₂ hj (Frozen.C_cAt_det hg hd hs), map_sub, map_add, map_add, map_smul]
  simp only [pullFrozen, pullTen_eq, Function.comp_apply]

lemma jac_time (hφ : DifferentiableAt ℝ φ x) (ht : ∀ y, φ y 0 = y 0) :
    jac φ x 0 = Pi.single 0 1 := /-impl-/
  jac_time_row hφ (.of_forall ht)

/-! ## Unnormalized operators

Convenience notation uses the Input slots, to allow changing the
denominator in affine or general charts.
-/

@[expose] def Frozen.reduce (s : Frozen) (g : TenF) (x : X 4) : Ten ℝ :=
  let j := s.input g x
  j.reduced j.u

@[expose] def Frozen.cReduce (s : Frozen) (g : TenF) (v : VecF) (x : X 4) : X 4 :=
  let j := s.input g x
  j.cF j.u 1 (v x) (grad4 v x) (hes4 v x)

@[expose] def Frozen.xReduce (s : Frozen) (g : TenF) (v : VecF) (x : X 4) : X 4 :=
  let j := s.input g x
  j.xF j.u 1 (v x) (grad4 v x) (hes4 v x)

lemma Frozen.F_eq_reduce (s : Frozen) (g : TenF) (x : X 4) :
    s.F g x = normalizer (g x) • s.reduce g x := rfl

lemma Frozen.cF_eq_reduce (s : Frozen) (g : TenF) (v : VecF) (x : X 4) :
    s.cF g v x = normalizer (g x) • s.cReduce g v x := by
  simp only [Frozen.cF, Frozen.cReduce, Inp.cF, one_smul]; rfl

lemma Frozen.xF_eq_reduce (s : Frozen) (g : TenF) (v : VecF) (x : X 4) :
    s.xF g v x = normalizer (g x) • s.xReduce g v x := by
  simp only [Frozen.xF, Frozen.xReduce, Inp.xF, one_smul]; rfl

-- begin internal

private lemma differentiate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : TenF} (hg : CAt k g x) (hd : (tensor g x).det ≠ 0) (hh : CAt k h x)
    (φ : VecF) (a b : TenF → E) (L : E →L[ℝ] E) {da db : E}
    (e : ∀ v : TenF, CAt k v x → (tensor v x).det ≠ 0 → a (pullTen φ v) = L (b v))
    (ha : HasDerivAt (fun t : ℝ => a (pullTen φ g + t • pullTen φ h)) da 0)
    (hb : HasDerivAt (fun t : ℝ => b (g + t • h)) db 0) :
    da = L db := by
  apply ha.unique
  refine (L.hasFDerivAt.comp_hasDerivAt _ hb).congr_of_eventuallyEq ?_
  have ht : CAt 1 (fun t : ℝ => tensor (g + t • h) x) 0 :=
    CAt.unpack (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
  filter_upwards [ht.det.continuousAt.eventually_ne (by simpa using hd)] with t dt
  rw [← pullTen_smul, ← pullTen_add]
  exact e _ (hg.add (contDiffAt_const.smul hh)) dt

private lemma via_stress (hd : (tensor g x).det ≠ 0) :
    s.reduce g x = (-2 : ℝ) • Raw.rev (g x) (invTen (g x)) (s.stress g x) :=
  Raw.reduced_eq_stress (invTen_isInv hd) ..

-- end internal

lemma linC_pull {h : TenF} (hφ : CAt 2 φ x) (hj : (jac φ x).det ≠ 0)
    (hg : CAt 1 g (φ x)) (hd : (tensor g (φ x)).det ≠ 0)
    (hh : CAt 1 h (φ x)) (s : Frozen) :
    (pullFrozen φ s).linC (pullTen φ g) (pullTen φ h) x = pullCov φ (s.linC g h) x := /-impl-/
  differentiate hg hd hh φ (fun v => (pullFrozen φ s).C v x) (fun v => s.C v (φ x))
    (jac φ x).tp.clm (fun _ hv dv => C_pull hφ hj hv dv s)
    (Frozen.deriv_C_det _ (cAt_pullTen hφ hg) (pull_det hj hd) (cAt_pullTen hφ hh))
    (s.deriv_C_det hg hd hh)

-- begin internal

section
variable (hg : CAt 2 g x) (hd : (tensor g x).det ≠ 0)
    (hs : CAt 1 s.a x) (hv : CAt 2 v x)
include hg hd hs hv

private lemma via_div : s.cReduce g v x = (-2 * (1 : ℝ)) • s.div g (s.B g v) x :=
  Frozen.cF_raw hg hd hs hv 1

private lemma via_J (hl : CAt 2 l x) (hz : Raw.z ∘ s.a =ᶠ[𝓝 x] grad4 l) :
    s.xReduce g v x = Raw.mv (invTen (g x)) (s.linC g (s.J g v) x) := by
  exact (Frozen.xF_raw hg hd hs hl hz hv 1).trans (one_smul _ _)

end

private lemma linC_right (s : Frozen) (g : TenF) {h h' : TenF} (e : h =ᶠ[𝓝 x] h') :
    s.linC g h x = s.linC g h' x := by
  have eo (s : Frozen) : s.input h x = s.input h' x := Frozen.input_congr_at e rfl
  simp only [Frozen.linC, Frozen.varC, eo]

-- end internal

section
variable (hφ : CAt 3 φ x) (hj : (jac φ x).det ≠ 0)
  (hg : CAt 2 g (φ x)) (hd : (tensor g (φ x)).det ≠ 0)
  (hs : CAt 1 s.a (φ x))
include hφ hj hg hd hs

lemma reduce_pull :
    (pullFrozen φ s).reduce (pullTen φ g) x = pullTen φ (s.reduce g) x := /-impl-/ by
  rw [via_stress (pull_det hj hd), stress_pull hφ hj hg hd hs]
  simp only [pullTen_eq, via_stress hd, map_smul, pullSym_rev hj, invTen_pullSym]

-- Uniform second-order package (hs not needed here)

set_option linter.unusedSectionVars false in
lemma div_pull {h : TenF} (hh : CAt 1 h (φ x)) :
    (pullFrozen φ s).div (pullTen φ g) (pullTen φ h) x = pullCov φ (s.div g h) x := /-impl-/ by
  obtain ⟨l, u⟩ := potential s (φ x)
  have f := hφ.lower (by decide : (2 : ℕ∞) ≤ 3)
  have g₁ := hg.lower (by decide : (1 : ℕ∞) ≤ 2)
  have m : MetricAt 1 (metric l g) (φ x) := physical_metricAt g₁ hd (u.reg.lower (by decide))
  have j : tensor (pullTen φ h) = pullMetric φ (tensor h) := funext (tensor_pullTen φ h)
  rw [(u.pull f).div (cAt_pullTen f g₁) (pull_det hj hd), pullCov, u.div g₁ hd,
    metric_pull, j, div2_pull m hh.tensor f hj, Mat.mv_smul]
  rfl

variable (hv : CAt 2 v (φ x))
include hv

lemma cReduce_pull :
    (pullFrozen φ s).cReduce (pullTen φ g) (pullCov φ v) x = pullCov φ (s.cReduce g v) x := /-impl-/ by
  have f := hφ.lower (by decide : (2 : ℕ∞) ≤ 3)
  have v₁ := hv.lower (by decide : (1 : ℕ∞) ≤ 2)
  have e : (pullFrozen φ s).B (pullTen φ g) (pullCov φ v) =ᶠ[𝓝 x] pullTen φ (s.B g v) := by
    filter_upwards [f.ev (by decide), jac_ne f hj,
      f.continuousAt.eventually (v₁.ev (by decide))] with _ fy dy vy
    exact B_pull fy dy vy s g
  rw [via_div (cAt_pullTen hφ hg) (pull_det hj hd) (cAt_pullAux hφ hj hs)
      (cAt_pullCov hφ hv),
    Frozen.div_congr _ _ e, div_pull hφ hj hg hd hs
      (Frozen.B_cAt_det (hg.lower (by decide)) hd hs hv),
    pullCov, pullCov, via_div hg hd hs hv, Mat.mv_smul]

lemma xReduce_pull {ell : ScalF} (hℓ : CAt 2 ell (φ x))
    (hz : Raw.z ∘ s.a =ᶠ[𝓝 (φ x)] grad4 ell) :
    (pullFrozen φ s).xReduce (pullTen φ g) (pullVec φ v) x = pullVec φ (s.xReduce g v) x := /-impl-/ by
  have f := hφ.lower (by decide : (2 : ℕ∞) ≤ 3)
  have v₁ := hv.lower (by decide : (1 : ℕ∞) ≤ 2)
  have g₁ := hg.lower (by decide : (1 : ℕ∞) ≤ 2)
  have e : (pullFrozen φ s).J (pullTen φ g) (pullVec φ v) =ᶠ[𝓝 x] pullTen φ (s.J g v) := by
    filter_upwards [f.ev (by decide), jac_ne f hj, f.continuousAt.eventually
      ((v₁.ev (by decide)).and ((g₁.ev (by decide)).and (ev_tensor_det g₁ hd)))] with _ fy dy h
    exact J_pull fy dy h.2.1 h.2.2 h.1 _
  have ez : Raw.z ∘ (pullFrozen φ s).a =ᶠ[𝓝 x] grad4 (ell ∘ φ) := by
    refine EventuallyEq.trans ?_ (grad_germ f hℓ)
    exact (f.continuousAt.eventually hz).mono fun y ey => congrArg (jac φ y).tp.mv ey
  rw [via_J (cAt_pullTen hφ hg) (pull_det hj hd) (cAt_pullAux hφ hj hs)
      (cAt_pullVec hφ hj hv) (hℓ.chain f) ez,
    linC_right _ _ e, linC_pull f hj g₁ hd (Frozen.J_cAt hg hs hv),
    pullTen_eq, pullCov, sharp hj, pullVec, via_J hg hd hs hv hℓ hz]

end

/-- A non-coordinate clock can be pulled as well. -/
lemma inv_bil_pull {A : Mat 4} (hA : A.det ≠ 0) (g : Ten ℝ) (ζ ξ : X 4) :
    Mat.bil (unpack (invTen (pullSym A g))) (A.tp.mv ζ) (A.tp.mv ξ) =
      Mat.bil (unpack (invTen g)) ζ ξ := /-impl-/ by
  rw [invTen_unpack, invTen_unpack, unpack_pullSym, Mat.inv_pull_bil _ hA]

lemma normalizer_pull {A : Mat 4} (hA : A.det ≠ 0) (ht : A 0 = Pi.single 0 1) (g : Ten ℝ) :
    normalizer (pullSym A g) = normalizer g := /-impl-/ by
  rw [normalizer, normalizer, invTen_unpack, invTen_unpack, unpack_pullSym,
    Mat.inv_zero_pull_time _ hA ht]

/-! ## Normalized operators -/

section
variable (hφ : CAt 3 φ x) (hj : (jac φ x).det ≠ 0)
  (ht : jac φ x 0 = Pi.single 0 1)
  (hg : CAt 2 g (φ x)) (hd : (tensor g (φ x)).det ≠ 0)
  (hs : CAt 1 s.a (φ x))
include hφ hj ht hg hd hs

lemma F_pull :
    (pullFrozen φ s).F (pullTen φ g) x = pullTen φ (s.F g) x := /-impl-/ by
  rw [Frozen.F_eq_reduce, reduce_pull hφ hj hg hd hs]
  simp only [pullTen_eq, normalizer_pull hj ht, Frozen.F_eq_reduce, map_smul]

lemma cF_pull (hv : CAt 2 v (φ x)) :
    (pullFrozen φ s).cF (pullTen φ g) (pullCov φ v) x = pullCov φ (s.cF g v) x := /-impl-/ by
  rw [Frozen.cF_eq_reduce, cReduce_pull hφ hj hg hd hs hv]
  simp only [pullTen_eq, normalizer_pull hj ht, pullCov, Frozen.cF_eq_reduce,
    Mat.mv_smul]

lemma xF_pull (hv : CAt 2 v (φ x))
    {ell : ScalF} (hℓ : CAt 2 ell (φ x)) (hz : Raw.z ∘ s.a =ᶠ[𝓝 (φ x)] grad4 ell) :
    (pullFrozen φ s).xF (pullTen φ g) (pullVec φ v) x = pullVec φ (s.xF g v) x := /-impl-/ by
  rw [Frozen.xF_eq_reduce, xReduce_pull hφ hj hg hd hs hv hℓ hz]
  simp only [pullTen_eq, normalizer_pull hj ht, pullVec, Frozen.xF_eq_reduce,
    Mat.mv_smul]

end

/-! ## Fixed-auxiliary linearization -/

@[expose] def Frozen.linReduce (s : Frozen) (g h : TenF) (x : X 4) : Ten ℝ :=
  let j := s.input g x
  j.linReduced j.u ((0 : Frozen).input h x)

section
variable {h : TenF} (hφ : CAt 3 φ x) (hj : (jac φ x).det ≠ 0)
  (hg : CAt 2 g (φ x)) (hd : (tensor g (φ x)).det ≠ 0)
  (hh : CAt 2 h (φ x)) (hs : CAt 1 s.a (φ x))
include hφ hj hg hd hh hs

lemma linStress_pull :
    (pullFrozen φ s).linStress (pullTen φ g) (pullTen φ h) x = pullTen φ (s.linStress g h) x := /-impl-/ by
  rw [pullTen_eq _ (s.linStress g h)]
  refine differentiate hg hd hh φ (fun v => (pullFrozen φ s).stress v x)
    (fun v => s.stress v (φ x)) (pullSym _).toContinuousLinearMap
    (fun _ hv dv => (stress_pull hφ hj hv dv hs).trans (pullTen_eq ..))
    (Frozen.deriv_stress _ (cAt_pullTen hφ hg) (pull_det hj hd) (cAt_pullTen hφ hh))
    (s.deriv_stress hg hd hh)

lemma linReduce_pull :
    (pullFrozen φ s).linReduce (pullTen φ g) (pullTen φ h) x = pullTen φ (s.linReduce g h) x := /-impl-/ by
  rw [pullTen_eq _ (s.linReduce g h)]
  refine differentiate hg hd hh φ (fun v => (pullFrozen φ s).reduce v x)
    (fun v => s.reduce v (φ x)) (pullSym _).toContinuousLinearMap
    (fun _ hv dv => (reduce_pull hφ hj hv dv hs).trans (pullTen_eq ..))
    (Frozen.deriv_reduced _ (cAt_pullTen hφ hg) (pull_det hj hd) (cAt_pullTen hφ hh))
    (s.deriv_reduced hg hd hh)

lemma linF_pull (ht : jac φ x 0 = Pi.single 0 1) (hu : normalizer (g (φ x)) ≠ 0) :
    (pullFrozen φ s).linF (pullTen φ g) (pullTen φ h) x = pullTen φ (s.linF g h) x := /-impl-/ by
  rw [pullTen_eq _ (s.linF g h)]
  have hu' : normalizer (pullTen φ g x) ≠ 0 := by rwa [pullTen_eq, normalizer_pull hj ht]
  refine differentiate hg hd hh φ (fun v => (pullFrozen φ s).F v x)
    (fun v => s.F v (φ x)) (pullSym _).toContinuousLinearMap
    (fun _ hv dv => (F_pull hφ hj ht hv dv hs).trans (pullTen_eq ..))
    (Frozen.deriv_F_good _ (cAt_pullTen hφ hg) (pull_det hj hd) hu' (cAt_pullTen hφ hh))
    (s.deriv_F_good hg hd hu hh)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER
