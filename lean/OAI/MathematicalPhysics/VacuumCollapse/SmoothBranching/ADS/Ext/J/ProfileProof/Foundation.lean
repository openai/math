module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Field
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.WaveWBaseActionTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseCompactness
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Man

/-!
# Calculus at live backgrounds

Towards ProfileTheory. Foundational rules:
* Volume, inverse, symmetry.
* Operator coefficients and regularity, linearity, conjugation.
* Bianchi and Lie identities.
* Current jets and Green identity.
* Strike, the operator commutator from infinitesimal modulation,
  and the exact expansion from finite modulation.

See Laws for context. Throughout, EE.Spot calculus is applied via
Cal.ZoomTheory, and operator coefficients via Invoice.

This module then:
* proves formal symmetry on profiles;
* identifies the strike pairing with the current flux;
* differentiates an impedance using *only liftability*
  in the parameter for the column profile.

The trick for the slope identity is to compare a column at
`δ` with the modulation of the column at `0`. Green gives an
exact difference formula involving the operator commutator
of modulation. This works because the normalization transforms
**exactly** (even before taking derivatives). For passing to
the limit in the difference quotient the support needed can
be taken from the column at `0` alone.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.ProfileProof

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Filter
open scoped ComplexConjugate Matrix

-- Internal lemmas here share assumptions for convenience.

set_option linter.unusedSectionVars false

variable [Zoom] [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
  [Cal.ZoomTheory] [EE.Theory]

variable {G : Rest}

/-! ## Metric -/

theorem det_gc (G : Rest) (X : K4) :
    (G.gc X).det = ((G.g X).det : KC) :=
  ((algebraMap K KC).map_det _).symm

section
variable (hG : G.Live)
include hG

theorem reg_gc : Reg G.gc :=
  .matrix fun i j => (hG.reg.entry i j).ofK

theorem sym_gc : SymF G.gc :=
  hG.sym.map _

theorem det_exact (X) : ExactPrice 0 (G.gc X).det := by
  rw [det_gc]
  exact (hG.det X).ofK

theorem det_ne (X) : (G.gc X).det ≠ 0 :=
  (det_exact hG X).ne_zero

theorem metricAt (X) : EE.Spot.IsMetricAt G.g X :=
  ⟨hG.reg.niceM X, .of_forall hG.sym, (hG.neg X).ne⟩

theorem metricAt_c (X) : EE.Spot.IsMetricAt G.gc X :=
  ⟨(reg_gc hG).niceM X, .of_forall (sym_gc hG), det_ne hG X⟩

theorem reg_di : Reg (fun X => (G.gc X).det⁻¹) :=
  (reg_gc hG).det.inv (det_exact hG)

theorem reg_inv : Reg (fun X => (G.gc X)⁻¹) :=
  (reg_gc hG).inv_matrix (det_exact hG)

theorem vol_eq (X) : EE.Spot.vol G.g X = K.sqrt (-(G.g X).det) :=
  congrArg K.sqrt (abs_of_neg (hG.neg X))

theorem vol_exact (X) : ExactPrice 0 (EE.Spot.vol G.g X) := by
  rw [vol_eq hG]
  simpa only [zero_div] using (hG.det X).neg.sqrt (neg_nonneg.mpr (hG.neg X).le)

theorem reg_vol : Reg (EE.Spot.vol G.g) := by
  rw [funext (vol_eq hG)]
  exact hG.reg.det.fun_neg.sqrt (fun X => (hG.det X).neg)

theorem mu_exact (X) : ExactPrice 0 (G.mu X) :=
  (vol_exact hG X).ofK

theorem mu_ne_zero (X) : G.mu X ≠ 0 :=
  (mu_exact hG X).ne_zero

theorem reg_mu : Reg G.mu :=
  (reg_vol hG).ofK

theorem reg_mu_inv : Reg (fun X => (G.mu X)⁻¹) :=
  (reg_mu hG).inv (mu_exact hG)

end

theorem still_gc (h : Still G.g) : Still G.gc :=
  h.post (·.map (algebraMap K KC))

theorem still_mu (h : Still G.g) : Still G.mu :=
  h.post (fun m => KC.ofK (Cal.rt m.det))

/-! ## Coefficients on live backgrounds -/

theorem bar_gc (G : Rest) : bar G.gc = G.gc :=
  funext fun _ => Matrix.ext fun _ _ => KC.conj_ofK _

theorem conj_base (hG : G.Live) (X i) : conj (G.base X i) = G.base X i := by
  cases i with
  | metric a =>
    change conj (jet4 G.gc X a) = _
    rw [← jet4_bar ((reg_gc hG).holAt X), bar_gc]; rfl
  | lam => exact KC.conj_ofK _
  | vol => exact KC.conj_ofK _
  | di =>
    change conj (G.gc X).det⁻¹ = (G.gc X).det⁻¹
    rw [map_inv₀, det_gc, KC.conj_ofK]
  | aux => exact map_zero _

section
open Invoice

theorem reg_base (hG : G.Live) : Reg G.base := by
  apply Reg.pi
  intro i
  cases i with
  | metric a => exact (reg_gc hG).jet4.apply a
  | lam => exact .const _
  | vol => exact reg_mu hG
  | di => exact reg_di hG
  | aux => exact .const _

theorem still_base (hg : Still G.g) : Still G.base := by
  apply Still.pi
  intro i
  cases i with
  | metric a => exact (still_gc hg).jet4.apply a
  | lam => exact .const _
  | vol => exact still_mu hg
  | di => exact (still_gc hg).post (·.det⁻¹)
  | aux => exact .const _

variable (hG : G.Live) {c : Base KC → KC} {d n : ℕ}
include hG

theorem coeff_reg (hc : Coeff d n c) : Reg (fun X => c (G.base X)) :=
  (reg_base hG).post hc.lifts hc.hol

theorem coeff_conj (hc : Coeff d n c) (X) : conj (c (G.base X)) = c (G.base X) := by
  induction hc with
  | atom => exact conj_base hG _ _
  | zero => exact map_zero _
  | one => exact map_one _
  | half => simp only [EE.half, map_inv₀, map_ofNat]
  | mono _ _ i => exact i
  | add _ _ i j => rw [map_add, i, j]
  | neg _ i => rw [map_neg, i]
  | mul _ _ i j => rw [map_mul, i, j]

end

/-! ## Linear operator -/

theorem symmAt {u : MF} (hu : Reg u) (su : SymF u) (X) :
    EE.Spot.IsSymmAt u X :=
  ⟨hu.niceM X, .of_forall su⟩

section
variable (G)
theorem localLinear_L : EE.Spot.LocalLinear G.L :=
  EE.Spot.linDensity_linear ..

theorem L_zero : G.L 0 = 0 :=
  funext (localLinear_L G).zero

variable {u v : MF}

theorem L_add (hu : Reg u) (hv : Reg v) : G.L (u+v) = G.L u + G.L v :=
  funext fun X => (localLinear_L G).add (hu.niceM X) (hv.niceM X)

theorem L_sub (hu : Reg u) (hv : Reg v) : G.L (u-v) = G.L u - G.L v :=
  funext fun X => (localLinear_L G).sub (hu.niceM X) (hv.niceM X)

theorem L_smul (hu : Reg u) (c : KC) : G.L (c • u) = c • G.L u :=
  funext fun X => (localLinear_L G).smul c (hu.niceM X)

end

section
variable (hG : G.Live)
include hG

theorem sym_L {u} (hu : Reg u) (su : SymF u) : SymF (G.L u) :=
  fun X => (metricAt_c hG X).isSymmAt.linDensity_isSymm _ _ (symmAt hu su X)

theorem L_eq (u) (X) : G.L u X = Invoice.L (G.base X) (jet4 u X) := by
  symm
  exact Invoice.L_eq (inv_mul_cancel₀ (det_ne hG X)) (sym_gc hG X)

theorem expand_L (u X i j) :
    G.L u X i j = ∑ a, Invoice.Lc a (G.base X) i j * jet4 u X a := by
  rw [L_eq hG]
  exact Invoice.expand_L ..

variable {u : MF}

theorem L_bar (hu : Reg u) : G.L (bar u) = bar (G.L u) := by
  ext X i j : 2
  rw [bar_apply, expand_L hG, expand_L hG, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, jet4_bar (hu.holAt X), coeff_conj hG (Invoice.kernel_L a i j).recipe]

theorem reg_L (hu : Reg u) : Reg (G.L u) := by
  apply Reg.matrix
  intro i j
  simp only [expand_L hG]
  exact .fun_sum fun a _ =>
    (coeff_reg hG (Invoice.kernel_L a i j).recipe).fun_mul (hu.jet4.apply a)

theorem short_L (qu : Short u) : Short (G.L u) := by
  refine qu.jet4.mono ?_
  intro X h
  ext i j : 1
  simp only [expand_L hG, h, Pi.zero_apply, mul_zero, Finset.sum_const_zero, Matrix.zero_apply]

end

theorem flo_L (hG : G.Valid) {l u} (hu : Reg u) (fu : Flo l u) : Flo l (G.L u) := by
  intro X y u' k hk
  ext i j : 1
  rw [Matrix.smul_apply, smul_eq_mul, hG.expand_L, hG.expand_L,
    still_base hG.still X y u' k hk, fu.jet4 hu X y u' k hk, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem profile_L (hG : G.Valid) {l u} (hu : Profile l u) : Profile l (G.L u) :=
  ⟨reg_L hG.live hu.reg, short_L hG.live hu.short, flo_L hG hu.reg hu.flo⟩

/-! ## Density -/

private def regRel (X : K4) : EE.Rel (K4 → KC) KC where
  r _ f z := Reg f ∧ f X = z
  mono h _ := h
  add h k := ⟨h.1.add k.1, congrArg₂ _ h.2 k.2⟩
  mul h k := ⟨h.1.mul k.1, congrArg₂ _ h.2 k.2⟩
  neg h := ⟨h.1.neg, congrArg _ h.2⟩
  zero := ⟨.zero, rfl⟩
  one := ⟨.const 1, rfl⟩
  half := ⟨.const EE.half, rfl⟩

section
variable (hG : G.Live)
include hG

theorem density_vacuum_real (X) : G.realDen X = 0 ↔ G.Vacuum X :=
  (metricAt hG X).isMetric.density_zero_iff _ (vol_exact hG X).ne_zero.isUnit _ _

theorem sym_density : SymF G.groundDen :=
  fun X => (metricAt_c hG X).isSymmAt.density_isSymm _ _

theorem sym_realDen : SymF G.realDen :=
  fun X => (metricAt hG X).isSymmAt.density_isSymm _ _

theorem reg_density : Reg G.groundDen := by
  let t := EE.density (fun _ : K4 => (G.lam : KC)) G.mu
    (Matrix.of fun i j X => G.gc X i j)
    (Matrix.of fun i j X => (G.gc X)⁻¹ i j)
    (fun k => Matrix.of fun i j X => EE.Spot.dm G.gc X k i j)
    (fun k l => Matrix.of fun i j X => EE.Spot.ddm G.gc X k l i j)
  have h (X) : (regRel X).mat (9*0) t (G.groundDen X) :=
    (regRel X).density ⟨.const _, rfl⟩ ⟨reg_mu hG, rfl⟩
      (fun i j => ⟨(reg_gc hG).entry i j, rfl⟩)
      (fun i j => ⟨(reg_inv hG).entry i j, rfl⟩)
      (fun k i j => ⟨((reg_gc hG).entry i j).D k, rfl⟩)
      (fun k l i j => ⟨(((reg_gc hG).entry i j).D l).D k, rfl⟩)
  exact .matrix fun i j => ((h 0 i j).1.cong fun X => (h X i j).2)

end

theorem still_density (hg : Still G.g) : Still G.groundDen := by
  have h := still_gc hg
  have d : Still (EE.Spot.dm G.gc) :=
    .pi fun k => .matrix fun i j => (h.entry i j).D k
  have dd : Still (EE.Spot.ddm G.gc) :=
    .pi fun k => .pi fun l => .matrix fun i j => ((h.entry i j).D l).D k
  intro X y u k hk
  rw [Rest.groundDen, EE.Spot.density, h X y u k hk, d X y u k hk,
    dd X y u k hk, still_mu hg X y u k hk]
  rfl

/-! ## Complexification -/

section
variable (hG : G.Live)
include hG
open EE.Spot

theorem christ_cast (X i j k) :
    algebraMap K KC (christ G.g X i j k) = christ G.gc X i j k :=
  ((scalarMap_algebraMap K KC).christ_map (hG.reg.niceM X) i j k).symm

theorem volumeAt (X) : IsVolumeAt G.gc G.mu X :=
  (scalarMap_algebraMap K KC).isVolumeAt_map
    (hG.reg.niceM X) (metricAt hG X).isVolumeAt

theorem density_cast (X) : (G.realDen X).map (algebraMap K KC) = G.groundDen X :=
  ((scalarMap_algebraMap K KC).density_map G.lam (vol G.g) (hG.reg.niceM X)).symm

theorem L_cast {u : Metric} (hu : Reg u) (X) :
    (linDensity G.lam (vol G.g) G.g u X).map (algebraMap K KC) =
      G.L (fun Y => (u Y).map (algebraMap K KC)) X :=
  ((scalarMap_algebraMap K KC).linDensity_map G.lam (vol G.g)
    (hG.reg.niceM X) (hu.niceM X)).symm

theorem density_vacuum (X) : G.groundDen X = 0 ↔ G.Vacuum X := by
  rw [← density_cast hG, ← density_vacuum_real hG, ← RingHom.mapMatrix_apply]
  constructor
  · intro e
    exact Matrix.ext fun i j =>
      (map_eq_zero (algebraMap K KC)).mp (congrArg (fun m => m i j) e)
  · intro e
    rw [e, map_zero]

theorem density_zero {X} (h : G.Vacuum X) : density (G.lam : KC) G.mu G.gc X = 0 :=
  (density_vacuum hG X).mpr h

theorem realDen_eq (X) : G.realDen X = (G.groundDen X).map KC.re := by
  rw [← density_cast hG]
  exact Matrix.ext fun _ _ => (KC.ofK_re _).symm

theorem reg_realDen : Reg G.realDen := by
  rw [funext (realDen_eq hG)]
  exact .matrix fun i j => ((reg_density hG).entry i j).re

theorem still_realDen (hg : Still G.g) : Still G.realDen := by
  rw [funext (realDen_eq hG)]
  exact (still_density hg).post (·.map KC.re)

theorem bar_density : bar G.groundDen = G.groundDen := by
  ext X i j : 2
  rw [bar_apply, ← density_cast hG]
  exact KC.conj_ofK _

theorem div_L {u X} (hu : Reg u) (su : SymF u) (h : G.Vacuum X) :
    divDen G.gc (G.L u) X = 0 := by
  rw [Rest.L, (metricAt_c hG X).divDen_linDensity _ (volumeAt hG X) (symmAt hu su X)]
  funext i
  simp [varDivDen, EE.divDen, density_zero hG h]

theorem L_lie {u : K4 → Fin 4 → KC} (hu : Reg u) :
    G.L (lieCov u G.gc) = lieDen u (density (G.lam : KC) G.mu G.gc) :=
  funext fun X => (metricAt_c hG X).linDensity_lie _ (volumeAt hG X) (hu.niceV X)

end

/-! ## Lie profiles -/

local notation "VF" => K4 → Fin 4 → KC

theorem sym_lie (hG : G.Live) (u : VF) : SymF (EE.Spot.lieCov u G.gc) := by
  intro X
  ext i j : 1
  simp only [EE.Spot.lieCov, EE.lieCov, Matrix.transpose_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [((metricAt_c hG X).jet.d_symm k).apply i j,
    (sym_gc hG X).apply i k, (sym_gc hG X).apply k j]
  exact add_right_comm _ _ _

theorem profile_lie (hG : G.Valid) {u : VF} {l} (hu : Profile l u) :
    Profile l (EE.Spot.lieCov u G.gc) := by
  have h := still_gc hG.still
  have hr := reg_gc hG.live
  apply Profile.matrix
  intro i j
  simp only [EE.Spot.lieCov, EE.lieCov, Matrix.of_apply]
  exact .fun_sum fun k _ => .fun_add (.fun_add
    ((hu.apply k).mul_still ((h.entry i j).D k) ((hr.entry i j).D k))
    (((hu.apply k).D i).mul_still (h.entry k j) (hr.entry k j)))
    (((hu.apply k).D j).mul_still (h.entry i k) (hr.entry i k))

theorem backgroundLaw (hG : G.Valid) : G.BackgroundLaw where
  reg_gc := reg_gc hG.live
  still_gc := still_gc hG.still
  sym_gc := sym_gc hG.live
  reg_mu := reg_mu hG.live
  still_mu := still_mu hG.still
  mu_ne_zero := mu_ne_zero hG.live
  reg_mu_inv := reg_mu_inv hG.live
  reg_inv := reg_inv hG.live
  reg_base := (reg_base hG.live).apply
  still_base := (still_base hG.still).apply
  metricAt := metricAt hG.live
  metricAt_c := metricAt_c hG.live
  volumeAt := volumeAt hG.live
  density_zero := density_zero hG.live
  div_L := div_L hG.live
  L_lie := L_lie hG.live
  profile_lie := profile_lie hG
  sym_lie := sym_lie hG.live

/-! ## Current coefficients -/

section
open WAction.Raw

/-- Background data for the action. -/
def actState (G : Rest) (X : K4) : State (Fin 4) KC :=
  (WAction.jet G.gc X, (G.gc X)⁻¹, G.mu X)

/-- Convert jets to the action format. -/
def pack : Invoice.Jet KC →ₗ[KC] MJ (Fin 4) KC where
  toFun j := (j.v, j.d, j.dd)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Bilinear current expression on jets. -/
def actB (G : Rest) (X : K4) :
    Invoice.Jet KC →ₗ[KC] Invoice.Jet KC →ₗ[KC] Fin 4 → KC :=
  LinearMap.mk₂ KC (fun u v => dJ (actState G X) (pack u) (pack v))
    (by intro a b c; rw [map_add]; exact (dJ_linear1 (actState G X) (pack c)).map_add _ _)
    (by intro a b c; rw [map_smul]; exact (dJ_linear1 (actState G X) (pack c)).map_smul _ _)
    (by intro a b c; rw [map_add]; exact (dJ_linear2 (actState G X) (pack a)).map_add _ _)
    (by intro a b c; rw [map_smul]; exact (dJ_linear2 (actState G X) (pack b)).map_smul _ _)

theorem bcurJet (G : Rest) (u v X) :
    G.bcur u v X = actB G X (jet4 u X) (jet4 v X) :=
  rfl

theorem actB_apply (G : Rest) (X u v) :
    actB G X u v = dJ (actState G X) (pack u) (pack v) :=
  rfl

theorem still_actState (hg : Still G.g) : Still (actState G) := by
  have h := still_gc hg
  intro X y u k hk
  unfold actState
  apply Prod.ext
  · exact congrArg pack (h.jet4 X y u k hk)
  · exact Prod.ext (congrArg Inv.inv (h X y u k hk)) (still_mu hg X y u k hk)

theorem still_actB (hg : Still G.g) : Still (actB G) := by
  intro X y u k hk
  apply LinearMap.ext
  intro a
  apply LinearMap.ext
  intro b
  rw [actB_apply, still_actState hg X y u k hk, actB_apply]

theorem flo_actB (hg : Still G.g) {l m} {u v : K4 → Invoice.Jet KC}
    (hu : Flo l u) (hv : Flo m v) : Flo (l+m) (fun X => actB G X (u X) (v X)) := by
  intro X y u' k hk
  beta_reduce
  rw [still_actB hg X y u' k hk, hu X y u' k hk, hv X y u' k hk,
    map_smul (actB G X), LinearMap.smul_apply, map_smul, ph_add, mul_smul]

theorem reg_actB (hG : G.Live) {u v : K4 → Invoice.Jet KC}
    (hu : Reg u) (hv : Reg v) : Reg (fun X => actB G X (u X) (v X)) := by
  have jrel (X) {w : K4 → Invoice.Jet KC} (hw : Reg w) :
      (regRel X).jet 0 0 (stackJet fun Y => pack (w Y)) (pack (w X)) :=
    ⟨fun i j => ⟨hw.apply (.v i j), rfl⟩,
     fun k i j => ⟨hw.apply (.d k i j), rfl⟩,
     fun k l i j => ⟨hw.apply (.dd k l i j), rfl⟩⟩
  have srel (X) : (regRel X).state 0 0 (stackState (actState G)) (actState G X) :=
    ⟨jrel X (reg_gc hG).jet4, fun i j => ⟨(reg_inv hG).entry i j, rfl⟩, ⟨reg_mu hG, rfl⟩⟩
  have h (X) := (regRel X).dJ (srel X) (jrel X hu) (jrel X hv)
  simp only [actB_apply]
  exact .pi fun i => (h 0 i).1.cong fun X => (h X i).2

theorem short_actB (G : Rest) {u v : K4 → Invoice.Jet KC} (h : Short u ∨ Short v) :
    Short (fun X => actB G X (u X) (v X)) := by
  rcases h with h|h
  · exact h.mono fun X e => by rw [e, map_zero, LinearMap.zero_apply]
  · exact h.mono fun X e => by rw [e, map_zero]

theorem profile_actB (hG : G.Valid) {l m} {u v : K4 → Invoice.Jet KC}
    (hu : Profile l u) (hv : Profile m v) : Profile (l+m) (fun X => actB G X (u X) (v X)) :=
  ⟨reg_actB hG.live hu.reg hv.reg, short_actB G (.inl hu.short),
    flo_actB hG.still hu.flo hv.flo⟩

theorem bcur_eq (hG : G.Live) (u v X i) :
    G.bcur u v X i =
      let g := G.gc
      let μ := G.mu X
      let r := (g X)⁻¹
      (EE.boundary
        (EE.duo μ (EE.linVol μ r (u X)))
        (EE.duoM r (EE.linInv r (u X)))
        (fun a => EE.duoM (EE.Spot.dm g X a) (EE.Spot.dm u X a))
        (EE.duoM (v X) 0) (fun a => EE.duoM (EE.Spot.dm v X a) 0)
        i).snd := by
  dsimp only
  rw [← dvol_eq (sym_gc hG X).inv]
  rfl

variable {u v : MF}

theorem reg_bcur (hG : G.Live) (hu : Reg u) (hv : Reg v) : Reg (G.bcur u v) := by
  rw [funext (bcurJet G u v)]
  exact reg_actB hG hu.jet4 hv.jet4

theorem flo_bcur (hG : G.Valid) {l m} (hu : Reg u) (hv : Reg v) (fu : Flo l u) (fv : Flo m v) :
    Flo (l+m) (G.bcur u v) := by
  rw [funext (bcurJet G u v)]
  exact flo_actB hG.still (fu.jet4 hu) (fv.jet4 hv)

theorem short_bcur (G : Rest) (h : Short u ∨ Short v) : Short (G.bcur u v) := by
  rw [funext (bcurJet G u v)]
  exact short_actB G (h.imp Short.jet4 Short.jet4)

theorem profile_bcur (hG : G.Valid) {l m} (hu : Profile l u) (hv : Profile m v) :
    Profile (l+m) (G.bcur u v) := by
  rw [funext (bcurJet G u v)]
  exact profile_actB hG hu.jet4 hv.jet4

variable (G)

theorem bcur_add_left (hu : Reg u) (hv : Reg v) (w) :
    G.bcur (u+v) w = G.bcur u w + G.bcur v w :=
  funext fun X => by rw [Pi.add_apply, bcurJet, bcurJet, bcurJet,
    jet4_add (hu.holAt X) (hv.holAt X), map_add, LinearMap.add_apply]

theorem bcur_add_right (hu : Reg u) (hv : Reg v) (w) :
    G.bcur w (u+v) = G.bcur w u + G.bcur w v :=
  funext fun X => by rw [Pi.add_apply, bcurJet, bcurJet, bcurJet,
    jet4_add (hu.holAt X) (hv.holAt X), map_add]

theorem bcur_smul_left (hu : Reg u) (c : KC) (w) :
    G.bcur (c • u) w = c • G.bcur u w :=
  funext fun X => by rw [Pi.smul_apply, bcurJet, bcurJet,
    jet4_smul (hu.holAt X), map_smul, LinearMap.smul_apply]

theorem bcur_smul_right (hu : Reg u) (c : KC) (w) :
    G.bcur w (c • u) = c • G.bcur w u :=
  funext fun X => by rw [Pi.smul_apply, bcurJet, bcurJet, jet4_smul (hu.holAt X), map_smul]

end

/-! ## Strike and modulation -/

section
open Cal Invoice

variable (f : Frame)

/-- Phase-derivative multiplier. -/
def bell (X : K4) : KC := KC.I * f.t X

/-- Infinitesimal modulation. -/
def tick (u : MF) : MF := fun X => bell f X • u X

/-- Phase. -/
def ringPhase (δ : K) (X : K4) : KC := KC.phase (δ * f.t X)

/-- Commuting jets past multiplication by the bell. -/
def kick : Jet KC →ₗ[KC] Jet KC :=
  LinearMap.pi fun
    | .v _ _ => 0
    | .d k i j => bell f (Pi.single k 1) • LinearMap.proj (.v i j)
    | .dd k l i j =>
      bell f (Pi.single k 1) • LinearMap.proj (.d l i j) +
      bell f (Pi.single l 1) • LinearMap.proj (.d k i j)

/-- Extra quadratic term in commuting jets past modulation. -/
def heel : Jet KC →ₗ[KC] Jet KC :=
  LinearMap.pi fun
    | .dd k l i j =>
      (bell f (Pi.single k 1) * bell f (Pi.single l 1)) • LinearMap.proj (.v i j)
    | _ => 0

theorem reg_bell : Reg (bell f) :=
  .fun_mul (.const _) f.reg_t.ofK

theorem D_t (X i) : D i f.t X = f.t (Pi.single i 1) :=
  ((HasDifZ.id (x := X) (v := Pi.single i 1)).linear f.tLin).difZ

theorem D_bell_eq (X i) : D i (bell f) X = KC.I * D i f.t X := by
  change D i (fun Y => KC.I * algebraMap K KC (f.t Y)) X = _
  rw [D_const_mul _ (nice_map (f.reg_t.nice X)), D_map (f.reg_t.nice X)]
  rfl

theorem D_bell (X i) : D i (bell f) X = bell f (Pi.single i 1) := by
  rw [D_bell_eq, D_t]
  rfl

theorem DD_bell (X k l) : D k (D l (bell f)) X = 0 := by
  rw [funext fun X => D_bell f X l]
  exact D_const ..

theorem D_ringPhase (δ X i) :
    D i (ringPhase f δ) X = (δ : KC) * bell f (Pi.single i 1) * ringPhase f δ X := by
  have h : HasDifZ f.t X (Pi.single i 1) (f.t (Pi.single i 1)) := HasDifZ.id.linear f.tLin
  calc
    _ = KC.phase (δ * f.t X) * KC.I * (δ * f.t (Pi.single i 1) : K) :=
      (h.const_smul δ).phase.difZ
    _ = _ := by rw [bell, ringPhase, KC.ofK_mul]; ring

theorem DD_ringPhase (δ X k l) :
    D k (D l (ringPhase f δ)) X =
      (δ : KC) * bell f (Pi.single l 1) *
        ((δ : KC) * bell f (Pi.single k 1) * ringPhase f δ X) := by
  have h : nice (ringPhase f δ) X := (f.reg_phase δ).nice X
  rw [funext fun X => D_ringPhase f δ X l, D_const_mul _ h, D_ringPhase]

variable {u : MF}

theorem reg_tick (hu : Reg u) : Reg (tick f u) :=
  (reg_bell f).smul hu

theorem sym_tick (hu : SymF u) : SymF (tick f u) :=
  hu.smul _

private theorem DD_mul {a b : K4 → KC} (ha : Reg a) (hb : Reg b) (X k l) :
    D k (D l (fun Y => a Y * b Y)) X =
      D k (D l a) X * b X + D l a X * D k b X +
        (D k a X * D l b X + a X * D k (D l b) X) := by
  have h := ha.nice X
  have g := hb.nice X
  rw [funext fun Y => D_mul (ha.nice Y) (hb.nice Y) l,
    D_add ((h.diff l).mul g) (h.mul (g.diff l)),
    D_mul (h.diff l) g, D_mul h (g.diff l)]

theorem jet_tick (hu : Reg u) (X) :
    jet4 (tick f u) X = bell f X • jet4 u X + kick f (jet4 u X) := by
  funext a
  cases a with
  | v i j => exact (add_zero _).symm
  | d k i j =>
    let b := fun Y => u Y i j
    change D k (fun Y => bell f Y * b Y) X = bell f X * D k b X + bell f _ * b X
    rw [D_mul ((reg_bell f).nice X) (hu.niceM X i j), D_bell, add_comm]
  | dd k l i j =>
    let b := fun Y => u Y i j
    have hb : Reg b := hu.entry i j
    change D k (D l (fun Y => bell f Y * b Y)) X =
      bell f X * D k (D l b) X +
        (bell f _ * D l b X + bell f _ * D k b X)
    rw [DD_mul (reg_bell f) hb, DD_bell, D_bell, D_bell, zero_mul]
    abel

theorem jet_modulate (hu : Reg u) (δ X) :
    jet4 (f.modulate δ u) X =
      ringPhase f δ X •
        (jet4 u X + (δ : KC) • (kick f (jet4 u X) + (δ : KC) • heel f (jet4 u X))) := by
  have hm : Reg (ringPhase f δ) := f.reg_phase δ
  funext a
  cases a with
  | v i j =>
    change _ = ringPhase f δ X * (u X i j + (δ : KC) * (0 + (δ : KC) * 0))
    rw [mul_zero, add_zero, mul_zero, add_zero]
    rfl
  | d k i j =>
    let b := fun Y => u Y i j
    have hb : Reg b := hu.entry i j
    change D k (fun Y => ringPhase f δ Y * b Y) X =
      ringPhase f δ X * (D k b X +
        (δ : KC) * (bell f _ * b X + (δ : KC) * 0))
    rw [D_mul (hm.nice X) (hb.nice X), D_ringPhase]
    ring
  | dd k l i j =>
    let b := fun Y => u Y i j
    have hb : Reg b := hu.entry i j
    change D k (D l (fun Y => ringPhase f δ Y * b Y)) X =
      ringPhase f δ X * (D k (D l b) X + (δ : KC) *
        ((bell f _ * D l b X + bell f _ * D k b X) +
          (δ : KC) * (bell f _ * bell f _ * b X)))
    rw [DD_mul hm hb, DD_ringPhase, D_ringPhase, D_ringPhase]
    ring

end

section
open Invoice

/-- Linear action on jets. -/
def opLin (G : Rest) (X : K4) :
    Jet KC →ₗ[KC] Matrix (Fin 4) (Fin 4) KC where
  toFun := L (G.base X)
  map_add' x y := by
    ext i j : 1
    simp only [Invoice.expand_L, Matrix.add_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    ext i j : 1
    simp only [Invoice.expand_L, Matrix.smul_apply, Pi.smul_apply, RingHom.id_apply,
      smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem opLin_apply (G : Rest) (X x i j) :
    opLin G X x i j = ∑ a, Lc a (G.base X) i j * x a :=
  Invoice.expand_L ..

theorem L_op (hG : G.Live) (u X) :
    G.L u X = opLin G X (jet4 u X) :=
  L_eq hG u X

theorem profile_op (hG : G.Valid) {l} {x : K4 → Jet KC} (hx : Profile l x) :
    Profile l (fun X => opLin G X (x X)) := by
  apply Profile.matrix
  intro i j
  simp only [opLin_apply]
  exact .fun_sum fun a _ =>
    (hx.apply a).still_mul ((still_base hG.still).post (fun b => Lc a b i j))
      (coeff_reg hG.live (kernel_L a i j).recipe)

/-- Quadratic modulation term. -/
def highStrike (G : Rest) (f : Frame) (u : MF) : MF :=
  fun X => opLin G X (heel f (jet4 u X))

variable (f : Frame) {u : MF}

theorem strike_eq : G.strike f.t u = G.L (tick f u) - tick f (G.L u) :=
  rfl

theorem strike_op (hG : G.Live) (hu : Reg u) (X) :
    G.strike f.t u X = opLin G X (kick f (jet4 u X)) := by
  rw [strike_eq, Pi.sub_apply, L_op hG, jet_tick f hu, map_add, map_smul, tick,
    L_op hG, add_sub_cancel_left]

theorem profile_strike (hG : G.Valid) {l} (hu : Profile l u) :
    Profile l (G.strike f.t u) := by
  rw [funext (strike_op f hG.live hu.reg)]
  exact profile_op hG (hu.jet4.linear (kick f))

theorem profile_highStrike (hG : G.Valid) {l} (hu : Profile l u) :
    Profile l (highStrike G f u) :=
  profile_op hG (hu.jet4.linear (heel f))

theorem L_modulate (hG : G.Live) (hu : Reg u) (δ : K) :
    G.L (f.modulate δ u) =
      f.modulate δ (G.L u + (δ : KC) • (G.strike f.t u + (δ : KC) • highStrike G f u)) := by
  funext X
  rw [L_op hG, jet_modulate f hu, map_smul, map_add, map_smul, map_add, map_smul,
    Frame.modulate, Pi.add_apply, Pi.smul_apply, Pi.add_apply, Pi.smul_apply,
    L_op hG, strike_op f hG hu]
  rfl

end

theorem cur_eq (G : Rest) (u v X) :
    G.cur u v X =
      actB G X (jet4 u X) (jet4 v X) - actB G X (jet4 v X) (jet4 u X) := by
  rw [Rest.cur, Pi.sub_apply, bcurJet, bcurJet]

theorem profile_tickCur (hG : G.Valid) (f : Frame) {l m} {u v : MF}
    (hu : Profile l u) (hv : Profile m v) :
    Profile (l+m) (fun X => G.cur u (tick f v) X - bell f X • G.cur u v X) := by
  have vp := hv.jet4.linear (kick f)
  have p := profile_actB hG hu.jet4 vp
  have q := profile_actB hG vp hu.jet4
  rw [add_comm m l] at q
  refine (p.fun_sub q).cong ?_
  intro X
  rw [cur_eq, cur_eq, jet_tick f hv.reg, map_add, map_smul,
    map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_sub]
  abel

theorem cur_smul_right (G : Rest) {v : MF} (hv : Reg v) (u : MF) (c : KC) :
    G.cur u (c • v) = c • G.cur u v := by
  rw [Rest.cur, Rest.cur, bcur_smul_left G hv, bcur_smul_right G hv, smul_sub]

theorem reg_cur (hG : G.Live) {u v : MF} (hu : Reg u) (hv : Reg v) :
    Reg (G.cur u v) :=
  (reg_bcur hG hu hv).sub (reg_bcur hG hv hu)

theorem div_cur [WAction.Theory] (hG : G.Live) {u v : MF} (hu : Reg u) (hv : Reg v)
    (su : SymF u) (sv : SymF v) (X) :
    ∑ i, Cal.D i (fun Y => G.cur u v Y i) X =
      EE.pair (u X) (G.L v X) - EE.pair (v X) (G.L u X) := by
  rw [EE.pair_comm (u X), EE.pair_comm (v X)]
  exact WAction.Theory.green_identity (G.lam : KC) (metricAt_c hG X) (volumeAt hG X)
    ⟨hu.niceM X, .of_forall su⟩ ⟨hv.niceM X, .of_forall sv⟩

variable [IntegrationTheory] [GenericTheory] [WAction.Theory]

/-! ## Current and formal symmetry -/

open WAction (div)

theorem pave_div {j : VF} (hj : Profile 0 j) :
    pave (div j) = 0 := by
  change pave (fun X => ∑ i, Cal.D i (fun Y => j Y i) X) = 0
  rw [pave_sum]
  exact Finset.sum_eq_zero fun i _ => (hj.apply i).pave_D i

section
variable (hG : G.Valid) {l : Label} {u v : MF}
include hG

theorem couple_L (hu : Reg u) (hv : Reg v) (fu : Flo (-l) u) (fv : Flo l v)
    (su : SymF u) (sv : SymF v) (h : Short u ∨ Short v) :
    couple u (G.L v) = couple v (G.L u) := by
  have p : Profile 0 (G.cur u v) := by
    have a := flo_bcur hG hu hv fu fv
    have b := flo_bcur hG hv hu fv fu
    rw [neg_add_cancel] at a
    rw [add_neg_cancel] at b
    exact ⟨reg_cur hG.live hu hv, (short_bcur G h).sub (short_bcur G h.symm), a.sub b⟩
  rw [← sub_eq_zero, couple, couple, ← pave_sub]
  simp only [← div_cur hG.live hu hv su sv]
  exact pave_div p

theorem listen_L (hu : Profile l u) (hv : Profile l v)
    (su : SymF u) (sv : SymF v) :
    listen u (G.L v) = listen (G.L u) v := by
  rw [listen, listen, ← L_bar hG.live hu.reg, couple_comm _ v]
  exact couple_L hG hu.bar.reg hv.reg hu.bar.flo hv.flo su.bar sv (.inl hu.bar.short)

end

/-! ## Current flux -/

private theorem div_mod {j k : VF} (hj : Reg j) (hk : Reg k)
    {t : K4 → KC} (ht : Reg t) (X) :
    div (fun Y => j Y - t Y • k Y) X =
      div j X - t X * div k X - ∑ i, Cal.D i t X * k X i := by
  change (∑ i, Cal.D i (fun Y => j Y i - t Y * k Y i) X) =
    (∑ i, Cal.D i (fun Y => j Y i) X) -
    t X * (∑ i, Cal.D i (fun Y => k Y i) X) - _
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Cal.D_sub (hj.niceV X i) ((ht.nice X).mul (hk.niceV X i)),
    Cal.D_mul (ht.nice X) (hk.niceV X i)]
  abel

section
variable {u v : MF} (f : Frame)

theorem div_cur' (hG : G.Live) (hu : Reg u) (hv : Reg v) (su : SymF u) (sv : SymF v) (X) :
    div (G.cur u v) X =
      EE.pair (u X) (G.L v X) - EE.pair (v X) (G.L u X) :=
  div_cur hG hu hv su sv X

theorem div_tickCur (hG : G.Live) (hu : Reg u) (hv : Reg v) (su : SymF u) (sv : SymF v) (X) :
    div (fun Y => G.cur u (tick f v) Y - bell f Y • G.cur u v Y) X =
      EE.pair (u X) (G.strike f.t v X) -
        ∑ i, ((Cal.D i f.t X : K) : KC) * G.cur u (KC.I • v) X i := by
  have r := reg_tick f hv
  rw [div_mod (reg_cur hG hu r) (reg_cur hG hu hv) (reg_bell f)]
  congr 1
  · rw [div_cur' hG hu r su (sym_tick f sv), div_cur' hG hu hv su sv,
      strike_eq, Pi.sub_apply, EE.pair_sub, show tick f (G.L v) X = _ • _ from rfl,
      EE.pair_smul]
    have e : EE.pair (tick f v X) (G.L u X) = bell f X * EE.pair (v X) (G.L u X) :=
      EE.smul_pair ..
    rw [e, mul_sub]
    abel
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [D_bell_eq, cur_smul_right G hv, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      mul_comm KC.I ((Cal.D i f.t X : K) : KC), mul_assoc]

theorem cur_strike (hG : G.Valid) {l} (hu : Profile l u) (hv : Profile l v)
    (su : SymF u) (sv : SymF v) :
    pave (fun X => ∑ i, ((Cal.D i f.t X : K) : KC) * G.cur (bar u) (KC.I • v) X i)
      = listen u (G.strike f.t v) := by
  have p := profile_tickCur hG f hu.bar hv
  rw [neg_add_cancel] at p
  have h := pave_div p
  rw [funext (div_tickCur f hG.live hu.bar.reg hv.reg su.bar sv), pave_sub] at h
  exact (sub_eq_zero.mp h).symm

end

theorem currentLaw (hG : G.Valid) : G.CurrentLaw where
  bcur_eq := bcur_eq hG.live
  bcur_add_left := bcur_add_left G
  bcur_add_right := bcur_add_right G
  bcur_smul_left := bcur_smul_left G
  bcur_smul_right := bcur_smul_right G
  reg_bcur := reg_bcur hG.live
  short_bcur _ _ := short_bcur G
  flo_bcur := flo_bcur hG
  profile_bcur := profile_bcur hG
  div_cur := div_cur hG.live
  couple_L := couple_L hG
  listen_L := listen_L hG
  profile_strike h f := profile_strike f hG h
  cur_strike hu hv su sv f := cur_strike f hG hu hv su sv

section

/-! ## Testing with columns -/

variable {l : Label} {Y f u : MF} {a s : KC}

theorem listen_eqn (h : G.Solution l Y f a u s) {v} (sv : Light v) :
    listen v (G.L u) + listen v f = s * listen v Y := by
  rw [← listen_add_right, ← sv.listen_keepOff_right, h.eqn, listen_smul_right]

theorem listen_solution (hG : G.Valid) (h : G.Solution l Y f a u s)
    {v} (hv : Profile l v) (sv : Light v) :
    listen (G.L v) u + listen v f = s * listen v Y := by
  rw [← listen_L hG hv h.profile sv.sym h.light.sym]
  exact listen_eqn h sv

variable {X : MF} {z : KC} (k : G.Solution l Y 0 1 X z)
include k

theorem listen_L_col {v} (sv : Light v) :
    listen v (G.L X) = z * listen v Y := by
  simpa only [listen_zero_right, add_zero] using listen_eqn k sv

theorem listen_col {v} (sv : Light v) :
    listen (G.L X) v = conj z * listen Y v := by
  rw [← conj_listen, listen_L_col k sv, map_mul, conj_listen]

theorem listen_col_Y : listen X Y = 1 := by
  rw [← conj_listen, k.obs, map_one]

theorem conj_col (hG : G.Valid) : conj z = z := by
  have e := listen_L_col k k.light
  rw [listen_L hG k.profile k.profile k.light.sym k.light.sym, listen_col k k.light, k.obs,
    listen_col_Y k, mul_one, mul_one] at e
  exact e

theorem sec_solution (hG : G.Valid) (h : G.Solution l Y f a u s) :
    s = listen X f + z * a := by
  have e := listen_solution hG h k.profile k.light
  rw [listen_col k h.light, conj_col k hG, h.obs, listen_col_Y k, mul_one] at e
  rw [← e, add_comm]

end

section
variable {l : Label} {Y X₀ X : MF} {z₀ z : KC} {δ : K} (f : Frame)

/-- Column comparison along modulation. -/
theorem col_shift (hG : G.Valid)
    (h₀ : G.Solution l Y 0 1 X₀ z₀)
    (h : G.Solution (f.lab (δ,0) + l) (f.modulate δ Y) 0 1 X z) :
    z - z₀ = (δ : KC) *
      (listen X (f.modulate δ (G.strike f.t X₀)) +
        (δ : KC) * listen X (f.modulate δ (highStrike G f X₀))) := by
  have a := listen_L hG h.profile (h₀.profile.modulate f δ)
    h.light.sym (h₀.light.modulate f δ).sym
  have b : listen X (f.modulate δ (G.L X₀)) = z₀ := by
    have e := listen_L_col h₀ (h.light.modulate f (-δ))
    rwa [f.listen_modulate_swap, f.listen_modulate_swap, neg_neg, listen_col_Y h, mul_one] at e
  rw [listen_col h (h₀.light.modulate f δ), conj_col h hG,
    f.listen_modulate, h₀.obs, mul_one,
    L_modulate f hG.live h₀.profile.reg, f.modulate_add, listen_add_right, b,
    f.modulate_smul, listen_smul_right, f.modulate_add, listen_add_right,
    f.modulate_smul, listen_smul_right] at a
  rw [← a, add_sub_cancel_left]

end

/-! ## Lifted pairings -/

open Set

theorem compact_strip (p : ℝ) :
    ∃ s : Set K, CompactZ s ∧ (∀ x ∈ s, Price p x) ∧ (∀ x, High p x → x ∈ s) := by
  refine ⟨_, (boxZ (-mon p) (mon p)).compact_set, ?_⟩
  rw [boxZ_set_k, uIcc_of_le (neg_le_self (mon_pos p).le)]
  exact ⟨fun _ h => Price.of_mon (abs_le.mpr h), fun _ h => abs_le.mp h.abs_lt_mon.le⟩

section
variable {A R : Type} [Reps A R] {s : Set A}

theorem liftsOn_pave {F : A → K4 → KC}
    (h : LiftsOn (Function.uncurry F) (s ×ˢ univ))
    {p} (supp : ∀ t ∈ s, ∀ X, F t X ≠ 0 → Price p (X 2)) :
    LiftsOn (fun t => pave (F t)) s := by
  let g (t : A) (w x : K) := F t (section4 x (2*K.pi*w))
  refine LiftsOn.integralZ_finite (μ := unitZ) (f := fun t w => ∫ᶻ x, g t w x) ?_
  refine LiftsOn.integralZ (μ := volumeZ) (f := Function.uncurry g) ?_ ?_
  · exact h.comp (.pair (.fst (.fst .id))
      (liftsOn_section (.snd .id) (.mul (.const (2*K.pi)) (.snd (.fst .id)))))
      (fun _ h => ⟨h.1.1,trivial⟩)
  · obtain ⟨q,hq⟩ := exists_lt p
    obtain ⟨_,c,_,i⟩ := compact_strip q
    exact ⟨_,c,subset_univ _,fun _ h _ _ e => i _ ((supp _ h.1 _ e).high hq)⟩

theorem liftsOn_listen {u v : A → MF}
    (hu : LiftsOn (Function.uncurry u) (s ×ˢ univ))
    (hv : LiftsOn (Function.uncurry v) (s ×ˢ univ))
    {p} (supp : ∀ t ∈ s, ∀ X, v t X ≠ 0 → Price p (X 2)) :
    LiftsOn (fun t => listen (u t) (v t)) s := by
  refine liftsOn_pave (p := p) (F := fun t X => EE.pair (bar (u t) X) (v t X)) ?_ ?_
  · exact .sum (s := Finset.univ) fun i _ => .sum (s := Finset.univ) fun j _ =>
      (hu.entry i j).conj.mul (hv.entry i j)
  · intro t h X e
    exact supp t h X fun z => e (by rw [z, EE.pair_zero])

end

theorem liftsOn_modTest (f : Frame) {s : Set K} {X : K → MF} {u : MF}
    (hX : LiftsOn (Function.uncurry X) (s ×ˢ univ)) (hu : Reg u) (hs : Short u) :
    LiftsOn (fun δ => listen (X δ) (f.modulate δ u)) s := by
  obtain ⟨p,hp⟩ := hs
  refine liftsOn_listen (p := p) hX ?_ ?_
  · exact ((LiftsOn.id.fst).mul (.linear (.snd .id) f.tLin)).phase.smul
      ((LiftsOn.id.snd).post hu.lifts)
  · exact fun δ _ Y e => hp Y fun z => e (by rw [Frame.modulate, z, smul_zero])

/-- Lifted maps are continuous locally. Here, just at zero. -/
theorem lim_of_lifts {r} {f : K → KC} (hf : LiftsOn f (disc r 0)) :
    LimZ (puncturedZ 0) f (f 0) := by
  intro p
  obtain ⟨q,hq⟩ := exists_gt r
  obtain ⟨s,c,h,i⟩ := compact_strip q
  have hf' : LiftsOn f s := hf.mono fun x hx => by
    rw [mem_disc, sub_zero]
    exact (h x hx).high hq
  let P (n : ℕ) (x : K) := ¬Price n x ∨ High p (f x - f 0)
  have d (n) : DetectOn s (P n) :=
    .or (.not_price .id _) (.high (hf'.sub (.const _)) _)
  have cover (x : K) : ∃ n, P n x := by
    by_cases e : x = 0
    · exact ⟨0, .inr (by simp [e])⟩
    · obtain ⟨b,hb⟩ := exists_low e
      obtain ⟨n,hn⟩ := exists_nat_gt b
      exact ⟨n,.inl (fun h => hb (h.high hn))⟩
  obtain ⟨n,hn⟩ := c.uniform_cover d
    (fun _ _ _ _ h => Or.imp (fun i p => i (p.mono (Nat.cast_le.mpr h))) id)
    (fun x _ => cover x)
  filter_upwards [(LimZ.punctured (x := (0 : K))).high q,
    (LimZ.punctured (x := (0 : K))) n] with x hx hx'
  rw [sub_zero] at hx hx'
  exact ((hn x (i x hx)).resolve_left (not_not.mpr hx')).price

/-- Reading off a derivative from a liftable difference quotient. -/
private theorem slope {r} {d : K → K} {q : K → KC} (hd : HolAt d 0)
    (hq : LiftsOn q (disc r 0))
    (h : ∀ x ∈ disc r 0, (d x : KC) - d 0 = (x : KC) * q x) :
    ((difZ d 0 1 : K) : KC) = q 0 := by
  have hc : HasDifZ (fun x => (d x : KC)) 0 1 ((difZ d 0 1 : K) : KC) :=
    (hd.hasDifZ _).linear (Algebra.linearMap K KC)
  refine hc.uniq (hasDifZ_iff_limZ.mpr ((lim_of_lifts hq).congr ?_))
  filter_upwards [eventually_ne_puncturedZ, (LimZ.punctured (x := (0 : K))).high r] with x e hx
  rw [smul_eq_mul, mul_one, zero_add, h x hx,
    show (x : KC) * q x = x • q x from (Algebra.smul_def ..).symm, inv_smul_smul₀ e]

/-! ## Impedance derivative -/

theorem impedance_dif (hG : G.Valid) (f : Frame)
    {l : Label} {Y : MF} {X : K → MF} {d : K → K} {r : ℝ}
    (h : ∀ δ ∈ disc r 0,
      G.Solution (f.lab (δ,0) + l) (f.modulate δ Y) 0 1 (X δ) (d δ : KC))
    (hd : HolAt d 0)
    (hX : LiftsOn (Function.uncurry X) (disc r 0 ×ˢ univ)) :
    ((difZ d 0 1 : K) : KC) = listen (X 0) (G.strike f.t (X 0)) := by
  have h₀ := h 0 mem_disc_self
  have hz : f.lab (0,0) = 0 :=
    add_left_cancel ((f.lab_add 0 0).symm.trans (by rw [add_zero, add_zero]))
  rw [hz, zero_add, f.zero_modulate] at h₀
  have a := profile_strike f hG h₀.profile
  have b := profile_highStrike f hG h₀.profile
  have lift := (liftsOn_modTest f hX a.reg a.short).add
    (LiftsOn.id.ofK.mul (liftsOn_modTest f hX b.reg b.short))
  have e := slope hd lift (fun x hx => col_shift f hG h₀ (h x hx))
  simpa only [f.zero_modulate, KC.ofK_zero, zero_mul, add_zero] using e

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.ProfileProof
