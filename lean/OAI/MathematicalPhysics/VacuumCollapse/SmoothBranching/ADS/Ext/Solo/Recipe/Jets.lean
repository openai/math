module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo.Recipe
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo.Tuning
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Ward

/-!
# Wave jet calculus

## Exact scaling and the linear/nonlinear split

Stripping one carrier (also the *opposite* carrier) leaves
a product-rule jet with the linear symbol, subprincipal and slow
operator costs of the field equation. For a label, this gives
the exact contribution to density from the top coefficient.
Transfer to normalized variables; the remaining lower-interaction
density is now itself computed on normalized jets and ready
for direct comparison to the principal (flat/tree) calculation.
No quantitative reconstruction bounds for this step.

## Quantitative comparison with plane waves

Couple families for stencil analysis (varying the packet)
and for phase averaging (varying a shift). Width and uniform
price bounds give joint lifting of differentiated quantities
and bounds on their stencil coefficients (`Tuning`).

Together with the jet product rule, we track the jets
against the corresponding plane waves on a fixed geometry,
gaining carrier rate (less one differentiation) in the
stencil analysis of errors.

## Two density comparisons

Via `FolioTheory` transfer through the density polynomials.
For bounds even on the full label, charge a possible enhancement
on labels that can contain a 23-set. For the actual approximation
of nonlinear interactions we exclude enhanced inputs entirely:
at any proper label we need only strictly lower inputs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo.Recipe

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
noncomputable section
open scoped RealArith

section
open ZoomCalc Filter EE.Spot
open scoped Matrix

variable [Zoom]

open Cal

variable {c : Scene} {σ : Type} [Fintype σ] {b : Band σ} {l : Line σ} {z : K4}

/-! ## Differentiating after stripping -/

theorem near (h : c.Good) (hz : z ∈ c.D) : ∀ᶠx in hood z, x ∈ c.D :=
  h.slab.stable.near hz

theorem bg_metric (h : c.Good) (hz : z ∈ c.D) : EE.IsMetric (c.bg z) :=
  ⟨(h.ready hz).bg_symm, isUnit_iff_ne_zero.mpr (h.ready hz).det⟩

theorem mu_ne (h : c.Good) (hz : z ∈ c.D) : c.μ z ≠ 0 := by
  have : c.μ z ^ 2 ≠ 0 := by rw [(h.ready hz).vol]; exact neg_ne_zero.mpr (h.ready hz).det
  exact fun e => this (by rw [e]; simp)

def freq (c : Scene) := KC.I * c.n

theorem freq_ne (h : c.Good) : freq c ≠ 0 :=
  mul_ne_zero KC.I_ne_zero h.n.ne_zero

/-- A nonvanishing phase factor with prescribed momentum. -/
structure Carrier (c : Scene) (e : K4 → KC) (k : K4 → SW.Vec KC) : Prop where
  ne : ∀ ⦃z⦄, z ∈ c.D → e z ≠ 0
  nice : ∀ ⦃z⦄, z ∈ c.D → nice e z
  mom : ∀ ⦃z⦄, z ∈ c.D → niceV k z
  diff : ∀ ⦃z⦄, z ∈ c.D → ∀ i, D i e z = freq c * k z i * e z

namespace Carrier
variable [ZoomTheory] {e e' : K4 → KC} {k k' : K4 → SW.Vec KC}

theorem const {a : KC} (ha : a ≠ 0) : Carrier c (fun _ => a) (fun _ => 0) where
  ne _ _ := ha
  nice _ _ := nice_const _
  mom _ _ := .const _
  diff _ _ i := by rw [D_const, Pi.zero_apply, mul_zero, zero_mul]

theorem mul (h : Carrier c e k) (h' : Carrier c e' k') :
    Carrier c (fun z => e z * e' z) (fun z => k z + k' z) where
  ne _ hz := mul_ne_zero (h.ne hz) (h'.ne hz)
  nice _ hz := (h.nice hz).mul (h'.nice hz)
  mom _ hz := (h.mom hz).add (h'.mom hz)
  diff _ hz i := by
    rw [D_mul (h.nice hz) (h'.nice hz), h.diff hz, h'.diff hz, Pi.add_apply]
    ring

theorem mul_const (h : Carrier c e k) {a : KC} (ha : a ≠ 0) :
    Carrier c (fun z => e z * a) k := by
  simpa using h.mul (const ha)

theorem inv (h : Carrier c e k) : Carrier c (fun z => (e z)⁻¹) (-k) where
  ne _ hz := inv_ne_zero (h.ne hz)
  nice _ hz := (h.nice hz).inv (h.ne hz)
  mom _ hz := (h.mom hz).neg
  diff _ hz i := by
    rw [D_inv (h.nice hz) (h.ne hz), h.diff hz, Pi.neg_apply, Pi.neg_apply]
    field_simp [h.ne hz]

theorem d2 (h : Carrier c e k) (hc : c.Good) (hz : z ∈ c.D) (i j) :
    D i (D j e) z =
      freq c * dv k z i j * e z + freq c * k z j * (freq c * k z i * e z) := by
  have ev : D j e =ᶠ[hood z] fun x => freq c * k x j * e x :=
    (near hc hz).mono (fun _ hx => h.diff hx j)
  rw [D_congr ((h.nice hz).diff _) ev,
    D_mul ((nice_const _).mul (h.mom hz j)) (h.nice hz),
    D_const_mul _ (h.mom hz j), h.diff hz]
  rfl

theorem closed (h : Carrier c e k) (hc : c.Good) (hz : z ∈ c.D) (i j) :
    dv k z i j = dv k z j i := by
  have eq := D_comm (h.nice hz) i j
  rw [h.d2 hc hz, h.d2 hc hz, mul_left_comm (_ * k z j), add_left_inj] at eq
  exact mul_left_cancel₀ (freq_ne hc) (mul_right_cancel₀ (h.ne hz) eq)

end Carrier

/-- Tensor field with a phase factor singled out. -/
structure Stripped (c : Scene) (e : K4 → KC) (k : K4 → SW.Vec KC)
    (Y y : MF) : Prop extends Carrier c e k where
  scene : c.Good
  slow : ∀ ⦃z⦄, z ∈ c.D → niceM y z
  eqn : ∀ ⦃z⦄, z ∈ c.D → Y z = e z • y z

namespace Stripped
variable {e : K4 → KC} {k : K4 → SW.Vec KC} {Y y : MF}

def deriv (c : Scene) (k : K4 → SW.Vec KC) (y : MF) (i : Fin 4) (z : K4) :=
  dm y z i + (freq c * k z i) • y z

variable (h : Stripped c e k Y y)
include h

theorem germ (hz : z ∈ c.D) : (fun x => e x • y x) =ᶠ[hood z] Y :=
  (near h.scene hz).mono fun _ hx => (h.eqn hx).symm

variable [ZoomTheory]

theorem fast (hz : z ∈ c.D) : niceM Y z :=
  ((h.slow hz).smul (h.nice hz)).congr (h.germ hz)

theorem step (i : Fin 4) :
    Stripped c e k (fun z => dm Y z i) (deriv c k y i) where
  toCarrier := h.toCarrier
  scene := h.scene
  slow _ hz :=
    (nice_dm (h.slow hz) i).add ((h.slow hz).smul ((nice_const _).mul (h.mom hz i)))
  eqn _ hz := by
    rw [dm_congr (h.fast hz) (h.germ hz).symm,
      dm_smul (h.nice hz) (h.slow hz), h.diff hz, deriv,
      smul_add, smul_smul, mul_comm (e _), add_comm]

/-- Stripping product-rule jet. -/
theorem rule [ArcTheory] (r : K4 → Rod KC)
    (hr : ∀ ⦃z⦄, z ∈ c.D →
      r z = (e z)⁻¹ • (Rod.spot Y z).scale c.n⁻¹) :
    Line.PhaseJet c k r := by
  have base {x} (hx : x ∈ c.D) : (r x).g = y x := by
    rw [hr hx]
    change (e x)⁻¹ • Y x = _
    rw [h.eqn hx, inv_smul_smul₀ (h.ne hx)]
  have dg {x} (hx : x ∈ c.D) i : (r x).dg i = c.n⁻¹ • deriv c k y i x := by
    rw [hr hx]
    change (e x)⁻¹ • c.n⁻¹ • dm Y x i = _
    rw [(h.step i).eqn hx, smul_comm _ c.n⁻¹, inv_smul_smul₀ (h.ne hx)]
  constructor
  · intro z hz i
    rw [dg hz]
    have ev : y =ᶠ[hood z] fun x => (r x).g :=
      (near h.scene hz).mono fun _ hx => (base hx).symm
    rw [← dm_D (niceM_zoom.mp ((h.slow hz).congr ev)),
      ← dm_congr (h.slow hz) ev, base hz, deriv, smul_add, smul_smul, add_comm]
    rw [show c.n⁻¹ * (freq c * k z i) = KC.I * k z i by unfold freq; field_simp [h.scene.n.ne_zero]]
  · intro z hz i j
    have ev : (fun x => c.n⁻¹ • deriv c k y j x) =ᶠ[hood z] fun x => (r x).dg j :=
      (near h.scene hz).mono fun _ hx => (dg hx j).symm
    have nice := ((h.step j).slow hz).smul (nice_const c.n⁻¹)
    rw [← dm_D (niceM_zoom.mp (nice.congr ev)),
      ← dm_congr nice ev, dm_const_smul _ ((h.step j).slow hz),
      dg hz, hr hz, Pi.smul_apply]
    change (e z)⁻¹ • c.n⁻¹ ^ 2 • dm (fun x => dm Y x j) z i = _
    rw [((h.step j).step i).eqn hz, smul_comm _ (c.n⁻¹ ^ 2), inv_smul_smul₀ (h.ne hz)]
    rw [deriv, smul_add, smul_smul, smul_smul, smul_smul, add_comm]
    rw [show c.n⁻¹ ^ 2 * (freq c * k z i) = (KC.I * k z i) * c.n⁻¹ by
      unfold freq; field_simp [h.scene.n.ne_zero], pow_two]
  · intro z hz i j
    rw [hr hz]
    change (e z)⁻¹ • c.n⁻¹ ^ 2 • ddm Y z i j = (e z)⁻¹ • c.n⁻¹ ^ 2 • ddm Y z j i
    rw [ddm_comm (h.fast hz)]

theorem dm_eq (hz : z ∈ c.D) :
    dm Y z =
      fun i => e z • (dm y z i + (freq c * k z i) • y z) :=
  funext fun i => (h.step i).eqn hz

theorem ddm_eq (hz : z ∈ c.D) :
    ddm Y z = fun i j => e z • (ddm y z i j +
      freq c • (dv k z i j • y z + k z i • dm y z j + k z j • dm y z i) +
      (freq c ^ 2 * k z i * k z j) • y z) := by
  funext i j
  refine (((h.step j).step i).eqn hz).trans ?_
  apply congrArg
  unfold deriv
  have hk := (nice_const (freq c)).mul (h.mom hz j)
  rw [dm_add (nice_dm (h.slow hz) j) ((h.slow hz).smul hk), Pi.add_apply,
    dm_smul hk (h.slow hz), D_const_mul _ (h.mom hz j), dv_apply,
    show dm (fun x => dm y x j) z i = ddm y z i j from rfl,
    smul_add, smul_add, smul_add]
  simp only [smul_smul]
  rw [show (freq c * k z i) * (freq c * k z j) = freq c ^ 2 * k z i * k z j by ring]
  exact (show ∀ a b c d e : KM, a + (b + c) + (d + e) = a + (b + d + c) + e from by
    intros; ac_rfl) _ _ _ _ _

theorem cost [SW.Theory] (hz : z ∈ c.D) (hs : (Y z).IsSymm) :
    linDensity c.Λ c.μ c.bg Y z = (e z * c.n ^ 2) • c.linearCost k y z := by
  have hs' : (y z).IsSymm := by
    rw [← inv_smul_smul₀ (h.ne hz) (y z), ← h.eqn hz]
    exact hs.smul _
  have inv := Matrix.mul_nonsing_inv _ (bg_metric h.scene hz).isUnit_det
  rw [linDensity, h.eqn hz, h.dm_eq hz, h.ddm_eq hz,
    SW.Theory.expanding _ _ (h.scene.ready hz).bg_symm inv _ _ _ _ (h.closed h.scene hz) hs',
    mul_smul (e z)]
  apply congrArg
  rw [Scene.linearCost, linDensity, smul_add, smul_add,
    smul_inv_smul₀ (pow_ne_zero 2 h.scene.n.ne_zero),
    smul_smul, smul_smul,
    show c.n ^ 2 * (KC.I * c.μ z / c.n) = freq c * c.μ z by unfold freq; field_simp [h.scene.n.ne_zero],
    show freq c ^ 2 = -(c.n ^ 2) by rw [freq, mul_pow, KC.I_sq, neg_one_mul],
    neg_mul, neg_smul, sub_neg_eq_add]

end Stripped

/-! ### The two stripping conventions -/

/-- Complement enhancement on the opposite carrier. -/
def feeOpp (c : Scene) (l : Line σ) (i : σ) (z : K4) :=
  (l.theta i z)⁻¹ * c.enh (rest i)

section
variable (h : l.Good c b)
include h

theorem leaf (i : σ) : Carrier c (l.theta i) (l.k i) where
  ne _ hz := (h.pitch.theta i hz).ne_zero
  nice _ hz := h.pitch.hol i hz
  mom _ hz := niceV_zoom.mpr ((h.pitch.k i).atZ hz)
  diff _ hz := h.pitch.diff i hz

theorem feeOpp_mul (i : σ) (hz : z ∈ c.D) :
    feeOpp c l i z * l.payment z = l.factor c (rest i) z := by
  classical
  have hp : l.theta i z * l.phase (rest i) z = l.payment z := by
    rw [Line.phase, Line.payment, Line.phase, rest_eq]
    simpa using Finset.prod_mul_prod_compl ({i}:Finset σ) (fun j => l.theta j z)
  rw [feeOpp, mul_right_comm, ← hp,
    inv_mul_cancel_left₀ (h.pitch.theta i hz).ne_zero, Line.factor]

theorem y_empty (hz : z ∈ c.D) : l.y c ∅ z = c.bg z := by
  simp [Line.y, Line.factor, Line.phase, Scene.enh, h.bg hz]

theorem y_top (hz : z ∈ c.D) : l.y c Finset.univ z = 0 := by
  rw [Line.y, h.top hz, smul_zero]

theorem y_some (I : Finset σ) : ∃ p, Quality c.D c.R c.w p (l.y c I) := by
  by_cases he : I = ∅
  · subst I
    exact ⟨_, (h.scene.bg.narrow le_rfl h.scene.tariff.g_lt_w.le).congr h.scene.stable_w
      (fun _ hz => (y_empty h hz).symm)⟩
  by_cases hu : I = Finset.univ
  · subst I
    exact ⟨0, Quality.zero.congr h.scene.stable_w (fun _ hz => (y_top h hz).symm)⟩
  exact h.y (proper_iff.mpr ⟨he, hu⟩)

variable [ZoomTheory]

theorem phase (I : Finset σ) : Carrier c (l.phase I) (l.kSum I) := by
  classical
  unfold Line.phase Line.kSum
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact .const one_ne_zero
  | @insert i I hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (leaf h i).mul ih

theorem strip (I : Finset σ) :
    Stripped c (l.factor c I) (l.kSum I) (l.Y I) (l.y c I) where
  toCarrier := (phase h I).mul_const (h.scene.enh_ne I)
  scene := h.scene
  slow _ hz := by
    obtain ⟨p, hp⟩ := y_some h I
    exact niceM_zoom.mpr (hp.width.atZ hz)
  eqn _ hz := (h.factor_y hz I).symm

theorem stripOpp (i : σ) :
    Stripped c (feeOpp c l i) (-l.k i) (l.Y (rest i)) (l.yOpp c i) where
  toCarrier := (leaf h i).inv.mul_const (h.scene.enh_ne _)
  scene := h.scene
  slow _ hz := ((strip h (rest i)).slow hz).smul ((phase h Finset.univ).nice hz)
  eqn _ hz := by rw [Line.yOpp, smul_smul, feeOpp_mul h i hz, h.factor_y hz]

variable [ArcTheory]

theorem jetRule (I : Finset σ) :
    Line.PhaseJet c (l.kSum I) (l.jet c I) :=
  (strip h I).rule _ fun _ _ => rfl

theorem jetOppRule (i : σ) :
    Line.PhaseJet c (-l.k i) (l.jetOpp c i) := by
  apply (stripOpp h i).rule
  intro x hx
  rw [Line.jetOpp, Line.jet, smul_smul, ← feeOpp_mul h i hx, mul_inv_rev,
    mul_inv_cancel_left₀ (h.payment hx).ne_zero]

end

/-! ### Actual series -/
section

theorem series_head (h : l.Good c b) (hz : z ∈ c.D) : l.series 0 z = c.bg z := by
  rw [Line.series, ← MI.mark_empty, Series.squarefree_mark, h.bg hz]

variable [ZoomTheory]

theorem metric (h : l.Good c b) (hz : z ∈ c.D) : EE.Formal.IsMetricAt l.series z where
  det_ne := by rw [series_head h hz]; exact (h.scene.ready hz).det
  isSymmAt := by
    intro n
    simp only [Line.series, Series.squarefree]
    split
    · exact ⟨(strip h _).fast hz, (near h.scene hz).mono fun _ hx => h.symm _ hx⟩
    · exact ⟨niceM.const 0, Eventually.of_forall fun _ => Matrix.isSymm_zero⟩

theorem vol (h : l.Good c b) (hz : z ∈ c.D) :
    EE.Formal.IsVolumeAt l.series (l.vol c) z :=
  (metric h hz).isVolumeAt (h.scene.μ.width.atZ hz)
    ((near h.scene hz).mono fun _ hx => by rw [series_head h hx]; exact (h.scene.ready hx).vol)

end

variable (c l z)

def raw := Coffer.form c.Λ c.μ l.series z

omit [Fintype σ] in
theorem raw_jet (I : Finset σ) : (raw c l z).jet I = Rod.spot (l.Y I) z := by
  rw [raw, Coffer.form_jet, Line.series, Series.squarefree_mark]

theorem raw_density (I : Finset σ) : (raw c l z).density I = l.F c I z :=
  Coffer.form_density ..

theorem raw_upper (I : Finset σ) : (raw c l z).upper I = l.up I z :=
  Coffer.form_upper ..

section
variable [ZoomTheory] {c l z}

theorem raw_empty (h : l.Good c b) (hz : z ∈ c.D) :
    (raw c l z).jet ∅ = Rod.spot c.bg z := by
  rw [raw_jet]
  exact Rod.spot_congr ((strip h _).fast hz) ((near h.scene hz).mono fun _ hx => h.bg hx)

theorem scale [FolioTheory] (h : l.Good c b) (hz : z ∈ c.D) (a : σ → KC) (I : Finset σ) :
    (l.scale a).F c I z = (∏ i ∈ I, a i) • l.F c I z := by
  have r : (raw c l z).Rotation (raw c (l.scale a) z) I 1 1 a := by
    refine ⟨by rw [one_pow, one_mul]; rfl, by rw [one_mul]; rfl, ?_⟩
    intro J _
    rw [raw_jet, raw_jet, Rod.scale_one]
    exact Rod.spot_const_smul _ ((strip h _).fast hz)
  rw [← raw_density, ← raw_density, r.facts.density, one_pow, one_mul, one_mul]

end

/-! ### Normalized series. -/

def full : Coffer σ KC :=
  ⟨c.n⁻¹ ^ 2 * c.Λ, c.μ z, Rod.make (fun I => c.enh I • l.jet c I z)⟩

def stripLeaf (l : Line σ) (z : K4) (i : σ) := (l.theta i z)⁻¹

omit [Fintype σ] in
theorem full_jet (I : Finset σ) :
    (full c l z).jet I = c.enh I • l.jet c I z :=
  Rod.make_part ..

omit [Fintype σ] in
theorem leaf_prod (I : Finset σ) : ∏ i ∈ I, stripLeaf l z i = (l.phase I z)⁻¹ := by
  simp only [stripLeaf, Finset.prod_inv_distrib, Line.phase]

variable {c l z}

section
variable (h : l.Good c b) (hz : z ∈ c.D) (I : Finset σ)

include h hz in
theorem full_root :
    (full c l z).root = c.bg z := by
  rw [← Coffer.jet_empty_g, full_jet]
  change c.enh (∅:Finset σ) • (l.jet c ∅ z).g = _
  rw [Line.jet_g, y_empty h hz]
  simp [Scene.enh]

include h

theorem enh_inv_factor :
    c.enh I * (l.factor c I z)⁻¹ = (l.phase I z)⁻¹ := by
  rw [Line.factor, mul_inv_rev, mul_inv_cancel_left₀ (h.scene.enh_ne I)]

theorem rotate :
    (raw c l z).Rotation (full c l z) I c.n⁻¹ 1 (stripLeaf l z) where
  Λ := rfl
  μ := (one_mul _).symm
  jet J _ := by
    rw [raw_jet, full_jet, Line.jet, leaf_prod, smul_smul, enh_inv_factor h]

variable [FolioTheory]

theorem full_density :
    (full c l z).density I = c.enh I • l.f c I z := by
  rw [(rotate h I).facts.density, leaf_prod, raw_density, Line.f,
    smul_smul, mul_inv, ← mul_assoc, enh_inv_factor h, one_mul, inv_pow, mul_comm]

theorem full_upper :
    (full c l z).upper I = c.enh I • l.u c I z := by
  rw [(rotate h I).facts.upper, leaf_prod, raw_upper, Line.u, smul_smul, enh_inv_factor h]

include hz

theorem pay_upper :
    l.payment z • (full c l z).upper Finset.univ = l.up Finset.univ z := by
  rw [full_upper h, smul_smul]
  exact h.factor_u hz _

theorem restore_christ :
    (raw c l z).christ I = (c.n * l.phase I z) • (full c l z).christ I := by
  rw [(rotate h I).facts.christ, leaf_prod, ← mul_inv,
    smul_inv_smul₀ (mul_ne_zero h.scene.n.ne_zero (h.phase hz I).ne_zero)]

end

/-! ### Splitting off linearization -/

open scoped Classical in
def cut (C : Coffer σ KC) (I : Finset σ) : Coffer σ KC :=
  ⟨C.Λ, C.μ, Rod.make (fun J => if J = I then 0 else C.jet J)⟩

section
open scoped Classical
omit [Fintype σ]
variable (C : Coffer σ KC) (I : Finset σ)

theorem cut_jet (J : Finset σ) :
    (cut C I).jet J = if J = I then 0 else C.jet J :=
  Rod.make_part ..

theorem cut_root (h : I ≠ ∅) : (cut C I).root = C.root := by
  rw [← Coffer.jet_empty_g, cut_jet, ite_eq_right (Ne.symm h), Coffer.jet_empty_g]

variable {C I}

theorem cut_rotate {D t δ θ} (r : C.Rotation D I t δ θ) :
    (cut C I).Rotation (cut D I) I t δ θ where
  Λ := r.Λ
  μ := r.μ
  jet J hj := by
    rw [cut_jet, cut_jet]
    split
    · have e : (0 : Rod KC).scale t = 0 := by
        change ((0, t • (0 : Fin 4 → KM), t ^ 2 • (0 : Fin 4 → Fin 4 → KM)) : Rod KC) = 0
        rw [smul_zero, smul_zero]
        rfl
      rw [e, smul_zero]
    · exact r.jet _ hj

end

section
variable [FolioTheory] [ZoomTheory]
variable (h : l.Good c b) (hz : z ∈ c.D) {I : Finset σ} (hi : I.Nonempty)
include h hz hi

theorem raw_diff :
    (raw c l z).density I - (cut (raw c l z) I).density I =
      linDensity c.Λ c.μ c.bg (l.Y I) z := by
  have same J (hj : J ⊂ I) : (raw c l z).jet J = (cut (raw c l z) I).jet J := by
    rw [cut_jet, ite_eq_right (Finset.ssubset_iff_subset_ne.mp hj).2]
  have root : (raw c l z).root = c.bg z := by
    rw [← Coffer.jet_empty_g, raw_empty h hz]; rfl
  rw [(raw c l z).facts.density_top hi (by rfl) (by rfl) same (root.symm ▸ bg_metric h.scene hz)
    (mu_ne h.scene hz), root, raw_empty h hz, cut_jet, ite_eq_left rfl, raw_jet]
  simp only [Rod.g, Rod.dg, Rod.ddg, Prod.fst_zero, Prod.snd_zero, sub_zero]
  rfl

variable [SW.Theory]

/-- Exact remainder formula:
after subtracting the linear cost from the normalized
density (with appropriate enhancement), there remains
precisely the density built from strictly lower coefficients. -/
theorem cut_density :
    (cut (full c l z) I).density I =
      c.enh I • (l.f c I z - c.linearCost (l.kSum I) (l.y c I) z) := by
  rw [smul_sub, ← full_density h,
    (cut_rotate (rotate h I)).facts.density, (rotate h I).facts.density,
    leaf_prod, one_mul,
    eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq, ← smul_sub,
    raw_diff h hz hi, (strip h I).cost hz (h.symm _ hz), smul_smul]
  have e : c.n⁻¹ ^ 2 * (l.phase I z)⁻¹ * (l.factor c I z * c.n ^ 2) = c.enh I := by
    rw [Line.factor]
    field_simp [h.scene.n.ne_zero, (h.phase hz I).ne_zero]
  rw [e]

end

section
variable [ZoomTheory] [SW.Theory] (h : l.Good c b) (hz : z ∈ c.D)
include h hz

theorem cost_opp (i : σ) :
    c.linearCost (-l.k i) (l.yOpp c i) z =
      l.payment z • c.linearCost (l.kSum (rest i)) (l.y c (rest i)) z := by
  have hs := h.symm (rest i) hz
  have e := ((stripOpp h i).cost hz hs).symm.trans ((strip h (rest i)).cost hz hs)
  rw [← feeOpp_mul h i hz, mul_right_comm _ (l.payment z), mul_smul _ (l.payment z)] at e
  exact smul_right_injective _ (mul_ne_zero ((stripOpp h i).ne hz)
    (pow_ne_zero _ h.scene.n.ne_zero)) e

theorem remOpp_eq (i : σ) :
    l.remOpp c b i z = l.payment z • l.rem c b (rest i) z := by
  rw [Line.remOpp, Line.fOpp, cost_opp h hz, ← smul_sub,
    smul_comm (c.enh _), mul_smul, ← smul_sub, Line.rem]
end

section
variable [FolioTheory]

theorem cut_singleton (C : Coffer σ KC) (i : σ) :
    (cut C {i}).density {i} = 0 := by
  classical
  have rot : (cut C {i}).Rotation (cut C {i}) {i} 1 1 (fun _ => 0) := by
    refine ⟨by rw [one_pow, one_mul], (one_mul _).symm, ?_⟩
    intro I hi
    rw [Rod.scale_one]
    rcases Finset.subset_singleton_iff.mp hi with rfl | rfl
    · rw [Finset.prod_empty, one_smul]
    · rw [cut_jet, ite_eq_left rfl, smul_zero]
  rw [rot.facts.density, Finset.prod_singleton, mul_zero, zero_smul]

variable [ZoomTheory] [SW.Theory] [ArcTheory]

theorem exactLine (h : l.Good c b) : l.Exact c where
  metric _ hz := metric h hz
  vol _ hz := vol h hz
  scale _ hz := scale h hz
  jet := jetRule h
  jetOpp := jetOppRule h
  singleton _ hz i := by
    have e := cut_density h hz (Finset.singleton_nonempty i)
    rw [cut_singleton, Line.kSum_singleton, Scene.enh,
      Finset.card_singleton, ite_eq_right (by decide), one_smul] at e
    exact sub_eq_zero.mp e.symm

end
end

section
open ZoomCalc
open scoped Matrix

variable [Zoom]

/-! ## The joint family -/

/-- Lines along stencil and averaging parameter.
We request joint liftability (averaging parameter
and spacetime) on just three inputs used here. -/
structure Batch (c : Scene) (σ ι : Type) [Fintype σ] [Fintype ι] where
  scene : c.Good
  size : Fintype.card σ = 24 ∨ Fintype.card σ = 2
  s : Swatch ι
  W : Set K
  band : K → ι → Band σ
  line : K → ι → Line σ
  ink : ∀ ⦃t⦄, t ∈ W → Inked s c (band t) (line t)
  cheap : ∀ ⦃t⦄, t ∈ W → CheapSet s c (line t)
  theta : ∀ a i, LiftsOn (fun x => (line x.1 a).theta i x.2) (W ×ˢ c.D)
  k : ∀ a i, LiftsOn (fun x => (line x.1 a).k i x.2) (W ×ˢ c.D)
  Y : ∀ a I, LiftsOn (fun x => (line x.1 a).Y I x.2) (W ×ˢ c.D)

/-- A parameter cell. -/
structure Cell (ι : Type) where
  a : ι
  t : K
  z : K4

namespace Batch

variable {c : Scene} {σ ι : Type} [Fintype σ] [Fintype ι] (B : Batch c σ ι)

abbrev b (x : Cell ι) := B.band x.t x.a
abbrev l (x : Cell ι) := B.line x.t x.a

abbrev Valid (x : Cell ι) := x.t ∈ B.W ∧ x.z ∈ c.D

theorem good {x} (hx : B.Valid x) : (B.l x).Good c (B.b x) :=
  (B.ink hx.1).good _

include B in
theorem tariff : c.toTariff.Good := B.scene.tariff

/-! ## Tracking a leading calculation -/

variable {p q : ℝ}

section
variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Reps A R]

/-- Good width, joint lifting and cyan estimates at price p.
Tracking a reference value to accuracy p+N−w. -/
structure Tr (p : ℝ) (f g : Cell ι → A) : Prop where
  width : ∀ a, ∀ ⦃t⦄, t ∈ B.W → Width c.D c.R c.w (fun z => f ⟨a, t, z⟩)
  lifts : ∀ a, LiftsOn (fun x => f ⟨a, x.1, x.2⟩) (B.W ×ˢ c.D)
  cyan : ∀ ⦃t z⦄, t ∈ B.W → z ∈ c.D → Cyan B.s p (fun a => f ⟨a, t, z⟩)
  err : ∀ ⦃t z⦄, t ∈ B.W → z ∈ c.D → Cyan B.s (p + c.N - c.w) (fun a => f ⟨a, t, z⟩ - g ⟨a, t, z⟩)

namespace Tr
variable {B} {f g f' g' : Cell ι → A}

theorem mono (h : B.Tr p f g) (l : q ≤ p) : B.Tr q f g :=
  ⟨h.width, h.lifts, fun _ _ ht hz => (h.cyan ht hz).mono l,
    fun _ _ ht hz => (h.err ht hz).mono (by gcongr)⟩

theorem congr (h : B.Tr p f g) (e : ∀ x, B.Valid x → f x = f' x)
    (e' : ∀ x, B.Valid x → g x = g' x) :
    B.Tr p f' g' where
  width a _ ht := (h.width a ht).congr B.scene.stable_w fun _ hz => e _ ⟨ht, hz⟩
  lifts a := (h.lifts a).congr fun _ hx => e _ ⟨hx.1, hx.2⟩
  cyan _ _ ht hz := (h.cyan ht hz).congr fun _ => e _ ⟨ht, hz⟩
  err _ _ ht hz := (h.err ht hz).congr fun _ => congrArg₂ _ (e _ ⟨ht, hz⟩) (e' _ ⟨ht, hz⟩)

variable [Cart A]

theorem quality (h : B.Tr p f g) (a : ι) {t} (ht : t ∈ B.W) :
    Quality c.D c.R c.w p (fun z => f ⟨a, t, z⟩) where
  width := h.width a ht
  lifts := (h.lifts a).comp (.pair (.const t) .id) fun _ hz => ⟨ht, hz⟩
  price _ hz := (h.cyan ht hz).price a

theorem ref_cyan (h : B.Tr p f g) {t z} (ht : t ∈ B.W) (hz : z ∈ c.D) :
    Cyan B.s p (fun a => g ⟨a, t, z⟩) :=
  ((h.cyan ht hz).sub ((h.err ht hz).mono (by sfee B.tariff))).congr
    fun _ => sub_sub_cancel ..

theorem mk_diag (hw : ∀ a, ∀ ⦃t⦄, t ∈ B.W → Width c.D c.R c.w (fun z => f ⟨a, t, z⟩))
    (hl : ∀ a, LiftsOn (fun x => f ⟨a, x.1, x.2⟩) (B.W ×ˢ c.D))
    (hp : ∀ ⦃t z⦄, t ∈ B.W → z ∈ c.D → Cyan B.s p (fun a => f ⟨a, t, z⟩)) :
    B.Tr p f f :=
  ⟨hw, hl, hp, fun _ _ _ _ => Cyan.zero.congr fun _ => (sub_self _).symm⟩

theorem diag (h : B.Tr p f g) : B.Tr p f f := mk_diag h.width h.lifts h.cyan

theorem const {v : A} (hv : Price p v) : B.Tr p (fun _ => v) (fun _ => v) :=
  mk_diag (fun _ _ _ => .const _) (fun _ => .const _) (fun _ _ _ _ => .const hv)

theorem zero : B.Tr p (fun _ => (0 : A)) (fun _ => (0 : A)) :=
  const Price.zero

theorem geometry {v w : K4 → A} (hv : Quality c.D c.R c.g p v)
    (he : ∀ z ∈ c.D, Price (p + c.N - c.w) (v z - w z)) :
    B.Tr p (fun x => v x.z) (fun x => w x.z) where
  width _ _ _ := hv.width.mono le_rfl B.tariff.g_lt_w.le
  lifts _ := hv.lifts.comp LiftsOn.id.snd fun _ hx => hx.2
  cyan _ _ _ hz := .const (hv.price hz)
  err _ _ _ hz := .const (he _ hz)

variable [AddCommGroup R] [RepsGroup A R]

theorem add (h : B.Tr p f g) (h' : B.Tr p f' g') :
    B.Tr p (fun x => f x + f' x) (fun x => g x + g' x) where
  width a _ ht := (h.width a ht).add (h'.width a ht)
  lifts a := (h.lifts a).add (h'.lifts a)
  cyan _ _ ht hz := (h.cyan ht hz).add (h'.cyan ht hz)
  err _ _ ht hz := ((h.err ht hz).add (h'.err ht hz)).congr
    fun _ => sub_add_sub_comm ..

theorem neg (h : B.Tr p f g) : B.Tr p (fun x => -f x) (fun x => -g x) where
  width a _ ht := (h.width a ht).neg
  lifts a := (h.lifts a).neg
  cyan _ _ ht hz := (h.cyan ht hz).neg
  err _ _ ht hz := (h.err ht hz).neg.congr fun _ => neg_sub' ..

end Tr
end

namespace Tr
variable {B}

section
variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Reps A R] [Cart A]
variable [Module KC A] [PriceSMul KC A] [IsScalarTower K KC A] [SMulCommClass K KC A]
  [SMul ℂ R] [RepsSMul KC ℂ A R]
variable {u v : Cell ι → KC} {f g : Cell ι → A}

theorem smul (h : B.Tr p u v) (k : B.Tr q f g) :
    B.Tr (p + q) (fun x => u x • f x) (fun x => v x • g x) where
  width a _ ht := (h.width a ht).smul (k.width a ht)
  lifts a := (h.lifts a).smul (k.lifts a)
  cyan _ _ ht hz := (h.cyan ht hz).smul (k.cyan ht hz)
  err _ _ ht hz := by
    have L := (h.err ht hz).smul (k.cyan ht hz)
    have R := (h.ref_cyan ht hz).smul (k.err ht hz)
    refine ((L.mono ?_).add (R.mono ?_)).congr ?_
    · rarith
    · rarith
    · intro a
      rw [sub_smul, smul_sub, sub_add_sub_cancel]

end

theorem mul {u v f g : Cell ι → KC} (h : B.Tr p u v) (k : B.Tr q f g) :
    B.Tr (p + q) (fun x => u x * f x) (fun x => v x * g x) :=
  h.smul k

variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Reps A R]

theorem tiny {f g : Cell ι → A} (h : B.Tr p f g) (e : q + c.N - c.w ≤ p) :
    B.Tr q f (fun _ => 0) where
  width := h.width
  lifts := h.lifts
  cyan _ _ ht hz := (h.cyan ht hz).mono (by sfee B.tariff [e])
  err _ _ ht hz := ((h.cyan ht hz).mono e).congr fun _ => (sub_zero _).symm

theorem apply {κ : Type} {f g : Cell ι → κ → A} (h : B.Tr p f g) (i : κ) :
    B.Tr p (fun x => f x i) (fun x => g x i) where
  width a _ ht := (h.width a ht).apply _
  lifts a := (h.lifts a).apply _
  cyan _ _ ht hz := (h.cyan ht hz).apply _
  err _ _ ht hz := (h.err ht hz).apply _

theorem pi {κ : Type} {f g : Cell ι → κ → A}
    (h : ∀ i, B.Tr p (fun x => f x i) (fun x => g x i)) :
    B.Tr p f g where
  width a _ ht := Width.pi_iff.mpr fun i => (h i).width a ht
  lifts a := .pi fun i => (h i).lifts a
  cyan _ _ ht hz := Cyan.pi_iff.mpr fun i => (h i).cyan ht hz
  err _ _ ht hz := Cyan.pi_iff.mpr fun i => (h i).err ht hz

theorem mat {κ ρ : Type} {f g : Cell ι → Matrix κ ρ A} :
    B.Tr p f g ↔ ∀ i j, B.Tr p (fun x => f x i j) (fun x => g x i j) := by
  change B.Tr p (fun x i j => f x i j) (fun x i j => g x i j) ↔ _
  exact ⟨fun h i => (h.apply i).apply, fun h => pi fun i => pi (h i)⟩

section

variable {C S : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Reps C S]

omit [Arcs A] [Reps A R] [Arcs C] [Reps C S] in
theorem cyan_prod {s : Swatch ι} {f : ι → A × C} :
    Cyan s p f ↔ Cyan s p (fun i => (f i).1) ∧ Cyan s p (fun i => (f i).2) := by
  simp only [Cyan, Swatch.coef, price_prod_iff, Prod.fst_sum, Prod.snd_sum,
    Prod.smul_fst, Prod.smul_snd, forall_and]

variable {f g : Cell ι → A × C}

theorem fst (h : B.Tr p f g) :
    B.Tr p (fun x => (f x).1) (fun x => (g x).1) where
  width a _ ht _ hz := (h.width a ht hz).fst
  lifts a := (h.lifts a).fst
  cyan _ _ ht hz := (cyan_prod.mp (h.cyan ht hz)).1
  err _ _ ht hz := (cyan_prod.mp (h.err ht hz)).1

theorem snd (h : B.Tr p f g) :
    B.Tr p (fun x => (f x).2) (fun x => (g x).2) where
  width a _ ht _ hz := (h.width a ht hz).snd
  lifts a := (h.lifts a).snd
  cyan _ _ ht hz := (cyan_prod.mp (h.cyan ht hz)).2
  err _ _ ht hz := (cyan_prod.mp (h.err ht hz)).2

theorem pair (h : B.Tr p (fun x => (f x).1) (fun x => (g x).1))
    (k : B.Tr p (fun x => (f x).2) (fun x => (g x).2)) : B.Tr p f g where
  width a _ ht _ hz := (h.width a ht hz).pair (k.width a ht hz)
  lifts a := (h.lifts a).pair (k.lifts a)
  cyan _ _ ht hz := cyan_prod.mpr ⟨h.cyan ht hz, k.cyan ht hz⟩
  err _ _ ht hz := cyan_prod.mpr ⟨h.err ht hz, k.err ht hz⟩

end

/-! ### Differentiating the left family -/
variable [Cart A] [AddCommGroup R] [Module ℝ R] [RepsCart A R] [ArcTheory]

/-- Spatial derivative in each cell (fix stencil and phase). -/
def d (i : Fin 4) (f : Cell ι → A) (x : Cell ι) :=
  Cal.D i (fun z => f ⟨x.a, x.t, z⟩) x.z

theorem diff {f g : Cell ι → A} (h : B.Tr p f g) (i : Fin 4) :
    B.Tr (p - c.w) (d i f) (d i f) := by
  apply mk_diag
  · intro a t ht
    exact (h.width a ht).diff i
  · intro a
    exact lifts_D B.scene.stable_w (h.width a)
      (fun _ ht _ hz => (h.cyan ht hz).price a) (h.lifts a) i
  · intro t z ht hz
    exact (cyan_D B.scene.stable_w (fun a => h.width a ht) (fun _ => h.cyan ht) hz i).mono
      (sub_le_sub_left (rate_le (by sfee B.tariff) i) _)

end Tr

include B in
theorem inv_n : Price c.N (c.n⁻¹) := by
  simpa only [neg_neg] using B.scene.n.low.inv

namespace Tr
variable {B} [ArcTheory]

/-- One derivative of a stripped wave:
the slow derivative term buys a full tracking error. -/
theorem step {f g : Cell ι → KM} {u v : Cell ι → KC}
    (h : B.Tr p f g) (k : B.Tr q u v) (e : q ≤ 0) (i : Fin 4) :
    B.Tr (q + p)
      (fun x => (KC.I * u x) • f x + c.n⁻¹ • d i f x)
      (fun x => (KC.I * v x) • g x) := by
  have principal := (((const Price.I).mul k).mono (zero_add q).ge).smul h
  have slow := ((const B.inv_n).smul (h.diff i)).tiny (q := q + p) (by rarith [e])
  exact (principal.add slow).congr (fun _ _ => rfl) (fun _ _ => add_zero _)

/-- Plane wave approximation of the whole jet. -/
theorem phaseJet {r : Cell ι → Rod KC} {u v : Cell ι → SW.Vec KC}
    {g : Cell ι → KM} (h : B.Tr p (fun x => (r x).g) g)
    (k : B.Tr q u v) (e : q ≤ 0)
    (rule : ∀ a, ∀ t ∈ B.W, Line.PhaseJet c (fun z => u ⟨a, t, z⟩) (fun z => r ⟨a, t, z⟩)) :
    B.Tr (q + (q + p)) r (fun x => Rod.plane (KC.I • v x) (g x)) := by
  have D1 (j : Fin 4) : B.Tr (q + p) (fun x => (r x).dg j)
      (fun x => (KC.I * v x j) • g x) :=
    (h.step (k.apply j) e j).congr
      (fun x hx => ((rule x.a _ hx.1).dg hx.2 j).symm) (fun _ _ => rfl)
  refine pair (h.mono (by rarith [e])) (pair (pi fun j => (D1 j).mono (by rarith [e]))
    (pi fun i => pi fun j => ?_))
  exact ((D1 j).step (k.apply i) e i).congr
    (fun x hx => ((rule x.a _ hx.1).ddg hx.2 i j).symm)
    (fun _ _ => smul_smul ..)

end Tr

/-! ## Tracked input families -/

omit [Fintype σ] in
theorem lifts_prod {X R : Type} [Reps X R] {U : Set X} {f : X → σ → KC}
    (h : ∀ i, LiftsOn (fun x => f x i) U) (I : Finset σ) :
    LiftsOn (fun x => ∏ i ∈ I, f x i) U := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact .const 1
  | @insert i I hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i).mul ih

theorem lifts_phase (a : ι) (I : Finset σ) :
    LiftsOn (fun x => (B.line x.1 a).phase I x.2) (B.W ×ˢ c.D) :=
  lifts_prod (B.theta a) I

theorem lifts_factor (a : ι) (I : Finset σ) :
    LiftsOn (fun x => (B.line x.1 a).factor c I x.2) (B.W ×ˢ c.D) :=
  (B.lifts_phase a I).mul (.const _)

theorem payment : B.Tr 0
    (fun x => (B.l x).payment x.z)
    (fun x => (B.l x).payment x.z) :=
  .mk_diag
    (fun a _ ht => ((B.ink ht).good a).pitch.payment.mono le_rfl B.tariff.p_lt_w.le)
    (fun a => B.lifts_phase a _)
    (fun _ _ ht hz => (B.ink ht).payment hz)

/-- Lower background field tracked against the reference metric. -/
theorem bg : B.Tr (-c.g) (fun x => c.bg x.z) (fun x => c.m x.z) :=
  .geometry B.scene.bg fun _ hz => (B.scene.ready hz).bg.mono (by sfee B.tariff)

open scoped Classical in
def refY (I : Finset σ) (x : Cell ι) :=
  if I = ∅ then c.m x.z else (B.l x).y c I x.z

theorem y (I : Finset σ) :
    B.Tr (-(10 ^ 20 * c.p)) (fun x => (B.l x).y c I x.z) (B.refY I) := by
  by_cases he : I = ∅
  · subst I
    exact (B.bg.mono (by sfee B.tariff)).congr
      (fun _ hx => (y_empty (B.good hx) hx.2).symm)
      (fun _ _ => (ite_eq_left rfl).symm)
  unfold refY
  simp only [ite_eq_right he]
  by_cases hu : I = Finset.univ
  · subst I
    have e x (hx : B.Valid x) := (y_top (B.good hx) hx.2).symm
    exact Tr.zero.congr e e
  have hi := proper_iff.mpr ⟨he, hu⟩
  apply Tr.mk_diag
  · intro a t ht
    obtain ⟨_, r⟩ := ((B.ink ht).good a).y hi
    exact r.width
  · intro a
    exact ((B.lifts_factor a I).inv
      (fun _ hx => ((B.ink hx.1).good a).factor_ne hx.2 _)).smul (B.Y a I)
  · exact fun _ _ ht hz => B.cheap ht hi hz

variable [FineTheory]

/-- Momentum of the carrier tracked against total momentum. -/
theorem kSum (I : Finset σ) :
    B.Tr (-10 * c.g)
      (fun x => (B.l x).kSum I x.z)
      (fun x => (B.b x).total c I x.z) where
  width a _ ht := (((B.ink ht).good a).fine.kSum I).width
  lifts a := .sum fun i _ => B.k a i
  cyan _ _ ht hz := ((B.ink ht).tone hz).kSum I
  err _ _ ht hz := (((B.ink ht).tone hz).near I).mono (by sfee B.tariff)

theorem kOpp (i : σ) :
    B.Tr (-10 * c.g)
      (fun x => -(B.l x).k i x.z)
      (fun x => -(B.b x).mom c x.z i) :=
  ((B.kSum {i}).congr (fun x _ => by rw [Line.kSum_singleton])
    (fun x _ => by rw [Band.total, Tree.mom, Finset.sum_singleton])).neg

variable [Cal.ZoomTheory] [ArcTheory]

/-- Jet tracked against plane wave with a chosen approximation to
its value. In particular we can use the value itself or `refY`. -/
theorem jetWith (I : Finset σ) {v : Cell ι → KM}
    (h : B.Tr (-(10 ^ 20 * c.p)) (fun x => (B.l x).y c I x.z) v) :
    B.Tr (-(10 ^ 21 * c.p))
      (fun x => (B.l x).jet c I x.z)
      (fun x => Rod.plane (KC.I • (B.b x).total c I x.z) (v x)) :=
  (Tr.phaseJet h (B.kSum I) (by sfee B.tariff)
    (fun a _ ht => jetRule ((B.ink ht).good a) I)).mono (by sfee B.tariff)

theorem jet (I : Finset σ) :
    B.Tr (-(10 ^ 21 * c.p))
      (fun x => (B.l x).jet c I x.z)
      (fun x => Rod.plane (KC.I • (B.b x).total c I x.z) ((B.l x).y c I x.z)) :=
  B.jetWith I (B.y I).diag

theorem jetOpp (i : σ) :
    B.Tr (-(10 ^ 21 * c.p))
      (fun x => (B.l x).jetOpp c i x.z)
      (fun x => Rod.plane (KC.I • -(B.b x).mom c x.z i) ((B.l x).yOpp c i x.z)) :=
  (Tr.phaseJet (B.payment.smul (B.y (rest i)).diag) (B.kOpp i) (by sfee B.tariff)
    (fun a _ ht => jetOppRule ((B.ink ht).good a) i)).mono (by sfee B.tariff)

end Batch
end

section
namespace Batch
open ZoomCalc
open scoped Matrix

/-! ## Tracked comparison of density polynomials -/

/-- Starting price of each label (can depend on enhancement).
Subadditivity needed only on squarefree products. -/
structure Stake (σ : Type) where
  w : Finset σ → ℝ
  empty : w ∅ = 0
  union [DecidableEq σ] {I J} : Disjoint I J → w (I ∪ J) ≤ w I + w J

variable [Zoom]
variable {c : Scene} {σ ι : Type} [Fintype σ] [Fintype ι] (B : Batch c σ ι)

/-- Pair of tracked coefficients, charging a stake
plus 10²¹ p per unit polynomial cost. -/
def bill (s : Stake σ) : Bill σ (Cell ι → KC) (Cell ι → KC) where
  r I n := B.Tr (s.w I - n * (10 ^ 21 * c.p))
  mono h l := h.mono <| sub_le_sub_left
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr l) (by sfee B.tariff)) _
  add := Tr.add
  neg := Tr.neg
  mul hd h k := (h.mul k).mono (by rw [Nat.cast_add, add_mul]; rarith [s.union hd])
  zero _ := .zero
  one := (Tr.const Price.one).mono (by simp [s.empty])
  half := by
    have hv : Price 0 (EE.half : KC) := by
      simpa [EE.half, map_ofNat] using (Price.real (2 : ℝ)⁻¹).ofK
    exact (Tr.const hv).mono (by simp [s.empty])

/-- Tracked inputs. Both applications compare normalized
coefficients against plane-wave data, so fix Λ, volume heads
and root metrics; only the jet field varies substantively. -/
structure Form (s : Stake σ) (L : Finset σ) (C D : Cell ι → Coffer σ KC) : Prop where
  Λ : ∀ x, (C x).Λ = c.n⁻¹ ^ 2 * c.Λ
  Λ' : ∀ x, (D x).Λ = 0
  μ : ∀ x, (C x).μ = c.μ x.z
  μ' : ∀ x, (D x).μ = c.ν x.z
  root : ∀ x, B.Valid x → (C x).root = c.bg x.z
  root' : ∀ x, B.Valid x → (D x).root = c.m x.z
  jet : ∀ I, I ⊆ L →
    B.Tr (s.w I - 10 ^ 21 * c.p) (fun x => (C x).jet I) (fun x => (D x).jet I)

structure Report (p : ℝ) (L : Finset σ) (C D : Cell ι → Coffer σ KC) : Prop where
  density : B.Tr p (fun x => (C x).density L) (fun x => (D x).density L)
  upper : B.Tr p (fun x => (C x).upper L) (fun x => (D x).upper L)
  christ : B.Tr p (fun x => (C x).christ L) (fun x => (D x).christ L)

section

variable {B} [FineTheory] {s : Stake σ} {L : Finset σ} {C D : Cell ι → Coffer σ KC}

theorem Form.input (f : B.Form s L C D) : (B.bill s).Input L C D where
  Λ := by
    simp only [bill, f.Λ, f.Λ', s.empty, Nat.cast_ofNat]
    exact (Tr.const ((B.inv_n.pow 2).mul B.scene.Λ)).tiny (by rw [Nat.cast_ofNat]; sfee B.tariff)
  μ := by
    simp only [bill, f.μ, f.μ', s.empty, Nat.cast_ofNat]
    exact (Tr.geometry B.scene.μ
      (fun _ hz => (B.scene.ready hz).μ.mono (by sfee B.tariff))).mono (by sfee B.tariff)
  di := by
    have t := Tr.geometry (B := B) (w := fun z => (c.m z).det⁻¹)
      B.scene.fine.di_bg (fun _ hz => (B.scene.model hz).di.mono (by sfee B.tariff))
    exact (t.mono (by rw [s.empty, Nat.cast_ofNat]; sfee B.tariff)).congr
      (fun x hx => by rw [Coffer.di, f.root x hx])
      (fun x hx => by rw [Coffer.di, f.root' x hx])
  unit := by
    simp only [bill, s.empty, Nat.cast_zero, zero_mul, sub_zero]
    exact (Tr.const Price.one).congr
      (fun x hx => by rw [Coffer.di, f.root x hx, inv_mul_cancel₀ (B.scene.ready hx.2).det])
      (fun x hx => by rw [Coffer.di, f.root' x hx, inv_mul_cancel₀ (B.scene.model hx.2).det])
  jet I hi := by
    have e : s.w I - (3 : ℕ) * (10 ^ 21 * c.p) ≤ s.w I - 10 ^ 21 * c.p := by
      rw [Nat.cast_ofNat]; sfee B.tariff
    have h := (f.jet I hi).mono e
    exact ⟨Tr.mat.mp h.fst, fun i => Tr.mat.mp (h.snd.fst.apply i),
      fun i j => Tr.mat.mp ((h.snd.snd.apply i).apply j)⟩

/-- Pass through all coefficient calculations together. -/
theorem Form.report [FolioTheory] (f : B.Form s L C D) :
    B.Report (s.w L - 10 ^ 24 * c.p) L C D := by
  have n : (200 + 15 * L.card : ℕ) ≤ 1000 := by
    have := L.card_le_univ
    have := B.size
    omega
  have less : (200 + 15 * L.card : ℕ) * (10 ^ 21 * c.p) ≤ 10 ^ 24 * c.p := calc
    _ ≤ (1000 : ℝ) * (10 ^ 21 * c.p) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast n) (by sfee B.tariff)
    _ ≤ _ := by rarith
  have e := sub_le_sub_left less (s.w L)
  have out := f.input.pay
  exact ⟨(Tr.mat.mpr out.density).mono e,
    (Tr.mat.mpr out.upper).mono e,
    (Tr.pi fun i => Tr.pi fun j => Tr.pi (out.christ i j)).mono e⟩

end

/-! ## First comparison: full labels

The reference family here is ancillary. We read out
the bounds on the actual, normalized side. -/

/-- Budget one carrier loss on labels which can contain a
23-set. Products work since two such sets cannot be disjoint. -/
def heavy : Stake σ where
  w I := if 23 ≤ I.card then -c.N else 0
  empty := by simp
  union {dec} {I J} hd := by
    have h := (I ∪ J).card_le_univ
    have := B.size
    rw [Finset.card_union_of_disjoint hd] at h ⊢
    split_ifs <;> first | omega | sfee B.tariff

theorem lower (I : Finset σ) : -c.N ≤ B.heavy.w I := by
  unfold heavy
  dsimp
  split
  · exact le_rfl
  · exact neg_nonpos.mpr B.tariff.N_pos.le

theorem enh (I : Finset σ) : Price (B.heavy.w I) (c.enh I) := by
  rw [Scene.enh]
  split
  · next he =>
    simpa [heavy, he] using B.scene.n.price
  · apply Price.one.mono
    simp only [heavy]
    split
    · exact neg_nonpos.mpr B.tariff.N_pos.le
    · exact le_rfl

/-- The stake is paid back when stripping enhancement
at any non-top label. -/
theorem recover {I : Finset σ} (hi : I ≠ Finset.univ) :
    Price (-B.heavy.w I) (c.enh I)⁻¹ := by
  have small := Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ I, hi⟩)
  rw [Finset.card_univ] at small
  by_cases h : I.card = 23
  · simpa [Scene.enh, h, heavy] using B.inv_n
  · have h' : ¬ 23 ≤ I.card := by have := B.size; omega
    simp only [Scene.enh, ite_eq_right h, inv_one, heavy, ite_eq_right h', neg_zero]
    exact Price.one

def leadJet (I : Finset σ) (x : Cell ι) :=
  Rod.plane (KC.I • (B.b x).total c I x.z) (B.refY I x)

/- Both coffer families in the first comparison. -/

def actual (x : Cell ι) := full c (B.l x) x.z

def reference (x : Cell ι) : Coffer σ KC :=
  ⟨0, c.ν x.z, Rod.make (fun I => c.enh I • B.leadJet I x)⟩

theorem reference_jet (x : Cell ι) (I : Finset σ) :
    (B.reference x).jet I = c.enh I • B.leadJet I x :=
  Rod.make_part ..

section
variable [FineTheory] [FolioTheory] [Cal.ZoomTheory] [ArcTheory]

theorem first (I : Finset σ) :
    B.Report (B.heavy.w I - 10 ^ 24 * c.p) I B.actual B.reference := by
  apply Form.report
  refine ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ hx => full_root (B.good hx) hx.2, ?_, ?_⟩
  · intro x hx
    rw [← Coffer.jet_empty_g, B.reference_jet,
      show c.enh (∅:Finset σ) = 1 by simp [Scene.enh], one_smul]
    change B.refY ∅ x = _
    rw [refY, ite_eq_left rfl]
  · intro J _
    rw [sub_eq_add_neg]
    exact ((Tr.const (B.enh J)).smul (B.jetWith J (B.y J))).congr
      (fun _ _ => (full_jet ..).symm)
      (fun _ _ => (B.reference_jet ..).symm)

end

/-- Unpaired estimates. -/
abbrev Bound (p : ℝ) (f : Cell ι → KM) := B.Tr p f f

theorem remove {I : Finset σ} (hi : I ≠ Finset.univ)
    {d : ℝ} {f g : Cell ι → KM} (h : B.Bound (B.heavy.w I - d) f)
    (e : ∀ x, B.Valid x → f x = c.enh I • g x) :
    B.Bound (-d) g := by
  have cancel x (hx : B.Valid x) : (c.enh I)⁻¹ • f x = g x := by
    rw [e x hx, inv_smul_smul₀ (B.scene.enh_ne I)]
  exact (((Tr.const (B.recover hi)).smul h).mono (by rarith)).congr cancel cancel

theorem y_bound (I : Finset σ) :
    B.Bound (-(10 ^ 40 * c.p)) (fun x => (B.l x).y c I x.z) :=
  (B.y I).diag.mono (by sfee B.tariff)

section
variable [FineTheory] [FolioTheory] [Cal.ZoomTheory] [ArcTheory]

theorem f {I : Finset σ} (hi : I ≠ Finset.univ) :
    B.Bound (-(10 ^ 40 * c.p)) (fun x => (B.l x).f c I x.z) :=
  (B.remove hi (B.first I).density.diag
    (fun _ hx => full_density (B.good hx) I)).mono (by sfee B.tariff)

theorem u {I : Finset σ} (hi : I ≠ Finset.univ) :
    B.Bound (-(10 ^ 60 * c.p)) (fun x => (B.l x).u c I x.z) :=
  (B.remove hi (B.first I).upper.diag
    (fun _ hx => full_upper (B.good hx) I)).mono (by sfee B.tariff)

theorem top :
    B.Bound (-c.N - 10 ^ 60 * c.p) (fun x => (B.l x).f c Finset.univ x.z) := by
  have h x (hx : B.Valid x) : (B.actual x).density Finset.univ =
      (B.l x).f c Finset.univ x.z := by
    rw [actual, full_density (B.good hx), Scene.enh, Finset.card_univ,
      ite_eq_right (by have := B.size; omega), one_smul]
  exact ((B.first Finset.univ).density.diag.congr h h).mono
    (by sfee B.tariff [B.lower Finset.univ])

theorem up_top :
    B.Bound (-c.N - 10 ^ 60 * c.p) (fun x => (B.l x).up Finset.univ x.z) := by
  have h x (hx : B.Valid x) := pay_upper (B.good hx) hx.2
  exact ((B.payment.smul (B.first Finset.univ).upper.diag).congr h h).mono
    (by sfee B.tariff [B.lower Finset.univ])

theorem christ {x} (hx : B.Valid x) (I : Finset σ) :
    Price (-4 * c.N) ((raw c (B.l x) x.z).christ I) := by
  rw [restore_christ (B.good hx) hx.2 I]
  exact ((B.scene.n.price.mul ((B.good hx).phase hx.2 I).price).smul
    (((B.first I).christ.cyan hx.1 hx.2).price x.a)).mono
    (by sfee B.tariff [B.lower I])

theorem f_lifts (I : Finset σ) (a : ι) :
    LiftsOn (fun x => (B.line x.1 a).f c I x.2) (B.W ×ˢ c.D) := by
  by_cases hi : I = Finset.univ
  · subst I
    exact B.top.lifts a
  exact (B.f hi).lifts a

theorem F_lifts (I : Finset σ) (a : ι) :
    LiftsOn (fun x => (B.line x.1 a).F c I x.2) (B.W ×ˢ c.D) :=
  (((B.lifts_factor a I).mul (.const _)).smul (B.f_lifts I a)).congr
    fun _ hx => ((B.ink hx.1).good a).factor_f hx.2 I

variable {t : K}

theorem regular (ht : t ∈ B.W) : Regular B.s c (B.line t) where
  y I _ hz := (B.y_bound I).cyan ht hz
  f _ _ hi hz := (B.f hi).cyan ht hz
  top _ hz := B.top.cyan ht hz
  u _ _ hi hz := (B.u hi).cyan ht hz
  up_top _ hz := B.up_top.cyan ht hz

theorem receipt (ht : t ∈ B.W) (a : ι) :
    (B.line t a).Receipt c (B.band t a) where
  jet I := ((B.jet I).quality a ht).mono (by sfee B.tariff)
  jetOpp i := ((B.jetOpp i).quality a ht).mono (by sfee B.tariff)
  near I _ hz := (((B.jet I).err ht hz).price a).mono (by sfee B.tariff)
  nearOpp i _ hz := (((B.jetOpp i).err ht hz).price a).mono (by sfee B.tariff)
  y I := (B.y_bound I).quality a ht
  f _ hi := (B.f hi).quality a ht
  top := B.top.quality a ht
  u _ hi := (B.u hi).quality a ht
  up_top := B.up_top.quality a ht
  christ I z hz := B.christ (x := ⟨a, t, z⟩) ⟨ht, hz⟩ I

end

/-! ## Second comparison: lower interaction

Only need through a proper label with its jet removed,
so no enhancement loss at all. Here we read the density
comparison itself: the interaction polynomial in the
reference calculation is the tree current. -/

def evenStake (σ : Type) : Stake σ where
  w _ := 0
  empty := rfl
  union _ := (add_zero _).ge

def lowerPart (I : Finset σ) (x : Cell ι) :=
  cut (B.actual x) I

def treePart (I : Finset σ) (x : Cell ι) :=
  Coffer.wave KC.I (c.ν x.z) ((B.b x).mom c x.z) ((B.l x).below c I x.z)

theorem scale_plane (t : KC) (p : SW.Vec KC) (y : KM) :
    (Rod.plane p y).scale t = Rod.plane (t • p) y := by
  refine Rod.ext rfl (funext fun i => smul_smul t (p i) y) (funext fun i => funext fun j => ?_)
  change t ^ 2 • (p i * p j) • y = ((t * p i) * (t * p j)) • y
  rw [smul_smul, pow_two, mul_mul_mul_comm]

theorem treePart_jet (I J : Finset σ) (x : Cell ι) :
    (B.treePart I x).jet J =
      Rod.plane (KC.I • (B.b x).total c J x.z) ((B.l x).below c I x.z J) := by
  rw [treePart, Coffer.wave_jet, scale_plane, Band.total]

theorem treePart_root (I : Finset σ) (x : Cell ι) :
    (B.treePart I x).root = c.m x.z := by
  rw [← Coffer.jet_empty_g, B.treePart_jet, Line.below, ite_eq_left rfl]
  rfl

theorem plane_zero (p : SW.Vec KC) :
    Rod.plane p 0 = 0 :=
  Rod.ext rfl (funext fun i => smul_zero (p i)) (funext fun i => funext fun j => smul_zero (p i * p j))

variable {I : Finset σ}

theorem treePart_self (hi : I ≠ ∅) (x : Cell ι) :
    (B.treePart I x).jet I = 0 := by
  rw [B.treePart_jet, Line.below, ite_eq_right hi, ite_eq_right (lt_irrefl I), plane_zero]

theorem treePart_strict {J : Finset σ} (hj : J ⊂ I) (x : Cell ι) :
    (B.treePart I x).jet J = B.leadJet J x := by
  rw [B.treePart_jet, Line.below, ite_eq_left hj, leadJet, refY]

theorem lowerPart_strict (hi : Proper I) {J : Finset σ} (hj : J ⊂ I) (x : Cell ι) :
    (B.lowerPart I x).jet J = (B.l x).jet c J x.z := by
  have small : J.card < 23 := by
    have := hi.2
    have := B.size
    have := Finset.card_lt_card hj
    omega
  rw [lowerPart, cut_jet, ite_eq_right (Finset.ssubset_iff_subset_ne.mp hj).2,
    actual, full_jet, Scene.enh, ite_eq_right small.ne, one_smul]

variable [FineTheory] [FolioTheory] [Cal.ZoomTheory] [ArcTheory]

theorem second (hi : Proper I) :
    B.Report (-(10 ^ 24 * c.p)) I (B.lowerPart I) (B.treePart I) := by
  have f : B.Form (evenStake σ) I (B.lowerPart I) (B.treePart I) := by
    refine ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_,
      fun _ _ => B.treePart_root .., ?_⟩
    · intro x hx
      rw [lowerPart, cut_root _ _ hi.ne_empty, actual, full_root (B.good hx) hx.2]
    · intro J hj
      rcases eq_or_ne J I with rfl | ne
      · exact Tr.zero.congr
          (fun _ _ => by rw [lowerPart, cut_jet, ite_eq_left rfl])
          (fun _ _ => (B.treePart_self hi.ne_empty _).symm)
      have strict := Finset.ssubset_iff_subset_ne.mpr ⟨hj, ne⟩
      simp only [evenStake, zero_sub]
      exact (B.jetWith J (B.y J)).congr
        (fun _ _ => (B.lowerPart_strict hi strict _).symm)
        (fun _ _ => (B.treePart_strict strict _).symm)
  simpa only [evenStake, zero_sub] using f.report

variable [SW.Theory]

omit [FineTheory] [ArcTheory] in
theorem interaction (hi : Proper I) {x} (hx : B.Valid x) :
    (B.lowerPart I x).density I - (B.treePart I x).density I =
      (B.l x).rem c (B.b x) I x.z := by
  rw [lowerPart, actual, cut_density (B.good hx) hx.2 (Finset.card_pos.mp hi.1),
    treePart, Coffer.wave_density, KC.I_sq, mul_neg_one, neg_neg,
    Line.rem, Line.current]

variable {t : K}

theorem rem (ht : t ∈ B.W) (hi : Proper I) {z} (hz : z ∈ c.D) :
    Cyan B.s (3 * c.N / 4) (fun a => (B.line t a).rem c (B.band t a) I z) :=
  (((B.second hi).density.err ht hz).mono (by sfee B.tariff)).congr fun _ =>
    B.interaction hi ⟨ht, hz⟩

theorem split (ht : t ∈ B.W) : Split B.s c (B.band t) (B.line t) where
  regular := B.regular ht
  rem _ hi _ hz := B.rem ht hi hz
  remOpp i _ hz := by
    have hi : Proper (rest i) := by
      rw [Proper, rest_card]
      have := B.size
      omega
    exact (((B.payment.cyan ht hz).smul (B.rem ht hi hz)).mono (zero_add _).ge).congr
      fun a => (remOpp_eq ((B.ink ht).good a) hz i).symm

end Batch
end

section
open ZoomCalc

/-! ## Individual experiments -/

section
variable [Zoom] {c : Scene} {σ : Type} [Fintype σ] {b : Band σ} {l : Line σ}

theorem lifts_Y (h : l.Good c b) (I : Finset σ) : LiftsOn (l.Y I) c.D := by
  have f : LiftsOn (l.factor c I) c.D := (Batch.lifts_prod h.pitch.lifts I).mul (.const _)
  obtain ⟨_, r⟩ := y_some h I
  exact (f.smul r.lifts).congr fun _ hz => h.factor_y hz I

theorem cheap_dot (h : l.Cheap c) : CheapSet .dot c (fun _ => l) :=
  fun _ hi _ hz => .const (h hi hz)

def along {L : Lane σ} (h : L.Good c b) (k : ∀ t ∈ L.window, (L.line t).Cheap c) :
    Batch c σ Unit where
  scene := h.scene
  size := h.band.size
  s := .dot
  W := L.window
  band _ _ := b
  line t _ := L.line t
  ink _ ht := (h.good ht).inked _
  cheap t ht := cheap_dot (k t ht)
  theta _ := h.theta
  k _ := h.k
  Y _ := h.Y

variable {ι : Type} [Fintype ι] {s : Swatch ι} {band : ι → Band σ} {line : ι → Line σ}

def stencil (a : ι) (h : Inked s c band line) (k : CheapSet s c line) :
    Batch c σ ι where
  scene := (h.good a).scene
  size := (h.good a).band.size
  s := s
  W := Set.univ
  band _ := band
  line _ := line
  ink _ _ := h
  cheap _ _ := k
  theta a i := ((h.good a).pitch.lifts i).comp LiftsOn.id.snd fun _ hx => hx.2
  k a i := ((h.good a).pitch.k_lifts i).comp LiftsOn.id.snd fun _ hx => hx.2
  Y a I := (lifts_Y (h.good a) I).comp LiftsOn.id.snd fun _ hx => hx.2

variable [FineTheory] [FolioTheory] [Cal.ZoomTheory] [ArcTheory]

theorem receipt (h : l.Good c b) (k : l.Cheap c) : l.Receipt c b :=
  (stencil () (h.inked .dot) (cheap_dot k)).receipt (Set.mem_univ 0) ()

theorem lane {L : Lane σ} (h : L.Good c b) (k : ∀ t ∈ L.window, (L.line t).Cheap c) :
    L.Receipt c where
  jet I := ((along h k).jet I).lifts ()
  jetOpp i := ((along h k).jetOpp i).lifts ()
  y I := ((along h k).y I).lifts ()
  f I := (along h k).f_lifts I ()
  F I := (along h k).F_lifts I ()

theorem split [SW.Theory] (h : Inked s c band line) (k : CheapSet s c line) :
    Split s c band line := by
  rcases isEmpty_or_nonempty ι with empty | ⟨⟨a⟩⟩
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> (intros; exact Cyan.empty)
  · exact (stencil a h k).split (Set.mem_univ 0)

end

public theorem recipeTheory [FineTheory] [FolioTheory] [Cal.ZoomTheory] [ArcTheory] [SW.Theory] :
    RecipeTheory where
  exact := exactLine
  split := split
  receipt := receipt
  lane := lane

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Solo.Recipe.recipeTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo.Recipe
