module

public import OAI.Analysis.AsymptoticField.MovingDomain.ArcContinuation
public import OAI.Analysis.AsymptoticField.DirectionalJets
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul


open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section
namespace AsymptoticField.MovingDomain

open AsymptoticField Set
open scoped FastCol

variable [Scale]

/-!
## Differentiating Loans
-/

section

open Filter Topology

/-! ### Coordinate decomposition for increments -/

section
omit [Scale]

variable {𝕜 X Y : Type} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {x : X}

private theorem offset (L : X →L[𝕜] 𝕜) (x : X) :
    Tendsto (fun y => L (y - x)) (𝓝 x) (𝓝 0) := by
  have : Continuous (fun y => L (y - x)) := by fun_prop
  simpa only [sub_self, map_zero] using this.tendsto x

open Asymptotics in
private theorem diff_smul (L : X →L[𝕜] 𝕜) {g : X → Y} (hg : ContinuousAt g x) :
    DifferentiableAt 𝕜 (fun y => L (y - x) • g y) x := by
  refine ⟨L.smulRight (g x), hasFDerivAt_iff_isLittleO.mpr ?_⟩
  have h : Tendsto (fun y => g y - g x) (𝓝 x) (𝓝 0) := by
    simpa using hg.tendsto.sub_const (g x)
  simpa [smul_sub] using
    (L.isBigO_comp (fun y => y - x) (𝓝 x)).norm_right.smul_isLittleO ((isLittleO_one_iff ℝ).mpr h)

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 X]

/-- Reduce to rank-one increments along a basis of allowed directions. -/
private theorem telescope {D : Set X} (h : Submodule.span 𝕜 D = ⊤)
    (P : (X → X) → Prop)
    (hx : P (fun _ => x))
    (step : ∀ (w : X → X), Tendsto w (𝓝 x) (𝓝 x) → w x = x → P w →
      ∀ v ∈ D, ∀ L : X →L[𝕜] 𝕜,
      P (fun y => w y + L (y - x) • v)) : P (fun y => y) := by
  classical
  obtain ⟨B, hb, hs, hi⟩ := exists_linearIndependent 𝕜 D
  let b := Module.Basis.mk hi (by rw [Subtype.range_val, hs, h])
  have : Finite B := Module.Finite.finite_basis b
  let := Fintype.ofFinite B
  let L := fun i => (b.coord i).toContinuousLinearMap
  let w (s : Finset B) (y : X) := x + ∑ i ∈ s, L i (y - x) • b i
  have hw (s) : Tendsto (w s) (𝓝 x) (𝓝 x) := by
    have : Continuous (w s) := by unfold w; fun_prop
    simpa [w] using this.tendsto x
  have hp (s) : P (w s) := by
    induction s using Finset.induction_on with
    | empty => simpa [w]
    | @insert i s hi IH =>
      have : w (insert i s) = fun y => w s y + L i (y - x) • b i := by
        funext y; unfold w
        rw [Finset.sum_insert hi, add_assoc, add_comm (L i (y - x) • _)]
      rw [this]
      exact step (w s) (hw s) (by simp [w]) IH (b i)
        (by rw [show b i = i by simp [b]]; exact hb i.2) (L i)
  have : w Finset.univ = fun y => y := by
    funext y
    change x + ∑ i, b.repr (y - x) i • b i = y
    rw [b.sum_repr, add_sub_cancel]
  rw [← this]; apply hp

end

/-! ### Sheet geometry -/

variable {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {S T : Sheet X} {x v : X}

theorem Sheet.Sub.ray (h : S.Sub T) (hr : Ray S x v) : Ray T x v :=
  ⟨hr.dir.imp_left (fun hv => h.dir hr.mem hv), fun t ht => h.dom (hr.stays t ht)⟩

theorem Sheet.OK.ray (h : S.OK) (hx : x ∈ S.dom) (hv : v ∈ S.dir x) : Ray S x v :=
  ⟨.inl hv, fun t ht => (h.move hx hv t ht).1⟩

theorem Ray.mem_dir (hr : Ray S x v) (h : S.OK) : v ∈ S.dir x :=
  hr.dir.elim id fun e => e.symm ▸ h.zero hr.mem

theorem Sheet.OK.restrict (h : S.OK) {D : Set X} (ho : IsOpen D) (hs : D ⊆ S.dom)
    (hm : ∀ ⦃x v⦄, x ∈ D → v ∈ S.dir x → ∀ t ∈ slit, x + t • v ∈ D) :
    (S.restrict D).OK :=
  ⟨ho, fun hx => h.zero (hs hx), fun hx hv t ht =>
    ⟨hm hx hv t ht, (h.move (hs hx) hv t ht).2⟩,
    top_unique (h.span.ge.trans (Submodule.span_mono fun _ hv x hx => hv x (hs hx)))⟩

theorem Sheet.OK.local_dir [ColFD X] (h : S.OK) (hx : x ∈ S.dom) :
    ∀ᶠ y in 𝓝 x, S.dir y = S.dir x := by
  apply telescope (x := x) h.span (fun w => ∀ᶠ y in 𝓝 x, S.dir (w y) = S.dir x) (by simp)
  intro w hw _ ih v hv L
  filter_upwards [ih, hw (h.open_dom.mem_nhds hx), offset L x (isOpen_slit.mem_nhds zero_mem_slit)]
    with y he hy hl using (h.move hy (hv _ hy) _ hl).2.trans he

variable {X₀ : ℕ → Type} [Model X X₀]
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

variable {f : X → Y} {A : ℝ}

theorem LineExtensionBound.restrict (hf : LineExtensionBound T f A)
    (h : S.Sub T) : LineExtensionBound S f A :=
  ⟨hf.nonneg, hf.ni.mono h.dom, fun _ _ hr => hf.extends' (h.ray hr)⟩

theorem HasLineExtensionBound.restrict (hf : HasLineExtensionBound T f)
    (h : S.Sub T) : HasLineExtensionBound S f :=
  (hf.loan.restrict h).filed

lemma LineExtensionBound.of_zero (ha : 0 ≤ A)
    (hz : ∀ x ∈ S.dom, f x = 0) : LineExtensionBound S f A :=
  ((zero _).mono ha).congr hz

/-- Extend the prices if the field vanishes off the old domain.
Geometric compatibility suffices to preserve the price tests;
for NI on the new domain use e.g. a separating clopen region. -/
lemma LineExtensionBound.refill (h : LineExtensionBound S f A) (hs : S.OK) (ht : T.OK)
    (hd : ∀ x ∈ S.dom, x ∈ T.dom → T.dir x ⊆ S.dir x) (hn : NearlyInternalOn f T.dom)
    (hz : ∀ x ∈ T.dom, x ∉ S.dom → f x = 0) :
    LineExtensionBound T f A := by
  refine LineExtensionBound.mk' h.nonneg hn fun {x v} r => ?_
  have hv := r.mem_dir ht
  by_cases hx : x ∈ S.dom
  · exact h.fare (hs.ray hx (hd x hx r.mem hv))
  · refine .of_zero h.nonneg fun a ha => hz _ (r.stays _ ha) fun p => hx ?_
    -- Step back.
    obtain ⟨q, e⟩ := ht.move r.mem hv _ ha
    have k := hd _ p q (e.symm ▸ hv)
    simpa using (hs.move p k (-a) (slit_down ha (abs_neg _).le)).1

theorem LineExtensionBound.cds_of {P : Set X} (hf : LineExtensionBound S f A) {vs : List X}
    (hv : ∀ v ∈ vs, v ∈ P)
    (hd : ∀ (g : X → Y), LineExtensionBound S g A → ∀ v ∈ P,
      LineExtensionBound S (AsymptoticField.dirDerivWithin univ v g) A) :
    LineExtensionBound S (AsymptoticField.cds univ vs f) A := by
  induction vs with
  | nil => exact hf
  | cons v _ ih =>
    rw [List.forall_mem_cons] at hv
    exact hd _ (ih hv.2) _ hv.1

theorem exists_billet {r : ℝ} (hr : 0 < r) : ∃ c : 𝓡, c ≠ 0 ∧ ‖c‖ = r := by
  have e := (norm_cpowN _).trans (Real.exp_log hr)
  exact ⟨_, norm_pos_iff.mp (e.symm ▸ hr), e⟩

/-! ### From Loan to regularity -/

variable [ModelVectorSpace X X₀] [ModelVectorSpace Y Y₀] [ColFD Y]

omit [ModelVectorSpace X X₀] in
/-- Price by probing scalar multiples and continuously optimizing. -/
theorem LineExtensionBound.of_multiplier {H : ℝ} {g : X → Y} (hH : 0 ≤ H)
    (p : ℝ → ℝ) (hc : Continuous p)
    (hg : ∀ b : 𝓡, b ≠ 0 → ‖b‖ * H < 1 →
      LineExtensionBound S (fun t => b • g t) (‖b‖ * p ‖b‖⁻¹)) :
    LineExtensionBound S g (p H) := by
  refine LineExtensionBound.of_gt fun C hC => ?_
  have h : Tendsto p (𝓝[>] H) (𝓝 (p H)) := hc.continuousWithinAt
  obtain ⟨r, hr, hlt⟩ := ((h.eventually (gt_mem_nhds hC)).and self_mem_nhdsWithin).exists
  have hpos := hH.trans_lt hlt
  obtain ⟨a, ha, he⟩ := exists_billet hpos
  have hsmall : ‖a⁻¹‖ * H < 1 := by rw [norm_inv, he, inv_mul_lt_iff₀ hpos, mul_one]; exact hlt
  refine (((LineExtensionBound.const _ a).smul (hg _ (inv_ne_zero ha) hsmall)).mono ?_).congr ?_
  · rw [norm_inv, he, inv_inv, mul_inv_cancel_left₀ hpos.ne']
    exact le_of_lt hr
  · exact fun _ _ => (smul_inv_smul₀ ha _).symm

/-- Sharp exchange: extract vertical derivative at zero at horizontal price.
Use Fare vertically for the stencil formula and horizontal Loans to price it. -/
theorem LineExtensionBound.transverse {g : X × 𝓡 → Y} (h : NearlyInternalOn g (S.dom ×ˢ slit))
    (h₁ : ∀ t ∈ slit, LineExtensionBound S (fun x => g (x, t)) A)
    (h₂ : ∀ x ∈ S.dom, Fare (fun t => g (x, t)) A) :
    LineExtensionBound S
      (fun x => AsymptoticField.dirDerivWithin univ 1 (fun t => g (x, t)) 0) A := by
  refine (LineExtensionBound.avg
    (f := fun x t => stencil.weight t • g (x, stencil.arg t)) ?_ ?_).congr
    (fun x hx => stencil.derivative (h₂ x hx))
  · exact (stencil.weight_regular.ni.after NearlyInternalOn.id.snd).smul
      (h.comp (NearlyInternalOn.id.fst.prod (stencil.arg_regular.ni.after NearlyInternalOn.id.snd))
        (fun p hp => ⟨hp.1, stencil.arg_mem p.2⟩))
  · intro t _
    have z := h₁ _ (stencil.arg_mem t)
    exact ((LineExtensionBound.const _ _).smul z).mono
      (mul_le_of_le_one_left z.nonneg (stencil.weight_norm _))

private theorem line_lineExtensionBound (hf : LineExtensionBound S f A)
    (h : S.OK) (hv : ∀ x ∈ S.dom, v ∈ S.dir x) :
    ∃ g : X → Y, LineExtensionBound S g A ∧ ∀ x ∈ S.dom,
      HasDerivAt (fun t => f (x + t • v)) (g x) (0 : 𝓡) := by
  have m := fun (x : X) hx => h.move hx (hv x hx)
  have H := fun x hx => hf.fare (h.ray hx (hv x hx))
  have hr : NearlyInternalOn (fun p => f (p.1 + p.2 • v)) (S.dom ×ˢ slit) :=
    hf.ni.comp (by fun_prop) (fun p hp => (m _ hp.1 _ hp.2).1)
  refine ⟨_, LineExtensionBound.transverse hr ?_ H, fun x hx =>
    hasDerivAt_dirDerivWithin ((H x hx).reg_slit.regAt (isOpen_slit.mem_nhds zero_mem_slit)).diff⟩
  intro t ht
  exact hf.comp ⟨NearlyInternalOn.id.add (.const (t • v)), fun x hx => (m x hx _ ht).1,
    fun x w hr => ⟨w, by rw [(m x hr.mem _ ht).2]; exact hr.dir, fun _ _ => add_right_comm ..⟩⟩

/-- Write the divided difference along a direction as an integral of line derivatives.
They are NI from pricing via the stencil. -/
private theorem secant (hf : LineExtensionBound S f A) (h : S.OK) (hv : ∀ x ∈ S.dom, v ∈ S.dir x) :
    ∃ g : X × 𝓡 → Y, ContinuousOn g (S.dom ×ˢ slit) ∧
      ∀ x ∈ S.dom, ∀ t ∈ slit, f (x + t • v) = f x + t • g (x, t) := by
  obtain ⟨g, hg, hd⟩ := line_lineExtensionBound hf h hv
  refine ⟨fun p => intervalIntegral 0 1 (fun t => g (p.1 + (t * p.2) • v)), ?_, ?_⟩
  · refine (NearlyInternalOn.intervalIntegral_const (hg.ni.comp ?_ ?_)).continuousOn
    · fun_prop
    · rintro ⟨⟨x, s⟩, t⟩ ⟨⟨hx, hs⟩, ht⟩
      rw [uIcc_of_le zero_le_one] at ht
      exact (h.ray hx (hv x hx)).stays (t * s)
        (mul_comm s t ▸ slit_mul hs (by rw [abs_of_nonneg ht.1]; exact ht.2))
  · intro x hx t ht
    have hn : NearlyInternalOn (fun s => x + s • v) (uIcc 0 t) := by fun_prop
    have hm : MapsTo (fun s => x + s • v) (uIcc 0 t) S.dom := fun _ hs =>
      (h.ray hx (hv x hx)).stays _ (ordConnected_slit.uIcc_subset zero_mem_slit ht hs)
    have e := intervalIntegral_eq_sub (hf.ni.comp hn hm) (f := fun s => g (x + s • v)) (fun s hs => by
      have d := (hd _ (hm hs)).scomp_of_eq s ((hasDerivAt_id' s).sub_const s) (by simp)
      simp only [Function.comp_def, add_assoc, ← add_smul, add_sub_cancel, one_smul] at d
      exact d.hasDerivWithinAt)
    rw [intervalIntegral_unit (hg.ni.comp hn hm)] at e
    simpa [sub_eq_iff_eq_add'] using e.symm

variable [ColFD X]

theorem LineExtensionBound.diff (hf : LineExtensionBound S f A) (h : S.OK) (hx : x ∈ S.dom) :
    DifferentiableAt 𝓡 f x := by
  apply telescope (x := x) h.span (fun w => DifferentiableAt 𝓡 (fun y => f (w y)) x)
    (differentiableAt_const _)
  intro w hw ew hfw v hv L
  obtain ⟨g, hg, e⟩ := secant hf h hv
  have hd := (h.open_dom.prod isOpen_slit).mem_nhds (x := (x, 0)) ⟨hx, zero_mem_slit⟩
  have hp := hw.prodMk_nhds (offset L x)
  have hc : ContinuousAt (fun y => g (w y, L (y - x))) x := by
    simpa [ContinuousAt, ew, Function.comp_def] using (hg.continuousAt hd).tendsto.comp hp
  exact (hfw.add (diff_smul L hc)).congr_of_eventuallyEq <| (hp.eventually hd).mono fun y hy =>
    e (w y) hy.1 _ hy.2

theorem LineExtensionBound.cd (hf : LineExtensionBound S f A)
    (h : S.OK) (hv : ∀ x ∈ S.dom, v ∈ S.dir x) :
    LineExtensionBound S (dirDerivWithin univ v f) A := by
  obtain ⟨g, hg, hd⟩ := line_lineExtensionBound hf h hv
  exact hg.congr fun x hx => (hasDerivAt_dirDerivWithin_line (hf.diff h hx) v).unique (hd x hx)

theorem HasLineExtensionBound.cd (hf : HasLineExtensionBound S f) (h : S.OK)
    (v : X) : HasLineExtensionBound S (dirDerivWithin univ v f) := by
  have hv : v ∈ Submodule.span 𝓡 {u | ∀ x ∈ S.dom, u ∈ S.dir x} := by rw [h.span]; trivial
  induction hv using Submodule.span_induction with
  | mem u hu => exact (hf.loan.cd h hu).filed
  | zero => exact (hf.loan.cd h (fun _ hx => h.zero hx)).filed
  | add _ _ _ _ h k =>
    exact ((h.loan.add k.loan).congr (fun x _ => by simp [AsymptoticField.dirDerivWithin])).filed
  | smul a _ _ h =>
    exact (((LineExtensionBound.const _ a).smul h.loan).congr
      (fun x _ => by simp [AsymptoticField.dirDerivWithin])).filed

theorem HasLineExtensionBound.cds (hf : HasLineExtensionBound S f)
    (h : S.OK) (vs : List X) : HasLineExtensionBound S (cds univ vs f) := by
  induction vs with
  | nil => exact hf
  | cons v _ ih => exact ih.cd h v

theorem HasLineExtensionBound.reg (hf : HasLineExtensionBound S f)
    (h : S.OK) : RegularOn f S.dom := by
  refine (regularOn_iff_cds h.open_dom.uniqueDiffOn).mpr fun vs => ?_
  have hf' : HasLineExtensionBound S (AsymptoticField.cds S.dom vs f) :=
    (hf.cds h vs).congr fun _ hx => cds_of_mem_nhds (h.open_dom.mem_nhds hx) vs
  exact ⟨hf'.ni, fun _ hx => (hf'.loan.diff h hx).differentiableWithinAt⟩

theorem LineExtensionBound.reg (hf : LineExtensionBound S f A)
    (h : S.OK) : RegularOn f S.dom := hf.filed.reg h

theorem LineExtensionBound.cds (hf : LineExtensionBound S f A) (h : S.OK) {vs : List X}
    (hv : ∀ v ∈ vs, ∀ x ∈ S.dom, v ∈ S.dir x) :
    LineExtensionBound S (cds univ vs f) A :=
  hf.cds_of (P := {v | ∀ x ∈ S.dom, v ∈ S.dir x}) hv (fun _ hg _ => hg.cd h)

theorem LineExtensionBound.cjet (hf : LineExtensionBound S f A) (h : S.OK) (hx : x ∈ S.dom) :
    JetBound (S.dir x) f x A := by
  let D := {y | y ∈ S.dom ∧ S.dir y = S.dir x}
  have ho : IsOpen D := isOpen_iff_mem_nhds.mpr fun y hy =>
    ((h.local_dir hy.1).and (h.open_dom.eventually_mem hy.1)).mono fun _ hz =>
      ⟨hz.2, hz.1.trans hy.2⟩
  have hsub : (S.restrict D).Sub S := ⟨fun _ hy => hy.1, fun _ => Subset.rfl⟩
  have ok := h.restrict ho hsub.dom fun _ _ hy hv t ht =>
    let m := h.move hy.1 hv t ht; ⟨m.1, m.2.trans hy.2⟩
  exact ⟨(hf.reg h).regAt (h.open_dom.mem_nhds hx), fun vs hv =>
    ((hf.restrict hsub).cds ok (fun v h' y hy =>
      show v ∈ S.dir y from hy.2.symm ▸ hv v h')).bound ⟨hx, rfl⟩⟩

theorem LineExtensionBound.cjet_of (hf : LineExtensionBound S f A)
    (h : S.OK) (hx : x ∈ S.dom) {P : Set X}
    (hd : ∀ (g : X → Y), LineExtensionBound S g A → ∀ v ∈ P,
      LineExtensionBound S (AsymptoticField.dirDerivWithin univ v g) A) :
    JetBound P f x A :=
  ⟨(hf.cjet h hx).reg, fun _ hv => (hf.cds_of hv hd).bound hx⟩

theorem LineExtensionBound.dirDerivWithin_price
    (hf : LineExtensionBound S f A) (h : S.OK) {r : ℝ} (hr : 0 ≤ r)
    (hv : ∀ c : 𝓡, ‖c‖ * r < 1 → ∀ x ∈ S.dom, c • v ∈ S.dir x) :
    LineExtensionBound S (AsymptoticField.dirDerivWithin univ v f) (A * r) := by
  apply LineExtensionBound.of_multiplier hr (fun t => A * t) (by fun_prop)
  intro c hc hcr
  rw [mul_left_comm, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hc), mul_one]
  exact (hf.cd h (hv _ hcr)).congr fun _ _ => (dirDerivWithin_smul_dir ..).symm

end

/-!
## Petite fares

A uniform CJet bound through a slit along a strictly larger direction
implies the sharp temporal estimate, by Taylor expansion.
-/

section

/-- Sheet with position-independent directions. -/
def plate {X : Type} (S P : Set X) : Sheet X := ⟨S, fun _ => P⟩

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

variable {A B : ℝ} {f : X → Y} {S P : Set X} {x v : X}

section

theorem cjet_repeat (hf : JetBound P f x A) (n : ℕ) {c : 𝓡} (hc : c ≠ 0) (hv : c • v ∈ P) :
    ‖cds univ (List.replicate n v) f x‖ ≤ ‖c‖⁻¹ ^ n * A := by
  rw [inv_pow, le_inv_mul_iff₀ (pow_pos (norm_pos_iff.mpr hc) n)]
  simpa only [List.length_replicate] using hf.scaled_bound c (List.replicate n v) (fun _ h =>
    (List.mem_replicate.mp h).2.symm ▸ hv)

theorem norm_factorial_inv (n : ℕ) : ‖(n.factorial : 𝓡)⁻¹‖ = 1 := by
  rw [norm_inv, norm_natCast_col n.factorial_ne_zero, inv_one]

omit [Scale] in
open Filter Topology in
theorem exists_power_small {r ε : ℝ} (hr : 0 ≤ r) (hlt : r < 1) (A : ℝ) (he : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ r ^ n * A ≤ ε := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hlt).mul_const A
  rw [zero_mul] at h
  exact ((eventually_gt_atTop 0).and (h.eventually (ge_mem_nhds he))).exists

variable [ModelVectorSpace X X₀] [ModelVectorSpace Y Y₀] [ColFD Y]

/-- Probe coefficients at the base point to improve to a possibly cheaper price B;
Fare along a slit through which larger-direction jets are controlled. -/
theorem fare_of_coeff (hf : RegularOn f S) (ho : IsOpen S)
    (hm : ∀ t ∈ slit, x + t • v ∈ S) (hb : ∀ t ∈ slit, JetBound P f (x + t • v) A)
    {c : 𝓡} (hc : 1 < ‖c‖) (hv : c • v ∈ P)
    (hB : ∀ n, ‖cds univ (List.replicate n v) f x‖ ≤ B) :
    Fare (fun t => f (x + t • v)) B := by
  have ha := (hb _ zero_mem_slit).nonneg
  have hb0 := (norm_nonneg _).trans (hB 0)
  have hc0 := zero_lt_one.trans hc
  have hi := inv_lt_one_of_one_lt₀ hc
  have hip := inv_nonneg.mpr hc0.le
  refine LineExtensionBound.of_approx fun ε he => ?_
  obtain ⟨n, -, hn⟩ := exists_power_small hip hi A he
  have hne := norm_pos_iff.mp hc0
  refine ⟨fun t => ∑ k ∈ Finset.range n, (t ^ k / k.factorial) • cds univ (List.replicate k v) f x,
    LineExtensionBound.mono (LineExtensionBound.sum hb0 ?_) (le_add_of_nonneg_right he.le), ?_⟩
  · intro k _
    simp only [div_eq_mul_inv]
    refine (((LineExtensionBound.fare_id.pow k).mul (.const _ _)).smul (.const _ _)).mono ?_
    rw [norm_factorial_inv, one_pow, one_mul, one_mul]
    exact hB k
  · intro t ht
    have seg := ordConnected_slit.uIcc_subset zero_mem_slit ht
    exact (hf.taylor_le_open ho n (fun _ hs => hm _ (seg hs)) (fun _ hs =>
      cjet_repeat (hb _ (seg hs)) n hne hv)).trans
        ((mul_le_of_le_one_left (mul_nonneg (pow_nonneg hip _) ha)
          (pow_le_one₀ (norm_nonneg _) (norm_le_of_slit ht))).trans hn)

/-- Fare along a slit through which larger-direction jets are controlled. -/
theorem fare_of_cjet (hf : RegularOn f S) (ho : IsOpen S)
    (hm : ∀ t ∈ slit, x + t • v ∈ S) (hb : ∀ t ∈ slit, JetBound P f (x + t • v) A)
    {c : 𝓡} (hc : 1 < ‖c‖) (hv : c • v ∈ P) :
    Fare (fun t => f (x + t • v)) A := by
  have h0 : JetBound P f x A := by simpa using hb 0 zero_mem_slit
  have hp := (zero_lt_one.trans hc).le
  exact fare_of_coeff hf ho hm hb hc hv fun k =>
    (cjet_repeat h0 k (norm_pos_iff.mp (zero_lt_one.trans hc)) hv).trans
      (mul_le_of_le_one_left h0.nonneg
        (pow_le_one₀ (inv_nonneg.mpr hp) (inv_lt_one_of_one_lt₀ hc).le))

/-- A version of `fare_of_cjet` for differences; save the dilation factor. -/
lemma fare_slide
    (hf : RegularOn f S) (ho : IsOpen S)
    (hm : ∀ t ∈ slit, x + t • v ∈ S)
    (hj : ∀ t ∈ slit, JetBound P f (x + t • v) A)
    {c : 𝓡} (hc : 1 < ‖c‖) (hv : c • v ∈ P) :
    Fare (fun t => f (x + t • v) - f x) (A / ‖c‖) := by
  have ni := (fare_of_cjet hf ho hm hj hc hv).ni.sub (NearlyInternalOn.const (f x))
  have hd := (LineExtensionBound.const _ c⁻¹).smul (fare_of_cjet (f := dirDerivWithin univ (c • v) f)
    (hf.cds_univ ho [_]) ho hm (fun _ ht => (hj _ ht).cd hv) hc hv)
  refine (hd.fare_of_deriv ni ?_).mono ?_
  · intro t ht
    rw [dirDerivWithin_smul_dir, inv_smul_smul₀ (norm_pos_iff.mp (zero_lt_one.trans hc))]
    exact (hasDerivAt_dirDerivWithin_comp (f := fun s => x + s • v)
      (hj t ht).reg.diff (dc_affine ..)).sub_const _
  · rw [div_eq_mul_inv, mul_comm A, ← norm_inv, max_le_iff]
    exact ⟨by simpa only [zero_smul, add_zero, sub_self, norm_zero] using hd.nonneg, le_rfl⟩

theorem slit_fare_of_cjet {g : 𝓡 → Y} {Q : Set 𝓡} (hg : RegularOn g slit)
    (hb : ∀ t ∈ slit, JetBound Q g t A) {c : 𝓡} (hc : 1 < ‖c‖) (hq : c ∈ Q) :
    Fare g A := by
  simpa using fare_of_cjet (x := 0) (v := 1) hg isOpen_slit (fun t ht => by simpa)
    (P := Q) (A := A) (fun t ht => by simpa using hb t ht) hc (by simpa)

open Filter Topology in
theorem exists_dilator {r R : ℝ} (h : r < R) :
    ∃ c : 𝓡, 1 < ‖c‖ ∧ ‖c‖ * r < R := by
  have h0 : Tendsto (fun x => x) (𝓝[>] (1 : ℝ)) (𝓝 1) := nhdsWithin_le_nhds
  have h1 : Tendsto (fun x => x * r) (𝓝[>] (1 : ℝ)) (𝓝 r) :=
    by simpa using h0.mul_const r
  obtain ⟨x, hx, hx'⟩ := ((h1.eventually (gt_mem_nhds h)).and self_mem_nhdsWithin).exists
  obtain ⟨c, -, hc⟩ := exists_billet (zero_lt_one.trans hx')
  exact ⟨c, hc.symm ▸ hx', hc.symm ▸ hx⟩

variable {g : 𝓡 → Y} {t : 𝓡}

theorem LineExtensionBound.fare_dirDerivWithin (hg : Fare g A) (d : 𝓡) :
    Fare (AsymptoticField.dirDerivWithin univ d g) (‖d‖ * A) := by
  refine ((LineExtensionBound.const _ d).smul hg.fare_deriv).congr (fun _ _ => ?_)
  beta_reduce
  rw [← dirDerivWithin_smul_dir, smul_eq_mul, mul_one]

theorem LineExtensionBound.cjet_slit (hg : Fare g A) (ht : t ∈ slit) :
    JetBound {v : 𝓡 | ‖v‖ ≤ 1} g t A :=
  ⟨hg.reg_slit.regAt (isOpen_slit.mem_nhds ht), fun _ hv =>
    (hg.cds_of hv (fun _ h _ hd => (h.fare_dirDerivWithin _).mono
      (mul_le_of_le_one_left h.nonneg hd))).bound ht⟩

theorem jetThick_slit : JetThick slit {v : 𝓡 | ‖v‖ ≤ 1} :=
  fun _ hx _ hv _ ht => slit_add_small hx (by
    rw [norm_smul]; exact (mul_le_of_le_one_right (norm_nonneg _) hv).trans_lt ht)

theorem LineExtensionBound.cjet_slit_improve (hg : Fare g A)
    (hb : ∀ t ∈ slit, ‖g t‖ ≤ B) (ht : t ∈ slit) :
    JetBound {v : 𝓡 | ‖v‖ ≤ 1} g t B :=
  hg.reg_slit.interp isOpen_slit Subset.rfl jetThick_slit.step (fun _ => hg.cjet_slit) hb _ ht

theorem LineExtensionBound.fare_small (hg : Fare g A) (hb : ∀ t ∈ slit, ‖g t‖ ≤ B)
    {u v : 𝓡} (hu : u ∈ slit) (hv : ‖v‖ < 1) :
    Fare (fun t => g (u + t * v)) B := by
  have hm (t) (ht : t ∈ slit) : u + t • v ∈ slit :=
    slit_add_small hu (by rw [norm_smul]; exact (mul_le_of_le_one_left (norm_nonneg _)
      (norm_le_of_slit ht)).trans_lt hv)
  obtain ⟨c, hc, hcv⟩ := exists_dilator hv
  exact fare_of_cjet hg.reg_slit isOpen_slit hm (fun t ht => hg.cjet_slit_improve hb (hm t ht)) hc
    (show ‖c • v‖ ≤ 1 by rw [norm_smul]; exact hcv.le)

end

/-! ### Plates, cap enlargement -/

variable {Q R : Set X}
open Filter Topology

section
omit [Model X X₀]

theorem span_full (h : (Submodule.span 𝓡 P : Set X) ∈ 𝓝 0) :
    Submodule.span 𝓡 P = ⊤ :=
  Submodule.eq_top_of_nonempty_interior' _ ⟨0, mem_interior_iff_mem_nhds.mpr h⟩

theorem span_nhds (h : P ∈ 𝓝 0) : Submodule.span 𝓡 P = ⊤ :=
  span_full (mem_of_superset h Submodule.subset_span)

theorem Sheet.OK.thick (h : (plate S P).OK) : JetThick S P :=
  fun _ hx _ hv _ ht => (h.move hx hv _ (slit_of_norm_lt ht)).1

theorem plate_ok (hp : P ∈ 𝓝 0)
    (hm : ∀ x ∈ S, ∀ v ∈ P, ∀ t ∈ slit, x + t • v ∈ S) :
    (plate S P).OK := by
  have th : JetThick S P := fun x hx v hv _ ht => hm x hx v hv _ (slit_of_norm_lt ht)
  exact ⟨th.isOpen hp, fun _ => mem_of_mem_nhds hp,
    fun hx hv t ht => ⟨hm _ hx _ hv t ht, rfl⟩,
    span_nhds (mem_of_superset hp (fun v hv _ _ => hv))⟩

theorem Sheet.OK.union (h : (plate S P).OK)
    (hm : ∀ x ∈ S, ∀ v ∈ Q, ∀ t ∈ slit, x + t • v ∈ S) :
    (plate S (P ∪ Q)).OK :=
  ⟨h.open_dom, fun hx => .inl (h.zero hx),
    fun hx hv t ht => ⟨by
      rcases hv with hv | hv
      · exact (h.move hx hv t ht).1
      · exact hm _ hx _ hv t ht, rfl⟩,
    top_unique (h.span.ge.trans (Submodule.span_mono (fun _ hv x hx => .inl (hv x hx))))⟩

/-- For each direction in P there is a strictly larger test direction in Q. -/
def Dilates (P Q : Set X) : Prop := ∀ v ∈ P, ∃ c : 𝓡, 1 < ‖c‖ ∧ c • v ∈ Q

variable {k : X → X}

theorem cap_dilates (hk : IsLinearMap 𝓡 k) : Dilates {v | ‖k v‖ < 1} {v | ‖k v‖ < 1} := by
  intro v hv
  obtain ⟨c, hc, h⟩ := exists_dilator (show ‖k v‖ < 1 from hv)
  exact ⟨c, hc, show ‖k (c • v)‖ < 1 by rwa [hk.map_smul, norm_smul]⟩

theorem cap_nhds [ColFD X] (hk : IsLinearMap 𝓡 k) :
    {v | ‖k v‖ < 1} ∈ 𝓝 0 :=
  have h : Continuous k := (IsLinearMap.mk' _ hk).continuous_of_finiteDimensional
  (h.norm.tendsto 0).eventually (gt_mem_nhds (by simp [hk.map_zero]))

theorem cap_move (hk : IsLinearMap 𝓡 k) (hv : ‖k v‖ < 1) {t} (ht : t ∈ slit) :
    ‖k (t • v)‖ < 1 := by
  rw [hk.map_smul, norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_le_of_slit ht)).trans_lt hv

theorem plate_ok_cap [ColFD X] (hk : IsLinearMap 𝓡 k)
    (hm : ∀ x ∈ S, ∀ v, ‖k v‖ < 1 → x + v ∈ S) :
    (plate S {v | ‖k v‖ < 1}).OK :=
  plate_ok (cap_nhds hk) (fun x hx _ hv _ ht => hm x hx _ (cap_move hk hv ht))

end

theorem LineExtensionBound.plate_union (hf : LineExtensionBound (plate S P) f A)
    (hb : ∀ x ∈ S, ∀ v ∈ Q, Fare (fun t => f (x + t • v)) A) :
    LineExtensionBound (plate S (P ∪ Q)) f A := by
  refine LineExtensionBound.mk' hf.nonneg hf.ni fun x v hr => ?_
  rcases hr.dir with (hv | hv) | e
  · exact hf.fare ⟨.inl hv, hr.stays⟩
  · exact hb x hr.mem v hv
  · exact hf.fare ⟨.inr e, hr.stays⟩

variable [ModelVectorSpace X X₀] [ModelVectorSpace Y Y₀] [ColFD Y]

theorem Sheet.OK.of_cjet {s : Sheet X} (h : s.OK)
    (hd : ∀ x ∈ s.dom, Dilates (s.dir x) Q) (ha : 0 ≤ A) (hr : RegularOn f s.dom)
    (hb : ∀ x ∈ s.dom, JetBound Q f x A) :
    LineExtensionBound s f A := by
  refine LineExtensionBound.mk' ha hr.ni fun x v hy => ?_
  obtain ⟨c, hc, hv⟩ := hd x hy.mem v (hy.mem_dir h)
  exact fare_of_cjet hr h.open_dom hy.stays (fun _ ht => hb _ (hy.stays _ ht)) hc hv

theorem lineExtensionBound_plate_of_cjet (h : (plate S P).OK) (hd : Dilates P Q)
    (ha : 0 ≤ A) (hr : RegularOn f S) (hb : ∀ x ∈ S, JetBound Q f x A) :
    LineExtensionBound (plate S P) f A :=
  h.of_cjet (fun _ _ => hd) ha hr hb

variable [ColFD X]

theorem HasLineExtensionBound.improve_plate (hf : HasLineExtensionBound (plate S P) f)
    (h : (plate S P).OK) (hd : Dilates P P) (ha : 0 ≤ A) (hb : ∀ x ∈ S, ‖f x‖ ≤ A) :
    LineExtensionBound (plate S P) f A :=
  lineExtensionBound_plate_of_cjet h hd ha (hf.reg h)
    ((hf.reg h).interp h.open_dom Subset.rfl h.thick.step
    (fun _ hx => hf.loan.cjet h hx) hb)

/-- Cap jump: add directions to get all desired petite directions. -/
theorem LineExtensionBound.plate_jump (hf : LineExtensionBound (plate S P) f A) (hp : (plate S P).OK)
    (hr : (plate S R).OK) (hd : Dilates R R)
    (hm : ∀ x ∈ S, ∀ v ∈ Q, ∀ t ∈ slit, x + t • v ∈ S)
    (hj : ∀ v ∈ R, ∃ u ∈ Q, v - u ∈ P)
    (hb : ∀ x ∈ S, ∀ v ∈ Q, Fare (fun t => f (x + t • v)) A) :
    LineExtensionBound (plate S R) f A := by
  refine lineExtensionBound_plate_of_cjet hr hd hf.nonneg (hf.reg hp) fun _ hx => ?_
  refine JetBound.minkowski ((hf.plate_union hb).cjet (hp.union hm) hx) fun v hv => ?_
  obtain ⟨u, hu, hp'⟩ := hj v hv
  exact ⟨_, .inl hp', _, .inr hu, (sub_add_cancel ..).symm⟩

variable {k : X → X}

theorem LineExtensionBound.dirDerivWithin_cap (hf : LineExtensionBound (plate S {w | ‖k w‖ < 1}) f A)
    (h : (plate S {w | ‖k w‖ < 1}).OK) (hk : IsLinearMap 𝓡 k) (v : X) :
    LineExtensionBound (plate S {w | ‖k w‖ < 1})
      (AsymptoticField.dirDerivWithin univ v f) (A * ‖k v‖) :=
  hf.dirDerivWithin_price h (norm_nonneg _) fun c hc _ _ =>
    show ‖k (c • v)‖ < 1 by rwa [hk.map_smul, norm_smul]

theorem LineExtensionBound.cjet_cap (hf : LineExtensionBound (plate S {w | ‖k w‖ < 1}) f A)
    (h : (plate S {w | ‖k w‖ < 1}).OK) (hk : IsLinearMap 𝓡 k) (hx : x ∈ S) :
    JetBound {w | ‖k w‖ ≤ 1} f x A :=
  hf.cjet_of h hx fun _ hg v hv =>
    (hg.dirDerivWithin_cap h hk v).mono (mul_le_of_le_one_right hg.nonneg hv)

end

end AsymptoticField.MovingDomain

/-!
## Sharp interpolation for arcs

A convenient variation on `fare_of_cjet` above.
On the slit, if we have a uniform CJet bound in one strictly larger
direction then any bound on values also serves as a Fare bound.
This avoids asking for the CJet bounds to hold on any larger domain!
-/

namespace AsymptoticField.Geo

open AsymptoticField MovingDomain Set
open scoped FastCol

variable [Scale]

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

structure Gleam (c : 𝓡) (f : 𝓡 → Y) : Prop where
  wide : 1 < ‖c‖
  reg : RegularOn f slit
  jetNorm : ∃ A, ∀ t ∈ slit, JetBound {c} f t A

namespace Gleam
variable [ModelVectorSpace Y Y₀] {f g : 𝓡 → Y} {c : 𝓡}

omit [ModelVectorSpace Y Y₀] in
lemma const (hc : 1 < ‖c‖) (y : Y) : Gleam c (fun _ => y) := by
  refine ⟨hc, .const y, ‖y‖, fun _ _ => ?_⟩
  exact .const ..

lemma sub (hf : Gleam c f) (hg : Gleam c g) : Gleam c (fun t => f t - g t) :=
  let ⟨_, af⟩ := hf.jetNorm
  let ⟨_, ag⟩ := hg.jetNorm
  ⟨hf.wide, hf.reg.sub hg.reg, _, fun _ ht => (af _ ht).sub (ag _ ht)⟩

lemma fare [ColFD Y] {B : ℝ}
    (hf : Gleam c f) (hb : ∀ t ∈ slit, ‖f t‖ ≤ B) :
    Fare f B := by
  obtain ⟨A, hA⟩ := hf.jetNorm
  have p := slit_fare_of_cjet hf.reg hA hf.wide (mem_singleton c)
  have q := p.cjet_slit_improve hb zero_mem_slit
  simpa using fare_of_coeff (x := 0) (v := 1) hf.reg isOpen_slit (fun t ht => by simpa)
    (P := {c}) (A := A) (fun t ht => by simpa using hA t ht) hf.wide (by simp)
    (q.bound_replicate norm_one.le)

omit [ModelVectorSpace Y Y₀] in
lemma ray {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]
    {S Q : Set X} {x v : X} {g : X → Y} {A : ℝ}
    (hr : RegularOn g S) (hm : ∀ t ∈ slit, x + t • v ∈ S)
    (hb : ∀ t ∈ slit, JetBound Q g (x + t • v) A)
    (hc : 1 < ‖c‖) (hv : c • v ∈ Q) :
    Gleam c (fun t => g (x + t • v)) := by
  refine ⟨hc, hr.comp (f := fun t : 𝓡 => x + t • v) (by fun_prop) hm, A, fun t ht => ?_⟩
  exact JetBound.comp_affine x (ContinuousLinearMap.toSpanSingleton 𝓡 v) (hb t ht)
    (mapsTo_singleton.mpr hv)

end Gleam
end AsymptoticField.Geo

end

end OAI.Analysis
