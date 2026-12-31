module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.SymbolDispersion
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Compact symbolic normal-form tools

Smooth division by the half-wave principal symbol, and a
matrix square root near identity. The relevant base and
frequency direction spaces are compact; although germs
poke out in frequency, degree-zero homogeneous errors
vanishing at the empty background are uniformly small.

Cf. ADS.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix

open RM Matrix Filter
open scoped ContDiff Topology
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

/-! ### Some conventions around the puncture -/

namespace SymProof
open Action.Extensions

abbrev Dom := V 4 × Mat 4 4 × V 4

variable {I J K : Type}

def realize (a : ASym I J) (w : Dom) := a (sph.toSph w.1) w.2.1 w.2.2

theorem project (q : S3) : sph.toSph q.1 = q := sph.toSph_incl q

theorem realize_apply (a : ASym I J) (q : S3) (e : Mat 4 4) (ζ : V 4) :
    realize a (q.1, e, ζ) = a q e ζ := by
  change a (sph.toSph q.1) e ζ = _
  rw [project]

theorem smooth_pt (q : S3) :
    ContDiffAt ℝ ∞ (fun x : V 4 => (sph.toSph x).1) q.1 :=
  (contDiffAt_dir (sph.incl_ne_zero q)).congr_of_eventuallyEq
    (sph.eventually_incl_toSph (sph.incl_ne_zero q))

structure Reg [Fintype I] [Fintype J] (m : ℝ) (a : ASym I J) (e : Mat 4 4) : Prop where
  smooth (q : S3) {ζ : V 4} (hne : ζ ≠ 0) :
    ContDiffAt ℝ ∞ (realize a) (q.1, e, ζ)
  hom (q : S3) {ζ : V 4} (hne : ζ ≠ 0) {r : ℝ} (hr : 0 < r) :
    a q e (r • ζ) = (r^m) • a q e ζ

section
variable [Fintype I] [Fintype J] {m : ℝ} {a : ASym I J} {e : Mat 4 4}

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.CompactSym.reg (ha : CompactSym m a) :
    ∀ᶠ e in 𝓝 (1 : Mat 4 4), Reg m a e := by
  filter_upwards [ha] with e ha
  exact ⟨fun q _ hz => (ha q _ hz).1, fun q _ hz _ hr => (ha q _ hz).2 _ hr⟩

theorem compact_of_reg (ha : ∀ᶠ e in 𝓝 (1 : Mat 4 4), Reg m a e) :
    CompactSym m a := by
  filter_upwards [ha] with e ha
  exact fun q _ hz => ⟨ha.smooth q hz, fun _ hr => ha.hom q hz hr⟩

theorem Reg.fixed (ha : Reg m a e) (q : S3) {ζ : V 4} (hz : ζ ≠ 0) :
    ContDiffAt ℝ ∞ (fun x : Mat 4 4 × V 4 => a q x.1 x.2) (e, ζ) := by
  simpa only [Function.comp_def, realize, project] using
    (ha.smooth q hz).comp (e, ζ) (contDiffAt_const.prodMk contDiffAt_id)

theorem Reg.slice (ha : Reg m a e) (q : S3) {ζ : V 4} (hz : ζ ≠ 0) :
    ContinuousAt (a q e) ζ :=
  (ha.fixed q hz).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.CompactSym.uniform (ha : CompactSym 0 a)
    (z : Matrix J I ℂ) (hz : ∀ q ζ, ζ ≠ 0 → a q 1 ζ = z)
    {P : Matrix J I ℂ → Prop} (hp : ∀ᶠ A in 𝓝 z, P A) :
    ∀ᶠ e in 𝓝 (1 : Mat 4 4), ∀ q ζ, ζ ≠ 0 → P (a q e ζ) := by
  let s : Set (S3 × V 4) := Set.univ ×ˢ {ξ | rad ξ = 1}
  have hs : IsCompact s := isCompact_univ.prod (isCompact_rad_eq _)
  have aux : ∀ᶠ e in 𝓝 (1 : Mat 4 4), ∀ y ∈ s, P (a y.1 e y.2) := by
    apply hs.eventually_forall_of_forall_eventually
    rintro ⟨q, ξ⟩ ⟨_, he⟩
    have hn : ξ ≠ 0 := rad_pos_iff.mp ((show rad ξ = 1 from he) ▸ zero_lt_one)
    have h := (ha.reg.self_of_nhds.smooth q hn).continuousAt
    have hb : ContinuousAt (fun x : Mat 4 4 × S3 × V 4 => a x.2.1 x.1 x.2.2) (1, q, ξ) := by
      rw [show (fun x : Mat 4 4 × S3 × V 4 => a x.2.1 x.1 x.2.2) =
        (realize a ∘ (fun x => (x.2.1.1, x.1, x.2.2))) from funext fun _ => (realize_apply ..).symm]
      exact h.comp_of_eq (x := ((1 : Mat 4 4), q, ξ))
        (((continuous_subtype_val.comp continuous_snd.fst).continuousAt).prodMk
          (continuousAt_fst.prodMk continuousAt_snd.snd)) rfl
    exact hb.eventually (by simpa only [hz q ξ hn])
  filter_upwards [aux, ha.reg] with e h he
  intro q ξ hn
  have hh := he.hom q hn (inv_pos.mpr (rad_pos_iff.mpr hn))
  rw [Real.rpow_zero, one_smul] at hh
  rw [← hh]
  exact h (q, dir ξ) ⟨Set.mem_univ _, rad_dir hn⟩

end

/-! ### Root geometry -/

open Action.Region

theorem goodMetric [DispersionAPI] :
    ∀ᶠ e in 𝓝 (1 : Mat 4 4), Dispersion (solderMetric e) :=
  metric_ev.eventually DispersionAPI.dispersion

theorem chain {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {g : F → G} {x : E} {y : F} {k : ℕ∞ω}
    (hg : ContDiffAt ℝ k g y) (hf : ContDiffAt ℝ k f x) (he : f x = y) :
    ContDiffAt ℝ k (fun z => g (f z)) x := by
  subst y; exact hg.comp x hf

def rootD (s : Sense) (e : Mat 4 4) := dPi (solderMetric e) s

variable {s : Sense} {e : Mat 4 4} {ζ : V 4} {w : ℝ}

def step (s : Sense) := vecT (-s.val) (0 : V 3)

def erase (s : Sense) (e : Mat 4 4) (ζ : V 4) : V 4 :=
  ζ - rootD s e ζ • step s

theorem erase_space : space (erase s e ζ) = space ζ := by
  funext i
  change ζ i.succ - rootD s e ζ * _ = ζ i.succ
  rw [step, vecT_succ, Pi.zero_apply, mul_zero, sub_zero]

theorem erase_root [DispersionAPI] (hd : Dispersion (solderMetric e)) (hz : ζ ≠ 0)
    (hc : AxCone s 0.82 ζ) :
    erase s e ζ ≠ 0 ∧ rootD s e (erase s e ζ) = 0 := by
  refine ⟨fun h => hc.ne hz (by rw [← erase_space (e := e) (s := s), h]; rfl), ?_⟩
  apply (hd.zero _ _).mpr
  rw [rootCov, ← vecT_space (erase s e ζ), space_vecT, erase_space]
  congr 1
  change ζ 0 - dPi _ _ _ * (-s.val) = _
  rw [dPi_cone _ _ _ hc]
  cases s <;> simp only [Sense.val] <;> ring

theorem smooth_rootD (hd : Dispersion (solderMetric e)) (hz : ζ ≠ 0) :
    ContDiffAt ℝ ∞ (fun x : Mat 4 4 × V 4 => rootD s x.1 x.2) (e, ζ) :=
  chain (hd.smooth s ζ hz)
    ((chain metric_cd.contDiffAt contDiffAt_fst rfl).prodMk contDiffAt_snd) rfl

/-! ### Uniqueness by density -/

theorem regularDense (hd : Dispersion (solderMetric e)) :
    ∃ᶠ ζ' in 𝓝 ζ, ∀ s, rootD s e ζ' ≠ 0 := by
  have h : Tendsto (fun t => vecT t (space ζ)) (𝓝[≠] (ζ 0)) (𝓝 ζ) := by
    have hc : Continuous (fun t => vecT t (space ζ)) := by
      refine continuous_pi fun i => ?_
      cases i using Fin.cases
      · exact continuous_id
      · simp only [vecT_succ]; exact continuous_const
    simpa only [vecT_space] using (hc.tendsto (ζ 0)).mono_left nhdsWithin_le_nhds
  refine h.frequently (eventually_all.mpr ?_).frequently
  intro s
  let t := -(s.val * hroot (solderMetric e) s (space ζ))
  have hev : ∀ᶠ x in 𝓝[≠] (ζ 0), x ≠ t := by
    by_cases he : ζ 0 = t
    · rw [he]
      exact self_mem_nhdsWithin
    exact eventually_ne_nhdsWithin he
  filter_upwards [hev] with x hx using by
    intro he
    have hz := (hd.zero ..).mp he
    rw [space_vecT] at hz
    exact hx (congrFun hz 0)

theorem symPi_cancel {q : S3} {A B : Matrix J WaveIx ℂ}
    (hz : ∀ s, rootD s e ζ ≠ 0) (h : A * symPi q e ζ = B * symPi q e ζ) : A = B := by
  ext j i
  have he := congrArg (fun M => M j i) h
  simp only [symPi, Matrix.mul_diagonal] at he
  exact mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (hz i.1)) he

theorem cancel (hd : Dispersion (solderMetric e)) (q : S3) (hz : ζ ≠ 0)
    {A B : V 4 → Matrix J WaveIx ℂ} (ha : ContinuousAt A ζ) (hb : ContinuousAt B ζ)
    (h : ∀ z, z ≠ 0 → A z * symPi q e z = B z * symPi q e z) :
    A ζ = B ζ :=
  tendsto_nhds_unique_of_frequently_eq ha hb
    (((regularDense hd).and_eventually (eventually_ne_nhds hz)).mono
      fun z ⟨h1, h2⟩ => symPi_cancel h1 (h z h2))

theorem symPi_scale [DispersionAPI] (q : S3) {r : ℝ} (hr : 0 < r) :
    symPi q e (r • ζ) = r • symPi q e ζ := by
  ext j i
  simp only [symPi, Matrix.smul_apply, diagonal_apply]
  split
  · rw [dPi_smul _ _ _ hr, Complex.ofReal_mul, Complex.real_smul]
  · exact (smul_zero _).symm

theorem compact_pi [DispersionAPI] : CompactSym 1 symPi := by
  filter_upwards [goodMetric] with e he
  intro q ζ hz
  refine ⟨contDiffAt_zee.mpr fun j i => ?_, fun r hr => ?_⟩
  · simp only [symPi, diagonal_apply]
    split
    · exact Complex.ofRealCLM.contDiff.contDiffAt.comp _
        (chain (smooth_rootD he hz) contDiffAt_snd rfl)
    · exact contDiffAt_const
  · rw [Real.rpow_one, symPi_scale q hr]

/-! ### The division -/

section Divide

variable [Fintype J]

def resetPair (s : Sense) (q : S3) (e : Mat 4 4) (ζ : V 4) : Dom × Dom :=
  ((q.1, e, ζ), (q.1, e, erase s e ζ))

def dividePi (a : ASym WaveIx J) : ASym WaveIx J :=
  fun q e ζ => .of fun j i =>
    if rootD i.1 e ζ = 0 then
      chord (realize a) (resetPair i.1 q e ζ) (0, 0, step i.1) j i
    else a q e ζ j i / rootD i.1 e ζ

variable {a : ASym WaveIx J}

def NullZero (a : ASym WaveIx J) (e : Mat 4 4) : Prop :=
  ∀ q ζ, ζ ≠ 0 → ∀ s, rootD s e ζ = 0 → a q e ζ = 0

theorem dividePi_mul (hn : NullZero a e) (q : S3) (hz : ζ ≠ 0) :
    dividePi a q e ζ * symPi q e ζ = a q e ζ := by
  ext j i
  rw [symPi, Matrix.mul_diagonal, dividePi, of_apply]
  split
  · rename_i he
    rw [hn _ _ hz i.1 he]
    change _ * (rootD i.1 e ζ : ℂ) = 0
    rw [he, Complex.ofReal_zero, mul_zero]
  · rename_i he
    exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr he)

variable [DispersionAPI]

private theorem smoothDivide (ha : Reg 1 a e)
    (hd : ∀ᶠ e' in 𝓝 e, Dispersion (solderMetric e') ∧ NullZero a e')
    (q : S3) (hz : ζ ≠ 0) :
    ContDiffAt ℝ ∞ (realize (dividePi a)) (q.1, e, ζ) := by
  apply contDiffAt_zee.mpr
  intro j i
  let s := i.1
  have hd' := hd.self_of_nhds.1
  let x : Dom := (q.1, e, ζ)
  have hr : ContDiffAt ℝ ∞ (fun y : Dom => rootD s y.2.1 y.2.2) x :=
    chain (smooth_rootD hd' hz) contDiffAt_snd rfl
  have hs := ha.smooth q hz
  by_cases he : rootD s e ζ ≠ 0
  · have hg := Complex.ofRealCLM.contDiff.contDiffAt.comp x hr
    have hg' := hg.inv (by exact Complex.ofReal_ne_zero.mpr he)
    refine ((hs.zee_elem j i).mul hg').congr_of_eventuallyEq ?_
    filter_upwards [hr.continuousAt.eventually (eventually_ne_nhds he)] with y hy
    rw [realize, dividePi, of_apply, ite_eq_right hy, div_eq_mul_inv]
    rfl
  have he' := not_not.mp he
  let R := fun y : Dom => resetPair s (sph.toSph y.1) y.2.1 y.2.2
  have hR : ContDiffAt ℝ ∞ R x := by
    have hb := chain (x := x) (smooth_pt q) contDiffAt_fst rfl
    exact (hb.prodMk contDiffAt_snd).prodMk (hb.prodMk (contDiffAt_snd.fst.prodMk
      (contDiffAt_snd.snd.sub (hr.smul contDiffAt_const))))
  have hRx : R x = (x, x) := by
    simp only [R, x, resetPair, project, erase, he', zero_smul, sub_zero]
  have hk : ContDiffAt ℝ ∞ (chord (realize a)) (x, x) :=
    contDiffAt_chord (by simpa [segment_same] using hs) (by simp)
  refine (((chain hk hR hRx).clm_apply
    (contDiffAt_const (c := ((0, 0, step s) : Dom)))).zee_elem j i).congr_of_eventuallyEq ?_
  have ht : Tendsto R (𝓝 x) (𝓝 (x, x)) := hRx ▸ hR.continuousAt.tendsto
  have h1 : ∀ z ∈ segment ℝ x x, ContDiffAt ℝ 1 (realize a) z := by
    simpa [segment_same] using hs.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)
  have hroot : Root e s ζ := (hd'.zero s ζ).mp he'
  have hcone : AxCone s 0.0001 ζ := by rw [AxCone, hroot.fst]; exact hd'.root_close ..
  have hc := (eventually_ne_nhds hz).and (hcone.ev hz (show _ < (0.82:ℝ) by norm_num))
  filter_upwards [ht.eventually (eventually_chord_apply_sub h1),
    continuous_snd.fst.continuousAt.eventually hd,
    continuous_snd.snd.continuousAt.eventually hc] with y hy he₁ hc₁
  rw [realize, dividePi, of_apply]
  split
  · rfl
  rename_i hne
  have her := erase_root he₁.1 hc₁.1 hc₁.2
  have hu : (R y).1 - (R y).2 = rootD s y.2.1 y.2.2 • (0, 0, step s) := by
    apply Prod.ext
    · simp [R, resetPair]
    · apply Prod.ext <;> simp [R, resetPair, erase]
  rw [hu, map_smul] at hy
  have hRy1 : realize a (R y).1 = a (sph.toSph y.1) y.2.1 y.2.2 := realize_apply ..
  have hRy2 : realize a (R y).2 = 0 :=
    (realize_apply ..).trans (he₁.2 _ _ her.1 s her.2)
  rw [hRy1, hRy2, sub_zero] at hy
  apply (div_eq_iff (Complex.ofReal_ne_zero.mpr hne)).mpr
  rw [← hy, Matrix.smul_apply, Complex.real_smul, mul_comm]

theorem compact_dividePi (ha : CompactSym 1 a) (hn : ∀ᶠ e in 𝓝 1, NullZero a e) :
    CompactSym 0 (dividePi a) := by
  apply compact_of_reg
  filter_upwards [ha.reg, (goodMetric.and hn).eventually_nhds] with e ha hd
  have he := hd.self_of_nhds
  refine ⟨fun q _ hz => smoothDivide ha hd q hz, ?_⟩
  intro q ζ hz r hr
  have hc {z : V 4} (hn : z ≠ 0) : ContinuousAt (dividePi a q e) z := by
    have h := smoothDivide ha hd q hn
    have hb := chain (x := z) h
      (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id)) rfl
    simpa only [id_eq, realize_apply] using hb.continuousAt
  rw [Real.rpow_zero, one_smul]
  have hc' : ContinuousAt (fun z => dividePi a q e (r • z)) ζ :=
    (hc (smul_ne_zero hr.ne' hz)).comp (continuousAt_id.const_smul r)
  refine cancel he.1 q hz hc' (hc hz) ?_
  intro z hz
  have h := dividePi_mul he.2 q (smul_ne_zero hr.ne' hz)
  rw [symPi_scale q hr, Matrix.mul_smul, ha.hom q hz hr, Real.rpow_one] at h
  rw [dividePi_mul he.2 q hz]
  exact smul_right_injective _ hr.ne' h

end Divide

/-! ### Matrix square root -/

section Half

variable [Fintype I]

abbrev Sq (I : Type) := Matrix I I ℂ

def bend (x : Sq I) := x + (2⁻¹ : ℝ) • (x * x)

theorem bend_cd : ContDiffAt ℝ ω bend (0 : Sq I) :=
  contDiffAt_id.add ((contDiffAt_const (c := (2⁻¹ : ℝ))).smul (contDiffAt_id.zee_mul contDiffAt_id))

theorem bend_deriv :
    HasFDerivAt bend ((ContinuousLinearEquiv.refl ℝ (Sq I)) : Sq I →L[ℝ] Sq I) 0 := by
  let f := fun x : Sq I => (2⁻¹ : ℝ) • (x * x)
  have hf : ContDiffAt ℝ ω f 0 :=
    (contDiffAt_const (c := (2⁻¹ : ℝ))).smul (contDiffAt_id.zee_mul contDiffAt_id)
  let L := fderiv ℝ f 0
  have hd : HasFDerivAt f L 0 := (hf.differentiableAt (by simp)).hasFDerivAt
  have ht : HasFDerivAt f L (- (0 : Sq I)) := by rwa [neg_zero]
  have he := ht.comp (0 : Sq I) (hasFDerivAt_id (𝕜 := ℝ) _).neg
  rw [show f ∘ Neg.neg = f by funext; simp [f]] at he
  have hl : L = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    have hv := congrArg (fun M => M x) (he.unique hd)
    change L (-x) = L x at hv
    rw [map_neg] at hv
    exact Matrix.ext fun i j => neg_eq_self.mp (congrArg (fun m => m i j) hv)
  rw [hl] at hd
  simpa only [add_zero, ContinuousLinearEquiv.coe_refl] using! (hasFDerivAt_id _).add hd

def matHalf (u : Sq I) : Sq I :=
  bend_cd.localInverse bend_deriv (by simp) ((2⁻¹ : ℝ) • u)

theorem bend_zero : bend (0 : Sq I) = 0 := by simp [bend]

theorem half_zero : matHalf (0 : Sq I) = 0 := by
  unfold matHalf
  simpa only [smul_zero, bend_zero] using
    (bend_cd (I := I)).localInverse_apply_image bend_deriv (by simp)

theorem half_cd : ContDiffAt ℝ ω matHalf (0 : Sq I) := by
  unfold matHalf
  exact chain (f := fun u : Sq I => (2⁻¹ : ℝ) • u)
     (bend_cd.to_localInverse bend_deriv (by simp))
    ((contDiffAt_const (c := (2⁻¹ : ℝ))).smul contDiffAt_id) (by simp [bend_zero])

def doubleQ (x : Sq I) := x + x + x * x

theorem half_inv : ∀ᶠ u in 𝓝 (0 : Sq I), doubleQ (matHalf u) = u := by
  have ht : Tendsto (fun u : Sq I => (2⁻¹ : ℝ) • u) (𝓝 0) (𝓝 (bend 0)) := by
    rw [bend_zero]
    simpa using ((tendsto_id (α := Sq I) (x := 𝓝 0)).const_smul (2⁻¹ : ℝ))
  filter_upwards [ht.eventually (bend_cd.hasStrictFDerivAt' bend_deriv
    (by simp)).eventually_right_inverse] with u hu
  change matHalf u + (2⁻¹ : ℝ) • (matHalf u * matHalf u) = _ at hu
  have h := congrArg ((2 : ℝ) • ·) hu
  rwa [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ (by norm_num : (2:ℝ) ≠ 0),
    one_smul, one_smul, two_smul] at h

def syl (x y z : Sq I) := z + z + (x * z + z * y)

private theorem sylvester :
    ∀ᶠ u in 𝓝 ((0 : Sq I), (0 : Sq I)), ∀ z, syl u.1 u.2 z = 0 → z = 0 := by
  have h : ∀ᶠ u in 𝓝 ((0 : Sq I), (0 : Sq I)),
      ∀ z ∈ Metric.sphere 0 1, syl u.1 u.2 z ≠ 0 := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro z hz
    have hn : syl 0 0 z ≠ 0 := by
      have hz' : z ≠ 0 := by
        rintro rfl
        simp at hz
      rw [syl, Matrix.zero_mul, Matrix.mul_zero, add_zero, add_zero, ← two_smul ℝ]
      exact smul_ne_zero (by norm_num) hz'
    have hc : ContDiffAt ℝ ∞ (fun w : (Sq I × Sq I) × Sq I => syl w.1.1 w.1.2 w.2)
        ((0, 0), z) :=
      (contDiffAt_snd.add contDiffAt_snd).add
        ((contDiffAt_fst.fst.zee_mul contDiffAt_snd).add
          (contDiffAt_snd.zee_mul contDiffAt_fst.snd))
    exact hc.continuousAt.eventually (eventually_ne_nhds hn)
  filter_upwards [h] with u hu
  intro z hz
  by_contra hn
  have hpos := norm_pos_iff.mpr hn
  apply hu (‖z‖⁻¹ • z)
  · rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
  · unfold syl at *
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, ← smul_add, ← smul_add, hz, smul_zero]

theorem tiny_exists :
    ∃ P : Sq I → Prop, (∀ᶠ x in 𝓝 0, P x) ∧
      ∀ x y, P x → P y → ∀ z, syl x y z = 0 → z = 0 := by
  have h := sylvester (I := I)
  rw [nhds_prod_eq, eventually_prod_iff] at h
  obtain ⟨P, hP, Q, hQ, h⟩ := h
  exact ⟨fun x => P x ∧ Q x, hP.and hQ, fun _ _ hp hq => h hp.1 hq.2⟩

def Tiny : Sq I → Prop := tiny_exists.choose

theorem tiny_nhds : ∀ᶠ x : Sq I in 𝓝 0, Tiny x := tiny_exists.choose_spec.1

theorem tiny_intertwine {x y z : Sq I} (hx : Tiny x) (hy : Tiny y)
    (h : doubleQ x * z = z * doubleQ y) : x * z = z * y := by
  apply sub_eq_zero.mp
  apply tiny_exists.choose_spec.2 x y hx hy
  calc
    syl x y (x * z - z * y) = doubleQ x * z - z * doubleQ y := by
      simp only [syl, doubleQ, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
      abel
    _ = 0 := sub_eq_zero.mpr h

theorem doubleQ_zero : doubleQ (0 : Sq I) = 0 := by simp [doubleQ]

structure QuadraticFiber [Swap I] (x h : Sq I) : Prop where
  eqn : doubleQ x = h
  tiny : Tiny x
  tiny_adj : Tiny xᴴ
  tiny_bar : Tiny (barFiber x)

variable [Swap I]

private theorem qfiber_nhds :
    ∀ᶠ u : Sq I in 𝓝 0, ContDiffAt ℝ ∞ matHalf u ∧ QuadraticFiber (matHalf u) u := by
  have ch := half_cd (I := I)
  have c1 : Tendsto matHalf (𝓝 (0 : Sq I)) (𝓝 0) := by
    simpa only [half_zero] using ch.continuousAt.tendsto
  have c2 : Tendsto (fun u => (matHalf u)ᴴ) (𝓝 (0 : Sq I)) (𝓝 0) := by
    simpa only [half_zero, conjTranspose_zero] using ch.zee_adj.continuousAt.tendsto
  have cb : ContDiffAt ℝ ω (fun u => barFiber (matHalf u)) (0 : Sq I) :=
    contDiffAt_zee.mpr fun i j => Complex.conjCLE.contDiff.contDiffAt.comp _
      (ch.zee_elem (Swap.rev i) (Swap.rev j))
  have c3 : Tendsto (fun u => barFiber (matHalf u)) (𝓝 (0 : Sq I)) (𝓝 0) := by
    simpa only [half_zero, barFiber_zero] using cb.continuousAt.tendsto
  filter_upwards [half_inv, ch.eventually (by simp), c1.eventually tiny_nhds,
    c2.eventually tiny_nhds, c3.eventually tiny_nhds] with u hi hc t v w
  exact ⟨hc.of_le le_top, hi, t, v, w⟩

theorem compact_half {a : ASym I I} (ha : CompactSym 0 a)
    (hz : ∀ q ζ, ζ ≠ 0 → a q 1 ζ = 0) :
    CompactSym 0 (fun q e ζ => matHalf (a q e ζ)) ∧
    ∀ᶠ e in 𝓝 (1 : Mat 4 4), ∀ q ζ, ζ ≠ 0 →
      QuadraticFiber (matHalf (a q e ζ)) (a q e ζ) := by
  have hw := ha.uniform 0 hz qfiber_nhds
  refine ⟨?_, hw.mono fun e h q ζ hn => (h q ζ hn).2⟩
  filter_upwards [ha.reg, hw] with e ha he
  intro q ζ hn
  refine ⟨chain (he q ζ hn).1 (ha.smooth q hn) (realize_apply ..), fun r hr => ?_⟩
  rw [ha.hom q hn hr, Real.rpow_zero, one_smul, one_smul]

namespace QuadraticFiber

variable {x y h k z : Sq I}

theorem intertwine (hx : QuadraticFiber x h) (hy : QuadraticFiber y k)
    (he : h * z = z * k) : x * z = z * y :=
  tiny_intertwine hx.tiny hy.tiny (by rwa [hx.eqn, hy.eqn])

theorem adj (hx : QuadraticFiber x h) (he : hᴴ = h) : xᴴ = x := by
  classical
  have he' : doubleQ xᴴ = h := by
    calc doubleQ xᴴ = (doubleQ x)ᴴ := by
            simp only [doubleQ, conjTranspose_add, conjTranspose_mul]
         _ = h := by rw [hx.eqn, he]
  simpa only [Matrix.mul_one, Matrix.one_mul] using tiny_intertwine (z := 1)
    hx.tiny_adj hx.tiny (by rw [Matrix.mul_one, Matrix.one_mul, he', hx.eqn])

theorem bar (hx : QuadraticFiber x h) (hy : QuadraticFiber y k)
    (he : k = barFiber h) : y = barFiber x := by
  classical
  have he' : doubleQ (barFiber x) = k := by
    rw [he, ← hx.eqn]
    simp only [doubleQ, barFiber_add, barFiber_mul]
  simpa only [Matrix.mul_one, Matrix.one_mul] using tiny_intertwine (z := 1)
    hy.tiny hx.tiny_bar (by rw [Matrix.mul_one, Matrix.one_mul, he', hy.eqn])

theorem support (hx : QuadraticFiber x h) (he : h * z = h) : x * z = x := by
  classical
  have hb := tiny_intertwine (z := z-1) hx.tiny tiny_nhds.self_of_nhds (by
    rw [hx.eqn, Matrix.mul_sub, Matrix.mul_one, he, sub_self, doubleQ_zero, Matrix.mul_zero])
  rwa [Matrix.mul_zero, Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hb

theorem square [DecidableEq I] (hx : QuadraticFiber x h) :
    (1+x) * (1+x) = 1+h := by
  rw [← hx.eqn, doubleQ, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one]
  abel

end QuadraticFiber
end Half

end SymProof

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action
