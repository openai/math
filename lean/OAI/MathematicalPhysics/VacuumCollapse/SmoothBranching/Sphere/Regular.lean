module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Phase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Jets
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Secant

/-!
# Joint regularity for CSS families

We use families of CSS solutions and of CSS launch probes as in Ab
and Xb. Differentiability is finite, joint in parameters and the other
variables (punctured position and, for phase fields, momentum with the
usual cutoff). Here we give the predicates, their basic calculus including
continuity in the cylinder spaces, and secants with parameter (for
tracking differentiability after division).
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere

set_option autoImplicit false
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter _root_.Matrix
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open Cyl Render Render.Gas

variable {P Q E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : P} {q : Q} {k j n l : ℕ}

/-- A jointly regular CSS family. -/
structure RegAt (k : ℕ) (f : P → V n → E) (p : P) : Prop where
  smooth {x} : x ≠ 0 → ContDiffAt ℝ k (Function.uncurry f) (p, x)
  prop : ∀ᶠ q in 𝓝 p, f q 0 = 0 ∧ IsCSS (f q)

/-- Joint regularity for a CSS phase field. -/
structure PhaseAt (l k : ℕ) (F : P → Phase n) (p : P) : Prop where
  smooth {x y} : x ≠ 0 →
    ContDiffAt ℝ k (fun z : P × V n × V 3 => F z.1 z.2.1 z.2.2) (p, x, y)
  prop : ∀ᶠ q in 𝓝 p, F q 0 = 0 ∧ IsCSS (F q) ∧ ∀ x, Profile l (F q x)

/-- Regularity for the pair of fields (metric and launch, or variants
of this, such as variations about a given seed). -/
structure SeedAt (l k : ℕ) (f : P → Seed) (p : P) : Prop where
  fst : RegAt k (fun q => (f q).1) p
  snd : PhaseAt l k (fun q => (f q).2) p

namespace RegAt
variable {f g : P → V n → E} {x : V n}

lemma at_zero (h : RegAt k f p) : f p 0 = 0 := h.prop.self_of_nhds.1
lemma css (h : RegAt k f p) : IsCSS (f p) := h.prop.self_of_nhds.2

lemma isCd (h : RegAt k f p) : IsCd k (f p) where
  at_zero := h.at_zero
  contDiffAt hx := (h.smooth hx).comp (f := fun x => (p, x)) _
    (contDiffAt_const.prodMk contDiffAt_id)

lemma mem (h : RegAt k f p) : (cdGauge k).mem (f p) :=
  (h.css.loops 1).echo.cd_mem Nat.one_pos h.isCd

lemma tendsto (h : RegAt k f p) : (cdGauge k).Tendsto f (𝓝 p) (f p) := by
  apply (cdGauge_tendsto_iff_echo Nat.one_pos
    (h.prop.mono fun _ e => ⟨e.1, (e.2.loops 1).echo⟩) h.isCd (h.css.loops 1).echo).2
  intro x hx
  exact ((tendsCAt_const (c := id) (c₀ := p) tendsto_id).prodMk tendsCAt_id).post
    (g := Function.uncurry f) (h.smooth hx)

lemma eventually (h : RegAt k f p) : ∀ᶠ q in 𝓝 p, RegAt k f q := by
  have near : ∀ᶠ q in 𝓝 p, ∀ x ∈ {x : V n | rad x = 1},
      ContDiffAt ℝ k (Function.uncurry f) (q, x) :=
    (isCompact_rad_eq _).eventually_forall_of_forall_eventually fun _ hx =>
      (h.smooth (rad_pos_iff.mp (hx.symm ▸ zero_lt_one))).eventually (by simp)
  filter_upwards [near, h.prop.eventually_nhds] with q sq hq
  refine ⟨fun {x} hx => ?_, hq⟩
  let a := (rad x)⁻¹
  refine ((sq (dir x) (rad_dir hx)).comp (f := fun z : P × V n => (z.1, a • z.2)) _
    (contDiffAt_fst.prodMk (contDiffAt_snd.const_smul a))).congr_of_eventuallyEq ?_
  filter_upwards [continuous_fst.continuousAt.eventually hq] with z hz
  exact (congrFun (hz.2 a (inv_pos.mpr (rad_pos_iff.mpr hx))) z.2).symm

lemma of_le (h : RegAt k f p) (hj : j ≤ k) : RegAt j f p where
  smooth hx := (h.smooth hx).of_le (by exact_mod_cast hj)
  prop := h.prop

lemma congr (h : RegAt k f p) (he : g =ᶠ[𝓝 p] f) : RegAt k g p where
  smooth {x} hx := (h.smooth hx).congr_of_eventuallyEq <|
    ((continuous_fst.continuousAt (x := (p, x))).eventually he).mono fun z hz => congrFun hz z.2
  prop := (he.and h.prop).mono fun _ e => e.1.symm ▸ e.2

lemma comp {m : Q → P} (h : RegAt k f (m q)) (hm : ContDiffAt ℝ k m q) :
    RegAt k (fun z => f (m z)) q where
  smooth {x} hx := (h.smooth hx).comp (f := fun z : Q × V n => (m z.1, z.2)) (q, x)
    ((hm.comp (f := Prod.fst) _ contDiffAt_fst).prodMk contDiffAt_snd)
  prop := hm.continuousAt.eventually h.prop

lemma const {u : V n → E} (hu : IsCd k u) (hc : IsCSS u) : RegAt k (fun _ => u) p where
  smooth hx := (hu.contDiffAt hx).comp _ contDiffAt_snd
  prop := .of_forall fun _ => ⟨hu.at_zero, hc⟩

lemma apply (h : RegAt k f p) (x) : ContDiffAt ℝ k (fun q => f q x) p := by
  by_cases hx : x = 0
  · subst x
    exact (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq (h.prop.mono fun _ e => e.1)
  · exact (h.smooth hx).comp (f := fun q => (q, x)) _ (contDiffAt_id.prodMk contDiffAt_const)

protected lemma zero : RegAt k (fun _ => (0 : V n → E)) p := const .zero .zero

protected lemma neg (h : RegAt k f p) : RegAt k (fun q => -f q) p where
  smooth hx := (h.smooth hx).neg
  prop := h.prop.mono fun _ e => ⟨by rw [Pi.neg_apply, e.1, neg_zero], e.2.neg⟩

protected lemma add (h : RegAt k f p) (hg : RegAt k g p) : RegAt k (fun q => f q + g q) p where
  smooth hx := (h.smooth hx).add (hg.smooth hx)
  prop := (h.prop.and hg.prop).mono fun _ ⟨e, d⟩ => ⟨by rw [Pi.add_apply, e.1, d.1, add_zero],
    e.2.add d.2⟩

protected lemma sub (h : RegAt k f p) (hg : RegAt k g p) : RegAt k (fun q => f q - g q) p := by
  simp only [sub_eq_add_neg]; exact h.add hg.neg

protected lemma smul (h : RegAt k f p) {a : P → ℝ} (ha : ContDiffAt ℝ k a p) :
    RegAt k (fun q => a q • f q) p where
  smooth hx := (ha.comp _ contDiffAt_fst).smul (h.smooth hx)
  prop := h.prop.mono fun _ e => ⟨by rw [Pi.smul_apply, e.1, smul_zero], e.2.smul _⟩

protected lemma sum {ι : Type*} {F : ι → P → V n → E} {t : Finset ι}
    (h : ∀ i ∈ t, RegAt k (F i) p) : RegAt k (fun q => ∑ i ∈ t, F i q) p := by
  classical
  induction t using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | insert _ _ e ih =>
    simp only [Finset.sum_insert e]
    exact (h _ (by simp)).add (ih fun i hi => h i (by simp [hi]))

end RegAt

namespace PhaseAt
variable {f g : P → Phase n} {x : V n}

lemma at_zero (h : PhaseAt l k f p) : f p 0 = 0 := h.prop.self_of_nhds.1
lemma css (h : PhaseAt l k f p) : IsCSS (f p) := h.prop.self_of_nhds.2.1
lemma profile (h : PhaseAt l k f p) (x) : Profile l (f p x) := h.prop.self_of_nhds.2.2 x

lemma isPhase (h : PhaseAt l k f p) : IsPhase l k (f p) where
  profile := h.profile
  at_zero := h.at_zero
  contDiffAt hx := (h.smooth hx).comp (f := fun x => (p, x)) _
    (contDiffAt_const.prodMk contDiffAt_id)

lemma of_le (h : PhaseAt l k f p) (hj : j ≤ k) : PhaseAt l j f p where
  smooth hx := (h.smooth hx).of_le (by exact_mod_cast hj)
  prop := h.prop

lemma congr (h : PhaseAt l k f p) (he : g =ᶠ[𝓝 p] f) : PhaseAt l k g p where
  smooth {x y} hx := (h.smooth hx).congr_of_eventuallyEq <|
    ((continuous_fst.continuousAt (x := (p, x, y))).eventually he).mono fun z hz =>
      congrFun (congrFun hz z.2.1) z.2.2
  prop := (he.and h.prop).mono fun _ e => e.1.symm ▸ e.2

lemma comp {m : Q → P} (h : PhaseAt l k f (m q)) (hm : ContDiffAt ℝ k m q) :
    PhaseAt l k (fun z => f (m z)) q where
  smooth {x y} hx := (h.smooth hx).comp (f := fun z : Q × V n × V 3 => (m z.1, z.2)) (q, x, y)
    ((hm.comp (f := Prod.fst) _ contDiffAt_fst).prodMk contDiffAt_snd)
  prop := hm.continuousAt.eventually h.prop

lemma const {u : Phase n} (hu : IsPhase l k u) (hc : IsCSS u) : PhaseAt l k (fun _ => u) p where
  smooth {x y} hx := (hu.contDiffAt hx).comp (f := Prod.snd) (p, x, y) contDiffAt_snd
  prop := .of_forall fun _ => ⟨hu.at_zero, hc, hu.profile⟩

lemma apply (h : PhaseAt l k f p) (x y) : ContDiffAt ℝ k (fun q => f q x y) p := by
  by_cases hx : x = 0
  · subst x
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (h.prop.mono fun _ e => congrFun e.1 y)
  · exact (h.smooth hx).comp (f := fun q => (q, x, y)) _ (contDiffAt_id.prodMk contDiffAt_const)

protected lemma zero : PhaseAt l k (fun _ => (0 : Phase n)) p := const .zero .zero

protected lemma neg (h : PhaseAt l k f p) : PhaseAt l k (fun q => -f q) p where
  smooth hx := (h.smooth hx).neg
  prop := h.prop.mono fun _ e => ⟨by rw [Pi.neg_apply, e.1, neg_zero], e.2.1.neg,
    fun x z => by
      rw [Pi.neg_apply, Pi.neg_apply, Pi.neg_apply, mul_neg]
      exact congrArg Neg.neg (e.2.2 x z)⟩

protected lemma add (h : PhaseAt l k f p) (hg : PhaseAt l k g p) :
    PhaseAt l k (fun q => f q + g q) p where
  smooth hx := (h.smooth hx).add (hg.smooth hx)
  prop := (h.prop.and hg.prop).mono fun _ ⟨e, d⟩ => ⟨by rw [Pi.add_apply, e.1, d.1, add_zero],
    e.2.1.add d.2.1, fun x => (e.2.2 x).add (d.2.2 x)⟩

protected lemma sub (h : PhaseAt l k f p) (hg : PhaseAt l k g p) :
    PhaseAt l k (fun q => f q - g q) p := by
  simp only [sub_eq_add_neg]; exact h.add hg.neg

protected lemma smul (h : PhaseAt l k f p) {a : P → ℝ} (ha : ContDiffAt ℝ k a p) :
    PhaseAt l k (fun q => a q • f q) p where
  smooth hx := (ha.comp _ contDiffAt_fst).smul (h.smooth hx)
  prop := h.prop.mono fun _ e => ⟨by rw [Pi.smul_apply, e.1, smul_zero], e.2.1.smul _,
    fun x => (e.2.2 x).smul _⟩

protected lemma sum {ι : Type*} {F : ι → P → Phase n} {t : Finset ι}
    (h : ∀ i ∈ t, PhaseAt l k (F i) p) : PhaseAt l k (fun q => ∑ i ∈ t, F i q) p := by
  classical
  induction t using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | insert _ _ e ih =>
    simp only [Finset.sum_insert e]
    exact (h _ (by simp)).add (ih fun i hi => h i (by simp [hi]))

protected lemma mul {l' : ℕ} (h : PhaseAt l k f p) (hg : PhaseAt l' k g p) :
    PhaseAt (l+l') k (fun q => f q * g q) p where
  smooth hx := (h.smooth hx).mul (hg.smooth hx)
  prop := by
    filter_upwards [h.prop, hg.prop] with q e d
    refine ⟨by rw [Pi.mul_apply, e.1, zero_mul], fun a ha => ?_, fun x => (e.2.2 x).mul (d.2.2 x)⟩
    exact congrArg₂ (· * ·) (e.2.1 a ha) (d.2.1 a ha)

protected lemma sq (h : PhaseAt l k f p) : PhaseAt (l+l) k (fun q => f q ^ 2) p := by
  simpa only [pow_two] using h.mul h

lemma eventually (h : PhaseAt l k f p) (hl : l ≠ 0) : ∀ᶠ q in 𝓝 p, PhaseAt l k f q := by
  have near : ∀ᶠ q in 𝓝 p, ∀ z ∈ ({x : V n | rad x = 1} ×ˢ shell),
      ContDiffAt ℝ k (fun z : P × V n × V 3 => f z.1 z.2.1 z.2.2) (q, z) :=
    ((isCompact_rad_eq _).prod isCompact_shell).eventually_forall_of_forall_eventually fun _ hx =>
      (h.smooth (rad_pos_iff.mp (hx.1.symm ▸ zero_lt_one))).eventually (by simp)
  filter_upwards [near, h.prop.eventually_nhds] with q sq hq
  refine ⟨fun {x y} hx => ?_, hq⟩
  by_cases hy : y ∈ shell
  · let a := (rad x)⁻¹
    refine ((sq (dir x, y) ⟨rad_dir hx, hy⟩).comp
      (f := fun z : P × V n × V 3 => (z.1, a • z.2.1, z.2.2)) _
      (contDiffAt_fst.prodMk ((contDiffAt_snd.fst.const_smul a).prodMk contDiffAt_snd.snd))
      ).congr_of_eventuallyEq ?_
    filter_upwards [continuous_fst.continuousAt.eventually hq] with z hz
    exact (congrFun (congrFun (hz.2.1 a (inv_pos.mpr (rad_pos_iff.mpr hx))) z.2.1) z.2.2).symm
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [continuous_fst.continuousAt.eventually hq,
      continuous_snd.snd.continuousAt.eventually
        (isClosed_shell.isOpen_compl.eventually_mem hy)] with z hz hs
    exact eq_zero_off_shell hl (hz.2.2 _) hs

protected lemma pack (h : PhaseAt l k f p) (hl : l ≠ 0) :
    RegAt k (fun q => pack (f q)) p where
  smooth hx := contDiffAt_pack hl ((h.eventually hl).mono fun _ e => e.isPhase)
    (fun _ _ => h.smooth) hx
  prop := h.prop.mono fun _ e => ⟨pack_at_zero e.1, fun a ha =>
    by rw [← pack_dilate ha, e.2.1 _ ha]⟩

lemma unpack_pack (h : PhaseAt l k f p) : unpack l (pack (f p)) = f p :=
  Gas.unpack_pack h.at_zero h.profile

lemma mem (h : PhaseAt l k f p) (hl : l ≠ 0) : (phaseGauge l k).mem (f p) := by
  obtain ⟨C, -, bound⟩ := unpack_bound n k l hl
  obtain ⟨r, hr⟩ := (h.pack hl).mem
  exact ⟨_, h.unpack_pack ▸ bound hr⟩

lemma tendsto (h : PhaseAt l k f p) (hl : l ≠ 0) : (phaseGauge l k).Tendsto f (𝓝 p) (f p) := by
  intro ε hε
  obtain ⟨C, hC, bound⟩ := unpack_bound n k l hl
  filter_upwards [(h.pack hl).tendsto (ε/C) (div_pos hε hC), h.eventually hl] with q hq e
  simpa only [map_sub, e.unpack_pack, h.unpack_pack, mul_div_cancel₀ _ hC.ne'] using bound hq
end PhaseAt

lemma RegAt.unpack {f : P → V (n+3) → ℝ} (h : RegAt k f p) (hl : l ≠ 0) :
    PhaseAt l k (fun q => unpack l (f q)) p where
  smooth hx := contDiffAt_unpack hl (by exact_mod_cast (le_top : (k:ℕ∞) ≤ ⊤))
    (fun _ => h.smooth) hx
  prop := h.prop.mono fun _ e => ⟨unpack_at_zero e.1, fun a ha =>
    by rw [← unpack_dilate ha, e.2 _ ha], fun _ => unpack_profile⟩

namespace SeedAt
variable {f g : P → Seed}

lemma css (h : SeedAt l k f p) : IsCSS (f p) := h.fst.css.prod h.snd.css

lemma eventually (h : SeedAt l k f p) (hl : l ≠ 0) : ∀ᶠ q in 𝓝 p, SeedAt l k f q :=
  (h.fst.eventually.and (h.snd.eventually hl)).mono fun _ e => ⟨e.1, e.2⟩

lemma of_le (h : SeedAt l k f p) (hj : j ≤ k) : SeedAt l j f p :=
  ⟨h.fst.of_le hj, h.snd.of_le hj⟩

lemma congr (h : SeedAt l k f p) (he : g =ᶠ[𝓝 p] f) : SeedAt l k g p :=
  ⟨h.fst.congr (he.fun_comp Prod.fst), h.snd.congr (he.fun_comp Prod.snd)⟩

lemma comp {m : Q → P} (h : SeedAt l k f (m q)) (hm : ContDiffAt ℝ k m q) :
    SeedAt l k (fun z => f (m z)) q := ⟨h.fst.comp hm, h.snd.comp hm⟩

protected lemma zero : SeedAt l k (fun _ => 0) p := ⟨.zero, .zero⟩

protected lemma neg (h : SeedAt l k f p) : SeedAt l k (fun q => -f q) p :=
  ⟨h.fst.neg, h.snd.neg⟩

protected lemma add (h : SeedAt l k f p) (hg : SeedAt l k g p) :
    SeedAt l k (fun q => f q + g q) p :=
  ⟨h.fst.add hg.fst, h.snd.add hg.snd⟩

protected lemma sub (h : SeedAt l k f p) (hg : SeedAt l k g p) :
    SeedAt l k (fun q => f q - g q) p :=
  ⟨h.fst.sub hg.fst, h.snd.sub hg.snd⟩

protected lemma smul (h : SeedAt l k f p) {a : P → ℝ} (ha : ContDiffAt ℝ k a p) :
    SeedAt l k (fun q => a q • f q) p :=
  ⟨h.fst.smul ha, h.snd.smul ha⟩

protected lemma sum {ι : Type*} {F : ι → P → Seed} {t : Finset ι}
    (h : ∀ i ∈ t, SeedAt l k (F i) p) : SeedAt l k (fun q => ∑ i ∈ t, F i q) p := by
  constructor
  · simp only [Prod.fst_sum]
    exact .sum (fun i hi => (h i hi).fst)
  · simp only [Prod.snd_sum]
    exact .sum (fun i hi => (h i hi).snd)

lemma pair {f : P → Tensor} {g : P → Launch} (hf : RegAt k f p) (hg : PhaseAt l k g p) :
    SeedAt l k (fun q => (f q, g q)) p := ⟨hf, hg⟩
end SeedAt

/-! ## Division by the amplitude -/

/-- The divided difference in the amplitude is itself jointly smooth,
losing one derivative. -/
lemma dslope_smooth [FiniteDimensional ℝ P] [CompleteSpace E] {f : P × ℝ → E}
    (h : ContDiffAt ℝ (k+1) f (p, 0)) :
    ContDiffAt ℝ k (fun z : P × ℝ => dslope (fun t => f (z.1, t)) 0 z.2) (p, 0) := by
  obtain ⟨U, hU, o, hp⟩ := mem_nhds_iff.mp (h.eventually (by simp))
  obtain ⟨K, hK, hp, ss⟩ := exists_compact_subset o hp
  have hm := mem_interior_iff_mem_nhds.mp hp
  have hd : ∀ x ∈ K, ContDiffAt ℝ (k+1) f x := fun _ hx => hU (ss hx)
  obtain ⟨S, hS, eq, d⟩ := PDE.exists_secant k hK hd
  have hv : ContDiffAt ℝ k (fun z : P × ℝ => (z.1, (0:ℝ))) (p, 0) :=
    contDiffAt_fst.prodMk contDiffAt_const
  refine ((hS.contDiffAt.comp _ (contDiffAt_id.prodMk hv)).clm_apply
    (contDiffAt_const (c := (0, 1)))).congr_of_eventuallyEq ?_
  filter_upwards [hm, hv.continuousAt hm] with ⟨q, t⟩ hq h0
  change dslope (fun u => f (q, u)) 0 t = S ((q, t), (q, 0)) (0, 1)
  by_cases ht : t = 0
  · subst t
    rw [dslope_same, d _ hq]
    exact (((hd _ hq).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_const 0 q).prodMk (hasDerivAt_id _))).deriv
  · have v : (q, t) - (q, 0) = t • (0, (1:ℝ)) := by ext <;> simp
    rw [dslope_of_ne _ ht, slope_def_module, sub_zero, eq _ hq _ h0, v, map_smul,
      inv_smul_smul₀ ht]

lemma smul_dslope (f : ℝ → E) (t : ℝ) : t • dslope f 0 t = f t - f 0 := by
  simpa only [sub_zero] using sub_smul_dslope f 0 t

lemma dslope_eq {f g : ℝ → E} {t : ℝ} (h : f =ᶠ[𝓝 0] g) (ht : f t = g t) :
    dslope f 0 t = dslope g 0 t := by
  by_cases e : t = 0
  · rw [e, dslope_same, dslope_same, h.deriv_eq]
  · rw [dslope_of_ne _ e, dslope_of_ne _ e, slope_def_module, slope_def_module, ht, h.self_of_nhds]

lemma dslope_zero {f : ℝ → E} {t : ℝ} (h : f =ᶠ[𝓝 0] 0) (ht : f t = 0) :
    dslope f 0 t = 0 := by
  rw [dslope_eq h ht]
  by_cases e : t = 0
  · simp [e, dslope_same]
  · simp [dslope_of_ne _ e, slope_def_module]

lemma dslope_mul {f g : ℝ → ℝ} {t c : ℝ} (h : f =ᶠ[𝓝 0] fun u => c * g u)
    (ht : f t = c * g t) : dslope f 0 t = c * dslope g 0 t := by
  rw [dslope_eq h ht]
  by_cases e : t = 0
  · rw [e, dslope_same, dslope_same, deriv_const_mul_field]
  · rw [dslope_of_ne _ e, dslope_of_ne _ e, slope_def_module, slope_def_module,
      smul_eq_mul, smul_eq_mul, ← mul_sub, mul_left_comm]

private lemma dslope_smooth_aux [FiniteDimensional ℝ P] [FiniteDimensional ℝ Q] [CompleteSpace E]
    {f : P × ℝ → Q → E}
    (h : ContDiffAt ℝ (↑(k+1 : ℕ) : ℕ∞ω) (Function.uncurry f) ((p, 0), q)) :
    ContDiffAt ℝ k (fun z : (P × ℝ) × Q =>
      dslope (fun u => f (z.1.1, u) z.2) 0 z.1.2) ((p, 0), q) := by
  let g (z : (P × Q) × ℝ) := f (z.1.1, z.2) z.1.2
  have hg : ContDiffAt ℝ (k+1) g ((p, q), 0) := by
    push_cast at h
    exact h.comp (f := fun z : (P × Q) × ℝ => ((z.1.1, z.2), z.1.2)) ((p, q), 0)
      ((contDiffAt_fst.fst.prodMk contDiffAt_snd).prodMk contDiffAt_fst.snd)
  exact (dslope_smooth hg).comp (f := fun z : (P × ℝ) × Q => ((z.1.1, z.2), z.1.2)) ((p, 0), q)
    ((contDiffAt_fst.fst.prodMk contDiffAt_snd).prodMk contDiffAt_fst.snd)

omit [NormedSpace ℝ P] in
private lemma dslope_near_aux {S : P × ℝ → Prop} (h : ∀ᶠ z in 𝓝 (p, 0), S z) :
    ∀ᶠ z in 𝓝 (p, (0:ℝ)), ∀ᶠ u in 𝓝 0, S (z.1, u) := by
  have ht : Tendsto (fun z : P × ℝ => (z.1, (0 : ℝ))) (𝓝 (p, 0)) (𝓝 (p, 0)) :=
    continuous_fst.continuousAt.prodMk_nhds continuousAt_const
  exact (ht.eventually h.eventually_nhds).mono fun z hz =>
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hz

section
variable {P' : Type*}

/-- Canonical pointwise divided difference, for regular fields. -/
def divField (f : P' × ℝ → V n → E) (z : P' × ℝ) (x : V n) :=
  dslope (fun t => f (z.1, t) x) 0 z.2

def divPhase (f : P' × ℝ → Phase n) (z : P' × ℝ) : Phase n :=
  fun x y => dslope (fun t => f (z.1, t) x y) 0 z.2

def divSeed (f : P' × ℝ → Seed) (z : P' × ℝ) : Seed :=
  (divField (fun y => (f y).1) z, divPhase (fun y => (f y).2) z)

lemma smul_divField (f : P' × ℝ → V n → E) (z) :
    z.2 • divField f z = f z - f (z.1, 0) := by
  funext x
  exact smul_dslope (fun u => f (z.1, u) x) z.2

lemma smul_divPhase (f : P' × ℝ → Phase n) (z) :
    z.2 • divPhase f z = f z - f (z.1, 0) := by
  funext x y
  exact smul_dslope (fun u => f (z.1, u) x y) z.2

lemma smul_divSeed (f : P' × ℝ → Seed) (z) :
    z.2 • divSeed f z = f z - f (z.1, 0) :=
  Prod.ext (smul_divField (fun y => (f y).1) z) (smul_divPhase (fun y => (f y).2) z)

end

section
variable [FiniteDimensional ℝ P]

lemma RegAt.divField [CompleteSpace E] {f : P × ℝ → V n → E} (h : RegAt (k+1) f (p, 0)) :
    RegAt k (divField f) (p, 0) where
  smooth hx := dslope_smooth_aux (h.smooth hx)
  prop := by
    filter_upwards [h.prop, dslope_near_aux h.prop] with z e d
    refine ⟨dslope_zero (d.mono fun _ i => i.1) e.1, fun a ha => ?_⟩
    funext x
    exact dslope_eq (d.mono fun _ i => congrFun (i.2 _ ha) x) (congrFun (e.2 _ ha) x)

lemma PhaseAt.divPhase {f : P × ℝ → Phase n} (h : PhaseAt l (k+1) f (p, 0)) :
    PhaseAt l k (divPhase f) (p, 0) where
  smooth hx := dslope_smooth_aux (f := fun z (x : V n × V 3) => f z x.1 x.2) (h.smooth hx)
  prop := by
    filter_upwards [h.prop, dslope_near_aux h.prop] with z e d
    refine ⟨?_, fun a ha => ?_, fun x y => ?_⟩
    · funext y
      exact dslope_zero (d.mono fun _ i => congrFun i.1 y) (congrFun e.1 y)
    · funext x y
      exact dslope_eq (d.mono fun _ i => congrFun (congrFun (i.2.1 _ ha) x) y)
        (congrFun (congrFun (e.2.1 _ ha) x) y)
    · exact dslope_mul (d.mono fun _ i => i.2.2 x y) (e.2.2 x y)

lemma SeedAt.divSeed {f : P × ℝ → Seed} (h : SeedAt l (k+1) f (p, 0)) :
    SeedAt l k (divSeed f) (p, 0) := ⟨h.fst.divField, h.snd.divPhase⟩

end

/-! ### Making higher quotients canonical

This uses just continuity into the weak (product) topology.
-/

lemma RegAt.continuousAt {f : P → V n → E} (h : RegAt k f p) : ContinuousAt f p :=
  continuousAt_pi.mpr fun x => (h.apply x).continuousAt

lemma PhaseAt.continuousAt {f : P → Phase n} (h : PhaseAt l k f p) : ContinuousAt f p :=
  continuousAt_pi.mpr fun x => continuousAt_pi.mpr fun y => (h.apply x y).continuousAt

lemma SeedAt.continuousAt {f : P → Seed} (h : SeedAt l k f p) : ContinuousAt f p :=
  h.fst.continuousAt.prodMk_nhds h.snd.continuousAt

section
variable {X Y : Type*} [TopologicalSpace Y] [AddCommGroup Y] [Module ℝ Y]

def ampQuot (j : ℕ) (f : X × ℝ → Y) (z : X × ℝ) : Y :=
  limUnder (𝓝[≠] z.2) fun t => (t ^ j)⁻¹ • f (z.1, t)

variable [TopologicalSpace X] [T2Space Y] {f g : X × ℝ → Y} {z : X × ℝ}

lemma ampQuot_eq (he : ∀ᶠ w in 𝓝 z, f w = w.2 ^ j • g w)
    (hc : ContinuousAt g z) : ampQuot j f z = g z := by
  have hp : Tendsto (fun t => (z.1, t)) (𝓝[≠] z.2) (𝓝 z) :=
    (tendsto_const_nhds.prodMk_nhds tendsto_id).mono_left nhdsWithin_le_nhds
  have hn : ∀ᶠ t in 𝓝[≠] z.2, t ≠ 0 := by
    by_cases e : z.2 = 0
    · rw [e]; exact self_mem_nhdsWithin
    · exact (eventually_ne_nhds e).filter_mono nhdsWithin_le_nhds
  apply Tendsto.limUnder_eq
  refine (hc.tendsto.comp hp).congr' ?_
  filter_upwards [hn, hp.eventually he] with t ht he
  rw [he, inv_smul_smul₀ (pow_ne_zero _ ht)]
  rfl

lemma ampQuot_eventuallyEq (he : ∀ᶠ w in 𝓝 z, f w = w.2 ^ j • g w)
    (hc : ∀ᶠ w in 𝓝 z, ContinuousAt g w) : ampQuot j f =ᶠ[𝓝 z] g := by
  filter_upwards [he.eventually_nhds, hc] with w e h
  exact ampQuot_eq e h

end

/-! ## Lipschitz estimates on compact parameter sets -/

variable {F : Type*} [AddCommGroup F] [Module ℝ F] {s : Gauge F}

private lemma bounded_aux {X : Type*} {l : Filter X} {g : X → F} {y : F}
    (hs : s.Valid) (hy : s.mem y) (hg : s.Tendsto g l y) :
    ∃ C, 0 < C ∧ ∀ᶠ x in l, s (g x) C := by
  obtain ⟨r, hr⟩ := hy
  refine ⟨1+r, add_pos_of_pos_of_nonneg zero_lt_one (hs.nonneg hr), ?_⟩
  filter_upwards [hg _ zero_lt_one] with x hx
  simpa using hs.add hx hr

variable {K : Set P} [FiniteDimensional ℝ P]

private lemma lip_aux (hs : s.Valid) (hK : IsCompact K) {f : P → F}
    (hb : ∀ x ∈ K, ∃ C, 0 < C ∧ ∀ᶠ y in 𝓝 x, s (f y) C)
    (d : (P × P) × ℝ → F) (hd : ∀ x v t, t • d ((x, v), t) = f (x + t • v) - f x)
    (hdb : ∀ x ∈ K, ∀ v, ∃ C, 0 < C ∧ ∀ᶠ z in 𝓝 ((x, v), 0), s (d z) C) :
    ∃ C, 0 < C ∧ ∀ y ∈ K, ∀ x ∈ K, s (f y - f x) (C * ‖y-x‖) := by
  let good (C : ℝ) (z : (P × P) × P) :=
    z.1.1 + ‖z.1.2-z.1.1‖ • z.2 = z.1.2 →
    s (f z.1.2 - f z.1.1) (C * ‖z.1.2-z.1.1‖)
  have localB (a) (ha : a ∈ K) (b) (hb' : b ∈ K) (v : P) :
      ∃ C, ∀ᶠ z in 𝓝 ((a, b), v), good C z := by
    have cx := (continuous_fst.fst.continuousAt (x := ((a, b), v)))
    have cy := (continuous_fst.snd.continuousAt (x := ((a, b), v)))
    have cn := (cy.sub cx).norm
    by_cases e : b = a
    · subst b
      obtain ⟨C, -, hC⟩ := hdb a ha v
      have ct : Tendsto (fun z : (P × P) × P => ((z.1.1, z.2), ‖z.1.2-z.1.1‖))
          (𝓝 ((a, a), v)) (𝓝 ((a, v), 0)) := by
        simpa only [Pi.sub_apply, sub_self, norm_zero] using
          ((cx.prodMk continuousAt_snd).prodMk cn).tendsto
      refine ⟨C, ?_⟩
      filter_upwards [ct.eventually hC] with ⟨⟨x, y⟩, w⟩ hw
      intro e
      change x + ‖y-x‖ • w = y at e
      simpa only [hd, e, abs_norm, mul_comm ‖y-x‖ C] using hs.smul ‖y-x‖ hw
    · obtain ⟨A, hA, hx⟩ := hb a ha
      obtain ⟨B, hB, hy⟩ := hb b hb'
      let C := (B+A+1)/‖b-a‖
      have eab : B+A < C * ‖b-a‖ := by
        rw [show C = _ by rfl, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr e))]
        exact lt_add_one _
      refine ⟨C, ?_⟩
      filter_upwards [cx.eventually hx, cy.eventually hy,
        (continuousAt_const.mul cn).eventually (lt_mem_nhds eab)] with z hx hy hc
      exact fun _ => hs.mono (hs.sub hy hx) hc.le
  have hall : ∀ᶠ C in atTop, ∀ z ∈ (K ×ˢ K) ×ˢ Metric.closedBall 0 1, good C z := by
    refine ((hK.prod hK).prod (isCompact_closedBall ..)).eventually_all ?_
    rintro ⟨⟨a, b⟩, v⟩ ⟨⟨ha, hb'⟩, -⟩
    obtain ⟨C, hC⟩ := localB a ha b hb' v
    exact eventually_prod_iff.mpr
      ⟨_, eventually_ge_atTop C, _, hC, fun {_} le {_} h e =>
        hs.mono (h e) (mul_le_mul_of_nonneg_right le (norm_nonneg _))⟩
  obtain ⟨C, hC, h⟩ := ((eventually_gt_atTop 0).and hall).exists
  refine ⟨C, hC, fun y hy x hx => ?_⟩
  by_cases e : y = x
  · subst y; simpa using hs.zero
  have ne := norm_ne_zero_iff.mpr (sub_ne_zero.mpr e)
  refine h ((x, y), ‖y-x‖⁻¹ • (y-x)) ⟨⟨hx, hy⟩, ?_⟩ ?_
  · simp [norm_smul, ne]
  · simp [smul_inv_smul₀ ne]

lemma RegAt.lip [CompleteSpace E] {f : P → V n → E} (hK : IsCompact K)
    (h : ∀ p ∈ K, RegAt (k+1) f p) :
    ∃ C, 0 < C ∧ ∀ x ∈ K, ∀ y ∈ K, cdGauge k (f x - f y) (C * ‖x-y‖) := by
  let m (z : (P × P) × ℝ) := z.1.1 + z.2 • z.1.2
  refine lip_aux (cdGauge_valid _) hK ?_ (Sphere.divField (f ∘ m)) ?_ ?_
  · intro x hx
    have a := (h x hx).of_le (Nat.le_succ _)
    exact bounded_aux (cdGauge_valid _) a.mem a.tendsto
  · intro x v t
    simpa [m] using smul_divField (f ∘ m) ((x, v), t)
  · intro x hx v
    have a : RegAt (k+1) (f ∘ m) ((x, v), 0) :=
      (h _ (by simpa [m] using hx)).comp
        (contDiffAt_fst.fst.add (contDiffAt_snd.smul contDiffAt_fst.snd))
    exact bounded_aux (cdGauge_valid _) a.divField.mem a.divField.tendsto

lemma PhaseAt.lip (hl : l ≠ 0) {f : P → Phase n} (hK : IsCompact K)
    (h : ∀ p ∈ K, PhaseAt l (k+1) f p) :
    ∃ C, 0 < C ∧ ∀ x ∈ K, ∀ y ∈ K, phaseGauge l k (f x - f y) (C * ‖x-y‖) := by
  let m (z : (P × P) × ℝ) := z.1.1 + z.2 • z.1.2
  refine lip_aux phaseGauge_valid hK ?_ (Sphere.divPhase (f ∘ m)) ?_ ?_
  · intro x hx
    have a := (h x hx).of_le (Nat.le_succ _)
    exact bounded_aux phaseGauge_valid (a.mem hl) (a.tendsto hl)
  · intro x v t
    simpa [m] using smul_divPhase (f ∘ m) ((x, v), t)
  · intro x hx v
    have a : PhaseAt l (k+1) (f ∘ m) ((x, v), 0) :=
      (h _ (by simpa [m] using hx)).comp
        (contDiffAt_fst.fst.add (contDiffAt_snd.smul contDiffAt_fst.snd))
    exact bounded_aux phaseGauge_valid (a.divPhase.mem hl) (a.divPhase.tendsto hl)

lemma SeedAt.lip (hl : l ≠ 0) {f : P → Seed} (hK : IsCompact K)
    (h : ∀ p ∈ K, SeedAt l (k+1) f p) :
    ∃ C, 0 < C ∧ ∀ x ∈ K, ∀ y ∈ K,
      cdGauge k ((f x).1 - (f y).1) (C * ‖x-y‖) ∧
      phaseGauge l k ((f x).2 - (f y).2) (C * ‖x-y‖) := by
  obtain ⟨A, hA, a⟩ := RegAt.lip hK (fun p hp => (h p hp).fst)
  obtain ⟨B, -, b⟩ := PhaseAt.lip hl hK (fun p hp => (h p hp).snd)
  exact ⟨max A B, hA.trans_le (le_max_left ..), fun x hx y hy =>
    ⟨(cdGauge_valid _).mono (a x hx y hy)
      (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _)),
    phaseGauge_valid.mono (b x hx y hy)
      (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))⟩⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere
