module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StatCNice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Halo

/-!
# Natural coordinates on a film

A film gives a movie (unit torus in spacetime) and a cutoff for
comparison between a region in the movie and a region in physical
space. It also gives a rate to convert natural time to movie time.
In sharp estimates we work in natural coordinates and, on the physical
side, in the usual radius charts.

We check here that the cutoff transfers preserve sharp smoothness
and that small perturbations of points safely within these regions
do not leave. We also construct films at a single spatial scale,
with optional time shear. Finally we verify that our multiple-scale
charts are good films; to see the inverse jet bounds, we use that
the first derivatives of the inverses can themselves be expressed
as controlled functions (in natural coordinates) composed with those
inverses.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section

section
namespace Ultra

open Filter Topology
open scoped FastInstances FastInstances.Normed

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {b : Budget} {x : Hy E} {A : Hy ℝ} {f : Hy (E → F)}

/-- Centered translation identity for jet bounds. -/
theorem jet_at_add :
    AllJetAt b A (fun y => f (x + y)) 0 ↔ AllJetAt b A f x := by
  constructor
  · intro h
    have h₀ : AllJetAt b A (fun y => f (x + y)) (-x + x) := by simpa only [neg_add_cancel]
    simpa only [add_neg_cancel_left] using h₀.comp_add_left (-x)
  · intro h
    have h₀ : AllJetAt b A f (x + 0) := by simpa only [add_zero]
    exact h₀.comp_add_left x

end Ultra
end

section
namespace Stat
open scoped Ultra.Grow

open Ultra Cyl Filter Metric Topology
open scoped FastInstances FastInstances.Normed

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {n : ℕ} {b : Budget} {p A r ν : Hy ℝ}

open Micro

theorem NiceAt.comp_clm_bound {x : Hy E} {L : Hy (E →L[ℝ] F)}
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : Hy (F → G)} (h : NiceAt b p A f (L x)) (hL : ‖L‖ ≲[b] 1) :
    NiceAt b p A (f ∘ L) x := by
  have hj : AllJetAt b 1 (fun y => L y) 0 :=
    .of_clm hL (by simp only [map_zero, norm_zero]; exact .zero)
  have hk := h.jet.congr_point (y := L 0) (.of_forall (map_zero L).symm)
  refine (hj.comp_left hk).congr ?_
  apply Ev.of_forall
  intro
  exact .of_forall fun y => by simp only [Function.comp_apply, map_add, map_smul]

theorem Nice.stretch {f : Hy (V (n+1) → E)} (h : Nice b p A f) (hν : ν ≲[b] 1) :
    Nice b p A (f ∘ stretch ν) :=
  fun _ => (h _).comp_clm_bound (stretch_bound hν)

/-- Wrap a cut field with estimates in natural coordinates. -/
theorem nice_wrap_stretch {f : Hy (V (n+1) → E)}
    (h : Nice b p A (f ∘ stretch ν)) (hν : Ev (ν ≠ 0)) (hs : Ev (Short f)) :
    Nice b p A (wrapFun f ∘ stretch ν) := by
  intro x
  have hu : Ev (∃ j, stretch ν x + grid j = Cyl.wrap (stretch ν x)) :=
    .of_forall (exists_wrap_grid _)
  obtain ⟨j, hj⟩ := ev_exists.mp hu
  refine (h.comp_add_left (stretch ν⁻¹ (grid j)) x).congr ?_
  filter_upwards [hs, hj, hν] with _ hs hj hν
  have hn : ‖stretch ν x + grid j‖ < 3/4 := by
    rw [hj]
    exact (norm_wrap _).trans_lt (by norm_num)
  filter_upwards [((stretch ν).continuous.tendsto x) (hs.wrap_ev hn)] with z he
  rw [Function.comp_apply, Function.comp_apply, map_add, stretch_inv_stretch hν, add_comm (grid j)]
  exact he

/-! ## Screens -/

namespace Screen

variable [Freq] {η : Hy (V 4 → ℝ)}

theorem bounded (h : Screen ν η) : ν ≲[b] 1 :=
  .of_le (h.pos.mono le_of_lt) h.le

theorem natural (h : Screen ν η) : Nice sharp 1 1 (η ∘ stretch ν) :=
  fun _ => NiceAt.one_iff.mpr (h.jet _)

theorem sup (h : Screen ν η) (y : Hy (V 4)) : η y ≲[sharp] 1 := by
  have he : Ev (η (stretch ν (stretch ν⁻¹ y)) = η y) :=
    h.nz.mono (fun hn => congrArg _ (stretch_inv_stretch hn y))
  have hb : ‖η (stretch ν (stretch ν⁻¹ y))‖ ≲[sharp] 1 := (h.jet _).val
  fgrow [hb, he]

theorem cd (h : Screen ν η) (k : ℕ) : Ev (ContDiff ℝ k η) := by
  have hc := h.natural.cd (.of_forall one_ne_zero) k
  filter_upwards [hc, h.nz] with _ hc hn
  have e : η ∘ stretch ν ∘ stretch ν⁻¹ = η :=
    funext fun y => congrArg _ (stretch_inv_stretch hn y)
  exact e ▸ (hc.comp (stretch ν⁻¹).contDiff)

theorem support_bound (h : Screen ν η) {y : Hy (V 4)} (hy : Ev (y ∈ tsupport η)) :
    ‖y‖ ≲[b] 1 := by
  have he : Ev (‖y‖ ≤ 1/4) := (h.short.and hy).mono
    fun h => mem_closedBall_zero_iff.mp (h.1.tsupp h.2)
  have hn : Ev (0 ≤ ‖y‖) := .of_forall (norm_nonneg _)
  fgrow [he, hn]

theorem wrap (h : Screen ν η) : Nice sharp 1 1 (wrapFun η ∘ stretch ν) :=
  nice_wrap_stretch h.natural h.nz h.short

theorem one (hs : Ev (Short η)) (h : Nice sharp 1 1 η) :
    Screen 1 η :=
  ⟨.of_forall zero_lt_one, .of_forall le_rfl, ⟨.rfl, .rfl⟩, hs,
    fun z => NiceAt.one_iff.mp ((h.stretch .rfl) z)⟩

theorem mask {η : V 4 → ℝ} (h : Mask η) : Screen 1 η :=
  one (.of_forall (fun hne => h.short hne)) (nice_mask h .rfl)

theorem mul (h : Screen ν η) {ξ : Hy (V 4 → ℝ)}
    (k : Nice sharp 1 1 (ξ ∘ stretch ν)) :
    Screen ν (η * ξ) where
  pos := h.pos
  le := h.le
  rate := h.rate
  short := h.short.mono fun hs => hs.of_vanish (fun _ e => by rw [Pi.mul_apply, e, zero_mul])
  jet z := by
    have hn := h.natural.mul k
    simp only [one_mul] at hn
    exact NiceAt.one_iff.mp (hn z)

end Screen

/-! ## Sharp transfer -/

namespace Film.Good

variable [Freq] {d : Hy Film} {x y z : Hy (V 4)} {f : Hy (V 4 → E)}

theorem coords_plain (h : Good d) (hx : Ev (d.coords x ∈ tsupport d.cut)) :
    NiceAt sharp (1/rad x) 1 d.coords x := by
  have hc := (h.coords hx).clm_comp (stretch_bound h.screen.bounded)
  simp only [mul_one] at hc
  refine (hc.add (.const (h.screen.support_bound hx))).congr ?_
  refine h.stretch_toNat.mono fun e => .of_forall fun y => ?_
  simp only [map_sub, e, sub_add_cancel]

theorem pre_toPhys (h : Good d) (hb : sharp ≤ b) (hp : 1 ≲[b] p)
    (hz : Ev (stretch d.rate z ∈ tsupport d.cut))
    (hf : NiceAt b (p/rad (d.toPhys z)) A f (d.toPhys z)) :
    NiceAt b p A (f ∘ d.toPhys) z := by
  have hn := (NiceAt.one_iff.mpr ((h.phys hz).mono_budget hb)).center
  have he : Ev (d.toPhys z ≠ 0) := h.phys_ne hz
  have hu := hf.change (rad_ne he) (s := 1) (.of_forall one_ne_zero) hp
    (by simpa only [div_one] using hn)
  simpa only [div_one] using hu

theorem pre_toNat (h : Good d) (hb : sharp ≤ b) (hp : 1 ≲[b] p)
    (hx : Ev (d.coords x ∈ tsupport d.cut))
    (hf : NiceAt b p A f (d.toNat x)) :
    NiceAt b (p/rad x) A (f ∘ d.toNat) x := by
  have hn : NiceAt b (p/1) A f (d.toNat x) := by simpa only [div_one]
  exact hn.change (.of_forall one_ne_zero) (rad_ne (h.coord_ne hx)) hp
    ((h.coords hx).mono_budget hb)

theorem screen_natural (h : Good d) (hb : sharp ≤ b) (hp : 1 ≲[b] p) :
    Nice b p 1 (d.cut ∘ stretch d.rate) :=
  (h.screen.natural.mono_budget hb).mono_freq (.of_forall one_ne_zero) hp

theorem pull_natural (h : Good d) (hb : sharp ≤ b) (hp : 1 ≲[b] p)
    (hf : CNice b p A f) : Nice b p A (d.pull f ∘ stretch d.rate) := by
  have hu : Nice b p (1 * A) (fun z => d.cut (stretch d.rate z) • f (d.toPhys z)) := by
    refine (h.screen_natural hb hp).mask (f := f ∘ d.toPhys) fun z hz => ?_
    have hy : Ev (stretch d.rate z ∈ tsupport d.cut) := hz.mono
      (fun hh => tsupport_comp_subset_preimage _ (stretch _).continuous hh)
    exact h.pre_toPhys hb hp hy (hf.niceAt (h.phys_ne hy))
  simp only [one_mul] at hu
  simp only [pull_def]
  exact nice_wrap_stretch hu h.screen.nz (h.screen.short.mono fun hs =>
    hs.of_vanish fun _ e => by rw [e, zero_smul])

theorem push_natural (h : Good d) (hb : sharp ≤ b) (hp : 1 ≲[b] p)
    (hf : Nice b p A (f ∘ stretch d.rate)) : CNice b p A (d.push f) := by
  apply CNice.of_niceAt (h.push_zero f)
  intro x _
  by_cases hx : Ev (d.coords x ∈ tsupport d.cut)
  · have hk := (h.screen_natural hb hp).smul hf
    simp only [one_mul] at hk
    refine (h.pre_toNat hb hp hx (hk (d.toNat x))).congr ?_
    refine h.stretch_toNat.mono fun e => .of_forall fun y => ?_
    simp only [push_apply, e, Function.comp_apply]
  refine NiceAt.zero.congr ?_
  filter_upwards [ev_not.mpr hx, h.cd_coords 0] with _ hn hc
  filter_upwards [(hc.continuous.tendsto x) (notMem_tsupport_iff_eventuallyEq.mp hn)] with y hy
  have hz : d.cut (d.coords y) = 0 := hy
  rw [push_apply, hz, zero_smul]

theorem pushed_cut (h : Good d) :
    CNice sharp 1 1 (d.cut ∘ d.coords) := by
  refine (h.push_natural (f := fun _ => (1:ℝ)) le_rfl .rfl
    (Nice.const (v := 1) (.const _))).congr (.of_forall (funext fun y => ?_))
  rw [push_apply, Function.comp_apply, smul_eq_mul, mul_one]

end Film.Good

/-! ## Taylor estimates and perturbations -/

section

theorem lip_of_halo {f : Hy (E → F)} {x y : Hy E}
    (hf : ∀ z : Hy E, ‖z - x‖ ≺[b] 1 → AllJetAt b 1 f z)
    (hy : ‖y - x‖ ≺[b] 1) :
    ‖f y - f x‖ ≲[b] ‖y - x‖ := by
  have hx := hf x (by simp only [sub_self, norm_zero]; fgrow [])
  have hlin := Pay.app hx.fderiv.val (.refl ‖y - x‖)
  simp only [one_mul] at hlin
  have ht := taylor_of_halo (fun z hz => hf z hz 2) hy
  simpa only [sub_add_cancel] using Pay.add (ht.trans (by fgrow [hy])) hlin

theorem taylor_scale {f : Hy (E → F)} {x : Hy E} (hr : Ev (r ≠ 0))
    (hf : ∀ y : Hy E, ‖y - x‖ ≺[b] r → NiceAt b (1/r) 1 f y)
    {v : Hy E} (hv : ‖v‖ ≺[b] 1) :
    ‖f (x + r • v) - f x‖ ≲[b] ‖v‖ ∧
      ‖f (x + r • v) - f x - r • fderiv ℝ f x v‖ ≲[b] ‖v‖ ^ 2 := by
  let g : Hy (E → F) := fun z => f (x + r • z)
  have hg (z : Hy E) (hz : ‖z - 0‖ ≺[b] 1) : AllJetAt b 1 g z := by
    simp only [sub_zero] at hz
    rw [← NiceAt.one_iff]
    apply (niceAt_rescale (f := fun u => f (x + u)) (r := r)).mpr
    apply NiceAt.comp_add_left
    apply hf
    simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    fgrow [hr, hz]
  have hv' : ‖v - 0‖ ≺[b] 1 := by simpa only [sub_zero]
  have hd := (hf x (by simp only [sub_self, norm_zero]; fgrow [hr])).cd
    (hr.mono (div_ne_zero one_ne_zero)) 1
  have e : Ev (fderiv ℝ g 0 v = r • fderiv ℝ f x v) := by
    filter_upwards [hd] with _ hd
    have u := ((hasFDerivAt_id (𝕜 := ℝ) (0 : E)).const_smul r).const_add x
    have hf' := (hd.differentiableAt (by simp)).hasFDerivAt
    have hf'' : HasFDerivAt f (fderiv ℝ f x) (x + r • (0:E)) := by simpa using hf'
    have he := (hf''.comp (0:E) u).fderiv
    change fderiv ℝ g 0 = _ at he
    rw [he]
    simp
  constructor
  · simpa only [g, sub_zero, smul_zero, add_zero] using lip_of_halo hg hv'
  · have ht := taylor_of_halo (fun z hz => hg z hz 2) hv'
    simp only [sub_zero] at ht
    refine .trans (.of_ev_eq ?_) ht
    exact e.mono fun he => by rw [he]; simp only [g, smul_zero, add_zero]

end

section

variable {x y : Hy (V 4)} {f : Hy (V 4 → E)}

theorem at_rad_near (hx : Ev (x ≠ 0)) (hy : ‖y - x‖ ≺[b] rad x)
    (h : Ev (y ≠ 0) → NiceAt b (1/rad y) A f y) :
    NiceAt b (1/rad x) A f y := by
  have hn := rad_ne hx
  have he := Pay.rad_same_of_near hy
  have hm := he.2.nz hn
  exact (h (hm.mono rad_eq_zero.not.mp)).mono_freq (hm.mono (div_ne_zero one_ne_zero))
    (by fgrow [hn, he])

theorem CNice.taylor (h : CNice b 1 1 f) (hx : Ev (x ≠ 0))
    {v : Hy (V 4)} (hv : ‖v‖ ≺[b] 1) :
    ‖f (x + rad x • v) - f x‖ ≲[b] ‖v‖ ∧
      ‖f (x + rad x • v) - f x - rad x • fderiv ℝ f x v‖ ≲[b] ‖v‖ ^ 2 :=
  taylor_scale (rad_ne hx) (fun _ hy => at_rad_near hx hy h.niceAt) hv

theorem CNice.lip (h : CNice b 1 1 f) (hx : Ev (x ≠ 0)) (hy : ‖y - x‖ ≺[b] rad x) :
    ‖f y - f x‖ ≲[b] ‖y - x‖ / rad x := by
  let v : Hy (V 4) := (rad x)⁻¹ • (y - x)
  have hn := rad_ne hx
  have en : Ev (‖v‖ = |(rad x)⁻¹| * ‖y - x‖) := .of_forall (norm_smul ..)
  have ht := (h.taylor hx (v := v) (by fgrow [en, hn, hy])).1
  have e : Ev (x + rad x • v = y) :=
    hn.mono fun hn => by simp only [v, smul_inv_smul₀ hn, add_sub_cancel]
  exact .trans (.of_ev_eq (e.mono fun he => by rw [he])) (ht.trans (by fgrow [en]))

end

private theorem perturb_ne {a d : Hy ℝ} (ha : 1 ≲[b] a) (hd : ‖d - a‖ ≺[b] 1) :
    Ev (d ≠ 0) := by
  have ht : Ev (|a| ≤ |d| + ‖d - a‖) := .of_forall (by
    intro
    rw [Real.norm_eq_abs, abs_sub_comm, add_comm]
    exact norm_le_norm_sub_add a d)
  have : 1 ≲[b] d := by fgrow [ha, hd, ht]
  exact this.nz (.of_forall one_ne_zero)

section

variable [Freq]

theorem Screen.stay {η : Hy (V 4 → ℝ)} (h : Screen ν η) (hb : sharp ≤ b)
    {z z' : Hy (V 4)} (hz : 1 ≲[b] η (stretch ν z))
    (hne : ‖z' - z‖ ≺[b] 1) : Ev (η (stretch ν z') ≠ 0) := by
  have hl := lip_of_halo (fun w _ => (h.jet w).mono_budget hb) hne
  exact perturb_ne hz (by
    change ‖(η ∘ stretch ν) z' - (η ∘ stretch ν) z‖ ≺[b] 1; fgrow [hl, hne])

namespace Film.Good

variable {d : Hy Film} {x y : Hy (V 4)}

theorem res_nonzero (h : Good d) (hx : 1 ≲[b] d.cut (d.coords x)) : Ev (x ≠ 0) :=
  h.coord_ne ((hx.nz (.of_forall one_ne_zero)).mono (fun h => subset_tsupport _ h))

theorem stay (h : Good d) (hb : sharp ≤ b) (hx : 1 ≲[b] d.cut (d.coords x))
    (hy : ‖y - x‖ ≺[b] rad x) :
    Ev (d.cut (d.coords y) ≠ 0) := by
  have hn := h.res_nonzero hx
  have hl := (h.pushed_cut.mono_budget hb).lip hn hy
  apply perturb_ne hx
  simp only [Function.comp_apply] at hl
  fgrow [hl, hy, rad_ne hn]

theorem taylor_coords (h : Good d) (hb : sharp ≤ b) (hx : 1 ≲[b] d.cut (d.coords x))
    {v : Hy (V 4)} (hv : ‖v‖ ≺[b] 1) :
    ‖d.coords (x + rad x • v) - d.coords x‖ ≲[b] ‖v‖ ∧
      ‖d.coords (x + rad x • v) - d.coords x -
        rad x • fderiv ℝ d.coords x v‖ ≲[b] ‖v‖ ^ 2 := by
  have hn := h.res_nonzero hx
  refine taylor_scale (rad_ne hn) (fun y hy => at_rad_near hn hy (fun _ => ?_)) hv
  exact (h.coords_plain ((h.stay hb hx hy).mono (fun h => subset_tsupport _ h))).mono_budget hb

end Film.Good

end

/-! ## Nesting and movie identities -/

section

variable {T T' : Type*}

theorem wrap_tsupport {f : V n → T} [Zero T] (hs : Short f) {y : V n} :
    y ∈ tsupport (wrapFun f) ↔ wrap y ∈ tsupport f := by
  obtain ⟨j, e⟩ := exists_wrap_grid y
  rw [← e, ← not_iff_not, notMem_tsupport_iff_eventuallyEq, notMem_tsupport_iff_eventuallyEq]
  have he := hs.wrap_ev (x := y) (j := j) (by rw [e]; exact (norm_wrap y).trans_lt (by norm_num))
  constructor
  · intro h
    have hz := he.symm.trans h
    have ht : Tendsto (fun z => z - grid j) (𝓝 (y + grid j)) (𝓝 y) := by
      simpa only [add_sub_cancel_right] using
        ((show Continuous (fun z => z - grid j) from continuous_id'.sub continuous_const).tendsto
          (y + grid j))
    filter_upwards [ht.eventually hz] with z h
    simpa only [sub_add_cancel, Pi.zero_apply] using h
  · intro h
    exact he.trans (h.comp_tendsto ((continuous_id'.add continuous_const).tendsto y))

theorem Nest.wrap {f g : V n → ℝ} (h : Nest f g) (hs : Short f) :
    Nest (wrapFun f) (wrapFun g) := by
  intro y hy
  obtain ⟨j, e⟩ := exists_wrap_grid y
  have hz : y + grid j ∈ tsupport f := e.symm ▸ (wrap_tsupport hs).mp hy
  have hq := mem_closedBall_zero_iff.mp (hs.tsupp hz)
  have hp : ‖y + grid j‖ < 1 / 2 := hq.trans_lt (by norm_num)
  have ht := (continuous_id'.add (continuous_const (y := grid j))).tendsto y
  filter_upwards [ht.eventually (h _ hz), (continuous_norm.tendsto _ |>.comp ht) (gt_mem_nhds hp)]
    with z h hq'
  exact (tPer_wrapFun g z j).symm.trans ((wrapFun_eq g hq').trans h)

theorem nest_mask {η : V n → ℝ} (h : Mask η) : ∃ θ, Mask θ ∧ Nest η θ := by
  obtain ⟨θ, hθ, he⟩ := h.enlarge
  exact ⟨θ, hθ, fun _ hy => he.filter_mono (nhds_le_nhdsSet hy)⟩

variable [AddCommMonoid T] [Module ℝ T] [AddCommMonoid T'] [Module ℝ T']

namespace Film

theorem pull_apply (d : Film) (f : V 4 → T) (y : V 4) :
    d.pull f y = d.cut (wrap y) • f (d.phys (wrap y)) := by rw [pull_def]; rfl

theorem tPer_pull (d : Film) (f : V 4 → T) : TPer (d.pull f) := by
  rw [pull_def]; exact tPer_wrapFun _

theorem pull_map (d : Film) (L : T →ₗ[ℝ] T') (f : V 4 → T) :
    d.pull (L ∘ f) = L ∘ d.pull f := by
  ext; rw [Function.comp_apply, pull_apply, pull_apply, Function.comp_apply, map_smul]

theorem push_map (d : Film) (L : T →ₗ[ℝ] T') (f : V 4 → T) :
    d.push (L ∘ f) = L ∘ d.push f := by
  ext; rw [Function.comp_apply, push_apply, push_apply, Function.comp_apply, map_smul]

variable {d : Film} {η : V 4 → ℝ}

theorem pull_tsupport (d : Film) (f : V 4 → T) :
    tsupport (d.pull f) ⊆ tsupport (wrapFun d.cut) := by
  apply closure_mono
  intro y hy hz
  apply hy
  change d.cut (wrap y) = 0 at hz
  rw [pull_apply, hz, zero_smul]

theorem pull_germ (hs : Short d.cut) (he : Nest d.cut η)
    (f : V 4 → T) {y : V 4} (hy : y ∈ tsupport d.cut) :
    (d.withCut η).pull f =ᶠ[𝓝 y] f ∘ d.phys := by
  have hb : ‖y‖ < 1/2 :=
    (mem_closedBall_zero_iff.mp (hs.tsupp hy)).trans_lt (by norm_num)
  filter_upwards [he y hy, continuous_norm.tendsto y (gt_mem_nhds hb)] with z hz hb
  rw [pull_apply, wrap_eq hb, withCut, Function.comp_apply]
  exact show η z • _ = _ from by rw [hz, one_smul]

theorem push_germ (hc : Continuous d.coords) (he : Nest d.cut η)
    (f : V 4 → T) {x : V 4} (hx : d.coords x ∈ tsupport d.cut) :
    (d.withCut η).push f =ᶠ[𝓝 x] f ∘ d.coords := by
  filter_upwards [(hc.tendsto x).eventually (he _ hx)] with z hz
  rw [push_apply, withCut, Function.comp_apply]
  exact show η _ • _ = _ from by rw [hz, one_smul]

theorem pull_push (hl : Function.LeftInverse d.coords d.phys) (he : Nest d.cut η)
    {f : V 4 → T} (hf : TPer f) (y : V 4) :
    d.pull ((d.withCut η).push f) y = wrapFun d.cut y • f y := by
  rw [pull_apply, push_apply]
  change d.cut (wrap y) • η (d.coords (d.phys (wrap y))) • f (d.coords (d.phys (wrap y))) = _
  rw [hl, smul_smul, he.mul, tPer_wrap hf]
  rfl

theorem push_pull (hr : Function.RightInverse d.coords d.phys) (hs : Short d.cut)
    (he : Nest d.cut η) (f : V 4 → T) (x : V 4) :
    d.push ((d.withCut η).pull f) x = d.cut (d.coords x) • f x := by
  rw [push_apply]
  by_cases hx : d.cut (d.coords x) = 0
  · rw [hx, zero_smul, zero_smul]
  rw [(pull_germ hs he f (subset_tsupport _ hx)).self_of_nhds, Function.comp_apply, hr]

end Film
end

/-! ## Few spots for a single-scale film -/

private theorem int_pow (z : ℤ) : (z : ℝ) ≤ 2 ^ z := by
  by_cases h : 0 ≤ z
  · lift z to ℕ using h
    have hk := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1) z
    norm_num at hk ⊢
    exact le_trans (le_add_of_nonneg_left zero_le_one) hk
  exact le_trans (Int.cast_nonpos.mpr (not_le.mp h).le) (by positivity)

theorem Pay.int_of_pow {z : Hy ℤ} (h : (2 : ℝ) ^ z ≐[b] 1) :
    ↑z ≲[b] 1 := by
  have h₁ : Ev ((z : ℝ) ≤ 2 ^ z) := .of_forall (int_pow _)
  have h₂ : Ev ((-(z : ℝ)) ≤ (2 ^ z)⁻¹) := .of_forall (by
    intro
    rw [← zpow_neg, ← Int.cast_neg]
    exact int_pow _)
  ugrow [h, h₁, h₂]

private theorem icc_card (k : ℤ) {C : ℝ} (hc : 0 < C) :
    ((Finset.Icc (k - ⌈C⌉) (k + ⌈C⌉)).card : ℝ) ≤ 2*C + 3 := by
  have he : ((Finset.Icc (k - ⌈C⌉) (k + ⌈C⌉)).card : ℤ) = 2*⌈C⌉ + 1 := by
    rw [Int.card_Icc]
    have := Int.ceil_nonneg hc.le
    omega
  have hh := congrArg (Int.cast (R := ℝ)) he
  push_cast at hh
  linarith only [hh, Int.ceil_lt_add_one C]

theorem Pay.int_cover (p : Hy (ℤ → Prop))
    (h : ∀ j k : Hy ℤ, Ev (p j) → Ev (p k) → (j : ℝ) - k ≲[b] 1) :
    ∃ s : Hy (Finset ℤ), ↑s.card ≲[b] 1 ∧ Ev (∀ j, p j → j ∈ s) := by
  by_cases hp : Ev (∃ k, p k)
  · obtain ⟨k, hk⟩ := ev_exists.mp hp
    obtain ⟨C, hC, hpos, hu⟩ := b.uniform p (fun j => (j : ℝ) - k) (fun _ => 1)
      fun j hj => h j k hj hk
    refine ⟨Finset.Icc (k - ⌈C⌉) (k + ⌈C⌉), ?_, hu.mono ?_⟩
    · exact .trans (.of_le (.of_forall (by intro; positivity)) (hpos.mono (icc_card k)))
        (by fgrow [b.bound_one.mpr hC])
    · intro _ h j hj
      have he : |(j:ℝ) - k| ≤ C := by simpa using h j hj
      have he' : |j-k| ≤ ⌈C⌉ := by exact_mod_cast he.trans (Int.le_ceil C)
      rw [Finset.mem_Icc]
      rw [abs_le] at he'
      omega
  · refine ⟨∅, ?_, (ev_not.mpr hp).mono fun h j hj => (h ⟨j, hj⟩).elim⟩
    simp only [Finset.card_empty, Nat.cast_zero]
    exact .zero

theorem Film.window_scale {d : Hy Film} (hr : Ev (r ≠ 0))
    (h : ∀ y : Hy (V 4), Ev (y ∈ tsupport d.cut) → rad (d.phys y) ≐[b] r) :
    ∃ s : Hy (Finset ℤ), ↑s.card ≲[b] 1 ∧ Ev (d.Covers s) := by
  let p : Hy (ℤ → Prop) := fun j =>
    ∃ y ∈ tsupport d.cut, dy (-j) (d.phys y) ∈ spotBand
  have hz (j : Hy ℤ) (hj : Ev (p j)) : (2:ℝ) ^ j ≐[b] r := by
    obtain ⟨y, hy⟩ := ev_exists.mp hj
    have he := h y (hy.mono And.left)
    have hb : rad (dy (-j) (d.phys y)) ≐[b] 1 :=
      Pay.rad_of_compact isCompact_spotBand (fun h => (spotBand_region h).1 rfl)
        (hy.mono And.right)
    simp only [dy, rad_smul, zpow_neg] at hb
    fgrow [he, hb]
  obtain ⟨s, hs, hw⟩ := Pay.int_cover (b := b) p (by
    intro j k hj hk
    simp only [← Int.cast_sub]
    apply Pay.int_of_pow
    simp only [zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0)]
    fgrow [hr, hz j hj, hz k hk])
  exact ⟨s, hs, hw.mono fun h y hy j hj => h j ⟨y, hy, hj⟩⟩

/-! ## Time shears -/

/-- Time shear; inverse given by `shear (-ϕ)`. -/
@[expose] def shear (ϕ : V n → ℝ) (y : V (n+1)) : V (n+1) :=
  tx (y 0 + ϕ (sp y)) (sp y)

section

variable (ϕ ψ : V n → ℝ)

@[simp] theorem shear_time (y : V (n+1)) :
    shear ϕ y 0 = y 0 + ϕ (sp y) := tx_zero ..

@[simp] theorem shear_sp (y : V (n+1)) :
    sp (shear ϕ y) = sp y := sp_tx ..

theorem shear_tx (t : ℝ) (x : V n) : shear ϕ (tx t x) = tx (t + ϕ x) x := by
  rw [shear, tx_zero, sp_tx]

@[simp] theorem shear_zero (y : V (n+1)) : shear 0 y = y := by
  rw [shear, Pi.zero_apply, add_zero, tx_sp]

theorem shear_eq (y : V (n+1)) : shear ϕ y = y + Pi.single 0 (ϕ (sp y)) := by
  rw [shear, ← tx_single_zero]
  simpa only [add_zero, tx_sp] using tx_add (y 0) (ϕ (sp y)) (sp y) 0

theorem shear_shear (y : V (n+1)) : shear ϕ (shear ψ y) = shear (ψ + ϕ) y := by
  rw [shear, shear_time, shear_sp, add_assoc]; rfl

@[simp] theorem shear_neg_shear (y : V (n+1)) : shear (-ϕ) (shear ϕ y) = y := by
  rw [shear_shear, add_neg_cancel, shear_zero]

@[simp] theorem shear_shear_neg (y : V (n+1)) : shear ϕ (shear (-ϕ) y) = y := by
  rw [shear_shear, neg_add_cancel, shear_zero]

variable {ϕ}

theorem shear_grid (h : TPer ϕ) (y : V (n+1)) (j : Λ (n+1)) :
    shear ϕ (y + grid j) = shear ϕ y + grid j := by
  rw [shear_eq, sp_add, show sp (grid j) = grid (Fin.tail j) from rfl, h, shear_eq, add_right_comm]

theorem tPer_shear {T : Type*} {f : V (n+1) → T} (hf : TPer f) (h : TPer ϕ) :
    TPer (f ∘ shear ϕ) :=
  fun y j => by rw [Function.comp_apply, Function.comp_apply, shear_grid h, hf]

theorem contDiff_shear {k : WithTop ℕ∞} (h : ContDiff ℝ k ϕ) :
    ContDiff ℝ k (shear ϕ) := by
  let L : ℝ →L[ℝ] V (n+1) := .single ℝ (fun _ : Fin (n+1) => ℝ) 0
  rw [funext (shear_eq ϕ)]
  exact contDiff_id.add (L.contDiff.comp (h.comp (spCLM n).contDiff))

theorem continuous_shear (h : Continuous ϕ) : Continuous (shear ϕ) :=
  contDiff_zero.mp (contDiff_shear (contDiff_zero.mpr h))

variable {y : V (n+1)}

theorem hasFDerivAt_shear (h : DifferentiableAt ℝ ϕ (sp y)) :
    HasFDerivAt (shear ϕ) (ContinuousLinearMap.id ℝ _ +
      (ContinuousLinearMap.single ℝ (fun _ => ℝ) 0).comp
        ((fderiv ℝ ϕ (sp y)).comp (spCLM n))) y := by
  rw [funext (shear_eq ϕ)]
  let L : ℝ →L[ℝ] V (n+1) := .single ℝ (fun _ : Fin (n+1) => ℝ) 0
  exact (hasFDerivAt_id y).add
    (L.hasFDerivAt.comp y (h.hasFDerivAt.comp y (spCLM n).hasFDerivAt))

theorem fderiv_shear (h : DifferentiableAt ℝ ϕ (sp y)) (v : V (n+1)) :
    fderiv ℝ (shear ϕ) y v =
      v + Pi.single 0 (fderiv ℝ ϕ (sp y) (sp v)) := by
  rw [(hasFDerivAt_shear h).fderiv]
  rfl

theorem pd_shear_zero (h : DifferentiableAt ℝ ϕ (sp y)) :
    pd 0 (shear ϕ) y = Pi.single 0 1 := by
  rw [pd, fderiv_shear h, sp_single_zero, map_zero, Pi.single_zero, add_zero]

theorem pd_shear_succ (h : DifferentiableAt ℝ ϕ (sp y)) (i : Fin n) :
    pd i.succ (shear ϕ) y = Pi.single i.succ 1 + pd i ϕ (sp y) • Pi.single 0 1 := by
  rw [pd, fderiv_shear h, sp_single_succ, ← Pi.single_smul, smul_eq_mul, mul_one]
  rfl

theorem pd_comp_shear_zero {f : V (n+1) → E} (hf : DifferentiableAt ℝ f (shear ϕ y))
    (h : DifferentiableAt ℝ ϕ (sp y)) :
    pd 0 (f ∘ shear ϕ) y = pd 0 f (shear ϕ y) := by
  rw [pd_comp hf (hasFDerivAt_shear h).differentiableAt, pd_shear_zero h]
  rfl

theorem pd_comp_shear_succ {f : V (n+1) → E} (hf : DifferentiableAt ℝ f (shear ϕ y))
    (h : DifferentiableAt ℝ ϕ (sp y)) (i : Fin n) :
    pd i.succ (f ∘ shear ϕ) y =
      pd i.succ f (shear ϕ y) + pd i ϕ (sp y) • pd 0 f (shear ϕ y) := by
  rw [pd_comp hf (hasFDerivAt_shear h).differentiableAt, pd_shear_succ h, map_add, map_smul]
  rfl

end

theorem jet_sub_self (x : Hy E) : AllJetAt b 1 (fun y => y - x) x := by
  rw [← jet_at_add]
  simp only [add_sub_cancel_left]
  exact .id (by simp only [norm_zero]; exact .zero)

namespace Nice

variable {ϕ : Hy (V n → ℝ)}

theorem shear_summand (h : Nice b 1 1 ϕ) :
    Nice b 1 1 (fun y : V (n+1) => (Pi.single 0 (ϕ (sp y)) : V (n+1))) :=
  (h.comp_clm (spCLM n)).map (.single ℝ (fun _ : Fin (n+1) => ℝ) 0)

theorem shear_jet (h : Nice b 1 1 ϕ) {y : Hy (V (n+1))} (hy : ‖y‖ ≲[b] 1) :
    AllJetAt b 1 (shear ϕ) y := by
  exact ((AllJetAt.id hy).add (NiceAt.one_iff.mp (h.shear_summand y))).congr
    (.of_forall (.of_forall (fun z => shear_eq ϕ z)))

theorem shear_center (h : Nice b 1 1 ϕ) (y : Hy (V (n+1))) :
    AllJetAt b 1 (fun z => shear ϕ z - shear ϕ y) y := by
  simp only [shear_eq, add_sub_add_comm]
  exact (jet_sub_self y).add (NiceAt.one_iff.mp (h.shear_summand y).center)

theorem comp_shear {f : Hy (V (n+1) → E)}
    (hf : Nice b p A f) (hp : 1 ≲[b] p) (h : Nice b 1 1 ϕ) :
    Nice b p A (f ∘ shear ϕ) :=
  fun y => (hf _).comp_slow_center hp (h.shear_center y)

end Nice

/-! ## Tilted and horizontal films -/

namespace Film

section

variable (w : ℝ) (ϕ : V 3 → ℝ) (η : V 4 → ℝ)

theorem tilt_phys (y : V 4) :
    (tilt w ϕ η).phys y = w • shear ϕ y := rfl

theorem tilt_coords (x : V 4) :
    (tilt w ϕ η).coords x = shear (-ϕ) (w⁻¹ • x) := by
  simp only [tilt, shear, Pi.neg_apply, sub_eq_add_neg]

variable {w}

theorem tilt_left (hw : w ≠ 0) :
    Function.LeftInverse (tilt w ϕ η).coords (tilt w ϕ η).phys :=
  fun _ => by rw [tilt_phys, tilt_coords, inv_smul_smul₀ hw, shear_neg_shear]

theorem tilt_right (hw : w ≠ 0) :
    Function.RightInverse (tilt w ϕ η).coords (tilt w ϕ η).phys :=
  fun _ => by rw [tilt_phys, tilt_coords, shear_shear_neg, smul_inv_smul₀ hw]

theorem tilt_zero_level (w : ℝ) : (tilt w 0 η).Level := by
  simp only [Level, tilt_phys, tilt_coords, neg_zero, shear_zero, Pi.smul_apply]
  exact ⟨fun _ _ h => by rw [h], fun _ _ h => by rw [h]⟩

theorem shell_eq (j : ℤ) :
    shell j η = tilt (2^j) 0 η := by
  have hp : (tilt (2^j) 0 η).phys = dy j :=
    funext fun y => by rw [tilt_phys, shear_zero]; rfl
  have hc : (tilt (2^j) 0 η).coords = dy (-j) :=
    funext fun x => by rw [tilt_coords, neg_zero, shear_zero, dy, zpow_neg]
  rw [shell, ←hp, ←hc]
  rfl

theorem shell_level (j : ℤ) : (shell j η).Level := by
  rw [shell_eq]
  exact tilt_zero_level ..

end

variable [Freq] {w : Hy ℝ} {ϕ : Hy (V 3 → ℝ)} {η : Hy (V 4 → ℝ)}

theorem tilt_radius (hs : Screen 1 η) (hϕ : Nice sharp 1 1 ϕ)
    {y : Hy (V 4)} (hy : Ev (y ∈ tsupport η)) (ha : 1 ≲[sharp] ‖shear ϕ y‖) :
    rad ((tilt w ϕ η).phys y) ≐[sharp] w := by
  have hu := (hϕ.shear_jet (hs.support_bound hy)).val
  simp only [tilt_phys, rad_smul]
  fgrow [hu, ha, Pay.rad_same (b := sharp) (shear ϕ y)]

theorem tilt_good [Later] (hw : Ev (w ≠ 0)) (hs : Screen 1 η) (hϕ : Nice sharp 1 1 ϕ)
    (ha : ∀ y : Hy (V 4), Ev (y ∈ tsupport η) → 1 ≲[sharp] ‖shear ϕ y‖) :
    Good (tilt w ϕ η) := by
  have hr (y : Hy (V 4)) (hy : Ev (y ∈ tsupport η)) :
      rad ((tilt w ϕ η).phys y) ≐[sharp] w := tilt_radius hs hϕ hy (ha y hy)
  refine {
    screen := hs
    left := hw.mono (tilt_left ϕ η)
    right := hw.mono (tilt_right ϕ η)
    cd_phys k := ?_
    cd_coords k := ?_
    away := ?_
    phys := ?_
    coords := ?_
    window := window_scale hw fun y hy =>
      ⟨(hr y hy).1.mono sharp_le, (hr y hy).2.mono sharp_le⟩
  }
  · filter_upwards [hϕ.cd (.of_forall one_ne_zero) k] with _ hc
    rw [funext (tilt_phys w ϕ η)]
    exact (contDiff_shear hc).const_smul _
  · filter_upwards [hϕ.cd (.of_forall one_ne_zero) k] with _ hc
    rw [funext (tilt_coords w ϕ η)]
    exact (contDiff_shear hc.neg).comp (contDiff_id.const_smul _)
  · exact ev_forall.mpr fun y => ev_imp.mpr fun hy =>
      ((hr y hy).2.nz hw).mono rad_eq_zero.not.mp
  · intro z hz
    change Ev (stretch 1 z ∈ tsupport η) at hz
    simp only [stretch_one] at hz
    change AllJetAt sharp (rad ((tilt w ϕ η).phys (stretch 1 z)))
      (fun t => (tilt w ϕ η).phys (stretch 1 t)) z
    simp only [stretch_one]
    apply AllJetAt.mono _ (hr z hz).2
    simp only [tilt_phys]
    exact ((hϕ.shear_jet (hs.support_bound hz)).const_smul (.refl w)).mono (by fgrow [])
  · intro x hx
    have he : rad x ≐[sharp] w := by
      have hb : Ev (rad ((tilt w ϕ η).phys ((tilt w ϕ η).coords x)) = rad x) :=
        hw.mono fun hw => congrArg _ (tilt_right ϕ η hw x)
      fgrow [hb, hr _ hx]
    change NiceAt _ _ _ (fun y => stretch 1⁻¹ _ - stretch 1⁻¹ _) x
    simp only [inv_one, stretch_one, tilt_coords]
    apply (niceAt_rescale (r := w⁻¹)
      (f := fun t => shear (-ϕ) t - shear (-ϕ) (w⁻¹ • x))).mpr
    exact (NiceAt.one_iff.mpr (hϕ.neg.shear_center _)).mono_freq
      (.of_forall one_ne_zero) (by fgrow [he, hw])

theorem shell_good [Later] (j : Hy ℤ) {η : V 4 → ℝ} (h : Mask η) :
    Good (shell j η) := by
  simp only [shell_eq]
  refine tilt_good (.of_forall (by intro; positivity)) (.mask h) .zero fun y hy => ?_
  simp only [shear_zero]
  exact (mask_rad h hy).2.trans (Pay.rad_same y).1

end Film

/-- Wrapping commutes with periodic shear if both raw fields are short. -/
theorem wrap_comp_shear {ϕ : V n → ℝ} (hp : TPer ϕ)
    {T : Type*} [Zero T] {f : V (n+1) → T} (hf : Short f) (hg : Short (f ∘ shear ϕ)) :
    wrapFun f ∘ shear ϕ = wrapFun (f ∘ shear ϕ) := by
  funext y
  rw [Function.comp_apply]
  by_cases h : ∀ j, f (shear ϕ (y + grid j)) = 0
  · obtain ⟨j, e⟩ := exists_wrap_grid (shear ϕ y)
    obtain ⟨k, g⟩ := exists_wrap_grid y
    change f (wrap _) = f (shear ϕ (wrap y))
    rw [← e, ← g, ← shear_grid hp, h j, h k]
  obtain ⟨j, hj⟩ := not_forall.mp h
  rw [← tPer_wrapFun f _ j, ← shear_grid hp,
    ← tPer_wrapFun (_ ∘ shear ϕ) y j,
    hf.wrap_eq ((hf hj).trans_lt (by norm_num)),
    hg.wrap_eq ((hg hj).trans_lt (by norm_num))]
  rfl

namespace Film

variable {T : Type*} [AddCommMonoid T] [Module ℝ T]

theorem untilt_pull {ϕ : V 3 → ℝ} {η : V 4 → ℝ} (w : ℝ)
    (hp : TPer ϕ) (hs : Short η) (hs' : Short (η ∘ shear (-ϕ))) (f : V 4 → T) :
    (tilt w ϕ η).pull f ∘ shear (-ϕ) = (tilt w 0 (η ∘ shear (-ϕ))).pull f := by
  rw [pull_def, pull_def, wrap_comp_shear hp.neg]
  · congr 1
    funext y
    simp only [Function.comp_apply, tilt_phys, shear_zero, shear_shear_neg]
    rfl
  · exact hs.of_vanish (fun _ e => by simp only [tilt, e, zero_smul])
  · apply hs'.of_vanish
    intro y e
    change η (shear (-ϕ) y) = 0 at e
    simp only [Function.comp_apply, tilt, e, zero_smul]

theorem untilt_push {ϕ : V 3 → ℝ} (w : ℝ) (η : V 4 → ℝ) (f : V 4 → T) :
    (tilt w ϕ η).push f = (tilt w 0 (η ∘ shear (-ϕ))).push (f ∘ shear (-ϕ)) := by
  funext x
  simp only [push_apply, tilt_coords, neg_zero, shear_zero, Function.comp_apply]
  rfl

theorem untilt_good [Freq] [Later] {w : Hy ℝ} {ϕ : Hy (V 3 → ℝ)} {η : Hy (V 4 → ℝ)}
    (hw : Ev (w ≠ 0)) (hs : Screen 1 η) (hϕ : Nice sharp 1 1 ϕ)
    (ha : ∀ y : Hy (V 4), Ev (y ∈ tsupport η) → 1 ≲[sharp] ‖shear ϕ y‖)
    (hc : Ev (Short (η ∘ shear (-ϕ)))) :
    Good (tilt w 0 (η ∘ shear (-ϕ))) := by
  have hn : Nice sharp 1 1 η := by
    refine hs.natural.congr ?_
    exact .of_forall (funext fun y => by rw [Function.comp_apply, stretch_one])
  refine tilt_good hw (.one hc (hn.comp_shear .rfl hϕ.neg)) .zero fun y hy => ?_
  have he : Ev (shear (-ϕ) y ∈ tsupport η) := by
    filter_upwards [hy, hϕ.cd (.of_forall one_ne_zero) 0] with _ hy hd
    exact tsupport_comp_subset_preimage _ (continuous_shear hd.continuous.neg) hy
  simpa only [shear_zero, shear_shear_neg] using ha _ he

end Film

/-! ## More jet lemmas -/

theorem stretch_center_jet {f : Hy (V (n+1) → E)} {y : Hy (V (n+1))} (hν : Ev (ν ≠ 0)) :
    AllJetAt b A (fun z => f (y + stretch ν z)) 0 ↔
      AllJetAt b A (f ∘ stretch ν) (stretch ν⁻¹ y) := by
  rw [← jet_at_add (f := f ∘ stretch ν)]
  constructor
  · exact fun h => h.congr (hν.mono fun hn => .of_forall fun y => by
      simp only [Function.comp_apply, map_add, stretch_inv_stretch hn])
  · exact fun h => h.congr (hν.mono fun hn => .of_forall fun y => by
      simp only [Function.comp_apply, map_add, stretch_inv_stretch hn])

theorem jet_inverse {f : Hy (E → ℝ)} {x : Hy E} (hn : Ev (f x ≠ 0))
    (h : AllJetAt b (f x) f x) :
    AllJetAt b (f x)⁻¹ (fun y => (f y)⁻¹) x := by
  have hu := (h.const_smul (.refl (f x)⁻¹)).mono (B := 1) (by fgrow [hn])
  have hv := (NiceAt.one_iff.mpr hu).reciprocal (by
    simp only [smul_eq_mul]
    fgrow [hn])
  have hk := (NiceAt.one_iff.mp hv).const_smul (.refl (f x)⁻¹)
  simp only [mul_one, smul_eq_mul, mul_inv, inv_inv] at hk
  exact hk.congr (hn.mono fun he => .of_forall fun _ => (inv_mul_cancel_left₀ he _).symm)

theorem jet_exp (b : Budget) (x : Hy ℝ) :
    AllJetAt b (Real.exp x) Real.exp x := by
  have hz : AllJetAt b 1 Real.exp 0 :=
    .of_compact (s := {(0:ℝ)}) isCompact_singleton
      (fun _ _ => Real.contDiff_exp.contDiffAt) (.of_forall rfl)
  rw [← jet_at_add]
  simpa only [Real.exp_add, smul_eq_mul, mul_one] using hz.const_smul (.refl (Real.exp x))

theorem jets_hyperbolic (b : Budget) (x : Hy ℝ) :
    AllJetAt b (Real.cosh x) Real.cosh x ∧ AllJetAt b (Real.cosh x) Real.sinh x := by
  have hu : Ev (Real.exp x ≤ 2 * Real.cosh x ∧ Real.exp (-x) ≤ 2 * Real.cosh x) := by
    apply Ev.of_forall
    intro
    rw [Real.cosh_eq]
    constructor <;> linarith only [Real.exp_pos x, Real.exp_pos (-x)]
  have hp : Ev (0 < Real.exp x) := .of_forall (Real.exp_pos _)
  have hm : Ev (0 < Real.exp (-x)) := .of_forall (Real.exp_pos _)
  have h₁ := (jet_exp b x).mono (B := Real.cosh x)
      (by ugrow [hu.mono And.left, hu.mono And.right, hp, hm])
  have h₂ : AllJetAt b (Real.cosh x) (fun y => Real.exp (-y)) x :=
    ((jet_exp b (-x)).comp_centered (f := fun y => -y) (by
      simpa only [neg_sub'] using (jet_sub_self (b := b) x).neg)).mono
      (by ugrow [hu.mono And.left, hu.mono And.right, hp, hm])
  constructor
  · have hk := ((h₁.add h₂).const_smul (c := 2⁻¹) (.const _))
    simp only [smul_eq_mul, one_mul, ← div_eq_inv_mul] at hk
    exact hk.congr (.of_forall (.of_forall Real.cosh_eq))
  · have hk := ((h₁.sub h₂).const_smul (c := 2⁻¹) (.const _))
    simp only [smul_eq_mul, one_mul, ← div_eq_inv_mul] at hk
    exact hk.congr (.of_forall (.of_forall Real.sinh_eq))

/-- Recover jets from a closed first-order system, without needing a
bound on the value of the solution. -/
theorem jet_closed {f : Hy (V n → E)} {g : Hy (Fin n → E → E)} {x : Hy (V n)}
    (hf : Ev (Differentiable ℝ f)) (he : Ev (∀ y i, pd i f y = g i (f y)))
    (hg : ∀ i, AllJetAt b 1 (g i) (f x)) :
    AllJetAt b 1 (fun y => f y - f x) x := by
  have hz : ‖f x - f x‖ ≲[b] 1 := by simp only [sub_self, norm_zero]; exact .zero
  intro k
  induction k with
  | zero =>
    refine .of_order_zero (hf.mono fun hd => ?_) hz
    exact (contDiff_zero.mpr (hd.continuous.sub continuous_const)).contDiffAt
  | succ k ih =>
    let L (i : Fin n) : E →L[ℝ] V n →L[ℝ] E :=
      ContinuousLinearMap.smulRightL ℝ _ _ (.proj i)
    have hj : JetAt b k 1 (fun y => ∑ i, L i (g i (f y))) x :=
      .sum fun i _ => ((hg i k).comp_centered (f := f) ih (.const _)).map _
    refine hj.of_hasFDerivAt hz ?_
    filter_upwards [hf, he] with _ hf he
    refine .of_forall fun y => ?_
    have hd : fderiv ℝ f y = ∑ i, L i (g i (f y)) := by
      refine ContinuousLinearMap.ext fun v => ?_
      rw [fderiv_apply_eq_sum_pd, sum_apply]
      exact Finset.sum_congr rfl fun i _ => by rw [he]; rfl
    exact hd ▸ (hf y).hasFDerivAt.sub_const (f x)

end Stat
end

/-! ## The chart as a film -/

namespace Stat.Chart

open Ultra Cyl Filter Metric Topology
open scoped FastInstances FastInstances.Normed

theorem film_level (c : Chart) (j : ℤ) (a b : ℝ) :
    (c.film j a b).Level :=
  ⟨fun _ _ h => by simp only [film, phys_time, h],
    fun _ _ h => by simp only [film, coords_time, h]⟩

variable {c : Hy Chart} {z y : Hy (V 4)} {j : Hy ℤ} {a b : ℝ}

namespace Valid

variable [Freq] (h : Valid c)
include h

local notation "σ" => stretch c.D⁻¹
local notation "s" z:max => (σ z 0)

theorem d_inv_bound : c.D⁻¹ ≲[sharp] 1 := by
  have hd : Ev (1 ≤ c.D) := h.works.mono Works.dLarge
  fgrow [hd]

theorem sigma_bound : ‖(σ : V 4 →L[ℝ] V 4)‖ ≲[sharp] 1 :=
  stretch_bound h.d_inv_bound

private theorem time_eq : Ev (∀ z : V 4, c.D * (s z) = z 0) :=
  h.dPos.mono fun hd z => by rw [stretch_tx, tx_zero, mul_inv_cancel_left₀ hd.ne']

theorem cosh_jet (z : Hy (V 4)) :
    AllJetAt sharp (Real.cosh (c.D * (s z)))
      (fun u => Real.cosh (c.D * (s u))) z ∧
    AllJetAt sharp (Real.cosh (c.D * (s z)))
      (fun u => Real.sinh (c.D * (s u))) z := by
  let f : Hy (V 4 → ℝ) := fun u => c.D * (s u)
  have hf : AllJetAt sharp 1 (fun u => f u - f z) z := by
    refine ((jet_sub_self z).apply 0).congr (h.time_eq.mono fun he => ?_)
    exact .of_forall fun u => by simp only [f, he, Pi.sub_apply]
  obtain ⟨h₁, h₂⟩ := jets_hyperbolic sharp (f z)
  exact ⟨h₁.comp_centered (f := f) hf, h₂.comp_centered (f := f) hf⟩

theorem damp_jet (z : Hy (V 4)) :
    AllJetAt sharp (c.damp (s z)) (fun u => c.damp (s u)) z :=
  jet_inverse (f := fun u : V 4 => Real.cosh (c.D * (s u)))
    (.of_forall (Real.cosh_pos _).ne') (h.cosh_jet z).1

theorem tau_jet (z : Hy (V 4)) :
    AllJetAt sharp 1 (fun u => c.tau (s u)) z := by
  simp only [tau, Real.tanh_eq_sinh_div_cosh, div_eq_mul_inv]
  refine (((h.cosh_jet z).2).mul (h.damp_jet z)).mono ?_
  exact .of_ev_eq (.of_forall (mul_inv_cancel₀ (Real.cosh_pos _).ne'))

theorem R_jet (j : Hy ℤ) (z : Hy (V 4)) :
    AllJetAt sharp (c.R j (s z)) (fun u => c.R j (s u)) z :=
  (h.cosh_jet z).1.const_smul (.refl ((2:ℝ)^j))

theorem zone_bound (hy : Ev (y ∈ c.zone 1)) : ‖y‖ ≲[sharp] 1 :=
  .trans (.of_le (.of_forall (norm_nonneg y))
    ((h.works.and hy).mono fun he => he.1.norm_le he.2)) (.const _)

theorem rho_bound (hy : Ev (y ∈ c.zone 1)) : c.rho y ≐[sharp] 1 := by
  have lo : Ev (1/c.B ≤ c.rho y) := hy.mono fun hy => by
    simpa only [show (2:ℝ)-1 = 1 from by norm_num] using hy.2.1
  have hi : Ev (c.rho y ≤ 2*c.B/16) := hy.mono fun hy => by
    simpa only [one_add_one_eq_two] using hy.2.2
  fgrow [lo, hi, h.bSize, h.bPos]

theorem rad_bound (hy : Ev (y ∈ c.zone 1)) (j : Hy ℤ) :
    rad (c.phys j y) ≐[sharp] c.R j (y 0) := by
  simp only [rad_phys]
  fgrow [h.rho_bound hy]

theorem stretch_jet (hz : Ev (σ z ∈ c.zone 1)) : AllJetAt sharp 1 σ z :=
  .of_clm h.sigma_bound (h.zone_bound hz)

theorem base_jet (hz : Ev (σ z ∈ c.zone 1)) :
    AllJetAt sharp 1 (c.base ∘ σ) z := by
  have hj := ((h.stretch_jet hz).map (spCLM _)).const_smul h.bBound
  simp only [one_mul] at hj
  exact ((h.tau_jet z).prodMk hj).map (txCLE _).toContinuousLinearMap

theorem rho_jet (hz : Ev (σ z ∈ c.zone 1)) :
    AllJetAt sharp 1 (c.rho ∘ σ) z := by
  have hj := h.base_jet hz
  have hn : 1 ≲[sharp] ‖c.base (σ z)‖ :=
    (h.rho_bound hz).2.trans (Pay.rad_same (c.base (σ z))).1
  exact hj.comp_left (((Halo.univ_of_norm hj.val).punctured hn).allJetAt
    (fun _ hx => contDiffAt_rad hx))

theorem phys_jet (hz : Ev (σ z ∈ c.zone 1)) (j : Hy ℤ) :
    AllJetAt sharp (rad (c.phys j (σ z))) (c.phys j ∘ σ) z := by
  have hk := (h.R_jet j z).smul (h.base_jet hz)
  simp only [mul_one] at hk
  exact (hk.mono (h.rad_bound hz j).2).congr
    (.of_forall (.of_forall (fun _ => phys_eq ..)))

private theorem inv_b_const (z : Hy (V 4)) :
    AllJetAt sharp 1 (fun _ => c.B⁻¹) z :=
  .const (by fgrow [h.bSize])

theorem Jrow_jet (hz : Ev (σ z ∈ c.zone 1)) (i : Fin 4) :
    AllJetAt sharp 1 (fun u => c.J (σ u) i) z := by
  cases i using Fin.cases with
  | zero =>
    have hj := (h.tau_jet z).neg.smul ((h.stretch_jet hz).map (spCLM 3))
    simp only [one_mul] at hj
    exact ((AllJetAt.const (c := 1) (.const _)).prodMk hj).map
      (txCLE 3).toContinuousLinearMap
  | succ i =>
    exact (AllJetAt.zero.prodMk ((h.inv_b_const z).map
      (.single ℝ (fun _ => ℝ) i))).map (txCLE 3).toContinuousLinearMap

open scoped ContDiff in
theorem cut_jet (hw : Width a b) (z : Hy (V 4)) :
    AllJetAt sharp 1 (c.cut a b ∘ σ) z := by
  by_cases hz : Ev (σ z ∈ c.zone 1)
  · let F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun x =>
      Real.smoothTransition ((1+b - 10*x.1.1)/(b-a)) *
      Real.smoothTransition ((1+b + 10*x.1.1)/(b-a)) *
      Real.smoothTransition ((x.2.1 * x.1.2 - (2-b))/(b-a)) *
      Real.smoothTransition ((1+b - 16*x.1.2 * x.2.2)/(b-a))
    have hF : ContDiff ℝ ∞ F := by
      have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
      refine (((hs.comp ?_).mul (hs.comp ?_)).mul (hs.comp ?_)).mul (hs.comp ?_)
      all_goals fun_prop
    have hb : AllJetAt sharp 1 (fun _ => c.B) z := .const (by fgrow [h.bBound])
    have hj := (((h.stretch_jet hz).apply 0).prodMk (h.rho_jet hz)).prodMk
      (hb.prodMk (h.inv_b_const z))
    exact (hj.comp_left ((Halo.univ_of_norm hj.val).allJetAt (fun _ _ => hF.contDiffAt))).congr
      (.of_forall (.of_forall fun _ => by simp only [Function.comp_apply, cut, F, div_eq_mul_inv]))
  · refine AllJetAt.zero.congr ?_
    filter_upwards [ev_not.mpr hz, h.works] with _ hn h
    exact (h.cut_zero_near hw (fun hz => hn (h.zone_mono hw.le_one hz))).comp_tendsto
      ((σ).continuous.tendsto z)

end Valid

/-! ### Inverse jets -/

section

variable {c : Chart}

private theorem pd_affine (f : V 4 → V 4) (h : Differentiable ℝ f)
    (x : V 4) (r : ℝ) (u : V 4) (i : Fin 4) :
    pd i (fun v => f (x + r • v)) u = r • pd i f (x + r • u) := by
  have hg := ((hasFDerivAt_id (𝕜 := ℝ) u).const_smul r).const_add x
  change HasFDerivAt (fun v => x + r • v) _ u at hg
  change pd i (f ∘ fun v => x + r • v) u = _
  rw [pd_comp (h _) hg.differentiableAt, pd, hg.fderiv]
  exact map_smul (fderiv ℝ f (x + r • u)) r (Pi.single i 1)

private theorem pd_inverse_aux (h : Works c) (j : ℤ) (x : V 4) (r : ℝ) (u : V 4) (i : Fin 4) :
    let f := fun v => stretch c.D (c.coords j (x + r • v))
    let y := stretch c.D⁻¹ (f u)
    pd i f u = (r * (c.R j (y 0))⁻¹) • c.J y i := by
  dsimp only
  have hd := (h.contDiff_coords (n := 1) j).differentiable one_ne_zero
  rw [inv_stretch_stretch h.dPos.ne', pd_clm_comp, pd_affine _ hd, map_smul, mul_smul]
  · congr 1
    let y := c.coords j (x + r • u)
    have ht := h.pd_coords j y i
    rw [show c.phys j y = x + r • u from h.phys_coords ..] at ht
    conv_rhs =>
      rw [← stretch_inv_stretch h.dPos.ne' (c.J y i),
        stretch_eq, ← ht, map_smul, inv_smul_smul₀ (c.R_pos ..).ne']
  · exact (hd _).comp u (by fun_prop)

end

namespace Valid

variable [Freq] (h : Valid c) {x : Hy (V 4)}
include h

local notation "σ" => stretch c.D⁻¹

theorem inverse_jet (hx : Ev (c.coords j x ∈ c.zone 1)) :
    NiceAt sharp (1 / rad x) 1
      (fun t => stretch c.D (c.coords j t) - stretch c.D (c.coords j x)) x := by
  let f : Hy (V 4 → V 4) := fun u => stretch c.D (c.coords j (x + rad x • u))
  let g : Hy (Fin 4 → V 4 → V 4) := fun i z =>
    (rad x * (c.R j (σ z 0))⁻¹) • c.J (σ z) i
  have e : Ev (σ (f 0) = c.coords j x) := h.dPos.mono fun hd => by
    simp only [f, smul_zero, add_zero, inv_stretch_stretch hd.ne']
  have hz : Ev (σ (f 0) ∈ c.zone 1) := (e.and hx).mono fun h => h.1.symm ▸ h.2
  have he : Ev (rad (c.phys j (σ (f 0))) = rad x) := (e.and h.works).mono fun h => by
    rw [h.1, h.2.phys_coords]
  have hk : AllJetAt sharp 1 (fun u => f u - f 0) 0 := by
    refine jet_closed (g := g) ?_ ?_ fun i => ?_
    · refine h.works.mono fun h => ?_
      exact (stretch _).differentiable.comp
        (((h.contDiff_coords (n := 1) _).differentiable one_ne_zero).comp
          (by fun_prop))
    · exact h.works.mono fun h u i => pd_inverse_aux h j x (rad x) u i
    · have hpos : Ev (c.R j (σ (f 0) 0) ≠ 0) := .of_forall (c.R_pos ..).ne'
      have hu := jet_inverse (f := fun z => c.R j (σ z 0)) hpos (h.R_jet j _)
      refine ((hu.const_smul (.refl (rad x))).smul (h.Jrow_jet hz i)).mono ?_
      fgrow [h.rad_bound hz j, he, hpos]
  simpa only [NiceAt, f, smul_zero, add_zero, one_div, inv_inv] using hk

private theorem zone_of_cut (hw : Width a b) : Ev (tsupport (c.cut a b) ⊆ c.zone 1) :=
  h.works.mono fun h => (h.cut_tsupport hw).trans (h.zone_mono hw.le_one)

variable [Later]

theorem screen (hw : Width a b) : Screen c.D⁻¹ (c.cut a b) where
  pos := h.dPos.mono inv_pos_of_pos
  le := h.works.mono fun h => inv_le_one_of_one_le₀ h.dLarge
  rate := by fgrow [h.dSub]
  short := h.works.mono fun h => (h.mask_cut hw).short
  jet := h.cut_jet hw

theorem film_covers (j : Hy ℤ) (hw : Width a b) :
    Ev ((c.film j a b).Covers (c.window j)) := by
  filter_upwards [h.works, h.zone_of_cut hw, h.window_spot] with _ h hz hw
  intro y hy k hk
  refine c.window_symm.mpr (hw (c.phys j y) k hk (h.mem_rowsAt.mpr ?_))
  rw [h.coords_phys]
  exact hz hy

theorem film_good (j : Hy ℤ) (hw : Width a b) : Film.Good (c.film j a b) where
  screen := h.screen hw
  left := h.works.mono fun h => h.coords_phys _
  right := h.works.mono fun h => h.phys_coords _
  cd_phys _ := .of_forall (c.contDiff_phys _)
  cd_coords _ := h.works.mono fun h => h.contDiff_coords _
  away := (h.works.and (h.zone_of_cut hw)).mono fun h _ hy => h.1.phys_ne (h.2 hy) _
  phys _ hz := h.phys_jet (((h.zone_of_cut hw).and hz).mono fun h => h.1 h.2) _
  coords _ hx := by
    simp only [Film.toNat, film, inv_inv]
    exact h.inverse_jet (((h.zone_of_cut hw).and hx).mono fun h => h.1 h.2)
  window := ⟨_, h.window_sub j, h.film_covers j hw⟩

end Valid

open scoped Matrix

namespace Works

variable {c : Chart} (h : Works c)
include h

theorem nest_cut {a' b' : ℝ} (hw : Width a b) (hw' : Width a' b') (hb : b < a') :
    Nest (c.cut a b) (c.cut a' b') := by
  intro y hy
  filter_upwards [h.zone_mem hb (h.cut_tsupport hw hy)] with z hz
  exact h.cut_one hw' hz

theorem coords_linear (j : ℤ) (x v : V 4) :
    rad x • fderiv ℝ (c.coords j) x v =
      c.rho (c.coords j x) • c.step ((c.J (c.coords j x))ᵀ *ᵥ v) := by
  let y := c.coords j x
  have hr : rad x = c.rho y * c.R j (y 0) := by
    conv_lhs => rw [← h.phys_coords j x]
    rw [rad_phys, mul_comm]
  have he : (c.J y)ᵀ *ᵥ v = ∑ i, v i • c.J y i := by
    funext k
    rw [Finset.sum_apply]
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, Matrix.transpose_apply, mul_comm]
  change _ = c.rho y • _
  rw [hr, mul_smul]
  congr 1
  rw [he, ← stretch_eq, map_sum, fderiv_apply_eq_sum_pd, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have ht := h.pd_coords j y i
  rw [show c.phys j y = x from h.phys_coords ..] at ht
  rw [map_smul, stretch_eq, smul_comm (c.R ..), ht]

end Works

namespace Valid

variable [Freq] (h : Valid c) {x v : Hy (V 4)} {β : Budget}
include h

theorem cut_pay (hw : Width a b) (hy : Ev (y ∈ c.zone a)) :
    1 ≲[β] c.cut a b y :=
  .of_ev_eq ((h.works.and hy).mono fun h => (h.1.cut_one hw h.2).symm)

variable [Later]

theorem stays_natural (hw : Width a b) (hβ : sharp ≤ β)
    (hy : Ev (y ∈ c.zone a)) (hv : ‖v‖ ≺[β] 1) :
    Ev (y + c.step v ∈ c.zone b) := by
  let z : Hy (V 4) := stretch c.D y
  have hu : Ev (stretch c.D⁻¹ z = y) :=
    h.dPos.mono fun hd => inv_stretch_stretch hd.ne' y
  have hz : 1 ≲[β] c.cut a b (stretch c.D⁻¹ z) :=
    (h.cut_pay hw hy).trans (.of_ev_eq (hu.mono fun hu => by rw [hu]))
  have hn := (h.screen hw).stay hβ hz (z' := z + v)
    (by simpa only [add_sub_cancel_left])
  filter_upwards [h.works, hu, hn] with _ h e hn
  rw [map_add, e, stretch_eq] at hn
  exact h.cut_mem hw hn

theorem stays (hw : Width a b) (hy : Ev (y ∈ c.zone a)) (hv : ‖v‖ ≺ₛ 1) :
    Ev (y + v ∈ c.zone b) := by
  have ht : ‖stretch c.D v‖ ≺ₛ 1 := by
    have hk := Pay.app (stretch_bound h.dSub.1) (.refl ‖v‖)
    fgrow [hk, hv]
  filter_upwards [h.stays_natural hw sharp_le hy ht, h.dPos] with _ hs hd
  rwa [← stretch_eq, inv_stretch_stretch hd.ne'] at hs

theorem stays_phys (hw : Width a b) (hβ : sharp ≤ β)
    (hx : Ev (c.coords j x ∈ c.zone a)) (hy : ‖y - x‖ ≺[β] rad x) :
    Ev (c.coords j y ∈ c.zone b) := by
  have hn := (h.film_good j hw).stay hβ (h.cut_pay hw hx) hy
  exact (h.works.and hn).mono fun h => h.1.cut_mem hw h.2

theorem taylor_coords (hw : Width a b) (hβ : sharp ≤ β)
    (hx : Ev (c.coords j x ∈ c.zone a)) (hv : ‖v‖ ≺[β] 1) :
    ‖c.coords j (x + rad x • v) - c.coords j x‖ ≲[β] ‖v‖ ∧
      ‖c.coords j (x + rad x • v) - c.coords j x -
        c.rho (c.coords j x) • c.step ((c.J (c.coords j x))ᵀ *ᵥ v)‖ ≲[β] ‖v‖ ^ 2 := by
  have hk := (h.film_good j hw).taylor_coords hβ (x := x) (h.cut_pay hw hx) hv
  refine ⟨hk.1, .trans (.of_ev_eq ?_) hk.2⟩
  exact h.works.mono fun h => by
    simp only [film, h.coords_linear]

end Valid

end Stat.Chart

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
