module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.BillBasic

/-!
# Cylinder jets

Arithmetic of the cylinder version `CNice` of `Nice`; reformulations
via gauge balls, spots, etc.

Also the general notion `Film` of transition between physical
coordinates and a (possibly time-compressed) spacetime torus; includes
dilation and chart transitions. The main concepts:

* `Screen`: cutoff with sharp jets in natural coordinates;
* `Nest`: one cutoff effectively inside another;
* `Film.Good`: screen with admissible coordinate change.

Finally, Taylor and interpolation estimates, in particular for
negligible perturbations of regular fields on the cylinder.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

public section

section
namespace Stat

open Cyl Filter Topology
open scoped ContDiff

open Ultra Micro
open scoped FastInstances FastInstances.Normed

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {n : ℕ} {p q r A B : Hy ℝ} {b b' : Budget} {α β γ : Prop}

/-! ## Scaled jet helpers -/

theorem NiceAt.rescale {f : Hy (E → F)} {x : Hy E}
    (h : NiceAt b p A f (r • x)) (hr : Ev (r ≠ 0)) :
    NiceAt b (p * r) A (fun y => f (r • y)) x := by
  refine h.jet.congr (hr.mono fun hr => .of_forall fun y => ?_)
  beta_reduce
  rw [smul_add, smul_smul, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hr, one_mul]

theorem niceAt_rescale {f : Hy (E → F)} {x : Hy E} :
    NiceAt b p A (fun y => f (r • y)) x ↔ NiceAt b (p/r) A f (r • x) := by
  simp only [NiceAt, smul_add, smul_smul, inv_div]
  simp only [div_eq_mul_inv]

theorem NiceAt.reciprocal {f : Hy (E → ℝ)} {x : Hy E}
    (h : NiceAt b p 1 f x) (hv : 1 ≲[b] f x) :
    NiceAt b p 1 (fun y => (f y)⁻¹) x := by
  have nz := hv.nz (.of_forall one_ne_zero)
  let g : Hy (E → ℝ) := fun y => (f x)⁻¹ * f y
  have h₁ : (f x)⁻¹ ≲[b] 1 := by fgrow [hv]
  have hg : NiceAt b p (1:ℝ)⁻¹ g x := by
    exact (h.const_smul h₁).mono (by fgrow [])
  have hi : NiceAt b 1 1 (fun y : ℝ => y⁻¹) (g x) := by
    rw [NiceAt.one_iff]
    refine AllJetAt.of_compact (s := {(1:ℝ)}) isCompact_singleton ?_ ?_
    · rintro _ rfl
      exact contDiffAt_inv _ one_ne_zero
    exact nz.mono fun he => Set.mem_singleton_iff.mpr (inv_mul_cancel₀ he)
  refine (((hi.comp (.of_forall one_ne_zero) hg).const_smul h₁).mono (by fgrow [])).congr ?_
  refine nz.mono fun he => .of_forall fun y => ?_
  simp only [Function.comp, g, smul_eq_mul, mul_inv, inv_inv]
  rw [← mul_assoc, inv_mul_cancel₀ he, one_mul]

/-- Rescaled composition for a fast outer field with a slowly
varying inner coordinate map. `s` is the reference length in
the domain; `r` the one in the intermediate space. -/
theorem NiceAt.change {f : Hy (E → F)} {g : Hy (F → G)} {x : Hy E}
    {s : Hy ℝ} (hg : NiceAt b (p/r) A g (f x)) (hr : Ev (r ≠ 0))
    (hs : Ev (s ≠ 0)) (hp : 1 ≲[b] p)
    (hf : NiceAt b (1/s) r (fun y => f y - f x) x) :
    NiceAt b (p/s) A (g ∘ f) x := by
  refine hg.comp_center ?_ (hf.boost ?_ ?_ ?_ ?_)
  · exact (hr.and (hp.nz (.of_forall one_ne_zero))).mono fun h => div_ne_zero h.2 h.1
  · exact hs.mono fun h => div_ne_zero one_ne_zero h
  · fgrow [hp]
  · simp only [sub_self, norm_zero]
    exact .zero
  · fgrow [hp, hs, hr]

theorem niceAt_unit {f : Hy (V n → E)} {x : Hy (V n)} :
    NiceAt b p A (fun y => f (rad x • y)) (dir x) ↔ NiceAt b (p/rad x) A f x := by
  rw [niceAt_rescale]
  simp only [rad_smul_dir]

theorem rad_ne {x : Hy (V n)} (hx : Ev (x ≠ 0)) : Ev (rad x ≠ 0) :=
  hx.mono rad_eq_zero.not.mpr

theorem niceAt_rad {x : Hy (V n)} (hx : Ev (x ≠ 0)) (hp : 1 ≲[b] p) :
    NiceAt b (p/rad x) (rad x) rad x := by
  rw [← niceAt_unit]
  have hr : NiceAt b 1 1 rad (dir x) := by
    refine NiceAt.one_iff.mpr (AllJetAt.of_compact (isCompact_band 0 0)
      (fun _ hy => contDiffAt_rad hy.1) ?_)
    refine hx.mono fun h => ?_
    rw [mem_band_iff, Real.exp_zero, rad_dir h]
    exact ⟨le_rfl, le_rfl⟩
  have h := hr.mono_freq (.of_forall one_ne_zero) hp
  simpa only [smul_eq_mul, rad_smul, abs_of_nonneg (rad_nonneg _), mul_one] using
    h.const_smul (.refl (rad x))

/-! ## Basic lemmas -/

variable {f g : Hy (V 4 → E)} {x : Hy (V 4)}

namespace CNice

theorem niceAt (h : CNice b p A f) (hx : Ev (x ≠ 0)) :
    NiceAt b (p/rad x) A f x := by
  simpa only [NiceAt, inv_div] using h.at_pt hx

theorem of_niceAt (z : Ev (f 0 = 0))
    (h : ∀ ⦃x : Hy (V 4)⦄, Ev (x ≠ 0) → NiceAt b (p/rad x) A f x) :
    CNice b p A f := by
  refine ⟨z, fun _ hx => ?_⟩
  simpa only [NiceAt, inv_div] using h hx

theorem val (h : CNice b p A f) (x : Hy (V 4)) : ‖f x‖ ≲[b] A := by
  by_cases e : Ev (x = 0)
  · have : Ev (‖f x‖ = 0) := (e.and h.zero).mono fun h => by rw [h.1, h.2, norm_zero]
    fgrow [this]
  exact (h.niceAt (ev_not.mpr e)).val

theorem cd (h : CNice b p A f) (hp : Ev (p ≠ 0)) (k : ℕ) :
    Ev (IsCd k f) := by
  have d : Ev (∀ x, x ≠ 0 → ContDiffAt ℝ k f x) :=
    ev_forall.mpr fun x => ev_imp.mpr fun hx =>
      (h.niceAt hx).cd ((hp.and (rad_ne hx)).mono fun h => div_ne_zero h.1 h.2) k
  exact (h.zero.and d).mono fun h => ⟨h.1, h.2 _⟩

theorem congr (h : CNice b p A f) (e : Ev (f = g)) : CNice b p A g :=
  of_niceAt ((e.and h.zero).mono fun h => h.1 ▸ h.2) fun _ hx =>
    (h.niceAt hx).congr (e.mono fun e => e.symm ▸ EventuallyEq.rfl)

theorem mono (h : CNice b p A f) (hA : A ≲[b] B) : CNice b p B f :=
  ⟨h.zero, fun _ hx => (h.at_pt hx).mono hA⟩

theorem mono_budget (h : CNice b p A f) (hb : b ≤ b') : CNice b' p A f :=
  ⟨h.zero, fun _ hx => (h.at_pt hx).mono_budget hb⟩

theorem mono_freq (h : CNice b p A f) (hp : Ev (p ≠ 0)) (hq : p ≲[b] q) :
    CNice b q A f :=
  of_niceAt h.zero fun _ hx =>
    (h.niceAt hx).mono_freq ((hp.and (rad_ne hx)).mono fun h => div_ne_zero h.1 h.2)
      (by fgrow [hq])

theorem reg [Freq] (h : CNice b p A f) (hb : b ≤ poly) (hp : Tame p)
    (hA : A ≲[poly] 1) : CReg f :=
  ((h.mono_budget hb).mono hA).mono_freq hp.nz hp.1

theorem null : CNice b p A (0 : Hy (V 4 → E)) :=
  ⟨.of_forall rfl, fun _ _ => .zero⟩

theorem add (h : CNice b p A f) (k : CNice b p A g) : CNice b p A (f + g) :=
  ⟨(h.zero.and k.zero).mono fun e => by rw [Pi.add_apply, e.1, e.2, add_zero],
    fun _ hx => (h.at_pt hx).add (k.at_pt hx)⟩

theorem neg (h : CNice b p A f) : CNice b p A (-f) :=
  ⟨h.zero.mono fun e => by rw [Pi.neg_apply, e, neg_zero],
    fun _ hx => (h.at_pt hx).neg⟩

theorem sub (h : CNice b p A f) (k : CNice b p A g) : CNice b p A (f - g) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem prodMk {g : Hy (V 4 → F)} (h : CNice b p A f) (k : CNice b p A g) :
    CNice b p A (fun x => (f x, g x)) :=
  ⟨(h.zero.and k.zero).mono fun e => Prod.ext e.1 e.2,
    fun _ hx => (h.at_pt hx).prodMk (k.at_pt hx)⟩

theorem map (L : E →L[ℝ] F) (h : CNice b p A f) : CNice b p A (fun x => L (f x)) :=
  ⟨h.zero.mono fun e => by rw [e, map_zero], fun _ hx => (h.at_pt hx).map L⟩

theorem clm_comp {L : Hy (E →L[ℝ] F)} (h : CNice b p A f) (hL : ‖L‖ ≲[b] B) :
    CNice b p (B * A) (fun x => L (f x)) :=
  ⟨h.zero.mono fun e => by rw [e, map_zero],
    fun _ hx => (h.at_pt hx).clm_comp hL⟩

theorem const_smul (h : CNice b p A f) (hr : r ≲[b] B) : CNice b p (B * A) (r • f) :=
  ⟨h.zero.mono fun e => by rw [Pi.smul_apply, e, smul_zero],
    fun _ hx => (h.at_pt hx).const_smul hr⟩

theorem bilinear (L : E →L[ℝ] F →L[ℝ] G) {g : Hy (V 4 → F)}
    (h : CNice b p A f) (k : CNice b p B g) :
    CNice b p (A * B) (fun x => L (f x) (g x)) :=
  ⟨k.zero.mono fun e => by rw [e, map_zero],
    fun _ hx => (h.at_pt hx).bilinear L (k.at_pt hx)⟩

theorem smul {f : Hy (V 4 → ℝ)} (h : CNice b p A f) (k : CNice b p B g) :
    CNice b p (A * B) (fun x => f x • g x) :=
  h.bilinear (.lsmul ℝ ℝ) k

section

variable {ι : Type} [Fintype ι] {W : ι → Type} [∀ i, NormedAddCommGroup (W i)]
  [∀ i, NormedSpace ℝ (W i)] {f : Hy (V 4 → ∀ i, W i)}

theorem apply (h : CNice b p A f) (i : ι) : CNice b p A (fun x => f x i) :=
  h.map (.proj (φ := W) i)

theorem pi (h : ∀ i, CNice b p A (fun x => f x i)) : CNice b p A f := by
  refine ⟨?_, fun _ hx => .pi fun i => (h i).at_pt hx⟩
  have hz : Ev (∀ i, f 0 i = 0) := Filter.eventually_all.mpr fun i => (h i).zero
  exact hz.mono fun h => funext h

end

protected theorem rpd (h : CNice b p A f) (hp : 1 ≲[b] p) (i : Fin 4) :
    CNice b p (A * p) (rpd i f) := by
  refine of_niceAt (.of_forall (rpd_at_zero ..)) fun x hx => ?_
  have nz := rad_ne hx
  have hd := (h.niceAt hx).pd (((hp.nz (.of_forall one_ne_zero)).and nz).mono
    fun h => div_ne_zero h.1 h.2) i
  exact ((niceAt_rad hx hp).smul hd).mono (by fgrow [nz])

protected theorem puncture (h : ∀ ⦃x : Hy (V 4)⦄, Ev (x ≠ 0) → NiceAt b (p/rad x) A f x) :
    CNice b p A (puncture f) :=
  of_niceAt (.of_forall (puncture_at_zero _))
    fun _ hx => (h hx).congr (hx.mono (puncture_ev f))

theorem const {v : Hy E} (h : ‖v‖ ≲[b] A) : CNice b p A (puncture (fun _ => v)) :=
  CNice.puncture fun _ _ => NiceAt.const h

theorem rescale (h : CNice b p A f) (hr : Ev (0 < r)) :
    CNice b p A (fun x => f (r • x)) := by
  refine of_niceAt (h.zero.mono fun e => by rw [smul_zero, e]) fun x hx => ?_
  have hx' : Ev (r • x ≠ 0) := (hr.and hx).mono fun h => smul_ne_zero h.1.ne' h.2
  rw [niceAt_rescale]
  refine (h.niceAt hx').jet.congr (hr.mono fun hr => ?_)
  beta_reduce
  rw [rad_smul, abs_of_pos hr, div_div, mul_comm r]

protected theorem recenter (h : CNice b p A f) (j : Hy ℤ) :
    CNice b p A (recenter j f) :=
  h.rescale (.of_forall (zpow_pos zero_lt_two _))

end CNice

/-! ## Localization -/

theorem Nice.wrap {f : Hy (V n → E)} (h : Nice b p A f) (hs : Ev (Short f)) :
    Nice b p A (wrapFun f) := by
  intro x
  have hu : Ev (∃ j, x + grid j = Cyl.wrap x) := .of_forall (exists_wrap_grid x)
  obtain ⟨j, hj⟩ := ev_exists.mp hu
  refine (h.comp_add_left (grid j) x).congr ?_
  refine (hs.and hj).mono fun ⟨hs, hj⟩ => ?_
  have hn : ‖x + grid j‖ < 3/4 := by
    rw [hj]
    exact (norm_wrap x).trans_lt (by norm_num)
  exact (hs.wrap_ev hn).trans (.of_forall fun y => congrArg _ (add_comm ..))

/-- To check `Nice` for `η • f` it suffices to control `f` on
the closed support of `η`. -/
theorem Nice.mask {η : Hy (E → ℝ)} {f : Hy (E → F)}
    (h : Nice b p A η)
    (hf : ∀ x : Hy E, Ev (x ∈ tsupport η) → NiceAt b p B f x) :
    Nice b p (A * B) (fun y => η y • f y) := by
  intro x
  by_cases hx : Ev (x ∈ tsupport η)
  · exact (h x).smul (hf x hx)
  refine NiceAt.zero.congr ((ev_not.mpr hx).mono fun hx => ?_)
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
  rw [hy]
  exact zero_smul ..

theorem nice_of_compactSupport {f : E → F} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hp : 1 ≲[b] p) :
    Nice b p 1 f := by
  refine Nice.mono_freq (p := 1) ?_ (.of_forall one_ne_zero) hp
  intro x
  by_cases hx : Ev (x ∈ tsupport f)
  · exact NiceAt.one_iff.mpr (AllJetAt.of_compact hc (fun _ _ => hf.contDiffAt) hx)
  exact NiceAt.zero.congr ((ev_not.mpr hx).mono notMem_tsupport_iff_eventuallyEq.mp)

theorem nice_mask {η : V n → ℝ} (h : Mask η) (hp : 1 ≲[b] p) : Nice b p 1 η :=
  nice_of_compactSupport h.smooth h.annular.compact hp

theorem Pay.same_of_near {a : ℝ} {x : Hy ℝ} (ha : 0 < a) (hx : Near (𝓝 a) x) :
    x ≐[b] 1 := by
  have l : Ev (a/2 < x) := hx (lt_mem_nhds <| half_lt_self ha)
  have u : Ev (x < a+1) := hx (gt_mem_nhds <| lt_add_one _)
  have pos : Ev (0 < x) := l.mono fun h => (half_pos ha).trans h
  fgrow [l, u, pos, ha]

theorem Pay.rad_of_compact {x : Hy (V n)} {s : Set (V n)}
    (hs : IsCompact s) (hz : 0 ∉ s) (hx : Ev (x ∈ s)) :
    rad x ≐[b] 1 := by
  obtain ⟨a, ha, hn⟩ := near_of_compact hs hx
  exact same_of_near (rad_pos_iff.mpr (fun e => hz (e ▸ ha))) (hn.map (continuous_rad.tendsto a))

theorem mask_rad {η : V n → ℝ} {x : Hy (V n)}
    (h : Mask η) (hx : Ev (x ∈ tsupport η)) : rad x ≐[b] 1 := by
  obtain ⟨K, hc, hz, hk⟩ := h.annular
  exact Pay.rad_of_compact hc hz (hx.mono fun he => closure_minimal hk hc.isClosed he)

theorem Pay.ne_of_rad {x : Hy (V n)} (h : 1 ≲[b] rad x) : Ev (x ≠ 0) :=
  (h.nz (.of_forall one_ne_zero)).mono rad_eq_zero.not.mp

theorem CNice.std_region (h : CNice b p A f) (hp : Ev (p ≠ 0))
    (hx : 1 ≲[b] rad x) : NiceAt b p A f x := by
  have ne := Pay.ne_of_rad hx
  exact (h.niceAt ne).mono_freq
    ((hp.and (rad_ne ne)).mono fun h => div_ne_zero h.1 h.2) (by fgrow [hx])

protected theorem CNice.look {η : V 4 → ℝ} (h : CNice b p A f)
    (hp : 1 ≲[b] p) (hη : Mask η) (j : Hy ℤ) : Nice b p A (look j η f) := by
  have hd := (nice_mask hη hp).mask (f := recenter j f) (B := A) fun x hx =>
    (h.recenter j).std_region (hp.nz (.of_forall one_ne_zero))
      (mask_rad (b := b) hη hx).2
  simp only [one_mul] at hd
  simp only [recenter_apply] at hd
  simp only [look_def]
  refine hd.wrap (.of_forall ?_)
  intro
  exact hη.short.of_vanish fun _ e => by rw [e, zero_smul]

protected theorem CNice.spot (h : CNice b p A f) (hp : 1 ≲[b] p)
    (j : Hy ℤ) : Nice b p A (spot j f) :=
  h.look hp mask_spotIn j

theorem CNice.of_spot (hp : 1 ≲[b] p) (z : Ev (f 0 = 0))
    (h : ∀ j : Hy ℤ, Nice b p A (spot j f)) : CNice b p A f := by
  refine of_niceAt z fun x hx => ?_
  obtain ⟨j, y, hy, hv⟩ := exists_good_spot hx b
  have hk := ((nice_mask mask_spotIn hp y).reciprocal hv).smul (h j y)
  simp only [one_mul] at hk
  have hn := hv.nz (.of_forall one_ne_zero)
  have hd : NiceAt b p A (fun a => f (dy j a)) y := by
    refine hk.congr ((hy.and hn).mono fun ⟨⟨_, hy⟩, hn⟩ => ?_)
    have small : ‖y‖ < 1/2 := (spotBand_region hy).2.trans (by norm_num)
    filter_upwards [(mask_spotIn.smooth.continuous.tendsto y) (isOpen_ne.mem_nhds hn),
      (continuous_norm.tendsto y) (gt_mem_nhds small)] with a ha ha'
    rw [spot, look_eq _ _ _ ha', inv_smul_smul₀ ha]
  have hh : NiceAt b (p/2^j) A f x :=
    (niceAt_rescale.mp hd).congr_point (hy.mono fun h => h.1)
  have yr : rad y ≐[b] 1 :=
    Pay.rad_of_compact isCompact_spotBand (fun h => h.1 rfl) (hy.mono And.right)
  have jp : Ev (0 < (2:ℝ)^j) := .of_forall (zpow_pos zero_lt_two _)
  have eq : Ev (rad x = 2^j * rad y) := by
    exact (hy.and jp).mono fun h => by rw [← h.1.1, dy, rad_smul, abs_of_pos h.2]
  exact hh.mono_freq (((hp.nz (.of_forall one_ne_zero)).and jp).mono
    fun h => div_ne_zero h.1 h.2.ne') (by fgrow [eq, jp, yr])

theorem cReg_iff [Freq] : CReg f ↔ Ev (f 0 = 0) ∧ ∀ j : Hy ℤ, TReg (spot j f) :=
  ⟨fun h => ⟨h.zero, fun j => ⟨.of_forall (tPer_spot _ _), fun x =>
    NiceAt.one_iff.mp (h.spot .rfl j x)⟩⟩,
    fun h => CNice.of_spot .rfl h.1 fun j => (h.2 j).mod.nice⟩

theorem CLow.reg [Freq] (h : CLow p f) : CReg f :=
  cReg_iff.mpr ⟨h.zero, fun j => (h.spot j).reg⟩

/-! ## Comparison with classical norms -/

protected theorem CNice.cnorm (h : CNice b 1 A f) (hx : Ev (x ≠ 0)) (k : ℕ) :
    cnorm k f x ≲[b] A :=
  (NiceAt.one_iff.mp (niceAt_unit.mpr (h.niceAt hx)) k).bound

theorem CNice.cdBall (h : CNice b 1 A f) (k : ℕ) :
    ∃ C : Hy ℝ, C ≲[b] A ∧ Ev (CdBall k f C) := by
  obtain ⟨C, hc, hp, hd⟩ := b.uniform (· ≠ 0) (cnorm k f) (fun _ => A)
    fun _ hx => h.cnorm hx k
  have hC := b.bound_one.mpr hc
  refine ⟨C * |A|, by fgrow [hC], ?_⟩
  filter_upwards [h.cd (.of_forall one_ne_zero) k, hp, hd] with _ hf hp hd
  exact ⟨hf, mul_nonneg hp.le (abs_nonneg _), fun hx => (le_abs_self _).trans (hd _ hx)⟩

theorem CNice.of_cdBall (h : ∀ k : ℕ, ∃ C : Hy ℝ, C ≲[b] A ∧ Ev (CdBall k f C)) :
    CNice b 1 A f := by
  obtain ⟨_, _, hz⟩ := h 0
  refine of_niceAt (hz.mono fun h => h.isCd.at_zero) fun x hx =>
    niceAt_unit.mp (NiceAt.one_iff.mpr fun k => ?_)
  obtain ⟨C, hc, hd⟩ := h k
  exact JetAt.of_bound hc ((hd.and hx).mono fun ⟨hd, hx⟩ => ⟨hd.isCd.unit hx, hd.bound hx⟩)

protected theorem CNice.cdGauge (h : CNice b 1 A f) (k : ℕ) :
    GBound b.Bound (cdGauge k) f A := by
  obtain ⟨_, hC, hd⟩ := h.cdBall k
  exact ⟨_, hd, hC⟩

theorem CNice.of_cdGauge (h : ∀ k : ℕ, GBound b.Bound (cdGauge k) f A) :
    CNice b 1 A f := by
  apply of_cdBall
  intro k
  obtain ⟨_, hd, hC⟩ := h k
  exact ⟨_, hC, hd⟩

end Stat
end

/-! ## Short movies and coordinate changes

A `Film` is the transition from one short piece of torus to physical
coordinates. This abstracts both spots and long chart movies. The
maps `phys` and `coords` should be globally diffeomorphic, but all
bounds can be tested just on closed cutoff support. Natural time
may differ from torus time.
-/

noncomputable section
open scoped Ultra.Grow

section
namespace Stat

open Cyl
open scoped ContDiff

open Ultra Micro
open scoped FastInstances FastInstances.Normed

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {n : ℕ} {p q r A B : Hy ℝ} {b b' : Budget} {α β γ : Prop}

set_option genSizeOf false
set_option genInjectivity false

@[expose] section

/-- Scaling factor on a coordinate, for conversion between
natural and compressed times. -/
def stretchCoeff (ν : ℝ) (i : Fin (n+1)) : ℝ :=
  if i = 0 then ν else 1

def stretch (ν : ℝ) : V (n+1) →L[ℝ] V (n+1) :=
  ContinuousLinearMap.pi fun i => stretchCoeff ν i • (.proj i)

theorem stretch_apply (ν : ℝ) (x : V (n+1)) (i : Fin (n+1)) :
    stretch ν x i = stretchCoeff ν i * x i := rfl

theorem stretch_tx (ν : ℝ) (x : V (n+1)) :
    stretch ν x = tx (ν * x 0) (sp x) := by
  funext i
  cases i using Fin.cases with
  | zero => rw [stretch_apply, stretchCoeff, ite_eq_left rfl, tx_zero]
  | succ i => rw [stretch_apply, stretchCoeff, ite_eq_right i.succ_ne_zero, one_mul, tx_succ, sp_apply]

@[simp] theorem stretch_one (x : V (n+1)) : stretch 1 x = x := by
  rw [stretch_tx, one_mul, tx_sp]

theorem stretch_stretch (ν μ : ℝ) (x : V (n+1)) :
    stretch ν (stretch μ x) = stretch (ν*μ) x := by
  rw [stretch_tx, stretch_tx, tx_zero, sp_tx, stretch_tx, mul_assoc]

theorem inv_stretch_stretch {ν : ℝ} (h : ν ≠ 0) (x : V (n+1)) :
    stretch ν⁻¹ (stretch ν x) = x := by
  rw [stretch_stretch, inv_mul_cancel₀ h, stretch_one]

theorem stretch_inv_stretch {ν : ℝ} (h : ν ≠ 0) (x : V (n+1)) :
    stretch ν (stretch ν⁻¹ x) = x := by
  rw [stretch_stretch, mul_inv_cancel₀ h, stretch_one]

theorem stretch_single (ν : ℝ) (i : Fin (n+1)) (a : ℝ) :
    stretch ν (Pi.single i a) = Pi.single i (stretchCoeff ν i * a) := by
  funext j
  rw [stretch_apply]
  by_cases h : j = i
  · rw [h, Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, mul_zero]

theorem Chart.stretch_eq (c : Chart) (x : V 4) : stretch c.D⁻¹ x = c.step x :=
  stretch_tx ..

theorem norm_stretch_le (ν : ℝ) : ‖stretch (n := n) ν‖ ≤ |ν| + 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  refine (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (|ν| + 1) * ‖x‖)).mpr fun i => ?_
  rw [stretch_apply, norm_mul]
  refine mul_le_mul ?_ (norm_le_pi_norm x i) (norm_nonneg _) (by positivity)
  rw [Real.norm_eq_abs, stretchCoeff]
  split
  · exact le_add_of_nonneg_right zero_le_one
  · rw [abs_one]
    exact le_add_of_nonneg_left (abs_nonneg _)

theorem stretch_bound (h : r ≲[b] 1) : ‖stretch (n := n) r‖ ≲[b] 1 :=
  .trans (.of_le (.of_forall <| norm_nonneg _) (.of_forall <| norm_stretch_le _))
    (by fgrow [h])

/-- A movie chart with time rate `rate`: natural time `s`
corresponds to compressed time `rate * s`. -/
structure Film where
  phys : V 4 → V 4
  coords : V 4 → V 4
  cut : V 4 → ℝ
  rate : ℝ

namespace Film

variable (d : Film)

/-- Physical map from natural coordinates to physical. -/
def toPhys : V 4 → V 4 := d.phys ∘ stretch d.rate

/-- Inverse map from physical to natural coordinates. -/
def toNat : V 4 → V 4 := stretch d.rate⁻¹ ∘ d.coords

def withCut (η : V 4 → ℝ) : Film := { d with cut := η }

section

variable {T : Type*} [AddCommMonoid T] [Module ℝ T]

/-- Physical cylinder → movie (with cutoff). -/
def pull : (V 4 → T) →ₗ[ℝ] (V 4 → T) where
  toFun f := wrapFun (fun y => d.cut y • f (d.phys y))
  map_add' _ _ := funext fun _ => smul_add ..
  map_smul' _ _ := funext fun _ => smul_comm ..

/-- Movie → physical cylinder (with cutoff). -/
def push : (V 4 → T) →ₗ[ℝ] (V 4 → T) where
  toFun f x := d.cut (d.coords x) • f (d.coords x)
  map_add' _ _ := funext fun _ => smul_add ..
  map_smul' _ _ := funext fun _ => smul_comm ..

theorem pull_def (f : V 4 → T) :
    d.pull f = wrapFun (fun y => d.cut y • f (d.phys y)) := rfl

theorem push_apply (f : V 4 → T) (x : V 4) :
    d.push f x = d.cut (d.coords x) • f (d.coords x) := rfl

attribute [irreducible] pull push

end

/-- Transition respects time slices. -/
def Level : Prop :=
  (∀ y z : V 4, y 0 = z 0 → d.phys y 0 = d.phys z 0) ∧
  (∀ x z : V 4, x 0 = z 0 → d.coords x 0 = d.coords z 0)

def Covers (indices : Finset ℤ) : Prop :=
  ∀ y ∈ tsupport d.cut, ∀ j : ℤ, dy (-j) (d.phys y) ∈ spotBand → j ∈ indices

end Film

variable [Freq]

/-- Good cutoff and calendar data. -/
structure Screen (ν : Hy ℝ) (η : Hy (V 4 → ℝ)) : Prop where
  pos : Ev (0 < ν)
  le : Ev (ν ≤ 1)
  rate : ν ≐ₛ 1
  short : Ev (Short η)
  jet (z : Hy (V 4)) : AllJetAt sharp 1 (η ∘ stretch ν) z

/-- A good coordinate change: in natural variables, at physical
length scale radius, maps both ways have controlled jets. -/
structure Film.Good (d : Hy Film) : Prop where
  screen : Screen d.rate d.cut
  left : Ev (Function.LeftInverse d.coords d.phys)
  right : Ev (Function.RightInverse d.coords d.phys)
  cd_phys (k : ℕ) : Ev (ContDiff ℝ k d.phys)
  cd_coords (k : ℕ) : Ev (ContDiff ℝ k d.coords)
  away : Ev (∀ y ∈ tsupport d.cut, d.phys y ≠ 0)
  phys ⦃z : Hy (V 4)⦄ : Ev (stretch d.rate z ∈ tsupport d.cut) →
    AllJetAt sharp (rad (d.toPhys z)) d.toPhys z
  coords ⦃x : Hy (V 4)⦄ : Ev (d.coords x ∈ tsupport d.cut) →
    NiceAt sharp (1/rad x) 1 (fun u => d.toNat u - d.toNat x) x
  window : ∃ s : Hy (Finset ℤ), ↑s.card ≲ₛ 1 ∧ Ev (d.Covers s)

end

/-! ### Films for dilations, charts and tilted dilations -/

@[expose] section

def Chart.film (c : Chart) (j : ℤ) (a b : ℝ) : Film :=
  ⟨c.phys j, c.coords j, c.cut a b, c.D⁻¹⟩

namespace Film

def shell (j : ℤ) (η : V 4 → ℝ) : Film :=
  ⟨dy j, dy (-j), η, 1⟩

/-- Movie after rescaling and a tilt given by a time shear. -/
def tilt (w : ℝ) (ϕ : V 3 → ℝ) (η : V 4 → ℝ) : Film where
  phys y := w • tx (y 0 + ϕ (sp y)) (sp y)
  coords x :=
    let y := w⁻¹ • x
    tx (y 0 - ϕ (sp y)) (sp y)
  cut := η
  rate := 1

variable {T : Type*} [AddCommMonoid T] [Module ℝ T]

theorem shell_pull (j : ℤ) (η : V 4 → ℝ) :
    (shell j η).pull (T := T) = look j η := by
  unfold shell pull look
  rfl

theorem shell_push (j : ℤ) (η : V 4 → ℝ) :
    (shell j η).push (T := T) = patch j η := by
  unfold shell push patch
  rfl

end Film

namespace Chart

variable {T : Type*} [AddCommMonoid T] [Module ℝ T]

theorem film_pull (c : Chart) (j : ℤ) (a b : ℝ) :
    (c.film j a b).pull (T := T) = c.pull j a b := by
  unfold Film.pull pull film
  rfl

theorem film_push (c : Chart) (j : ℤ) (a b : ℝ) :
    (c.film j a b).push (T := T) = c.push j a b := by
  unfold Film.push push film
  rfl

end Chart

end

/-! ### Compressed bounds -/

open Filter Topology

theorem jet_of_stretch {f : Hy (V (n+1) → E)} {x : Hy (V (n+1))}
    (h : AllJetAt b A (f ∘ stretch r) (stretch r⁻¹ x)) (hr : r ≐[b] 1) :
    AllJetAt b A f x := by
  have hz := hr.2.nz (.of_forall one_ne_zero)
  have h₀ : AllJetAt b 1
      (fun y => stretch r⁻¹ y - stretch r⁻¹ x) x := by
    let g : Hy (V (n+1) → V (n+1)) := stretch r⁻¹
    have hu : AllJetAt b 1 g 0 := by
      apply AllJetAt.of_clm (L := stretch r⁻¹) (stretch_bound (by fgrow [hr]))
      simp only [map_zero, norm_zero]
      exact .zero
    refine ((hu.congr_point (.of_forall (neg_add_cancel x).symm)).comp_add_left (-x)).congr ?_
    apply Ev.of_forall
    intro
    exact .of_forall fun y => by
      beta_reduce
      rw [add_comm (-x), ← sub_eq_add_neg, ← map_sub]
  refine (h.comp_centered (f := stretch r⁻¹) h₀).congr ?_
  refine hz.mono fun h => .of_forall fun y => ?_
  simp only [Function.comp, stretch_inv_stretch h]

variable [Freq] {d : Hy Film} {x y z : Hy (V 4)}

theorem Screen.nz {η : Hy (V 4 → ℝ)} (h : Screen r η) : Ev (r ≠ 0) :=
  h.pos.mono ne_of_gt

namespace Film.Good

theorem coord_ne (h : Good d) (hx : Ev (d.coords x ∈ tsupport d.cut)) : Ev (x ≠ 0) :=
  ((hx.and h.away).and h.right).mono fun ⟨⟨hx, ha⟩, hr⟩ => hr x ▸ ha _ hx

theorem phys_ne (h : Good d) (hy : Ev (y ∈ tsupport d.cut)) :
    Ev (d.phys y ≠ 0) :=
  (hy.and h.away).mono fun ⟨hy, ha⟩ => ha _ hy

theorem stretch_toNat (h : Good d) :
    Ev (∀ x, stretch d.rate (d.toNat x) = d.coords x) :=
  h.screen.nz.mono fun hn _ => stretch_inv_stretch hn _

theorem left_nat (h : Good d) : Ev (Function.LeftInverse d.toNat d.toPhys) := by
  filter_upwards [h.left, h.screen.nz] with _ hl hz z
  rw [toNat, toPhys, Function.comp_apply, Function.comp_apply, hl, inv_stretch_stretch hz]

theorem right_nat (h : Good d) : Ev (Function.RightInverse d.toNat d.toPhys) := by
  filter_upwards [h.right, h.stretch_toNat] with _ hr he x
  rw [toPhys, Function.comp_apply, he]
  exact hr x

theorem withCut (h : Good d) {η : Hy (V 4 → ℝ)} (hc : Screen d.rate η)
    (he : Ev (tsupport η ⊆ tsupport d.cut)) :
    Good (d.withCut η) where
  screen := hc
  left := h.left
  right := h.right
  cd_phys := h.cd_phys
  cd_coords := h.cd_coords
  away := (he.and h.away).mono fun ⟨he, ha⟩ _ hy => ha _ (he hy)
  phys _ hz := h.phys ((he.and hz).mono fun ⟨he, hz⟩ => he hz)
  coords _ hx := h.coords ((he.and hx).mono fun ⟨he, hx⟩ => he hx)
  window := by
    obtain ⟨s, hs, hw⟩ := h.window
    exact ⟨s, hs, (he.and hw).mono fun ⟨he, hw⟩ _ hy => hw _ (he hy)⟩

theorem push_zero (h : Good d) (f : Hy (V 4 → E)) : Ev (d.push f 0 = 0) := by
  have hx : Ev (d.coords 0 ∉ tsupport d.cut) := by
    rw [ev_not]
    exact fun g => (ev_not.mp (h.coord_ne g)) (.of_forall rfl)
  refine hx.mono fun hx => ?_
  rw [push_apply, image_eq_zero_of_notMem_tsupport hx, zero_smul]

end Film.Good

variable [Later]

theorem Screen.nice {η : Hy (V 4 → ℝ)} (h : Screen r η) :
    Nice subpow 1 1 η :=
  fun _ => NiceAt.one_iff.mpr (jet_of_stretch ((h.jet _).mono_budget sharp_le) h.rate)

namespace Film.Good

theorem phys_soft (h : Good d) (hy : Ev (y ∈ tsupport d.cut)) :
    AllJetAt subpow (rad (d.phys y)) d.phys y := by
  let z : Hy (V 4) := stretch d.rate⁻¹ y
  have e : Ev (stretch d.rate z = y) :=
    h.screen.nz.mono fun he => stretch_inv_stretch he _
  have hz := h.phys ((e.and hy).mono fun ⟨e, hy⟩ => e.symm ▸ hy)
  have er : Ev (rad (d.toPhys z) = rad (d.phys y)) :=
    e.mono (congrArg (rad ∘ d.phys))
  exact jet_of_stretch ((hz.mono_budget sharp_le).mono (by fgrow [er])) h.screen.rate

theorem coords_soft (h : Good d) (hx : Ev (d.coords x ∈ tsupport d.cut)) :
    NiceAt subpow (1/rad x) 1 d.coords x := by
  have hv : ‖d.coords x‖ ≲ₛ 1 := by
    have e : Ev (‖d.coords x‖ ≤ 1/4) := (hx.and h.screen.short).mono
      fun ⟨hx, hs⟩ => mem_closedBall_zero_iff.mp (hs.tsupp hx)
    have nn : Ev (0 ≤ ‖d.coords x‖) := .of_forall (norm_nonneg _)
    fgrow [e, nn]
  have hc := ((h.coords hx).mono_budget sharp_le).clm_comp (stretch_bound h.screen.rate.1)
  simp only [mul_one] at hc
  refine (hc.add (.const hv)).congr ?_
  refine h.stretch_toNat.mono fun e => .of_forall fun y => ?_
  simp only [map_sub, e, sub_add_cancel]

theorem pre_phys (h : Good d) {f : Hy (V 4 → E)} (hb : subpow ≤ b)
    (hp : 1 ≲[b] p) (hy : Ev (y ∈ tsupport d.cut))
    (hf : NiceAt b (p/rad (d.phys y)) A f (d.phys y)) :
    NiceAt b p A (f ∘ d.phys) y := by
  have hn := (NiceAt.one_iff.mpr ((h.phys_soft hy).mono_budget hb)).center
  have hu := hf.change (rad_ne (h.phys_ne hy)) (s := 1) (.of_forall one_ne_zero) hp
    (by simpa only [div_one] using hn)
  simpa only [div_one] using hu

theorem pre_coords (h : Good d) {f : Hy (V 4 → E)} (hb : subpow ≤ b)
    (hp : 1 ≲[b] p) (hx : Ev (d.coords x ∈ tsupport d.cut))
    (hf : NiceAt b p A f (d.coords x)) :
    NiceAt b (p/rad x) A (f ∘ d.coords) x := by
  have hn : NiceAt b (p/1) A f (d.coords x) := by simpa only [div_one]
  exact hn.change (.of_forall one_ne_zero) (rad_ne (h.coord_ne hx)) hp
    (((h.coords_soft hx).mono_budget hb).center)

theorem cut_nice (h : Good d) (hb : subpow ≤ b) (hp : 1 ≲[b] p) :
    Nice b p 1 d.cut :=
  (h.screen.nice.mono_budget hb).mono_freq (.of_forall one_ne_zero) hp

theorem pull_nice (h : Good d) {f : Hy (V 4 → E)} (hb : subpow ≤ b)
    (hp : 1 ≲[b] p) (hf : CNice b p A f) : Nice b p A (d.pull f) := by
  have hn := (h.cut_nice hb hp).mask (f := f ∘ d.phys) (B := A) fun y hy =>
    h.pre_phys hb hp hy (hf.niceAt (h.phys_ne hy))
  simp only [one_mul] at hn
  simp only [pull_def]
  exact hn.wrap (h.screen.short.mono fun hs => hs.of_vanish fun _ e => by rw [e, zero_smul])

theorem push_nice (h : Good d) {f : Hy (V 4 → E)} (hb : subpow ≤ b)
    (hp : 1 ≲[b] p) (hf : Nice b p A f) : CNice b p A (d.push f) := by
  refine CNice.of_niceAt (h.push_zero f) fun x _ => ?_
  by_cases hx : Ev (d.coords x ∈ tsupport d.cut)
  · have hn := (h.cut_nice hb hp).smul hf
    simp only [one_mul] at hn
    refine (h.pre_coords hb hp hx (hn _)).congr (.of_forall ?_)
    exact .of_forall (push_apply d f)
  · refine NiceAt.zero.congr ?_
    filter_upwards [ev_not.mpr hx, h.cd_coords 0] with _ hx hc
    filter_upwards [(hc.continuous.tendsto x).eventually
      (notMem_tsupport_iff_eventuallyEq.mp hx)] with y hy
    rw [push_apply, hy]
    exact zero_smul ..

end Film.Good

end Stat
end

/-! ### Nested cutoffs -/

section
namespace Stat

open Filter Topology

variable {X : Type*} [TopologicalSpace X]

/-- The outer cutoff `g` equals one on a neighborhood of the
closed support of the inner cutoff `f`. -/
@[expose] def Nest (f g : X → ℝ) : Prop :=
  ∀ x ∈ tsupport f, g =ᶠ[𝓝 x] fun _ => 1

namespace Nest

variable {f g h : X → ℝ}

theorem eq_one (hfg : Nest f g) {x : X} (hx : x ∈ tsupport f) : g x = 1 :=
  (hfg x hx).self_of_nhds

theorem subset (hfg : Nest f g) : tsupport f ⊆ tsupport g := fun _ hx =>
  subset_tsupport _ (show g _ ≠ 0 from (hfg.eq_one hx).symm ▸ one_ne_zero)

theorem mono (hgh : Nest g h) (hfg : tsupport f ⊆ tsupport g) : Nest f h :=
  fun x hx => hgh x (hfg hx)

theorem trans (hfg : Nest f g) (hgh : Nest g h) : Nest f h :=
  hgh.mono hfg.subset

theorem mul (hfg : Nest f g) (x : X) : f x * g x = f x := by
  by_cases hx : f x = 0
  · rw [hx, zero_mul]
  · rw [hfg.eq_one (subset_tsupport _ hx), mul_one]

end Nest
end Stat
end

/-! ### Interpolation for negligible perturbations -/

section
namespace Ultra

open Filter Set Metric

variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {b : Budget} {x y : Hy X} {f : Hy (X → E)}

/-- Budget Taylor estimate on the infinitesimal halo. -/
theorem taylor_of_halo
    (hf : ∀ z : Hy X, ‖z - x‖ ≺[b] 1 → JetAt b 2 1 f z)
    (hy : ‖y - x‖ ≺[b] 1) :
    ‖f y - f x - fderiv ℝ f x (y - x)‖ ≲[b] ‖y - x‖ ^ 2 := by
  obtain ⟨C, hC, hp, h⟩ := jetAt_uniform b (· ∈ closedBall x ‖y - x‖)
    (fun _ => 2) (fun _ => 1) (fun _ => f) (fun z => z)
    fun z hz => hf z (by
      have he : Ev (‖z - x‖ ≤ ‖y - x‖) := by
        simpa only [mem_closedBall, dist_eq_norm] using hz
      ugrow [he, hy])
  simp only [abs_one, mul_one] at h
  have he : Ev (‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ C * ‖y - x‖ * ‖y - x‖) := by
    filter_upwards [h, hp] with _ hi hc
    have hx := mem_closedBall_self (x := x) (norm_nonneg (y - x))
    refine (convex_closedBall ..).norm_image_sub_le_of_norm_fderiv_le'
      (fun z hz => (hi z hz).1.differentiableAt (by simp)) ?_ hx
      (mem_closedBall.mpr (dist_eq_norm ..).le)
    intro z hz
    refine (convex_closedBall .. |>.norm_image_sub_le_of_norm_fderiv_le (C := C) (𝕜 := ℝ)
      ?_ ?_ hx hz).trans (mul_le_mul_of_nonneg_left ?_ hc.le)
    · exact fun w hw => ((hi w hw).1.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
    · exact fun w hw => (fderiv_le_jnorm le_rfl).trans (jnorm_fderiv_le.trans (hi w hw).2)
    · simpa only [mem_closedBall, dist_eq_norm] using hz
  ugrow [he, hC]

private theorem fderiv_small_halo {a : Hy ℝ}
    (ha : a ≺[b] 1) (hp : Ev (0 < a))
    (hf : ∀ z : Hy X, ‖z - x‖ ≺[b] 1 → JetAt b 2 1 f z)
    (hv : ∀ z : Hy X, ‖z - x‖ ≺[b] 1 → ‖f z‖ ≲[b] a ^ 2) :
    ‖fderiv ℝ f x‖ ≲[b] a := by
  apply b.uniform (fun v : X => ‖v‖ = 1) (fun v => ‖fderiv ℝ f x v‖) (fun _ => a) ?_
    |>.elim
  · rintro C ⟨hC, hp, h⟩
    exact ⟨C, hC, hp, by
      filter_upwards [hp, h] with i hc hi
      simp only [abs_norm] at *
      exact ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) hi⟩
  intro v h
  let y : Hy X := x + a • v
  have e : Ev (y - x = a • v) := .of_forall (add_sub_cancel_left ..)
  have er : Ev (‖y - x‖ = a) := by
    filter_upwards [e, h, hp] with i he hv hi
    rw [he, norm_smul, hv, mul_one, Real.norm_of_nonneg hi.le]
  have h' : ‖y - x‖ ≺[b] 1 := by ugrow [er, ha]
  have he : Ev (‖x - x‖ = 0) := .of_forall (by simp)
  have hx := hv x (by ugrow [he])
  have hy := hv y h'
  have ht := taylor_of_halo hf h'
  have e' : Ev (a • fderiv ℝ f x v = (f y - f x) - (f y - f x - fderiv ℝ f x (y - x))) :=
    e.mono fun he => by rw [sub_sub_cancel, he, map_smul]
  have hi : Ev (a * ‖fderiv ℝ f x v‖ ≤
      (‖f y‖ + ‖f x‖) + ‖f y - f x - fderiv ℝ f x (y - x)‖) := by
    filter_upwards [hp, e'] with i hi hi'
    rw [← norm_smul_of_nonneg hi.le, hi']
    exact (norm_sub_le ..).trans (add_le_add_left (norm_sub_le ..) _)
  ugrow [hp, hi, hx, hy, ht, er]

omit [NormedSpace ℝ X] in
private theorem drift_halo {z : Hy X} (hz : ‖z - y‖ ≺[b] 1) (hy : ‖y - x‖ ≺[b] 1) :
    ‖z - x‖ ≺[b] 1 := by
  have h : Ev (‖z - x‖ ≤ ‖z - y‖ + ‖y - x‖) :=
    by simp only [← dist_eq_norm]; exact .of_forall (dist_triangle ..)
  ugrow [hz, hy, h]

/-- Uniformly negligible size on the infinitesimal halo implies
negligible derivatives. -/
theorem iter_small_halo {a : Hy ℝ}
    (ha : a ≺[b] 1) (hp : Ev (0 < a))
    (hf : ∀ z : Hy X, ‖z - x‖ ≺[b] 1 → AllJetAt b 1 f z)
    (hv : ∀ z : Hy X, ‖z - x‖ ≺[b] 1 → ‖f z‖ ≲[b] a)
    (k : ℕ) :
    ‖iteratedFDeriv ℝ k f x‖ ≺[b] 1 := by
  induction k generalizing E a with
  | zero =>
    have he : Ev (‖x - x‖ = 0) := .of_forall (by simp)
    have hx := hv x (by ugrow [he])
    simp only [norm_iteratedFDeriv_zero]
    ugrow [hx, ha]
  | succ k ih =>
    have hr : Real.sqrt a ≺[b] 1 := by ugrow [ha]
    have hpr := hp.mono Real.sqrt_pos.2
    simp only [← norm_iteratedFDeriv_fderiv]
    refine ih hr hpr (fun z hz => (hf z hz).fderiv) (fun y hy => ?_)
    refine fderiv_small_halo hr hpr (fun z hz => hf z (drift_halo hz hy) 2) ?_
    intro z hz
    ugrow [hp, hv z (drift_halo hz hy)]

end Ultra
end

namespace Stat

open Ultra Cyl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {b : Budget} {f g : Hy (V 4 → E)} {x : Hy (V 4)}

theorem Pay.rad_same {n : ℕ} (x : Hy (V n)) : rad x ≐[b] ‖x‖ := by
  have lo : Ev (‖x‖ ≤ rad x) := .of_forall (norm_le_rad _)
  have hi : Ev (rad x ≤ Real.sqrt n * ‖x‖) := .of_forall (rad_le _)
  ugrow [lo, hi]

theorem Pay.rad_same_of_near {n : ℕ} {x y : Hy (V n)} (h : ‖y - x‖ ≺[b] rad x) :
    rad y ≐[b] rad x := by
  have lo : Ev (‖x‖ ≤ ‖y‖ + ‖y - x‖) := by
    refine .of_forall ?_
    intro i
    rw [norm_sub_rev, add_comm]
    exact norm_le_norm_sub_add ..
  have hi : Ev (‖y‖ ≤ ‖y - x‖ + ‖x‖) := .of_forall (norm_le_norm_sub_add _ _)
  ugrow [Pay.rad_same (b := b) x, Pay.rad_same (b := b) y, lo, hi, h]

theorem CNice.cnorm_small (hf : CNice b 1 1 f)
    (hv : ∀ z : Hy (V 4), ‖f z‖ ≺[b] 1)
    (hx : Ev (x ≠ 0)) (k : ℕ) : cnorm k f x ≺[b] 1 := by
  let u : Hy (V 4 → E) := fun z => f (rad x • z)
  change jnorm k u (dir x) ≺[b] 1
  induction k with
  | zero =>
    simp only [jnorm_zero]
    exact hv _
  | succ k ih =>
    simp only [jnorm_succ]
    have hu : CNice b 1 1 u := hf.rescale (hx.mono rad_pos_iff.mpr)
    obtain ⟨a, ha, hp, hd⟩ := b.uniform_little (fun _ => True)
      (fun z => ‖u z‖) (fun _ => 1) (fun _ _ => (hv _).little)
    have ht : ‖iteratedFDeriv ℝ (k+1) u (dir x)‖ ≺[b] 1 := by
      refine iter_small_halo ha hp (fun z hz => NiceAt.one_iff.mp
        (hu.std_region (.of_forall one_ne_zero) ?_)) (fun z _ => ?_) _
      · have hr := hx.mono rad_dir
        have he : rad z ≐[b] rad (dir x) := Pay.rad_same_of_near (by ugrow [hr, hz])
        ugrow [hr, he]
      · simp only [abs_norm, abs_one, mul_one] at hd
        exact .of_le (.of_forall (norm_nonneg _)) (hd.mono fun h => h _ trivial)
    have he : Ev (max (jnorm k u (dir x)) ‖iteratedFDeriv ℝ (k+1) u (dir x)‖ =
          jnorm k u (dir x) ∨
        max (jnorm k u (dir x)) ‖iteratedFDeriv ℝ (k+1) u (dir x)‖ =
          ‖iteratedFDeriv ℝ (k+1) u (dir x)‖) := .of_forall (max_choice ..)
    rcases ev_or.mp he with h | h <;> ugrow [h, ht, ih]

theorem CNice.cdGauge_small (hf : CNice b 1 1 f)
    (hv : ∀ z : Hy (V 4), ‖f z‖ ≺[b] 1) (k : ℕ) :
    GBound b.StrictBound (cdGauge k) f 1 := by
  obtain ⟨a, ha, hp, hd⟩ := b.uniform_little (· ≠ 0)
    (cnorm k f) (fun _ => 1) (fun _ hx => (hf.cnorm_small hv hx k).little)
  simp only [abs_one, mul_one] at hd
  refine ⟨a, ?_, ha⟩
  filter_upwards [hd, hp, hf.cd (.of_forall one_ne_zero) k] with _ hd hp hc
  exact ⟨hc, hp.le, fun hx => (le_abs_self _).trans (hd _ hx)⟩

variable [Freq]

theorem Fuzz.cnorm_sub (h : f ≋ g) (hf : CReg f) (hg : CReg g)
    (hx : Ev (x ≠ 0)) (k : ℕ) : Tiny (cnorm k (f - g) x) :=
  (hf.sub hg).cnorm_small (Fuzz.sub_zero_iff.mpr h).norm hx k

/-- Negligible perturbations cost arbitrarily small power
amplitudes (even for sharp estimates). -/
theorem CReg.cnice_of_tiny (hf : CReg f) (h : f ≋ 0)
    {A : Hy ℝ} (hA : Tame A) : CNice b 1 A f := by
  apply CNice.of_cdGauge
  intro k
  obtain ⟨a, hd, ha⟩ := hf.cdGauge_small h.norm k
  exact ⟨a, hd, b.of_bound ((Tiny.rel ha hA).strict.bound)⟩

theorem Fuzz.rpd (h : f ≋ g) (hf : CReg f) (hg : CReg g) (i : Fin 4) :
    rpd i f ≋ rpd i g := by
  intro x
  by_cases hx : Ev (x ≠ 0)
  · have hc (f : Hy (V 4 → E)) (hf : CReg f) : Ev (IsCd 1 f) :=
      hf.cd (.of_forall one_ne_zero) 1
    have ht : Ev (dist (Cyl.rpd i f x) (Cyl.rpd i g x) ≤ cnorm 1 (f - g) x) := by
      filter_upwards [hc f hf, hc g hg, hx] with _ hf hg hx
      have hu := cnorm_rpd i (k := 0) (hf.sub hg) hx
      rwa [cnorm_zero, rpd_sub i hf hg, Pi.sub_apply, ← dist_eq_norm, jnorm_zero,
        rad_dir hx, norm_one, pow_zero, one_mul, one_mul] at hu
    unfold Tiny
    have h₀ := h.cnorm_sub hf hg hx 1
    have hp : Ev (0 ≤ dist (Cyl.rpd i f x) (Cyl.rpd i g x)) := .of_forall dist_nonneg
    fgrow [ht, h₀, hp]
  · have he : Ev (dist (Cyl.rpd i f x) (Cyl.rpd i g x) = 0) := by
      filter_upwards [ev_not.mpr hx] with _ hx
      simp [not_not.mp hx, Cyl.rpd]
    unfold Tiny
    fgrow [he]

end Stat

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
