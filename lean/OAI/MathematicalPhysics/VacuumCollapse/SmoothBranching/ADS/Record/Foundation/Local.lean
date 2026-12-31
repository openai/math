module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Faint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Foundation.Response
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize

/-!
# Local response by replacements

In fine mode (low regularity targets), a high finite background
regularity budget suffices globally. In smooth-output mode
we only have high *finite* regularity on part of the bottom slice.
Use masks whose exterior sees smooth background even on its closure.
Off these masks we can operate in the smooth category, including to
make and test short pulses: replace the background with a globally
smooth one, preserving it off mask. Triangularity brings the results
back exactly in such regions.

The masks are closed under intersection. So a pulse made with one
replacement can be tested elsewhere too: use a replacement good
at the emission aperture and test point simultaneously.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Foundation

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Topology
open CEFE Sweep Constraint
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

local notation "M" => Mat 3 3

open PDE

lemma FiresLinear.of_le {v u t} {m n : ℕ} (h : FiresLinear m v u t) (le : n ≤ m) :
    FiresLinear n v u t where
  cd i := (h.cd i).of_le (by exact_mod_cast le)
  killed := h.killed.of_le (by exact_mod_cast le)
  hit := h.hit.of_le (by exact_mod_cast le)

namespace Bench
open SmoothBranching.Extensions
open scoped PayGrade

variable {D : Set (V 3)} {𝒟 : Set (Set (V 3))} {base : Pair}
  {soft : Bool} {m : ℕ} {B : Bench D 𝒟 base} {U : Set (Key D)}

/-- In smooth-output mode, mask allowing smooth replacement, preserving background off mask. -/
structure Soft (B : Bench D 𝒟 base) (soft : Bool) (J : Set (V 3)) : Prop where
  mem : J ∈ 𝒟
  outside : soft → ∀ x ∈ closure Jᶜ, SmoothNear base x

structure Setup (B : Bench D 𝒟 base) (U : Set (Key D)) : Prop where
  primed : Primed base
  cd : ContDiff ℝ 14 base
  inter : ∀ ⦃J K⦄, J ∈ 𝒟 → K ∈ 𝒟 → J ∩ K ∈ 𝒟
  work : ∀ᶠ w in near base, B.Works U w

variable {J K : Set (V 3)}

lemma Setup.main (h : B.Setup U) : B.Works U base :=
  pure_le_near h.primed h.work

lemma Soft.closed (hJ : B.Soft soft J) : IsClosed J := B.cones.closed hJ.mem

lemma Setup.soft_inter (h : B.Setup U) (hJ : B.Soft soft J) (hK : B.Soft soft K) :
    B.Soft soft (J ∩ K) where
  mem := h.inter hJ.mem hK.mem
  outside := by
    rw [compl_inter, closure_union]
    rintro s x (hx|hx)
    · exact hJ.outside s x hx
    · exact hK.outside s x hx

def clear (B : Bench D 𝒟 base) (soft : Bool) : Set (V 3) :=
  {x | ∃ J, B.Soft soft J ∧ x ∉ J}

lemma open_clear (B : Bench D 𝒟 base) (soft : Bool) : IsOpen (B.clear soft) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro x ⟨J,hJ,hx⟩
  filter_upwards [hJ.closed.isOpen_compl.mem_nhds hx] with y hy using ⟨J,hJ,hy⟩

lemma per_cd (hp : IsPeriodic base) :
    IsPeriodicSet {x | ContDiffAt ℝ ∞ base x} := by
  have back {x n} (h : ContDiffAt ℝ ∞ base (x + latt n)) : ContDiffAt ℝ ∞ base x := by
    have ht := h.comp x (contDiffAt_id.add contDiffAt_const)
    exact ht.congr_of_eventuallyEq (.of_forall fun _ => (hp _ n).symm)
  intro x n
  refine ⟨back, fun hx => back (n := -n) ?_⟩
  rw [latt_neg, add_neg_cancel_right]
  exact hx

lemma Setup.replace (h : B.Setup U) (s : soft) (hJ : B.Soft soft J) :
    ∃ w, B.Works U w ∧ ContDiff ℝ ∞ w ∧ EqOn w base Jᶜ := by
  let S := interior {x | ContDiffAt ℝ ∞ base x}
  have hp := h.primed.per
  have hs : IsPeriodicSet S := (per_cd hp).interior
  have hj : IsPeriodicSet J := B.cones.periodic hJ.mem
  obtain ⟨χ,hχp,hχc,-,h1,h0⟩ := exists_contDiff_cutoff _ _
    hj.compl.closure isClosed_closure hs.compl isOpen_interior.isClosed_compl
    (disjoint_left.mpr fun x hx hn =>
      hn (mem_interior_iff_mem_nhds.mpr (hJ.outside s x hx)))
  let w (i : ℕ) : Pair := fun x =>
    truncate i base x + χ x • (base x - truncate i base x)
  have hc (i) : ContDiff ℝ ∞ (w i) := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    have ct := (contDiff_truncate i base).contDiffAt (x := x)
    by_cases hx : x ∈ S
    · have cb : ContDiffAt ℝ ∞ base x := interior_subset hx
      exact ct.add (hχc.contDiffAt.smul (cb.sub ct))
    · apply ct.congr_of_eventuallyEq
      filter_upwards [h0.filter_mono (nhds_le_nhdsSet hx)] with y hy
      unfold w; rw [hy, zero_smul, add_zero]
  have ha (i) : Admissible (w i) := by
    constructor
    · intro x n
      unfold w; rw [isPeriodic_truncate, hχp, hp]
    · intro x
      let tr := trunc_symm h.primed.cd.continuous h.primed.ok.1 i
      exact (tr.add ((h.primed.ok.1.sub tr).smul (χ x))) x
  have hw : TendsCOn 12 atTop w base univ := by
    intro x hx
    have ht := hp.tendsCOn_truncate (k := 12) h.cd x hx
    have hc' := hχc.of_le (nat_le_inf 12)
    have hz := ht.add (hc'.contDiffAt.tendsCAt.smul (ht.contDiffAt.tendsCAt.sub ht))
    simp only [sub_self, smul_zero, add_zero] at hz
    exact hz
  have ht : Tendsto w atTop (near base) :=
    tendsto_inf.mpr ⟨hw.tendsto_cSmooth, tendsto_principal.mpr <|
      (eventually_ok hw h.primed.ok (.of_forall ha)).mono fun i hi =>
        ⟨hi, (ha i).per, (hc i).of_le (by decide)⟩⟩
  obtain ⟨i,hi⟩ := (ht.eventually h.work).exists
  refine ⟨w i, hi, hc i, fun x hx => ?_⟩
  unfold w; rw [h1.self_of_nhdsSet x (subset_closure hx), one_smul, add_sub_cancel]

variable {u : Key D} {x : V 3} {w w' : Pair}
  {ι : Type} {l : Filter ι}

lemma Works.mem (h : B.Works U w) (hu : u ∈ U) {f : ι → Key D} (hf : Tendsto f l (𝓝 u)) :
    ∀ᶠ i in l, f i ∈ U :=
  hf.eventually (eventually_mem_set.mpr (h.openU.mem_nhds hu))

lemma Works.mask (h : B.Works U w) (h' : B.Works U w')
    (hu : u ∈ U) {u'} (hu' : u' ∈ U)
    (hJ : J ∈ 𝒟) (hx : x ∉ J)
    (hw : EqOn w w' Jᶜ) (he : EqOn u.val u'.val Jᶜ) :
    B.z w u =ᶠ[𝓝 x] B.z w' u' :=
  ((h.good _ hu).tri (h'.good _ hu').toIn hJ hw he).eventuallyEq_of_mem
    ((B.cones.closed hJ).isOpen_compl.mem_nhds hx)

lemma lift_eq {u'} (h : B.z w u =ᶠ[𝓝 x] B.z w' u') :
    B.lift w u x = B.lift w' u' x :=
  congrArg state (slots_congr h)

lemma Setup.switch (h : B.Setup U) (hJ : B.Soft soft J)
    (cap : ¬soft → ContDiff ℝ m base) :
    ∃ w, B.Works U w ∧ ContDiff ℝ m w ∧
      ∀ u ∈ U, ∀ x ∉ J, B.z w u =ᶠ[𝓝 x] B.z base u := by
  by_cases s : soft
  · obtain ⟨w, hw, hs, he⟩ := h.replace s hJ
    exact ⟨w, hw, hs.of_le (nat_le_inf m), fun _ hu _ hx =>
      hw.mask h.main hu hu hJ.mem hx he (fun _ _ => rfl)⟩
  · exact ⟨base, h.main, cap s, fun _ _ _ _ => .rfl⟩

lemma rises_of {f : ι → V 3 → State} {g}
    (h : TendsCOn m l f g univ) : Rises m l f g x :=
  .of_forall fun y => h y trivial

section
variable [Change.API] [InitialAPI] [StateAPI]

lemma Setup.rises (h : B.Setup U) (m : ℕ) (s : soft) (hu : u ∈ U) (hx : x ∈ B.clear soft) :
    Rises m (𝓝 u) (B.lift base) (B.lift base u) x := by
  obtain ⟨J,hJ,hx⟩ := hx
  obtain ⟨w,hw,hs,he⟩ := h.switch (m := m+12) hJ (fun f => (f s).elim)
  have hj : ∀ᶠ y in 𝓝 x, y ∉ J := hJ.closed.isOpen_compl.mem_nhds hx
  refine (rises_of (hw.tends_lift hs hu)).congr ?_
    (hj.mono fun _ hy => lift_eq (he _ hu _ hy))
  filter_upwards [tendsto_fst.eventually (hw.mem hu tendsto_id), tendsto_snd.eventually hj]
    with z hz hy using lift_eq (he _ hz _ hy)

lemma Setup.smooth (h : B.Setup U) (s : soft) (hu : u ∈ U) (hx : x ∈ B.clear soft) :
    SmoothNear (B.lift base u) x := by
  filter_upwards [(B.open_clear soft).mem_nhds hx] with y hy
  exact contDiffAt_infty.mpr fun m => (h.rises m s hu hy).cd

lemma Setup.stable (h : B.Setup U) (cap : ¬soft → ContDiff ℝ (m+12:ℕ) base)
    (hu : u ∈ U) (hx : x ∈ B.clear soft)
    {f g : ι → Key D} (hf : Tendsto f l (𝓝 u)) (hg : Tendsto g l (𝓝 u))
    {s : ι → ℝ} (hs : ∀ᶠ i in l, s i ≠ 0)
    (hd : Tendsto (fun i => s i • (g i - f i)) l (𝓝 0)) :
    Faint m l (fun i => s i • (B.lift base (g i) - B.lift base (f i))) x := by
  obtain ⟨J,hJ,hx⟩ := hx
  obtain ⟨w,hw,hc,he⟩ := h.switch hJ cap
  have hj : ∀ᶠ y in 𝓝 x, y ∉ J := hJ.closed.isOpen_compl.mem_nhds hx
  apply Faint.congr (rises_of (hw.stable_lift hc hu hf hg hs hd))
  filter_upwards [tendsto_fst.eventually (hw.mem hu hf), tendsto_fst.eventually (hw.mem hu hg),
    tendsto_snd.eventually hj] with z hv hv' hy
  simp only [Pi.smul_apply, Pi.sub_apply, lift_eq (he _ hv _ hy), lift_eq (he _ hv' _ hy)]

end

variable [Change.API] [InitialAPI] [StateAPI]

def noise (B : Bench D 𝒟 base) (dir : Step → Key D)
    (target : Step → V 3 → State) (p : Probe D) :=
  (length p)⁻¹ •
    (B.lift base (perturb dir p) - B.lift base (origin p)) - target p.1

lemma Setup.emit (h : B.Setup U) (cap : ¬soft → ContDiff ℝ (m+22:ℕ) base)
    (hu : u ∈ U) (hJ : B.Soft soft J)
    {S} (hS : IsClosed S) (hs : S ⊆ Jᶜ)
    (dir : Step → Key D) {target} (ht : ∀ i, Tone ∞ S (dir i).val)
    (hf : FiresLinear (m+10) (B.z base u) (fun i => (dir i).val) target)
    (hx : x ∈ B.clear soft) :
    Faint m (slide u) (B.noise dir target) x := by
  obtain ⟨I,hI,hx⟩ := hx
  obtain ⟨w,hw,hc,he⟩ := h.switch (h.soft_inter hI hJ) cap
  have hf' : FiresLinear (m+10) (B.z w u) (fun i => (dir i).val) target :=
    hf.transfer hS ht fun _ hy => he _ hu _ fun h => hs hy h.2
  have hi : ∀ᶠ y in 𝓝 x, y ∉ I ∩ J :=
    (show ∀ᶠ y in 𝓝 x, y ∉ I from hI.closed.isOpen_compl.mem_nhds hx).mono
      fun _ hy h => hy h.1
  apply Faint.congr (rises_of (hw.response hc hu dir hf'))
  filter_upwards [tendsto_fst.eventually (hw.mem hu tends_origin),
    tendsto_fst.eventually (hw.mem hu (tends_perturb dir)),
    tendsto_snd.eventually hi] with z hv hv' hy
  simp only [noise, Pi.smul_apply, Pi.sub_apply, lift_eq (he _ hv _ hy), lift_eq (he _ hv' _ hy)]

lemma Setup.packet [PaintAPI] (h : B.Setup U)
    (cap : ¬soft → ContDiff ℝ (issue m) base) (hu : u ∈ U)
    (hx : x ∈ B.clear soft) {Msk} (hm : Msk ∈ 𝒟) (hxD : x ∈ interior (D ∩ Msk))
    {ψ} (hc : ContDiff ℝ (issue m) ψ) (hp : IsPeriodic ψ) (hxg : grad ψ x ≠ 0)
    {A : TAlg} (ht : TimeFrame ((B.lift base u x).cof A)) {ξ}
    (hn : Symbol.g ((B.lift base u x).cof A) ξ ξ = 0)
    (hg : grad ψ x = sp ξ) :
    ∃ a, Launch (volume m) x ((B.lift base u x).cof A) ξ a ∧
      (∀ i j, ∀ y ∉ D, a i j y = 0) ∧
      ∀ i r, ∃ dir : Step → Key D, (∀ k, dir k ∈ keys D Msk) ∧
        ∀ y ∈ B.clear soft, Faint m (slide u) (B.noise dir (render r ψ (a i))) y := by
  obtain ⟨J,hJ,hx⟩ := hx
  let O := interior (D ∩ Msk) ∩ Jᶜ ∩ Function.support (grad ψ)
  have hO : IsOpen O := (isOpen_interior.inter hJ.closed.isOpen_compl).inter
    (isOpen_ne_fun (continuous_iff_continuousAt.mpr fun _ =>
      (cd_grad (k := 0) (hc.contDiffAt.of_le (by paygrade))).continuousAt) continuous_const)
  have per : ∀ {s}, s ∈ 𝒟 → IsPeriodicSet s := fun hs => B.cones.periodic hs
  have hOP : IsPeriodicSet O :=
    (((per B.mem).inter (per hm)).interior.inter
      (per hJ.mem).compl).inter (per_grad hp).support
  obtain ⟨χ,hχp,hχc,-,h1,h0⟩ := exists_contDiff_cutoff_at hOP hO ⟨⟨hxD,hx⟩,hxg⟩
  let S := tsupport χ
  have sub : S ⊆ O := fun y hy => by
    by_contra hn
    exact notMem_tsupport_iff_eventuallyEq.mpr
      (h0.filter_mono (nhds_le_nhdsSet hn)) hy
  have sd : S ⊆ D ∩ Msk := fun _ hy => interior_subset (sub hy).1.1
  have tone : Tone ∞ S χ := ⟨hχc, hχp, fun _ hy =>
    (notMem_tsupport_iff_eventuallyEq.mp hy).self_of_nhds⟩
  obtain ⟨large,lp,lc,-,l1,l0⟩ := exists_contDiff_cutoff _ _
    hχp.tsupport (isClosed_tsupport χ) hOP.compl hO.isClosed_compl
    (disjoint_left.mpr fun _ hy ho => ho (sub hy))
  let T := tsupport large
  have closed : IsClosed T := isClosed_tsupport _
  have cut : Tone ∞ T large := ⟨lc, lp, fun _ hy =>
    (notMem_tsupport_iff_eventuallyEq.mp hy).self_of_nhds⟩
  have to_ : T ⊆ O := fun y hy => by
    by_contra hn
    exact notMem_tsupport_iff_eventuallyEq.mpr
      (l0.filter_mono (nhds_le_nhdsSet hn)) hy
  have td : T ⊆ D ∩ Msk := fun _ hy => interior_subset (to_ hy).1.1
  have tj : T ⊆ Jᶜ := fun _ hy => (to_ hy).1.2
  obtain ⟨w,hw,hs,he⟩ := h.switch hJ cap
  have hg' := hw.good _ hu
  have sheet : Sheet (quota (volume m)) S (B.z w u) ψ :=
    ⟨isClosed_tsupport _, hg'.valid, hg'.z_cd (hs.of_le (by paygrade)), hg'.z_adm.per,
      hc.of_le (by paygrade), hp, fun _ hy => (sub hy).2⟩
  rw [← lift_eq (he _ hu _ hx)] at ht hn ⊢
  obtain ⟨a,ha,ht,hpuls⟩ := sheet.packet le_rfl tone h1.self_of_nhds
    cut l1.self_of_nhdsSet ht hn hg
  refine ⟨a,ha,fun i j y hy => (ht i j).supp y (fun hz => hy (sd hz).1), ?_⟩
  intro i r
  obtain ⟨v,hv,hsym,hf⟩ := hpuls i r
  let dir : Step → Key D := fun k =>
    ⟨v k, ⟨(hv k).per, hsym k⟩, (hv k).cd, fun y hy =>
      (hv k).supp y (fun hz => hy (td hz).1)⟩
  exact ⟨dir, fun k y hy => (hv k).supp y (fun hz => hy (td hz).2),
    fun _ hy => h.emit (fun s => (cap s).of_le (by paygrade)) hu hJ closed tj dir hv
      ((hf.transfer closed hv (fun _ hz => (he _ hu _ (tj hz)).symm)).of_le
        (by paygrade)) hy⟩

end Bench

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Foundation
