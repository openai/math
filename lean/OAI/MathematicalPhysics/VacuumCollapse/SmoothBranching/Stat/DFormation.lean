module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.PacketAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StatOptics
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.DSetting
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.DRowFacts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced

/-!
# Local forms on chart films (V.D)

Transfer regularity between the cylinder and the shortened tori.
* The coefficients and their natural jets stay sharply in the regular region.
* The pulled-back operator identities are exact on nested cutoffs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat

set_option autoImplicit false

public section

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Ultra Micro Render EAlg D _root_.Matrix
open _root_.Filter _root_.Set
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

namespace D.Setting
open Cone.Extensions

theorem isOpen_valid : IsOpen {s : Setting | s.Valid} := by
  refine isOpen_iff_mem_nhds.mpr fun s (hs : s.Valid) => ?_
  have ha : Continuous (fun s : Setting => s.arg) := continuous_fst
  have hw : Continuous (fun s : Setting => s.W) := continuous_snd.fst
  have hg : Continuous (fun s : Setting => mat s.arg.g0) :=
    mat.continuous.comp ((RowArg.g0_cd (n := 1)).continuous.comp ha)
  have ht := (hg.tendsto s).cone_ofSlice hs.adm.sliced (.of_forall (fun _ => isSymm_mat _))
  have hp : Continuous (fun s : Setting => s.W *ᵥ Pi.single 0 1) :=
    hw.matrix_mulVec continuous_const
  filter_upwards [(ha.tendsto s) (RowArg.isOpen_admissible.mem_nhds hs.adm),
    hw.matrix_det.continuousAt.eventually_ne hs.det,
    ht.eventually_temporal (hp.tendsto s) hs.temporal] with z hz hd ht
  exact ⟨hz, hd, ht⟩

theorem Valid.lin_cd {s : Setting} (h : s.Valid) (ν : ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry Setting.lin) (s, ν) :=
  lin_cd_of contDiffAt_fst contDiffAt_snd
    (h.adm.lin_cd.comp (s, ν) contDiffAt_fst.fst)

theorem Valid.quad_cd {s : Setting} (h : s.Valid) (ν : ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry Setting.quad) (s, ν) :=
  quad_cd_of contDiffAt_fst contDiffAt_snd
    (h.adm.quad_cd.comp (f := fun y => y.1.arg) (s, ν) contDiffAt_fst.fst)

theorem Valid.matrix_temporal {s : Setting} (h : s.Valid) {ν : ℝ} (hν : 0 < ν) :
    (Cone.ofSlice (mat s.arg.g0)).temporal (s.matrix ν *ᵥ Pi.single 0 1) := by
  rw [matrix_normal]
  exact h.temporal.smul hν

end D.Setting

namespace D.Form

variable [Freq] {F G : Hy Form}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem mk_good (hs : Screen F.rate F.cut)
    (hh : ∀ y : Hy (V 4), Ev (y ∈ tsupport F.cut) →
      Halo 2 {s : Setting | s.Valid} (F.val y))
    (hj : ∀ z : Hy (V 4), Ev (stretch F.rate z ∈ tsupport F.cut) →
      AllJetAt sharp 1 (F.val ∘ stretch F.rate) z) :
    Good F :=
  ⟨hs, hh _, hj _, ev_forall.mpr fun y => ev_imp.mpr fun hy =>
    (hh y hy).mem Setting.isOpen_valid⟩

namespace Good

theorem halo_rate (h : Good F) : Halo 2 (Icc 0 1) F.rate :=
  .of_isCompact isCompact_Icc ((h.screen.pos.mono le_of_lt).and h.screen.le)

theorem pair {y : Hy (V 4)} (h : Good F) (hy : Ev (y ∈ tsupport F.cut)) :
    Halo 2 ({s : Setting | s.Valid} ×ˢ Icc 0 1) (F.val y, F.rate) :=
  (h.halo hy).prod h.halo_rate

variable {p : Setting → ℝ → E}

theorem natural {z : Hy (V 4)} (h : Good F)
    (hp : ∀ s : Setting, s.Valid → ∀ ν ∈ Icc 0 1,
      ContDiffAt ℝ ∞ (Function.uncurry p) (s, ν))
    (hz : Ev (stretch F.rate z ∈ tsupport F.cut)) :
    AllJetAt sharp 1 (fun z => p (F.val (stretch F.rate z)) F.rate) z :=
  ((h.jet hz).prodMk (.const h.halo_rate.bound)).comp_left
    ((h.pair hz).allJetAt fun _ hm => hp _ hm.1 _ hm.2)

theorem wrap_natural (h : Good F)
    (hp : ∀ s : Setting, s.Valid → ∀ ν ∈ Icc 0 1,
      ContDiffAt ℝ ∞ (Function.uncurry p) (s, ν)) :
    Nice sharp 1 1 (F.wrap (fun s => p s F.rate) ∘ stretch F.rate) := by
  refine nice_wrap_stretch ?_ h.screen.nz
    (h.screen.short.mono fun hs => short_wrap_input hs fun s => p s F.rate)
  have hm := h.screen.natural.mask fun z hz => NiceAt.one_iff.mpr (h.natural hp
    (hz.mono fun hz => tsupport_comp_subset_preimage _ (stretch _).continuous hz))
  simp only [one_mul] at hm
  exact hm

theorem coeffL_natural (h : Good F) :
    Nice sharp 1 1 (F.coeffL ∘ stretch F.rate) := by
  simp only [coeffL_eq]
  exact h.wrap_natural (p := Setting.lin) fun _ hs _ _ => hs.lin_cd _

theorem coeffQ_natural (h : Good F) :
    Nice sharp 1 1 (F.coeffQ ∘ stretch F.rate) := by
  simp only [coeffQ_eq]
  exact h.wrap_natural (p := Setting.quad) fun _ hs _ _ => hs.quad_cd _

variable [Later]

theorem of_natural (h : Good F) {f : Hy (V 4 → E)}
    (hf : Nice sharp 1 1 (f ∘ stretch F.rate)) :
    Nice subpow 1 1 f :=
  fun _ => NiceAt.one_iff.mpr (jet_of_stretch
    (NiceAt.one_iff.mp (hf.mono_budget sharp_le _)) h.screen.rate)

theorem val_jet (h : Good F) {y : Hy (V 4)} (hy : Ev (y ∈ tsupport F.cut)) :
    AllJetAt subpow 1 F.val y :=
  jet_of_stretch ((h.jet ((h.screen.nz.and hy).mono fun h =>
    (stretch_inv_stretch h.1 y).symm ▸ h.2)).mono_budget sharp_le) h.screen.rate

theorem coeffL (h : Good F) : Nice subpow 1 1 F.coeffL :=
  h.of_natural h.coeffL_natural

theorem coeffQ (h : Good F) : Nice subpow 1 1 F.coeffQ :=
  h.of_natural h.coeffQ_natural

end Good

namespace Near

theorem refl (F : Hy Form) : Near F F where
  rate := .of_forall rfl
  cut := .of_forall rfl
  tiny _ := .of_zero (.of_forall (dist_self _))

theorem symm (h : Near F G) : Near G F where
  rate := h.rate.mono Eq.symm
  cut := h.cut.mono Eq.symm
  tiny hy := (h.tiny ((hy.and h.cut).mono fun h => h.2.symm ▸ h.1)).of_eq
    (.of_forall (dist_comm _ _))

theorem trans {H : Hy Form} (h : Near F G) (g : Near G H) : Near F H where
  rate := (h.rate.and g.rate).mono fun h => h.1.trans h.2
  cut := (h.cut.and g.cut).mono fun h => h.1.trans h.2
  tiny hy := ((h.tiny hy).add (g.tiny ((hy.and h.cut).mono fun h => h.2 ▸ h.1))).of_bound
    (.of_le (.of_forall dist_nonneg) (.of_forall (dist_triangle _ _ _)))

theorem pair (h : Near F G) {y : Hy (V 4)} (hy : Ev (y ∈ tsupport F.cut)) :
    Tiny (dist (F.val y, F.rate) (G.val y, G.rate)) := by
  refine (h.tiny hy).of_eq (h.rate.mono fun e => ?_)
  symm
  rw [e, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]

variable [Later]

protected theorem wrap (h : Near F G) (hf : Good F) {p : Setting → ℝ → E}
    (hp : ∀ s : Setting, s.Valid → ∀ ν ∈ Icc 0 1,
      ContDiffAt ℝ ∞ (Function.uncurry p) (s, ν)) :
    F.wrap (fun s => p s F.rate) ≋ G.wrap (fun s => p s G.rate) := by
  intro y
  simp only [wrap_apply]
  by_cases hy : Ev (Cyl.wrap y ∈ tsupport F.cut)
  · have hs : Tiny (dist (p (F.val (Cyl.wrap y)) F.rate) (p (G.val (Cyl.wrap y)) G.rate)) :=
      (h.pair hy).image_halo (f := Function.uncurry p) (hf.pair hy)
        fun _ h => hp _ h.1 _ h.2
    have hb : ‖F.cut (Cyl.wrap y)‖ ≲[poly] 1 :=
      (hf.screen.nice.val _).mono subpow_le_poly
    refine (hs.mul_left hb).of_eq (h.cut.mono fun e => ?_)
    rw [e, dist_smul₀]
  apply Tiny.of_zero
  filter_upwards [ev_not.mpr hy, h.cut] with _ hy e
  rw [← e, image_eq_zero_of_notMem_tsupport hy, zero_smul, zero_smul, dist_self]

theorem coeffL (h : Near F G) (hf : Good F) : F.coeffL ≋ G.coeffL := by
  simp only [coeffL_eq]
  exact h.wrap hf (p := Setting.lin) fun _ hs _ _ => hs.lin_cd _

theorem coeffQ (h : Near F G) (hf : Good F) : F.coeffQ ≋ G.coeffQ := by
  simp only [coeffQ_eq]
  exact h.wrap hf (p := Setting.quad) fun _ hs _ _ => hs.quad_cd _

end Near
end D.Form

/-! ## Film regularity implies form regularity -/

namespace Film.Good

variable [Freq] {d : Hy Film} {b : Hy Core} {x z y : Hy (V 4)}

theorem back_support (h : Good d) (hz : Ev (stretch d.rate z ∈ tsupport d.cut)) :
    Ev (d.coords (d.toPhys z) ∈ tsupport d.cut) :=
  (h.left.and hz).mono fun h => (h.1 _).symm ▸ h.2

theorem pd_toNat (h : Good d) (hx : Ev (d.coords x ∈ tsupport d.cut)) (i : Ix) :
    NiceAt sharp (1 / rad x) (1 / rad x) (pd i d.toNat) x := by
  have hp := (rad_ne (h.coord_ne hx)).mono (div_ne_zero one_ne_zero)
  have hu := (h.coords hx).pd hp i
  simp only [one_mul] at hu
  exact hu.congr (.of_forall (.of_forall fun _ => (pd_sub_const _).symm))

theorem jet_phys_comp (h : Good d) (hz : Ev (stretch d.rate z ∈ tsupport d.cut))
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Hy (V 4 → E)}
    (hf : NiceAt sharp (1 / rad (d.toPhys z)) 1 f (d.toPhys z)) :
    AllJetAt sharp 1 (fun z => f (d.toPhys z)) z :=
  NiceAt.one_iff.mp (h.pre_toPhys le_rfl .rfl hz hf)

theorem frame_jet (h : Good d) (hz : Ev (stretch d.rate z ∈ tsupport d.cut)) :
    AllJetAt sharp 1 (d.frame ∘ stretch d.rate) z := by
  change AllJetAt sharp 1 (fun z i =>
    rad (d.toPhys z) • pd i d.toNat (d.toPhys z)) z
  have hx := h.coord_ne (h.back_support hz)
  exact .pi fun i => h.jet_phys_comp hz (((niceAt_rad hx .rfl).smul
    (h.pd_toNat (h.back_support hz) i)).mono (by fgrow [rad_ne hx]))

theorem bend_jet (h : Good d) (hz : Ev (stretch d.rate z ∈ tsupport d.cut)) :
    AllJetAt sharp 1 (d.bend ∘ stretch d.rate) z := by
  change AllJetAt sharp 1 (fun z i j =>
    rad (d.toPhys z)^2 • pd i (pd j d.toNat) (d.toPhys z)) z
  have hx := h.coord_ne (h.back_support hz)
  have hr := niceAt_rad (b := sharp) hx .rfl
  have hp := (rad_ne hx).mono (div_ne_zero one_ne_zero)
  simp only [sq]
  exact .pi fun i => .pi fun j => h.jet_phys_comp hz (((hr.mul hr).smul
    ((h.pd_toNat (h.back_support hz) j).pd hp i)).mono (by fgrow [rad_ne hx]))

theorem setting_jet (h : Good d) (hz : Ev (stretch d.rate z ∈ tsupport d.cut))
    (hb : Background b) :
    AllJetAt sharp 1 ((d.form b).val ∘ stretch d.rate) z :=
  (h.jet_phys_comp hz (hb.row.niceAt (h.coord_ne (h.back_support hz)))).prodMk
    ((h.frame_jet hz).prodMk (h.bend_jet hz))

omit [Freq] in
private theorem frame_mul {d : Film} {z : V 4}
    (hp : DifferentiableAt ℝ d.toPhys z)
    (hn : DifferentiableAt ℝ d.toNat (d.toPhys z))
    (he : Function.LeftInverse d.toNat d.toPhys) (hr : rad (d.toPhys z) ≠ 0) :
    ((rad (d.toPhys z))⁻¹ • of (fun i => pd i d.toPhys z)) *
      d.frame (stretch d.rate z) = 1 := by
  change _ * (rad (d.toPhys z) • of (fun j => pd j d.toNat (d.toPhys z))) = _
  rw [Matrix.smul_mul, Matrix.mul_smul, inv_smul_smul₀ hr]
  ext i j
  have e := pd_comp (i := i) hn hp
  rw [he.id, pd_id, fderiv_apply_eq_sum_pd] at e
  simpa only [mul_apply, of_apply, one_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply, eq_comm] using congrFun e.symm j

local instance {m n : ℕ} : ProperSpace (Mat m n) :=
  inferInstanceAs (ProperSpace (Fin m → Fin n → ℝ))

theorem frame_halo (h : Good d) (hz : Ev (stretch d.rate z ∈ tsupport d.cut)) :
    Halo 2 {m : Mat 4 4 | m.det ≠ 0} (d.frame (stretch d.rate z)) := by
  have hr := rad_ne (h.coord_ne (h.back_support hz))
  let M : Hy (Mat 4 4) :=
    (rad (d.toPhys z))⁻¹ • of (fun i => pd i d.toPhys z)
  have hm : AllJetAt sharp (rad (d.toPhys z)) (fun y i => pd i d.toPhys y) z :=
    .pi fun i => (h.phys hz).pd i
  have hb : ‖M‖ ≲[sharp] 1 := by
    simp only [M, norm_smul]
    change ‖(rad (d.toPhys z))⁻¹‖ * ‖(fun i => pd i d.toPhys z)‖ ≲[sharp] 1
    fgrow [hm.val, hr]
  have he : Ev (M * d.frame (stretch d.rate z) = 1) := by
    filter_upwards [h.cd_phys 1, h.cd_coords 1, h.left_nat, hr] with _ hp hc he hr
    exact frame_mul (((hp.comp (stretch d.rate).contDiff).differentiable (by simp)) z)
      ((((stretch _).contDiff.comp hc).differentiable (by simp)) _) he hr
  have hu := (Halo.univ_of_norm hb).prod (Halo.univ_of_norm (h.frame_jet hz).val)
  have hv := hu.of_closed
    (s' := {p : Mat 4 4 × Mat 4 4 | p.1.det * p.2.det = 1})
    (isClosed_eq (continuous_fst.matrix_det.mul continuous_snd.matrix_det) continuous_const)
    (he.mono fun e => (det_mul _ _).symm.trans ((congrArg det e).trans det_one))
  exact hv.map (fun _ _ => continuous_snd.continuousAt)
    (fun _ e => right_ne_zero_of_mul_eq_one e)

private theorem setting_halo_nat (h : Good d) (hb : Background b) (ht : Temporal d b.g)
    (hz : Ev (stretch d.rate z ∈ tsupport d.cut)) :
    Halo 2 {s : Setting | s.Valid} ((d.form b).val (stretch d.rate z)) := by
  have hu := (hb.row_halo (h.coord_ne (h.back_support hz))).prod
    ((h.frame_halo hz).prod (Halo.univ_of_norm (h.bend_jet hz).val))
  let f := fun s : Setting => (s.arg.g0, s.W *ᵥ Pi.single 0 1)
  have hc : Continuous f :=
    ((RowArg.g0_cd (n := 1)).continuous.comp continuous_fst).prodMk
      (continuous_snd.fst.matrix_mulVec continuous_const)
  have he : Ev ((b.g (d.phys (stretch d.rate z)), d.frame (stretch d.rate z) *ᵥ Pi.single 0 1)
      = f ((d.form b).val (stretch d.rate z))) :=
    .of_forall (congrArg (Prod.mk · _) (b.row_g0 _).symm)
  have hv := hu.preimage (fun _ _ => hc.continuousAt) ((ht _ hz).congr he)
  exact (hu.inter hv).mono fun _ hs => ⟨hs.1.1, hs.1.2.1, hs.2.2⟩

theorem form_good (h : Good d) (hb : Background b) (ht : Temporal d b.g) :
    Form.Good (d.form b) := by
  refine Form.mk_good h.screen (fun y hy => ?_) (fun _ hz => h.setting_jet hz hb)
  have e := h.screen.nz.mono (fun hn => stretch_inv_stretch hn y)
  exact (h.setting_halo_nat hb ht ((hy.and e).mono fun h => h.2.symm ▸ h.1)).congr
    (e.mono fun e => congrArg _ e)

end Film.Good

theorem D.Nudge.form_near [Freq] [Later] {b b' : Hy Core}
    (hn : Nudge b b') (hb : Background b) (hb' : Background b') (d : Hy Film) :
    Form.Near (d.form b) (d.form b') where
  rate := .of_forall rfl
  cut := .of_forall rfl
  tiny {y} _ := by
    refine (hn.row hb hb' (d.phys y)).of_eq (.of_forall ?_)
    simp only [Film.form]
    intro
    symm
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]

namespace Film

local notation "e₀" => (Pi.single 0 1 : V 4)

theorem Good.temporal_of_parallel [Freq] {d : Hy Film} (h : Good d) {b : Hy Core}
    (hb : Background b)
    (hp : Ev (∀ y ∈ tsupport d.cut, ∃ r : ℝ, 0 ≤ r ∧ d.frame y *ᵥ e₀ = r • e₀)) :
    Temporal d b.g := by
  intro y hy
  have e := h.screen.nz.mono (fun hn => stretch_inv_stretch hn y)
  have hf := (h.frame_halo ((hy.and e).mono fun h => h.2.symm ▸ h.1)).congr
    (e.mono fun e => congrArg d.frame e)
  have hn := hf.map (f := fun m => m *ᵥ e₀) (t := {v | v ≠ 0})
    (fun _ _ => (continuous_id.matrix_mulVec continuous_const).continuousAt)
    fun m hm h0 => by
      have he := mulVec_injective_of_isUnit
        ((isUnit_iff_isUnit_det m).mpr (isUnit_iff_ne_zero.mpr hm)) (h0.trans (mulVec_zero m).symm)
      simpa using congrFun he 0
  have hc : IsClosed {v : V 4 | 0 ≤ v 0 ∧ v = (v 0) • e₀} :=
    (isClosed_le continuous_const (continuous_apply 0)).inter
      (isClosed_eq continuous_id ((continuous_apply 0).smul continuous_const))
  have hk := hn.of_closed hc ((hp.and hy).mono fun h => by
    obtain ⟨r, hr, he⟩ := h.1 y h.2
    simp [he, hr])
  refine ((hb.metric (h.phys_ne hy)).prod (hn.inter hk)).mono ?_
  rintro ⟨m,v⟩ ⟨hm, hn, hv, he⟩
  change v = v 0 • e₀ at he
  have hv' : 0 < v 0 :=
    lt_of_le_of_ne' hv fun e => hn (he.trans (by rw [e, zero_smul]))
  exact ⟨hm, he.symm ▸ (Sliced.temporal hm).smul hv'⟩

theorem shell_form_good [Freq] [Later] (j : Hy ℤ) {η : V 4 → ℝ} (h : Cyl.Mask η)
    {b : Hy Core} (hb : Background b) :
    Form.Good ((shell j η).form b) := by
  have hd := shell_good j h
  exact hd.form_good hb (hd.temporal_of_parallel hb
    (.of_forall fun y _ => ⟨rad y, rad_nonneg _, by
      rw [shell_frame, smul_mulVec, one_mulVec]⟩))

end Film

namespace Chart

theorem J_normal (c : Chart) (y : V 4) :
    c.J y *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
  rw [mulVec_single_one]
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;>
    simp [Matrix.col, J]

variable [Freq] [Later] {c : Hy Chart} {a b : ℝ}

theorem Valid.form_good (h : Valid c) (j : Hy ℤ) (hw : Width a b)
    {u : Hy Core} (hu : Background u) :
    Form.Good ((c.film j a b).form u) := by
  have hd := h.film_good j hw
  exact hd.form_good hu (hd.temporal_of_parallel hu
    (h.works.mono fun h y _ => ⟨c.rho y, rad_nonneg _, by
      rw [h.frame, smul_mulVec, J_normal]⟩))

end Chart

/-! ## Exact transfer of the operators -/

section
variable {E : Type*} [AddCommMonoid E] [Module ℝ E]
open Cyl

theorem Nest.short {η μ : V 4 → ℝ} (hn : Nest η μ) (hs : Short μ) : Short η :=
  hs.of_vanish fun _ he => by rw [← hn.mul, he, mul_zero]

namespace Film

variable {d : Film} {η : V 4 → ℝ}

theorem pull_withCut (hn : Nest η d.cut) (f : V 4 → E) :
    (d.withCut η).pull f = (fun y => wrapFun η y • d.pull f y) := by
  funext y
  rw [pull_apply, pull_apply]
  show η _ • _ = η _ • _
  rw [smul_smul, hn.mul]
  rfl

theorem push_withCut (hn : Nest η d.cut) (hs : Short d.cut) (u : V 4 → E) :
    (d.withCut η).push u = d.push (fun y => wrapFun η y • u y) := by
  funext x
  rw [push_apply, push_apply, smul_smul, mul_comm]
  change η (d.coords x) • _ = _
  by_cases hx : d.cut (d.coords x) = 0
  · rw [← hn.mul, hx, mul_zero, mul_zero]
    rfl
  have hb : ‖d.coords x‖ < 1/2 :=
    (hs hx).trans_lt (by norm_num)
  rw [wrapFun, wrap_eq hb, hn.mul]
  rfl

end Film
end

namespace Film

open Cyl

/-- Classical geometry needed to intertwine operators. -/
structure Regular (d : Film) : Prop where
  nz : d.rate ≠ 0
  short : Short d.cut
  left : Function.LeftInverse d.coords d.phys
  right : Function.RightInverse d.coords d.phys
  cd : ContDiff ℝ 2 d.phys
  inv : ContDiff ℝ 2 d.coords
  away {y : V 4} (hy : y ∈ tsupport d.cut) : d.phys y ≠ 0

theorem Good.regular [Freq] {d : Hy Film} (h : Good d) : Ev (Regular d) := by
  filter_upwards [h.screen.nz, h.screen.short, h.left, h.right, h.cd_phys 2, h.cd_coords 2,
    h.away] with _ hn hs hl hr hc hi ha
  exact ⟨hn, hs, hl, hr, hc, hi, ha _⟩

variable {d : Film} {η : V 4 → ℝ} {K : Type} [RCLike K]

theorem Regular.withCut (h : Regular d) (hn : Nest η d.cut) :
    Regular (d.withCut η) :=
  ⟨h.nz, hn.short h.short, h.left, h.right, h.cd, h.inv,
   fun hy => h.away (hn.subset hy)⟩

/-- Cylinder and torus fields realize the same data on the film window. -/
structure Matches (d : Film) (f u : V 4 → Ten K) : Prop where
  per : TPer u
  cd {y : V 4} (hy : y ∈ tsupport d.cut) : ContDiffAt ℝ 2 u y
  germ {y : V 4} (hy : y ∈ tsupport d.cut) :
    f =ᶠ[𝓝 (d.phys y)] u ∘ d.coords

variable {f g u v : V 4 → Ten K}

namespace Regular

theorem pull_matches (h : Regular d) (hn : Nest d.cut η) (hf : IsCd 2 f) :
    d.Matches f ((d.withCut η).pull f) where
  per := tPer_pull _ _
  cd hy := ((hf.contDiffAt (h.away hy)).comp _ h.cd.contDiffAt).congr_of_eventuallyEq
    (pull_germ h.short hn _ hy)
  germ {y} hy := by
    have ht := h.inv.continuous.tendsto (d.phys y)
    rw [h.left y] at ht
    filter_upwards [ht.eventually (pull_germ h.short hn f hy)] with x hx
    rw [Function.comp_apply, hx, Function.comp_apply, h.right]

theorem push_matches (h : Regular d) (hn : Nest d.cut η)
    (hp : TPer u) (hu : ContDiff ℝ 2 u) :
    d.Matches ((d.withCut η).push u) u where
  per := hp
  cd _ := hu.contDiffAt
  germ hy := push_germ h.inv.continuous hn _ (by rwa [h.left])

variable (b : Core)

theorem matches_lhs (h : Regular d) (hf : d.Matches f u) :
    (d.form b).lhs u = d.pull (lhs b f) := by
  funext y
  rw [pull_apply, ← tPer_wrap ((d.form b).per_lhs hf.per) y]
  have hs : Short (d.form b).cut := h.short
  have hy : ‖wrap y‖ < 3/4 := (norm_wrap y).trans_lt (by norm_num)
  by_cases he : d.cut (wrap y) = 0
  · have he' : (d.form b).cut (wrap y) = 0 := he
    rw [Form.lhs_apply, Form.coeffL_of_short hs hy, smul_act₁, he', he, zero_smul, zero_smul]
  have hm := subset_tsupport _ he
  exact lhs_at b h.nz h.short hy (h.away hm) (h.left _) h.inv.contDiffAt (hf.cd hm) (hf.germ hm)

theorem matches_quadOp (h : Regular d) (hf : d.Matches f u) (hg : d.Matches g v) :
    (d.form b).quadOp u v = d.pull (quadOp b f g) := by
  funext y
  rw [pull_apply, ← tPer_wrap ((d.form b).per_quadOp hf.per hg.per) y]
  have hs : Short (d.form b).cut := h.short
  have hy : ‖wrap y‖ < 3/4 := (norm_wrap y).trans_lt (by norm_num)
  by_cases he : d.cut (wrap y) = 0
  · have he' : (d.form b).cut (wrap y) = 0 := he
    rw [Form.quadOp_apply, Form.coeffQ_of_short hs hy, smul_act₂, he', he, zero_smul, zero_smul]
  have hm := subset_tsupport _ he
  exact quadOp_at b h.nz h.short hy (h.away hm) (h.left _) h.inv.contDiffAt
    (hf.cd hm) (hg.cd hm) (hf.germ hm) (hg.germ hm)

theorem lhs_pull (h : Regular d) (hn : Nest d.cut η) (hf : IsCd 2 f) :
    (d.form b).lhs ((d.withCut η).pull f) = d.pull (lhs b f) :=
  h.matches_lhs b (h.pull_matches hn hf)

theorem quadOp_pull (h : Regular d) (hn : Nest d.cut η)
    (hf : IsCd 2 f) (hg : IsCd 2 g) :
    (d.form b).quadOp ((d.withCut η).pull f) ((d.withCut η).pull g) =
      d.pull (quadOp b f g) :=
  h.matches_quadOp b (h.pull_matches hn hf) (h.pull_matches hn hg)

theorem lhs_pull_inner (h : Regular d) (hn : Nest η d.cut) (hf : IsCd 2 f) :
    (fun y => wrapFun η y • (d.form b).lhs (d.pull f) y) =
      (d.withCut η).pull (lhs b f) := by
  have hn' : Nest η (d.form b).cut := hn
  rw [← (h.withCut hn).lhs_pull b hn hf, form_withCut]
  exact funext (fun _ => (Form.lhs_withCut hn' _ _).symm)

theorem quadOp_pull_inner (h : Regular d) (hn : Nest η d.cut)
    (hf : IsCd 2 f) (hg : IsCd 2 g) :
    (fun y => wrapFun η y • (d.form b).quadOp (d.pull f) (d.pull g) y) =
      (d.withCut η).pull (quadOp b f g) := by
  have hn' : Nest η (d.form b).cut := hn
  rw [← (h.withCut hn).quadOp_pull b hn hf hg, form_withCut]
  exact funext (fun _ => (Form.quadOp_withCut hn' _ _ _).symm)

theorem push_cut_matches (h : Regular d)
    (hc : ContDiff ℝ 2 η) (hp : TPer u) (hu : ContDiff ℝ 2 u) :
    d.Matches ((d.withCut η).push u) (fun y => wrapFun η y • u y) := by
  have hb {y} (hy : y ∈ tsupport d.cut) : ‖y‖ < 1/2 :=
    (mem_closedBall_zero_iff.mp (h.short.tsupp hy)).trans_lt (by norm_num)
  have he {y} (hy : y ∈ tsupport d.cut) : wrapFun η =ᶠ[𝓝 y] η := by
    filter_upwards [(continuous_norm.tendsto y) (gt_mem_nhds (hb hy))] with z hz
    rw [wrapFun, wrap_eq hz]
  refine ⟨fun y k => ?_, fun hy =>
    (hc.contDiffAt.congr_of_eventuallyEq (he hy)).smul hu.contDiffAt, ?_⟩
  · rw [tPer_wrapFun _ _ _, hp y k]
  intro y hy
  have ht := h.inv.continuous.tendsto (d.phys y)
  rw [h.left y] at ht
  filter_upwards [ht.eventually (he hy)] with x hx
  rw [push_apply, Function.comp_apply, hx]
  rfl

theorem push_pull_stalk (h : Regular d) (hn : Nest η d.cut)
    (hf : ∀ x, d.coords x ∉ tsupport η → f x = 0) :
    d.push (d.pull f) = f := by
  funext x
  rw [push_apply]
  by_cases he : d.cut (d.coords x) = 0
  · have hx : d.coords x ∉ tsupport η := fun hx => one_ne_zero ((hn.eq_one hx).symm.trans he)
    rw [he, zero_smul, hf x hx]
  have hb : ‖d.coords x‖ < 1/2 := (h.short he).trans_lt (by norm_num)
  rw [pull_apply, wrap_eq hb, h.right]
  by_cases hx : d.coords x ∈ tsupport η
  · rw [hn.eq_one hx, one_smul, one_smul]
  rw [hf x hx, smul_zero, smul_zero]

private theorem jet_push_zero (h : Regular d) {x : V 4} (hx : d.coords x ∉ tsupport η)
    (u : V 4 → Ten K) :
    jPhys ((d.withCut η).push u) x = 0 := by
  have he := (h.inv.continuous.tendsto x).eventually
    (notMem_tsupport_iff_eventuallyEq.mp hx)
  refine (jPhys_congr ?_).trans (jPhys_zero x)
  filter_upwards [he] with z hz
  change η _ = 0 at hz
  rw [push_apply]
  exact show η (d.coords z) • _ = 0 from by rw [hz, zero_smul]

theorem lhs_push_inner (h : Regular d) (hn : Nest η d.cut)
    (hc : ContDiff ℝ 2 η) (hp : TPer u) (hu : ContDiff ℝ 2 u) :
    lhs b ((d.withCut η).push u) =
      d.push ((d.form b).lhs (fun y => wrapFun η y • u y)) := by
  rw [h.matches_lhs b (h.push_cut_matches hc hp hu), h.push_pull_stalk hn]
  intro x hx
  rw [lhs_apply, h.jet_push_zero hx, act₁_zero]

theorem quadOp_push_inner (h : Regular d) (hn : Nest η d.cut)
    (hc : ContDiff ℝ 2 η) (hp : TPer u) (hu : ContDiff ℝ 2 u)
    (hg : d.Matches g v) :
    quadOp b ((d.withCut η).push u) g =
      d.push ((d.form b).quadOp (fun y => wrapFun η y • u y) v) := by
  rw [h.matches_quadOp b (h.push_cut_matches hc hp hu) hg, h.push_pull_stalk hn]
  intro x hx
  rw [quadOp_apply, h.jet_push_zero hx, act₂_zero_left]

end Regular
end Film

/-! ## Tensor organization of vertex costs

These elementary identities permit the raw tariffs to proceed by
composition: scaled jets packet turns into tensor product via a
fixed bilinear map (over ℂ when the fields are complex); contraction
then applies a matrix of smooth coefficients to the tensor packet.
-/

namespace D

variable (K : Type) [RCLike K]

section Tensor

variable {I J : Type} [Fintype I] [Fintype J]

/-- Tensor fields. -/
def pairFields : (I → K) →L[K] (J → K) →L[K] (I × J → K) :=
  LinearMap.toContinuousLinearMap {
    toFun u := LinearMap.toContinuousLinearMap {
      toFun v k := u k.1 * v k.2
      map_add' _ _ := funext fun _ => mul_add ..
      map_smul' _ _ := funext fun _ => mul_left_comm ..
    }
    map_add' _ _ := ContinuousLinearMap.ext fun _ => funext fun _ => add_mul ..
    map_smul' _ _ := ContinuousLinearMap.ext fun _ => funext fun _ => mul_assoc ..
  }

theorem pairFields_apply (u : I → K) (v : J → K) (k : I × J) :
    pairFields K u v k = u k.1 * v k.2 := by rfl

variable {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]

private def contractFields (P : C →ₗ[ℝ] I → Ten ℝ) :
    C →L[ℝ] (I → K) →L[K] Ten K :=
  LinearMap.toContinuousLinearMap {
    toFun c := LinearMap.toContinuousLinearMap {
      toFun u := ∑ i, u i • injectVec K (P c i)
      map_add' u v := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' a u := by simp only [Pi.smul_apply, smul_assoc, Finset.smul_sum, RingHom.id_apply]
    }
    map_add' c d := ContinuousLinearMap.ext fun u => by
      change ∑ i, u i • injectVec K (P (c+d) i) =
        (∑ i, u i • injectVec K (P c i)) + ∑ i, u i • injectVec K (P d i)
      simp only [map_add, Pi.add_apply, smul_add, Finset.sum_add_distrib]
    map_smul' a c := ContinuousLinearMap.ext fun u => by
      change ∑ i, u i • injectVec K (P (a • c) i) =
        a • ∑ i, u i • injectVec K (P c i)
      simp only [map_smul, Pi.smul_apply, Finset.smul_sum, ← smul_comm a]
  }

private theorem contractFields_apply (P : C →ₗ[ℝ] I → Ten ℝ) (c : C) (u : I → K) :
    contractFields K P c u = ∑ i, u i • injectVec K (P c i) := rfl

end Tensor

def tensor₁ : C1 →L[ℝ] Jets K →L[K] Ten K := contractFields K LinearMap.id

def tensor₂ : C2 →L[ℝ] (JetIx × JetIx → K) →L[K] Ten K :=
  contractFields K ⟨⟨fun c k => c k.1 k.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩

def tensor₃ : C3 →L[ℝ] ((JetIx × JetIx) × JetIx → K) →L[K] Ten K :=
  contractFields K ⟨⟨fun c k => c k.1.1 k.1.2 k.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩

variable {K}

theorem tensor₁_act (c : C1) (u : Jets K) :
    tensor₁ K c u = act₁ c u := by
  rw [tensor₁, contractFields_apply, act₁_eq_sum]
  rfl

theorem tensor₂_act (c : C2) (u v : Jets K) :
    tensor₂ K c (pairFields K u v) = act₂ c u v := by
  rw [tensor₂, contractFields_apply, act₂_eq_sum]
  simp only [Fintype.sum_prod_type, pairFields_apply, mul_smul]
  rfl

theorem tensor₃_act (c : C3) (u v w : Jets K) :
    tensor₃ K c (pairFields K (pairFields K u v) w) = act₃ c u v w := by
  rw [tensor₃, contractFields_apply, act₃_eq_sum]
  simp only [Fintype.sum_prod_type, pairFields_apply, mul_smul]
  rfl

variable {p : ℝ}

theorem tensor₁_weight (hp : p ≠ 0) (c : C1) (u : Jets K) :
    p^2 • tensor₁ K (weight₁ p⁻¹ c) (u.scale p⁻¹) = act₁ c u := by
  rw [tensor₁_act, act₁_weight, inv_pow, smul_inv_smul₀ (pow_ne_zero _ hp)]

theorem tensor₂_weight (hp : p ≠ 0) {c : C2} (hc : Graded₂ c) (u v : Jets K) :
    p^2 • tensor₂ K (weight₂ p⁻¹ c)
      (pairFields K (u.scale p⁻¹) (v.scale p⁻¹)) = act₂ c u v := by
  rw [tensor₂_act, hc.act_weight, inv_pow, smul_inv_smul₀ (pow_ne_zero _ hp)]

theorem tensor₃_weight (hp : p ≠ 0) {c : C3} (hc : Graded₃ c) (u v w : Jets K) :
    p^2 • tensor₃ K (weight₃ p⁻¹ c)
      (pairFields K (pairFields K (u.scale p⁻¹) (v.scale p⁻¹)) (w.scale p⁻¹)) =
      act₃ c u v w := by
  rw [tensor₃_act, hc.act_weight, inv_pow, smul_inv_smul₀ (pow_ne_zero _ hp)]

section
open Cyl

/-- Elementary slot reader on the cylinder. -/
@[expose] def physSlot (f : V 4 → Ten K) : DiffSlot → V 4 → Ten K
  | .val => f
  | .grad i => rpd i f
  | .hess i j => fun x => rpd i (rpd j f) x - dir x i • rpd j f x

theorem physSlot_eq {f : V 4 → Ten K} (hf : IsCd 2 f) (x : V 4) (i : DiffSlot) :
    physSlot f i x = (jPhys f x).part i := by
  rw [← Jets.ofWJ_toWJ (jPhys f x), phys_wj hf, rj2_eq hf]
  cases i <;> rfl

end

section

/-- Product-rule cross term for the torus jet. -/
@[expose] def crossSlot (η : V 4 → ℝ) (u : V 4 → Ten K) :
    DiffSlot → V 4 → Ten K
  | .val => 0
  | .grad i => fun y => pd i η y • u y
  | .hess i j => fun y =>
      pd i (pd j η) y • u y + pd j η y • pd i u y + pd i η y • pd j u y

variable {η : V 4 → ℝ} {u : V 4 → Ten K}

theorem crossSlot_eq (hc : ContDiff ℝ 2 η) (hu : ContDiff ℝ 2 u)
    (x : V 4) (i : DiffSlot) :
    crossSlot η u i x =
      (jham 1 (fun y => η y • u y) x - η x • jham 1 u x).part i := by
  change _ = (jham 1 _ x).part i - η x • (jham 1 u x).part i
  rw [jham_eq _ (hc.contDiffAt.fun_smul hu.contDiffAt),
    jham_eq _ hu.contDiffAt, one_pow, one_smul, one_smul]
  have dc := hc.differentiable (by simp)
  have du := hu.differentiable (by simp)
  cases i with
  | val =>
      exact (sub_self (η x • u x)).symm
  | grad i =>
      change _ = pd i _ x - η x • pd i u x
      rw [pd_fun_smul (dc x) (du x), add_sub_cancel_right]
      rfl
  | hess i j =>
      have e : pd j (fun y => η y • u y) =
          fun y => pd j η y • u y + η y • pd j u y :=
        funext fun y => pd_fun_smul (dc y) (du y)
      have hpc := (hc.pd (m := 1) j le_rfl).differentiable one_ne_zero x
      have hpu := (hu.pd (m := 1) j le_rfl).differentiable one_ne_zero x
      change _ = pd i (pd j _) x - η x • pd i (pd j u) x
      rw [e, pd_fun_add (hpc.fun_smul (du x)) ((dc x).fun_smul hpu), pd_fun_smul hpc (du x),
        pd_fun_smul (dc x) hpu, ← add_assoc _ (pd i η x • _) _, add_sub_cancel_right]
      rfl

theorem Form.lhs_smul_sub (F : Form) (η : V 4 → ℝ) (u : V 4 → Ten K) (x : V 4) :
    F.lhs (fun y => η y • u y) x - η x • F.lhs u x =
    tensor₁ K (F.coeffL x)
      (jham 1 (fun y => η y • u y) x - η x • jham 1 u x) := by
  rw [Form.lhs_apply, Form.lhs_apply, map_sub, tensor₁_act, tensor₁_act, act₁_smul]

end
end D

/-! ## Torus regularity -/

variable {K : Type} [RCLike K] {b : Budget} {p A B ε : Hy ℝ}
variable {u v u' v' : Hy (V 4 → Ten K)}

theorem Nice.scaled_ham (hu : Nice b p A u) (hp : Ev (p ≠ 0)) (he : ε*p ≲[b] 1) :
    Nice b p A (fun y => (jham 1 u y).scale ε) := by
  refine .pi fun ⟨d,i⟩ => Nice.apply (f := fun y => ((jham 1 u y).scale ε).part d) ?_ i
  refine (((hu.pds hp d.list).const_smul (.refl (ε^d.order))).mono ?_).congr ?_
  · change ε^d.order * (A * p^d.order) ≲[b] A
    have he := he.pow d.order
    simp only [mul_pow, one_pow] at he
    fgrow [he]
  refine (hu.cd hp 2).mono fun h => funext fun y => ?_
  have hy : ContDiffAt ℝ 2 u y := h.contDiffAt
  rw [Jets.part_scale, jham_eq _ hy, one_pow, one_smul]

theorem Nice.ham (hu : Nice b 1 A u) :
    Nice b 1 A (jham 1 u) := by
  simpa only [Jets.scale_one] using hu.scaled_ham (ε := 1)
    (.of_forall one_ne_zero) (by fgrow [])

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem weight_single {k : ℕ} {f : Hy (V 4 → E)}
    (h : Nice b p A f) (he : ε ≲[b] 1) :
    Nice b p A (fun x => ε^k • f x) := by
  simpa only [one_pow, one_mul] using h.const_smul (he.pow k)

protected theorem Nice.weight₁ {f : Hy (V 4 → C1)}
    (h : Nice b p A f) (he : ε ≲[b] 1) :
    Nice b p A (fun y => weight₁ ε (f y)) :=
  .pi fun _ => weight_single (h.apply _) he

protected theorem Nice.weight₂ {f : Hy (V 4 → C2)}
    (h : Nice b p A f) (he : ε ≲[b] 1) :
    Nice b p A (fun y => weight₂ ε (f y)) :=
  .pi fun _ => .pi fun _ => weight_single ((h.apply _).apply _) he

variable [Freq] {F G : Hy Form}

theorem Moderate.ham (hu : Moderate u) : Moderate (jham 1 u) :=
  fun x => NiceAt.one_iff.mp (hu.nice.ham x)

theorem TReg.ham (hu : TReg u) : TReg (jham 1 u) :=
  { mod := hu.mod.ham, per := hu.per.mono fun h => Form.per_jham h _ }

theorem tiny_via_all_prices {r : Hy ℝ}
    (h : ∀ A : Hy ℝ, Tame A → r ≲ₛ A) : Tiny r := by
  intro hr
  have ht : Tame r := ⟨(h 1 .one).mono subpow_le_poly, hr⟩
  apply Freq.large
  fgrow [h (r / Freq.N) (ht.div Freq.tame), ht.nz]

theorem Fuzz.ham [PacketAPI] (h : u ≋ v) (hu : Moderate u) (hv : Moderate v) :
    jham 1 u ≋ jham 1 v := by
  refine Fuzz.sub_zero_iff.mp (Fuzz.zero_iff.mpr fun x =>
    tiny_via_all_prices fun A ha => ?_)
  have hc := (hu.sub hv).nice_of_tiny (b := subpow) (Fuzz.sub_zero_iff.mpr h) .one ha
  refine .trans (.of_ev_eq (.of_forall ?_)) (hc.ham.val x)
  intro
  rw [Pi.sub_apply, ← eq_sub_iff_add_eq.mpr
    ((jham_add _ (u-v) v x).symm.trans (by rw [sub_add_cancel]))]

variable [Later]

namespace D.Form.Good

theorem coeffL_mod (h : Good F) : Moderate F.coeffL :=
  fun _ => (NiceAt.one_iff.mp (h.coeffL _)).mono_budget subpow_le_poly

protected theorem lhs_mod (h : Good F) (hu : Moderate u) : Moderate (F.lhs u) := by
  simp only [show ∀ F : Form, ∀ u : V 4 → Ten K,
    F.lhs u = _ from fun _ _ => funext (lhs_apply _ _)]
  intro x
  simpa only [mul_one] using allJetAt_act₁ (h.coeffL_mod x) (hu.ham x)

theorem lhs_reg (h : Good F) (hu : TReg u) : TReg (F.lhs u) :=
  ⟨hu.per.mono (per_lhs _), h.lhs_mod hu.mod⟩

theorem coeffQ_mod (h : Good F) : Moderate F.coeffQ :=
  fun _ => (NiceAt.one_iff.mp (h.coeffQ _)).mono_budget subpow_le_poly

theorem quadOp_mod (h : Good F) (hu : Moderate u) (hv : Moderate v) :
    Moderate (F.quadOp u v) := by
  simp only [show ∀ F : Form, ∀ u v : V 4 → Ten K,
    F.quadOp u v = _ from fun _ _ _ => funext (quadOp_apply _ _ _)]
  intro x
  simpa only [mul_one] using allJetAt_act₂ (h.coeffQ_mod x) (hu.ham x) (hv.ham x)

theorem quadOp_reg (h : Good F) (hu : TReg u) (hv : TReg v) : TReg (F.quadOp u v) :=
  ⟨(hu.per.and hv.per).mono (fun h => per_quadOp _ h.1 h.2),
    h.quadOp_mod hu.mod hv.mod⟩

end D.Form.Good

namespace D.Form.Near

omit [Later] in
private theorem tiny_image {f g : Hy (V 4 → E)} (h : f ≋ g) (hf : Moderate f)
    {V : E → Ten K} (hv : ∀ z : Hy E, ‖z‖ ≲[poly] 1 → AllJetAt poly 1 V z)
    (x : Hy (SmoothBranching.V 4)) :
    Tiny (dist (V (f x)) (V (g x))) := by
  refine (h x).image_jet fun z hz => hv z ?_
  exact .trans (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (norm_le_norm_add_norm_sub' ..))) ((hf x).val.add
      (by simpa only [← dist_eq_norm] using hz.bound))

variable [PacketAPI]

protected theorem lhs (h : Near F G) (hf : Good F) (e : u ≋ u')
    (hu : Moderate u) (hu' : Moderate u') :
    F.lhs u ≋ G.lhs u' := by
  intro x
  simp only [lhs_apply]
  refine tiny_image ((h.coeffL hf).pair_pres (e.ham hu hu')) (hf.coeffL_mod.prodMk hu.ham)
    (V := fun z => act₁ z.1 z.2) ?_ x
  intro z hz
  have h := AllJetAt.id hz
  simpa only [mul_one] using allJetAt_act₁ h.fst h.snd

protected theorem quadOp (h : Near F G) (hf : Good F) (e : u ≋ u') (e' : v ≋ v')
    (hu : Moderate u) (hu' : Moderate u') (hv : Moderate v) (hv' : Moderate v') :
    F.quadOp u v ≋ G.quadOp u' v' := by
  intro x
  simp only [quadOp_apply]
  refine tiny_image ((h.coeffQ hf).pair_pres
    ((e.ham hu hu').pair_pres (e'.ham hv hv'))) (hf.coeffQ_mod.prodMk (hu.ham.prodMk hv.ham))
    (V := fun z => act₂ z.1 z.2.1 z.2.2) ?_ x
  intro z hz
  have h := AllJetAt.id hz
  simpa only [mul_one] using allJetAt_act₂ h.fst h.snd.fst h.snd.snd

end D.Form.Near

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat
