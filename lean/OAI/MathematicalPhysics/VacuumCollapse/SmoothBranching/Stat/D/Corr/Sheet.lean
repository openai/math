module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Corr.CorrAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignWave
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Corr.Scorebook.Stream
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.High.Ghost
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth

/-!
# Sheet symbols; completion of the corrected observable construction

V.D11. Symbol estimates on moving (level-two standard) patch
configurations. Construct the two right-hand patterns in the calculus
of `Stream` from a general smooth cosphere formula. The input field
is evaluated at the torus point itself, not its wrap: this is equivalent
on periodic inputs and convenient for local modeling.

Also gives the nominal estimates for the left operator.
The taper argument uses the non-vanishing of the fiber speed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Corr

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
namespace Scorebook
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open Micro Ultra _root_.Filter
open Render Stat.High Render.High Render.High.Chart Cyl
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed Micro.FastC
sb_fix_matrix

section

local notation "N" => Freq.N

/-! ## Estimates in and out of a chart -/

/-- A mask chosen before the frequency. -/
structure Badge (χ : Hy (V 4 → ℝ)) : Prop where
  mask : Ev (Mask χ)
  standard : Std 2 χ

/-- Inside the closed support. Here the wrap is harmless and we can
use cylinder smoothness at the position scale 1. Outside, the entire
term vanishes as a germ. -/
structure Lens (χ : Hy (V 4 → ℝ)) (y : Hy (V 4)) : Prop extends Badge χ where
  supp : Ev (wrap y ∈ tsupport χ)

variable {χ : Hy (V 4 → ℝ)} {y : Hy (V 4)}
variable {E F : Type}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma Badge.off (h : Badge χ) (hy : ¬ Lens χ y) :
    Ev (wrapFun χ =ᶠ[𝓝 y] 0) := by
  have : Ev (wrap y ∉ tsupport χ) := ev_not.mpr fun e => hy ⟨h, e⟩
  filter_upwards [h.mask, this] with _ h hy using
    mask_local h (notMem_tsupport_iff_eventuallyEq.mp hy)

lemma jet_sub_center (b : Budget) (x : Hy E) :
    AllJetAt b 1 (fun u => u - x) x := by
  simp only [sub_eq_neg_add]
  exact AllJetAt.comp_add_left (-x) (AllJetAt.id (by simp; ugrow []))

def Puncture := {x : V 4 | x ≠ 0}

namespace Lens

variable (h : Lens χ y)
include h

lemma halo : Halo 2 Puncture (wrap y) :=
  .of_compact_subset (h.standard.map tsupport)
    (h.mask.mono fun m => m.short.compact)
    (h.mask.mono fun m _ hx => (m.region hx).1) h.supp

lemma punctured : Ev (wrap y ≠ 0) :=
  h.halo.mem (isOpen_ne_fun continuous_id continuous_const)

lemma mask_jet : AllJetAt sharp 1 χ (wrap y) := by
  intro j
  have cd : Ev (ContDiff ℝ j χ) := h.mask.mono fun m =>
    m.smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  have : Halo 2 Set.univ (jnorm j χ (wrap y)) :=
    .of_compact_subset (h.standard.map fun f => jnorm j f '' tsupport f)
      ((h.mask.and cd).mono fun p => p.1.short.compact.image p.2.continuous_jnorm)
      (.of_forall fun _ => trivial) (h.supp.mono fun s => ⟨_, s, rfl⟩)
  refine ⟨cd.mono fun d => d.contDiffAt, ?_⟩
  simpa only [Real.norm_of_nonneg (jnorm_nonneg ..)] using this.bound

lemma wrap_jet : AllJetAt sharp 1 wrap y := by
  refine ((jet_sub_center sharp y).add (.const h.halo.bound)).congr ?_
  filter_upwards [h.supp, h.mask] with _ s m
  obtain ⟨k, hk⟩ := exists_wrap_grid y
  have hl : ‖y + grid k‖ < 1/2 := hk ▸ (m.region s).2.trans (by norm_num)
  filter_upwards [((continuous_id.add continuous_const).norm.tendsto y).eventually
    (gt_mem_nhds hl)] with u hu
  change ‖u + grid k‖ < _ at hu
  rw [← hk, ← wrap_grid u k, wrap_eq hu]
  abel

lemma radial : AllJetAt sharp 1 rad (wrap y) :=
  h.halo.allJetAt (fun _ hx => contDiffAt_rad hx)

lemma inverse : AllJetAt sharp 1 (fun u => (rad u)⁻¹) (wrap y) :=
  h.halo.allJetAt fun _ hx => (contDiffAt_rad hx).inv (rad_eq_zero.not.mpr hx)

lemma nice {b : Budget} (hb : sharp ≤ b) {f : Hy (V 4 → E)} {r : Hy ℝ}
    (hf : CNice b 1 r f) : AllJetAt b r f (wrap y) := by
  have hl : (rad (wrap y))⁻¹ ≲[b] 1 := by
    have := (h.inverse.mono_budget hb).val
    ugrow [this]
  have k := (jet_sub_center b (wrap y)).const_smul hl
  simp only [mul_one] at k
  refine (k.comp_left ((hf.at_pt h.punctured).congr_point
    (.of_forall (by intro; simp)))).congr ?_
  exact h.punctured.mono fun hx => .of_forall fun u => by
    simp [smul_inv_smul₀ (rad_eq_zero.not.mpr hx)]

end Lens

variable {P : Hy Page}

lemma met_eq (hp : Suitable P) : Ev (P.met = P.g) :=
  hp.zero.mono fun h => by simp [Page.met, h]

lemma met_jet (h : Lens χ y) (hp : Suitable P) :
    AllJetAt sharp 1 P.met (wrap y) :=
  (h.nice le_rfl hp.g).congr ((met_eq hp).mono fun e => e ▸ .rfl)

def Sections := {g : T | Sliced (EAlg.mat g)}

lemma section_det {g : T} (hg : g ∈ Sections) : (EAlg.mat g).det ≠ 0 :=
  (show Sliced _ from hg).det_ne

lemma met_section (hp : Suitable P) {x : Hy (V 4)} (hx : Ev (x ≠ 0)) :
    Halo 2 Sections (P.met x) :=
  (hp.metric hx).congr ((met_eq hp).mono fun e => congrFun e.symm _)

/-! ## Position coefficients -/

lemma Badge.scarf (h : Badge χ) {f : Hy (V 4 → E)}
    (k : Lens χ y → AllJetAt sharp 1 f (wrap y)) :
    AllJetAt sharp 1 (fun y => χ (wrap y) • f (wrap y)) y := by
  by_cases hy : Lens χ y
  · simpa only [mul_one] using! hy.wrap_jet.comp_left (hy.mask_jet.smul (k hy))
  · exact AllJetAt.zero.congr ((h.off hy).mono fun e => e.mono fun w (hw : χ (wrap w) = 0) =>
      by simp [hw])

lemma Badge.stage (h : Badge χ) (y : Hy (V 4)) :
    AllJetAt sharp 1 (wrapFun χ) y := by
  simpa only [smul_eq_mul, mul_one] using! h.scarf (y := y) (f := fun _ => (1:ℝ))
    (fun _ => .const (by simp; ugrow []))

lemma Badge.normal [Freq] [Later] (h : Badge χ) :
    Normal 0 (fun z => χ (wrap z.1)) :=
  .position le_rfl (fun _ => .of_forall (tPer_wrapFun _))
    fun y j _ => (h.stage y j).mono_budget sharp_le

lemma coeffA_jet (h : Lens χ y) (hp : Suitable P) (i j) :
    AllJetAt sharp 1 (fun x => P.coeffA x i j) (wrap y) := by
  have hx := h.punctured
  exact ((((met_jet h hp).prodMk (h.nice le_rfl hp.block)).comp_left
    (((met_section hp hx).prod (hp.blockPos hx)).allJetAt fun _ hr =>
      Gravity.linA_cd contDiffAt_fst contDiffAt_snd (section_det hr.1))).apply i).apply j

lemma rj_jet (h : Lens χ y) {f : Hy (V 4 → E)}
    (hf : AllJetAt sharp 1 f (wrap y)) :
    AllJetAt sharp 1 (rj1 f) (wrap y) := by
  refine hf.prodMk ?_
  have hg : AllJetAt sharp 1 (grad f) (wrap y) := .pi fun i => hf.pd i
  simpa only [mul_one] using! h.radial.smul hg

lemma coeffB_jet (h : Lens χ y) (hp : Suitable P) (i) :
    AllJetAt sharp 1 (fun x => P.coeffB x i) (wrap y) := by
  have hg := rj_jet h (h.nice le_rfl hp.g)
  have hb := rj_jet h (h.nice le_rfl hp.block)
  have hg' := (Halo.univ_of_norm hg.val).preimage (fun _ _ => continuousAt_fst)
    (hp.metric h.punctured)
  refine (((hg.prodMk hb).comp_left ((hg'.prod (Halo.univ_of_norm hb.val)).allJetAt fun _ hr =>
    Gravity.linB_cd contDiffAt_fst contDiffAt_snd (section_det hr.1))).apply i).congr ?_
  filter_upwards [hp.noReplace] with _ hr
  simp only [Page.coeffB, hr]
  exact .rfl

/-- A smooth periodic field (all fixed orders), with macroscopic estimates. -/
structure Stage (f : Hy (V 4 → E)) : Prop where
  per : Ev (TPer f)
  jet (y : Hy (V 4)) : AllJetAt sharp 1 f y

lemma Stage.grade {f : Hy (V 4 → E)} (h : Stage f) (j : ℕ) :
    UnitGrade sharp j 0 (fun z => f z.1) := by
  have cd : Ev (∀ y, ContDiffAt ℝ j f y) := ev_forall.mpr fun y => (h.jet y j).cd
  refine ⟨(h.per.and cd).mono fun p => .space p.1 (contDiff_iff_contDiffAt.mpr p.2), ?_⟩
  exact fun z _ => (h.jet z.1).comp_centered (jet_sub_center _ z).fst j

lemma Stage.normal [Freq] [Later] {f : Hy (V 4 → E)} (h : Stage f) :
    Normal 0 (fun z => f z.1) :=
  .position le_rfl (fun _ => h.per) fun y j _ => (h.jet y j).mono_budget sharp_le

variable {c : Hy Config}

lemma outer (hc : Std 2 c) : Badge (coat c.w) :=
  ⟨.of_forall (mask_coat _), by ustd [hc]⟩

lemma outer_pd (hc : Std 2 c) (i) : Badge (pd i (coat c.w)) :=
  ⟨.of_forall ((mask_coat _).pd i), by ustd [hc]⟩

lemma guard_badge (hc : Std 2 c) : Badge (η c.w) :=
  ⟨.of_forall (mask_η _), by ustd [hc]⟩

lemma stageA (hc : Std 2 c) (hp : Suitable P) (i j) :
    Stage ((P.diff c).a i j) where
  per := .of_forall (by intro _ y k; simp only [Page.diff, wrap_grid])
  jet _ := (outer hc).scarf fun h => coeffA_jet h hp _ _

lemma stageB (hc : Std 2 c) (hp : Suitable P) (j) :
    Stage ((P.diff c).b j) where
  per := .of_forall (by intro _ y k; simp only [Page.diff, wrap_grid])
  jet y := by
    simp only [Page.diff, div_eq_mul_inv, ← smul_smul]
    refine AllJetAt.add ((outer hc).scarf
      (f := fun x => (rad x)⁻¹ • P.coeffB x j) fun h => ?_) (AllJetAt.sum fun i _ =>
      (outer_pd hc i).scarf fun h => coeffA_jet h hp _ _)
    simpa only [mul_one] using! h.inverse.smul (coeffB_jet h hp _)

theorem nominal_left [Freq] [Later] [QuantAPI] [SignCompareAPI] [SignSymbolAPI]
    (hc : Std 2 c) (hs : ∃ st : Stencil 4, Ev (c.stencil = st)) (hp : Suitable P) :
    Lead 2 (P.L c 0) (ell P c) := by
  have hn : Normal 2 (ell P c) :=
    (SymOn.sum_apply fun i _ => .sum_apply fun j _ =>
      ((SymOn.mul (normal_coord i) (normal_coord j)).smul
        (stageA hc hp i j).normal).cong_order (by ring)).map cpx
  refine ⟨hn, weyl_error hn (Page.nominalL ⟨hs, ?_⟩ (fun i j => ?_) (fun i => ?_))⟩
  · exact .const _
  · simpa using space_tor (((stageA hc hp i j).grade 50000).mono_budget sharp_le)
  · simpa using space_tor (((stageB hc hp i).grade 50000).mono_budget sharp_le)

/-! ## Local Taylor estimates -/

variable {s : Set E} {φ : E → F}

def Acoustic (s : Set E) (φ : E → F) : Prop :=
  ∀ x ∈ s, ContDiffAt ℝ ∞ φ x

def both (s : Set E) := (fun x => (x, x)) '' s

lemma acoustic_chord (h : Acoustic s φ) :
    Acoustic (both s) (SmoothBranching.chord φ) := by
  rintro _ ⟨x, hx, rfl⟩
  apply contDiffAt_chord _ (by simp)
  simpa using h x hx

variable {z : Hy (PS 4)} {l r : Hy ℝ} {j : ℕ}

section
variable [Freq]

/-- Modeling at the phase-space point z, through j jets,
spatial step l and frequency step λ. Value in a halo allows
smooth postcomposition; when taking Taylor differences use that
the pair lies in the joint halo of the diagonal. -/
structure Room (z : Hy (PS 4)) (l : Hy ℝ) (j : ℕ) (s : Set E) (a : Hy (PS 4 → E)) : Prop where
  halo : Halo 2 s (a z)
  box : Box z l j 1 a

variable {a a' : Hy (PS 4 → E)}

lemma Box.prod {b : Hy (PS 4 → F)} (ha : Box z l j r a) (hb : Box z l j r b) :
    Box z l j r (fun w => (a w, b w)) :=
  ha.jet.prodMk hb.jet

namespace Room

lemma diag (h : Room z l j s a) :
    Room z l j (both s) (fun w => (a w, a w)) :=
  ⟨h.halo.map (fun _ _ => continuousAt_id.prodMk continuousAt_id)
    (fun x hx => ⟨x, hx, rfl⟩), h.box.prod h.box⟩

variable [Later]

lemma post (h : Room z l j s a) (hf : Acoustic s φ) :
    Box z l j 1 (fun w => φ (a w)) :=
  h.box.jet.comp_left (by simpa [zoom_zero] using
    ((h.halo.allJetAt hf j).mono_budget sharp_le)) (.const j)

lemma move (h : Room z l j s a') (hd : Box z l j r (a - a')) (hr : r ≺ₛ 1) :
    Room z l j s a where
  halo := h.halo.perturb_norm (fun k => hr ((k.mono sharp_le).trans hd.val))
  box := by
    simpa only [Pi.sub_apply, sub_add_cancel] using (hd.mono hr.bound).add h.box

lemma pair (h : Room z l j s a') (hd : Box z l j r (a - a')) (hr : r ≺ₛ 1) :
    Room z l j (both s) (fun w => (a w, a' w)) := by
  refine h.diag.move ?_ hr
  simp only [Pi.sub_def, Prod.mk_sub_mk, sub_self]
  exact hd.prod .zero

variable [CompleteSpace F]

omit [Later] in
lemma germ {p : Hy (PS 4 → E × E)} (h : Room z l j (both s) p) (hf : Acoustic s φ) :
    Ev (∀ᶠ u : PS 4 in 𝓝 0,
      let q := p (zoom l (brk z.2) z u)
      SmoothBranching.chord φ q (q.1 - q.2) = φ q.1 - φ q.2) := by
  let A (q : E × E) := SmoothBranching.chord φ q (q.1 - q.2) = φ q.1 - φ q.2
  have he : Ev (∀ᶠ q in 𝓝 (p z), A q) := by
    refine h.halo.ev (p := fun x => ∀ᶠ q in 𝓝 x, A q) ?_
    rintro _ ⟨x, hx, rfl⟩
    apply eventually_eventually_nhds.mpr
    apply eventually_chord_apply_sub
    simpa using (hf x hx).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
  filter_upwards [he, h.box.jet.cd] with _ he hd
  exact hd.continuousAt.eventually (by simpa [zoom_zero] using he)

lemma lip (ha : Room z l j s a) (ha' : Room z l j s a') (hf : Acoustic s φ)
    (hd : Box z l j r (a - a')) :
    Box z l j r (fun w => φ (a w) - φ (a' w)) := by
  by_cases hr : 1 ≲ₛ r
  · exact ((ha.post hf).sub (ha'.post hf)).mono hr
  · have p := ha'.pair hd hr
    exact ((((p.post (acoustic_chord hf)).clm hd).mono (by ugrow [])).jet.congr
      ((p.germ hf).mono fun e => e.mono fun _ e => e.symm))

lemma taylor (h : Room z l j s a') (hf : Acoustic s φ) (hd : Box z l j r (a-a'))
    (hr : r ≺ₛ 1) :
    Box z l j (r^2) (fun w =>
      φ (a w) - φ (a' w) - fderiv ℝ φ (a' w) (a w - a' w)) := by
  have p := h.pair hd hr
  simp only [sq]
  refine ((p.lip h.diag (acoustic_chord hf) ?_).clm hd).jet.congr ?_
  · simp only [Pi.sub_def, Prod.mk_sub_mk, sub_self]
    exact hd.prod .zero
  filter_upwards [p.germ hf] with _ e
  filter_upwards [e] with u e
  dsimp only at e
  simp only [Function.comp_apply, sub_apply, chord_diag, Pi.sub_apply, e]

end Room
end

/-! ## Frequency frame -/

section
variable [Freq] {m : ℝ}

lemma Box.unzoom {a : Hy (PS 4 → E)} (h : Box z 1 j r a) :
    JetAt subpow j r a z := by
  let f : Hy (PS 4 → PS 4) := fun w => ((w-z).1, (brk z.2)⁻¹ • (w-z).2)
  have hb : (brk z.2)⁻¹ ≲ₛ 1 := by ugrow [one_bound_brk (b := subpow) z.2]
  have k := jet_sub_center subpow z j
  have g : JetAt subpow j 1 f z :=
    k.fst.prodMk (by simpa only [mul_one] using k.snd.const_smul hb)
  refine (g.comp_left (h.jet.congr_point (.of_forall (by intro; simp [f]; rfl))) (.const j)).congr ?_
  exact .of_forall (.of_forall fun w => by simp [zoom, f, smul_inv_smul₀ (brk_pos _).ne'])

lemma Box.space {f : Hy (V 4 → E)} (h : JetAt subpow j r f z.1) (hl : l ≲ₛ 1) :
    Box z l j r (fun w => f w.1) := by
  let g : Hy (PS 4 → V 4) := fun u => z.1 + l • u.1
  have he : Ev (z.1 = g 0) := .of_forall (by simp [g])
  refine (h.congr_point he).comp_centered ?_ (.const j)
  have k : JetAt subpow j 1 (fun u : PS 4 => u) 0 := .id (by simp; ugrow [])
  simpa [g] using k.fst.const_smul hl

/-- Frequency at or above unit times any bounded spatial step. -/
structure Frame (z : Hy (PS 4)) (l : Hy ℝ) : Prop where
  scale : l ≲ₛ 1
  radius : Ev (1 ≤ rad z.2)

namespace Frame

variable (h : Frame z l)
include h

lemma nonzero : Ev (z.2 ≠ 0) := h.radius.mono fun hr => rad_pos_iff.mp (one_pos.trans_le hr)

lemma graded {a : Hy (PS 4 → E)} (ha : UnitGrade subpow j m a) :
    Box z l j (brk z.2 ^ m) a :=
  ha.phase.zoom_at (z := z) (.of_le (.of_forall zero_le_one) h.radius)
    le_rfl (.of_forall (zoom_zero ..)) (by simpa using h.scale)
    (by simp only [Real.rpow_one]; exact .rfl)

lemma halo : Halo 2 Puncture (dir z.2) :=
  (Halo.of_isCompact (isCompact_rad_eq 1) (h.nonzero.mono (fun he => rad_dir he))).mono
    fun _ (hr : rad _ = 1) => rad_pos_iff.mp (hr.symm ▸ one_pos)

lemma direction (j) : Room z l j Puncture (fun w => dir w.2) where
  halo := h.halo
  box := by
    have hc : HClass j 0 (fun w : PS 4 => dir w.2) :=
      ⟨fun hz => (contDiffAt_dir hz).comp _ contDiffAt_snd,
        fun _ _ hr => by simp [dilPhase, dir_smul hr], fun _ _ => rfl⟩
    simpa using h.graded (.of_hClass hc)

lemma grade_at_cos {a : Hy (PS 4 → E)} (hr : Ev (rad z.2 = 1)) (hb : Box z 1 j (brk z.2 ^ m) a) :
    JetAt subpow j 1 a z := by
  refine hb.unzoom.mono ((Micro.rad_brk_pow (.of_le (.of_forall zero_le_one) h.radius) m).2.trans ?_)
  exact .of_ev_eq (hr.mono fun hr => by rw [hr, Real.one_rpow])

end Frame
end

/-! ## The sheet -/

namespace Sheet

abbrev X := T × Block × V 4
def venue : Set X := Sections ×ˢ {b | b.Pos} ×ˢ Puncture

def seat (P : Page) (k : V 4 → T) (z : PS 4) : X :=
  (P.met (wrap z.1) + k z.1, P.b (wrap z.1), dir z.2)

def mass (m : ℝ) (χ : V 4 → ℝ) (z : PS 4) :=
  χ (wrap z.1) * freqRad m z

/-- Homogeneous version. -/
def raw (m : ℝ) (χ : V 4 → ℝ) (F : X → E) (P : Page) (k : V 4 → T) (z : PS 4) :=
  mass m χ z • F (seat P k z)

/-- Trimmed version. -/
def plate (m : ℝ) (χ : V 4 → ℝ) (F : X → E) (P : Page) (k : V 4 → T) (z : PS 4) :=
  trim z.2 • raw m χ F P k z

/-- Model of the actual increment, over a page. -/
def riff (m : ℝ) (χ : V 4 → ℝ) (F : X → E) (P : Page) (k : V 4 → T) :=
  plate m χ F P k - plate m χ F P 0

def up : T →L[ℝ] X := .inl ..

def diff (F : X → E) (x : X) := (fderiv ℝ F x).comp up

lemma diff_acoustic {f : X → E} (hf : Acoustic venue f) : Acoustic venue (diff f) :=
  fun x hx => ((hf x hx).fderiv_right (by simp)).clm_comp contDiffAt_const

lemma seat_sub (P : Page) (k : V 4 → T) (z : PS 4) :
    seat P k z - seat P 0 z = up (k z.1) := by simp [seat, up]

variable [Freq] [Later] {f : X → E} {m : ℝ}

lemma mass_box (b : Frame z l) (h : Badge χ)
    {a : Hy (PS 4 → E)} (ha : Lens χ z.1 → Box z l j r a) :
    Box z l j (r * brk z.2 ^ m) (fun w => mass m χ w • a w) := by
  by_cases hw : Lens χ z.1
  · exact (((h.normal.box z b.scale j).smul (b.graded (.freqRad m))).smul (ha hw)).mono
      (by simp only [Real.rpow_zero, one_mul]; ugrow [])
  · refine Box.zero.congr ((h.off hw).mono fun e => ?_)
    filter_upwards [e.comp_tendsto continuousAt_fst] with w (hw : χ (wrap w.1) = 0)
    simp [mass, hw]

lemma home (b : Frame z l) (h : Lens χ z.1) (hp : Suitable P) (j) :
    Room z l j venue (seat P 0) := by
  unfold seat
  simp only [Pi.zero_apply, add_zero]
  refine ⟨(met_section hp h.punctured).prod ((hp.blockPos h.punctured).prod b.halo),
    .prod (.space (f := wrapFun P.met) ?_ b.scale)
      (.prod (.space (f := wrapFun P.b) ?_ b.scale) (b.direction j).box)⟩
  · exact (h.wrap_jet.comp_left (met_jet h hp) j).mono_budget sharp_le
  · exact (h.wrap_jet.comp_left (h.nice le_rfl hp.block) j).mono_budget sharp_le

lemma raw_base (m) (b : Frame z l) (h : Badge χ) (hp : Suitable P)
    (hf : Acoustic venue f) (j) :
    Box z l j (brk z.2 ^ m) (raw m χ f P 0) := by
  simpa only [one_mul] using! mass_box (m := m) b h (fun hw => (home b hw hp j).post hf)

section
omit [Freq] [Later]

lemma raw_deck (P : Page) {k : V 4 → T} (hk : TPer k) (z : PS 4) (i : Λ 4)
    (χ : V 4 → ℝ) :
    raw m χ f P k (deckPhase i z) = raw m χ f P k z := by
  simp only [raw, mass, freqRad, seat, deckPhase, wrap_grid, hk z.1 i]

lemma raw_dil (P : Page) (k : V 4 → T) {z : PS 4} (hz : z.2 ≠ 0)
    {r : ℝ} (hr : 0 < r) (χ : V 4 → ℝ) :
    raw m χ f P k (dilPhase r z) = r ^ m • raw m χ f P k z := by
  rw [raw, raw, mass, mass, (HClass.freqRad (k := 0) m).dil hz hr, smul_smul, smul_eq_mul]
  dsimp only [seat, dilPhase]
  rw [dir_smul hr, mul_left_comm]

lemma raw_class (P : Page) (χ : V 4 → ℝ)
    (h : ∀ z, rad z.2 = 1 → ContDiffAt ℝ j (raw m χ f P 0) z) :
    HClass j m (raw m χ f P 0) where
  deck _ := fun i => raw_deck P (fun _ _ => rfl) _ i _
  dil hz _ hr := raw_dil P 0 hz hr _
  cd {z} hz := by
    let r := (rad z.2)⁻¹
    have hr := rad_pos_iff.mpr hz
    have hs : 0 < r := inv_pos_of_pos hr
    have hd : ContDiffAt ℝ j (dilPhase r) z :=
      contDiffAt_fst.prodMk (contDiffAt_snd.const_smul r)
    have hu : rad (dilPhase r z).2 = 1 := by
      simp [dilPhase, r, rad_smul, abs_of_pos hr, hr.ne']
    refine ((((h _ hu).comp z hd).const_smul ((r^m)⁻¹)).congr_of_eventuallyEq ?_)
    filter_upwards [continuousAt_snd.eventually_ne hz] with u hu
    simp only [Function.comp_apply, raw_dil P 0 hu hs,
      inv_smul_smul₀ (Real.rpow_pos_of_pos hs m).ne']

end

/-- Control on the cosphere (then also as symbols). -/
lemma grade (m) (h : Badge χ) (hp : Suitable P)
    (hf : Acoustic venue f) (j) :
    UnitGrade subpow j m (raw m χ f P 0) := by
  have hu (z : Hy (PS 4)) (hz : Ev (rad z.2 = 1)) :
      JetAt subpow j 1 (raw m χ f P 0) z :=
    let b : Frame z 1 := ⟨.rfl, hz.mono fun h => h.ge⟩
    b.grade_at_cos hz (raw_base m b h hp hf j)
  refine ⟨?_, hu⟩
  have hd : Ev (∀ z, rad z.2 = 1 → ContDiffAt ℝ j (raw m χ f P 0) z) :=
    ev_forall.mpr fun z => ev_imp.mpr fun hz => (hu z hz).cd
  exact hd.mono fun hd => raw_class P χ hd

lemma normal (m) (h : Badge χ) (hp : Suitable P)
    (hf : Acoustic venue f) :
    Normal m (plate m χ f P 0) :=
  extend (grade m h hp hf)

lemma stamped (m) (b : Frame z l) (h : Badge χ)
    {a : Hy (PS 4 → E)} (ha : Lens χ z.1 → Box z l j r a) :
    Box z l j (r * brk z.2 ^ m) (fun w => trim w.2 • mass m χ w • a w) := by
  simpa only [Real.rpow_zero, one_mul] using!
    (Normal.box symb_trim z b.scale j).smul (mass_box (m := m) b h ha)

variable {P' : Hy Page} {k k' : Hy (V 4 → T)}

omit [Later] in
lemma lift (P : Hy Page) (hk : Box z l j r (fun w => k w.1)) :
    Box z l j r (seat P k - seat P 0) := by
  simp only [Pi.sub_def, seat_sub]
  exact hk.map up

lemma visit (b : Frame z l) (h : Lens χ z.1) (hp : Suitable P)
    (hk : Box z l j N⁻¹ (fun w => k w.1)) :
    Room z l j venue (seat P k) :=
  (home b h hp j).move (lift P hk) inv_small

lemma distance (b : Frame z l) (h : Lens χ z.1) (hp : Suitable P) (hp' : Suitable P')
    (hg : CNice subpow 1 r (P.g - P'.g)) (hb : CNice subpow 1 r (P.b - P'.b))
    (hd : Box z l j r (fun w => k w.1 - k' w.1)) :
    Box z l j r (seat P k - seat P' k') := by
  simp only [Pi.sub_def, seat, Prod.mk_sub_mk, sub_self, add_sub_add_comm]
  have s := h.wrap_jet.mono_budget sharp_le
  have ag := Box.space (z := z) (s.comp_left (h.nice sharp_le hg) j) b.scale
  have ab := Box.space (z := z) (s.comp_left (h.nice sharp_le hb) j) b.scale
  refine .prod (.add (ag.congr ?_) hd) (ab.prod .zero)
  filter_upwards [met_eq hp, met_eq hp'] with _ h₁ h₂
  simp only [h₁, h₂]
  exact .rfl

variable [CompleteSpace E]

lemma plate_lip (m) (b : Frame z l) (h : Badge χ) (hf : Acoustic venue f)
    (hp : Suitable P) (hp' : Suitable P')
    (hg : CNice subpow 1 r (P.g - P'.g)) (hb : CNice subpow 1 r (P.b - P'.b))
    (hk : Box z l j N⁻¹ (fun w => k w.1))
    (hk' : Box z l j N⁻¹ (fun w => k' w.1))
    (hd : Box z l j r (fun w => k w.1 - k' w.1)) :
    Box z l j (r * brk z.2 ^ m) (fun w => plate m χ f P k w - plate m χ f P' k' w) := by
  simpa only [smul_sub] using! stamped m b h (fun hw =>
    (visit b hw hp hk).lip (visit b hw hp' hk') hf (distance b hw hp hp' hg hb hd))

lemma taylor (m) (b : Frame z l) (h : Badge χ) (hf : Acoustic venue f)
    (hp : Suitable P) (hk : Box z l j N⁻¹ (fun w => k w.1)) :
    Box z l j ((N⁻¹)^2 * brk z.2 ^ m)
      (fun w => riff m χ f P k w - plate m χ (diff f) P 0 w (k w.1)) := by
  simpa only [smul_sub, seat_sub] using! stamped m b h (fun hw =>
    (home b hw hp j).taylor hf (lift P hk) inv_small)

variable [Tone]

omit [Later] in
lemma centered (hz : Active z) (hl : l ≲ₛ 1) : Frame z l :=
  ⟨hl, (rad_gt_high hz.high 1).mono fun h => h.le⟩

lemma close (m) (h : Badge χ) (hf : Acoustic venue f)
    (hp : Suitable P) (hp' : Suitable P')
    (hg : CNice subpow 1 r (P.g - P'.g)) (hb : CNice subpow 1 r (P.b - P'.b)) :
    Close m r (riff m χ f P) (riff m χ f P') := by
  intro z hz l hl j k k' hk hk' hd
  have b := centered hz hl
  refine ((plate_lip m b h hf hp hp' hg hb hk hk' hd).sub
    (plate_lip (k := 0) (k' := 0) m b h hf hp hp' hg hb .zero .zero ?_)).congr
      (.of_forall (.of_forall fun _ => sub_sub_sub_comm _ _ _ _))
  simp only [sub_self]; exact .zero

/-- Taylor and difference estimates certified. The linearization
is built by the same formula as the nominal residue or characteristic,
with the corresponding differentiated fiber function. -/
lemma pattern (m) (h : Badge χ) (hf : Acoustic venue f) (hp : Suitable P) :
    Pattern m (riff m χ f P) (plate m χ (diff f) P 0) where
  per {k} hk := by
    refine hk.mono fun hk ξ y i => ?_
    let z := (y, ξ)
    change trim ξ • raw m χ f P k (deckPhase i z) -
      trim ξ • raw m χ f P 0 (deckPhase i z) = _
    rw [raw_deck _ hk, raw_deck _ (fun _ _ => rfl)]
    rfl
  zero := .of_forall (sub_self _)
  close r := by
    apply close m h hf hp hp
    all_goals simp only [sub_self]; exact ⟨.of_forall rfl, fun _ _ => .zero⟩
  normal := normal m h hp (diff_acoustic hf)
  taylor {_} hz {_} hl {_ _} hk := taylor m (centered hz hl) h hf hp hk

end Sheet
end

/-! ## Choice of sheets and characteristic identity -/

open Sheet

def res (x : Sheet.X) := Fiber.residue x.1 x.2.1 x.2.2

def char (x : Sheet.X) := EAlg.quadChar x.1 x.2.2

lemma res_ok : Acoustic venue res := by
  intro x hx
  have hv := Fiber.valid (show Sliced _ from hx.1).toLorentz hx.2.1
  exact Fiber.residue_cd contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd hv.toDomain hx.2.2

lemma char_ok : Acoustic venue char :=
  fun _ hx => EAlg.quadChar_cd contDiffAt_fst contDiffAt_snd.snd (section_det hx.1)

def sap (c : Config) : V 4 → ℝ := ν c.w * rad

lemma sap_badge {c : Hy Config} (hc : Std 2 c) : Badge (sap c) :=
  ⟨.of_forall ((mask_ν _).mul_rad), hc.map sap⟩

def retune (P : Page) (k : Tensor) : Page := { P with h := P.h + k }

lemma retune_met (P : Page) (k : Tensor) (x : V 4) :
    (retune P k).met x = P.met x + k x := (add_assoc ..).symm

lemma retune_zero (P : Page) : retune P 0 = P := by simp [retune]

lemma wrapped {E : Type} {k : V 4 → E} (hk : TPer k) (y : V 4) : k (wrap y) = k y := by
  obtain ⟨i, hi⟩ := exists_wrap_grid y
  rw [← hi, hk]

section
variable (P : Page) (c : Config) {k : Tensor}

lemma raw_res (hk : TPer k) :
    raw (-1) (sap c) res P k = (retune P k).v c := by
  funext z
  simp only [Page.v, shell, smul_smul, retune_met, wrapped hk, raw, res, seat, mass, sap, Pi.mul_apply]
  rw [mul_right_comm]; rfl

lemma raw_char (hk : TPer k) :
    raw 1 (sap c) char P k = (retune P k).p c := by
  funext z
  simp only [Page.p, shell, smul_eq_mul, ← mul_assoc, retune_met, wrapped hk, raw, char,
    seat, mass, sap, Pi.mul_apply]
  rw [mul_right_comm (ν _ _)]

lemma plate_res (hk : TPer k) :
    plate (-1) (sap c) res P k = vee (retune P k) c := by
  funext z; rw [vee, plate, raw_res _ _ hk]

lemma plate_char (hk : TPer k) :
    plate 1 (sap c) char P k = scalar (retune P k) c := by
  funext z; rw [scalar, plate, raw_char _ _ hk]

lemma v_eq : P.v c = raw (-1) (sap c) res P 0 := by
  rw [raw_res _ _ (fun _ _ => rfl), retune_zero]

lemma p_eq : P.p c = raw 1 (sap c) char P 0 := by
  rw [raw_char _ _ (fun _ _ => rfl), retune_zero]

lemma vee_eq : vee P c = plate (-1) (sap c) res P 0 := by
  rw [plate_res _ _ (fun _ _ => rfl), retune_zero]

lemma scalar_eq : scalar P c = plate 1 (sap c) char P 0 := by
  rw [plate_char _ _ (fun _ _ => rfl), retune_zero]

lemma curtain_plate (k : Tensor) :
    curtain c * plate (-1) (sap c) res P k = plate (-1) (sap c) res P k := by
  funext z
  by_cases h : ν c.w (wrap z.1) = 0
  · simp [plate, raw, mass, sap, h]
  · have e : η c.w (wrap z.1) = 1 := (η_on_ν (subset_tsupport _ h)).self_of_nhds
    simp [curtain, e]

lemma characteristic (ha : P.Aligned) :
    ell P c * vee P c = eye (scalar P c) := by
  funext z
  by_cases hz : z.2 = 0
  · simp [vee, scalar, trim_zero (show rad z.2 ≤ 1 by simp [hz]), eye]
  · simp only [Pi.mul_apply, ell, vee, Matrix.mul_smul, Page.product ha hz,
      scalar, eye, smul_smul, smul_eq_mul]

lemma active_ell (K : Ink) (h : Compatible P c K) (hp : ∀ i j, TPer (K.a i j))
    (z : PS 4) (hw : ν c.w (wrap z.1) ≠ 0) :
    ell P c z + ma (bundleA K) z = ell (retune P K.h) c z := by
  have hm : coat c.w (wrap z.1) = 1 := (coat_on_γ (in_supp_of_one (γ_on_η
    (in_supp_of_one (η_on_ν (subset_tsupport _ hw)))))).self_of_nhds
  simp only [ell, DiffOp.top, DiffOp.princ, ma, Page.diff, hm, one_smul, bundleA, ← map_add,
    ← Finset.sum_add_distrib, ← smul_add]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  rw [← wrapped (hp i j), h _ hw, add_sub_cancel]
  simp only [Page.coeffA, retune_met]
  rfl

lemma characteristic_delta (K : Ink) (h : Compatible P c K) (hp : ∀ i j, TPer (K.a i j))
    (hk : TPer K.h) (ha : P.Aligned) (ha' : (retune P K.h).Aligned) :
    let d := riff (-1) (sap c) res P K.h
    let g := riff 1 (sap c) char P K.h
    ell P c * d + ma (bundleA K) * vee P c + ma (bundleA K) * d = eye g := by
  have e : (ell P c + ma (bundleA K)) * vee (retune P K.h) c = eye (scalar (retune P K.h) c) := by
    rw [← characteristic _ _ ha']
    funext z
    by_cases hw : ν c.w (wrap z.1) = 0
    · simp [vee, Page.v, shell, hw]
    · simp only [Pi.mul_apply, Pi.add_apply, active_ell P c K h hp z hw]
  dsimp only [riff]
  rw [← vee_eq, ← scalar_eq, plate_res _ _ hk, plate_char _ _ hk]
  rw [mul_sub, mul_sub]
  have r : eye (scalar (retune P K.h) c - scalar P c) =
      eye (I := Pol) (scalar (retune P K.h) c) - eye (scalar P c) := by
    funext; simp [eye, sub_smul]
  rw [r, ← e, ← characteristic _ _ ha, add_mul]
  abel

end

variable {P : Hy Page} {c : Hy Config}

lemma aligned (hp : Suitable P) : Ev P.Aligned := by
  filter_upwards [met_eq hp, hp.good, hp.pos] with _ hm hg hb x hx
  rw [hm]
  exact Fiber.valid (hg x hx).toLorentz (hb hx)

lemma retuned [Freq] [Later] (hp : Suitable P) {K : Hy Ink} (hk : Prepared c P K) :
    Ev (retune P K.h).Aligned := by
  unfold Page.Aligned
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  have h : Halo 2 Sections ((retune P K.h).met x) := by
    refine (met_section hp hx).perturb_norm fun hi => inv_small ((hi.mono sharp_le).trans ?_)
    simpa only [retune_met, add_sub_cancel_left, mul_one] using hk.bound.h.val x
  have hl : Ev (Lorentz (EAlg.mat ((retune P K.h).met x))) :=
    h.ev (p := fun g => Lorentz (EAlg.mat g)) fun _ hg =>
      EAlg.mat.continuous.continuousAt.eventually_lorentz (show Sliced _ from hg).toLorentz
        (.of_forall EAlg.isSymm_mat)
  filter_upwards [hl, hp.pos, hx] with _ hl hb hx using Fiber.valid hl (hb hx)

/-! ## Non-vanishing fiber speed

At high frequency, componentwise velocity is
`sap • gradFiber (met ...) (dir ξ)`. Away from zero on a sliced metric,
the fiber gradient of `quadChar/rad` never vanishes. Indeed a zero gradient
would force the value to vanish (radial derivative) and then also
the gradient of `quadChar` to vanish.
-/

def height (g : T) (ξ : V 4) := EAlg.quadChar g ξ / rad ξ

def gradFiber (g : T) (ξ : V 4) : V 4 :=
  fun i => pd i (height g) ξ

lemma height_smooth {x : T × V 4} (hx : x ∈ Sections ×ˢ Puncture) :
    ContDiffAt ℝ ∞ (Function.uncurry height) x :=
  (EAlg.quadChar_cd contDiffAt_fst contDiffAt_snd (section_det hx.1)).div
    ((contDiffAt_rad hx.2).comp (f := Prod.snd) x contDiffAt_snd)
    (rad_eq_zero.not.mpr hx.2)

lemma gradFiber_ca {x : T × V 4} (hx : x ∈ Sections ×ˢ Puncture) :
    ContinuousAt (Function.uncurry gradFiber) x := by
  let f : T × V 4 → V 4 → ℝ := fun y => height y.1
  have hd : ContDiffAt ℝ ∞ (Function.uncurry f) (x, x.2) :=
    (height_smooth hx).comp (f := fun p => (p.1.1, p.2)) (x, x.2)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact continuousAt_pi.mpr fun i =>
    ((hd.fderiv (m := 0) contDiffAt_snd (by simp)).clm_apply contDiffAt_const).continuousAt

lemma gradFiber_ne {g : T} {ξ : V 4} (hg : g ∈ Sections) (hx : ξ ≠ 0) :
    gradFiber g ξ ≠ 0 := by
  intro he
  have hh (i) : pd i (height g) ξ = 0 := congrFun he i
  have hz : fderiv ℝ (height g) ξ = 0 := by
    ext v
    rw [fderiv_apply_eq_sum_pd]
    simp [hh]
  have hd : DifferentiableAt ℝ (height g) ξ :=
    ((height_smooth (x := (g, ξ)) ⟨hg, hx⟩).differentiableAt (by simp)).comp ξ
      (differentiableAt_const _ |>.prodMk differentiableAt_id)
  let M := (EAlg.mat g)⁻¹
  have mul : (fun y => height g y * rad y) =ᶠ[𝓝 ξ] (fun y => bil M y y) :=
    (eventually_ne_nhds hx).mono fun _ h => div_mul_cancel₀ _ (rad_eq_zero.not.mpr h)
  have key (u : V 4) : height g ξ * (dir ξ ⬝ᵥ u) = 2 * bil M ξ u := by
    have eq := DFunLike.congr_fun (mul.fderiv_eq (𝕜 := ℝ)) u
    rw [fderiv_fun_mul hd (differentiableAt_rad hx), hz,
      fderiv_bil (v := fun x => x) (w := fun x => x)
        (differentiableAt_const M) differentiableAt_id differentiableAt_id] at eq
    simpa [fderiv_rad hx, two_mul, show bil 0 ξ ξ = 0 by simp [bil],
      bil_comm (show M.IsSymm from (EAlg.isSymm_mat g).inv) u ξ] using eq
  have hr := rad_eq_zero.not.mpr hx
  have dx : dir ξ ⬝ᵥ ξ = rad ξ := by
    rw [dir, smul_dotProduct, ← rad_sq, sq, smul_eq_mul, inv_mul_cancel_left₀ hr]
  have hh : height g ξ = 0 := by
    have eq := key ξ
    rw [dx, ← show height g ξ * rad ξ = bil M ξ ξ from mul.self_of_nhds] at eq
    exact (mul_eq_zero.mp (by linarith only [eq])).resolve_right hr
  refine hx (ext_bil_left (mat_inv_det_ne (section_det hg)) fun u => ?_)
  have eq := key u
  rw [hh, zero_mul] at eq
  rw [bil_zero_left]
  exact (mul_eq_zero.mp eq.symm).resolve_left (by norm_num)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℝ}

lemma pξ_slice {a : PS 4 → E} {y ξ : V 4} (h : DifferentiableAt ℝ a (y, ξ)) (i) :
    pξ i a (y, ξ) = pd i (fun u => a (y, u)) ξ := by
  have hd := (hasFDerivAt_const (𝕜 := ℝ) y ξ).prodMk (hasFDerivAt_id ξ)
  exact DFunLike.congr_fun (h.hasFDerivAt.comp ξ hd).fderiv.symm (Pi.single i 1)

lemma velocity {P : Page} {c : Config} {z : PS 4}
    (h : HClass (0+1) 1 (P.p c)) (hz : 2 < rad z.2) :
    vel P c z = sap c (wrap z.1) • gradFiber (P.met (wrap z.1)) (dir z.2) := by
  have hr : 0 < rad z.2 := by linarith only [hz]
  have hd : dir z.2 ≠ 0 := dir_eq_zero.not.mpr (rad_pos_iff.mp hr)
  have hg : scalar P c =ᶠ[𝓝 z] P.p c :=
    ((continuous_rad.comp continuous_snd).continuousAt.eventually (le_mem_nhds hz)).mono
      fun _ hr => by rw [scalar, trim_one hr, one_smul]
  have eq : (fun u => P.p c (z.1, u)) = sap c (wrap z.1) • height (P.met (wrap z.1)) :=
    funext fun _ => P.p_eq _ _
  funext i
  calc
    _ = pξ i (P.p c) z := DFunLike.congr_fun hg.fderiv_eq _
    _ = pξ i (P.p c) (z.1, dir z.2) := by
      simpa [dilPhase] using (h.pξ i).dil (z := (z.1, dir z.2)) hd hr
    _ = _ := by
      rw [pξ_slice (ξ := dir z.2) ((h.cd hd).differentiableAt (by simp)),
        eq, pd, fderiv_const_smul_field]
      rfl

lemma feather (c : Config) (f : Sheet.X → E) (P : Page) (k : Tensor) (z : PS 4) :
    plate m (sap c) f P k z =
      sap c (wrap z.1) • plate m (η c.w) f P k z := by
  simp only [plate, raw, mass, smul_smul, sap, Pi.mul_apply]
  by_cases h : ν c.w (wrap z.1) = 0
  · simp [h]
  · rw [(η_on_ν (subset_tsupport _ h)).self_of_nhds, Pi.one_apply, one_mul, mul_left_comm]

lemma halo_lower {u : Hy (V 4)} (h : Halo 2 Puncture u) :
    1 ≲[sharp] ‖u‖ := by
  have hz := h.mem (isOpen_ne_fun continuous_id continuous_const)
  have hn : Ev (‖u‖ ≠ 0) := hz.mono fun h => norm_ne_zero_iff.mpr h
  have k := (h.map (f := fun x => ‖x‖⁻¹)
    (fun _ hx => continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hx))
    (Set.mapsTo_univ ..)).bound
  change _ ≲[sharp] _ at k
  ugrow [k, hn]

variable [Freq] [Later]

lemma p_grade (hc : Std 2 c) (hp : Suitable P) (j) :
    UnitGrade subpow j 1 (P.p c) := by
  simp only [p_eq]
  exact grade _ (sap_badge hc) hp char_ok j

variable [Tone]

lemma sap_tiny (hc : Std 2 c) (hp : Suitable P) {z : Hy (PS 4)} (hz : Active z)
    (he : ‖vel P c z‖ ≺ₛ 1) :
    sap c (wrap z.1) ≺ₛ 1 := by
  by_cases hw : Ev (wrap z.1 ≠ 0)
  · have hd : Halo 2 Puncture (dir z.2) := (centered hz .rfl).halo
    have hg := met_section hp hw
    have hl := (halo_lower ((hg.prod hd).map (fun _ => gradFiber_ca)
      (fun _ hx => gradFiber_ne hx.1 hx.2))).mono sharp_le
    simp only [Function.uncurry] at hl
    have eq : Ev (‖vel P c z‖ =
        |sap c (wrap z.1)| * ‖gradFiber (P.met (wrap z.1)) (dir z.2)‖) := by
      filter_upwards [(p_grade hc hp (0+1)).1, rad_gt_high hz.high 2] with _ h hh
      rw [velocity h hh, norm_smul, Real.norm_eq_abs]
    ugrow [hl, eq, he]
  · have eq : Ev (sap c (wrap z.1) = 0) :=
      (ev_not.mpr hw).mono fun h => by simp [not_not.mp h, sap]
    ugrow [eq]

lemma soft_edge {a a' : Hy (PS 4 → E)} (hc : Std 2 c) (hp : Suitable P)
    (ha : Normal m a') (h : Ev (∀ z, a z = sap c (wrap z.1) • a' z)) :
    Taper (vel P c) m a := by
  intro z hz he
  have eq : Ev (‖a z‖ = |sap c (wrap z.1)| * ‖a' z‖) :=
    h.mono fun h => by rw [h, norm_smul, Real.norm_eq_abs]
  ugrow [eq, (ha.raw ⊤).val z, sap_tiny hc hp hz he, brk_pow_pos z.2 m]

lemma cool (m) (hc : Std 2 c) (hp : Suitable P) {f : Sheet.X → E} (hf : Acoustic venue f) :
    Taper (vel P c) m (plate m (sap c) f P 0) :=
  soft_edge hc hp (normal m (guard_badge hc) hp hf) (.of_forall fun _ => feather ..)

lemma cool' (m) (hc : Std 2 c) (hp : Suitable P) {f : Sheet.X → E} (hf : Acoustic venue f) (i) :
    Taper (vel P c) (m-1) (pξ i (plate m (sap c) f P 0)) := by
  have h := normal m (sap_badge hc) hp hf
  have k := normal m (guard_badge hc) hp hf
  refine soft_edge hc hp (k.pξ i) ?_
  filter_upwards [(h.raw ⊤).cd (j := 1) le_top, (k.raw ⊤).cd (j := 1) le_top] with _ h k ⟨y, ξ⟩
  have eq : (fun u => plate m (sap c) f P 0 (y, u)) =
      sap c (wrap y) • (fun u => plate m (η c.w) f P 0 (y, u)) :=
    funext fun _ => feather ..
  rw [pξ_slice (h.differentiable (by simp) _), pξ_slice (k.differentiable (by simp) _),
    eq, pd, fderiv_const_smul_field]
  rfl

/-! ## Closing the estimate -/

lemma fades [CompleteSpace E] (m) (hc : Std 2 c) (hp : Suitable P)
    {f : Sheet.X → E} (hf : Acoustic venue f) :
    Fades (vel P c) m (riff m (sap c) f P) :=
  ⟨_, pattern m (sap_badge hc) hf hp, cool m hc hp (diff_acoustic hf)⟩

variable [QuantAPI] [SignCompareAPI] [SignSymbolAPI]

lemma nominal (hc : Std 2 c) (hs : ∃ st : Stencil 4, Ev (c.stencil = st))
    (hp : Suitable P) : Nominal P c where
  times b := (hc.map (fun c => c.time b)).level_bound.mono sharp_le
  cut := ((guard_badge hc).normal.smul (.const 1)).cong_order (add_zero _)
  left := nominal_left hc hs hp
  core j := by
    simp only [v_eq]
    exact grade _ (sap_badge hc) hp res_ok j
  ham := extend (p_grade hc hp)
  cut_vee := by
    simp only [vee_eq]
    exact .of_forall (curtain_plate ..)
  link := (aligned hp).mono (characteristic _ _)
  taper := by simp only [vee_eq]; exact cool _ hc hp res_ok
  taper' i := by simp only [vee_eq]; exact cool' _ hc hp res_ok i

lemma right (hc : Std 2 c) (hs : ∃ st : Stencil 4, Ev (c.stencil = st)) :
    Right c (riff (-1) (sap c) res) (riff 1 (sap c) char) where
  nominal := nominal hc hs
  residue hp := fades _ hc hp res_ok
  signal hp := fades _ hc hp char_ok
  cut _ := .of_forall fun _ => by rw [riff, mul_sub, curtain_plate, curtain_plate]
  link {P} {K} hp hk := by
    have h : Ev (∀ i j, TPer (K.a i j)) :=
      eventually_all.mpr fun i => eventually_all.mpr fun j => (hk.bound.a i j).per
    filter_upwards [hk.match_coeff, h, hk.bound.h.per, aligned hp, retuned hp hk]
      with _ hc ha hh hp hp' using characteristic_delta _ _ _ hc ha hh hp hp'
  close := close _ (sap_badge hc) res_ok

end Scorebook
end

open Scorebook Ultra Micro

public theorem makeCheckAPI [QTAPI] [QuantAPI] [SignStaticAPI] [LowAPI] : CheckAPI where
  recipe := by
    intro _ _ β c τ m hβ hb hc hs hp ht hm
    let : Tone := ⟨β, hβ, hb.trans (by norm_num)⟩
    have hg : γ < gap := by
      change β / 1000 < _
      unfold gap
      linarith only [hb]
    exact (right hc hs).works hg hp ht hm

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.D.Corr.makeCheckAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Corr
