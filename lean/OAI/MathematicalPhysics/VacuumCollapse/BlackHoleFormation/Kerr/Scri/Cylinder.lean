module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.KerrScriCylinderAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri.Canonical
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri.Vacuum
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.TransferShift
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.ScriModelNormal
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.PlusSchwarz
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.BnormComp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.BackdropLimit

/-!
# Regularity and limits of optical cylinders

Proof of `Backdrop.ScriAPI`.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri

set_option autoImplicit false

noncomputable section
open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set
open scoped _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

/-!
## Good conformal cylinders for small Kerr parameters and Kerr backdrops

By stationarity and compactness all open geometric conditions on
the Schwarzschild cylinder persist. Only nullness of infinity
needs the equations (`pure_of_vacuum`).
-/

section

open _root_.Filter Optics
open scoped Topology _root_.ContDiff

variable {z p : V 4}

local notation "strip" => Icc (0 : ℝ) wallX

lemma strip_band (h : x z ∈ strip) : x z ∈ Model.band :=
  ⟨lt_of_lt_of_le (by norm_num) h.1, h.2.trans_lt (by norm_num [wallX])⟩

private structure Tests (z : V 4) (A : Mat 4 4) : Prop where
  sliced : Sliced A
  normal : x z = 0 → normalMap (z, A) 0 ∈ Ioo 0 2
  temporal : x z = wallX → (Cone.ofSlice A).temporal (grad x z)

private lemma when {ι : Type} {l : Filter ι} {P : ι → Prop} {x y : ℝ} {f : ι → ℝ}
    (h : Tendsto f l (𝓝 x)) (he : x = y → ∀ᶠ i in l, P i) :
    ∀ᶠ i in l, f i = y → P i := by
  by_cases e : x = y
  · exact (he e).mono fun _ hi _ => hi
  exact (h.eventually (eventually_ne_nhds e)).mono fun _ hi he => (hi he).elim

lemma normalMap_eq (g : V 4 → Mat 4 4) (z : V 4) :
    normalMap (z, g z) = normal g z := rfl

private lemma tests_near {ι : Type} {l : Filter ι} {A : ι → Mat 4 4} {Z : ι → V 4}
    (h : x z ∈ strip) (hz : Tendsto Z l (𝓝 z)) (ha : Tendsto A l (𝓝 (Model.g 0 z)))
    (hs : ∀ᶠ i in l, (A i).IsSymm) :
    ∀ᶠ i in l, Tests (Z i) (A i) := by
  have hb := strip_band h
  have hx := Model.band_lt hb
  have ht := (continuous_x.tendsto z).comp hz
  have hg := Model.sliced_g Model.zero_small hb
  have hn : ∀ᶠ i in l, x (Z i) = 0 → normalMap (Z i, A i) 0 ∈ Ioo 0 2 := by
    refine when ht fun he => ?_
    have H := (contDiffAt_normalMap (j := 0) hx hg.det_ne).continuousAt.tendsto.comp
      (hz.prodMk_nhds ha)
    apply (((continuous_apply 0).tendsto _).comp H).eventually
    change ∀ᶠ r in 𝓝 (normalMap (z, Model.g 0 z) 0), r ∈ Ioo 0 2
    rw [normalMap_eq, Model.normal_scri Model.zero_small he]
    exact Ioo_mem_nhds zero_lt_one one_lt_two
  have hw : ∀ᶠ i in l, x (Z i) = wallX → (Cone.ofSlice (A i)).temporal (grad x (Z i)) := by
    refine when ht fun he => ?_
    have H := Model.schwarz_temporal hb (by rw [he]; norm_num [wallX])
    exact ((ha.cone_ofSlice hg hs).prodMk_nhds
      ((contDiffAt_covX (k := 0) hx).continuousAt.tendsto.comp hz)).eventually H.eventually
  filter_upwards [hs.mp (ha.eventually hg.eventually_symm), hn, hw] with i hg hn hw
  exact ⟨hg, hn, hw⟩

private lemma uniform_strip {ι : Type} {l : Filter ι} {P : ι → V 4 → Prop}
    (he : ∀ z, x z ∈ strip → ∀ᶠ q in l ×ˢ 𝓝 z, P q.1 q.2)
    (hs : ∀ i s z, P i (later s z) → P i z) :
    ∀ᶠ i in l, ∀ z, x z ∈ strip → P i z := by
  let K : Set (V 4) := {z | z 0 ∈ ({0} : Set ℝ) ∧ x z ∈ strip}
  have hc : IsCompact K := isCompact_time_x isCompact_singleton isCompact_Icc
  refine (hc.eventually_all (p := P) (fun z hz => he z hz.2)).mono fun i hi z hz =>
    hs i (-(z 0)) z (hi _ ⟨add_neg_cancel _, ?_⟩)
  rwa [x_later]

lemma stationary (p : V 4) (s : ℝ) (z : V 4) : Model.g p (later s z) = Model.g p z :=
  Model.g_eq_of_sp_eq p (sp_later ..)

private lemma tests_uniform :
    ∃ η > 0, ∀ (z : V 4) (A : Mat 4 4), x z ∈ strip → ‖A - Model.g 0 z‖ ≤ η →
      A.IsSymm → Tests z A := by
  let L := 𝓝[{Δ : Mat 4 4 | Δ.IsSymm}] 0
  have hu : ∀ᶠ Δ in L, ∀ z, x z ∈ strip → Tests z (Δ + Model.g 0 z) := by
    refine uniform_strip ?_ ?_
    · intro z hz
      have ht : Tendsto Prod.fst (L ×ˢ 𝓝 z) (𝓝 0) :=
        tendsto_fst.mono_right nhdsWithin_le_nhds
      have ha := ht.add (((Model.contDiffAt_g Model.zero_small (strip_band hz)).continuousAt).tendsto.comp
        tendsto_snd)
      rw [zero_add] at ha
      exact tests_near hz tendsto_snd ha
        ((tendsto_fst.eventually self_mem_nhdsWithin).mono fun i hi =>
          Matrix.IsSymm.add hi (Model.symm_g ..))
    · intro Δ s z h
      rw [stationary] at h
      refine ⟨h.sliced, fun he => ?_, fun he => ?_⟩
      · change ((Δ + Model.g 0 z)⁻¹ *ᵥ grad x z) 0 ∈ Ioo 0 2
        rw [← grad_x_later s]
        exact h.normal ((x_later ..).trans he)
      · rw [← grad_x_later s]
        exact h.temporal ((x_later ..).trans he)
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hu)
  refine ⟨_, half_pos hr, fun z A hz ha hs => ?_⟩
  have hm : A - Model.g 0 z ∈ Metric.ball 0 r :=
    Metric.mem_ball.mpr ((dist_zero_right _).trans_lt (ha.trans_lt (half_lt_self hr)))
  simpa only [sub_add_cancel] using hb hm (hs.sub (Model.symm_g ..)) z hz

private lemma near_model {η : ℝ} (hη : 0 < η) :
    ∀ᶠ p in 𝓝 (0 : V 4), ∀ z, x z ∈ strip → ‖Model.g p z - Model.g 0 z‖ ≤ η := by
  refine uniform_strip ?_ (fun p s z h => by rwa [stationary, stationary] at h)
  intro z hz
  have h1 := Model.contDiffAt_g_joint Model.zero_small (strip_band hz)
  have h2 := Model.contDiffAt_g Model.zero_small (strip_band hz)
  rw [← nhds_prod_eq]
  have h2' : ContinuousAt (fun q : V 4 × V 4 => Model.g 0 q.2) (0, z) :=
    h2.continuousAt.tendsto.comp (continuous_snd.tendsto ((0 : V 4), z))
  exact (h1.continuousAt.sub h2').norm.eventually
    (ge_mem_nhds (show ‖Model.g 0 z - Model.g 0 z‖ < η from by rw [sub_self, norm_zero]; exact hη))

structure Ready (c : Cyl) : Prop where
  good : c.Good 6 100
  out : c.Outflow
  upper : ∀ z ∈ c.dom, x z = 0 → normal c.g z 0 < 2

lemma power_cyl : PowerOK 6 100 0.875 := by
  constructor <;> norm_num
  exact ⟨50, rfl⟩

private lemma ready {c : Cyl} (hw : c.w = wallX)
    (hc : IsClosed c.times) (hu : IsUpperSet c.times)
    (hd : ∀ z ∈ c.dom, Co 6 100 c.g z)
    (hs : ∀ z ∈ c.dom, ∀ᶠ w in 𝓝 z, (c.g w).IsSymm)
    (ht : ∀ z ∈ c.dom, (c.g z).IsSymm → Tests z (c.g z))
    (hn : ∀ z ∈ c.dom, x z = 0 → (c.g z).det ≠ 0 →
      fderiv ℝ x z (normal c.g z) = 0) :
    Ready c := by
  have ht z hz := ht z hz (hs z hz).self_of_nhds
  have ho : c.Outflow := fun z hz he => (ht z hz).temporal (he.trans hw)
  exact ⟨{
    order := by decide
    pos := power_cyl.pos
    even := power_cyl.even
    closed := hc
    up := hu
    w_pos := hw.symm ▸ wallX_pos
    w_lt := hw.symm ▸ wallX_lt_two
    sliced_near := fun z hz => (hs z hz).mp
      ((hd z hz).base.continuousAt.eventually (ht z hz).sliced.eventually_symm)
    smooth := hd
    forward := fun z hz he => ((ht z hz).normal he).1
    null := fun z hz he => hn z hz he (ht z hz).sliced.det_ne
    wall := .inl ho
  }, ho, fun z hz he => ((ht z hz).normal he).2⟩

lemma co_model (hp : ‖p‖ < 1/100) (hz : x z ∈ Model.band) :
    Co 6 100 (Model.g p) z :=
  Co.of_smooth _ ((Model.contDiffAt_g hp hz).of_le (by decide))

structure ReadyModel (p : V 4) : Prop where
  small : ‖p‖ < 1/100
  future : Ready (stage (Model.g p))
  full : Ready ⟨Model.g p, wallX, univ⟩

lemma ready_model : ∀ᶠ p in 𝓝 0, ReadyModel p := by
  obtain ⟨η, hη, ht⟩ := tests_uniform
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds Model.zero_small),
    near_model hη] with p hp h
  have H (I : Set ℝ) (hc : IsClosed I) (hu : IsUpperSet I) :
      Ready ⟨Model.g p, wallX, I⟩ := by
    refine ready rfl hc hu (fun z hz => co_model hp (strip_band hz.2))
      (fun _ _ => .of_forall (Model.symm_g p))
      (fun z hz => ht z _ hz.2 (h z hz.2)) (fun z hz he _ => ?_)
    change fderiv ℝ x z (normal (Model.g p) z) = 0
    rw [Model.normal_scri hp he, fderiv_x (he.trans_lt zero_lt_two), sp_tx]
    simp
  exact ⟨hp, H _ isClosed_Ici (fun _ _ le he => le_trans he le),
    H _ isClosed_univ (fun _ _ _ _ => trivial)⟩

/-- Region larger than the required fixed-stage cylinder, closed at scri only. -/
structure Margin (z : V 4) : Prop where
  time : -0.01 < z 0
  lo : 0 ≤ x z
  hi : x z < 0.500001

lemma Margin.small (h : Margin z) : x z < 1 :=
  h.hi.trans (by norm_num)

lemma Margin.band (h : Margin z) : x z ∈ Model.band :=
  ⟨lt_of_lt_of_le (by norm_num) h.lo, h.hi.trans (by norm_num)⟩

lemma Margin.interior (h : Margin z) (hx : 0 < x z) : z ∈ Cylinder :=
  ⟨h.time, hx, h.hi⟩

lemma margin_stage {g : V 4 → Mat 4 4} (hz : z ∈ (stage g).dom) : Margin z :=
  ⟨lt_of_lt_of_le (by norm_num : -(0.01:ℝ) < 0) hz.1, hz.2.1,
    hz.2.2.trans_lt (show wallX < _ from by norm_num [wallX])⟩

lemma Margin.eventually (h : Margin z) :
    ∀ᶠ w in 𝓝 z, 0 ≤ x w → Margin w :=
  ((continuous_apply 0).continuousAt.eventually (lt_mem_nhds h.time)).mp
    ((continuous_x.continuousAt.eventually (gt_mem_nhds h.hi)).mono
      fun _ hx ht hl => ⟨ht, hl, hx⟩)

/-- Sufficient smallness for power regularity and comparison estimates,
not necessarily for correct signature. -/
structure Output (d : Backdrop) : Prop where
  valid : d.Valid 6 1
  small : ‖d.p‖ < 1/100
  path (t : ℝ) : ‖d.m.path t‖ ≤ 1/200

variable {d : Backdrop}

lemma ev_output : ∀ᶠ d in Backdrop.general, Output d := by
  filter_upwards [Backdrop.eventually_valid 6 (by norm_num : (0:ℝ)<1/400)] with d h
  exact ⟨h.mono le_rfl (by norm_num), h.small.trans_lt (by norm_num), fun t =>
    (norm_le_norm_sub_add (d.m.path t) d.p).trans
      ((add_le_add ((h.settles.near t).trans h.le) h.small).trans (by norm_num))⟩

lemma interior_eq (d : Backdrop) (hx : 0 < x z) : d.cyl.g =ᶠ[𝓝 z] d.g :=
  (continuous_x.continuousAt.eventually (lt_mem_nhds hx)).mono fun _ hw =>
    d.cyl_g_eq hw

namespace Output

variable (h : Output d)
include h

lemma path_small (t : ℝ) : ‖d.m.path t‖ < 1/100 :=
  (h.path t).trans_lt (by norm_num)

lemma close : OutClose 6 d.g (Model.g d.p) d.ε :=
  fun z hz => (bnorm2_mono h.valid.order).trans (h.valid.settles.close z hz)

lemma smooth (hz : z ∈ Cylinder) : ContDiffAt ℝ (6+2) d.g z :=
  (h.valid.settles.vacuum.smooth z hz).of_le
    (add_le_add (Nat.cast_le (α := ℕ∞ω) |>.mpr h.valid.order) le_rfl)

lemma smooth_ext (hz : z ∈ Cylinder) : ContDiffAt ℝ (6+2) d.cyl.g z :=
  (h.smooth hz).congr_of_eventuallyEq (interior_eq d hz.2.1)

lemma co (hz : Margin z) : Co 6 100 d.cyl.g z := by
  rcases hz.lo.eq_or_lt with he | he
  · refine canonical power_cyl he.symm
      ((Model.contDiffAt_g h.small hz.band).of_le (by decide)) (A := d.ε) ?_
    exact hz.eventually.mono fun _ hw hx =>
      let hi := (hw hx.le).interior hx
      ⟨h.smooth hi, h.close _ hi⟩
  exact Co.of_smooth _ ((h.smooth_ext (hz.interior he)).of_le (by decide))

lemma symm (hz : Margin z) : ∀ᶠ w in 𝓝 z, (d.cyl.g w).IsSymm := by
  have hs : ∀ᶠ w in 𝓝 z, 0 < x w → (d.g w).IsSymm :=
    hz.eventually.mono fun _ hw hx => h.valid.settles.vacuum.symm _ ((hw hx.le).interior hx)
  rcases hz.lo.eq_or_lt with he | he
  · exact symmetric_reflection he.symm (h.co hz).base hs
  filter_upwards [hs, continuous_x.continuousAt.eventually (lt_mem_nhds he)] with w hw hx
  rw [extend_pos _ hx]
  exact hw hx

lemma vacuum (hz : Margin z) : RicciNear d.cyl.g z :=
  RicciNear.congr (g := d.g) (hz.eventually.mono fun _ hw hx =>
    h.valid.settles.vacuum.ricci _ ((hw hx.le).interior hx)) (.of_forall fun _ => d.cyl_g_eq)

lemma bound (hz : Margin z) : ‖d.cyl.g z - Model.g d.p z‖ ≤ d.ε := by
  have := neBot_inside hz.lo
  have h1 := (h.co hz).base.continuousAt
  have h2 := (Model.contDiffAt_g h.small hz.band).continuousAt
  refine le_of_tendsto ((h1.sub h2).norm.tendsto.mono_left
    (nhdsWithin_le_nhds (s := {w | 0 < x w}))) (eventually_nhdsWithin_iff.mpr ?_)
  filter_upwards [hz.eventually] with w hw hx
  change ‖d.cyl.g w - Model.g d.p w‖ ≤ _
  rw [d.cyl_g_eq hx]
  exact (norm_le_bnorm _ (d.g - _) _).trans (bnorm_le_bnorm2.trans
    (h.close _ ((hw hx.le).interior hx)))

end Output

lemma near_output {η : ℝ} (hη : 0 < η) :
    ∀ᶠ d in Backdrop.general, ∀ z ∈ d.cyl.dom, ‖d.cyl.g z - Model.g 0 z‖ ≤ η := by
  filter_upwards [ev_output, Backdrop.tendsto_p.eventually (near_model (half_pos hη)),
    Backdrop.tendsto_ε.eventually (ge_mem_nhds (half_pos hη))] with d h hm he z hz
  exact (norm_sub_le_norm_sub_add_norm_sub _ (Model.g d.p z) _).trans
    ((add_le_add ((h.bound (margin_stage hz)).trans he) (hm z hz.2)).trans_eq (add_halves η))

lemma ready_output : ∀ᶠ d in Backdrop.general, Ready d.cyl := by
  obtain ⟨η, hη, ht⟩ := tests_uniform
  filter_upwards [ev_output, near_output hη] with d h hn
  refine ready rfl isClosed_Ici (fun _ _ le he => le_trans he le)
    (fun _ hz => h.co (margin_stage hz))
    (fun _ hz => h.symm (margin_stage hz))
    (fun z hz => ht _ _ hz.2 (hn z hz))
    (fun _ hz he hd => ?_)
  have hm := margin_stage hz
  exact (pure_of_vacuum (h.co hm) (by decide) power_cyl.pos he (h.symm hm) hd (h.vacuum hm)).null

end

/-!
## Stability and late-time limits to the power-regular cylinder

Use comparison with a frozen Kerr parameter at each time for the late
translate estimates. This allows straightforward passage to a joint
limit of jets, even in the absence of high regularity for the path of
parameters.
-/

section

open _root_.Filter Optics
open scoped Topology

variable {z p : V 4} {s A : ℝ}

local notation "Cmp" => Compare 6 100 0.875

namespace Output
variable {d e : Backdrop} (h : Output d)
include h

lemma compare (he : Output e) (hc : OutClose 6 d.g e.g A) (hz : Margin z) :
    Cmp d.cyl.g e.cyl.g z A := by
  refine ⟨power_cyl, hz.small, h.co hz, he.co hz, ?_⟩
  filter_upwards [hz.eventually] with w hw _ hx
  have hi := (hw hx.le).interior hx
  exact ⟨(h.smooth_ext hi).sub (he.smooth_ext hi),
    (bnorm2_congr ((interior_eq d hx).sub (interior_eq e hx))).trans_le (hc _ hi)⟩

lemma compare_frozen (hp : ‖p‖ < 1/100) (hz : Margin z)
    (hc : ∀ w ∈ Cylinder, w 0 = z 0 → bnorm2 6 0.875 (d.g - Model.g p) w ≤ A) :
    Cmp d.cyl.g (Model.g p) z A := by
  refine ⟨power_cyl, hz.small, h.co hz, co_model hp hz.band, ?_⟩
  filter_upwards [hz.eventually] with w hw he hx
  have hi := (hw hx.le).interior hx
  have hm := Model.contDiffAt_g hp (hw hx.le).band
  exact ⟨(h.smooth_ext hi).sub (hm.of_le (by decide)),
    (bnorm2_congr ((interior_eq d hx).sub (.refl _ _))).trans_le (hc _ hi he)⟩

lemma compare_initial (hz : Margin z) : Cmp d.cyl.g (Model.g d.p) z d.ε :=
  h.compare_frozen h.small hz fun _ hw _ => h.close _ hw

lemma compare_path (hz : Margin z) :
    Cmp d.cyl.g (Model.g (d.m.path (z 0))) z (d.ε * decay (z 0)) :=
  h.compare_frozen (h.path_small _) hz fun w hw he => by
    rw [← he]
    exact (bnorm2_mono h.valid.order).trans (h.valid.settles.two _ hw)

end Output

private lemma compare_shift {c₁ c₂ : Cyl} (h : Cmp c₁.g c₂.g (later s z) A) :
    Cmp (c₁.shift s).g (c₂.shift s).g z A := by
  refine ⟨h.hp, (x_later ..).symm.trans_lt h.small, Cyl.co_shift _ h.left,
    Cyl.co_shift _ h.right, ?_⟩
  filter_upwards [(continuous_later s).continuousAt.eventually h.close] with w hw he hx
  obtain ⟨hc, hb⟩ := hw (by rw [time_later, time_later, he]) (by rwa [x_later])
  exact ⟨hc.comp _ (contDiff_later s).contDiffAt,
    (bnorm2_add_time _ _ (c₁.g - c₂.g) w s).trans_le hb⟩

lemma Output.compare_late {d : Backdrop} (h : Output d) (hz : Margin (later s z)) :
    Cmp (d.cyl.shift s).g (Model.g (d.m.path (z 0 + s))) z (d.ε * decay (z 0 + s)) := by
  let p := d.m.path (z 0 + s)
  have he : ((stage (Model.g p)).shift s).g = Model.g p := funext (stationary p s)
  rw [← he]
  apply compare_shift
  have h := h.compare_path hz
  rw [time_later] at h
  exact h

variable {ι : Type} {l : Filter ι} {a : PCoord}

lemma tj_model {p' : ι → V 4} {b : ι → PCoord}
    (hp : ‖p‖ < 1/100) (hp' : Tendsto p' l (𝓝 p))
    (ha : OK 100 a) (hb : Tendsto b l (𝓝 a))
    (hx : x (projects 100 a) ∈ Model.band) :
    TendsJet 6 l (fun i => gw (Model.g (p' i)) ∘ projects 100) b
      (gw (Model.g p) ∘ projects 100) a := by
  have ht : TendsJet 7 l (fun i => Model.g (p' i)) (projects 100 ∘ b)
      (Model.g p) (projects 100 a) :=
    ((TendsJet.const hp').prodMk (TendsJet.id (ha.tendsto.comp hb))).post
      ((Model.contDiffAt_g_joint hp hx).of_le (by decide))
  exact ((contDiffAt_projects ha).tendsJet hb).andThen
    ((ht.of_le (by decide : 6 ≤ 7)).prodMk (ht.fderiv_right (by decide)))

lemma OK.eventually_lo (ha : OK 100 a) :
    ∀ᶠ b in 𝓝 a, 0 ≤ x (projects 100 b) := by
  have hok : ∀ᶠ b in 𝓝 a, OK 100 b := (isOpen_OK 100).mem_nhds ha
  exact hok.mono fun b hb => (power_cyl.even.pow_nonneg _).trans_eq (x_projects hb).symm

lemma Margin.project (hm : Margin (projects 100 a)) (ha : OK 100 a) :
    ∀ᶠ b in 𝓝 a, Margin (projects 100 b) :=
  ha.eventually_lo.mp (ha.tendsto.eventually hm.eventually)

variable {d : ι → Backdrop} {S η : ι → ℝ}

lemma tj_late {b : ι → PCoord} (hd : ∀ᶠ i in l, Output (d i))
    (hp : ‖p‖ < 1/100) (hfinal : Tendsto (fun i => (d i).m.final) l (𝓝 p))
    (ha : OK 100 a) (hb : Tendsto b l (𝓝 a)) (hl : Tendsto S l atTop)
    (hx : x (projects 100 a) ∈ Icc 0 wallX) :
    TendsJet 6 l (fun i => gw ((d i).cyl.shift (S i)).g ∘ projects 100) b
      (gw (Model.g p) ∘ projects 100) a := by
  let t i := projects 100 (b i) 0 + S i
  have hz := ha.tendsto.comp hb
  have ht : Tendsto t l atTop :=
    (((continuous_apply 0).tendsto _).comp hz).add_atTop hl
  have hv := hd.mono fun _ hi => hi.valid
  have hpath := Backdrop.limit_path hv ht hfinal
  refine tj_compared (α := 0.875) ha hb (Backdrop.limit_error hv ht)
    (tj_model hp hpath ha hb (strip_band hx)) ?_
  have hi := hx.2.trans_lt (by norm_num [wallX] : wallX < 0.500001)
  filter_upwards [hd, hb.eventually ha.eventually_lo,
    ((continuous_x.tendsto _).comp hz).eventually (gt_mem_nhds hi),
    ht.eventually (eventually_gt_atTop (-0.01))] with i hd hlo hhi ht
  exact hd.compare_late ⟨ht, by rw [x_later]; exact hlo, by rw [x_later]; exact hhi⟩

lemma tends_late (hd : ∀ᶠ i in l, Output (d i) ∧ Ready (d i).cyl)
    (hp : ReadyModel p) (hfinal : Tendsto (fun i => (d i).m.final) l (𝓝 p))
    (hl : Tendsto S l atTop) :
    Cyl.Tends 6 100 l (fun i => (d i).cyl.shift (S i)) ⟨Model.g p, wallX, univ⟩ where
  limit := hp.full.good
  eventually := hd.mono fun _ hi => hi.2.good.shift _
  times t _ := (tendsto_atTop_add_const_left _ t hl).eventually (eventually_ge_atTop 0)
  width := tendsto_const_nhds
  metric a ha hx := tj_joint (tj_late (l := l ×ˢ 𝓝 a)
    (S := fun q => S q.1) (d := fun q => d q.1)
    (tendsto_fst.eventually (hd.mono fun _ h => h.1)) hp.small
    (hfinal.comp tendsto_fst) ha tendsto_snd (hl.comp tendsto_fst) hx.2)

lemma tends_initial (hd : ∀ᶠ i in l, Output (d i) ∧ Ready (d i).cyl)
    (hp : Tendsto (fun i => (d i).p) l (𝓝 0))
    (he : Tendsto (fun i => (d i).ε) l (𝓝 0)) :
    Cyl.Tends 6 100 l (fun i => (d i).cyl) (stage (Model.g 0)) where
  limit := ready_model.self_of_nhds.future.good
  eventually := hd.mono fun _ hi => hi.2.good
  times _ ht := .of_forall fun _ => ht
  width := tendsto_const_nhds
  metric a ha hx := by
    have hm := margin_stage hx
    apply tj_joint
    refine tj_compared (α := 0.875) ha tendsto_snd (he.comp tendsto_fst)
      (tj_model Model.zero_small (hp.comp tendsto_fst) ha tendsto_snd hm.band) ?_
    exact ((tendsto_fst.eventually hd).and (tendsto_snd.eventually (hm.project ha))).mono
      fun _ h => h.1.1.compare_initial h.2

lemma tends_stable (hd : ∀ᶠ i in l, Output (d i) ∧ Ready (d i).cyl)
    {b : Backdrop} (hb : Output b ∧ Ready b.cyl)
    (hη : Tendsto η l (𝓝 0)) (hc : ∀ᶠ i in l, OutClose 6 (d i).g b.g (η i)) :
    Cyl.Tends 6 100 l (fun i => (d i).cyl) b.cyl where
  limit := hb.2.good
  eventually := hd.mono fun _ hi => hi.2.good
  times _ ht := .of_forall fun _ => ht
  width := tendsto_const_nhds
  metric a ha hx := by
    have hm := margin_stage hx
    apply tj_joint
    refine tj_compared (α := 0.875) (f' := fun _ => b.cyl.g) ha tendsto_snd (hη.comp tendsto_fst)
      (((hb.1.co hm).power a ha rfl).tendsJet tendsto_snd) ?_
    filter_upwards [tendsto_fst.eventually hd, tendsto_fst.eventually hc,
      tendsto_snd.eventually (hm.project ha)] with q hd hc hm
    exact hd.1.compare hb.1 hc hm

private lemma regime : ∃ D ∈ Backdrop.general, Backdrop.ScriRegime D := by
  obtain ⟨K, hK, hc, hsub⟩ := exists_mem_nhds_isClosed_subset ready_model
  let D := {b : Backdrop | (Output b ∧ Ready b.cyl) ∧ b.m.final ∈ K}
  have h : D ∈ Backdrop.general :=
    (ev_output.and ready_output).and (Backdrop.tendsto_final.eventually hK)
  exact ⟨D, h, {
    schwarz hd := tends_initial (hd.mono fun _ h => h.1)
    stable hd he := tends_stable (hd.mono fun _ h => h.1) he.1
    late hd hl hf := tends_late (hd.mono fun _ h => h.1)
      (hsub (hc.mem_of_tendsto hf (hd.mono fun _ h => h.2))) hf hl
  }⟩

theorem cylinderAPI : Backdrop.ScriAPI where
  regular := ready_output.mono fun _ h => ⟨h.good, h.out⟩
  near := near_output
  model := ready_model.mono fun _ h =>
    ⟨⟨h.future.good, h.future.out⟩, h.full.good, h.full.out⟩
  regime := regime

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri
