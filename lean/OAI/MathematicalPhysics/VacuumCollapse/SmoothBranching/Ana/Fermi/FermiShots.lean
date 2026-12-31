module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.Fermi.FermiTest
-- Direct dependency (for performance also in FermiBuild).
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoConvergence
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEBanach
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTangentBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMetricBasic

/-!
# Uniform estimates for geodesic shots

More cylinder bounds for the actual contracting chamber. We use
the compact station argument of `Embed` to bound speed and the
Christoffel symbol (including derivatives). Applying stability
of geodesic flow on the same stations, sufficiently short vectors
can be exponentiated, with bounds on displacement and derivatives
uniform along the cylinder (on a slightly trimmed region).

These are the `Buffer` estimates below. Also some general calculus
of the exponential in coordinates, and the construction
of the geodesic axis with a controlled parallel frame (`Spine`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.Fermi

set_option autoImplicit false
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

sb_fix_matrix

section

open Search _root_.Set _root_.Filter
open scoped _root_.Matrix Matrix.Norms.Elementwise Topology _root_.ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

@[expose] public section

/-! ### Quantities to estimate -/

abbrev Phase := V 4 × V 4
abbrev Endo := V 4 →L[ℝ] V 4

def shot (δ : ℝ) (g : G) (p : Phase) : V 4 :=
  (Lor.ofSlice g).exp (cyl δ) ⟨p.1, p.2⟩

def disp (δ : ℝ) (g : G) (p : Phase) : V 4 :=
  shot δ g p - p.1

def Fires (δ : ℝ) (g : G) (p : Phase) : Prop :=
  (Lor.ofSlice g).Lives (cyl δ) ⟨p.1, p.2⟩ 1

def pairColumn (j k : Fin 4) : T3 4 →L[ℝ] V 4 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun t i => t i j k
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

/-- Packaging a (1,2)-tensor as a bilinear map. -/
def contract (t : T3 4) : V 4 →L[ℝ] Endo :=
  ∑ j, columnL (Fin 4) Endo j (∑ k, columnL (Fin 4) (V 4) k (pairColumn j k t))

def gamma (g : G) (x : V 4) := contract (Coord.christ g x)

lemma gamma_apply (g : G) (x v w : V 4) :
    gamma g x v w = Coord.christApply g x v w := by
  ext i
  simp only [gamma, contract, Coord.christApply, sum_apply, Finset.smul_sum,
    columnL_apply, smul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_assoc, mul_comm, mul_assoc]; rfl

lemma smooth_contract {n : ℕ∞ω} : ContDiff ℝ n contract :=
  ContDiff.sum fun j _ => (columnL (Fin 4) Endo j).contDiff.comp
    (f := fun t => ∑ k, columnL (Fin 4) (V 4) k (pairColumn j k t))
    (ContDiff.sum fun k _ => (columnL (Fin 4) (V 4) k).contDiff.comp (pairColumn j k).contDiff)

/-- Regular cylinder with uniform geometry in coordinate norms. -/
structure Buffer (δ : ℝ) (g : G) : Prop where
  reg : (Lor.ofSlice g).Regular ∞ (cyl δ)
  gamma_jet : ∃ B, ∀ x ∈ cyl δ, jnorm 4 (gamma g) x ≤ B
  shots : ∃ η > 0, ∃ B, ∀ x ∈ region (δ / 2), ∀ v, ‖v‖ < η →
    Fires δ g (x, v) ∧ jnorm 4 (disp δ g) (x, v) ≤ B

variable {δ : ℝ} {g : G} {x : V 4}

lemma Buffer.reg₂ (h : Buffer δ g) : (Lor.ofSlice g).Regular 2 (cyl δ) :=
  h.reg.of_le (by decide)

lemma Buffer.smooth_gamma (h : Buffer δ g) (hx : x ∈ cyl δ) :
    ContDiffAt ℝ ∞ (gamma g) x := by
  exact smooth_contract.contDiffAt.comp x
    ((Mfd.isMetricAt_flat_iff.mp (h.reg.isMetricAt hx)).christ_contDiffAt le_rfl)

/-! ### Shot calculus -/

lemma cdAt_flat_tangent {n} {N : Mfd n} {k : ℕ∞ω} {h : Reg (flat 4) 2}
    {p : N → Tangent (flat 4)} {x} :
    CdAt N ((flat 4).TM h) k p x ↔ CdAt N (flat 4) k (Tangent.base ∘ p) x ∧
      CdAt N (flat 4) k (Tangent.vec ∘ p) x := by
  have e (z) : Tangent.coord (flat 4) ((flat 4).chart z) = Tangent.vec :=
    funext fun v => v.coord_self
  rw [cdAt_tangent_iff, ← e (p x).base]
  exact and_congr_right fun _ =>
    ⟨fun hv => hv (p x).base ((flat 4).mem _), fun hv _ _ => hv⟩

lemma cdAt_pack {k : ℕ∞ω} {h : Reg (flat 4) 2} (p : Phase) :
    CdAt (flat 4 ×ᵐ flat 4) ((flat 4).TM h) k (fun p => ⟨p.1, p.2⟩) p :=
  cdAt_flat_tangent.mpr
    ⟨(cdAt_iff_contDiffAt (flat 4 ×ᵐ flat 4) (flat 4)).mpr contDiffAt_fst,
      (cdAt_iff_contDiffAt (flat 4 ×ᵐ flat 4) (flat 4)).mpr contDiffAt_snd⟩

lemma Fires.smooth [Lor.GeoCore] (hg : (Lor.ofSlice g).Regular ∞ (cyl δ)) {p}
    (hp : Fires δ g p) :
    ContDiffAt ℝ ∞ (shot δ g) p :=
  (cdAt_iff_contDiffAt (flat 4 ×ᵐ flat 4) (flat 4)).mp
    ((Lor.Lives.cdAt_exp_infty hp hg).comp (M := flat 4 ×ᵐ flat 4)
      (N := (flat 4).TM hg.reg₂) (f := fun p => ⟨p.1, p.2⟩) p (cdAt_pack p))

lemma shot_zero [Lor.GeoCore] (hg : (Lor.ofSlice g).Regular 2 (cyl δ))
    (hx : x ∈ cyl δ) : shot δ g (x, 0) = x :=
  hg.exp_zero hx

lemma shot_vertical [Lor.GeoAPI] (hg : (Lor.ofSlice g).Regular 2 (cyl δ))
    (hx : x ∈ cyl δ) :
    HasFDerivAt (fun v => shot δ g (x, v)) (.id ℝ _) 0 := by
  let l := Lor.ofSlice g
  let e := l.exp (cyl δ) ∘ Tangent.mk x
  have hd := (l.lives_zero_vec hx 1).cdAt_exp_one hg
  have hf := Tangent.cd_fiber (k := 1) hg.reg₂ x 0
  have he : CdAt (flat 4) (flat 4) 1 e 0 :=
    hd.comp (M := flat 4) (N := (flat 4).TM hg.reg₂) (f := Tangent.mk x) 0 hf
  have dv : fderiv ℝ e 0 = .id ℝ _ := by
    refine ContinuousLinearMap.ext fun v => ?_
    unfold e
    rw [← jac_flat_mulVec, jac_comp 0 hd hf, ← Matrix.mulVec_mulVec,
      Tangent.jac_fiber_mulVec, hg.jac_exp_zero hx, zero_add]
    rfl
  rw [← dv]
  exact ((cdAt_flat_iff.mp he).differentiableAt one_ne_zero).hasFDerivAt

end

/-! ### Convergence of shots at zero velocity -/

variable {ι : Type} {l : Filter ι}

lemma plain {f : ι → Phase → V 4} {b : Phase → V 4} {p : Phase} {k : ℕ∞ω}
    (h : TendsMCAt (flat 4 ×ᵐ flat 4) (flat 4) k l f b p) : TendsCAt k l f b p := by
  let e := vprod 4 4
  have he : TendsCAt k l (fun i z => f i (e.symm z)) (fun z => b (e.symm z)) (e p) :=
    h.tendsCAt ((flat 4 ×ᵐ flat 4).mem p) ((flat 4).mem _)
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using
    e.contDiff.contDiffAt.tendsCAt.andThen he

variable {δ : ℝ} {g : G} {x : V 4}

lemma shots_tend [Lor.GeoCore] [Lor.GeoConvergenceAPI]
    (hg : (Lor.ofSlice g).Regular 5 (cyl δ))
    {m : ι → G} (hr : ∀ᶠ i in l, (Lor.ofSlice (m i)).Regular 2 (cyl δ))
    (ht : ∀ x ∈ cyl δ, TendsCAt 5 l m g x)
    (hx : x ∈ cyl δ) :
    (∀ᶠ z in l ×ˢ 𝓝 ((x, 0) : Phase), Fires δ (m z.1) z.2) ∧
    TendsCAt 4 l (fun i => disp δ (m i)) (disp δ g) (x, 0) := by
  have hl := (Lor.ofSlice g).lives_zero_vec hx 1
  have hb := hl.flow_limit (k := 4) hg (by decide) (by decide) hr
    (fun x hx => tendsto_snd.eventually ((isOpen_cyl _).eventually_mem hx))
    (fun x hx y _ => by
      rw [show (fun i => (flat 4).inChart (Lor.ofSlice (m i)).mat ((flat 4).chart y)) = m
        from funext fun i => Mfd.inChart_flat _ _, Mfd.inChart_flat]
      exact ht x hx)
  have hc := cdAt_pack (h := hg.reg₂) (k := 4) (x, 0)
  constructor
  · exact (tendsto_id.prodMap
      (hc.continuousAt.tendsto.prodMk_nhds tendsto_const_nhds)).eventually hb.1
  · have hm : TendsMCAt (flat 4 ×ᵐ flat 4) (flat 4) 4 l
        (fun i => shot δ (m i)) (shot δ g) (x, 0) :=
      ((hc.tendsMCAt.prodMk (tendsMCAt_const (N := line) (b₀ := 1) tendsto_const_nhds)).andThen
        hb.2).post (Tangent.cd_base _ reg_flat _)
    exact (plain hm).sub contDiffAt_fst.tendsCAt

/-! ### Transporting shots out of a station window -/

open Coord hiding P

lemma shift_maps {b : ℝ} (hb : 0 ≤ b) :
    MapsTo (tx b 0 + ·) (cyl δ) (cyl δ) := by
  intro x hx
  refine ⟨hx.1.trans_le (le_add_of_nonneg_left hb), ?_⟩
  change rad (sp (_ + _)) < _
  rw [sp_add, sp_tx, zero_add]; exact hx.2

lemma gamma_window (g : G) (b : ℝ) {u : ℝ} (hu : u ≠ 0) (x : V 4) :
    gamma (window g b u) x = gamma g (tx b 0 + x) := by
  rw [gamma, gamma, christ_window _ _ hu]

lemma shoot_out [Lor.GeoCore] {b u : ℝ} (hb : 0 ≤ b) (hu : u ≠ 0)
    (hr : (Lor.ofSlice g).Regular 2 (cyl δ))
    {v : V 4} (hp : Fires δ (window g b u) (x, v)) :
    Fires δ g (tx b 0 + x, v) ∧
    disp δ g (tx b 0 + x, v) = disp δ (window g b u) (x, v) := by
  obtain ⟨α, hg, hm, hz, he⟩ := Lor.Lives.exists_geo hp
  let β (t : ℝ) : Tangent (flat 4) := ⟨tx b 0 + (α t).base, (α t).vec⟩
  have hg' : (Lor.ofSlice g).GeoOn β (uIcc 0 1) := by
    refine (Lor.geoOn_flat_iff _).mpr fun t ht => ?_
    obtain ⟨h₁, h₂⟩ := (Lor.geoOn_flat_iff _).mp hg t ht
    refine ⟨h₁.const_add _, ?_⟩
    change HasDerivWithinAt _ (-christApply g (tx b 0 + _) _ _) _ _
    rw [← gamma_apply, ← gamma_window g b hu, gamma_apply]
    exact h₂
  have hm' : MapsTo (fun t => (β t).base) (uIcc 0 1) (cyl δ) :=
    (shift_maps hb).comp hm
  have hz' : β 0 = ⟨tx b 0 + x, v⟩ := by unfold β; rw [hz]
  refine ⟨Lor.lives_iff.mpr ⟨β, hg', hm', hz'⟩, ?_⟩
  unfold disp shot Lor.exp Lor.pos
  rw [hg'.flow_eq hr hm' Subset.rfl hz', ← he]
  exact add_sub_add_left_eq_sub ..

lemma shoot_bound [Lor.GeoCore] {b u : ℝ} (hb : 0 ≤ b) (hu : u ≠ 0)
    (hr : (Lor.ofSlice g).Regular 2 (cyl δ))
    (hr' : (Lor.ofSlice (window g b u)).Regular 2 (cyl δ))
    {v : V 4} (hp : Fires δ (window g b u) (x, v)) :
    Fires δ g (tx b 0 + x, v) ∧
    jnorm 4 (disp δ g) (tx b 0 + x, v) =
      jnorm 4 (disp δ (window g b u)) (x, v) := by
  refine ⟨(shoot_out hb hu hr hp).1, ?_⟩
  rw [show (tx b 0 + x, v) = (tx b 0, (0 : V 4)) + (x, v) by simp,
    ← jnorm_comp_add_left]
  apply jnorm_congr
  have hc := (cdAt_pack (k := 1) (h := reg_flat) (x, v)).continuousAt
  filter_upwards [hc.tendsto.eventually (Lor.Lives.eventually_phase hp hr')] with p hp
  rcases p with ⟨p, q⟩
  rw [Prod.mk_add_mk, zero_add]
  exact (shoot_out hb hu hr (x := p) (v := q) hp).2

/-! ### Uniformity lemmas -/

variable {m : ι → G} {K : Set (V 4)}

lemma uniform_gamma (hc : IsCompact K) (hs : ∀ x ∈ K, Sliced (g x))
    (ht : ∀ x ∈ K, TendsCAt 5 l m g x) :
    ∃ B, ∀ᶠ i in l, ∀ x ∈ K, jnorm 4 (gamma (m i)) x ≤ B := by
  obtain ⟨B, hb⟩ := hc.exists_uniform_bound (l := l)
    (p := fun B z => jnorm 4 (gamma (m z.1)) z.2 ≤ B)
    (fun _ _ he _ hb => hb.trans he) (by
      intro x hx
      have ht' : TendsCAt 4 l (fun i => gamma (m i)) (gamma g) x :=
        ((ht x hx).christ (by decide) (hs x hx).det_ne).post smooth_contract.contDiffAt
      exact (Guard.bound_upper (ht'.tendsto_jnorm le_rfl)).exists)
  exact ⟨B, hb.all_of_nhdsSet⟩

def SpeedAt (g : G) (x : V 4) (B : ℝ) : Prop :=
  ∀ v, 0 ≤ v 0 → bil (g x) v v ≤ 0 → ‖v‖ ≤ B * v 0

lemma uniform_speed (hc : IsCompact K) (hs : ∀ x ∈ K, Sliced (g x))
    (ht : ∀ x ∈ K, TendsCAt 5 l m g x) :
    ∃ B, ∀ᶠ i in l, ∀ x ∈ K, SpeedAt (m i) x B := by
  obtain ⟨B, hb⟩ := hc.exists_uniform_bound (l := l)
    (p := fun B z => SpeedAt (m z.1) z.2 B)
    (fun _ _ he _ hv v hv0 hb =>
      (hv v hv0 hb).trans (mul_le_mul_of_nonneg_right he hv0)) (by
      intro x hx
      obtain ⟨b, _, h⟩ := (hs x hx).eventually_speed
      exact ⟨b, (ht x hx).tendsto.eventually h⟩)
  exact ⟨B, hb.all_of_nhdsSet⟩

/-- On compact sets, simultaneous control of the shots and their
displacement jets for all sufficiently small velocities. -/
lemma uniform_shots [Lor.GeoCore] [Lor.GeoConvergenceAPI]
    (hg : (Lor.ofSlice g).Regular 5 (cyl δ))
    (hr : ∀ᶠ i in l, (Lor.ofSlice (m i)).Regular 2 (cyl δ))
    (ht : ∀ x ∈ cyl δ, TendsCAt 5 l m g x)
    (hc : IsCompact K) (hs : K ⊆ cyl δ) :
    ∃ η > 0, ∃ B, ∀ᶠ i in l, ∀ x ∈ K, ∀ v : V 4, ‖v‖ < η →
      Fires δ (m i) (x, v) ∧ jnorm 4 (disp δ (m i)) (x, v) ≤ B := by
  have cp : IsCompact (K ×ˢ ({0} : Set (V 4))) := hc.prod isCompact_singleton
  obtain ⟨B, hb⟩ := cp.exists_uniform_bound (l := l)
    (p := fun B z => Fires δ (m z.1) z.2 ∧ jnorm 4 (disp δ (m z.1)) z.2 ≤ B)
    (fun _ _ he _ hb => ⟨hb.1, hb.2.trans he⟩) (by
      rintro ⟨x, v⟩ ⟨hx, rfl : v = 0⟩
      obtain ⟨hf, hd⟩ := shots_tend hg hr ht (hs hx)
      obtain ⟨b, hb⟩ := (Guard.bound_upper (hd.tendsto_jnorm le_rfl)).exists
      exact ⟨b, hf.and hb⟩)
  obtain ⟨_, hi, _, hn, hm⟩ := eventually_prod_iff.mp hb
  obtain ⟨η, hη, hn⟩ := (Metric.mem_nhdsSet_iff cp).mp hn
  refine ⟨η, hη, B, hi.mono fun i hi x hx v hv => hm hi (hn ?_)⟩
  exact Metric.mem_thickening_iff.mpr
    ⟨(x, 0), ⟨hx, rfl⟩, by simp [Prod.dist_eq, hv]⟩

/-! ### Actual chamber -/

open Merger BaseStation

def late : Filter (ℕ × ℕ) := comap Prod.fst atTop

lemma all_late {p : ℕ × ℕ → Prop} (h : ∀ᶠ nk in late, p nk) :
    ∀ᶠ n in atTop, ∀ k, p (n, k) :=
  (eventually_comap.mp h).mono fun _ h _ => h _ rfl

section Cover
variable [BaseStation]

def inner (δ : ℝ) := Cut.slab (-(3 * δ / 4)) P 0.12525

lemma inner_sub (hδ : 0 < δ) : inner δ ⊆ cyl δ :=
  fun _ hx =>
    ⟨lt_of_lt_of_le (by linarith only [hδ]) hx.1.1, hx.2.trans_lt (by norm_num)⟩

lemma cover_inner [BaseOK] (hδ : 0 < δ) (hx : x ∈ region (δ / 2)) :
    ∃ k : ℕ, ∃ y, y ∈ inner δ ∧ tx (k * P) 0 + y = x := by
  obtain ⟨k, hk, -⟩ := cover (δ := 3 * δ / 4) (by positivity)
    x (region_sub (by linarith only [hδ]) hx)
  refine ⟨k, _, ⟨hk.1, ?_⟩, add_sub_cancel ..⟩
  rw [Cut.r, sp_sub, sp_tx, sub_zero]
  exact hx.2

end Cover

variable [Run] [BaseStation] [IField]

def win (nk : ℕ × ℕ) := view nk.1 nk.2

variable [ITracks]

lemma wins_tend (ht : -IField.margin < x 0) (hx : rad (sp x) < 0.1302) :
    TendsCAt 5 late win BaseStation.gi x :=
  ((ITracks.window ht hx).of_le ((show (5 : ℕ∞ω) ≤ 41 by decide).trans high)).reindex
    (tendsto_deeper_of_fst (f := id) tendsto_comap)

lemma good_phys (hδ : δ < IField.margin) :
    ∀ᶠ n in atTop, ∀ x ∈ cyl δ, ContDiffAt ℝ ∞ (IField.phys n) x ∧ Sliced (IField.phys n x) :=
  ITracks.smooth.mono fun _ h x hx =>
    h x ((neg_lt_neg hδ).trans hx.1) (hx.2.trans (by norm_num))

variable [BaseOK]

lemma wins_reg (hδ : δ < IField.margin) :
    ∀ᶠ nk in late, (Lor.ofSlice (win nk)).Regular 2 (cyl δ) := by
  apply eventually_comap.mpr
  filter_upwards [good_phys hδ] with n h
  rintro ⟨n, k⟩ rfl
  have hb := mul_nonneg (Nat.cast_nonneg k) BaseOK.P_pos.le
  have hu := IField.unit_pos n (k * P)
  exact Lor.regular_ofSlice
    (fun _ hx => (h _ (shift_maps hb hx)).2.smul (inv_pos.mpr (pow_pos hu 2)))
    (isOpen_cyl _)
    (fun x hx => ((((h _ (shift_maps hb hx)).1.of_le (by decide)).comp x
      (contDiffAt_const.add contDiffAt_id)).const_smul _).contDiffWithinAt)

variable [IBase]

lemma chamber_uniform (hδ : δ ∈ Ioo 0 IField.margin) :
    ∃ K : ℚ, 0 < (K : ℝ) ∧ ∀ᶠ n in atTop,
      Speed (IField.phys n) δ K ∧
      (∃ B, ∀ x ∈ cyl δ, jnorm 4 (gamma (IField.phys n)) x ≤ B) := by
  have ht (x) (hx : x ∈ cell δ) : TendsCAt 5 late win BaseStation.gi x :=
    wins_tend ((neg_lt_neg hδ.2).trans_le hx.1.1) (hx.2.trans_lt (by norm_num))
  have hs (x) (hx : x ∈ cell δ) : Sliced (BaseStation.gi x) :=
    (IBase.sliced _ (hx.2.trans_lt (by norm_num))).smul (Real.exp_pos _)
  have hc : IsCompact (cell δ) := Cut.compact_slab ..
  obtain ⟨B, hg⟩ := uniform_gamma hc hs ht
  obtain ⟨b, hv⟩ := uniform_speed hc hs ht
  obtain ⟨K, hK⟩ := exists_rat_gt (max 0 b)
  obtain ⟨hK₀, hk⟩ := max_lt_iff.mp hK
  refine ⟨K, hK₀, ?_⟩
  filter_upwards [all_late hg, all_late hv] with n hg hv
  refine ⟨fun x hx v hn hp => ?_, B, fun x hx => ?_⟩
  · obtain ⟨k, he, -⟩ := cover hδ.1 x hx
    refine (hv k _ he v hp.le ?_).trans (mul_le_mul_of_nonneg_right hk.le hp.le)
    rw [win, view, window, add_sub_cancel, smul_bil]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hn.le
  · obtain ⟨k, he, -⟩ := cover hδ.1 x hx
    have hj := hg k _ he
    rwa [win, view, funext (gamma_window _ _ (IField.unit_pos _ _).ne'),
      jnorm_comp_add_left, add_sub_cancel] at hj

/-- Applying the compact estimates to a common cell in the window
coordinates yields estimates globally (in the inner region for
shots). We transfer shots from the windows; we do not need to fit
an a priori shot completely into a window. -/
public theorem chamber_buffer [Lor.GeoCore] [Lor.GeoConvergenceAPI]
    (hδ : δ ∈ Ioo 0 IField.margin) :
    ∀ᶠ n in atTop, Buffer δ (IField.phys n) ∧
      ∃ K : ℚ, 0 < (K : ℝ) ∧ Speed (IField.phys n) δ K := by
  have ht (x) (hx : x ∈ cyl δ) : TendsCAt 5 late win BaseStation.gi x :=
    wins_tend ((neg_lt_neg hδ.2).trans hx.1) (hx.2.trans (by norm_num))
  have hr : (Lor.ofSlice BaseStation.gi).Regular 5 (cyl δ) :=
    Lor.regular_ofSlice
      (fun _ hx => (IBase.sliced _ (hx.2.trans (by norm_num))).smul (Real.exp_pos _))
      (isOpen_cyl _) (fun _ hx => (ht _ hx).contDiffAt.contDiffWithinAt)
  have hr' := wins_reg hδ.2
  obtain ⟨η, hη, B, hs⟩ :=
    uniform_shots hr hr' ht (Cut.compact_slab ..) (inner_sub hδ.1)
  obtain ⟨K, hK, hk⟩ := chamber_uniform hδ
  filter_upwards [hk, all_late hs, all_late hr', good_phys hδ.2] with n hk hs hr' hp
  have hn := Lor.regular_ofSlice (fun _ hx => (hp _ hx).2) (isOpen_cyl _)
    (fun _ hx => (hp _ hx).1.contDiffWithinAt)
  refine ⟨⟨hn, hk.2, η, hη, B, ?_⟩, K, hK, hk.1⟩
  intro x hx v hv
  obtain ⟨k, y, hy, rfl⟩ := cover_inner hδ.1 hx
  obtain ⟨hf, hb⟩ := hs k y hy v hv
  have he := shoot_bound (mul_nonneg (Nat.cast_nonneg k) BaseOK.P_pos.le)
    (IField.unit_pos n _).ne' (hn.of_le (by decide)) (hr' k) hf
  exact ⟨he.1, he.2.trans_le hb⟩

end

/-! ## Spine

The axial data from which we will build the Fermi cylinder. Two
important margins:

* For uniform short shots, we stay in the inner region.
* Also, for any ζ > 0 specified in advance, we stay uniformly inside
  `region ζ`, as needed for the consensus argument.

Initially we only have the forward geodesic. It has the right bounds
for our purposes, since the actual example even has bounded velocity
in the log parametrization. We continue across the launch for the
collar. Also construct the parallel frame (with two-sided exponential
bounds) and seam logarithm germ.
-/

open Search _root_.Set _root_.Filter
open scoped _root_.Matrix Matrix.Norms.Elementwise Topology _root_.ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

variable {d : Data} {δ j C K ζ a q : ℝ} {c : Cand}

@[expose] public section

/-- The geodesic axis in log clock, a parallel frame, and a
transverse germ of initial velocities. -/
structure Spine (δ ζ a : ℝ) (c : Cand) where
  δ_pos : 0 < δ
  collar : a ∈ Ioc 0 1
  buffer : Buffer δ c.g
  p : ℝ → V 4
  v : ℝ → V 4
  P : ℝ → Endo
  p0 : p 0 = c.p 0
  v0 : v 0 = c.L • c.v 0
  P0 : P 0 = .id ℝ _
  dp ⦃q : ℝ⦄ : q ∈ spanQ a → HasDerivAt p (v q) q
  dv ⦃q : ℝ⦄ : q ∈ spanQ a → HasDerivAt v
    (-v q + (-gamma c.g (p q) (v q) : Endo) (v q)) q
  dP ⦃q : ℝ⦄ : q ∈ spanQ a → HasDerivAt P
    ((-gamma c.g (p q) (v q) : Endo).comp (P q)) q
  stays ⦃q : ℝ⦄ : q ∈ spanQ a → p q ∈ region (δ / 2)
  margin : ∀ᶠ z in 𝓝 (0 : V 4), ∀ q ∈ spanQ a, p q + z ∈ region ζ
  future : 0 < v 0 0
  speed : ∃ K > 0, ∀ q ∈ spanQ a, ‖v q‖ ≤ K * v q 0
  bound : ∃ B, ∀ q ∈ spanQ a, ‖v q‖ ≤ B
  Z : V 3 → V 4
  Z0 : Z 0 = 0
  smooth_Z : ∀ᶠ w in 𝓝 (0 : V 3), ContDiffAt ℝ ∞ Z w
  mark : ∀ᶠ w in 𝓝 (0 : V 3), shot δ c.g (p 0, Z w) = tx 0 (c.base + w)

lemma open_spanQ : IsOpen (spanQ a) := isOpen_Ioi

lemma pc_spanQ : IsPreconnected (spanQ a) := isPreconnected_Ioi

end

/-! ### Axis construction -/

/-- Extend nonnegative coordinates a bit into the past,
maintaining the properties `p`. -/
lemma pad {p : ℝ → Prop} (h : ∀ q : ℝ, 0 ≤ q → p q) (hn : ∀ᶠ q in 𝓝 (0 : ℝ), p q) :
    ∃ a : ℚ, (a : ℝ) ∈ Ioc 0 1 ∧ ∀ q ∈ spanQ a, p q := by
  obtain ⟨r, hr, hm⟩ := Metric.eventually_nhds_iff.mp hn
  obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (lt_min hr zero_lt_one)
  rw [lt_min_iff] at ha'
  refine ⟨a, ⟨ha, ha'.2.le⟩, fun q hq => ?_⟩
  rcases le_or_gt 0 q with hq' | hq'
  · exact h q hq'
  · apply hm
    rw [Real.dist_eq, sub_zero, abs_of_neg hq']
    exact (neg_lt.mp hq).trans ha'.1

/-- Room inside the two required regions. -/
def room (δ ζ : ℝ) : Set (V 4) :=
  {x | - min (δ / 2) (ζ / 2) < x 0 ∧ rad (sp x) < 0.1251}

lemma margin (δ) (hζ : 0 < ζ) :
    ∀ᶠ z in 𝓝 (0 : V 4), ∀ x ∈ room δ ζ, x + z ∈ region ζ := by
  have ht := (continuous_apply (0 : Fin 4) (A := fun _ => ℝ)).continuousAt (x := 0)
  have hr := (continuous_rad.comp (continuous_sp (n := 3))).continuousAt (x := 0)
  filter_upwards [ht.tendsto.eventually (lt_mem_nhds (neg_neg_of_pos (half_pos hζ))),
    hr.tendsto.eventually (gt_mem_nhds (show rad (sp (0 : V 4)) < 0.0001 by norm_num))]
      with z ht hr x hx
  constructor
  · calc -ζ = -(ζ / 2) + -(ζ / 2) := by ring
         _ ≤ x 0 + z 0 := add_le_add ((neg_le_neg (min_le_right ..)).trans hx.1.le) ht.le
  · rw [sp_add]
    exact (rad_add_le ..).trans ((add_le_add hx.2.le hr.le).trans (by norm_num))

section

variable (δ c)

def path (t : ℝ) := c.gL.flow (cyl δ) (c.curve 0) t
def pos (q : ℝ) : V 4 := (path δ c (aff c.L q)).base
def vel (q : ℝ) := rem c.L q • (path δ c (aff c.L q)).vec
def Lives (q : ℝ) := c.gL.Lives (cyl δ) (c.curve 0) (aff c.L q)

variable {δ c} [Lor.GeoCore]

lemma path_eq (h : Ray c.gL (cyl δ) c.curve c.L) (hq : 0 ≤ q) :
    path δ c (aff c.L q) = c.phase q :=
  (h.eq_flow (aff_maps h.pos hq)).symm.trans (congrArg _ (fromAff_aff h.pos q))

lemma path_deriv (hr : c.gL.Regular 2 (cyl δ)) (hq : Lives δ c q) :
    HasDerivAt (pos δ c) (vel δ c q) q ∧
    HasDerivAt (vel δ c) (-vel δ c q +
      (-gamma c.g (pos δ c q) (vel δ c q) : Endo) (vel δ c q)) q := by
  have hg := (Lor.geoOn_flat_iff _).mp (hr.geoOn_flow (c.curve 0)) _ hq
  have hn := (hr.isOpen_life _).mem_nhds hq
  refine ⟨(hg.1.hasDerivAt hn).scomp q (aff_deriv c.L q), ?_⟩
  have hm : HasDerivAt (rem c.L) (-rem c.L q) q := by
    simpa only [mul_neg, mul_one] using!
      (hasDerivAt_id' q).neg.exp.const_mul c.L
  rw [add_comm]
  simpa only [vel, neg_apply, map_smul, smul_apply,
    gamma_apply, neg_smul, smul_neg] using! hm.smul
    ((hg.2.hasDerivAt hn).scomp q (aff_deriv c.L q))

lemma path_pad (h : Weak d δ j C c) (hr : Ray c.gL (cyl δ) c.curve c.L)
    {B : ℝ} (hv : ∀ q : ℝ, 0 ≤ q → rem c.L q * ‖c.v q‖ ≤ B)
    (hδ : 0 < δ) (hζ : 0 < ζ) :
    ∃ a : ℚ, (a : ℝ) ∈ Ioc 0 1 ∧ ∀ q ∈ spanQ a,
      Lives δ c q ∧ pos δ c q ∈ room δ ζ ∧ ‖vel δ c q‖ < B + 1 := by
  have hp (q : ℝ) (hq : 0 ≤ q) :
      Lives δ c q ∧ pos δ c q ∈ room δ ζ ∧ ‖vel δ c q‖ < B + 1 := by
    rw [pos, vel, path_eq hr hq, norm_smul, Real.norm_of_nonneg (rem_pos hr.pos q).le]
    exact ⟨hr.lives (aff_maps hr.pos hq),
      ⟨(neg_neg_of_pos (lt_min (half_pos hδ) (half_pos hζ))).trans_le (h.clock _ hq),
        (h.stays _ hq).trans_lt (by norm_num)⟩, (hv q hq).trans_lt (lt_add_one _)⟩
  refine pad hp ?_
  obtain ⟨hl, hp, hv⟩ := hp 0 le_rfl
  obtain ⟨dp, dv⟩ := path_deriv hr.reg hl
  have ho : IsOpen (room δ ζ) :=
    (isOpen_lt continuous_const (continuous_apply 0)).inter
      (isOpen_lt (continuous_rad.comp continuous_sp) continuous_const)
  exact ((aff_deriv c.L 0).continuousAt.tendsto.eventually
    (Lor.Lives.eventually_time hl hr.reg)).and ((dp.continuousAt.eventually
      (ho.eventually_mem hp)).and (dv.continuousAt.norm.eventually (gt_mem_nhds hv)))

end

lemma seam_logs [Lor.GeoAPI] (hb : Buffer δ c.g) {x}
    (hx : x ∈ cyl δ) (hx0 : tx 0 c.base = x) :
    ∃ Z : V 3 → V 4, Z 0 = 0 ∧ ∀ᶠ w in 𝓝 (0 : V 3),
      ContDiffAt ℝ ∞ Z w ∧ shot δ c.g (x, Z w) = tx 0 (c.base + w) := by
  obtain ⟨U, hn, hu, hm⟩ := hb.reg₂.exists_normal hx univ_mem
  have hs := hm.trans inter_subset_left
  let f (w : V 3) := tx 0 (c.base + w)
  have hf : ContDiff ℝ ∞ f := contDiff_const.tx (contDiff_const.add contDiff_id)
  have he : f 0 = x := by unfold f; rw [add_zero, hx0]
  refine ⟨fun w => (c.gL.log U x (f w)).vec, ?_, ?_⟩
  · exact congrArg Tangent.vec ((congrArg (c.gL.log U x) he).trans (hn.log_self hu))
  · have h0 := hf.continuous.tendsto 0
    rw [he] at h0
    filter_upwards [h0.eventually (hn.isOpen.eventually_mem hu)] with w hw
    constructor
    · have hd := hn.cdAt_log_of_regular (k := ∞) (hb.reg.mono hn.isOpen hs) (by decide)
        le_rfl hu hw
      exact cdAt_flat_iff.mp (cdAt_flat_tangent.mp (hd.comp (M := flat 3)
        (N := flat 4 ×ᵐ flat 4) (f := fun w => (x, f w)) w
        ((cdAt_iff_contDiffAt (flat 3) (flat 4 ×ᵐ flat 4)).mpr
          (contDiffAt_const.prodMk hf.contDiffAt)))).2
    · exact (congrArg Tangent.base ((hn.lives_log hu hw).flow_mono hb.reg₂ hs)).trans
        (hn.exp_log hu hw)

lemma frame {A : ℝ → Endo} (ha : 0 < a) (hA : ContinuousOn A (spanQ a)) :
    ∃ P : ℝ → Endo, P 0 = .id ℝ _ ∧ ∀ q ∈ spanQ a, HasDerivAt P ((A q).comp (P q)) q := by
  obtain ⟨P, hp, hd⟩ := exists_homogeneous_ode pc_spanQ
    ((ContinuousLinearMap.compL ℝ (V 4) (V 4) (V 4)).continuous.comp_continuousOn hA)
    (zero_spanQ ha) (.id ℝ _)
  exact ⟨P, hp, fun q hq => (hd q hq).hasDerivAt (open_spanQ.mem_nhds hq)⟩

public theorem exists_spine [Lor.GeoAPI] (h : Weak d δ j C c) (hb : Buffer δ c.g)
    (hδ : 0 < δ) (hζ : 0 < ζ) (hL : 0 < c.L) (hK : 0 < K) (hs : Speed c.g δ K)
    (hv : ∃ B, ∀ q : ℝ, 0 ≤ q → rem c.L q * ‖c.v q‖ ≤ B) :
    ∃ a : ℚ, Nonempty (Spine δ ζ a c) := by
  obtain ⟨B, hv⟩ := hv
  have hr := h.ray hL hδ hb.reg₂ (fun _ => h.p_mem hδ)
  obtain ⟨a, ha, hq⟩ := path_pad h hr hv hδ hζ
  have hd {q} (hq' : q ∈ spanQ a) := path_deriv hb.reg₂ (hq q hq').1
  have hm {q} (hq' : q ∈ spanQ a) : pos δ c q ∈ region (δ / 2) :=
    ⟨(neg_le_neg (min_le_left ..)).trans (hq q hq').2.1.1.le,
      (hq q hq').2.1.2.le.trans (by norm_num)⟩
  have hx {q} (hq' : q ∈ spanQ a) := region_sub (half_lt_self hδ) (hm hq')
  have he : pos δ c 0 = c.p 0 := congrArg Tangent.base (path_eq hr le_rfl)
  have he' : vel δ c 0 = c.L • c.v 0 := by rw [vel, rem_zero, path_eq hr le_rfl]; rfl
  obtain ⟨Z, hz, hn⟩ := seam_logs hb (hx (zero_spanQ ha.1)) (h.tx_base.trans he.symm)
  have hA : ContinuousOn (fun q => (-gamma c.g (pos δ c q) (vel δ c q) : Endo)) (spanQ a) :=
    fun _ hq' => (((hb.smooth_gamma (hx hq')).continuousAt.comp
      (hd hq').1.continuousAt).clm_apply (hd hq').2.continuousAt).neg.continuousWithinAt
  obtain ⟨P, hp, hP⟩ := frame ha.1 hA
  refine ⟨a, ⟨{
    δ_pos := hδ
    collar := ha
    buffer := hb
    p := pos δ c
    v := vel δ c
    P := P
    p0 := he
    v0 := he'
    P0 := hp
    dp := fun _ hq => (hd hq).1
    dv := fun _ hq => (hd hq).2
    dP := fun q => hP q
    stays := @hm
    margin := (margin δ hζ).mono fun _ hz q hq' => hz _ (hq q hq').2.1
    future := by rw [he']; exact mul_pos hL (h.initial_pos hδ)
    speed := ⟨K, hK, ?_⟩
    bound := ⟨B + 1, fun q hq' => (hq q hq').2.2.le⟩
    Z := Z
    Z0 := hz
    smooth_Z := hn.mono fun _ h => h.1
    mark := hn.mono fun _ h => h.2 }⟩⟩
  intro q hq'
  have hc : c.gL.IsCausal (path δ c (aff c.L q)) :=
    (Lor.Lives.flow_causal_iff (hq q hq').1 hb.reg₂).mpr hr.causal0
  have hpos := (rem_pos hL q).le
  rw [vel, norm_smul, Real.norm_of_nonneg hpos, Pi.smul_apply, smul_eq_mul, mul_left_comm K]
  exact mul_le_mul_of_nonneg_left (speed_bound h hs (hx hq') hc) hpos

/-! ### Axis calculus and bounds -/

namespace Spine

variable (s : Spine δ ζ a c)

public lemma here (hq : q ∈ spanQ a) : s.p q ∈ cyl δ :=
  region_sub (half_lt_self s.δ_pos) (s.stays hq)

include s in
public lemma zero : 0 ∈ spanQ a := zero_spanQ s.collar.1

@[expose] public def A (q : ℝ) : Endo := -gamma c.g (s.p q) (s.v q)

lemma step {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' : ℝ → E} {n : ℕ} (h : ContDiffOn ℝ n f' (spanQ a))
    (hd : ∀ q ∈ spanQ a, HasDerivAt f (f' q) q) :
    ContDiffOn ℝ n.succ f (spanQ a) := by
  rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen open_spanQ]
  exact ⟨fun _ hq => (hd _ hq).differentiableAt.differentiableWithinAt,
    by simp, h.congr fun _ hq => (hd _ hq).deriv⟩

lemma smooth_A {k : ℕ∞ω} (hk : k ≤ ∞)
    (hp : ContDiffOn ℝ k s.p (spanQ a)) (hv : ContDiffOn ℝ k s.v (spanQ a)) :
    ContDiffOn ℝ k s.A (spanQ a) :=
  (((show ContDiffOn ℝ k (gamma c.g) (cyl δ) from
      fun _ hx => ((s.buffer.smooth_gamma hx).of_le hk).contDiffWithinAt).comp hp
      (fun _ => s.here)).clm_apply hv).neg

public lemma smooth :
    ContDiffOn ℝ ∞ s.p (spanQ a) ∧ ContDiffOn ℝ ∞ s.v (spanQ a) ∧
      ContDiffOn ℝ ∞ s.P (spanQ a) := by
  simp only [contDiffOn_infty, ← forall_and]
  intro n
  induction n with
  | zero =>
    simp only [Nat.cast_zero, contDiffOn_zero]
    exact ⟨fun _ hq => (s.dp hq).continuousAt.continuousWithinAt,
      fun _ hq => (s.dv hq).continuousAt.continuousWithinAt,
      fun _ hq => (s.dP hq).continuousAt.continuousWithinAt⟩
  | succ n ih =>
    obtain ⟨hp, hv, hP⟩ := ih
    have hA := s.smooth_A (by exact_mod_cast le_top (a := (n : ℕ∞))) hp hv
    exact ⟨step hv (fun _ h => s.dp h),
      step (hv.neg.add (hA.clm_apply hv)) (fun _ h => s.dv h),
      step (hA.clm_comp hP) (fun _ h => s.dP h)⟩

public lemma parallel (hq : q ∈ spanQ a) (w : V 4) :
    HasDerivAt (fun t => s.P t w) (s.A q (s.P q w)) q := by
  simpa only [map_zero, add_zero] using! (s.dP hq).clm_apply (hasDerivAt_const q w)

lemma parallel_v (hq : q ∈ spanQ a) :
    HasDerivAt (fun t => Real.exp t • s.v t)
      (s.A q (Real.exp q • s.v q)) q := by
  have alg (x y : V 4) : -x + y + x = y := by rw [add_right_comm, neg_add_cancel, zero_add]
  simpa only [smul_add, smul_neg, map_smul, alg] using! (Real.hasDerivAt_exp q).smul (s.dv hq)

/-- The initial log-clock velocity transports to a multiple
of the current velocity. -/
public lemma carry (hq : q ∈ spanQ a) : s.P q (s.v 0) = Real.exp q • s.v q := by
  have hc := (s.smooth_A le_rfl s.smooth.1 s.smooth.2.1).continuousOn
  exact unique_homogeneous_ode (δ := fun q => Real.exp q • s.v q) pc_spanQ hc
    (fun t ht => (s.parallel ht (s.v 0)).hasDerivWithinAt)
    (fun t ht => (s.parallel_v ht).hasDerivWithinAt) s.zero
    (by rw [s.P0, Real.exp_zero, one_smul]; rfl) hq

public lemma p_bound : ∃ B, ∀ q ∈ spanQ a, ‖s.p q - s.p 0‖ ≤ B * |q| := by
  obtain ⟨B, hb⟩ := s.bound
  refine ⟨B, fun q hq => ?_⟩
  simpa only [sub_zero] using! Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (s.dp ht).hasDerivWithinAt) hb (convex_Ioi _) s.zero hq

lemma A_bound : ∃ B, ∀ q ∈ spanQ a, ‖s.A q‖ ≤ B := by
  obtain ⟨G, hg⟩ := s.buffer.gamma_jet
  obtain ⟨B, hb⟩ := s.bound
  refine ⟨G * B, fun q hq => ?_⟩
  rw [A, norm_neg]
  have hg := (norm_le_jnorm ..).trans (hg _ (s.here hq))
  exact ((gamma _ _).le_opNorm _).trans
    (mul_le_mul hg (hb q hq) (norm_nonneg _) ((norm_nonneg (gamma _ _)).trans hg))

lemma gronwall {B r : ℝ} (hb : ∀ q ∈ spanQ a, ‖s.A q‖ ≤ B)
    (hq : q ∈ spanQ a) (hr : r ∈ spanQ a) (w : V 4) :
    ‖s.P r w‖ ≤ Real.exp (B * |r - q|) * ‖s.P q w‖ := by
  have hm : uIcc q r ⊆ spanQ a := ordConnected_Ioi.uIcc_subset hq hr
  rw [mul_comm, ← gronwallBound_ε0]
  refine norm_le_gronwall (fun t ht => (s.parallel (hm ht) w).hasDerivWithinAt) le_rfl ?_
  intro t ht
  rw [add_zero]
  exact ((s.A t).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hb t (hm ht)) (norm_nonneg _))

/-- With controlled Christoffels and velocity the linear
parallel equation has bounded coefficients. Hence frame and
inverse frame have at most exponential growth. -/
public lemma P_bound : ∃ B, ∀ q ∈ spanQ a,
    ‖s.P q‖ ≤ Real.exp (B * |q|) ∧ ∀ w, ‖w‖ ≤ Real.exp (B * |q|) * ‖s.P q w‖ := by
  obtain ⟨B, hb⟩ := s.A_bound
  refine ⟨B, fun q hq =>
    ⟨(s.P q).opNorm_le_bound (Real.exp_pos _).le (fun w => ?_), fun w => ?_⟩⟩
  · simpa only [sub_zero, s.P0] using! s.gronwall hb s.zero hq w
  · simpa only [zero_sub, abs_neg, s.P0] using! s.gronwall hb hq s.zero w

end Spine

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.Fermi
