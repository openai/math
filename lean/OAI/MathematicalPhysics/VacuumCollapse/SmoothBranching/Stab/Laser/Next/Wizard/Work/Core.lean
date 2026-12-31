module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Next.Wizard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.PanelAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.StabPBConvert
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Cipher
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabRegUltra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith

/-!
# Preparation for the choice of the two continuation annuli

Here we consider reference configurations (`Start`) and column data
(`Page`). In this folder we show how they provide both deck configurations
required in `Wizard`: shrinking and expanding (cf. Hn3, Xo1 and Ah3;
see `Wizard.Annulus` for the correspondence). This side of the proof includes no WKB estimates.
It is extracted from laser design at the reference (ordinary finite-level
parameters); deck choice does not yet see a large frequency.

This file: common periodization, projection and regularity tools;
geometric margin for changing chamber, ray transfer.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Next.Wizard.Work

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section
open Cone.Extensions SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix Ultra.UPar

open Ha EAlg WJ Ultra Ground _root_.Set _root_.Filter
open scoped Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

variable {θ : Turf} {s : Run θ} {m : Wedge.Mold} {b : Beam}

def Q (θ : Turf) : ℕ := θ.S / 10 ^ 15

structure Mantle (s : Run θ) (m : Wedge.Mold) (r : Wedge.Ref θ.a) : Prop where
  period : r.P = s.P
  radius : r.R = 0.133
  ref : EqOn r.g (met s.u) (sp ⁻¹' ki)
  built : m.Built r

/-- Common starting conditions. -/
structure Start (s : Run θ) (m : Wedge.Mold) (b : Beam) : Prop where
  valid : θ.Valid
  period : 1 ≤ s.P
  cipher : Cipher s.setup s.east ⊤ s.P
  west_equation : ∀ t, ∀ x ∈ ki, s.setup.shrink.F s.u t x = 0
  good : ∀ t, ∀ x ∈ ki, Reduced.Good (s.u t x)
  out : Outflow (met s.u) (Icc 0.112 0.133)
  east : StudioE s.east s.xi s.cap s.v ⊤ s.P
  pairing : Pairing s.east s.xi s.cap s.u s.v
  guarded : Guard θ s.east s.xi s.cap s.v s.P
  iso_u : (Iso (Q θ) univ).mem s.u
  iso_v : (Iso (Q θ) univ).mem s.v
  per_u : Function.Periodic s.u s.P
  per_v : Function.Periodic s.v s.P
  mantle : ∃ r, Mantle s m r
  locus : s.setup.locus ⊆ m.cap (-2)
  rays_per : Ray.BeamPer b s.P
  west_ray {x : Sp} (hx : rad (sp x) < 0.133) (hf : -1 ≤ m.f x) :
    Ray.At b (met s.u) (Q θ) x
  east_ray {x : Sp} (hx : sp x ∈ ke s.cap) :
    Ray.At (Ray.swap b) (met s.v) (Q θ) x

structure Page (s : Run θ) (a : Hy (Album θ)) : Prop where
  u : a.band.u ≲g[Iso (Q θ) univ] 1
  v : a.v ≲g[Iso (Q θ) univ] 1
  dial : a.xi ≲g[slotsGauge] 1
  west : Ev (∀ t, ∀ x ∈ ki, s.setup.shrink.dF s.u a.band.u t x = 0)
  east : Ev (Variation s.east s.xi s.cap s.u s.v a.band.u a.v a.xi)

def Echo (s : Run θ) (a : Album θ) :=
  Function.Periodic a.band.u s.P ∧ Function.Periodic a.v s.P

structure Plays (s : Run θ) (d : Deck) (n : ℕ)
    (M : Album θ →ₗ[ℝ] Request) : Prop where
  column {a : Hy (Album θ)} (h : Page s a) : d.Column (fuel n) (M a)
  shifts {a : Album θ} (h : Echo s a) : Shifts d.active (tx d.P 0) (M a).2.uncurry

/-! ## Regularity reserves -/

structure Levels (θ : Turf) (n r : ℕ) : Prop where
  base : 1000 * W ≤ n
  large : 100 * W ≤ 2 * fuel n
  room : 2 * fuel n + 7 ≤ Q θ
  reserve : Q θ ≤ r

lemma Start.lw (h : Start s m b) : Levels θ (West.target θ) (West.reserve θ) := by
  unfold West.target West.reserve
  constructor <;> simp only [fuel, Q, W] <;> upar at h.valid.tower

lemma Start.least (h : Start s m b) : Levels θ (East.target θ) (East.reserve θ) := by
  unfold East.target East.reserve Turf.pitch Turf.sound Turf.cash
  constructor <;> simp only [fuel, Q, W] <;> upar at h.valid.tower

lemma Levels.le {n r : ℕ} (h : Levels θ n r) : 2 * fuel n ≤ r :=
  (Nat.le_add_right ..).trans (h.room.trans h.reserve)

lemma Start.large (h : Start s m b) : 100 * W ≤ Q θ :=
  h.lw.large.trans ((Nat.le_add_right ..).trans h.lw.room)

/-! ## Periodization and projection -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k q : ℕ}

lemma compact_shift {P : ℝ} (hP : 0 < P) (x : Sp) :
    ∃ z : ℤ, (x + z • tx P 0 : Sp) 0 ∈ Icc 0 P := by
  obtain ⟨z, hz⟩ := (existsUnique_add_zsmul_mem_Ico hP (x 0) 0).exists
  rw [zero_add] at hz
  exact ⟨z, by simpa only [Pi.add_apply, Pi.smul_apply, tx_zero] using Ico_subset_Icc_self hz⟩

lemma jnorm_per {p : Sp} {f : Sp → E} (h : Function.Periodic f p) (x : Sp) :
    jnorm k f (x + p) = jnorm k f x := by
  rw [← jnorm_comp_add_right, funext h]

lemma iso_cd [CompleteSpace E] {u : Ground E} (h : (Iso q univ).mem u)
    (hk : k + 1 ≤ q) : ContDiff ℝ k u.uncurry := by
  obtain ⟨_, h⟩ := h
  have c := Iso_class (Iso_of_le h hk) isOpen_univ
  exact contDiff_iff_contDiffAt.mpr fun x => by simpa using c (x 0) trivial (sp x)

open PDE in
lemma periodic_iso {f : Sp → E} {P : ℝ} (hP : 0 < P)
    (cd : ContDiff ℝ k f) (hp : Function.Periodic f (tx P 0)) (hs : PerOn univ f) :
    (Iso k univ).mem (curry f) := by
  obtain ⟨C, hC⟩ := (isCompact_slabReps (isCompact_Icc (a := 0) (b := P))).bddAbove_image
    cd.continuous_jnorm.continuousOn
  have hu : (curry f).Class k univ := fun _ _ _ => by rw [uncurry_curry]; exact cd.contDiffAt
  refine ⟨max 0 C, (Iso_jnorm_iff .univ hu).mpr ⟨le_max_left .., fun x _ => ?_⟩⟩
  obtain ⟨z, hz⟩ := compact_shift hP x
  obtain ⟨n, hn⟩ := exists_reduce4 (x + z • tx P 0)
  have pn : Function.Periodic f (latt4 n) := fun _ => hs.add_latt4 trivial n
  rw [uncurry_curry, ← jnorm_per (hp.zsmul z), ← jnorm_per pn, ← hn]
  exact le_max_of_le_right (hC ⟨_, reduce4_mem_slabReps hz, rfl⟩)

variable {a b' : ℝ}

lemma rad_sp : Continuous (rad ∘ sp : Sp → ℝ) :=
  continuous_rad.comp continuous_sp

def brim (a b : ℝ) (x : Sp) := Real.smoothTransition ((b - rad (sp x)) / (b - a))

lemma brim_one (hab : a < b') {x : Sp} (hx : rad (sp x) ≤ a) :
    brim a b' x = 1 :=
  Real.smoothTransition.one_of_one_le ((le_div_iff₀ (by linarith)).mpr (by linarith))

lemma brim_zero (hab : a < b') {x : Sp} (hx : b' ≤ rad (sp x)) :
    brim a b' x = 0 :=
  Real.smoothTransition.zero_iff_nonpos.mpr
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

lemma brim_cd {n : ℕ∞} (ha : 0 < a) (hab : a < b') : ContDiff ℝ n (brim a b') := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : sp x = 0
  · have hl : rad (sp x) < a := by simpa [hx]
    apply (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
    exact (rad_sp.continuousAt.eventually (gt_mem_nhds hl)).mono fun _ h => brim_one hab h.le
  · exact Real.smoothTransition.contDiff.contDiffAt.comp x
      ((contDiffAt_const.sub ((contDiffAt_rad hx).comp x contDiff_sp.contDiffAt)).div_const _)

def tiled (r t : ℝ) (e : E) (f : Sp → E) : Sp → E :=
  PDE.periodize4 fun x => e + brim r t x • (f x - e)

variable {r t P : ℝ} {e : E} {f : Sp → E}

lemma tiled_eq (hrt : r < t) (ht : t < 1/2) {x : Sp} (hx : rad (sp x) ≤ r) :
    tiled r t e f x = f x := by
  unfold tiled
  rw [PDE.periodize4_eq _ ((norm_le_rad _).trans_lt (hx.trans_lt (hrt.trans ht))),
    brim_one hrt hx, one_smul, add_sub_cancel]

lemma tiled_cd {n : ℕ∞} (hr : 0 < r) (hrt : r < t) (ht : t < 1/2)
    (cd : ∀ x, rad (sp x) ≤ t → ContDiffAt ℝ n f x) :
    ContDiff ℝ n (tiled r t e f) := by
  refine PDE.contDiff_periodize4 (contDiff_iff_contDiffAt.mpr fun x => ?_) ht (a := e) ?_
  · rcases le_or_gt (rad (sp x)) t with h | h
    · exact contDiffAt_const.add
        ((brim_cd hr hrt).contDiffAt.smul ((cd _ h).sub contDiffAt_const))
    · apply (contDiffAt_const (c := e)).congr_of_eventuallyEq
      filter_upwards [rad_sp.continuousAt.eventually (lt_mem_nhds h)] with y hy
      rw [brim_zero hrt hy.le, zero_smul, add_zero]
  · intro x hx
    rw [brim_zero hrt (hx.le.trans (norm_le_rad _)), zero_smul, add_zero]

lemma tiled_echo (hp : Function.Periodic f (tx P 0)) :
    Function.Periodic (tiled r t e f) (tx P 0) := by
  intro x
  have h : PDE.reduce4 (x + tx P 0) = PDE.reduce4 x + tx P 0 := by
    simp [PDE.reduce4, ← tx_add, sp_add]
  simp [tiled, PDE.periodize4, h, hp _, brim, sp_add]

end

section

/-- Main condition on the deck height. -/
structure Height (d : Deck) (P : ℝ) (f : Scalar) : Prop where
  radius : d.R ∈ Icc 0.05 0.25
  profile : Profile ⊤ (curry d.h)
  echo : Function.Periodic d.h (tx P 0)
  core {x : Sp} (hx : rad (sp x) ≤ d.R) : d.h x = f x
  deep {x : Sp} (hx : d.h x ≤ 4) : rad (sp (PDE.reduce4 x)) < d.R

variable {d : Deck} {P : ℝ} {f : Scalar}

open scoped _root_.ContDiff

lemma tiled_height (hr : d.R ∈ Icc 0.05 0.25) (cd : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f (tx P 0))
    (hi : ∀ x, d.R ≤ rad (sp x) → 5 ≤ f x)
    (he : d.h = tiled d.R 0.4 5 f) : Height d P f := by
  have r := hr.1
  have rt := hr.2
  refine ⟨hr, ?_, he ▸ tiled_echo hp, fun hx => ?_, fun {x} hx => ?_⟩
  · rw [he]
    constructor
    · rw [uncurry_curry]
      exact tiled_cd (by linarith) (by linarith) (by norm_num) fun _ _ => cd.contDiffAt
    · exact fun t => PDE.perOn_periodize4 _ t (mem_univ _)
  · rw [he, tiled_eq (by linarith) (by norm_num) hx]
  · by_contra! h
    rw [he, tiled, PDE.periodize4, smul_eq_mul] at hx
    have h0 : 0 ≤ brim d.R 0.4 (PDE.reduce4 x) := Real.smoothTransition.nonneg _
    linarith [mul_nonneg h0 (sub_nonneg.mpr (hi _ h))]

lemma Height.inside (h : Height d P f) (x : Sp) (hx : d.h x ≤ 4) : sp x ∈ ball d.R := by
  obtain ⟨z, hz⟩ := PDE.exists_reduce4 x
  have hy := h.deep hx
  rw [hz, PDE.sp_add_latt4] at hy
  exact ⟨z, hy⟩

lemma Height.cd (h : Height d P f) : ContDiff ℝ ∞ d.h := by simpa using h.profile.cd

lemma Height.copies (h : Height d P f) (t : ℝ) {A : Set (V 3)}
    (hA : ∀ x, x ∈ A ↔ rad x < d.R ∧ f (tx t x) < 0) :
    d.shop.inner t = Ha.copies A := by
  ext x
  have core {y : V 3} (hy : rad y < d.R) : d.h (tx t y) = f (tx t y) :=
    h.core (by simpa using hy.le)
  change d.h (tx t x) < 0 ↔ _
  constructor
  · intro hx
    obtain ⟨z, hz⟩ : x ∈ ball d.R := by simpa using h.inside _ (hx.le.trans (by norm_num))
    exact ⟨z, (hA _).mpr ⟨hz, by rw [← core hz]; exact (h.profile.per t x z).trans_lt hx⟩⟩
  · rintro ⟨z, hz⟩
    obtain ⟨h1,h2⟩ := (hA _).mp hz
    rw [← core h1] at h2
    exact (h.profile.per t x z).symm.trans_lt h2

lemma hem_one {x : Sp} (hx : -d.depth ≤ d.h x) : d.hem x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma Height.hem {n : ℕ∞} (h : Height d P f) : ContDiff ℝ n d.hem :=
  Real.smoothTransition.contDiff.comp (contDiff_const.add (contDiff_const.mul
    ((h.cd.of_le (WithTop.coe_le_coe.mpr le_top)).add contDiff_const)))

lemma Height.open_active (h : Height d P f) : IsOpen d.active :=
  (isOpen_lt rad_sp continuous_const).inter (isOpen_lt continuous_const h.cd.continuous)

end

structure Dressed (d : Deck) (P : ℝ) (k : ℕ) (g : TenField) : Prop where
  ext : d.Ext k d.u
  periodic : Function.Periodic d.u P
  core {x : Sp} (hx : rad (sp x) ≤ d.R) : d.u.uncurry x = g x

/-- Extend a basic field to the torus and project. -/
def dress (r t : ℝ) (g : TenField) : State := fun s =>
  ballStencil.extendPhys (ball r) (curry (tiled r t 0 g) s)

variable {d : Deck} {P : ℝ} {k : ℕ}

lemma dressed [PanelAPI] (hP : 0 < P) (hr : d.R ∈ Icc 0.05 0.25)
    {t : ℝ} (hrt : d.R < t) (ht : t < 1/2) {g : TenField}
    (cd : ∀ x, rad (sp x) ≤ t → ContDiffAt ℝ (k+6 : ℕ) g x)
    (hp : Function.Periodic g (tx P 0))
    (he : d.u = dress d.R t g) : Dressed d P k g := by
  have spper : PDE.PerOn univ (tiled d.R t 0 g) := PDE.perOn_periodize4 _
  have iso : (Iso (k+6) univ).mem (curry (tiled d.R t 0 g)) :=
    periodic_iso hP (tiled_cd (lt_of_lt_of_le (by norm_num) hr.1) hrt ht cd)
      (tiled_echo hp) spper
  obtain ⟨i,p,c,z⟩ := (PanelAPI.projects_ball hr).iso iso spper
  constructor
  · rw [he]
    exact ⟨i, p, fun _ => z _ trivial⟩
  · intro s
    rw [he]
    unfold dress
    congr 1
    funext x
    simpa [Ground.curry, ← tx_add] using tiled_echo (r := d.R) (t := t) (e := 0) hp (tx s x)
  · intro x hx
    rw [he]
    refine (c (x 0) trivial hx).trans ?_
    rw [Ground.curry, tx_sp, tiled_eq hrt ht hx]

lemma echo_uncurry {u : State} (hp : Function.Periodic u P) :
    Function.Periodic u.uncurry (tx P 0) := by
  intro x
  simp [Ground.uncurry, sp_add, hp _]

lemma jet_iso {u : Hy State} {q : ℕ} (hu : u ≲g[Iso q univ] 1) (hk : k + 1 ≤ q)
    (x : Hy Sp) : JetAt .base k 1 u.uncurry x := by
  obtain ⟨B,hB,b⟩ := hu
  refine ⟨?_, Budget.Bound.trans (.of_le (.of_forall (jnorm_nonneg ..)) ?_) b⟩
  · filter_upwards [hB] with _ h
    exact (iso_cd ⟨_, h⟩ hk).contDiffAt
  · filter_upwards [hB] with _ h
    exact Iso_jnorm (Iso_of_le h hk) isOpen_univ trivial

lemma Start.cd_u (h : Start s m b) (hk : k + 1 ≤ Q θ) : ContDiff ℝ k s.u.uncurry :=
  iso_cd h.iso_u hk

lemma Start.cd_v (h : Start s m b) (hk : k + 1 ≤ Q θ) : ContDiff ℝ k s.v.uncurry :=
  iso_cd h.iso_v hk

/-! ## Margin at both edges of the overlap

At the reference, the forward switch and its inverse are regular on
the closed overlap and hence on a slightly larger ring. Similarly,
the I field obtained by switching back from E has radial outflow on
such a ring (we include a tilt for the lifetime argument).
-/

open World

/-- Metric variable transported *back* to the shrinking chamber. -/
def back (s : Run θ) (x : Sp) : Ten ℝ := repass (switch x) (s.v.uncurry (switch x))

def normal : Sp → V 4 := grad (rad ∘ sp)

def flux (q : Ten ℝ) (x : Sp) (ε : ℝ) :=
  let c := Cone.ofSlice (Reduced.decode q)
  c.temporal (normal x) ∧ c.temporal (normal x - ε • Pi.single 0 1)

def Gates (s : Run θ) (ε : ℝ) (y : Sp) :=
  Portal y (s.u.uncurry (switch y)) ∧ RePortal y (s.v.uncurry y) ∧
  flux (repass y (s.v.uncurry y)) (switch y) ε

variable {x y : Sp}

lemma normal_eq (h : sp x = sp y) : normal x = normal y := by
  unfold normal
  rw [← add_sub_cancel y x, ← grad_translate]
  simp [Function.comp_def, sp_add, sp_sub, h]

lemma echoed {u : State} (hp : Function.Periodic u P) :
    Function.Periodic (fun x => u.uncurry (switch x)) (tx P 0) := by
  intro x
  dsimp only
  rw [switch_add (by simp), (echo_uncurry hp).sub_eq]

lemma gates_per (h : Start s m b) (ε : ℝ) :
    Function.Periodic (Gates s ε) (tx s.P 0) := by
  intro y
  let z := y + tx s.P 0
  have e : sp z = sp y := by simp [z, sp_add]
  have en := normal_eq (show sp (switch z) = sp (switch y) by simpa)
  change Gates s ε z = _
  have eu : s.u.uncurry (switch z) = _ := echoed h.per_u y
  have ev : s.v.uncurry z = _ := echo_uncurry h.per_v y
  simp only [Gates, flux, eu, ev, en, repass_congr e]
  have m1 (q : Ten ℝ) : Portal z q = Portal y q :=
    propext ⟨fun hz => ⟨hz.good, switchMat_congr e ▸ hz.sliced⟩,
      fun hy => ⟨hy.good, by rw [switchMat_congr e]; exact hy.sliced⟩⟩
  have m2 (q : Ten ℝ) : RePortal z q = RePortal y q :=
    propext ⟨fun hz => ⟨hz.good, switchBack_congr e ▸ hz.sliced⟩,
      fun hy => ⟨hy.good, by rw [switchBack_congr e]; exact hy.sliced⟩⟩
  rw [m1,m2]

lemma Start.forward (h : Start s m b) (hy : rad (sp y) ∈ Icc 0.123 0.133) :
    Portal y (s.u.uncurry (switch y)) :=
  ⟨h.good _ _ (by rw [sp_switch]; exact hy.2), h.pairing.tunnel.sliced y hy⟩

lemma Start.rim (h : Start s m b) (hy : rad (sp y) ∈ Icc 0.123 0.133) :
    s.v.uncurry y = pass y (s.u.uncurry (switch y)) := by
  rw [Ground.uncurry, h.pairing.rim _ _ hy, across, tx_sp]

lemma Start.repass (h : Start s m b) (hy : rad (sp y) ∈ Icc 0.123 0.133) :
    repass y (s.v.uncurry y) = s.u.uncurry (switch y) := by
  rw [h.rim hy, (h.forward hy).repass_pass]

lemma normal_cont (hx : 0 < rad (sp x)) : ContinuousAt normal x := by
  have cd : ContDiffAt ℝ 1 (rad ∘ sp) x :=
    (contDiffAt_rad (rad_pos_iff.mp hx)).comp x contDiff_sp.contDiffAt
  exact continuousAt_pi.mpr fun i => (cd.pd i (m := 0) (by simp)).continuousAt

lemma gates_near (h : Start s m b) (hy : rad (sp y) ∈ Icc 0.123 0.133) :
    ∀ᶠ z : ℝ × Sp in 𝓝 (0, y), Gates s z.1 z.2 := by
  have f := h.forward hy
  have r : RePortal y (s.v.uncurry y) := by rw [h.rim hy]; exact f.rePortal_pass
  have hk : 0+1 ≤ Q θ := (by decide : 0+1 ≤ 100*W).trans h.large
  have sy : Tendsto Prod.snd (𝓝 ((0:ℝ),y)) (𝓝 y) := continuousAt_snd
  have sf := continuous_switch.continuousAt.tendsto.comp sy
  have se := sy.prodMk_nhds ((h.cd_v hk).continuous.continuousAt.tendsto.comp sy)
  refine ((sy.prodMk_nhds ((h.cd_u hk).continuous.continuousAt.tendsto.comp sf)).eventually
    f.eventually).and ((se.eventually r.eventually).and ?_)
  have sc := (((Reduced.decode_cd r.repass_cd).continuousAt.tendsto.comp se).cone_ofSlice
    ((Reduced.sliced_decode _).mpr r.good_repass) (.of_forall fun _ => Reduced.decode_sym _))
  have sn := (normal_cont (x := switch y)
    (by rw [sp_switch]; linarith [hy.1])).tendsto.comp sf
  have out : (Cone.ofSlice (Reduced.decode (repass y (s.v.uncurry y)))).temporal
      (normal (switch y)) := by
    rw [h.repass hy]
    exact h.out _ (by rw [sp_switch]; exact ⟨by linarith [hy.1], hy.2⟩)
  exact (sc.eventually_temporal sn out).and (sc.eventually_temporal
    (sn.sub (continuousAt_fst.tendsto.smul tendsto_const_nhds)) (by simpa using out))

lemma compact_times_space {I : Set ℝ} {K : Set (V 3)}
    (hI : IsCompact I) (hK : IsCompact K) :
    IsCompact {x : Sp | x 0 ∈ I ∧ sp x ∈ K} :=
  (txCLE 3).symm.toHomeomorph.isCompact_preimage.mpr (hI.prod hK)

lemma sp_shift (x : Sp) (P : ℝ) (z : ℤ) : sp (x + z • tx P 0) = sp x := by
  rw [sp_add]
  change sp x + z • sp (tx P 0) = _
  rw [sp_tx, smul_zero, add_zero]

lemma Start.margin (h : Start s m b) :
    ∀ᶠ ε in 𝓝 (0:ℝ), ∀ y, rad (sp y) ∈ Icc (0.123 - ε) (0.133 + ε) → Gates s ε y := by
  let A : Set (ℝ × Sp) :=
    {z | rad (sp z.2) ∈ Icc (0.123 - z.1) (0.133 + z.1)}
  have c : IsClosed A :=
    (isClosed_le (continuous_const.sub continuous_fst) (rad_sp.comp continuous_snd)).inter
      (isClosed_le (rad_sp.comp continuous_snd) (continuous_const.add continuous_fst))
  obtain ⟨u,v,uo,_,uz,vk,sub⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0:ℝ)))
    (compact_times_space (isCompact_Icc (a := 0) (b := s.P)) (isCompact_rad_le 1))
    (c.isOpen_compl.union (isOpen_interior (s := {z : ℝ × Sp | Gates s z.1 z.2})))
    (by
      rintro ⟨_,y⟩ ⟨rfl,_⟩
      by_cases hy : (0,y) ∈ A
      · exact Or.inr (mem_interior_iff_mem_nhds.mpr <| gates_near h (by simpa [A] using hy))
      · exact Or.inl hy)
  filter_upwards [uo.mem_nhds (uz rfl), gt_mem_nhds (by norm_num : (0:ℝ) < 0.5)] with ε hε he
  intro y hy
  obtain ⟨z,hz⟩ := compact_shift (by linarith [h.period]) y (P := s.P)
  rw [← (gates_per h ε).zsmul z y]
  rcases sub (a := (ε,y + z • tx s.P 0)) ⟨hε,vk ⟨hz,
    show rad (sp _) ≤ 1 by rw [sp_shift]; linarith [hy.2]⟩⟩ with hf|hg
  · refine (hf ?_).elim
    change rad (sp (y + z • tx s.P 0 : Sp)) ∈ Icc _ _
    rw [sp_shift]
    exact hy
  · have g := interior_subset hg
    exact g

/-! ## Returning rays

The shrinking deck crosses the old edge, so uses rays from the expanding
side, too. We transport through the conformal change; the orientation is
unambiguous since both cones have radial outflow.
-/

section

open _root_.Matrix

lemma diff_switch (x : Sp) : DifferentiableAt ℝ switch x :=
  contDiff_switch.differentiable (by decide) x

lemma pull_grad {f : Scalar} (hf : DifferentiableAt ℝ f (switch x)) :
    grad (f ∘ switch) x = (jacmat switch x)ᵀ *ᵥ grad f (switch x) := by
  ext i
  suffices grad (f ∘ switch) x ⬝ᵥ Pi.single i 1 =
      ((jacmat switch x)ᵀ *ᵥ grad f (switch x)) ⬝ᵥ Pi.single i 1 by
    simpa using this
  rw [grad_dot, fderiv_comp x hf (diff_switch _), mulVec_transpose, ← dotProduct_mulVec,
    grad_dot, jacmat_mulVec]
  rfl

lemma pull_normal (hx : 0 < rad (sp x)) :
    normal x = (jacmat switch x)ᵀ *ᵥ normal (switch x) := by
  have notz : sp (switch x) ≠ 0 := by simpa using rad_pos_iff.mp hx
  have d : ContDiffAt ℝ 1 (rad ∘ sp) (switch x) :=
    (contDiffAt_rad notz).comp _ contDiff_sp.contDiffAt
  unfold normal
  rw [← pull_grad (d.differentiableAt (by decide))]
  simp [Function.comp_def]

variable {G H J : Mat 4 4} {r : ℝ} {p q : V 4}

lemma pull_raise (hs : J * J = 1) (he : G = r • (Jᵀ * H * J))
    (hp : p = Jᵀ *ᵥ q) : J *ᵥ G⁻¹ *ᵥ p = r⁻¹ • (H⁻¹ *ᵥ q) := by
  have ht : Jᵀ * Jᵀ = 1 := by rw [← transpose_mul, hs, transpose_one]
  rw [hp, he, mat_inv_real_smul, Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_right_inv hs,
    inv_eq_right_inv ht, smul_mulVec, mulVec_smul, mulVec_mulVec,
    mulVec_mulVec, Matrix.mul_assoc J, Matrix.mul_assoc J, Matrix.mul_assoc _ Jᵀ,
    ht, mul_one, ← Matrix.mul_assoc, hs, one_mul]

lemma wav_iff (hg : Sliced G) {n : V 4} (hn : (Cone.ofSlice G).temporal n) :
    Bichar.Wav G p ↔ bil G⁻¹ p p = 0 ∧ n ⬝ᵥ (G⁻¹ *ᵥ p) < 0 := by
  constructor
  · intro h
    refine ⟨h.null, neg_pos.mp ?_⟩
    rw [← dotProduct_neg]
    apply hn
    · rw [hg.causal_iff, bil_neg_left, bil_neg_right, hg.bil_raise_left, neg_neg]
      exact ⟨h.null.le, neg_nonneg.mpr h.neg.le⟩
    · intro he
      exact h.neg.ne (congrFun (neg_eq_zero.mp he) 0)
  · rintro ⟨h,w⟩
    refine ⟨h, lt_of_not_ge fun hn' => ?_⟩
    exact w.asymm (hn _ (hg.causal_iff.mpr ⟨by rw [hg.bil_raise_left]; exact h.le, hn'⟩)
      (fun he => by rw [he, dotProduct_zero] at w; exact lt_irrefl _ w))

lemma swap_ray {g h : Sp → Mat 4 4}
    (hg : Sliced (g x)) (tg : (Cone.ofSlice (g x)).temporal (normal x))
    (hh : Sliced (h (switch x)))
    (th : (Cone.ofSlice (h (switch x))).temporal (normal (switch x)))
    (hr : 0 < r)
    (he : g x = r • ((jacmat switch x)ᵀ * h (switch x) * jacmat switch x))
    (hx : 0 < rad (sp x)) (hk : 1 ≤ k)
    (a : Ray.At b h k (switch x)) : Ray.At (Ray.swap b) g k x := by
  have ds : ContDiffAt ℝ k switch x :=
    (contDiff_switch.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  have h1 : (k : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hp : grad (Ray.swap b).φ x = _ := pull_grad (a.cd_φ.differentiableAt h1)
  have e := pull_raise (sq_jac x) he hp
  have tr (p q : V 4) (pq : p = (jacmat switch x)ᵀ *ᵥ q) :
      p ⬝ᵥ ((g x)⁻¹ *ᵥ grad (Ray.swap b).φ x) =
        r⁻¹ * (q ⬝ᵥ ((h (switch x))⁻¹ *ᵥ grad b.φ (switch x))) := by
    rw [pq, mulVec_transpose, ← dotProduct_mulVec, e, dotProduct_smul, smul_eq_mul]

  have tr' (f : Scalar) (hf : ContDiffAt ℝ k f (switch x)) :
      fderiv ℝ (f ∘ switch) x (-((g x)⁻¹ *ᵥ grad (Ray.swap b).φ x)) =
        r⁻¹ * fderiv ℝ f (switch x) (-((h (switch x))⁻¹ *ᵥ grad b.φ (switch x))) := by
    rw [← grad_dot, ← grad_dot, dotProduct_neg, dotProduct_neg, mul_neg,
      tr _ _ (pull_grad (hf.differentiableAt h1))]
  refine ⟨a.cd_ρ.comp x ds, a.cd_φ.comp x ds, a.cd_age.comp x ds, a.nonneg,
    fun l => ?_, fun l => ?_, fun l => ?_⟩
  · obtain ⟨z,n⟩ := (wav_iff hh th).mp (a.wav l)
    rw [wav_iff hg tg, bil, tr _ _ hp, tr _ _ (pull_normal hx)]
    exact ⟨mul_eq_zero_of_right _ z, mul_neg_of_pos_of_neg (by positivity) n⟩
  · exact (tr' _ a.cd_ρ).trans (mul_eq_zero_of_right _ (a.invariant l))
  · exact lt_of_lt_of_eq (mul_pos (inv_pos.mpr hr) (a.duration l)) (tr' _ a.cd_age).symm

lemma Start.back_ray (h : Start s m b) {ε : ℝ} {g : Sp → Mat 4 4}
    (hx : rad (sp x) ∈ Icc 0.123 0.140) (gate : Gates s ε (switch x))
    (hg : g x = Reduced.decode (back s x)) : Ray.At b g (Q θ) x := by
  have hy : rad (sp (switch x)) ∈ Icc 0.123 0.140 := by simpa
  have hy' : sp (switch x) ∈ ke s.cap := ⟨hy.1, by linarith [hy.2,h.east.radius.1]⟩
  obtain ⟨_,r,t,_⟩ := gate
  rw [switch_switch] at t
  rw [← Ray.swap_swap b]
  refine swap_ray ?_ (hg.symm ▸ t)
    ((Reduced.sliced_decode _).mpr r.good) (h.east.rim _ hy)
    (Real.exp_pos (2 * radClock (sp (switch x)))) ?_ (by linarith [hx.1])
    ((by decide : 1 ≤ 100*W).trans h.large) (h.east_ray hy')
  · rw [hg]
    exact (Reduced.sliced_decode _).mpr r.good_repass
  · rw [hg, back, r.decode_repass, switchBack, same_jac (sp_switch x)]
    rfl

end

lemma valid_ray {q : ℕ}
    (hp : Ray.BeamPer d.beam d.P)
    (hk : k ≤ q)
    (good : ∀ x ∈ closure d.active, Reduced.Good (d.u.uncurry x))
    (rays : ∀ x ∈ closure d.active, Ray.At d.beam (met d.u) q x) :
    d.beam.Valid d.active d.baseA d.P k :=
  hp.valid hk rays fun x hx =>
    let hs := (Reduced.sliced_decode _).mpr (good x hx)
    ⟨_, inv_ne_zero (neg_ne_zero.mpr hs.inv_neg.ne), Reduced.psym_decode _⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Next.Wizard.Work
