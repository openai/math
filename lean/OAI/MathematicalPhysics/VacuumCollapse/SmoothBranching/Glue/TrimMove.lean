module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GlueTrims
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RepairResult
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Eikonal.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GlueTrimBase
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Threshold
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSmoothGlue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSignatureTopology

/-!
# Moving trims

This is for the perturbed closed case. In the *middle* region
we need optical labels to match the moving front at the bottom.
Also, on the gate we need spatial coordinates suitably aligned to
this moving optical label (and unchanged near infinity).

* Take launch data adapted to the moving graph. They converge
  to launch data of the reference optical label.
* Use stability of the characteristic construction: we can reach the
  launch slice throughout a neighborhood of the compact zero level,
  hence the perturbed label works there. This gives convergence with
  a spare collar. Away from the zero level, interpolate with the
  reference label to have global convergence.
* Re-level on the gate using radial monotonicity. This gives both
  alignment and convergence.
* Then use the same trim cut argument as for the reference, which
  requires no uniform lower bound on the width of the resulting strip.

See Iq2 and Am1.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue.TrimMove

set_option autoImplicit false
noncomputable section

section
open SmoothBranching.Extensions
open _root_.Set _root_.Filter Middle World World.Panel Eikonal
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise

/-! ## Re-leveling -/

lemma mark_comp {k : ℕ} (hk : (k : ℕ∞ω) ≠ 0) {S T U : Set (V 3)} {f g : V 3 → V 3}
    (hg : Mark k g T U) (hf : Mark k f S T) :
    Mark k (g ∘ f) S U := by
  refine ⟨hg.bij.comp hf.bij, fun hz => (hg.cd (hf.bij.mapsTo hz)).comp _ (hf.cd hz), ?_⟩
  intro z hz
  have h := hf.bij.mapsTo hz
  rw [jacmat_comp ((hg.cd h).differentiableAt hk) ((hf.cd hz).differentiableAt hk),
    Matrix.det_mul]
  exact mul_ne_zero (hg.jac h) (hf.jac hz)

def changeLevel (A D : V 3 → ℝ) (z : V 3) : V 3 := radialPt A (D z, dir z)

section
variable {k : ℕ} {A D : V 3 → ℝ} {hi : ℝ} {z : V 3}
  (hA : Radial k A hi) (hD : Radial k D hi)
include hA hD

lemma change_spec (hz : D z < hi) :
    A (changeLevel A D z) = D z ∧ dir (changeLevel A D z) = dir z :=
  hA.radialPt_spec hz.le (rad_dir (hD.ne_zero hz.le))

lemma change_maps (hz : D z < hi) : A (changeLevel A D z) < hi :=
  (change_spec hA hD hz).1.trans_lt hz

lemma change_left : LeftInvOn (changeLevel D A) (changeLevel A D) {z | D z < hi} := by
  intro z hz
  obtain ⟨e,e'⟩ := change_spec hA hD hz
  rw [changeLevel, e, e']
  exact hD.radialPt_self (le_of_lt hz)

lemma change_cd (hz : D z < hi) : ContDiffAt ℝ k (changeLevel A D) z :=
  let h := hD.ne_zero hz.le
  (hA.cd_radialPt hz (rad_dir h)).comp z ((hD.cd hz.le).prodMk (contDiffAt_dir h))

lemma change_mark : Mark k (changeLevel A D) {z | D z < hi} {z | A z < hi} := by
  refine ⟨⟨fun _ => change_maps hA hD, (change_left hA hD).injOn,
      fun _ hz => ⟨_, change_maps hD hA hz, change_left hD hA hz⟩⟩,
    fun hz => change_cd hA hD hz, ?_⟩
  intro z hz
  have e : changeLevel D A ∘ changeLevel A D =ᶠ[𝓝 z] id := by
    filter_upwards [hD.cont.continuousAt (gt_mem_nhds hz)] with y hy using change_left hA hD hy
  have hk := hA.k_ne_zero
  refine Matrix.det_ne_zero_of_left_inverse (B := jacmat (changeLevel D A) (changeLevel A D z)) ?_
  rw [← jacmat_comp ((change_cd hD hA (change_maps hA hD hz)).differentiableAt hk)
    ((change_cd hA hD hz).differentiableAt hk), e.jacmat_eq, jacmat_id]

omit hD in
lemma change_tends {D : ℕ → V 3 → ℝ} (hz : A z < hi) (hc : TendsCAt k atTop D A z) :
    TendsCAt k atTop (fun n => changeLevel A (D n)) id z := by
  have h := hA.ne_zero hz.le
  refine ((hc.prodMk (contDiffAt_dir h).tendsCAt).post
    (hA.cd_radialPt hz (rad_dir h))).congr (.of_forall (fun _ => rfl)) ?_
  filter_upwards [hA.cont.continuousAt (gt_mem_nhds hz)] with y hy using hA.radialPt_self hy.le

end

/-! ## Launch data -/

/-- Data in the reference and sequence. Fold graph convergence
is used to choose our new launch data. -/
structure Work where
  k : ℕ
  B : Base
  m : ℕ
  G : ℕ → RadGraph
  r : V 3 → ℝ
  gm : ℕ → Bichar.Met
  ε : ℝ
  two : 2 ≤ (k : ℕ∞ω)
  enough : (k : ℕ∞ω) + 1 ≤ m
  pos : 0 < ε
  base : B.Ok 1 m
  opt : B.Opt r
  top (θ) : rad θ = 1 → TendsCAt (k + 1) atTop
    (fun n x => (G n).r (0, angle x)) (r ∘ angle) θ
  metric : TendsCOn (k + 1) atTop gm B.gm (B.slab 1 B.mid ε)
  sliced : ∀ᶠ n in atTop, ∀ p ∈ B.slab 1 B.mid ε, Sliced (gm n p)

def front (r : V 3 → ℝ) (z : V 3) := invert (r (angle z) • angle z)

namespace Work
variable (w : Work) {z θ : V 3} {p : V 4}

lemma mid_pos : 0 < w.B.mid := w.opt.last_pos.trans w.base.last_mid
lemma one : 1 ≤ (w.k : ℕ∞ω) := le_trans (by decide) w.two
lemma spare : (w.k : ℕ∞ω) ≤ w.m := le_trans le_self_add w.enough

lemma radial : Radial w.k w.B.A w.B.mid :=
  (w.base.radial.of_le w.one w.spare).mono w.base.mid_hi.le

def cut (n : ℕ) (θ : V 3) := (w.G n).r (0, θ)

/-- Launch data carrying the perturbed front back to the reference front. -/
def launch (n : ℕ) (z : V 3) :=
  w.B.A (z + (front w.r z - front (w.cut n) z))

lemma center (n : ℕ) (hc : Trim.full.Covers (w.G n)) (z : V 3) :
    w.launch n (front (w.cut n) z) = 0 := by
  have h : 0 < w.cut n (angle z) := (radiusAt_pos 1).trans (hc 0 le_rfl _ (rad_angle z)).1
  have he : angle (front (w.cut n) z) = angle z := by
    rw [front, Attach.angle_invert, angle_smul h, angle_angle]
  have he' (r) : front r (front (w.cut n) z) = front r z := by rw [front, he]; rfl
  rw [launch, he', he', add_sub_cancel]
  exact w.opt.zero _ (rad_angle z)

lemma front_tends (hz : z ≠ 0) :
    TendsCAt (w.k + 1) atTop (fun n => front (w.cut n)) (front w.r) z := by
  have ha : TendsCAt (w.k+1) (atTop (α := ℕ)) (fun _ => angle) angle z :=
    (contDiffAt_angle hz).tendsCAt
  have hr : TendsCAt (w.k+1) atTop (fun n => w.cut n ∘ angle) (w.r ∘ angle) z :=
    (ha.andThen (w.top _ (rad_angle z))).congr
      (.of_forall fun p => congrArg (w.cut _) (angle_angle _))
      (.of_forall fun y => congrArg w.r (angle_angle y))
  have hm : (w.m : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  exact (hr.smul ha).post ((contDiff_invert.of_le (w.enough.trans hm)).contDiffAt)

lemma launch_tends (hz : w.B.A z < w.B.mid) :
    TendsCAt (w.k + 1) atTop w.launch w.B.A z := by
  have ht := w.front_tends (w.radial.ne_zero hz.le)
  have hs := tendsCAt_id.add (ht.contDiffAt.tendsCAt.sub ht)
  simp only [sub_self, add_zero] at hs
  exact hs.post ((w.base.radial.cd (hz.trans w.base.mid_hi).le).of_le w.enough)

/-! ## Optical perturbation -/

def X := w.B.A ∘ sp

def K : Set (V 4) := {p | p 0 ∈ Icc 0 1 ∧ w.X p = 0}

lemma compact : IsCompact w.K := by
  simpa only [K, X, Function.comp_apply, abs_nonpos_iff] using shell_compact w.radial 0 1 0

lemma X_cd (hp : w.X p ≤ w.B.mid) : ContDiffAt ℝ w.k w.X p :=
  (w.radial.cd hp).comp p contDiff_sp.contDiffAt

def foot_n (n : ℕ) := foot (w.gm n) 0 (w.launch n) (back w.B.gm w.X 0)

def raw (n : ℕ) := w.launch n ∘ w.foot_n n

structure Patch (p : V 4) : Prop where
  lt : w.X p < w.B.mid
  tends : TendsCAt w.k atTop w.raw w.X p
  solution : ∀ᶠ y in atTop ×ˢ 𝓝 p, Sliced (w.gm y.1 y.2) ∧
    Foot (w.gm y.1) 0 (w.launch y.1) (w.foot_n y.1) y.2

lemma patch_of_reach [Eikonal.API] {γ : ℝ → V 4} (hr : Reach w.B.gm w.X 0 p γ)
    (hm : ∀ t ∈ uIcc 0 (p 0), γ t ∈ w.B.slab 1 w.B.mid w.ε) :
    w.Patch p := by
  have hp := hm _ right_mem_uIcc
  rw [hr.here] at hp
  have hs (x : V 4) (hx : x ∈ w.B.slab 1 w.B.mid w.ε) :
      ∀ᶠ y in atTop ×ˢ 𝓝 x, Sliced (w.gm y.1 y.2) := by
    filter_upwards [tendsto_fst.eventually w.sliced,
      tendsto_snd ((w.base.slab_open ..).mem_nhds hx)] with y hy hy'
    exact hy _ hy'
  have h := Eikonal.API.perturb w.one (WithTop.coe_le_coe.mpr le_top)
    hr (.of_forall fun y => congrArg w.B.A (sp_tx ..))
    (w.launch_tends (hm _ left_mem_uIcc).2)
    (fun _ ht => w.metric _ (hm _ ht)) (fun _ ht => hs _ (hm _ ht))
  exact ⟨hp.2, h.tends_u, (hs _ hp).and h.eventually_foot⟩

lemma base_sol (p) (hp : p ∈ w.K) : Solution w.B.gm w.X p := by
  have h := hp.2.trans_lt w.mid_pos
  have hv := w.base.vac (p := p) ⟨hp.1, h.trans w.base.mid_hi⟩
  exact ⟨⟨hv.self_of_nhds.cd.of_le (w.two.trans w.spare), hv.mono fun _ h => h.sliced⟩,
    (w.X_cd h.le).of_le w.two, w.opt.optical p hp.1 hp.2⟩

lemma patch [Eikonal.API] (hp : p ∈ w.K) : ∀ᶠ y in 𝓝 p, w.Patch y := by
  obtain ⟨γ, hr, hm⟩ := Eikonal.API.reach (a := 0) w.compact hp w.base_sol (by
    intro y hy _ _ _ c _ _
    refine .of_forall fun t ht hct he => ⟨?_, he.trans hy.2⟩
    rw [uIcc_of_le hy.1.1] at ht
    exact ⟨ht.1.trans hct.ge, hct.trans_le (ht.2.trans hy.1.2)⟩)
  have hs (t) (ht : t ∈ uIcc 0 (p 0)) : w.B.slab 1 w.B.mid w.ε ∈ 𝓝 (γ t) :=
    let hy := (hm _ ht).1
    (w.base.slab_open ..).mem_nhds (Base.box_subset w.pos ⟨hy.1, hy.2.trans_lt w.mid_pos⟩)
  filter_upwards [Eikonal.API.reach_eventually hr hs univ_mem] with y hy
  obtain ⟨_, hr', -, hm'⟩ := hy
  exact w.patch_of_reach hr' hm'

/-! ## Localization -/

structure Band where
  S : Set (V 4)
  compact : IsCompact S
  sub : w.K ⊆ S
  patch : ∀ p ∈ S, w.Patch p
  χ : V 4 → ℝ
  cd : ContDiff ℝ w.k χ
  center : ∀ p ∈ w.K, χ =ᶠ[𝓝 p] 1
  off : ∀ p ∉ S, χ =ᶠ[𝓝 p] 0

lemma band [Eikonal.API] : Nonempty w.Band := by
  have h : {p | w.Patch p} ∈ 𝓝ˢ w.K := mem_nhdsSet_iff_forall.mpr fun _ => w.patch
  obtain ⟨S, ⟨hs,hc⟩, hsub⟩ := w.compact.nhdsSet_basis_isCompact.mem_iff.mp h
  obtain ⟨χ, -, hd, h1, h0⟩ := exists_smooth_cutoff w.K (interior S)ᶜ
  rw [w.compact.isClosed.closure_eq, isOpen_interior.isClosed_compl.closure_eq] at hd h1 h0
  have hi : w.K ⊆ interior S :=
    fun _ hp => mem_interior_iff_mem_nhds.mpr (mem_nhdsSet_iff_forall.mp hs _ hp)
  have hsi := hi.trans interior_subset
  refine ⟨S, hc, hsi, fun _ hp => hsub hp, χ, contDiff_iff_contDiffAt.mpr ?_,
    fun p hp => h1 p hp (not_not.mpr (hi hp)), ?_⟩
  · exact fun p => (hd p (fun e => e.2 (hi e.1))).of_le (WithTop.coe_le_coe.mpr le_top)
  · exact fun p hp => h0 p (fun e => hp (interior_subset e)) (fun e => hp (hsi e))

namespace Band
variable {w} (b : w.Band)

def side (n : ℕ) (p : V 4) := w.X p + b.χ p * (w.raw n p - w.X p)

lemma fixed {n : ℕ} (hp : p ∉ b.S) : b.side n p = w.X p := by
  simp [side, (b.off p hp).eq_of_nhds]

lemma fixed_near (hp : p ∉ b.S) : ∀ᶠ y in 𝓝 p, ∀ n, b.side n y = w.X y := by
  filter_upwards [b.compact.isClosed.isOpen_compl.mem_nhds hp] with y hy n using b.fixed hy

lemma active (hp : p ∈ w.K) : ∀ᶠ y in 𝓝 p, ∀ n, b.side n y = w.raw n y := by
  filter_upwards [b.center p hp] with y hy n
  rw [side, hy, Pi.one_apply, one_mul, add_sub_cancel]

lemma tends (hp : w.X p ≤ w.B.mid) : TendsCAt w.k atTop b.side w.X p := by
  have h := (w.X_cd hp).tendsCAt (l := atTop (α := ℕ))
  by_cases hs : p ∈ b.S
  · simpa only [sub_self, mul_zero, add_zero] using!
      h.add (b.cd.contDiffAt.tendsCAt.mul ((b.patch p hs).tends.sub h))
  · refine h.congr ?_ .rfl
    filter_upwards [tendsto_snd.eventually (b.fixed_near hs)] with y hy using (hy _).symm

/-- Global continuity and preservation of the working region. -/
lemma control : ∀ᶠ n in atTop, Continuous (b.side n) ∧
    ∀ p, b.side n p < w.B.mid ↔ w.X p < w.B.mid := by
  have h : ∀ᶠ n in atTop, ∀ p ∈ b.S,
      ContinuousAt (b.side n) p ∧ b.side n p < w.B.mid := by
    apply eventually_forall_compact b.compact
    intro p hp
    have ht := (b.patch p hp).lt
    exact (b.tends ht.le).eventually_continuousAt.and
      ((b.tends ht.le).tendsto.eventually (gt_mem_nhds ht))
  filter_upwards [h] with n hn
  constructor
  · apply continuous_iff_continuousAt.mpr
    intro p
    by_cases hp : p ∈ b.S
    · exact (hn p hp).1
    exact (w.radial.cont.comp continuous_sp).continuousAt.congr
      ((b.fixed_near hp).mono fun _ hy => (hy _).symm)
  · intro p
    by_cases hp : p ∈ b.S
    · exact iff_of_true (hn p hp).2 (b.patch p hp).lt
    · rw [b.fixed hp]

def Lit (n : ℕ) (p : V 4) : Prop :=
  Sliced (w.gm n p) ∧ ContDiffAt ℝ 2 (b.side n) p ∧ Bichar.Optical (w.gm n) (b.side n) p

lemma lit_near (hp : p ∈ w.K) : ∀ᶠ y in atTop ×ˢ 𝓝 p, b.Lit y.1 y.2 := by
  have hs := b.patch p (b.sub hp)
  filter_upwards [hs.solution, (b.tends hs.lt.le).eventually_contDiffAt w.two (by decide),
    tendsto_snd.eventually (b.active hp).eventually_nhds] with y hy hd he
  refine ⟨hy.1, hd, ?_⟩
  have e : b.side y.1 =ᶠ[𝓝 y.2] w.raw y.1 := he.mono fun _ h => h _
  unfold Bichar.Optical grad pd
  rw [e.fderiv_eq]
  exact hy.2.optical

lemma optical : ∀ᶠ n in atTop, ∀ p : V 4, p 0 ∈ Icc 0 1 → b.side n p = 0 →
    ∀ᶠ q in 𝓝 p, b.Lit n q := by
  let T := b.S ∩ {p | p 0 ∈ Icc 0 1}
  have h : ∀ᶠ n in atTop, ∀ p ∈ T, b.side n p = 0 → ∀ᶠ q in 𝓝 p, b.Lit n q := by
    apply eventually_forall_compact (b.compact.inter_right
      (isClosed_Icc.preimage (continuous_apply 0)))
    intro p hp
    by_cases hz : w.X p = 0
    · exact (b.lit_near ⟨hp.2,hz⟩).eventually_snd.mono fun _ hy _ => hy
    · have ht := b.tends (b.patch p hp.1).lt.le
      exact (ht.tendsto.eventually_ne hz).mono fun _ hy he => (hy he).elim
  filter_upwards [h] with n hn p hp he
  refine hn p ⟨?_,hp⟩ he
  by_contra hs
  rw [b.fixed hs] at he
  exact hs (b.sub ⟨hp, he⟩)

def slice (t : ℝ) (n : ℕ) := b.side n ∘ tx t

lemma zero : ∀ᶠ n in atTop, Trim.full.Covers (w.G n) →
    IsLevel (w.cut n) (b.slice 0 n) 0 := by
  have h : ∀ᶠ n in atTop, ∀ θ, rad θ = 1 → Trim.full.Covers (w.G n) →
      b.side n (tx 0 (front (w.cut n) θ)) = 0 := by
    apply eventually_forall_compact (isCompact_rad_eq 1)
    intro θ hθ
    have hn : θ ≠ 0 := rad_pos_iff.mp (zero_lt_one.trans_eq (Eq.symm hθ))
    let p := tx 0 (front w.r θ)
    have hp : p ∈ w.K :=
      ⟨by simp [p], by
        rw [X, Function.comp_apply, sp_tx]
        exact w.opt.zero _ (rad_angle θ)⟩
    have ht : Tendsto (fun y : ℕ × V 3 => tx 0 (front (w.cut y.1) y.2)) (atTop ×ˢ 𝓝 θ) (𝓝 p) :=
      (continuous_const.tx continuous_id).continuousAt.tendsto.comp (w.front_tends hn).tendsto
    have hs := b.patch p (b.sub hp)
    filter_upwards [(tendsto_fst.prodMk ht).eventually hs.solution,
      ht.eventually (b.active hp)] with y hy he hc
    rw [he, raw, Function.comp_apply, hy.2.trace (by simp), sp_tx]
    exact w.center _ hc _
  filter_upwards [h] with n hn hc θ hθ
  simpa only [front, angle_eq hθ] using! hn θ hθ hc

/-! ## Gaining radial control -/

def T := sp '' b.S
lemma shadow : IsCompact b.T := b.compact.image continuous_sp

lemma lower (hz : z ∈ b.T) : w.B.A z < w.B.mid := by
  obtain ⟨p,hp,rfl⟩ := hz
  exact (b.patch p hp).lt

lemma outside {n : ℕ} {t : ℝ} (hz : z ∉ b.T) : b.slice t n z = w.B.A z := by
  have hs : tx t z ∉ b.S := fun he => hz ⟨tx t z,he,sp_tx ..⟩
  rw [slice, Function.comp_apply, b.fixed hs, X, Function.comp_apply, sp_tx]

lemma slice_tends (t : ℝ) (hz : w.B.A z ≤ w.B.mid) :
    TendsCAt w.k atTop (b.slice t) w.B.A z := by
  have h := b.tends (p := tx t z) (by simpa [X])
  have ht : ContDiffAt ℝ w.k (tx t) z := (contDiff_const.tx contDiff_id).contDiffAt
  exact (ht.tendsCAt.andThen h).congr (.of_forall fun _ => rfl)
    (.of_forall fun _ => congrArg w.B.A (sp_tx ..))

lemma radial (t : ℝ) : ∀ᶠ n in atTop, Radial w.k (b.slice t n) w.B.mid := by
  let P n z := ContDiffAt ℝ w.k (b.slice t n) z ∧ fderiv ℝ (b.slice t n) z z < 0
  have he : ∀ᶠ n in atTop, ∀ z ∈ b.T, P n z := by
    apply eventually_forall_compact b.shadow
    intro z hz
    have h := (b.lower hz).le
    have ht := b.slice_tends t h
    have hd := (ht.fderiv_right (m := 0) (by simpa using w.one)).clm_apply tendsCAt_id
    exact (ht.eventually_contDiffAt le_rfl (by simp)).and
      (hd.tendsto.eventually (gt_mem_nhds (w.radial.neg h)))
  filter_upwards [he, b.control] with n hn hc
  have hp (z) (hz : b.slice t n z ≤ w.B.mid) : P n z := by
    by_cases hm : z ∈ b.T
    · exact hn z hm
    have e : b.slice t n =ᶠ[𝓝 z] w.B.A := by
      filter_upwards [b.shadow.isClosed.isOpen_compl.mem_nhds hm] with y hy using b.outside hy
    rw [e.eq_of_nhds] at hz
    exact ⟨(w.radial.cd hz).congr_of_eventuallyEq e, by rw [e.fderiv_eq]; exact w.radial.neg hz⟩
  refine ⟨w.one, hc.1.comp (continuous_const.tx continuous_id), ?_, ?_,
    fun hz => (hp _ hz).1, fun hz => (hp _ hz).2⟩
  · rw [b.outside (fun h => w.radial.center.asymm (b.lower h))]
    exact w.radial.center
  · apply w.radial.tail.congr'
    filter_upwards [b.shadow.compl_mem_cocompact] with z hz using (b.outside hz).symm

def labels (n : ℕ) := w.B.Z ∘ changeLevel w.B.A (b.slice 1 n)

lemma threshold : ∀ᶠ n in atTop, ∀ z,
    b.slice 1 n z < w.B.mid ↔ w.B.A z < w.B.mid := by
  filter_upwards [b.control] with n hn z
  rw [slice, Function.comp_apply, hn.2, X, Function.comp_apply, sp_tx]

lemma labelsFor : LabelsFor w.B w.k b.labels := by
  have hm := w.base.mark_mid.of_le (show w.k ≤ w.m by exact_mod_cast w.spare)
  constructor
  · filter_upwards [b.threshold, b.radial 1] with n ht hr
    have he : {z | b.slice 1 n z < w.B.mid} = w.B.region w.B.mid := Set.ext ht
    refine mark_comp w.radial.k_ne_zero hm ?_
    have h := change_mark w.radial hr
    rw [he] at h
    exact h
  · intro z hz
    exact (change_tends w.radial hz (b.slice_tends 1 (le_of_lt hz))).post (hm.cd hz)
  · obtain ⟨r,hr⟩ := (b.shadow.union (w.radial.compact w.B.mid)).bddAbove_image
      continuous_rad.continuousOn
    refine ⟨r, .of_forall fun n z hz => ?_⟩
    have hl : w.B.A z < w.B.mid :=
      lt_of_not_ge fun h => hz.not_ge (hr ⟨z, Or.inr h, rfl⟩)
    have hT : z ∉ b.T := fun h => hz.not_ge (hr ⟨z, Or.inl h, rfl⟩)
    rw [labels, Function.comp_apply, changeLevel, b.outside hT, w.radial.radialPt_self hl.le]

lemma gate : ∀ᶠ n in atTop, ∀ z, w.B.A z < w.B.mid →
    b.slice 1 n z = L (b.labels n z) ∨
      (b.slice 1 n z < w.B.lo ∧ L (b.labels n z) < w.B.lo) := by
  filter_upwards [b.threshold, b.radial 1] with n ht hr z hz
  have hs := (ht z).mpr hz
  rw [← (change_spec w.radial hr hs).1]
  exact w.base.match_side ((change_maps w.radial hr hs).trans w.base.mid_hi)

/-! ## Actual cuts -/

lemma shell {n : ℕ} (hc : Continuous (b.side n)) (δ : ℝ) :
    IsCompact {p | p 0 ∈ Icc 0 1 ∧ |b.side n p| ≤ δ} := by
  apply (b.compact.union (shell_compact w.radial 0 1 δ)).of_isClosed_subset
    ((isClosed_Icc.preimage (continuous_apply 0)).inter (isClosed_le hc.abs continuous_const))
  rintro p ⟨hp,ha⟩
  by_cases hs : p ∈ b.S
  · exact Or.inl hs
  · rw [mem_ofPred, b.fixed hs] at ha
    exact Or.inr ⟨hp,ha⟩

lemma cuts (wide : ℕ → Trim)
    (hw : ∀ᶠ n in atTop, (wide n).Good)
    (hg : ∀ᶠ n in atTop, (wide n).Covers (w.G n))
    (hc : ∀ᶠ n in atTop, ContinuousOn (w.G n).r (Iic 0 ×ˢ {θ | rad θ = 1})) :
    ∀ᶠ n in atTop, ∃ t : ℝ, ∃ s : Trim, s.ann ⊆ (wide n).ann ∧
      CutOK w.B (w.gm n) (b.labels n) s (b.side n) t ∧
      ∃ δ, OptCut (w.G n) (w.gm n) (b.labels n) s (b.side n) t δ := by
  let d := min w.B.last (-w.B.lo)
  have hd : 0 < d := lt_min w.opt.last_pos (neg_pos.mpr w.opt.lo_neg)
  have hd' : d < w.B.mid := (min_le_left ..).trans_lt w.base.last_mid
  have hn : w.B.lo ≤ -d := le_neg.mpr (min_le_right ..)
  filter_upwards [hw, hg, hc, b.control, b.optical, b.zero, b.radial 0, b.gate]
    with n hw hg hc h ho hz hr he
  have hf := full_covers hw hg
  have hl : FrontLabel (w.G n) (b.side n ∘ tx 0) d :=
    ⟨hd, (hr.of_le le_rfl w.one).mono hd'.le, hz hf, hf, hc⟩
  refine (opt_cut (w.opt.last_pos.trans w.base.last_low) hw hg hl h.1
    (fun p _ ha => (h.2 p).mp (ha.trans_lt hd')) ?_ (b.shell h.1 d) ho).exists
  exact fun z hz => (he z hz).imp_right fun hy => ⟨hy.1.trans_le hn, hy.2.trans_le hn⟩

end Band
end Work

/-- Given middle evolution and convergence of the edge, choose the labels and cuts. -/
public theorem trim [Eikonal.API] {k j m : ℕ} (hk : 2 ≤ k) (hj : k + 1 ≤ j)
    (hm : k + 1 ≤ m) {B : Base} (base : B.Ok 1 m) {r} (opt : B.Opt r)
    {gm} (runs : Runs B 1 j gm) {G : ℕ → RadGraph}
    (top : ∀ θ, rad θ = 1 → TendsCAt ((k : ℕ∞ω) + 1) atTop
      (fun n x => (G n).r (0, angle x)) (r ∘ angle) θ)
    {wide : ℕ → Trim} (hw : ∀ᶠ n in atTop, (wide n).Good)
    (hg : ∀ᶠ n in atTop, (wide n).Covers (G n))
    (hc : ∀ᶠ n in atTop, ContinuousOn (G n).r (Iic 0 ×ˢ {θ | rad θ = 1})) :
    ∃ Z, ∃ side : ℕ → V 4 → ℝ, LabelsFor B k Z ∧
      ∀ᶠ n in atTop, ∃ t : ℝ, ∃ s : Trim, s.ann ⊆ (wide n).ann ∧
        CutOK B (gm n) (Z n) s (side n) t ∧ ∃ δ, OptCut (G n) (gm n) (Z n) s (side n) t δ := by
  obtain ⟨ε,_,hp,-,ht,he⟩ := runs
  let w : Work :=
    { k, m, B, r, G, gm, ε, base, opt, top
      two := by exact_mod_cast hk
      enough := by exact_mod_cast hm
      pos := hp
      metric := fun _ h => (ht _ h).of_le (by exact_mod_cast hj)
      sliced := he.mono fun _ h _ hp => (h _ hp).1.sliced }
  obtain ⟨b⟩ := w.band
  exact ⟨_, b.side, b.labelsFor, b.cuts wide hw hg hc⟩

/-! ## Assembly (closed, flat-end case) -/

open scoped Assembly.Target

def done [Run] [Deck] [Mids] [Closed.Passage] [WideTrims] (pair : Labels × Trims) : Prop :=
  letI := pair.1
  letI := pair.2
  LabelsOK ∧ TrimsOK ∧ TrimsFit ∧ OptTrims

public def choice [Run] [Deck] [Mids] [Closed.Passage] [WideTrims] : Labels × Trims :=
  letI : Nonempty (Labels × Trims) := ⟨fixedLabels,fixedTrims⟩
  Classical.epsilon done

@[instance_reducible, expose]
public def labels [Run] [Deck] [Mids] [Closed.Passage] [WideTrims] : Labels := choice.1

@[instance_reducible, expose]
public def trims [Run] [Deck] [Mids] [Closed.Passage] [WideTrims] : Trims := choice.2

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.A] attribute [instance] SmoothBranching.Glue.TrimMove.labels SmoothBranching.Glue.TrimMove.trims

variable [Run] [Deck] [Mids] [Closed.Passage] [WideTrims] [ECore]
  [Chambers] [Closed.Helpers] [BiGauge] [BaseStation] [Closed.PassageOK]
  [DeckOK] [DeckOpt] [MidsOK] [Closed.FoldOpt] [WideTrimsOK] [Closed.WideTrimsOK] [Eikonal.API]

lemma choice_spec : done choice := by
  have hc : ∀ᶠ n in atTop, ContinuousOn (Closed.Passage.h n).r (Iic 0 ×ˢ {θ | rad θ = 1}) := by
    filter_upwards [Closed.PassageOK.graph.valid] with n hn
    exact fun _ hp => (hn.basic.reg.cd (lt_of_le_of_lt hp.1 Chambers.o_pos)
      hp.2).continuousAt.continuousWithinAt
  let k := Run.r + 3000
  have hk : (k : ℕ∞ω) + 1 ≤ (Run.r + 4000 : ℕ) := by
    exact_mod_cast (show k + 1 ≤ Run.r + 4000 by omega)
  obtain ⟨Z, side, hZ, cuts⟩ := trim (k := k) (by omega) (by omega)
    (by change k + 1 ≤ Run.r + 5000; omega) DeckOK.geom
    DeckOpt.opt MidsOK.runs (G := fun n => (Closed.Passage.h n).toRadGraph)
    (fun θ h => (Closed.FoldOpt.tends θ h).of_le hk) WideTrimsOK.good Closed.WideTrimsOK.wider hc
  obtain ⟨t,ht⟩ := cuts.choice
  obtain ⟨s,hs⟩ := ht.choice
  let lab : Labels := ⟨Z⟩
  let tr : Trims := ⟨s,side,t⟩
  exact Classical.epsilon_spec
    (show ∃ p, done p from ⟨(lab,tr), ⟨hZ⟩,
      ⟨hs.mono fun _ h => h.2.1⟩, ⟨hs.mono fun _ h => h.1⟩, ⟨hs.mono fun _ h => h.2.2⟩⟩)

public theorem labelSpec : @LabelsOK _ _ labels :=
  choice_spec.1

public theorem trimsSpec : @TrimsOK _ _ labels trims :=
  choice_spec.2.1

public theorem trimsFit : @TrimsFit _ trims :=
  choice_spec.2.2.1

public theorem optTrims : @OptTrims _ _ labels trims :=
  choice_spec.2.2.2

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.A] attribute [instance]
  SmoothBranching.Glue.TrimMove.labelSpec SmoothBranching.Glue.TrimMove.trimsSpec
  SmoothBranching.Glue.TrimMove.trimsFit SmoothBranching.Glue.TrimMove.optTrims

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue.TrimMove
