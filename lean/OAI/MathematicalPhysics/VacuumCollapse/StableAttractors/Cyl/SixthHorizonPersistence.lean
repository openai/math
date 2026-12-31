module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCmp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Hor.SixthHorizonJetWeave -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthSegment -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.SixthHorizonLinear -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CvJet -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCompare -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Loc.GeoLocalSmoothFamily -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcExtend -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Persistence of the attracting horizon (V B3)

Weak convergence on anchored windows gives persistence, with C¹
comparison of both the corrected lift and the generator flow on each
window. Strong comparison gives high comparison of horizons, including
in the nonperiodic case needed for launch.

`Thread` proves internal persistence results from:
initial slices matching at arbitrarily early starts, and availability of
bounds on higher derivatives of bounded-time transitions. Here we arrange
these hypotheses. For weak comparison we smooth a model slice, use
periodicity to repeat starts, and get high bounds for each actual geometry
from periodicity. For strong grid comparison we use a sufficiently regular
model slice, and get family-uniform higher bounds from high metric (and
hence flow) comparison.

Exported theorems start at `Freezes.persist`. Additionally we have two
simple C⁰ comparison results for any global horizon: `RayCmp.cv_lift`
and `IsHorizon.converges`.

See also `Horizontal` for the linearized dynamics arguments useful on
their own in cone formation.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

open scoped Accelerate FastAdditive

section
namespace Hor

open Ray Set Filter Topology

variable {s : Side} {k : ℕ} {g₀ : GField} {h₀ : Horizon}

-- begin internal

/-! ## Supplying high bounds

We present a compactness criterion on the relevant transition maps,
and obtain supply bounds in a family. This will also apply to a single
periodic geometry, viewed as a constant family.
-/

lemma Long.priced {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type} [Axes E ι] [Fintype ι]
    {n : ℕ} {f : ℋ (E → F)} {f₀ : E → F} {x : ℋ E} {x₀ : E}
    {L : ℋ ℝ} (hl : Long L) (j : CvJet n f x f₀ x₀) :
    Ev (Priced n f x L) := by
  exact (eventually_all_finite (finite_Icc 1 n)).mpr fun i hi =>
    hl.bounds (cv_dnorm (j.lower (by exact_mod_cast hi.2)))

/-- High compactness at the level of finite time transitions. -/
def Covered (k : ℕ) (s : Side) (g : ℋ GField) (c : ℋ Corr) : Prop :=
  ∀ ⦃x b : ℋ ℝ⦄ ⦃t : ℝ⦄, Ev (0 ≤ dur s x b) → Cv (dur s x b) t →
    ∀ ⦃z : ℋ (Phase 3)⦄ ⦃z₀ : Phase 3⦄, Ev (z ∈ bandSpot) → Cv z z₀ →
      ∃ J, CvJet (depth k) (jump g c x b) z J z₀

lemma Covered.supply {g : ℋ GField} {c : ℋ Corr} (cov : Covered k s g c)
    (K : ℝ) {G : Loom} (sl : Slice (depth k) G) :
    ∃ C > (0 : ℝ), Ev (Supply k s g c G K C) := by
  refine finite_bound fun L hl => ?_
  have tally : Ev (Tally (depth k) G L) := by
    refine Ev.forall_iff.mpr fun θ => Ev.imp_iff.mpr fun ht => ?_
    obtain ⟨_, ht, ct⟩ := exists_cv_mem (isCompact_shell _) ht
    exact hl.priced (CvJet.fixed (wrap_reg (sl.reg (ne_zero_of_mem_shell ht))) ct)
  have step : Ev (∀ a b, dur s a b ∈ Icc 0 K →
      ∀ z ∈ bandSpot, jump g c a b z ∈ bandSpot → ∀ θ ∈ shell 3,
        Priced (depth k) (carry g c a b) (θ, z) L) := by
    simp only [Ev.forall_iff, Ev.imp_iff]
    intro a b hb z hz hy θ ht
    obtain ⟨_, _, cd⟩ := exists_cv_mem isCompact_Icc hb
    obtain ⟨_, ht, ct⟩ := exists_cv_mem (isCompact_shell _) ht
    obtain ⟨_, _, cz⟩ := exists_cv_mem compact_bandSpot hz
    obtain ⟨_, j⟩ := cov (hb.mono fun h => h.1) cd hz cz
    have ne := bandSpot_ne (j.val.mem_closed compact_bandSpot.isClosed hy)
    exact hl.priced (sendJet cz j ct (ne_zero_of_mem_shell ht) ne)
  evt [tally, step]
  exact ⟨tally, step⟩

/-! ## Grid of anchors -/

def anchors (A L : ℝ) : Set ℝ := {x | ∃ n : ℤ, x = A + n*L}

lemma cofinal_anchors {L : ℝ} (hl : 0 < L) (A : ℝ) : Cofinal s (anchors A L) := by
  intro T
  cases s with
  | inner =>
    obtain ⟨n, h, _⟩ := existsUnique_add_zsmul_mem_Ico hl A T
    refine ⟨_, ⟨n, rfl⟩, ?_⟩
    simpa [dur, Side.sign, zsmul_eq_mul] using h.1
  | outer =>
    obtain ⟨n, h, _⟩ := existsUnique_add_zsmul_mem_Ico hl A (-T-L)
    refine ⟨_, ⟨n, rfl⟩, ?_⟩
    have hn := h.2.le
    rw [zsmul_eq_mul, sub_add_cancel] at hn
    simpa [dur, Side.sign] using neg_le_neg hn

/-! ## Periodic high bounds for one actual geometry -/

section

variable {L : ℝ} {g : GField} {c : Corr}

lemma undo_add (hc : c.Periodic L) (t : ℝ) (z : Phase 3) :
    undo c (t+L, z) = undo c (t, z) := by
  simp only [undo, recall, fiber, hc.act]

lemma undo_sub (hc : c.Periodic L) (t : ℝ) (z : Phase 3) :
    undo c (t-L, z) = undo c (t, z) := by rw [← undo_add hc, sub_add_cancel]

lemma Patch.stable (P : Patch k s g c) (hc : c.Periodic L) (hl : 0 < L) :
    StableUndo c := by
  have cont : ContinuousOn (undo c) (Icc 0 L ×ˢ bandSpot) :=
    fun _ h => (P.undo_reg _ (band_spot h.2)).continuousAt.continuousWithinAt
  intro ε he
  obtain ⟨δ, hd, u⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod compact_bandSpot).uniformContinuousOn_of_continuous cont) ε he
  refine ⟨δ, hd, fun b z y hz hy d => ?_⟩
  obtain ⟨n, hn, _⟩ := existsUnique_sub_zsmul_mem_Ico hl b 0
  rw [zsmul_eq_mul, zero_add] at hn
  have h := Ico_subset_Icc_self hn
  rw [← undo_sub (hc.int_mul n) b z, ← undo_sub (hc.int_mul n) b y]
  exact u (_, z) ⟨h, hz⟩ (_, y) ⟨h, hy⟩ (by simpa [Prod.dist_eq, hd] using d)

lemma jump_sub (hp : Periodic g L) (hc : c.Periodic L) (x b : ℝ) :
    jump g c (x-L) (b-L) = jump g c x b := by
  funext z
  change c.act (b-L, _) = _
  rw [undo_sub hc, ← hc.act, ← hp.dflow, sub_add_cancel, sub_add_cancel]
  rfl

lemma Patch.covered (P : Patch k s g c) (hl : 0 < L)
    (hp : Periodic g L) (hc : c.Periodic L) :
    Covered k s g c := by
  intro x b t hd cd z z₀ hz cz
  have ht : 0 ≤ t := ge_of_tendsto cd hd
  obtain ⟨n, x₀, cx⟩ := cv_anchor x L ⟨L, .all ⟨hl, le_rfl⟩⟩
  have cb := cv_later cx cd
  have w := P.forward (band_spot (cz.mem_closed compact_bandSpot.isClosed hz))
    (show 0 ≤ dur s x₀ (fwd s x₀ t) by rwa [dur_fwd])
  have j := (CvJet.fixed (w.reg P) (cx.prodMk_nhds (cb.prodMk_nhds cz))).right.right
  refine ⟨_, j.congr (.all ?_) .rfl⟩
  exact EventuallyEq.of_eq (jump_sub (hp.int_mul n) (hc.int_mul n) x b).symm

end

/-! ## Translating the weak comparison -/

lemma var_period {L : ℝ} {g : GField} (hp : Periodic g L)
    (x b : ℝ) (z : Phase 3) (v w : ℝ) (y : Phase 3) :
    dflowVar g (x+L) (b+L) z v w y = dflowVar g x b z v w y := by
  let f (p : ℝ × ℝ × Phase 3) := dflow g p.1 p.2.1 p.2.2
  have e : (fun p => f (p+(L, L, 0))) = f := by
    funext ⟨a, b, y⟩
    simp [f, hp.dflow]
  have d := congrArg (fun f => fderiv ℝ f (x, b, z) (v, w, y)) e
  simpa [fderiv_comp_add_right] using! d

-- end internal

public lemma compare_shift {g : ℋ GField} {c : ℋ Corr} {A A' : ℋ ℝ}
    {D : Set (ℝ × Phase 3)} (m : WeakCmp g c A g₀ D)
    (per : Ev (Periodic g (A-A') ∧ Corr.Periodic c (A-A'))) :
    WeakCmp g c A' g₀ D := /-impl-/ by
  let L : ℋ ℝ := A-A'
  have cv {t : ℋ ℝ} {t₀ : ℝ} (ct : Cv (t-A') t₀) : Cv ((t+L)-A) t₀ :=
    ct.congr_ev (by evt []; dsimp only [L]; ring)
  have sg {t u : ℋ ℝ} {z : ℋ (Phase 3)} (seg : Ev (Segment g t u z (tube 1))) :
      Ev (Segment g (t+L) (u+L) z (tube 1)) := by
    evt [per, seg]
    exact (per.1.segment _).mpr seg
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro _ _ _ _ ct cx hx
    exact (m.val (cv ct) cx hx).congr_ev (per.mono fun p => p.1.cons ..)
  · intro _ _ _ _ _ _ ct cu cz hz seg
    obtain ⟨s, d, f⟩ := m.ray (cv ct) (cv cu) cz hz (sg seg)
    exact ⟨s, d.congr_ev (per.mono fun p => congrFun (p.1.dflow ..) _),
      f.congr_ev (per.mono fun p => congrFun (p.1.factor ..) _)⟩
  · intro _ _ _ _ ct cz hz hx
    obtain ⟨d, f⟩ := m.corr (cv ct) cz hz hx
    exact ⟨d.congr_ev (per.mono fun p => p.2.act ..), fun cy =>
      (f cy).congr_ev (per.mono fun p => DFunLike.congr_fun (periodic_diff p.2 ..) _)⟩
  · intro _ _ _ _ _ _ ct cu cz hz seg inside _ _ _ _ dz _ cdt cdu init
    refine (m.linear (cv ct) (cv cu) cz hz (sg seg) inside (δz := dz) cdt cdu
      (init.congr_ev ?_)).congr_ev ?_
    · evt [per]
      rw [periodic_diff per.2]
    evt [per]
    rw [per.1.dflow, var_period per.1, periodic_diff per.2]

-- begin internal

/-! ## Smoothing a slice for weak comparison -/

namespace Slice

variable {G : Loom} (sl : Slice 1 G)
include sl

/-- Reinstate angular constraint and normalization. -/
def renew (F : Loom) (θ : X 3) : Phase 3 :=
  (len (F (ang θ)).1 • ang θ, ang (F (ang θ)).2)

def ReadyToUse (F : Loom) : Prop :=
  ∀ θ ∈ shell 3, len (F θ).1 ∈ Ioo 0.24 0.26 ∧ (F θ).2 ≠ 0

omit sl in
lemma renewed {F : Loom} (reg : ContDiff ℝ (↑(⊤ : ℕ∞)) F) (ready : ReadyToUse F) :
    Slice (depth k) (renew F) := by
  have pos {θ : X 3} (h : θ ∈ shell 3) : 0 < len (F θ).1 :=
    lt_trans (by norm_num) (ready _ h).1.1
  refine ⟨⟨depth_pos, fun θ _ => by simp [renew, ang_ang], ?_, ?_⟩, ?_⟩
  · intro θ hn
    have ok := ready _ (ang_mem hn)
    have i : CAt (depth k) ang θ := contDiffAt_ang hn
    have y : CAt (depth k) (F ∘ ang) θ :=
      ((show CAt ⊤ F (ang θ) from reg.contDiffAt).lower le_top).comp θ i
    have l : CAt (depth k) (len ∘ (fun t => (F (ang t)).1)) θ :=
      (contDiffAt_len (len_pos.mp (pos (ang_mem hn)))).comp θ y.fst
    exact (l.smul i).prodMk ((contDiffAt_ang ok.2).comp (g := ang) θ y.snd)
  · intro θ hn
    have ok := ready _ (ang_mem hn)
    have r : len (renew F θ).1 ∈ Ioo 0.24 0.26 := by
      simpa [renew, len_smul, len_ang hn, abs_len] using ok.1
    exact ⟨⟨le_trans r.2.le (by norm_num), len_ang ok.2⟩, Ioo_subset_Icc_self r⟩
  · intro θ hn
    exact (ang_smul (pos (ang_mem hn)) _).trans (ang_ang θ)

lemma renew_eq {F : Loom} (eq : ∀ θ ∈ shell 3, F θ = G θ) {θ : X 3} (hn : θ ≠ 0) :
    renew F θ = G θ := by
  rw [renew, eq _ (ang_mem hn), sl.round θ hn]
  refine Prod.ext ?_ (ang_of_mem (sl.spot hn).unit)
  change len (G θ).1 • ang θ = _
  rw [← sl.angle hn]
  exact len_smul_ang _

/-- Start with a C¹ slice in the interior of the band, smooth its
values on the sphere and restore constraints by `renew`. -/
lemma approximate (k : ℕ) (inside : ∀ θ, θ ≠ 0 → len (G θ).1 ∈ Ioo 0.24 0.26) :
    ∃ F : ℋ Loom, Ev (Slice (depth k) F) ∧ Tracks 1 F G := by
  obtain ⟨G', reg, eq⟩ := COn.extend_closed_nat (n := 1) (isCompact_shell _).isClosed
    (fun _ h => sl.reg (ne_zero_of_mem_shell h))
  obtain ⟨f, hf, e, smooth, _⟩ := Loc.smooth_family (k := 1) reg
  subst G'
  have eq (θ : X 3) (h : θ ∈ shell 3) : f 0 θ = G θ := (eq θ h).symm.self_of_nhds
  have ci : Cv big⁻¹ 0 := tendsto_inv_atTop_zero.comp big_long.tendsto
  have jet {θ : ℋ (X 3)} {θ₀ : X 3} (ct : Cv θ θ₀) :
      CvJet 1 (f big⁻¹) θ (f 0) θ₀ :=
    (CvJet.fixed hf.contDiffAt (ci.prodMk_nhds ct)).right
  refine ⟨renew (f big⁻¹), ?_, ?_⟩
  · have ready : Ev (ReadyToUse (f big⁻¹)) := by
      refine Ev.forall_iff.mpr fun θ => Ev.imp_iff.mpr fun ht => ?_
      obtain ⟨_, ht, ct⟩ := exists_cv_mem (isCompact_shell _) ht
      have c := (jet ct).val
      rw [eq _ ht] at c
      have hn := ne_zero_of_mem_shell ht
      exact (((c.post continuousAt_fst).post continuous_len.continuousAt).ev
        (isOpen_Ioo.mem_nhds (inside _ hn))).and
        ((c.post continuousAt_snd).ev (eventually_ne_nhds (sl.spot hn).adm.ne))
    evt [ready]
    exact renewed (smooth _ (inv_pos.mpr big_pos).ne') ready
  · intro θ θ₀ ct hn
    have e : f 0 (ang θ₀) = G θ₀ := (eq _ (ang_mem hn)).trans (sl.round θ₀ hn)
    have i := CvJet.fixed (k := 1) (contDiffAt_ang hn) ct
    have y := i.thenPost (jet i.val)
    have xne : (f 0 (ang θ₀)).1 ≠ 0 := by rw [e]; exact sl.away hn
    have pne : (f 0 (ang θ₀)).2 ≠ 0 := by rw [e]; exact (sl.spot hn).adm.ne
    have j : CvJet 1 (renew (f big⁻¹)) θ (renew (f 0)) θ₀ :=
      ((y.fst.smooth (contDiffAt_len xne)).smul i).prodMk
        (y.snd.smooth (contDiffAt_ang pne))
    exact j.congr (by evt []; rfl)
      ((eventually_ne_nhds hn).mono fun _ h => (sl.renew_eq eq h).symm)

end Slice

/-! ## Periodic persistence -/

lemma make_patches {g : ℋ GField} {c : ℋ Corr} (fr : Freezes k s g c)
    (hg : Ev (GoodSide (k+15) s g)) (hc : Ev (Corr.Regular (k+12) c)) :
    Ev (Patch k s g c) := by
  evt [hg, hc, fr.differential_kernel] with hg hc ker
  exact ⟨hg, by simpa [depth], ker⟩

/-- The main weak comparison construction. Choose one window, use a
smoothed seed matching its frozen horizon, and periodically repeat
it at starting cuts. `Covered` (hence `Supply`) is used separately
for each actual geometry; we do not have uniform high comparison. -/
lemma periodic_fleet {g : ℋ GField} {c : ℋ Corr}
    (fr : Freezes k s g c)
    (hg : Ev (GoodSide (k+15) s g))
    (hc : Ev (Corr.Regular (k+12) c))
    (per : Ev (∃ L > (0 : ℝ), Periodic g L ∧ Corr.Periodic c L)) :
    ∃ B : ℋ Net, Fleet k s g c B ∧ Ev (StableUndo c) := by
  have patches := make_patches fr hg hc
  obtain ⟨L, hL⟩ := Ev.exists_iff.mp per
  obtain ⟨A, _, _, _, att, m⟩ := fr.freeze 0
  obtain ⟨G, sl, tr⟩ := (att.hbase.slice 0).approximate k
    (fun _ hn => (att.hbase.point 0 hn).len_range)
  have fam : Family k s g c G (anchors A L) := by
    refine ⟨?_, fr, fun a ha => ⟨_, _, att, compare_shift m ?_, tr⟩⟩
    · evt [patches, hL, sl]
      exact ⟨patches, sl, cofinal_anchors hL.1 A⟩
    · evt [ha, hL]
      obtain ⟨n, e⟩ := ha
      rw [show A-a = ((-n : ℤ) : ℝ)*L by rw [e, Int.cast_neg]; ring]
      exact ⟨hL.2.1.int_mul _, hL.2.2.int_mul _⟩
  obtain ⟨K, _, r⟩ := fam.route
  -- At this point K is uniform, but we need only an individual supply.
  have : Ev (∃ C, Supply k s g c G K C) := by
    evt [patches, hL, sl]
    obtain ⟨_, _, h⟩ := (patches.covered hL.1 hL.2.1 hL.2.2).supply K sl
    exact ⟨_, Ev.const_iff.mp h⟩
  obtain ⟨_, sup⟩ := Ev.exists_iff.mp this
  obtain ⟨B, h, _⟩ := fam.exists_fleet r sup
  refine ⟨B, h, ?_⟩
  evt [patches, hL]
  exact patches.stable hL.2.2 hL.1

lemma trace_eq {g : ℋ GField} {c : ℋ Corr} {h h' : ℋ Horizon} {A : ℋ ℝ}
    (tr : HorTrace s g h c A g₀ h₀) (e : Ev (h = h')) :
    HorTrace s g h' c A g₀ h₀ where
  pos ct cθ hn := (tr.pos ct cθ hn).congr (e.mono fun h => EventuallyEq.of_eq h.symm) .rfl
  lift ct cθ hn := (tr.lift ct cθ hn).congr (by evt [e]; rw [e]) .rfl
  flow ct cu cθ hn := (tr.flow ct cu cθ hn).congr (by evt [e]; rw [e]) .rfl

/-! ## Strong comparison on grids -/

lemma Patch.crossing_germ {g : GField} (P : Patch k s g Corr.id)
    {a b : ℝ} {z : Phase 3} (hz : Spot z) (seg : Segment g a b z (tube 1)) :
    crossing g Corr.id =ᶠ[𝓝 (a, b, z)] fun p => dflow g p.1 p.2.1 p.2.2 := by
  have ct : Continuous (fun p : ℝ × ℝ × Phase 3 => len p.2.2.1) :=
    continuous_len.comp continuous_snd.snd.fst
  filter_upwards [seg.flows.eventually, ct.continuousAt (gt_mem_nhds hz.lt)] with p F hx
  have hu := P.act_undo' p.1 hx F.ne_start
  rw [Corr.act_id, dir_of_freq (P.undo_spot' p.1 hx F.ne_start).unit] at hu
  rw [crossing, jump, Corr.act_id, hu, F.dflow_dir, dir_of_freq F.freq_dflow]

lemma met_crossing {g : ℋ GField}
    (patches : Ev (Patch k s g Corr.id))
    (att : IsAttractor k s g₀ h₀) {A : ℋ ℝ} (met : MetCmp (k+15) g A g₀)
    {a b : ℋ ℝ} {a₀ b₀ : ℝ} (ca : Cv (a-A) a₀) (cb : Cv (b-A) b₀)
    (hd : Ev (0 ≤ dur s a b))
    {z : ℋ (Phase 3)} {z₀ : Phase 3} (hz : Ev (Spot z)) (cz : Cv z z₀) :
    CvJet (depth k) (crossing g Corr.id) (a, b, z)
      (fun p => dflow g₀ p.1 p.2.1 p.2.2) (a₀, b₀, z₀) := by
  have hn := ne_of_freq_eq (cz.mem_closed disk_compact.isClosed (hz.mono Spot.disk)).2
  have seg : Ev (Segment g a b z (tube 1)) := by
    evt [patches, hd, hz]
    exact patches.basic.segment le_rfl hz.adm.ne hz.adm.loc hd
  have le : (depth k : ℕ∞) + 1 ≤ k+15 :=
    by exact_mod_cast (show k+12+1 ≤ k+15 by omega)
  have j := MetCmp.segment (met.of_le le) (patches.mono Patch.basic)
    (att.good.of_le (by decide)) ca cb cz hn seg
  refine j.2.2.1.congr ?_ .rfl
  evt [patches, hz, seg]
  exact patches.crossing_germ hz seg

lemma met_weak {g : ℋ GField} (hg : Ev (GoodSide (k+15) s g))
    (att : IsAttractor k s g₀ h₀) {A : ℋ ℝ} (met : MetCmp (k+15) g A g₀) :
    WeakCmp g Corr.id A g₀ (horSet s h₀) := by
  have le : (2 : ℕ∞) ≤ k+15 := le_trans (by decide) le_add_self
  exact (MetCmp.weak (met.of_le le) (hg.mono fun h => h.of_le le) (att.good.of_le (by decide))).mono
    (subset_univ _)

/-- Strong comparison of the horizons in a window with strong metric
comparison (and identity correction), if mesh slices equipped with
uniform high bounds. Match the slices with one derivative lost and
add time dependence by high derivative comparison of flows. -/
lemma Fleet.high_cmp {g : ℋ GField} {B : ℋ Net}
    (F : Fleet k s g Corr.id B) (high : High k B)
    (att : IsAttractor k s g₀ h₀) {A : ℋ ℝ} (met : MetCmp (k+15) g A g₀) :
    HorCmp (k+10) (theHorizon s g) A h₀ := by
  have M : Around k s g Corr.id A g₀ h₀ :=
    ⟨F.patches, att, met_weak (F.patches.mono Patch.good) att met⟩
  have eq := F.canonical (F.patches.mono fun P => P.stable (Corr.periodic_id 1) one_pos)
  have pos : (1 : ℕ∞) ≤ (k+10 : ℕ) := by exact_mod_cast (show 1 ≤ k+10 by omega)
  have le : ((k+10 : ℕ) : ℕ∞) ≤ depth k := by exact_mod_cast (show k+10 ≤ k+12 by omega)
  intro a a₀ θ θ₀ ca ct hn
  have j := F.high_tracks high M.basic ca ct hn
  have spot : Ev (Spot (B a θ)) := by
    evt [F.mesh, ct.ev (eventually_ne_nhds hn)] with m ht
    exact (m.slice a).spot ht
  have cross := met_crossing F.patches att met ca ca (by evt []; simp [dur]) spot j.val
  have r := radiusJet att.hbase ct hn (F.joint_aux att.hbase pos ca ct hn j (cross.lower le))
  push_cast at r
  exact r.congr (eq.mono fun h => EventuallyEq.of_eq h.1.symm) .rfl

lemma grid {g : ℋ GField} (hg : Ev (GoodSide (k+15) s g))
    (att : IsAttractor k s g₀ h₀) (hh : IsHorizon (k+15) s g₀ univ h₀)
    (L : ℋ ℝ) (hb : ∃ M : ℝ, Ev (L ∈ Ioc 0 M))
    (met : ∀ n : ℋ ℤ, MetCmp (k+15) g (n*L) g₀) :
    Ev (IsHorizon (k+10) s g univ (theHorizon s g)) ∧
      ∀ n : ℋ ℤ, HorCmp (k+10) (theHorizon s g) (n*L) h₀ := by
  -- One sufficiently regular slice can be seeded at any grid anchor.
  let G := horLift s h₀ 0
  have sl : Slice (depth k) G := by
    have s := att.hbase.slice 0
    have le : (depth k : ℕ∞) + 1 ≤ k+15 :=
      by exact_mod_cast (show k+12+1 ≤ k+15 by omega)
    exact ⟨⟨depth_pos, s.round,
      fun hn => (hh.reg_lift le (mem_univ 0) hn).right, s.band⟩, s.angle⟩
  obtain ⟨_, hL⟩ := hb
  have fr : Freezes k s g Corr.id := by
    have le : (10 : ℕ∞) ≤ k + 15 := le_trans (by decide) le_add_self
    refine ⟨hg.mono (fun h => h.of_le le), Ev.const_iff.mpr (Corr.regular_id _), fun a => ?_⟩
    obtain ⟨n, ha⟩ := cv_anchor a L ⟨_, hL⟩
    exact ⟨_, ha, _, _, att, met_weak hg att (met n)⟩
  have patches := make_patches fr hg (Ev.const_iff.mpr (Corr.regular_id _))
  -- At all starts we match that model, using metric comparison with
  -- *no* offset between frozen time zero and actual start.
  have fam : Family k s g Corr.id G (anchors 0 L) := by
    refine ⟨?_, fr, fun a ha => ?_⟩
    · evt [patches, hL]
      exact ⟨patches, sl, cofinal_anchors hL.1 _⟩
    · obtain ⟨n, e⟩ := Ev.exists_iff.mp ha
      have m : MetCmp (k+15) g a g₀ := by
        intro t t₀ x x₀ ct
        exact met n (ct.congr_ev (by evt [e]; rw [e, zero_add]))
      exact ⟨_, _, att, met_weak hg att m,
        fun _ _ ct hn => CvJet.fixed ((sl.reg hn).lower depth_pos) ct⟩
  -- Juxtapose high comparisons at all grid windows for uniform supply.
  have covered : Covered k s g Corr.id := by
    intro x b _ hd cd z z₀ hz cz
    obtain ⟨n, _, cx⟩ := cv_anchor x L ⟨_, hL⟩
    have j := met_crossing patches att (met n) cx (cv_later cx cd) hd (hz.mono band_spot) cz
    exact ⟨_, j.right.right⟩
  obtain ⟨K, _, r⟩ := fam.route
  obtain ⟨_, _, sup⟩ := covered.supply K sl
  obtain ⟨_, F, hi⟩ := fam.exists_fleet r sup
  have ca := F.canonical (patches.mono fun P => P.stable (Corr.periodic_id 1) one_pos)
  exact ⟨ca.mono (fun h => h.2.1), fun n => F.high_cmp ⟨_, hi⟩ att (met n)⟩

-- end internal

end Hor
end

public section

open Ray Set

-- begin internal

open Hor Filter Topology

-- end internal

variable {s : Side} {k : ℕ} {g₀ : GField} {h₀ : Horizon}

section

variable {g : ℋ GField} {c : ℋ Corr}

section

variable (hf : Freezes k s g c) (hg : Ev (GoodSide (k+15) s g))
    (hc : Ev (Corr.Regular (k+12) c))
    (hp : Ev (∃ L > (0 : ℝ), Periodic g L ∧ Corr.Periodic c L))
include hf hg hc hp

/-- Persistence despite only weak comparison of actual with frozen rays,
centered on windows. The actual period need not be bounded and the frozen
geometry may vary from window to window; crucially the windows around any
chosen time allow comparison for *arbitrarily large standard durations*.
Also the flow derivative comparison can be limited to a neighborhood of
the frozen generators (see `WeakCmp`). -/
theorem Freezes.persist :
    Ev (IsHorizon (k+10) s g univ (theHorizon s g) ∧
      Attracts s g (theHorizon s g)) := /-impl-/ by
  obtain ⟨_, F, un⟩ := periodic_fleet hf hg hc hp
  exact (F.canonical un).mono And.right

/-- Comparison in any such window. -/
theorem Freezes.trace {B : ℋ ℝ}
    (hat₀ : IsAttractor 0 s g₀ h₀)
    (m : WeakCmp g c B g₀ (horSet s h₀)) :
    HorTrace s g (theHorizon s g) c B g₀ h₀ := /-impl-/ by
  obtain ⟨_, F, un⟩ := periodic_fleet hf hg hc hp
  have patches := F.patches.mono (fun p => p.lower (Nat.zero_le k))
  exact trace_eq (F.trace ⟨patches, hat₀, m⟩) ((F.canonical un).mono And.left)

end

/-- Strong tracking of a fixed model at equally spaced anchors, even
for nonperiodic actual geometry (launch). -/
theorem persist_horizon_grid
    (hg : Ev (GoodSide (k+15) s g))
    (hat₀ : IsAttractor k s g₀ h₀)
    (hh₀ : IsHorizon (k+15) s g₀ univ h₀)
    (L : ℋ ℝ) (hb : ∃ M : ℝ, Ev (L ∈ Ioc 0 M))
    (hm : ∀ n : ℋ ℤ, MetCmp (k+15) g (n*L) g₀) :
    ∃ h : ℋ Horizon, Ev (IsHorizon (k+10) s g univ h) ∧
      ∀ n : ℋ ℤ, HorCmp (k+10) h (n*L) h₀ := /-impl-/ by
  exact ⟨_, grid hg hat₀ hh₀ L hb hm⟩

/-- Strong comparison, bounded actual period. -/
theorem MetCmp.horizon_high (m : MetCmp (k+15) g 0 g₀)
    (hg : Ev (GoodSide (k+15) s g))
    (hat₀ : IsAttractor k s g₀ h₀)
    (hh₀ : IsHorizon (k+15) s g₀ univ h₀)
    (hp : ∃ M : ℝ, Ev (∃ L ∈ Ioc 0 M, Periodic g L)) :
    HorCmp (k+10) (theHorizon s g) 0 h₀ := /-impl-/ by
  obtain ⟨_, hp⟩ := hp
  obtain ⟨L, hl⟩ := Ev.exists_iff.mp hp
  obtain ⟨_, cmp⟩ := grid hg hat₀ hh₀ L ⟨_, hl.mono And.left⟩ (by
    intro n
    exact m.shift (by evt [hl]; rw [sub_zero]; exact hl.2.int_mul n))
  intro t _ _ _ ct cθ hn
  exact cmp 0 (t := t) (by simpa using ct) cθ hn

/-- C⁰ comparison needs no persistence hypotheses: any global horizon
compares to any attracting one. -/
theorem RayCmp.cv_lift {B : ℋ ℝ}
    (m : RayCmp g B g₀)
    (hh₀ : IsHorizon 2 s g₀ univ h₀) (hat₀ : Attracts s g₀ h₀)
    (hg : Ev (GoodSide 2 s g))
    {h : ℋ Horizon} (hh : Ev (IsHorizon 2 s g univ h))
    {t : ℋ ℝ} {t₀ : ℝ} {θ : ℋ (X 3)} {θ₀ : X 3}
    (ht : Cv (t-B) t₀) (ha : Cv θ θ₀) (hn : θ₀ ≠ 0) :
    Cv (horLift s h t θ) (horLift s h₀ t₀ θ₀) := /-impl-/ by
  have ne := ha.ev (eventually_ne_nhds hn)
  let z : ℋ (Phase 3) := horLift s h t θ
  have hd : Ev (z ∈ disk) := by
    evt [hh, ne]
    exact ⟨(hh.len_lift (mem_univ _) ne).2.le.trans (by norm_num),
      hh.freq_lift (by decide) (mem_univ _) ne⟩
  obtain ⟨y, hy, cy⟩ := exists_cv_mem disk_compact hd
  -- A limit point on some actual horizons flows forever in the frozen disk.
  have mem : (t₀, y) ∈ horSet s h₀ := by
    rw [← dir_of_freq hy.2]
    apply hat₀.mem_of_trapped hh₀
    intro b _
    have cb : Cv ((b+B)-B) b := by simp
    refine (m.ray ht cb cy (hd.mono fun h => h.2) ?_).1
    evt [hh, hg, ne]
    exact hh.segment_lift hg _ _ ne
  obtain ⟨φ, hφ, he⟩ := mem
  change y = horLift s h₀ t₀ φ at he
  subst y
  have hne := ne_zero_of_mem_shell hφ
  have a := (cy.post continuousAt_fst).post
    (continuousAt_ang (hh₀.pos_ne (mem_univ t₀) hne))
  have e : ang φ = ang θ₀ := by
    rw [← hh₀.ang_lift (mem_univ t₀) hne]
    exact tendsto_nhds_unique a ((ha.post (continuousAt_ang hn)).congr_ev (by
      evt [hh, ne]; exact (hh.ang_lift (mem_univ _) ne).symm))
  rw [← hh₀.lift_ang, ← e, hh₀.lift_ang]
  exact cy

end

/-- Convergence at negative infinity from asymptotic metric tracking. -/
theorem IsHorizon.converges {g : GField} {h : Horizon}
    (hh : IsHorizon 2 s g univ h) (hg : GoodSide 2 s g)
    (hat₀ : IsAttractor k s g₀ h₀)
    (hm : ∀ ε > (0 : ℝ), ∃ T : ℝ, ∀ x ∈ tube 1, x 0 ≤ T → ∀ w : List (Fin 4), w.length ≤ 1 →
      ‖pds w g x - pds w g₀ x‖ ≤ ε) :
    ∀ ε > (0 : ℝ), ∃ T : ℝ, ∀ x : X 4, x 0 ≤ T → rad x = 1 → |h x - h₀ x| ≤ ε := /-impl-/ by
  intro ε he
  suffices ∃ T > (0 : ℝ), Ev (∀ x : X 4, x 0 ≤ -T → rad x = 1 → |h x - h₀ x| ≤ ε) by
    obtain ⟨T, _, r⟩ := this
    exact ⟨-T, Ev.const_iff.mp r⟩
  apply finite_bound
  intro L hl
  simp only [Ev.forall_iff, Ev.imp_iff]
  intro x hx hr
  have H := hat₀.hbase
  obtain ⟨B, t, sync, ct⟩ := H.anchor (x 0)
  -- The window about B is at negative infinity, so both geometries
  -- compare weakly there to the same model.
  have met : MetCmp 1 g B g₀ := by
    intro a a₀ y y₀ ca cy hy
    have j := (sync.met ca cy hy).lower (show (1 : ℕ∞) ≤ 2 by decide)
    refine ⟨?_, j.reg, fun w hw => (j.cv w hw).congr_dist ?_⟩
    · intro n hn
      evt [hy]
      exact (hg.good (X.cons a y) hy).smooth.lower (le_trans hn (by decide))
    apply Metric.tendsto_nhds.mpr
    intro δ d
    obtain ⟨T, late⟩ := hm (δ/2) (by positivity)
    have bound := hl.bounds (Tendsto.sub (ca.sub ct) (cv_const : Cv T T))
    change Ev (dist (dist (pds w g₀ (X.cons a y)) (pds w g (X.cons a y))) 0 < δ)
    evt [bound, hx, hy]
    have ha : a ≤ T := by linarith
    rw [dist_zero_right, Real.norm_of_nonneg dist_nonneg, dist_comm, dist_eq_norm]
    exact lt_of_le_of_lt (late (X.cons a y) hy ha w (by exact_mod_cast hw)) (by linarith)
  -- Thus the horizon radii compare to the same limit.
  obtain ⟨θ, ht, cθ⟩ := exists_cv_mem (isCompact_shell 3) (x := X.tail x) hr
  have cv {g' : GField} {h' : Horizon} (hg' : GoodSide 2 s g')
      (hh' : IsHorizon 2 s g' univ h') (r : RayCmp g' B g₀) :
      Cv (h' x) (len (horLift s h₀ t θ).1) := by
    have y := r.cv_lift H.hor hat₀.attracts
      (Ev.const_iff.mpr hg') (Ev.const_iff.mpr hh') ct cθ (ne_zero_of_mem_shell ht)
    refine ((y.post continuousAt_fst).post continuous_len.continuousAt).congr_ev ?_
    evt [hr]
    exact (hh'.len_pos_eq (mem_univ _) (ne_zero_of_mem_shell hr)).trans
      (congrArg h' (X.cons_tail x))
  have d := (cv hg hh (met.ray (Ev.const_iff.mpr hg) H.good)).sub (cv H.good H.hor sync.ray)
  rw [sub_self] at d
  exact Cv.ev d.abs (ge_mem_nhds (by simpa using he : |(0 : ℝ)| < ε))

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl
