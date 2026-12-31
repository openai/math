module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.NoTrap.Rail
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.NoTrap.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MergerReport
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CreaseVista
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease.History.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.CreaseFilm
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Signal.Stability
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Signal.Scale
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldCrossing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsTensor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lite
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometryTube
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease.History.Proof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease.Construction

/-!
# Narrowing a hypothetical trap into a guarded shaft

Use a vista: geometry in a
completed auxiliary workspace, with finite communication tests extending
through a canopy and into a shaft in the expanding chamber portion.

* Install a split tube, guarded all the way up from arbitrarily
  early clocks. The split tube no-source theorem then precludes a
  trap contained in the shaft inset (`clock`). Use per-pane limits
  on finite windows; needn't compare across the seam.
* Reduce to such traps (`narrow`): any potential trap in
  the retained portion would have to lie in this inset; elsewhere,
  the communication tests and the sky index obstruction rule it out.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.NoTrap

noncomputable section
open SmoothBranching

set_option autoImplicit false

section
open SmoothBranching.Extensions

open _root_.Set _root_.Filter SmoothBranching.Geometry SmoothBranching.World.Signal SmoothBranching.Bichar
open scoped Topology Matrix.Norms.Elementwise

/-!
## Finite-window stability of split guard

Near the seam, use convergence on each side. At sufficiently
negative times the unsplit Room test alone suffices.
-/

section

variable {ι : Type} {l : Filter ι}

/-- Convergence with a margin around the slab. -/
def Limit (l : Filter ι) (G : ι → Met) (g : Met) (J : Set ℝ) :=
  ∃ U, Weak l G (fun _ => Corr.unit) g U ∧ tube low high J ⊆ U

variable {G : ι → Met} {g : Met} {J : Set ℝ}

lemma Limit.reindex {κ : Type} {k : Filter κ} {f : κ → ι}
    (h : Limit l G g J) (hf : Tendsto f k l) :
    Limit k (fun i => G (f i)) g J := by
  obtain ⟨_, w, s⟩ := h
  exact ⟨_, w.reindex hf, s⟩

lemma Limit.tube_ok [TubeAPI] (h : Limit l G g J) (setup : Setup g low high)
    {K : Set ℝ} (sub : K ⊆ J) (cmp : IsCompact K) :
    ∀ᶠ i in l, Tube (G i) low high K := by
  obtain ⟨U, w, s⟩ := h
  have su := (tube_mono sub).trans s
  refine (setup.mono (subset_univ _)).persists cmp
    ((w.metric.mono su).tendstoLocallyUniformlyOn) ?_
  exact eventually_forall_compact (isCompact_tube cmp) (fun _ hp =>
    w.eventually_regular _ (su hp))

lemma Limit.room_neg {P D : ℝ}
    (h : Limit l G g (Iic 0)) (room : Room g D) :
    ∀ᶠ i in l, ∀ t ∈ Icc (-3 * D - P) (-3 * D), ∃ b ≤ D, RoomAt (G i) t b := by
  obtain ⟨U, w, s⟩ := h
  apply eventually_forall_compact isCompact_Icc
  intro t ht
  obtain ⟨b, hb, r⟩ := room t
  have ht' : t + 3 * b ≤ 0 := by linarith [ht.2]
  have sub : Icc t (t + 3 * b) ⊆ Iic 0 := fun _ hx => hx.2.trans ht'
  exact (r.persists (w.reindex tendsto_fst) ((tube_mono sub).trans s)
    tendsto_snd).mono fun _ ri => ⟨_, hb, ri⟩

lemma guard_neg {f : Bool → Met} {t T b : ℝ}
    (r : RoomAt (f false) t b) (hn : t + 3 * b ≤ 0) (pos : 0 < T) :
    Guard f T t b := by
  have e : t + b < t + 3 * b := by linarith [r.pos]
  refine ⟨r.pos, hn.trans_lt pos, ?_, false, t, t + b, le_rfl,
    lt_add_of_pos_right _ r.pos, e, fun _ hx => hx.2.trans (e.le.trans hn), r.first⟩
  intro i s u hs su hu sub
  cases i
  · exact r.slow.mono (Icc_subset_Icc hs hu)
  · have hs0 := (sub (left_mem_Icc.mpr su.le)).1
    exact (su.not_ge ((hu.trans hn).trans hs0)).elim

-- Use both tests at the limiting split time in case of equality.

lemma near {F : ι → Bool → Met} {T t b : ℝ}
    (lim : ∀ j, Limit l (fun i => F i j) g (span T j))
    (r : RoomAt g t b) (ht : t + 3 * b ≤ T) {t' : ι → ℝ} (ht' : Tendsto t' l (𝓝 t)) :
    ∀ᶠ i in l, t' i + 3 * b < T → Guard (F i) T (t' i) b := by
  have h1 := ht'.add_const b
  have h2 := ht'.add_const (2 * b)
  have h3 := ht'.add_const (3 * b)
  have pos := r.pos
  obtain ⟨_, m, ms⟩ := lim false
  obtain ⟨_, p, ps⟩ := lim true
  have mslow := (r.slow.mono (Icc_subset_Icc le_rfl (min_le_left _ 0))).persists
    m.toBaseLimit (fun _ h => ms ⟨h.1.2.trans (min_le_right _ _), h.2⟩)
    ht' (h3.min tendsto_const_nhds)
  have pslow := (r.slow.mono (Icc_subset_Icc (le_max_left _ 0) le_rfl)).persists
    p.toBaseLimit
    (fun _ h => ps ⟨⟨(le_max_right _ _).trans h.1.1, h.1.2.trans ht⟩, h.2⟩)
    (ht'.max tendsto_const_nhds) h3
  have mspace : ∀ᶠ i in l, t' i + b ≤ 0 → Spacious (F i false) (t' i) (t' i + b) := by
    rcases le_or_gt (t + b) 0 with h | h
    · exact (r.first.persists (by linarith) m
        (fun _ k => ms ⟨k.1.2.trans h, k.2⟩) ht' h1).mono fun _ hi _ => hi
    · exact (h1.eventually (eventually_gt_nhds h)).mono fun _ hi hi' => (hi.not_ge hi').elim
  have pspace : ∀ᶠ i in l, 0 ≤ t' i + b →
      Spacious (F i true) (t' i + b) (t' i + 2 * b) := by
    rcases le_or_gt 0 (t + b) with h | h
    · exact (r.second.persists (by linarith) p
        ((tube_mono (Icc_subset_Icc h (by linarith))).trans ps)
        h1 h2).mono fun _ hi _ => hi
    · exact (h1.eventually (eventually_lt_nhds h)).mono fun _ hi hi' => (hi.not_ge hi').elim
  filter_upwards [mslow, pslow, mspace, pspace] with i msl psl msp psp hi
  refine ⟨pos, hi, ?_, ?_⟩
  · intro j s u hs su hu sub
    cases j
    · exact msl.mono (Icc_subset_Icc hs
        (le_min hu (sub (right_mem_Icc.mpr su.le))))
    · exact psl.mono (Icc_subset_Icc
        (max_le hs (sub (left_mem_Icc.mpr su.le)).1) hu)
  · have e₁ := lt_add_of_pos_right (t' i) pos
    have e₂ : t' i + b < t' i + 2 * b := by linarith
    have e₃ : t' i + 2 * b < t' i + 3 * b := by linarith
    rcases le_total (t' i + b) 0 with hn | hn
    · exact ⟨false, _, _, le_rfl, e₁, e₂.trans e₃, fun _ h => h.2.trans hn, msp hn⟩
    · exact ⟨true, _, _, e₁.le, e₂, e₃, Icc_subset_Icc hn (e₃.trans hi).le, psp hn⟩

lemma guard_all {F : ι → Bool → Met} {T D : ℝ}
    (lim : ∀ j, Limit l (fun i => F i j) g (span T j))
    (r : Room g D) (pos : 0 < T)
    (neg : ∀ᶠ i in l, Room (F i false) D) :
    ∀ᶠ i in l, ∀ t < T - 3 * D, ∃ b, Guard (F i) T t b := by
  have ev : ∀ᶠ i in l, ∀ t ∈ Icc (-3 * D) (T - 3 * D),
      t < T - 3 * D → ∃ b, Guard (F i) T t b := by
    apply eventually_forall_compact isCompact_Icc
    intro t ht
    obtain ⟨b, hb, rb⟩ := r t
    filter_upwards [near (fun j => (lim j).reindex tendsto_fst)
      rb (by linarith [ht.2]) tendsto_snd] with x h hx
    exact ⟨b, h (by linarith)⟩
  filter_upwards [neg, ev] with i n e t ht
  rcases le_total (-3 * D) t with h | h
  · exact e t ⟨h, ht.le⟩ ht
  obtain ⟨b, hb, r⟩ := n t
  exact ⟨b, guard_neg r (by linarith) pos⟩

lemma margin_prod {P : ι × V 4 → Prop} {p : V 4} (h : ∀ᶠ x in l ×ˢ 𝓝 p, P x) :
    ∀ᶠ q in 𝓝 p, ∀ᶠ x in l ×ˢ 𝓝 q, ∀ᶠ z in 𝓝 x.2, P (x.1, z) := by
  obtain ⟨A, a, B, b, e⟩ := eventually_prod_iff.mp h
  exact b.eventually_nhds.mono fun _ b =>
    (eventually_prod_iff.mpr ⟨_, a, _, b, e⟩ : ∀ᶠ x in l ×ˢ _, P x).eventually_snd

lemma Limit.of_local (tube : Tube g low high J)
    (lim : ∀ p ∈ Geometry.tube low high J, ∀ᶠ q in 𝓝 p, TendsCAt 2 l G g q)
    (sliced : ∀ p ∈ Geometry.tube low high J,
      ∀ᶠ x in l ×ˢ 𝓝 p, Sliced (G x.1 x.2)) :
    Limit l G g J := by
  let U := {q | TendsCAt 2 l G g q ∧ Regular g q ∧
    ∀ᶠ x in l ×ˢ 𝓝 q, Regular (G x.1) x.2}
  have sub : Geometry.tube low high J ⊆ interior U := by
    intro p hp
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [lim _ hp, (tube.reg p hp).eventually,
      margin_prod (sliced _ hp)] with q hq reg sq
    refine ⟨hq, reg, ?_⟩
    filter_upwards [sq, hq.eventually_contDiffAt le_rfl (by decide)]
      with x s cd using ⟨cd, s⟩
  have h : TendsCOn 2 l G g (interior U) := fun _ hx => (interior_subset hx).1
  have b : BaseLimit l G g (interior U) :=
    ⟨isOpen_interior, fun _ hx => (interior_subset hx).2.1,
      fun _ hx => (interior_subset hx).2.2, h.of_le (by decide)⟩
  exact ⟨_, (plus_of_tends b h).toWeak, sub⟩

end

/-!
## Track the negative pane, including arbitrarily deep clocks

In each window use `Merger.Report` comparison of physical metrics
in constant length units for that window. This induces convergence of
normalized metrics after a further constant scaling. Convert the room
test back by homogeneity. The reference test only has to be transported
over one period's worth of start times, well to the left of the fold.
-/

section

def normMetric (g : Met) : Met :=
  fun p => (Real.exp (2 * p 0))⁻¹ • g p

lemma normMetric_cd {g : Met} {p : V 4} (hc : ContDiffAt ℝ 3 g p) :
    ContDiffAt ℝ 3 (normMetric g) p :=
  (show ContDiffAt ℝ 3 (fun x : V 4 => (Real.exp (2 * x 0))⁻¹) p from
    ContDiffAt.inv (by fun_prop) (Real.exp_ne_zero _)).smul hc

lemma physical_normMetric (g : Met) : physical (normMetric g) = Lor.ofSlice g := by
  unfold physical normMetric
  simp only [smul_inv_smul₀ (Real.exp_ne_zero _)]

def minus [IField] [EField] (n : ℕ) : Met := normMetric (EField.phys n)

lemma normMetric_shift (g : Met) (a L : ℝ) (hL : 0 < L) :
    ∃ c > (0 : ℝ), shift a (normMetric g) =
      fun p => c • normMetric (Coord.window g a L) p := by
  refine ⟨L ^ 2 / Real.exp (2 * a), by positivity, ?_⟩
  funext p
  rw [shift, normMetric, normMetric, Coord.window, smul_smul, smul_smul,
    add_comm (tx a 0), Pi.add_apply, tx_zero, mul_add, Real.exp_add]
  congr 1
  field_simp

lemma tube_smul {c : ℝ} {g : Met} {J : Set ℝ}
    (h : Tube g low high J) (hc : 0 < c) :
    Tube (fun p => c • g p) low high J := by
  have rad {p} (r : RadialAt g p) : RadialAt (fun x => c • g x) p := by
    rwa [RadialAt, Cone.ofSlice_smul hc, Cone.scale_temporal _ hc]
  exact ⟨h.inner_nonneg, h.lt, fun p hp =>
    let t := h.reg p hp
    ⟨t.cd.const_smul _, t.sliced_near.mono fun _ hh => hh.smul hc⟩,
    fun a p hp e => rad (h.inflow a p hp e), fun p hp e => rad (h.outflow p hp e)⟩

lemma tube_cover {g : Met}
    (h : ∀ t : ℝ, Tube g low high {t}) :
    Setup g low high :=
  ⟨(h 0).inner_nonneg, (h 0).lt,
   fun p hp => (h (p 0)).reg _ ⟨rfl, hp.2⟩,
   fun a p hp => (h (p 0)).inflow a _ ⟨rfl, hp.2⟩,
   fun p hp => (h (p 0)).outflow _ ⟨rfl, hp.2⟩⟩

open SmoothBranching.Merger SmoothBranching.Attach SmoothBranching.BaseStation

variable [BaseStation] {s : Shaft} {B : Middle.Base}

lemma negative_limit_of {ι : Type} {l : Filter ι} {G : ι → Met}
    (hs : s.Valid BaseStation.e B)
    (h : ∀ p, TendsCAt 2 l G BaseStation.ge p)
    (ev : ∀ᶠ i in l, ∀ p, Sliced (G i p)) :
    Limit l (fun i => normMetric (G i)) s.e (Iic 0) := by
  refine Limit.of_local (hs.tube.mono (subset_univ _)) ?_ ?_
  · intro p hp
    filter_upwards [(hs.base hp).eventuallyEq_nhds] with q eq
    have c : ContDiffAt ℝ 2 (fun x : V 4 => (Real.exp (2 * x 0))⁻¹) q :=
      ContDiffAt.inv (by fun_prop) (Real.exp_ne_zero _)
    refine (c.tendsCAt.smul (h q)).congr (.of_forall fun _ => rfl) ?_
    filter_upwards [eq] with x ex
    simp only [ex, ge, expanding, stamp, Pi.zero_apply, neg_neg, add_zero,
      inv_smul_smul₀ (Real.exp_ne_zero _)]
  · exact fun _ _ => (tendsto_fst.eventually ev).mono fun _ h =>
      (h _).smul (inv_pos.mpr (Real.exp_pos _))

variable [Run] [IField] [EField] [ITracks] [ETracks]

lemma negative_limit (hs : s.Valid BaseStation.e B) :
    Limit atTop minus s.e (Iic 0) := by
  exact negative_limit_of hs (fun p => (ETracks.local p).of_le (by
    exact_mod_cast (show 2 ≤ order Run.r by unfold order; omega)))
    (ETracks.reg.mono fun _ h => h.2)

lemma cycles [BaseOK] [TubeAPI] (hs : s.Valid BaseStation.e B) :
    ∀ᶠ n in atTop, Setup (minus n) low high ∧ Room (minus n) s.D := by
  let W (i : ℕ × ℤ) := Coord.window (EField.phys i.1) (i.2 * P)
    (IField.unit i.1 (-(i.2 * P)))
  let l : Filter (ℕ × ℤ) := comap Prod.fst atTop
  have lim : Limit l (fun i => normMetric (W i)) s.e (Iic 0) := by
    refine negative_limit_of hs ?_ ?_
    · have f : Tendsto id l deep := comap_fst_le_deeper
      intro p
      exact ((ETracks.window p).reindex f).of_le (by
        exact_mod_cast (show 2 ≤ order Run.r by unfold order; omega))
    · have fst : Tendsto Prod.fst l atTop := tendsto_comap
      filter_upwards [fst.eventually ETracks.reg] with i hi p
      exact (hi.2 _).smul (inv_pos.mpr (pow_pos (IField.unit_pos _ _) _))

  let J := Icc (-3 * s.D - P) (-3 * s.D)
  have sub : J ⊆ Iic 0 := fun _ hx => hx.2.trans (by linarith [hs.delay])
  have ev := (lim.tube_ok hs.tube sub isCompact_Icc).and (lim.room_neg (P := P) hs.room)
  filter_upwards [eventually_comap.mp ev] with n hn

  suffices h : ∀ t : ℝ, Tube (minus n) low high {t} ∧
      ∃ b ≤ s.D, RoomAt (minus n) t b from
    ⟨tube_cover (fun t => (h t).1), fun t => (h t).2⟩
  intro t
  let u := t - (-3 * s.D - P)
  let k := cycle P u
  let a := k * P
  have tj : t + -a ∈ J := by
    have h : u ∈ Ico a (a + P) := mem_cycle BaseOK.P_pos u
    unfold u at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  obtain ⟨ok, rm⟩ := hn (n, k) rfl
  obtain ⟨c, hc, e⟩ := normMetric_shift (EField.phys n) a _
    (IField.unit_pos n (-a))
  change shift a (minus n) = (fun p => c • normMetric (W (n, k)) p) at e
  constructor
  · have ok' : Tube (shift a (minus n)) low high J := e.symm ▸ tube_smul ok hc
    have sub' : ∀ x ∈ ({t} : Set ℝ), x + -a ∈ J := by rintro _ rfl; exact tj
    have ok'' := ok'.shift sub'
    rwa [World.Signal.shift_shift, neg_add_cancel, World.Signal.shift_zero] at ok''
  · obtain ⟨b, hb, r⟩ := rm _ tj
    have r' : RoomAt (shift a (minus n)) (t + -a) b := e.symm ▸ r.smul hc
    refine ⟨b, hb, ?_⟩
    simpa [add_assoc] using shift_roomAt_iff.mp r'

end

/-!
## Positive-side placement into middle coordinates

On the positive side use a fixed shaft chart coming from the station.
The metric limits use the perturbation theorem for the geometry of
the middle slab (`Runs`). In addition to regularity we check
that slicing and time orientation persist.
-/

section
open SmoothBranching.Cone.Extensions

open SmoothBranching.Attach

def plus (s : Shaft) (gm : Met) : Met :=
  normMetric (Coord.pullback s.mid gm)

variable {B : Middle.Base} {gm : ℕ → Met} {k : ℕ} {s : Shaft} {ge : Met}

structure Fits (s : Shaft) (gm : Met) (q : V 4) : Prop where
  sliced : Sliced (plus s gm q)
  cd : ContDiffAt ℝ 3 (plus s gm) q
  mid : ContDiffAt ℝ 3 s.mid q
  det : (jacmat s.mid q).det ≠ 0
  cone : (Cone.ofSlice (gm (s.mid q))).pull (jacmat s.mid q) =
    (physical (plus s gm)).cone q
  mem : q ∈ s.mid.source

lemma compare (hs : s.Valid ge B) (hB : B.Ok 1 k)
    (run : Middle.Runs B 1 3 gm) (p) (hp : p ∈ s.slab) :
    (∀ᶠ q in 𝓝 p, TendsCAt 3 atTop (fun i => plus s (gm i)) s.e q) ∧
    (∀ᶠ x in atTop ×ˢ 𝓝 p, Fits s (gm x.1) x.2) := by
  obtain ⟨ε, _, e, _, tend, field⟩ := run
  obtain ⟨mem, tm, side⟩ := hs.chart hp
  have box : s.mid p ∈ B.box 1 B.mid :=
    ⟨Ico_subset_Icc_self tm, side.trans hB.last_mid⟩
  have slice : Sliced (B.gm (s.mid p)) :=
    (hB.vac ⟨box.1, side.trans hB.gap⟩).self_of_nhds.sliced
  have slab := Middle.Base.box_subset e box
  have cd := hs.cd hp
  have near := cd.continuousAt.eventually ((hB.slab_open _ ε).eventually_mem slab)
  have metric : ∀ᶠ q in 𝓝 p, TendsCAt 3 atTop (fun i => plus s (gm i)) s.e q := by
    filter_upwards [near, cd.eventually (by decide), (hs.physical hp).eventually_nhds]
      with q qs qc eq
    have c : ContDiffAt ℝ 3 (fun x : V 4 => (Real.exp (2 * x 0))⁻¹) q :=
      ContDiffAt.inv (by fun_prop) (Real.exp_ne_zero _)
    have pull := (tend _ qs).coord_pullback qc.tendsCAt
    refine (c.tendsCAt.smul pull).congr (.of_forall fun _ => rfl) ?_
    filter_upwards [eq] with z hz
    have m : Coord.pullback s.mid B.gm z = Real.exp (2 * z 0) • s.e z :=
      congrArg Cone.g hz
    rw [m, inv_smul_smul₀ (Real.exp_ne_zero _)]
  refine ⟨metric, ?_⟩

  let l := (atTop : Filter ℕ) ×ˢ 𝓝 p
  have snd : Tendsto Prod.snd l (𝓝 p) := tendsto_snd
  have sl : ∀ᶠ x in l, Sliced (gm x.1 (s.mid x.2)) := by
    filter_upwards [tendsto_fst.eventually field, snd.eventually near]
      with x h h' using (h _ h').1.sliced
  have g : Tendsto (fun x => gm x.1 (s.mid x.2)) l (𝓝 (B.gm (s.mid p))) :=
    ((tend _ slab).reindex tendsto_fst).tendsto_apply (cd.continuousAt.tendsto.comp snd)
  have jac : Tendsto (fun x => jacmat s.mid x.2) l (𝓝 (jacmat s.mid p)) :=
    (cd.jacmat (r := 0) (by decide)).continuousAt.tendsto.comp snd
  have cone := (g.cone_ofSlice slice (sl.mono fun _ h => h.isSymm)).cone_pull
    jac slice.good (hs.det hp)
  rw [(hs.physical hp).self_of_nhds] at cone
  have sl0 := (hs.tube.reg _ ⟨mem_univ _, hp.2⟩).sliced.smul (Real.exp_pos (2 * p 0))
  filter_upwards [metric.self_of_nhds.eventually_contDiffAt le_rfl (by decide),
    sl, cone.eventually_temporal tendsto_const_nhds sl0.temporal,
    jac.eventually_det_ne (hs.det hp),
    snd.eventually (cd.eventually (by decide)),
    snd.eventually (s.mid.open_source.eventually_mem mem)] with x cd' h t d c m
  have good := h.good.pull d
  refine ⟨?_, cd', c.of_le (by decide), d, ?_, m⟩
  · exact (good.sliced t).smul (inv_pos.mpr (Real.exp_pos _))
  · rw [plus, physical_normMetric]
    exact (good.slice_eq t).symm

lemma positive [TubeAPI] (hs : s.Valid ge B) (hB : B.Ok 1 k)
    (run : Middle.Runs B 1 3 gm) :
    Limit atTop (fun i => plus s (gm i)) s.e (Icc 0 s.T) ∧
    ∀ᶠ i in atTop,
      Placement (Lor.ofSlice (gm i)) univ (plus s (gm i)) s.mid (Icc 0 s.T) := by
  have cp := compare hs hB run
  have lim : Limit atTop (fun i => plus s (gm i)) s.e (Icc 0 s.T) :=
    Limit.of_local (hs.tube.mono (subset_univ _))
      (fun p hp => (cp p hp).1.mono fun _ h => h.of_le (by decide))
      (fun p hp => (cp p hp).2.mono fun _ h => h.sliced)
  have fit : ∀ᶠ i in atTop, ∀ p ∈ s.slab, ∀ᶠ q in 𝓝 p, Fits s (gm i) q :=
    eventually_forall_compact (isCompact_tube isCompact_Icc) (fun p hp =>
      (cp p hp).2.eventually_snd)
  refine ⟨lim, ?_⟩
  filter_upwards [fit, lim.tube_ok hs.tube Subset.rfl isCompact_Icc] with i fit ok
  let U := interior {q | Fits s (gm i) q}
  have sub : s.slab ⊆ U := fun p hp => mem_interior_iff_mem_nhds.mpr (fit p hp)
  have f {q} (hq : q ∈ U) : Fits s (gm i) q := interior_subset hq
  have src : U ⊆ s.mid.source := fun _ h => (f h).mem
  refine ⟨fun _ hp => (f (sub hp)).cd, ok, U, sub, src, ?_⟩
  exact ⟨⟨isOpen_interior, mapsTo_univ ..,
    cdOn_flat_iff.mpr (fun _ h => (f h).mid.contDiffWithinAt),
    fun _ h => (f h).cone, fun _ h => (f h).det⟩, s.mid.injOn.mono src⟩

end

/-!
## Eventual pane tests in a run

From the fixed shaft, actual negative and positive chamber metrics
before placement into the workspace. Use the preceding tests to get
guarded geometry.
-/

section
open SmoothBranching.Merger SmoothBranching.Attach
open SmoothBranching.Middle hiding Met
open scoped SmoothBranching.Assembly.Target SmoothBranching.Assembly.Merger

def panes (s : Shaft) (ge gm : Met) : Bool → Met
  | false => normMetric ge
  | true => plus s gm

structure Tested (s : Shaft) (ge gm : Met) : Prop where
  setup : Setup (normMetric ge) low high
  place : Placement (Lor.ofSlice gm) univ (plus s gm) s.mid (Icc 0 s.T)
  guard : ∀ t < s.T - 3 * s.D, ∃ b, Guard (panes s ge gm) s.T t b

lemma tested [Run] [BaseStation] [Deck] [IField] [EField] [Mids]
    [BaseOK] [DeckOK] [ITracks] [ETracks] [MidsOK] [TubeAPI]
    {s : Shaft} (hs : s.Valid BaseStation.e Deck.ref) :
    ∀ᶠ n in atTop, Tested s (EField.phys n) (Mids.gm n) := by
  have pos : 0 < s.T := by linarith [hs.head, hs.delay]
  let F (n) := panes s (EField.phys n) (Mids.gm n)
  obtain ⟨lim, place⟩ := positive hs DeckOK.geom (MidsOK.runs.of_le (by omega))
  have both i : Limit atTop (fun n => F n i) s.e (span s.T i) := by
    cases i
    · exact negative_limit hs
    · exact lim
  have cy := cycles hs
  have guard := guard_all both hs.room pos (cy.mono fun _ h => h.2)
  filter_upwards [cy, place, guard] with n cy place guard using ⟨cy.1, place, guard⟩
end

/-!
## Placement of the split tube

Work at a vista (one workspace and probe). For the bottom side
use the E chart; clear rear gives the matching on a margin. For the
upper side follow by the middle placement of the canopy. The label
match at through-feet is exactly what we need along the seam.
-/

section

open SmoothBranching.Glue SmoothBranching.Attach SmoothBranching.World SmoothBranching.World.Panel

variable (v : Crease.Vista)

def rail : Rail v.w.N where
  T := v.shaft.T
  g := panes v.shaft v.ge v.C.m
  f
    | false => v.w.ec.symm
    | true => v.shaft.mid.trans v.r.mid
  cut := v.w.fold

lemma trim {p : V 4} (hp : p ∈ tube low high (Iic 0)) : p ∈ Trim.full.phys := by
  have hr := hp.2.2.trans_lt (by norm_num [high, stop] : high < stop)
  rw [Trim.full_phys]
  exact ⟨⟨hp.1, (le_trans (by norm_num [rim, low]) hp.2.1), hr.le⟩, hr⟩

lemma negative (test : Tested v.shaft v.ge v.C.m)
    (fine : ∀ p ∈ eCoords, IsFineE v.ge p) :
    Placement v.w.g v.w.P (normMetric v.ge) v.w.ec.symm (Iic 0) := by
  have ann := Trim.full.phys_subset.trans Trim.full.ann_subset
  have box : IsBox v.w.E Trim.full.ann v.w.ec := v.ok.ready.ebox
  refine ⟨?_, test.setup.mono (subset_univ _), ?_⟩
  · exact fun _ hp =>
      normMetric_cd ((fine _ (ann (trim hp))).self_of_nhds.of_le (by decide))
  rw [physical_normMetric]
  let eq (p) := (v.w.g.inChart v.w.ec).cone p = (Lor.ofSlice v.ge).cone p
  let O := {p ∈ v.w.ec.target | v.w.ec.symm p ∈ v.w.P ∧ eq p}
  have sub : tube low high (Iic 0) ⊆ interior O := by
    intro p hp
    have ha := Trim.full.phys_subset (trim hp)
    have ht := box.target ha
    have hP := (v.ok.ec_P ha).mpr (trim hp)
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [v.w.ec.open_target.eventually_mem ht,
      (v.w.ec.symm.continuousAt ht).eventually (v.ok.ready.regular.isOpen.eventually_mem hP),
      v.ok.base.match_e_germ _ ⟨ha, fine _ (ann (trim hp))⟩] with _ a b c using ⟨a, b, c⟩
  have src : interior O ⊆ v.w.ec.target := fun _ h => (interior_subset h).1
  have iso := v.w.g.isoEmb_chart_symm (k := 2) (box.chart.of_le (by decide))
  have m : MapsTo v.w.ec.symm (interior O) v.w.P := fun _ h => (interior_subset h).2.1
  exact ⟨_, sub, src, (iso.mono isOpen_interior src m).congr_cone
    (fun _ h => (interior_subset h).2.2.symm) (fun _ _ => rfl)⟩

variable {p : V 4}

lemma sign_neg (hp : p ∈ tube low high (Iic 0)) :
    SameSign (v.w.fold (v.w.ec.symm p)) (p 0) := by
  have box := v.ok.ready.ebox
  have ann := Trim.full.phys_subset (trim hp)
  have mem := box.mapsTo_symm ann
  have e : v.w.fold (v.w.ec.symm p) = 0 ↔ p 0 = 0 := by
    rw [v.ok.ready.fold_e mem, Workspace.t, box.right_inv ann]
  have hf := v.ok.ready.fold_of_E mem
  have ht : p 0 ≤ 0 := hp.1
  intro i
  cases i
  · exact iff_of_true hf ht
  · exact ⟨fun h => (e.mp (le_antisymm hf h)).ge, fun h => (e.mpr (le_antisymm ht h)).ge⟩

lemma upper [Lor.PathTheory] (hp : p ∈ v.C.mid.P) (ht : p 0 ∈ Ioo 0 1) :
    0 < v.w.fold (v.r.mid p) := by
  have hm : p ∈ v.C.mid.W := v.C.mid_DW hp
  have tm : {q : V 4 | q 0 ∈ Icc 0 1} ∈ 𝓝 p :=
    (continuous_apply 0).continuousAt (Icc_mem_nhds ht.1 ht.2)
  have hn : v.w.Upper ∈ 𝓝 (v.r.mid p) := by
    rw [← v.r.mid.map_nhds_eq (v.ok.placed.mid.source hm)]
    change ∀ᶠ q in 𝓝 p, v.r.mid q ∈ v.w.Upper
    have cont := (v.ok.canopy.cont p hp.1).continuousAt tm
    filter_upwards [tm, cont.eventually (gt_mem_nhds hp.2)] with q hq hq'
    exact v.ok.mid_upper ⟨hq, hq'.le⟩
  obtain ⟨x, hx, a⟩ := (v.ok.ready.good.before_frequently_ne.and_eventually
    (Lor.before_causal (Lor.before_le hn))).exists
  exact lt_of_not_ge fun h => hx (v.ok.ready.fold_cut.eq
    (a.mono (fun _ h => h.1)) a.left_mem.2 h)

variable {gref : Met} (hs : v.shaft.Valid gref v.B)
include hs

lemma into (hp : p ∈ v.shaft.slab) : v.shaft.mid p ∈ v.C.mid.P :=
  let t := (hs.chart hp).2
  ⟨Ico_subset_Icc_self t.1, t.2⟩

variable (test : Tested v.shaft v.ge v.C.m)
include test

lemma onward :
    Placement v.w.g v.w.P (plus v.shaft v.C.m) (v.shaft.mid.trans v.r.mid) (Icc 0 v.shaft.T) := by
  obtain ⟨U, us, src, iso⟩ := test.place.margin
  let V := v.r.mid.source
  have i : (Lor.ofSlice v.C.m).IsoEmb v.w.g 2 V v.r.mid.target v.r.mid := by
    have h := v.ok.placed.mid.phys
    rw [v.C.midTab_g] at h
    exact h.of_le (by exact_mod_cast le_trans (by decide : 2 ≤ 40) v.ok.high)
  let O := interior {p ∈ U | v.shaft.mid p ∈ V ∧ v.r.mid (v.shaft.mid p) ∈ v.w.P}
  have sub : v.shaft.slab ⊆ O := by
    intro p hp
    have m := into v hs hp
    have core := v.C.mid_DW m
    have src' := v.ok.placed.mid.source core
    have P := (v.ok.mid_P core).mpr m
    have n := v.shaft.mid.continuousAt (src (us hp))
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [iso.isOpen.eventually_mem (us hp),
      n.eventually (i.isOpen.eventually_mem src'),
      n.eventually ((v.r.mid.continuousAt src').eventually
        (v.ok.ready.regular.isOpen.eventually_mem P))] with _ a b c using ⟨a, b, c⟩
  have j : O ⊆ U := fun _ h => (interior_subset h).1
  have mv : MapsTo v.shaft.mid O V := fun _ h => (interior_subset h).2.1
  refine ⟨test.place.cd, test.place.tube_ok, O, sub, fun _ h => ⟨src (j h), mv h⟩, ?_⟩
  exact (i.comp (iso.mono isOpen_interior j mv)).maps
    (fun _ h => (interior_subset h).2.2)

variable (fine : ∀ p ∈ eCoords, IsFineE v.ge p)
include fine

lemma row [Lor.PathTheory] : (rail v).Ok v.w.g v.w.P := by
  have seam (p) (hp : p ∈ narrow) (ht : p 0 = 0) :
      v.w.ec.symm p = v.r.mid (v.shaft.mid p) := by
    have e : tx 0 (sp p) = p := by rw [← ht, tx_sp]
    rw [← e, (hs.pier hp).self_of_nhds]
    have ann := (trim (p := p) ⟨ht.le, hp⟩).1
    exact v.foot (by rwa [e]) (Crease.Survey.high_of_radius hp.1)
  refine ⟨?_, ?_, ?_, ?_, seam⟩
  · change 0 < v.shaft.T
    linarith [hs.head, hs.delay]
  · intro i
    cases i
    · exact negative v test fine
    · exact onward v hs test
  · have cross := v.ok.ready.fold_cut.mono (v.ok.ready.PD.trans v.ok.ready.DW)
    refine ⟨cross.continuousOn, fun _ _ h => cross.eq ?_⟩
    rwa [← v.ok.ready.same.causal_rel]
  · intro i p hp
    cases i
    · exact sign_neg v hp
    change p ∈ v.shaft.slab at hp
    change SameSign (v.w.fold (v.r.mid (v.shaft.mid p))) _
    rcases hp.1.1.eq_or_lt with t | t
    · rw [← seam p hp.2 t.symm]
      exact sign_neg v ⟨t.ge, hp.2⟩
    have tm := (hs.chart hp).2.1
    have nz := mt (hs.floor hp).self_of_nhds.2.mp t.ne'
    have hf := upper v (into v hs hp) ⟨lt_of_le_of_ne tm.1 (Ne.symm nz), tm.2⟩
    intro i
    cases i
    · exact iff_of_false hf.not_ge t.not_ge
    · exact iff_of_true hf.le t.le

def inset : Set v.w.N :=
  v.w.ec.symm '' {p ∈ eCoords | rad (sp p) ∈ Ioo 0.135 0.183} ∪
    v.r.mid '' v.shaft.shafted

lemma clock [Lor.PathTheory] [Lor.NormalAPI] [Lor.GeoAPI] [CurvatureAPI] [Lor.PushAPI]
    [Lor.LimitAPI] [TubeAPI] [ConnectAPI] [ParallelAPI] [VariationAPI]
    {K} (trap : v.w.g.OuterTrapSet v.w.P K) (sub : K ⊆ inset v) : False := by
  refine (row v hs test fine).no_source ?_ ?_ trap ?_
  · exact v.ok.ready.vacuum.toRicciFlat.of_le (by
      exact_mod_cast le_trans (by decide : 8 ≤ 40) v.ok.high)
  · have F : v.w.Frame := v.ok.ready.toFrame
    rw [F.same.stronglyCausal]
    exact F.strong.mono (F.PD.trans F.DW)
  · intro x hx
    rcases sub hx with ⟨_, ⟨hp, b⟩, rfl⟩ | ⟨_, ⟨_, ⟨t, b⟩, rfl⟩, rfl⟩
    · exact ⟨false, _, rfl, hp.1, b, test.guard _ (hp.1.trans_lt (sub_pos.mpr hs.head))⟩
    · exact ⟨true, _, rfl, t.1, b, test.guard _ t.2⟩

end

end

/-!
## Reduction by communication

A trapped set in the retained region can't send even to **auxiliary**
infinity (uses transmission through the tip). The probes show that
every retained point can indeed send such a signal unless already in
the shaft inset. Then use the clock argument above.
-/

section
open Filter Set SmoothBranching.World SmoothBranching.Glue SmoothBranching.Attach SmoothBranching.Middle SmoothBranching.Crease SmoothBranching.Lor

section
variable {v : Vista}

/-- Context for one successful finite probe in one workspace. -/
structure View (v : Vista) : Prop where
  negative : v.s < 0
  painted : v.w.ec.symm (tx v.s v.y) ∈ v.w.paint
  sky : ∃ q ∈ v.w.D \ v.w.P, q ∈ v.w.paint
  mg : v.w.g.MG (v.w.preC ∩ v.w.P) v.w.σ
  flash : Signal.Flash v.ge (Iic 0) v.D 0.137 0.183

/-- Can signal to the auxiliary face. -/
def Sends (w : Workspace) (x : w.N) : Prop :=
  ∃ y ∈ w.D \ w.P, w.h.Causal w.W x y

lemma Sends.before {w : Workspace} {x y} (h : Sends w y) (c : w.h.Causal w.W x y) : Sends w x :=
  let ⟨_, hy, d⟩ := h
  ⟨_, hy, c.trans d⟩

variable [PathTheory] [LimitAPI] (h : View v)

include h in
lemma won {x} (win : v.Wins x) : Sends v.w x := by
  rcases win with ⟨_, hy, -, a⟩ | all
  · exact ⟨_, hy, a.causal v.good.good_W⟩
  obtain ⟨q, hq, hpaint⟩ := h.sky
  obtain ⟨z, hz, t, -, -, d⟩ := v.geom.ancestor_D v.good hq hpaint h.negative
  exact ⟨_, hq, (all q hq ⟨z, hz, t, d.mono v.good.DW⟩).causal v.good.good_W⟩

include h in
omit [LimitAPI] in
lemma lit {x} (a : v.Lit x) : x ∈ v.w.paint :=
  v.w.paint_future h.painted (a.causal v.good.good_W)

variable [Far.FrameAPI]

omit [LimitAPI] in
lemma far {p : V 4} (hp : p ∈ v.C.far.D) : Sends v.w (v.r.far p) := by
  obtain ⟨t, x, rfl⟩ : ∃ t x, p = tx t x := ⟨_, _, (tx_sp p).symm⟩
  have hx : x ≠ 0 := sp_tx t x ▸ hp.1
  have hl : L x < v.C.last := by simpa only [t_eq_L, sp_tx] using hp.2.2
  have face : tx 0 x ∈ Far.face v.C.last := ⟨by simpa, rfl, by simpa [t_eq_L]⟩
  have a := v.ok.canopy.axial' hx hl.le ⟨le_rfl, hp.2.1.1⟩ hp.2.1.2
  exact ⟨_, v.ok.completed.face.subset ⟨_, face, rfl⟩,
    v.ok.placed.far.iso.map_causal' v.ok.placed.far.source v.far_mem a⟩

omit [LimitAPI] in
lemma gate {p : V 4} (hp : p ∈ v.C.mid.D) (h1 : p 0 = 1) : Sends v.w (v.r.mid p) := by
  have out : p ∈ v.C.mid.exit := ⟨h1, hp.2.le⟩
  rw [v.ok.placed.match_eq out]
  exact far ((v.ok.canopy.regions _ out).mp hp)

variable [LowerAPI]
include h

lemma mid {p : V 4} (hp : p ∈ v.C.mid.W) (hd : p ∈ v.C.mid.D)
    (pre : v.r.mid p ∈ v.w.preC) :
    Sends v.w (v.r.mid p) ∨ p ∈ v.shaft.shafted := by
  rcases hp.1.2.eq_or_lt with top | lt
  · exact .inl (gate hd top)
  rcases v.probe.center hp lt with ⟨x, a, b⟩ | narrow | ⟨u, hu, a⟩ | all
  · exact (pre.2 (lit h (v.light a b))).elim
  · exact .inr narrow
  · have hu' : tx 1 u ∈ v.C.mid.D := by
      refine ⟨a.right_mem.1, ?_⟩
      change v.B.A (sp (tx 1 u)) < _
      rwa [sp_tx]
    exact .inl ((gate hu' rfl).before ((v.sing_mid a).causal v.good.good_W))
  · exact .inl (won h (v.win_all fun _ hu => v.sing_mid (all _ hu)))

lemma cylinder {x} (xe : x ∈ v.w.E) :
    (rad (sp (v.w.ec x)) ≤ 0.135 → Sends v.w x) ∧
      (0.183 ≤ rad (sp (v.w.ec x)) → x ∈ v.w.paint) := by
  rcases le_or_gt (-v.D) (v.w.t x) with late | deep
  · have p := v.ebox.mapsTo xe
    constructor
    · intro low
      exact won h (v.ebox.left_inv xe ▸ v.low_point p late low)
    · intro high
      have a := v.sing_E (v.probe.high p late high)
      exact lit h (v.ebox.left_inv xe ▸ a)
  obtain ⟨_, hy, hp⟩ := h.sky
  have push := v.geom.past_D.pushUp v.good.DW v.good.good_W v.push
  obtain ⟨low, high⟩ := History.send_E v.geom v.good push v.delay v.ok.base.match_e h.flash
    xe (lt_neg_iff_add_neg.mp deep) hy hp
  refine ⟨fun small => ⟨_, hy, ?_⟩, high⟩
  exact ((low (small.trans (by norm_num))).mono v.good.DW).causal v.good.good_W

lemma past {x} (hx : x ∈ v.w.preC ∩ v.w.P) (hp : x ∈ v.w.Past) : Sends v.w x := by
  have sub : v.w.preC ∩ v.w.P ⊆ v.w.W := fun _ hx => hx.1.1
  rcases h.mg.cauchy.past_or_future h.mg.toGoodOn h.mg.isOpen hx with
    ⟨_, ⟨z, rfl⟩, a⟩ | ⟨_, ⟨z, rfl⟩, a⟩ <;>
    rw [v.good.same.causal_rel] at a
  · exact (won h (v.vision z)).before (a.mono sub)
  · have hz : v.w.σ z ∈ range v.w.σ := ⟨z, rfl⟩
    rw [v.good.range_σ] at hz
    rw [← v.good.start_cut.eq (a.mono sub) hz.2.ge hp.2]
    exact won h (v.vision z)

lemma narrow {x} (hx : x ∈ v.w.preC ∩ v.w.P) (hn : ¬ Sends v.w x) :
    x ∈ inset v := by
  rcases v.good.cover hx.1.1 with a | i | e | upper
  · exact (hn (past h hx a)).elim
  · obtain ⟨z, ⟨zi, ze⟩, a⟩ := History.reaches_rim v.good v.delay
      v.ok.base.match_i.boxMatch v.release i
    have low := (v.good.rim_E ze).mp zi
    have send := (cylinder h ze).1 (low.le.trans (by norm_num [rim]))
    exact (hn (send.before (a.mono v.good.i_W))).elim
  · obtain ⟨low, high⟩ := cylinder h e
    exact .inl ⟨_, ⟨v.ebox.mapsTo e, lt_of_not_ge (hn ∘ low), lt_of_not_ge (hx.1.2 ∘ high)⟩,
      v.ebox.left_inv e⟩
  · have d := v.good.PD hx.2
    rw [v.ok.upper_eq] at upper
    rcases upper with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · exact (hn (won h (v.win_bump hp))).elim
    · exact .inr ⟨_, (mid h hp ((v.ok.mid_D hp).mp d) hx.1).resolve_left hn, rfl⟩
    · exact (hn (far ((v.ok.far_D hp).mp d))).elim

end

open SmoothBranching.Merger SmoothBranching.World.Panel
open scoped SmoothBranching.Assembly.Target SmoothBranching.Assembly.Merger
attribute [local instance] rear fixedLabels fixedTrims makeWorlds makeSkies

public theorem provider [BaseStation] [Run] [BaseOK] [Stride] [IField] [ITracks] [EField]
    [ETracks] [Bus] [Network] [ECore] [Orbital] [RestMass] [Deck] [DeckOK] [DeckStatic]
    [DeckTests] [Mids] [MidsOK] [Fars] [Layouts] [LayoutsOK] [EmitterStart] [CoreTests]
    [ReferenceAPI] [SmoothBranching.Geometry.TubeAPI] [PathTheory] [PushAPI] [LowerAPI] [Far.FrameAPI]
    [LimitAPI] [Signal.FlashAPI] [History.API] [Sky.API]
    [PrincipalRun] [ClearRear] [GeoAPI] [NormalAPI] [CurvatureAPI]
    [ConnectAPI] [ParallelAPI] [VariationAPI] :
    Win := by
  obtain ⟨s, hs, k, hk, m, U, hu, tests⟩ := Through.actual (Orbital.mem 0)
    (DeckOK.geom.of_le (by omega) (by decide)) DeckStatic.tail stationLabels Chambers.period_pos
  have guides := CoreTests.chain eCoords (fun _ ht _ hx => tx_mem_eCoords.mpr ⟨ht, hx⟩) _ hu
  constructor
  filter_upwards [LayoutsOK.ok, tests, guides, Network.moves, History.local_flash, PrincipalRun.film,
    tested hs, ClearRear.fine, History.API.trap] with n ok probes guide moves flash f test fine dark
  obtain ⟨z, hz⟩ := guide
  let v : Vista :=
    ⟨⟨Deck.ref, Layouts.L n, _, _, _, canopy n, _, ok, f.wall⟩, pinTime Chambers.period k,
      m, _, z k, s, by rw [pinTime, ← neg_mul]; exact probes _ (hz k).1,
      moves.1, Chambers.period_pos⟩
  have see : View v := {
    negative := neg_neg_of_pos (mul_pos (by exact_mod_cast hk) Chambers.period_pos)
    painted := chain_paint f.wall f.complete.ready.toGood f.box Chambers.period_pos z
      (fun i => (hz i).2) k
    sky := by
      obtain ⟨q, hq, -, last⟩ := f.paint.exists_last
      refine ⟨_, hq, ?_⟩
      by_contra h
      exact last ⟨v.good.DW hq.1, h⟩
    mg := f.complete.mg
    flash := flash
  }
  rintro _ ⟨K, trap⟩
  have aux : v.w.g.OuterTrapSet v.w.P K := { trap with subset := trap.subset.trans inter_subset_right }
  refine clock v hs test fine aux fun x hx => narrow see (trap.subset hx) ?_
  rintro ⟨_, hy, c⟩
  exact dark f.complete.ready f.box f.wall f.hot f.param f.paint f.sky _ aux _ hx _ hy
    (v.geom.past_D.causal c hy.1)

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Joint] attribute [instance] BlackHoleFormation.Joint.NoTrap.provider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.NoTrap
