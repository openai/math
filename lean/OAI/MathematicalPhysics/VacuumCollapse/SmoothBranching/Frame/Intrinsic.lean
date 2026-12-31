module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.SpinMapped
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Boost
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBicharFlight

/-!
# Intrinsic red readings

Proof of `IntrinsicAPI`.

* Locality of the reading on germs; locality on metric jets by comparing
  label jets through the finite ray passages.
* Gauge covariance of exact coordinates as in Hb2. In label coordinates
  a periodic gauge induces an intertwiner of dilations. Use nonresonance
  and contraction to see its action on the exact coordinate sheet.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Intrinsic

set_option autoImplicit false

@[expose] public section

noncomputable section
section
open SmoothBranching.Extensions Zoom.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith

open _root_.Set _root_.Filter Bichar
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open Zoom Boost

variable {ι : Type} {a m k : ℕ} {P : ℝ} {g h : Met} {e f : Phase} {r : Rates} {t : ℝ}
variable {s : ℝ → Slot a}

/-! ## Locality -/

theorem safe {seed : Phase} {U : Set (V 4)}
    (hs : Safe P g seed e U) (he : ∀ z ∈ U, g =ᶠ[𝓝 z] h) : Safe P h seed e U := by
  intro f hf
  obtain ⟨t, u⟩ := hs f hf
  obtain ⟨v, eq⟩ := t.congr (fun z hz => (he z hz).symm)
  exact ⟨v, fun p => u ⟨t.lives, (congrArg normed eq.symm).trans p.fixed⟩⟩

def Agree (g h : Met) (z : V 4) := g =ᶠ[𝓝 z] h

theorem label_congr {l : Phase} (hl : Label g r s t e l)
    (he : ∀ u ≤ t, Agree g h (tx u (ray g t e u).1)) :
    Label h r s t e l := by
  have q (u) (hu : u ≤ t) : Through g {z | Agree g h z} t e u := by
    refine ⟨hl.lives _ hu, ?_⟩
    rw [uIcc_of_ge hu]
    exact fun _ h => he _ h.2
  have p u hu := (q u hu).congr (fun _ h => EventuallyEq.symm h)
  exact ⟨hl.pos, fun u hu => (p u hu).1.lives,
    hl.tendsto.congr' ((eventually_le_atBot t).mono fun u hu => congrArg _ (p u hu).2.symm)⟩

lemma period {f : V 4 → Mat 4 4} (hf : Function.Periodic f (tx P 0)) (n : ℤ) :
    Function.Periodic f (tx (n • P) 0) := by
  have e : tx (n • P) (0 : V 3) = n • (tx P 0) := by
    rw [zsmul_eq_mul P n]
    simpa only [smul_zero, Int.cast_smul_eq_zsmul] using tx_smul P (0 : V 3) (n : ℝ)
  exact e.symm ▸ hf.zsmul n

lemma wrap (hp : 0 < P) (t : ℝ) : ∃ n : ℤ, t + n • P ∈ Icc 0 P := by
  obtain ⟨n, hn⟩ := (existsUnique_add_zsmul_mem_Ico hp t 0).exists
  simp only [zero_add] at hn
  exact ⟨n, Ico_subset_Icc_self hn⟩

lemma agree_translate {z v : V 4} (he : Agree g h (z + v))
    (pg : Function.Periodic g v) (ph : Function.Periodic h v) : Agree g h z :=
  ((tendsto_id.add_const v).eventually he).mono fun y hy =>
    (pg y).symm.trans (hy.trans (ph y))

variable [ReadingAPI]

lemma point_echo (hr : Red a P g e r) (t : ℝ) (n : ℤ) :
    point g e (t + n • P) = point g e t + tx (n • P) 0 := by
  have p : Function.Periodic (fun u => (ray g 0 e u).1) P :=
    fun u => (congrArg Prod.fst (hr.facts.echo u)).trans rfl
  rw [point, point, ← tx_add, add_zero]
  exact congrArg _ (p.zsmul n t)

lemma reg (hr : Red a P g e r) (t : ℝ) : Regular g (point g e t) :=
  (hr.facts.lives t).finish.1

theorem agree_germ (hr : Red a P g e r) (hg : m ≤ 2 ∨ RayReg P g e m)
    (hp : Function.Periodic h (tx P 0))
    (he : ∀ t ∈ Icc 0 P, Agree g h (point g e t)) : EchoAgree m P g e h := by
  refine ⟨hp, fun t ht => EqJet.of_eventuallyEq ?_ (he t ht),
    fun t ht => (reg hr t).congr (EventuallyEq.symm (he t ht))⟩
  rcases hg with hg|hg
  · exact (reg hr t).cd.of_le (by exact_mod_cast hg)
  · exact hg t ht

structure Match (a m : ℕ) (P : ℝ) (g : Met) (e : Phase) (r : Rates) (h : Met) : Prop where
  red : Red a P g e r
  agree : EchoAgree m P g e h
  two : 2 ≤ m

namespace Match
variable (j : Match a m P g e r h)
include j

omit [ReadingAPI] in
lemma periodic : Function.Periodic h (tx P 0) := j.agree.periodic

lemma jet (t : ℝ) : EqJet m g h (point g e t) := by
  obtain ⟨n, hn⟩ := wrap j.red.pos t
  have q := j.agree.eqJet _ hn
  rw [point_echo j.red] at q
  exact (q.comp_of_eq ((EqJet.id (x := point g e t)).add (EqJet.const _)) rfl).congr
    (.of_forall fun y => (period j.red.periodic n y).symm)
    (.of_forall fun y => (period j.periodic n y).symm)

lemma regular (t : ℝ) : Regular h (point g e t) := by
  obtain ⟨n, hn⟩ := wrap j.red.pos t
  have q := j.agree.regular _ hn
  rw [point_echo j.red] at q
  exact q.translate.congr (.of_forall fun y => (period j.periodic n y).symm)

lemma passage (t : ℝ) :
    Lives h 0 e t ∧ EqJet 1 (inputs (ray g)) (inputs (ray h)) (0, e, t) :=
  (j.red.facts.lives t).eqJet (fun u _ => j.regular u) (fun u _ => (j.jet u).of_le j.two)

lemma ray_eq : ray h 0 e = ray g 0 e :=
  funext fun t => (j.passage t).2.value.symm

lemma point_eq : point h e = point g e := by unfold point; rw [j.ray_eq]

lemma d_eq (t : ℝ) : phaseD (pRay h) 0 e t = phaseD (pRay g) 0 e t := by
  have q := (j.passage t).2.comp_of_eq
    ((EqJet.const 0).prodMk ((EqJet.id (x := e)).prodMk (EqJet.const t))) rfl
  exact ((q.post (cd_normed (j.red.facts.lives t).finish.2)).fderiv_eq le_rfl).symm

lemma transfer_slow {J : Fin 2 → Phase} (hs : Slow P g e r J) : Slow P h e r J :=
  ⟨fun i => j.d_eq P ▸ hs.eigen i, fun t ht => j.d_eq t ▸ hs.positive t ht⟩

lemma turn_eq : turn h e = turn g e := by
  have aux {f : Met} {z : V 4} (r : Regular f z) (q : V 2) :=
    turnVel_jet (q := q) (r.cd.differentiableAt (by decide)) (Spin.patch r.sliced one_ne_zero)
  have he t : turnVel h (point g e t) = turnVel g (point g e t) := by
    funext q
    rw [aux (j.regular t), aux (reg j.red t),
      (j.jet t).fderiv_eq (Nat.one_le_of_lt j.two), (j.jet t).value]
  funext t
  simp only [turn, j.ray_eq, j.point_eq, he]

lemma target : Red a P h e r where
  lives := (j.passage P).1
  fixed := by rw [pRay, j.ray_eq]; exact j.red.fixed
  pos := j.red.pos
  periodic := j.periodic
  valid := j.red.valid
  mult := by rw [Bichar.mult, j.ray_eq]; exact j.red.mult
  outward t _ := by rw [j.ray_eq]; exact j.red.facts.outward t
  slow := ⟨_, j.transfer_slow j.red.facts.slow_ok⟩
  spin := by rw [j.turn_eq]; exact j.red.spin

lemma slow_eq : slow P h e r = slow P g e r :=
  (j.target.facts.slow_unique (j.transfer_slow j.red.facts.slow_ok) j.red.facts.slow_diag).symm

omit [ReadingAPI] j in
lemma field_eq [InstantAPI] {s : Slot a} (ha : 2 ≤ a) (hs : s.OK)
    (bg : Regular g (s.pt t)) (bh : Regular h (s.pt t)) (q : EqJet a g h (s.pt t)) :
    Frame.field g r t s = Frame.field h r t s := by
  rw [← factory_tape ha hs bg.sliced q.left, ← factory_tape ha hs bh.sliced q.right]
  suffices tape a g (s.pt t) = tape a h (s.pt t) by rw [this]
  apply Prod.ext
  · funext i
    have cd : ContDiffAt ℝ a (fun x => s.pt t + tx 0 x) 0 :=
      contDiffAt_const.add (contDiffAt_const.tx contDiffAt_id)
    exact (q.comp_of_eq (.refl cd) (by simp)).coeff_eq (Taylor.mem_through.mp i.2)
  · change pd 0 g _ = pd 0 h _
    rw [pd, pd, q.fderiv_eq (Nat.one_le_of_lt ha)]

lemma left_reg : RayReg P g e m := fun t _ => (j.jet t).left

variable [InstantAPI]

lemma align (hm : a + 2 ≤ m) (hs : Aligned P g r s) (se : seam s = e) :
    Aligned P h r s := by
  have pt t := (hs.facts.pt t).trans (congrArg (fun e => point g e t) se)
  refine ⟨hs.pos, j.periodic, hs.valid, hs.periodic, fun t => ⟨(hs.good t).ok,
    pt t ▸ j.regular t, pt t ▸ ((j.jet t).of_le hm).right⟩, fun t => ?_⟩
  rw [← field_eq ((by decide : 2 ≤ 100).trans hs.valid.large) (hs.good t).ok (hs.good t).reg
    (pt t ▸ j.regular t) (pt t ▸ (j.jet t).of_le (by omega))]
  exact hs.hasDerivAt t

lemma slots (hm : a + 2 ≤ m) {d : Rates} (hd : d.normsOK) :
    readSlots a P h e d = readSlots a P g e d := by
  obtain ⟨hs, se, no⟩ := j.red.facts.slots (j.left_reg.mono (Nat.cast_le.mpr hm)) hd
  have q := (j.align hm hs se).facts.readSlots_eq
  rwa [no, se] at q

end Match

/-! ## Coordinate jet transfer -/

structure High (k : ℕ) (P : ℝ) (g : Met) (r : Rates) (s : ℝ → Slot a) : Prop
    extends Ready P g r s where
  high : RayReg P g (seam s) (k + a + 4 : ℕ)
  one : 1 ≤ k

variable [ZoomAPI]

abbrev LabeledEvent := ℝ × Phase

def tag (g : Met) (r : Rates) (s : ℝ → Slot a) (x : LabeledEvent) := label g r s x.1 x.2

def readout (g : Met) (r : Rates) (s : ℝ → Slot a) (x : LabeledEvent) : V 3 :=
  coords g r s (tx x.1 (ofLabel g r s x.1 x.2).1)

def write (g : Met) (r : Rates) (s : ℝ → Slot a) (z : V 4) : LabeledEvent :=
  (z 0, sp z, pen g r s z)

namespace High

variable (hg : High k P g r s)
include hg

lemma zoom (t : ℝ) :
    TendsCAt k atBot (fun T (x : LabeledEvent) => comoving r s T (ray g x.1 x.2 T))
      (tag g r s) (t, center r s t) := by
  have w := hg.toAligned.zoomPlot_const (L := (atBot : Filter ℝ)) (x := (0 : ℝ)) hg.one hg.high
  exact ((w.facts hg.one).labeled (hg.toReady.facts.label_center t)
    (fun u _ => Window.center_plot w t u)).tends_comoving tendsto_id

lemma co (t : ℝ) : ContDiffAt ℝ k (coords g r s) ((s t).pt t) :=
  hg.toAligned.cd_coords hg.one hg.high t

omit [ReadingAPI] in
lemma ce (t : ℝ) : Label g r s t (center r s t) (plain 0) :=
  hg.toReady.facts.label_center _

lemma inv (t : ℝ) :
    ContDiffAt ℝ k (fun x : LabeledEvent => ofLabel g r s x.1 x.2) (t, plain 0) := by
  simpa only [Boost.flat, rescale_one] using (cd_origin hg.toReady hg.one hg.high zero_lt_one t).2

lemma read (t : ℝ) : ContDiffAt ℝ k (readout g r s) (t, plain 0) :=
  (contDiffAt_fst.tx (hg.inv t).fst).followZ (g := coords g r s) (by
    dsimp
    rw [((hg.ce t).facts hg.toReady).ofLabel_eq]
    exact hg.co t)

omit [ReadingAPI] in
lemma center_write (t : ℝ) : write g r s ((s t).pt t) = (t, center r s t) :=
  Prod.ext rfl (Prod.ext rfl (hg.toReady.facts.pen_center t))

lemma writer (t : ℝ) : ContDiffAt ℝ k (write g r s) ((s t).pt t) := by
  have c := hg.co t
  have ti : ContDiffAt ℝ k (fun z => z 0) ((s t).pt t) :=
    contDiffAt_pi.mp contDiffAt_id _
  have u := (ti.prodMk (plain_cd.comp_contDiffAt _ c)).followZ
    (g := fun y => ofLabel g r s y.1 y.2)
    (by rw [Function.comp_apply, hg.toReady.facts.coords_zero]; exact hg.inv t)
  exact ti.prodMk (contDiff_sp.contDiffAt.prodMk u.snd)

lemma tag_jet (hh : High k P h r s) (t : ℝ)
    (jet : ∀ u, EqJet (k + 1) g h ((s u).pt u)) :
    EqJet k (tag g r s) (tag h r s) (t, center r s t) := by
  have gL := (hg.zoom t).tendsJet tendsto_const_nhds
  have hL := (hh.zoom t).tendsJet tendsto_const_nhds
  refine ⟨gL.cd, hL.cd, fun i hi => tendsto_nhds_unique_of_eventuallyEq
    (gL.iter i hi) (hL.iter i hi) (.of_forall fun T => ?_)⟩
  have l := center_line hg.toAligned t
  have q := ((l T).1.eqJet (g' := h) (n := k)
    (fun u _ => by rw [event, (l u).2]; exact (hh.good u).reg)
    (fun u _ => by rw [event, (l u).2]; exact jet u)).2
  have id := EqJet.id (x := (t, center r s t)) (n := k)
  have j := q.comp_of_eq (id.fst.prodMk (id.snd.prodMk (EqJet.const T))) rfl
  have c (x : Phase) : ContDiffAt ℝ k (comoving r s T) x :=
    ((contDiffAt_const (c := r)).prodMk
      ((contDiffAt_const (c := s T)).prodMk
        ((contDiffAt_const (c := T)).prodMk contDiffAt_id))).followZ (cd_into (hg.good T).ok x)
  exact (j.post (c _)).eq i hi

lemma writes (t : ℝ) :
    Tendsto (write g r s) (𝓝 ((s t).pt t)) (𝓝 (t, center r s t)) :=
  hg.center_write t ▸ (hg.writer t).continuousAt.tendsto

lemma via (hh : High k P h r s) (t : ℝ) :
    coords g r s =ᶠ[𝓝 ((s t).pt t)] (fun z =>
      readout h r s (z 0, tag g r s (write g r s z))) ∧
    coords h r s =ᶠ[𝓝 ((s t).pt t)] (fun z =>
      readout h r s (z 0, tag h r s (write g r s z))) := by
  constructor
  · have q := (hg.writes t).fst_nhds.prodMk_nhds (hg.co t).continuousAt.tendsto
    rw [hg.toReady.facts.coords_zero] at q
    filter_upwards [hg.toReady.facts.coordinatesAt t,
      q.eventually (hh.toReady.facts.eventually_projects t)] with z co here
    change _ = readout _ _ _ (_, label _ _ _ _ _)
    dsimp only [write]
    rw [co.writes.label_eq]
    exact here.2.symm
  · refine ((hg.writes t).eventually ((hh.ce t).facts hh.toReady).eventually_hasLabel).mono
      fun z hz => ?_
    have e := (hz.spec.facts hh.toReady).ofLabel_eq
    dsimp only [readout, tag, write] at e ⊢
    rw [e]
    exact congrArg _ (tx_sp z).symm

lemma jet (hh : High k P h r s) (j : ∀ u, EqJet (k + 1) g h ((s u).pt u)) (t : ℝ) :
    EqJet k (coords g r s) (coords h r s) ((s t).pt t) := by
  have w := EqJet.refl (hg.writer t)
  have q := w.fst.prodMk ((hg.tag_jet hh t j).comp_of_eq w (hg.center_write t))
  refine (q.post (g := readout h r s) ?_).congr (hg.via hh t).1 (hg.via hh t).2
  rw [hg.center_write, tag]
  simpa only [(hg.ce t).label_eq] using hh.read t

end High

omit [ZoomAPI] [ReadingAPI] in
lemma contracts (hr : r.Valid a) {u : ℝ} (hu : u ≤ 0) (x : V 3) :
    ‖r.dil u * x‖ ≤ Real.exp (u * r.b 0) * ‖x‖ := by
  refine (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg x))
  apply (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr
  intro i
  rw [Real.norm_of_nonneg (r.dil_pos u i).le]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (b_min hr i) hu)

omit [ZoomAPI] [ReadingAPI] in
lemma shrinks (hr : r.Valid a) {u : ℝ} (hu : u ≤ 0) (x : V 3) :
    ‖r.dil u * x‖ ≤ ‖x‖ :=
  (contracts hr hu x).trans (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg hu (hr.b_pos _).le)))

namespace High
variable (hg : High k P g r s)
include hg

lemma transfer (hp : Function.Periodic h (tx P 0))
    (he : ∀ u, Agree g h ((s u).pt u)) (b : ℝ) :
    ∀ᶠ x in 𝓝 0, ∀ v ≤ b, ∀ e, Label g r s v e (plain x) → Label h r s v e (plain x) := by
  have tube : ∀ᶠ x in 𝓝 0, ∀ u ∈ Icc b (b + P), Agree g h (tx u (sheet g r s u x).1) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually (fun u _ => ?_)
    have cs : ContDiffAt ℝ k (fun z => sheet g r s z.2 z.1) (0, u) :=
      (hg.inv u).comp (f := fun z => (z.2, plain z.1)) (0, u)
        (contDiffAt_snd.prodMk (plain_cd.comp_contDiffAt _ contDiffAt_fst))
    have ct := (contDiffAt_snd.tx cs.fst).continuousAt.tendsto
    dsimp only [sheet] at ct
    rw [((hg.ce u).facts hg.toReady).ofLabel_eq] at ct
    exact ct.eventually (eventually_eventually_nhds.mpr (he u))
  obtain ⟨δ, hd, tube⟩ := Metric.eventually_nhds_iff.mp tube
  simp only [dist_zero_right] at tube
  have d : ∀ᶠ x in 𝓝 (0 : V 3), ‖x‖ < δ :=
    continuousAt_id.norm.eventually (eventually_lt_nhds (by simpa using hd))
  refine d.mono
    (fun x hx v hv e l => label_congr l (fun u hu => ?_))
  obtain ⟨n, hn⟩ := (existsUnique_add_zsmul_mem_Ico hg.pos u b).exists
  have echo := label_echo hg.toReady ((l.facts hg.toReady).shift (l.lives u hu))
    (-n) _ (neg_smul n P).symm
  rw [sub_neg_eq_add] at echo
  have eq := action_flat (c := 1) (r := r) (t := -(n • P)) x
  simp only [Boost.flat, rescale_one] at eq
  rw [eq] at echo
  have small := (shrinks hg.valid (u := -(n • P)) (by rarith [hn.1, hu, hv]) x).trans_lt hx
  have a := tube small _ (Ico_subset_Icc_self hn)
  rw [sheet, (echo.facts hg.toReady).ofLabel_eq] at a
  exact agree_translate (by rw [← tx_add, add_zero]; exact a)
    (period hg.periodic_g n) (period hp n)

lemma germ (hh : High k P h r s)
    (he : ∀ u, Agree g h ((s u).pt u)) (t : ℝ) :
    coords g r s =ᶠ[𝓝 ((s t).pt t)] coords h r s := by
  have q := (hg.co t).continuousAt.tendsto
  rw [hg.toReady.facts.coords_zero] at q
  refine (hg.via hh t).1.trans (EventuallyEq.trans ?_ (hg.via hh t).2.symm)
  filter_upwards [hg.toReady.facts.coordinatesAt t,
    q.eventually (hg.transfer hh.periodic_g he (t + 1)),
    (hg.writes t).fst_nhds.eventually (eventually_le_nhds (lt_add_one t))] with z co tr le
  dsimp only [tag, write]
  rw [co.writes.label_eq, (tr (z 0) le _ co.writes).label_eq]

end High

namespace Match
variable [InstantAPI] (j : Match a m P g e r h)
include j

omit [ZoomAPI] in
lemma high (hk : 1 ≤ k) (hm : k + a + 4 ≤ m) {d : Rates} (hd : d.normsOK) :
    let s := readSlots a P g e d
    High k P g r s ∧ High k P h r s ∧ ∀ t, (s t).pt t = point g e t := by
  have right : RayReg P h e m := fun t _ => by rw [j.point_eq]; exact (j.jet t).right
  have le : a + 5 ≤ m := by omega
  obtain ⟨gR, se⟩ := j.red.ready (j.left_reg.mono (Nat.cast_le.mpr le)) hd
  obtain ⟨hR, _⟩ := j.target.ready (right.mono (Nat.cast_le.mpr le)) hd
  rw [j.slots (by omega) hd] at hR
  refine ⟨⟨gR, ?_, hk⟩, ⟨hR, ?_, hk⟩, fun t => (gR.toAligned.facts.pt t).trans (by rw [se])⟩
  · rw [se]; exact j.left_reg.mono (Nat.cast_le.mpr hm)
  · rw [se]; exact right.mono (Nat.cast_le.mpr hm)

theorem locality : LocalFacts a m P g e r h where
  red := j.target
  slow_eq := j.slow_eq
  ray_eq := j.ray_eq
  point_eq := j.point_eq
  turn_eq := j.turn_eq
  slots_eq hm _ hd := j.slots hm hd
  coords_jet {k} hm _ hd t := by
    obtain ⟨gs, hs, pt⟩ := j.high (k := k + 1) (by omega) (by omega) hd
    rw [j.slots (by omega) hd, ← pt t]
    exact (gs.jet hs (fun u => by rw [pt]; exact (j.jet u).of_le (by omega)) t).of_le (by omega)
  coords_germ hm he _ hd t := by
    obtain ⟨gs, hs, pt⟩ := j.high le_rfl (by omega) hd
    rw [j.slots (by omega) hd, ← pt t]
    refine gs.germ hs (fun u => ?_) t
    rw [pt]
    obtain ⟨n, hn⟩ := wrap j.red.pos u
    exact agree_translate (by rw [← point_echo j.red]; exact he _ hn)
      (period j.red.periodic n) (period j.periodic n)

end Match

/-! ## Dilation rigidity -/

section
omit [ReadingAPI] [ZoomAPI]

open Taylor

structure Scales (a : ℕ) (P : ℝ) (r : Rates) (w : ℝ) (u : V 3 → ℝ) : Prop where
  cd : ContDiffAt ℝ (a + 1 : ℕ) u 0
  echo : ∀ᶠ x in 𝓝 0, u (r.dil (-P) * x) = Real.exp (-P * w) * u x

namespace Scales

variable {w : ℝ} {u v : V 3 → ℝ}

lemma sub (hu : Scales a P r w u) (hv : Scales a P r w v) :
    Scales a P r w (fun x => u x - v x) := by
  refine ⟨hu.cd.sub hv.cd, ?_⟩
  filter_upwards [hu.echo, hv.echo] with x h k
  rw [h, k, mul_sub]

lemma mode (hu : Scales a P r w u) (hp : 0 < P)
    {n : Multi} (hn : n.card ≤ a + 1) (hx : coeff u n ≠ 0) :
    weight r.speed n = w := by
  have e := congrFun (coeff_congr (g := fun x => Real.exp (-P * w) • u x) hu.echo) n
  rw [coeff_diag _ (hu.cd.of_le (Nat.cast_le.mpr hn)), coeff_const_smul,
    ← factors_speed, powMon_factors, smul_eq_mul, smul_eq_mul] at e
  exact mul_left_cancel₀ (neg_ne_zero.mpr hp.ne') (Real.exp_injective (mul_right_cancel₀ hx e))

lemma vanish (hu : Scales a P r w u) (hp : 0 < P) (hr : r.Valid a) (hw : w ≤ r.κ)
    (hz : ∀ n : Multi, n.card ≤ a + 1 → weight r.speed n = w → coeff u n = 0) :
    ∀ᶠ x in 𝓝 0, u x = 0 := by
  have o := (cut_congr_iff hu.cd (contDiffAt_const (c := (0 : ℝ)))).mp (cut_eq_iff.mpr
    (fun n hn => by rw [coeff_zero]; by_contra h; exact h (hz n hn (hu.mode hp hn h))))
  have b : ∀ᶠ x in 𝓝 0, ‖u x‖ ≤ 1 * ‖x‖ ^ (a + 1) := by
    filter_upwards [o.bound one_pos] with x hx
    simpa using hx
  obtain ⟨δ, hd, hd'⟩ := Metric.eventually_nhds_iff.mp (hu.echo.and b)
  simp only [dist_zero_right] at hd'
  let q := Real.exp (-P * r.b 0) ^ (a + 1) / Real.exp (-P * w)
  have gap : 1 < r.α 0 * (a + 1) := by linarith only [hr.α_mul_a_add_one 0, common_pos a]
  have faster : w < r.b 0 * (a + 1) := by
    rarith [hw, hr.κ_pos * gap, hr.κ_mul_α 0 * ((a : ℝ) + 1)]
  have pos : 0 ≤ q := by unfold q; positivity
  have small : q < 1 := by
    rw [show q = _ / _ from rfl, div_lt_one (Real.exp_pos _), ← Real.exp_nat_mul,
      Nat.cast_add, Nat.cast_one, Real.exp_lt_exp]
    rarith [hp * faster]
  have improve (n : ℕ) {x : V 3} (hx : ‖x‖ < δ) :
      ‖u x‖ ≤ q ^ n * ‖x‖ ^ (a + 1) := by
    induction n generalizing x with
    | zero => exact pow_zero q ▸ (hd' hx).2
    | succ n ih =>
      have hp' := neg_nonpos.mpr hp.le
      have j := (ih ((shrinks hr hp' x).trans_lt hx)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (contracts hr hp' x) _) (pow_nonneg pos _))
      rw [(hd' hx).1, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow] at j
      have qq : Real.exp (-P * w) * q = Real.exp (-P * r.b 0) ^ (a + 1) :=
        mul_div_cancel₀ _ (Real.exp_pos _).ne'
      rw [← qq, mul_assoc (Real.exp _), mul_left_comm (q ^ n), ← mul_assoc (q ^ n),
        ← pow_succ] at j
      exact le_of_mul_le_mul_left j (Real.exp_pos _)
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hd, fun x hx => ?_⟩
  rw [dist_zero_right] at hx
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one pos small).mul_const (‖x‖ ^ (a + 1))
  rw [zero_mul] at lim
  exact norm_le_zero_iff.mp (ge_of_tendsto' lim fun n => improve n hx)

lemma space (i : Fin 3) (hu : Scales a P r (r.speed i) u) (hp : 0 < P) (hr : r.Valid a) :
    ∀ᶠ x in 𝓝 0, u x = coeff u {i} * x i := by
  let Q : V 3 →L[ℝ] ℝ := coeff u {i} • ContinuousLinearMap.proj i
  have v : Scales a P r (r.speed i) Q := ⟨Q.contDiff.contDiffAt, .of_forall fun _ =>
    mul_left_comm (coeff u {i}) _ _⟩
  have le : r.speed i ≤ r.κ := by
    rw [← hr.κ_mul_weight]
    exact mul_le_of_le_one_right hr.κ_pos.le (hr.weight_le_one _)
  refine ((hu.sub v).vanish hp hr le ?_).mono fun x hx => sub_eq_zero.mp hx
  intro n hn eq
  rw [coeff_sub (hu.cd.of_le (Nat.cast_le.mpr hn)) (v.cd.of_le (Nat.cast_le.mpr hn)),
    resonance hr n i eq, single Q.contDiff.contDiffAt, Q.fderiv]
  change _ - coeff u {i} * Boost.unit i i = 0
  simp [Boost.unit]

lemma momentum (i : Fin 3) (hu : Scales a P r (Boost.dual r i) u) (hp : 0 < P) (hr : r.Valid a) :
    ∀ᶠ x in 𝓝 0, u x = u 0 := by
  have v : Scales a P r (Boost.dual r i) (fun _ => u 0) :=
    ⟨contDiffAt_const, .of_forall fun _ => by simpa using hu.echo.self_of_nhds⟩
  refine ((hu.sub v).vanish hp hr (sub_le_self _ (hr.speed_pos i).le) ?_).mono
    fun x hx => sub_eq_zero.mp hx
  intro n hn eq
  by_cases n = 0
  · subst n; simp
  exact (dual_ne hr n (Multiset.card_pos.mpr ‹_›) i eq.symm).elim

end Scales

def scalesOf (Y : V 3 → Phase) : V 3 :=
  fun i => coeff (fun x => (Y x).1 i) {i}

lemma rigid {Y : V 3 → Phase} {r' : Rates} (hp : 0 < P) (hr : r.Valid a)
    (cd : ContDiffAt ℝ (a + 1 : ℕ) Y 0) (diag : ∀ i, 0 < scalesOf Y i)
    (echo : ∀ᶠ x in 𝓝 0, Y (r.dil (-P) * x) = Boost.action r' (-P) (Y x)) :
    r.speed = r'.speed ∧ ∀ᶠ x in 𝓝 0, Y x = (scalesOf Y * x, (Y 0).2) := by
  have X (i) : Scales a P r (r'.speed i) (fun x => (Y x).1 i) :=
    ⟨contDiffAt_pi.mp cd.fst i, echo.mono fun _ hx => congrFun (congrArg Prod.fst hx) i⟩
  have p (i) : Scales a P r (Boost.dual r' i) (fun x => (Y x).2 i) :=
    ⟨contDiffAt_pi.mp cd.snd i, echo.mono fun _ hx => congrFun (congrArg Prod.snd hx) i⟩
  have sp : r.speed = r'.speed := by
    funext i
    simpa using (X i).mode hp (n := {i}) (by simp) (diag i).ne'
  have dp : Boost.dual r = Boost.dual r' := by
    funext i
    change r.speed 0 - _ = r'.speed 0 - _
    rw [sp]
  rw [← sp] at X
  rw [← dp] at p
  refine ⟨sp, ?_⟩
  filter_upwards [eventually_all.mpr (fun i => (X i).space i hp hr),
    eventually_all.mpr (fun i => (p i).momentum i hp hr)] with x h j
  exact Prod.ext (funext h) (funext j)

lemma diagonal {L : Filter ι} {Y : ι → V 3 → Phase} (h : TendsCAt 1 L Y plain 0) :
    ∀ᶠ i in L, ∀ j, 0 < scalesOf (Y i) j := by
  refine eventually_all.mpr fun j => ?_
  have h : TendsJet 1 L Y (fun _ => 0) plain 0 :=
    (show TendsCAt (1 : ℕ) L Y plain 0 from by simpa using h).tendsJet tendsto_const_nhds
  let Q : V 3 →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have pos : 0 < coeff Q {j} := by
    rw [single Q.contDiff.contDiffAt, Q.fderiv]
    change 0 < Boost.unit j j
    simp [Boost.unit]
  exact ((h.fst.clm Q).tendsto_coeff (s := {j}) (by simp)).eventually (lt_mem_nhds pos)

end

/-! ## A periodic gauge map on the exact sheet

Our entry hypothesis will be that at time zero the pushed sheet
phases have labels. In a near-identity family, this and the required
regularity/nondegeneracy will follow by Zoom. No re-projection
or a priori compatibility on recurrent phases is needed.
-/

variable [ChangeAPI] {C : Change} {r' : Rates} {s' : ℝ → Slot a}

def place (z : LabeledEvent) := tx z.1 z.2.1

def liftEvent (C : Change) (g : Met) (z : LabeledEvent) : LabeledEvent :=
  (C.time (place z), C.phase g z.1 z.2)

def screenEvent (g : Met) (r : Rates) (s : ℝ → Slot a) (t : ℝ) (x : V 3) : LabeledEvent :=
  (t, sheet g r s t x)

abbrev Mark (g : Met) (r : Rates) (s : ℝ → Slot a) (z : LabeledEvent) (l : Phase) :=
  Label g r s z.1 z.2 l

def pixel (g : Met) (r : Rates) (s : ℝ → Slot a) (C : Change) (x : V 3) :=
  liftEvent C g (screenEvent g r s 0 x)

structure Bridge (P : ℝ) (g : Met) (r : Rates) (s : ℝ → Slot a) (C : Change)
    (h : Met) (r' : Rates) (s' : ℝ → Slot a) (Y : V 3 → Phase) : Prop where
  source : Ready P g r s
  target : Ready P h r' s'
  map : MapOn P C g (seam s) h
  entry : ∀ᶠ x in 𝓝 0, Mark h r' s' (pixel g r s C x) (Y x)
  cd : ContDiffAt ℝ (a + 1 : ℕ) Y 0
  diag : ∀ i, 0 < scalesOf Y i

section
omit [ReadingAPI] [ChangeAPI]

lemma screen0 (hg : Ready P g r s) (t : ℝ) :
    screenEvent g r s t 0 = (t, center r s t) :=
  Prod.ext rfl ((hg.facts.label_center _).facts hg).ofLabel_eq

lemma screen_marks (hg : Ready P g r s) (t : ℝ) :
    ∀ᶠ x in 𝓝 0, Mark g r s (screenEvent g r s t x) (plain x) :=
  plain_cd (n := 0) |>.continuous.continuousAt.eventually
    (labels_near hg (hg.facts.label_center t))

lemma screen_cont (hg : Ready P g r s) (t : ℝ) :
    Tendsto (fun x => sheet g r s t x) (𝓝 0) (𝓝 (center r s t)) := by
  have c := (hg.facts.label_center t).facts hg
  rw [← c.ofLabel_eq]
  exact (Zoom.cut c.cd_ofLabel).continuousAt.tendsto.comp
    (plain_cd (n := 0)).continuous.continuousAt

end

namespace Bridge
variable {Y : V 3 → Phase} (B : Bridge P g r s C h r' s' Y)
include B

omit [ChangeAPI] [ZoomAPI] in
lemma valid (t : ℝ) : C.At g h (tx t (center r s t).1) := by
  change C.At _ _ ((s t).pt t)
  rw [B.source.toAligned.facts.pt]; exact B.map.valid t

lemma propagate (t : ℝ) :
    ∀ᶠ z : ℝ × V 3 in 𝓝 (t, 0), Mark h r' s' (liftEvent C g (screenEvent g r s z.1 z.2)) (Y z.2) := by
  let U := {z | C.At g h z}
  have op : IsOpen U := isOpen_iff_mem_nhds.mpr (fun z hz => Change.At.eventually hz)
  have all := center_line B.source.toAligned 0
  have path : Through g U 0 (center r s 0) t := by
    refine ⟨(all t).1, fun u _ => ?_⟩
    rw [(all u).2]
    exact B.valid u
  have x := continuous_snd.continuousAt.tendsto (x := (t, (0 : V 3)))
  have i := (tendsto_const_nhds.prodMk_nhds
    (((screen_cont B.source 0).comp x).prodMk_nhds continuous_fst.continuousAt)).eventually
    (path.eventually op)
  filter_upwards [i, x.eventually (screen_marks B.source 0), x.eventually B.entry] with z p m lab
  change Through g U 0 (sheet g r s 0 z.2) z.1 at p
  have u := (p.map (C := C) (h := h) (fun _ => id)).lives
  have v := (Label.facts lab B.target).shift u
  have eq := ((Label.facts m B.source).shift p.lives).facts B.source |>.ofLabel_eq
  dsimp only [pixel, screenEvent, liftEvent, place] at v eq
  rw [p.ray_map (fun _ => id), ← eq] at v
  exact v

omit [ZoomAPI] [ReadingAPI] in
lemma lift_echo (x : Phase) {b : ℝ} (hb : 0 < b) (v : C.At g h (tx 0 x.1)) :
    liftEvent C g (P, rescale b x) =
      (C.time (tx 0 x.1) + P, rescale b (C.phase g 0 x)) := by
  have jac z : C.jac (z + tx P 0) = C.jac z := by
    have d : fderiv ℝ C.f (z + tx P 0) = fderiv ℝ C.f z := by
      rw [← fderiv_comp_add_right, funext B.map.echo_f, fderiv_add_const]
    simp only [Change.jac, jacmat, pd, d]
  have push z p : C.push g (z + tx P 0) p = C.push g z p := by
    rw [Change.push, Change.push, jac, B.source.periodic_g]
  dsimp only [liftEvent, place, Change.time, Change.phase, rescale]
  rw [show tx P x.1 = tx 0 x.1 + tx P 0 by rw [← tx_add, zero_add, add_zero],
    B.map.echo_f, push, v.push_smul hb.le]
  simp
  funext i; exact add_zero _

lemma echo0 : ∀ᶠ x in 𝓝 0,
    Y (r.dil (-P) * x) = rescale (freq r (-P)) (r'.dilPhase (-P) (Y x)) := by
  have X : Tendsto (fun x => r.dil (-P) * x) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero, id] using (tendsto_id (x := 𝓝 (0 : V 3))).const_mul (r.dil (-P))
  have near := ((continuous_const (y := (0 : ℝ))).tx continuous_id).continuousAt.tendsto.comp
    (screen_cont B.source 0).fst_nhds
  filter_upwards [B.entry, screen_marks B.source 0, near.eventually (B.valid 0).eventually,
    (tendsto_const_nhds.prodMk_nhds X).eventually (B.propagate P)] with x e l v pushed
  have h := label_echo B.source l (-1) (-P) (by simp)
  have act := action_flat (r := r) (c := 1) (t := -P) x
  simp only [Boost.flat, rescale_one] at act
  dsimp only [screenEvent] at h pushed
  rw [act, sub_neg_eq_add, zero_add] at h
  have eq : sheet g r s P (r.dil (-P) * x) = rescale (freq r (-P)) (sheet g r s 0 x) :=
    (h.facts B.source).ofLabel_eq
  rw [eq, B.lift_echo _ freq_pos v] at pushed
  have d := (Label.facts e B.target).echo 1
  rw [one_smul] at d
  exact (Label.label_eq pushed).symm.trans (Label.label_eq ((d.facts B.target).rescaled freq_pos))

omit [ZoomAPI] [ReadingAPI] [ChangeAPI] in
lemma pos : 0 < (Y 0).2 0 := B.entry.self_of_nhds.pos

lemma rate (j : Fin 3) (hj : (Y 0).2 j ≠ 0) : r.κ = r'.speed j := by
  have e := B.echo0.self_of_nhds
  rw [mul_zero] at e
  have e := congrFun (congrArg Prod.snd e) j
  change _ = Real.exp (-P * r.κ) * ((Real.exp (-P * r'.speed j))⁻¹ * _) at e
  rw [← mul_assoc] at e
  have q := mul_right_cancel₀ hj (e.symm.trans (one_mul _).symm)
  rw [← div_eq_mul_inv, div_eq_one_iff_eq (Real.exp_pos _).ne'] at q
  exact mul_left_cancel₀ (neg_ne_zero.mpr B.source.pos.ne') (Real.exp_injective q)

lemma straight :
    r.speed = r'.speed ∧
    ∀ᶠ x in 𝓝 0, Y x = Boost.flat ((Y 0).2 0) (scalesOf Y * x) := by
  have k : r.κ = r'.κ := B.rate 0 B.pos.ne'
  have echo := B.echo0
  simp only [show freq r (-P) = freq r' (-P) by rw [freq, freq, k], ← action_eq] at echo
  obtain ⟨sp, near⟩ := rigid B.source.pos B.source.valid B.cd B.diag echo
  refine ⟨sp, near.mono fun x hx => hx.trans (Prod.ext rfl ?_)⟩
  funext i
  change (Y 0).2 i = (Y 0).2 0 * Zoom.axis i
  cases i using Fin.cases with
  | zero => simp
  | succ i =>
    have h : (Y 0).2 i.succ = 0 := by
      by_contra nz
      exact (gap B.target.valid i).ne ((B.rate _ nz).symm.trans k)
    simp [h]

lemma central (t : ℝ) :
    C.phase g t (center r s t) =
      originPhase r' s' ((Y 0).2 0) (C.time ((s t).pt t)) := by
  have e := (B.propagate t).self_of_nhds
  dsimp only at e
  rw [screen0 B.source] at e
  have y := B.straight.2.self_of_nhds
  rw [mul_zero] at y
  have z := (Label.facts e B.target).ofLabel_eq
  rw [y] at z
  exact z.symm.trans (((label_flat B.target B.pos _).facts B.target).ofLabel_eq)

omit [ZoomAPI] [ChangeAPI] B in
lemma multiple (hg : Aligned P g r s) :
    ∃ b : ℝ, 0 < b ∧ ∀ t, center r s t = rescale b (ray g 0 (seam s) t) := by
  refine ⟨rad (s 0).ray.2, rad_pos_iff.mpr ((hg.good 0).ok.normal_ne _), fun t => ?_⟩
  rw [center, hg.facts.ray_eq, ← rescale_mul, mul_left_comm,
    ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]

lemma mapped : Mapped P C g (seam s) h (seam s') := by
  obtain ⟨b, hb, src⟩ := multiple B.source.toAligned
  obtain ⟨d, hd, tgt⟩ := multiple B.target.toAligned
  have e (t : ℝ) : C.phase g t (ray g 0 (seam s) t) =
      rescale (b⁻¹ * ((Y 0).2 0 * d)) (ray h 0 (seam s') (C.time (point g (seam s) t))) := by
    have lift : rescale (b⁻¹) (C.phase g t (center r s t)) =
        C.phase g t (rescale (b⁻¹) (center r s t)) :=
      Prod.ext rfl ((B.valid t).push_smul (inv_pos.mpr hb).le _).symm
    rw [B.central, originPhase, tgt, B.source.toAligned.facts.pt, src,
      ← rescale_mul (b⁻¹) b, inv_mul_cancel₀ hb.ne', rescale_one] at lift
    rw [rescale_mul, rescale_mul]
    exact lift.symm
  refine ⟨B.map, fun t => ?_, _, mul_pos (inv_pos.mpr hb) (mul_pos B.pos hd), e⟩
  exact (tx_sp _).symm.trans (congrArg (tx _) (congrArg Prod.fst (e t)))

omit [ReadingAPI] [ChangeAPI] B in
lemma project {z : V 4} {p x : V 3} {c : ℝ} (R : Ready P h r' s') (hc : 0 < c)
    (l : Label h r' s' (z 0) (sp z, p) (Boost.flat c x))
    (pr : ProjectsHere h r' s' (z 0) x) :
    coords h r' s' z = x := by
  have e := (l.facts R).rescaled (inv_pos.mpr hc)
  rw [Boost.flat, ← rescale_mul c⁻¹ c, inv_mul_cancel₀ hc.ne', rescale_one] at e
  have q := pr.2
  rw [sheet, (e.facts R).ofLabel_eq, rescale_fst] at q
  exact (congrArg (coords h r' s') (tx_sp z).symm).trans q

lemma coordinates (t : ℝ) :
    ∀ᶠ z in 𝓝 (point g (seam s) t),
      coords h r' s' (C.f z) = scalesOf Y * coords g r s z := by
  rw [← B.source.toAligned.facts.pt]
  have ti : Tendsto (fun z => z 0) (𝓝 ((s t).pt t)) (𝓝 t) :=
    (continuous_apply 0).continuousAt
  have time : ContinuousAt C.time ((s t).pt t) :=
    continuousAt_pi.mp (B.valid t).cd.continuousAt _
  have co := (B.source.facts.cd_coords t).continuousAt.tendsto
  rw [B.source.facts.coords_zero] at co
  have q := co.const_mul (scalesOf Y)
  rw [mul_zero] at q
  filter_upwards [B.source.facts.coordinatesAt t,
    (ti.prodMk_nhds co).eventually (B.propagate t), co.eventually B.straight.2,
    (time.tendsto.prodMk_nhds q).eventually (B.target.facts.eventually_projects _)]
    with z atZ push y pr
  dsimp only [screenEvent, sheet] at push
  rw [(atZ.writes.facts B.source).ofLabel_eq, y] at push
  dsimp only [liftEvent, place, Change.phase, Mark] at push
  rw [tx_sp] at push
  exact project B.target B.pos push pr

end Bridge

omit [ChangeAPI] in
lemma dial (R : Ready P g r s) {d : Rates} (hd : d.normsOK) :
    ∃ b : V 3, (∀ i, 0 < b i) ∧ ∀ t, ∀ᶠ z in 𝓝 (point g (seam s) t),
      coords g r (readSlots a P g (seam s) d) z = coords g r s z / b := by
  have pos := hd.ratio (R.good 0).ok.normsOK
  rw [R.toAligned.facts.readSlots_dilate hd]
  exact ⟨_, pos, fun t => R.toAligned.facts.pt t ▸ R.facts.dilate_coords pos t⟩

lemma conclusion {Y : V 3 → Phase} (B : Bridge P g r s C h r s' Y) :
    Covariant a P C g (seam s) r h (seam s') where
  toMapped := B.mapped
  red := B.target.toAligned.facts.red
  read_eq := B.target.toAligned.facts.red.facts.read_eq
  coords_map hd hd' := by
    obtain ⟨b, p, src⟩ := dial B.source hd
    obtain ⟨c, q, tgt⟩ := dial B.target hd'
    refine ⟨scalesOf Y * b / c, fun i => div_pos (mul_pos (B.diag i) (p i)) (q i), fun t => ?_⟩
    have ct := (B.map.valid t).cd.continuousAt.tendsto
    rw [B.mapped.point_maps] at ct
    filter_upwards [src t, ct.eventually (tgt _), B.coordinates t] with z s t e
    rw [t, e, s]
    funext i
    simp only [Pi.div_apply, Pi.mul_apply]
    field_simp [(p i).ne']

omit [ZoomAPI] [ReadingAPI] [ChangeAPI] in
lemma isolate (x : ℝ) : ∀ᶠ y in 𝓝 x, Real.cos y = Real.cos x → y = x := by
  have branch : ∀ᶠ y in 𝓝 x, Real.sin y = -Real.sin x → Real.sin y = Real.sin x := by
    by_cases e : Real.sin x = -Real.sin x
    · exact .of_forall fun _ h => h.trans e.symm
    · exact (Real.continuous_sin.continuousAt.eventually (eventually_ne_nhds e)).mono
        fun _ h he => (h he).elim
  filter_upwards [branch, Metric.ball_mem_nhds x Real.pi_pos] with y b near c
  have s : Real.sin y = Real.sin x := by
    have h := Real.sin_sq_add_cos_sq y
    rw [c, ← Real.sin_sq_add_cos_sq x, add_left_inj] at h
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp h).elim id b
  rw [Metric.mem_ball, Real.dist_eq] at near
  refine sub_eq_zero.mp (abs_eq_zero.mp (Real.strictAntiOn_cos.injOn
    ⟨abs_nonneg _, near.le⟩ ⟨le_rfl, Real.pi_pos.le⟩ ?_))
  rw [Real.cos_abs, Real.cos_sub, Real.cos_zero, s, c, add_comm, ← sq, ← sq,
    Real.sin_sq_add_cos_sq]

lemma wrapup [CurvatureAPI] [ConformalAPI] {Y : V 3 → Phase}
    (B : Bridge P g r s C h r' s' Y)
    (near : Real.cos (P * r'.ω) = Real.cos (P * r.ω) → P * r'.ω = P * r.ω) :
    Covariant a P C g (seam s) r h (seam s') := by
  have G := B.source.toAligned.facts.red
  have H := B.target.toAligned.facts.red
  have e := (B.mapped.turn_cos G H).symm
  rw [H.spin, G.spin] at e
  have rr : r = r' := Rates.ext (congrFun B.straight.1 0)
    (funext fun i => congrFun B.straight.1 i.succ) (mul_left_cancel₀ G.pos.ne' (near e).symm)
  subst r'
  exact conclusion B

/-! ## Bridge construction -/

variable {L : Filter ι} {Ci : ι → Change}

omit [ChangeAPI] [ReadingAPI] [ZoomAPI] in
lemma tends_jac {z : V 4}
    (hf : TendsCAt ((k : ℕ∞ω) + 1) L (fun i => (Ci i).f) id z) :
    TendsCAt k L (fun i => (Ci i).jac) (jacmat id) z := by
  let A (M : V 4 →L[ℝ] V 4) := Matrix.of fun i j => M (Pi.single j 1) i
  have cd : ContDiff ℝ k A := contDiff_matrix.mpr fun _ j =>
    contDiff_pi.mp (contDiff_id.clm_apply (contDiff_const (c := Pi.single j 1))) _
  exact (hf.fderiv_right le_rfl).viaZ rfl cd.contDiffAt.tendsCAt

def ink (z : V 4 × Mat 4 4 × V 4) : LabeledEvent :=
  (z.1 0, sp z.1, sp (z.2.1⁻¹ᵀ *ᵥ z.2.2))

omit [ChangeAPI] [ReadingAPI] [ZoomAPI] in
lemma cd_ink {z p : V 4} : ContDiffAt ℝ k ink (z, 1, p) := by
  refine (contDiffAt_pi.mp contDiffAt_fst 0).prodMk
    ((contDiff_sp.comp_contDiffAt _ contDiffAt_fst).prodMk
      (contDiff_sp.comp_contDiffAt _ ?_))
  exact ((contDiffAt_matrix_inv (by simp)).comp _ contDiffAt_snd.fst).matrix_transpose.matrix_mulVec
    contDiffAt_snd.snd

omit [ChangeAPI] [ReadingAPI] [ZoomAPI] in
lemma tends_liftEvent {z : LabeledEvent} (hp : z.2.2 ≠ 0)
    (hs : Sliced (g (place z))) (hg : ContDiffAt ℝ k g (place z))
    (hf : TendsCAt ((k : ℕ∞ω) + 1) L (fun i => (Ci i).f) id (place z))
    (sg : ∀ᶠ i in L, (Ci i).σ = 1) :
    TendsCAt k L (fun i => liftEvent (Ci i) g) id z := by
  have cp : ContDiffAt ℝ k place z := contDiffAt_fst.tx contDiffAt_snd.fst
  have w : ContDiffAt ℝ k (fun z => wav (g (place z)) z.2.2) z :=
    ((hg.comp _ cp).prodMk contDiffAt_snd.snd).followZ (cd_wav hs hp)
  have f := cp.tendsCAt.viaZ rfl (hf.of_le (le_self_add : (k : ℕ∞ω) ≤ k + 1))
  have j := cp.tendsCAt.viaZ rfl (tends_jac hf)
  have q := f.prodMk (j.prodMk w.tendsCAt)
  refine (q.viaZ (y := (place z, 1, wav (g (place z)) z.2.2))
    (by rw [jacmat_id]; rfl) cd_ink.tendsCAt).congr ?_ ?_
  · filter_upwards [tendsto_fst.eventually sg] with z eq
    simp only [liftEvent, Change.phase, Change.push, eq, one_smul]
    rfl
  · refine .of_forall fun _ => ?_
    simp [ink, jacmat_id]
    rfl

omit [ChangeAPI] in
lemma tends_pixel (G : High k P g r s)
    (hf : TendsCAt ((k : ℕ∞ω) + 1) L (fun i => (Ci i).f) id (point g (seam s) 0))
    (sg : ∀ᶠ i in L, (Ci i).σ = 1) :
    TendsCAt k L (fun i => pixel g r s (Ci i)) (screenEvent g r s 0) 0 := by
  have cd : ContDiffAt ℝ k (screenEvent g r s 0) 0 :=
    contDiffAt_const.prodMk ((contDiffAt_const.prodMk plain_cd.contDiffAt).followZ (G.inv 0))
  rw [← G.toAligned.facts.pt] at hf
  have reg := (center_line G.toAligned 0 0).1
  refine cd.tendsCAt.viaZ (screen0 G.toReady 0)
    (tends_liftEvent reg.start.2 (G.good 0).reg.sliced ?_ hf sg)
  change ContDiffAt ℝ k g ((s 0).pt 0)
  rw [G.toAligned.facts.pt]
  exact (G.toAligned.facts.red.facts.reg G.high _).of_le (Nat.cast_le.mpr (by omega))

variable {hi : ι → Met} {ri : ι → Rates} {si : ι → ℝ → Slot a}

omit [ChangeAPI] in
lemma builds
    (z : ZoomPlot (a + 1) L (fun _ _ => P) (fun i _ => hi i) (fun i _ => ri i) (fun i _ => si i)
      (fun _ => P) (fun _ => g) (fun _ => r) (fun _ => s) (0 : ℝ))
    (G : High (a + 1) P g r s)
    (hf : TendsCAt (((a + 1 : ℕ) : ℕ∞ω) + 1) L (fun i => (Ci i).f) id (point g (seam s) 0))
    (maps : ∀ᶠ i in L, MapOn P (Ci i) g (seam s) (hi i)) :
    ∀ᶠ i in L, ∃ Y, Bridge P g r s (Ci i) (hi i) (ri i) (si i) Y := by
  let Y i := tag (hi i) (ri i) (si i) ∘ pixel g r s (Ci i)
  have p := (tends_pixel G hf (maps.mono fun _ h => h.sign))
  have q := (TendsCAt.prodMk (tendsCAt_const (x := (0 : V 3))
    (tendsto_const_nhds (x := (0 : ℝ)))) p)
  have l := (z.facts G.one).labeled (G.ce 0) (fun u _ => Window.center_plot z 0 u)
  have base := screen0 G.toReady 0
  have e := Prod.ext (x := ((0 : ℝ), screenEvent g r s 0 0))
    (y := ((0 : ℝ), 0, center r s 0)) rfl base
  have t : TendsCAt (a + 1 : ℕ) L Y plain 0 :=
    (q.viaZ e l.tends_label).congr (.of_forall fun _ => rfl)
      ((screen_marks G.toReady 0).mono fun _ h => Label.label_eq h)
  have diag := diagonal (t.of_le (by exact_mod_cast G.one))
  have entry := (tendsto_fst.prodMk (e ▸ q.tendsto)).eventually l.eventually_hasLabel
  have jet := t.tendsJet tendsto_const_nhds
  filter_upwards [maps, z.eventually_ready.curry, diag, entry.curry, jet.eventually_cd]
    with i m rdy d l cd
  exact ⟨Y i, G.toReady, rdy.self_of_nhds, m, l.mono fun _ h => h.spec, cd, d⟩

omit [ZoomAPI] [ChangeAPI] in
lemma high_read (r0 : Red a P g e r) (hg : RayReg P g e (2 * a + 6 : ℕ)) :
    High (a + 1) P g r (readSlots a P g e unitNorms) ∧ seam (readSlots a P g e unitNorms) = e := by
  obtain ⟨ready, se⟩ := r0.ready (hg.mono (Nat.cast_le.mpr (by omega))) unitNorms_OK
  exact ⟨⟨ready, by rw [se]; exact hg.mono (Nat.cast_le.mpr (by omega)), by omega⟩, se⟩

variable [InstantAPI] [CurvatureAPI] [ConformalAPI]

theorem provideIntrinsic : IntrinsicAPI where
  locality hm _ _ _ _ hr _ he := Match.locality ⟨hr, he, hm⟩
  agree_germ hr hg _ hp he := agree_germ hr hg hp he
  safe_congr hs _ he := safe hs he
  label_congr l _ he := label_congr l he
  covariant := by
    intro ι a P g e r red L h f C ha hf ht hreg hC
    have follow : Follow a (2 * a + 6) L (fun _ _ => P) (fun i _ => h i) (fun i _ => f i)
        (fun _ => P) (fun _ => g) (fun _ => e) (0 : ℝ) := {
      periodic := .of_forall fun _ => red.periodic
      eventually_periodic := tendsto_fst.eventually (ha.mono fun _ h => h.1)
      tends_period := tendsCAt_const tendsto_const_nhds
      present := red.facts.present
      plot := fun t b => plotAt_dummy (ht t b) (reg red t) (hreg t b) 0
      fixed := .of_forall fun _ => red.toFixed
      eventually_fixed := tendsto_fst.eventually (ha.mono fun _ h => h.2.1)
      continuous := continuousAt_const
      tendsto := hf.comp tendsto_fst
    }
    have F := follow.facts (by omega)
    obtain ⟨G, se⟩ := high_read red F.rayReg.self_of_nhds
    have z := follow.zoomPlot (k := a + 1) (by omega) (by omega)
      (tendsCAt_const tendsto_const_nhds) unitNorms_OK
    rw [red.facts.read_eq] at z
    have bridges := builds (Ci := C) z G
      (by
        rw [se]
        exact (hC 0 ⟨le_rfl, red.pos.le⟩).of_le
          (by rw [← Nat.cast_add_one]; exact Nat.cast_le.mpr (by omega)))
      (by rw [se]; exact ha.mono fun _ h => h.2.2)
    have sp := (F.tends_read (k := 0) (by omega)).tendsto.comp
      (tendsto_id.prodMk tendsto_const_nhds)
    dsimp only [Function.comp_def, id] at sp
    rw [red.facts.read_eq] at sp
    have w : Tendsto (fun i => P * (read a P (h i) (f i)).ω) L (𝓝 (P * r.ω)) :=
      sp.snd_nhds.snd_nhds.const_mul _
    filter_upwards [bridges, w.eventually (isolate _), F.eventually_present.curry,
      F.eventually_rayReg.curry] with i b near v reg
    obtain ⟨Y, B⟩ := b
    have c := wrapup B near
    have se' := (high_read v.self_of_nhds reg.self_of_nhds).2
    rwa [se, se'] at c

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Frame.Intrinsic.provideIntrinsic

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Intrinsic
