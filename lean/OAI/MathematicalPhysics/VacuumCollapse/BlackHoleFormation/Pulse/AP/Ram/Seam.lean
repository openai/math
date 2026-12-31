module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Ram.Conormal
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveSpin
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemCongr
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.BoxDensity
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Gluing to the main rectangle

Having obtained a cove (a slab with outflow top), take a seam a
little below its top. Solve by ordinary AP perturbation above the
seam, then use uniqueness on the overlap. Both steps use margins
as usual. Gluing the extensions off the quadrant can be done
with a cutoff.

This proves the stability result `stability`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Ram

set_option autoImplicit false
noncomputable section

open Set Filter
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open Function (uncurry)
namespace Stage
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable (T : Stage Y)

/-! ## The upper box -/

/-- Cove with room for an overlap gap. -/
structure Port (n : ℕ) extends Cove T n where
  gap : ℝ
  pos : 0 < gap
  small : ∀ v ∈ Icc T.a (T.b + h), gap < f v
  le : n ≤ T.n

variable {T} {k n : ℕ}

lemma exists_port (C : T.Cove n) (h : n ≤ T.n) :
    Nonempty (T.Port n) := by
  obtain ⟨b, hb, lower⟩ := C.good.top_lower rfl
  obtain ⟨gap, pos, lt⟩ := exists_between hb
  exact ⟨C, gap, pos, fun _ hx => lt.trans_le (lower _ hx), h⟩

namespace Port
open SmoothBranching.Extensions
variable (C : T.Port n)

/-! ### Geometry -/

def seam (v : ℝ) := C.f v - C.gap

abbrev upper : Box := { T.B with bot := C.seam }

abbrev overlap (r : ℝ) : Box := { C.upper.grow r with top := C.f }

def ratio (p : Pt) := (p.w - C.seam p.v) / C.gap

variable {r v : ℝ} {p : Pt}

lemma time_a : T.a ∈ Icc T.a (T.b + C.h) := left_mem_Icc.mpr C.good.time.le

lemma gap_h : C.gap ≤ C.h := (C.small _ C.time_a).le.trans (C.narrow _ C.time_a)

lemma span (hr : r ≤ C.h) : Icc T.a (T.b + r) ⊆ Icc T.a (T.b + C.h) :=
  Icc_subset_Icc le_rfl (add_le_add (le_refl _) hr)

lemma time : Icc T.a T.b ⊆ Icc T.a (T.b + C.h) :=
  Icc_subset_Icc le_rfl (le_add_of_nonneg_right C.cover.band.1.le)

lemma seam_pos (hv : v ∈ Icc T.a (T.b + C.h)) : 0 < C.seam v :=
  sub_pos.mpr (C.small _ hv)

lemma seam_ne : C.seam ≠ 0 :=
  fun e => (C.seam_pos C.time_a).ne' (congrFun e _)

lemma lower (v) : C.seam v < C.f v := sub_lt_self _ C.pos

lemma room (hv : v ∈ Icc T.a (T.b + C.h)) : C.f v < T.top v :=
  (C.narrow _ hv).trans_lt (C.cover.band.2.trans (T.room _ (Icc_subset_Icc le_rfl
    (add_le_add (le_refl T.b) C.cover.band.2.le) hv)))

lemma cd (hv : v ∈ Icc T.a (T.b + C.h)) :
    ∀ᶠ w in 𝓝 v, ContDiffAt ℝ ∞ C.seam w :=
  (C.good.cd_top _ hv).mono fun _ h => h.sub contDiffAt_const

lemma cd_ratio (hp : p.v ∈ Icc T.a (T.b + C.h)) : ContDiffAt ℝ ∞ C.ratio p :=
  (contDiffAt_fst.snd.sub ((C.cd hp).self_of_nhds.comp _ contDiffAt_fst.fst)).div_const _

lemma joint (k : ℕ) {z : Y × Pt} (ht : z.2.v ∈ Icc T.a (T.b + C.h)) :
    ContDiffAt ℝ k (fun x => C.ratio x.2) z :=
  ((C.cd_ratio ht).of_le (WithTop.coe_le_coe.mpr le_top)).fun_comp _ contDiffAt_snd

lemma geom : C.upper.Good :=
  ⟨T.good.time, fun _ hv => (C.lower _).trans (C.room (C.time hv)),
    fun _ hv => C.cd (C.time hv), T.good.cd_top⟩

lemma upper_sub : C.upper.set ⊆ T.B.set :=
  fun _ hp => ⟨hp.1, Icc_subset_Icc (C.seam_pos (C.time hp.1)).le le_rfl hp.2.1, hp.2.2⟩

lemma deep (hp : p ∈ C.upper.set) : 0 < p.w :=
  (C.seam_pos (C.time hp.1)).trans_le hp.2.1.1

lemma above (hr : r ≤ C.h) (hp : p ∈ (C.upper.grow r).set) : 0 < p.w :=
  (C.seam_pos (C.span hr hp.1)).trans_le hp.2.1.1

lemma region (hr : r ≤ C.h) : (C.upper.grow r).set ⊆ (T.B.grow r).set :=
  fun _ hp => ⟨hp.1, ⟨(C.above hr hp).le, hp.2.1.2⟩, hp.2.2⟩

lemma wide_bulk (hr : r ≤ C.h) : (C.upper.grow r).set ⊆ T.bulk.set :=
  (C.region hr).trans (T.B.grow_mono (hr.trans C.cover.band.2.le))

lemma overlap_good (hr : r ∈ Icc 0 C.h) : (C.overlap r).Good :=
  ⟨T.good.time.trans_le (le_add_of_nonneg_right hr.1), fun _ _ => C.lower _,
    fun _ hv => C.cd (C.span hr.2 hv), fun _ hv => C.good.cd_top _ (C.span hr.2 hv)⟩

lemma in_cove (hr : r ≤ C.h) : (C.overlap r).set ⊆ C.basin.set := by
  intro p hp
  have v := C.span hr hp.1
  exact ⟨v, Icc_subset_Icc (C.seam_pos v).le le_rfl hp.2.1, hp.2.2⟩

lemma in_upper (hr : r ∈ Icc 0 C.h) : (C.overlap r).set ⊆ (C.upper.grow r).set :=
  fun _ hp => ⟨hp.1, Icc_subset_Icc le_rfl
    ((C.room (C.span hr.2 hp.1)).le.trans (le_add_of_nonneg_right hr.1)) hp.2.1, hp.2.2⟩

lemma base : C.upper.base ⊆ C.basin.set :=
  fun _ hp => ⟨C.time hp.1.1, ⟨(C.deep hp.1).le, hp.2.le.trans (C.lower _).le⟩, hp.1.2.2⟩

lemma thin (lo : p.w - C.seam p.v ≤ C.gap) : p.w ≤ C.f p.v := by
  rwa [sub_le_iff_le_add, seam, add_sub_cancel] at lo

lemma below (lo : C.ratio p ≤ 1) : p.w ≤ C.f p.v :=
  C.thin ((div_le_one C.pos).mp lo)

lemma high (hi : 1 / 2 ≤ C.ratio p) : C.seam p.v ≤ p.w :=
  sub_nonneg.mp ((mul_nonneg (by norm_num) C.pos.le).trans ((le_div_iff₀ C.pos).mp hi))

/-! ### Solving on upper -/

-- Problem with redirected bottom data.

def reroute (T : Stage Y) (D : Deck Y) (b : Y → Pt → State) (y : Y) : Problem :=
  { D.problem T.l y with bot := b y }

-- Trivial: a solution solves after this change with itself as data.

lemma redirect {A B : Box} {D : Deck Y} {b : Y → Pt → State} {y : Y}
    (h : (D.problem T.l y).Solves n A (b y))
    (eq : B.lo = A.lo) (sub : B.set ⊆ A.set) :
    (reroute T D b y).Solves n B (b y) := by
  refine ⟨h.equiv, fun _ hp => h.cd _ (sub hp), ?_⟩
  intro p hp
  have s := h.onSet p (sub hp)
  exact ⟨s.full, fun v => s.left (v.trans eq), fun _ => rfl⟩

variable {y : Y}

lemma works {D : Deck Y} (hd : T.Valid D) {b}
    (sol : (reroute T D b y).Solves n (C.overlap C.gap) (b y)) :
    (reroute T D b y).Works n (C.upper.grow C.gap) C.gap where
  inv := T.base.inv
  lapse _ hp := (T.base.lapse _ (C.wide_bulk C.gap_h hp)).2
  spin := hd.left_spin
  equiv := sol.equiv
  scri e := (C.seam_ne e).elim
  corner e := (C.seam_ne e).elim
  thick _ _ hp lo := (sol.onSet _ ⟨hp.1, ⟨hp.2.1.1, C.thin lo⟩, hp.2.2⟩).move rfl rfl

lemma reference :
    Problem.Reference n T.K C.upper (reroute T T.R T.s) T.s where
  cd x hx := (T.base.cd x ⟨T.base.subset hx.1,
      T.B.subset_grow T.pos.le (C.upper_sub hx.2)⟩).of_le (by exact_mod_cast C.le)
  fence y hy := by
    refine ⟨fun p hp => T.base.clear y hy p (C.upper_sub hp), fun _ p hp e => ?_⟩
    have d : deriv C.upper.bot p.v = deriv C.f p.v := deriv_sub_const ..
    rw [d]
    exact C.fast y hy p (C.base ⟨hp, e⟩)
  margin := by
    refine ⟨C.gap, C.pos, ?_⟩
    filter_upwards [T.nearU] with y hy
    have lo := (T.base.sol y hy).of_le (show (n : ℕ∞ω) ≤ T.n by exact_mod_cast C.le)
    have sol := redirect (B := C.upper.grow C.gap) lo rfl (C.wide_bulk C.gap_h)
    exact ⟨C.works T.base.ref (sol.mono rfl rfl (C.in_upper ⟨C.pos.le, C.gap_h⟩)),
      sol, fun _ => rfl⟩

abbrev problem (i : ℕ) := reroute T (T.D i) (C.u i)

lemma converges :
    Problem.Converges n atTop T.K C.upper C.problem (reroute T T.R T.s) where
  e _ _ := .of_forall fun _ => contDiffAt_const.tendsCAt
  l z hz := by
    have h := (T.base.lapse _ (T.B.subset_grow T.pos.le (C.upper_sub hz.2))).1
    filter_upwards [continuousAt_snd.eventually (h.eventually (by simp))] with x hx
    exact (hx.of_le (by exact_mod_cast C.le)).fun_comp x contDiffAt_snd |>.tendsCAt
  left z hz := by
    have h := T.base.left _ ⟨⟨C.upper_sub hz.2.1, hz.2.2⟩, C.deep hz.2.1⟩
    filter_upwards [continuousAt_snd.eventually h] with x hx
    exact contDiffAt_snd.tendsCAt.andThen (hx.of_le (by exact_mod_cast C.le))
  bot z hz := C.strong z ⟨hz.1, C.sub (C.base hz.2), C.deep hz.2.1⟩

/-- Solution on the upper box (and on the cove). -/
structure Done (k : ℕ) (r : ℝ) (e : Y → Pt → State) (i : ℕ) (y : Y) : Prop where
  holds : T.Holds n C.h C.f (T.D i) (C.u i) y
  cd : ∀ p ∈ (C.upper.grow r).set, ContDiffAt ℝ k (uncurry e) (y, p)
  sol : (C.problem i y).Solves k (C.upper.grow r) (e y)

lemma solve [FiniteDimensional ℝ Y] (can : Problem.CanSolve k n) :
    ∃ e : ℕ → Y → Pt → State,
      StrongNear k atTop (fun i => uncurry (e i)) (uncurry T.s) (T.K ×ˢ C.upper.set) ∧
      ∃ r ∈ Ioc 0 C.h, (C.upper.grow r).Good ∧
        ∀ᶠ z in atTop ×ˢ 𝓝ˢ T.K, C.Done k r (e z.1) z.1 z.2 := by
  obtain ⟨e, t, d, pos, s⟩ := can T.base.compact C.geom C.reference C.converges
    ⟨C.gap, C.pos, by
      filter_upwards [C.valid, tendsto_fst.eventually T.base.perturb] with z h hd
      exact C.works hd (redirect h.sol rfl (C.in_cove C.gap_h))⟩
  obtain ⟨r, hr, a, b, g, c⟩ :=
    (eventually_mem_nhdsWithin.and ((small_lt C.cover.band.1).and ((small_lt pos).and
      (C.geom.grow.and (t.fatten_cd T.base.compact C.geom.tidy
        (s.mono fun _ h => h.equiv.radialSpin)))))).exists
  change 0 < r at hr
  refine ⟨e, t, r, ⟨hr, a.le⟩, g, ?_⟩
  filter_upwards [s, c, C.valid] with z sol cd h
  exact ⟨h, fun _ hp => cd _ (C.upper.grow_subset_fatten hr.le hp), sol.shrink b.le⟩

/-! ### Gluing -/

def glue (i : ℕ) (e : Y → Pt → State) (y : Y) (p : Pt) :=
  mix (C.ratio p) (C.u i y p) (e y p)

variable [GoursatAPI]

namespace Done
variable {C} {i : ℕ} {e : Y → Pt → State}
  (hr : r ∈ Ioc 0 C.h) (hk : 2 ≤ k) (kn : k ≤ n)
  (h : C.Done k r e i y)

include h hr kn

omit [GoursatAPI] in
lemma smooth (hp : p ∈ (T.B.grow r).set) :
    ContDiffAt ℝ k (uncurry (C.glue i e)) (y, p) := by
  have hv := C.span hr.2 hp.1
  exact mix.cd (n := k) (x := fun z => C.ratio z.2) (a := uncurry (C.u i)) (b := uncurry e)
    (C.joint k (z := (y, p)) hv)
    (fun lo => (h.holds.cd p ⟨hv, ⟨hp.2.1.1, C.below lo⟩, hp.2.2⟩).of_le (by exact_mod_cast kn))
    (fun hi => h.cd p ⟨hp.1, ⟨C.high hi, hp.2.1.2⟩, hp.2.2⟩)

include hk

lemma agree : EqOn (C.u i y) (e y) (C.overlap r).set := by
  have d := Ioc_subset_Icc_self hr
  have a := C.in_cove hr.2
  have b := C.in_upper d
  have low : (C.problem i y).Solves n (C.overlap r) (C.u i y) :=
    redirect h.holds.sol rfl a
  have high : (C.problem i y).Solves k (C.overlap r) (e y) :=
    h.sol.mono rfl rfl b
  exact GoursatAPI.unique (P := C.problem i y) (C.overlap_good d)
    (fun _ hp => (T.base.lapse _ (C.bulk (a hp))).1.of_le (by exact_mod_cast T.two))
    (fun _ hp w => (h.holds.clear _ (a hp) w).le)
    (low.of_le (by exact_mod_cast hk.trans kn)) (high.of_le (by exact_mod_cast hk))

lemma glued : EqOn (C.glue i e y) (e y) (C.upper.grow r).set := by
  intro p hp
  exact mix.eq (fun lo => h.agree hr hk kn
    ⟨hp.1, ⟨hp.2.1.1, C.below lo⟩, hp.2.2⟩) (fun _ => rfl)

lemma solves (g : (C.upper.grow r).Good) :
    ((T.D i).problem T.l y).Solves k (T.B.grow r) (C.glue i e y) := by
  have c p hp : ContDiffAt ℝ k (C.glue i e y) p :=
    (h.smooth hr kn hp).fun_comp p (contDiffAt_const.prodMk contDiffAt_id)
  refine ⟨mix.spin (fun _ _ _ _ => rfl) h.holds.sol.equiv h.sol.equiv, c, ?_⟩
  intro p hp
  rcases lt_or_ge (C.ratio p) (1 / 2) with lo | hi
  · have v := C.span hr.2 hp.1
    have b := h.holds.sol.onSet p ⟨v, ⟨hp.2.1.1, C.below (lo.le.trans (by norm_num))⟩, hp.2.2⟩
    have eq : C.u i y =ᶠ[𝓝 p] C.glue i e y :=
      ((C.cd_ratio v).continuousAt.eventually (gt_mem_nhds lo)).mono
        fun _ lt => (mix.low lt.le _ _).symm
    exact ⟨b.full.congr eq .rfl,
      fun w => by rw [← eq.self_of_nhds]; exact b.left w,
      fun w => eq.self_of_nhds.symm.trans (b.bot w)⟩
  · have a : p ∈ (C.upper.grow r).set := ⟨hp.1, ⟨C.high hi, hp.2.1.2⟩, hp.2.2⟩
    have b := h.sol.onSet p a
    have eq := h.glued hr hk kn
    have ck : (1 : ℕ∞ω) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    have cn : (1 : ℕ∞ω) ≤ T.n := ck.trans (by exact_mod_cast kn.trans C.le)
    exact ⟨g.full_box a
        (((T.base.lapse _ (C.wide_bulk hr.2 a)).1.of_le cn).differentiableAt one_ne_zero)
        ((h.sol.cd p a).of_le ck) ((c p hp).of_le ck) b.full
        (.of_forall fun _ hp => (eq hp).symm),
      fun v => by rw [eq a]; exact b.left v,
      fun w => ((C.above hr.2 a).ne' w).elim⟩

end Done

/-! ## Conclusion -/

include C in
lemma finish [FiniteDimensional ℝ Y] (hk : 2 ≤ k) (kn : k + 1 ≤ n) (can : Problem.CanSolve k n) :
    ∃ u, Progress k T.K T.B T.l T.D T.s u := by
  obtain ⟨e, t, r, hr, g, done⟩ := C.solve can
  let u i := C.glue i (e i)
  have le : k ≤ n := Nat.le_of_succ_le kn
  have pos : StrongNear k atTop (fun i => uncurry (u i)) (uncurry T.s)
      (T.K ×ˢ {p ∈ T.B.set | 0 < p.w}) := by
    intro z hz
    have p := hz.2.1
    have v := C.time p.1
    refine mix.strong_same (n := k) (f := fun i => uncurry (C.u i)) (g := fun i => uncurry (e i))
      ((C.joint k (z := z) v).eventually (by simp)) (fun lo => ?_) (fun hi => ?_)
    · exact (C.strong z ⟨hz.1, C.sub ⟨v, ⟨p.2.1.1, C.below lo⟩, p.2.2⟩, hz.2.2⟩).mono
        fun _ h => h.of_le (by exact_mod_cast le)
    · exact t z ⟨hz.1, p.1, ⟨C.high hi, p.2.1.2⟩, p.2.2⟩
  refine ⟨u, ?_, pos, T.power, T.power_pos, T.even_power, ?_⟩
  · have cm := clear_margin (s := T.s) (u := u) T.base.compact T.good T.base.inv
      (done.mono fun _ h => (h.solves hr hk le g).equiv)
      T.base.clear (by
        intro z hz
        have p := hz.2.1
        have b := T.B.subset_grow T.pos.le p
        have w := (T.good.depth _ p.1).trans_eq hz.2.2.symm
        exact ⟨(T.base.lapse _ b).1.continuousAt,
          ((T.base.sol _ (T.base.subset hz.1)).onSet _ b).full.good,
          (pos z ⟨hz.1, p, w⟩).self_of_nhds.tendsto⟩)
    obtain ⟨d, hd, lt, hc⟩ := (eventually_mem_nhdsWithin.and ((small_lt hr.1).and cm)).exists
    refine ⟨d, hd, ?_⟩
    filter_upwards [done, hc] with z h c
    exact ⟨fun _ hp => h.smooth hr le (T.B.grow_mono lt.le hp),
      (h.solves hr hk le g).shrink lt.le, fun _ he => (c.shrink he.2).clear_grow he.1⟩
  · intro z hz
    have p := hz.2.1
    have c : ContDiffAt ℝ k (fun x => (x.1, x.2.power T.power)) z :=
      contDiffAt_fst.prodMk ((power_cd _).contDiffAt.fun_comp _ contDiffAt_snd)
    rcases eq_or_ne z.2.w 0 with w | w
    · have t' := C.conormal (by omega) kn (le.trans C.le) hz.1 ⟨hz.2.2, p.1.2⟩ w p.2.2
      have v := C.time p.1
      have lo : C.ratio (z.2.power T.power) < 1 / 2 := by
        by_contra! hi
        have lt : 0 < (z.2.power T.power).w := (C.seam_pos v).trans_le (C.high hi)
        rw [Pt.power_w, w, zero_pow T.power_pos.ne'] at lt
        exact lt.false
      refine t'.congr ?_ .rfl
      filter_upwards [tendsto_snd.eventually (c.snd.continuousAt.eventually
        ((C.cd_ratio v).continuousAt.eventually (gt_mem_nhds lo)))]
        with x l using (mix.low l.le _ _).symm
    · have wp : 0 < (z.2.power T.power).w := lt_of_le_of_ne p.2.1.1 (pow_ne_zero _ w).symm
      exact c.tendsCAt.andThen (pos (z.1, z.2.power T.power) ⟨hz.1, p, wp⟩).self_of_nhds

end Port

lemma weaken {j : ℕ} {u} (h : Progress k T.K T.B T.l T.D T.s u) (le : j ≤ k) :
    Progress j T.K T.B T.l T.D T.s u := by
  have jk : (j : ℕ∞ω) ≤ k := by exact_mod_cast le
  obtain ⟨d, hd, s⟩ := h.solves
  obtain ⟨m, pos, ev, t⟩ := h.power
  exact ⟨⟨d, hd, s.mono fun _ hi =>
    ⟨fun _ hp => (hi.1 _ hp).of_le jk, hi.2.1.of_le jk, hi.2.2⟩⟩,
    fun _ hp => (h.tends _ hp).mono fun _ hg => hg.of_le jk,
    m, pos, ev, fun _ hp => (t _ hp).of_le jk⟩

end Stage
open Stage

/-- Stability of AP solutions under perturbations of the data
which need only converge after a power pullback at the corner. -/
public theorem stability [SolveAPI]
    [GoursatAPI] (k : ℕ) : ∃ n, k + 2 ≤ n ∧
    ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
      {K U : Set Y} {B : Box} {δ : ℝ} {l : Pt → ℝ}
      {R : Deck Y} {D : ℕ → Deck Y} {s : Y → Pt → State},
    Scene n K U B δ l R D s → ∃ u, Progress k K B l D s u := by
  obtain ⟨n, hn, can⟩ := GoursatAPI.exists_order (k + 2)
  obtain ⟨m, hm, thin⟩ := GoursatAPI.thin n
  refine ⟨m + 41, by omega, ?_⟩
  intro Y _ _ _ K U B δ l R D s scene
  refine scene.reduce_to_stage (by omega) fun T le => ?_
  have two : 2 ≤ n := by omega
  obtain ⟨S⟩ := exists_surface (T := T) two (by omega) thin (by omega)
  obtain ⟨C⟩ := exists_cove S two
  obtain ⟨P⟩ := exists_port C (by omega)
  obtain ⟨u, h⟩ := P.finish (by omega) (by omega) can
  exact ⟨u, weaken h (by omega)⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Ram
