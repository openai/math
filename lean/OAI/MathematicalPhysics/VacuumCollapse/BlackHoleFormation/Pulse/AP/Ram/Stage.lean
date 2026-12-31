module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Ram.Prepare
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Law.Sound
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.ThinBox
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveSpin
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveResidual
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.BoxDensity
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemCongr
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Uniqueness
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Prep.PrepAxis

/-!
# Unramification and existence in a bay

Results: `exists_surface`, `exists_cove`. Here is the order:

* The ramified system is solved **uniformly** for perturbations,
  through a uniform positive thickness (see `exists_cover`).
* **Individually**, use ordinary Goursat theory on a much thinner
  slab. Pull back and invoke uniqueness for the ramified system.
* So our solution upstairs (reversed to positive depth) actually
  returns to finite regularity in ordinary coordinates up to scri.
  No uniform high-order ordinary derivative bound there is claimed or expected!
* Restore all equations on an outflow box of uniform thickness.

“Individually” means at each perturbation index; we can work through
a compact parameter set and get a jointly regular solution.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Ram.Stage

set_option autoImplicit false
noncomputable section

open Set Filter
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-!
## Unramification on a tiny slab

For fixed data a much narrower slab admits a true Goursat solution.
Compare upstairs with this solution. One can always fit the necessary
outflow box; moreover one only needs equality and not quantitative
estimates for this comparison.
-/

open Function (uncurry)
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable (T : Stage Y)

/-- A thin box, either in physical or ramified coordinates. -/
public abbrev bay (h : ℝ) (f : ℝ → ℝ) : Box := { T.slab h with top := f }

section

/-- The slab with another width. -/
abbrev strip (h w : ℝ) : Box := T.bay h (fun _ => w)

variable {T} {h : ℝ} {D : Deck Y} {k : ℕ}

lemma strip_mono {t u : ℝ} (le : t ≤ u) : (T.strip h t).set ⊆ (T.strip h u).set :=
  fun _ hp => ⟨hp.1, Icc_subset_Icc le_rfl le hp.2.1, hp.2.2⟩

lemma strip_sub {t : ℝ} (le : t ≤ h) : (T.strip h t).set ⊆ (T.slab h).set := strip_mono le

lemma works (hd : T.Valid D) {y} (hy : y ∈ T.U) (ε) :
    (D.problem T.l y).Works T.n T.bulk ε where
  inv := T.base.inv
  lapse p hp := (T.base.lapse _ hp).2
  spin := hd.left_spin
  equiv := hd.equiv y hy
  scri _ := hd.scri y hy
  thick ne := (ne rfl).elim
  corner _ := by
    refine ⟨D.corner, fun p hp => ?_⟩
    have v : p.v < T.a + T.δ := hp.1.2.trans_lt (lt_add_of_pos_right _ T.pos)
    have w : p.w < T.δ := hp.2.2.trans_lt T.pos
    have near : ∀ᶠ q in 𝓝 p, q ∈ T.bulk.quadrant → q ∈ T.square.set := by
      filter_upwards [continuousAt_fst.fst.eventually (gt_mem_nhds v),
        continuousAt_fst.snd.eventually (gt_mem_nhds w)]
        with _ v w h using ⟨⟨h.1, v.le⟩, ⟨h.2.1, w.le⟩, h.2.2⟩
    have s := hd.corner y hy
    have m := near.self_of_nhds (T.bulk.set_subset_quadrant hp.1.1)
    filter_upwards [near, (s.cd p m).eventually (by simp)]
      with q near c using ⟨c, fun h => (s.onSet q (near h)).move rfl rfl⟩

variable {K : Set Y}

/-- Ordinary solution on a possibly very narrow strip. -/
lemma tiny [FiniteDimensional ℝ Y] {n : ℕ}
    (can : Problem.CanThin k n) (le : n ≤ T.n)
    (hh : T.Band h) (hd : T.Valid D)
    (hK : IsCompact K) (sub : K ⊆ T.U) :
    ∃ t ∈ Ioc 0 h, ∃ s,
      Joint k s K (T.strip h t).set ∧
      ∀ y ∈ K, (D.problem T.l y).Solves k (T.strip h t) (s y) := by
  let B := T.strip h 0
  have cast := Nat.cast_le (α := ℕ∞ω) |>.mpr le
  have v : B.lo < B.hi := hh.good.time
  have into : B.set ⊆ T.bulk.set := (strip_sub hh.1.le).trans hh.sub
  have reg : Problem.ThinRegular n K B (D.problem T.l) := {
    e := fun _ _ => contDiffAt_const
    l := fun z hz => ((T.base.lapse _ (into hz.2)).1.of_le cast).comp z contDiffAt_snd
    left := fun z hz =>
      ((hd.left_cd _ ⟨into hz.2.1, hz.2.2⟩).of_le cast).comp z contDiffAt_snd
    bot := fun z hz => (hd.cd z ⟨sub hz.1, into hz.2.1, hz.2.2⟩).of_le cast }
  obtain ⟨r, hr, lt⟩ := exists_between hh.2
  let d := r - h
  have ins : (B.grow d).set ⊆ T.bulk.set := by
    have h' : T.Band r := ⟨hh.1.trans hr, lt⟩
    have hi : T.b + h + d = T.b + r := by rw [add_assoc, show d = r - h from rfl, add_sub_cancel]
    have wd : 0 + d ≤ r := by rw [zero_add]; exact sub_le_self _ hh.1.le
    exact fun _ hp => h'.sub ⟨Icc_subset_Icc le_rfl hi.le hp.1,
      Icc_subset_Icc le_rfl wd hp.2.1, hp.2.2⟩
  obtain ⟨f, s, g, _, cd, _, ε, hε, S⟩ := can hK v rfl rfl reg
    ⟨d, sub_pos.mpr hr, Eventually.mono (T.base.opened.mem_nhdsSet.mpr sub) fun y hy =>
      ((works hd hy d).mono (C := B.grow d) rfl rfl ins le_rfl).of_le cast⟩ hh.1
  obtain ⟨m, pos, small⟩ := g.top_lower rfl
  have inc : (T.strip h (min m h)).set ⊆ ({ B with top := f } : Box).set :=
    fun _ hp => ⟨hp.1, Icc_subset_Icc le_rfl ((min_le_left m h).trans (small _ hp.1)) hp.2.1, hp.2.2⟩
  exact ⟨_, ⟨lt_min pos hh.1, min_le_right m h⟩, s,
    fun z hz => cd z ⟨hz.1, inc hz.2⟩, fun y hy =>
    ((S.self_of_nhdsSet y hy).ungrow hε.le).mono rfl rfl inc⟩

variable {t : ℝ} {y : Y} {s : Pt → State}

lemma axis (hk : 2 ≤ k)
    (hd : T.Valid D) (hh : T.Band h) (ht : t ∈ Ioc 0 h) (hy : y ∈ T.U)
    (sol : (D.problem T.l y).Solves k (T.strip h t) s) :
    EqOn s D.corner (T.strip h t).axis := by
  let Ω := ({0} : Set Q)ᶜ
  have eq : (T.strip h t).axis = axisPart T.a 0 t Ω := by
    ext p
    exact ⟨fun hp => ⟨hp.2, hp.1.2.1, hp.1.2.2⟩, fun hp =>
      ⟨⟨⟨hp.1.ge, hp.1.le.trans hh.good.time.le⟩, hp.2.1, hp.2.2⟩, hp.1⟩⟩
  have cn : (2 : ℕ∞ω) ≤ T.n := by exact_mod_cast T.two
  have a := sol.of_le (show (2 : ℕ∞ω) ≤ k by exact_mod_cast hk)
  have b := (hd.corner _ hy).of_le cn
  have ta : axisPart T.a 0 t Ω ⊆ (T.strip h t).set := fun _ hp => (eq.ge hp).1
  have slab : axisPart T.a 0 t Ω ⊆ (T.slab h).set := ta.trans (strip_sub ht.2)
  have tb : axisPart T.a 0 t Ω ⊆ T.square.set :=
    fun _ hp => (hh.axis ⟨slab hp, hp.1⟩).1
  rw [eq]
  refine AP.Prep.Axis.unique_part (e := 1) (l := T.l) ht.1 isClosed_singleton.isOpen_compl
    (fun _ hp => (T.base.lapse _ (hh.sub (slab hp))).1.of_le cn)
    (fun _ hp => ⟨a.cd _ (ta hp), (a.onSet _ (ta hp)).full.axisAt⟩)
    (fun _ hp => ⟨b.cd _ (tb hp), (b.onSet _ (tb hp)).full.axisAt⟩)
    (fun _ hp => ((a.onSet _ (ta hp)).left hp.1).trans
      ((b.onSet _ (tb hp)).left hp.1).symm) ?_
  intro u hu
  have p : ((T.a, 0), u) ∈ axisPart T.a 0 t Ω := ⟨rfl, left_mem_Icc.mpr ht.1.le, hu⟩
  exact ((a.onSet _ (ta p)).bot rfl).trans ((b.onSet _ (tb p)).bot rfl).symm

variable {r : Y → Pt → State} {f : ℝ → ℝ}

def rate (T : Stage Y) (u : Pt → State) (p : Pt) :=
  (u p).depthRate (ram T.N p).w (T.l (ram T.N p)) / denom T.N

lemma fast {d : ℝ} {p : Pt} (sol : T.OnSheet k h D r y)
    (hp : p ∈ T.sheet h)
    (lt : d < p.w * rate T (r y) p) :
    (law T.N).Timely d (coeff T.N T.l p, r y p) := by
  have g := (mem_law_dom _).mp (sol.dom _ hp)
  unfold coeff
  rcases eq_or_ne p.w 0 with w | w
  · rw [w, zero_mul] at lt
    rw [ram_w, w] at g
    rw [w]
    exact timely_zero _ _ _ lt g
  · refine timely_of_speed _ _ _ _ w g ?_
    refine (mul_lt_mul_of_pos_left lt (sq_pos_of_ne_zero (weight_ne _ w))).trans_eq ?_
    rw [State.speed_eq, rate, ram_w, depth_factor]
    ring

/-- Uniqueness upstairs: the v-face agrees by ordinary Goursat
axis uniqueness and the other incoming face by construction.
Use an even thinner box with strict outflow. -/
lemma compare
    (hk : 2 ≤ k)
    (hd : T.Valid D) (hh : T.Band h) (ht : t ∈ Ioc 0 h) (hy : y ∈ T.U)
    (sol : (D.problem T.l y).Solves k (T.strip h t) s)
    (sh : T.OnSheet k h D r y)
    (good : (T.bay h f).Good)
    (sub : MapsTo (ram T.N) (T.bay h f).set (T.strip h t).set)
    (lt : ∀ p ∈ (T.bay h f).set, deriv f p.v < p.w * rate T (r y) p) :
    EqOn (r y) (pull T.N s) (T.bay h f).set := by
  have cd : ContinuousOn (deriv f) (Icc T.a (T.b + h)) :=
    fun _ hv => (good.tidy.deriv_cont hv).continuousWithinAt
  obtain ⟨v, _, d⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr good.time.le) cd
  have inc : (T.bay h f).set ⊆ T.sheet h := fun _ hp => strip_sub ht.2 (sub hp)
  have ck : 1 ≤ (k : ℕ∞ω) := by exact_mod_cast le_trans (by decide : 1 ≤ 2) hk
  have c := sol.of_le ck
  have g p hp := (mem_law_dom _).mp (sh.dom p hp)
  refine (sound T.N).unique_box (d := deriv f v) (a := coeff T.N T.l)
    good.tidy ?_ ?_ (fun _ hp => cd_pull _ (c.cd _ (sub hp)))
    (fun _ hp => fast sh (inc hp) ((d hp.1).trans_lt (lt _ hp)))
    (fun _ hp => (pull_dom _).mpr (sol.onSet _ (sub hp)).full.good) ?_
    (fun _ hp _ => boundary_v _ _ _ _ (g _ (inc hp)).1) ?_ ?_ ?_
  · intro p hp
    have one : 1 ≤ (T.n : ℕ∞ω) := by exact_mod_cast le_trans (by decide : 1 ≤ 2) T.two
    exact contDiffAt_fst.snd.prodMk
      (((T.base.lapse _ (hh.sub (inc hp))).1.of_le one).fun_comp p (cd_ram _).contDiffAt)
  · intro p hp
    exact ((sh.cd _ (inc hp)).of_le ck).fun_comp p (contDiffAt_const.prodMk contDiffAt_id)
  · intro p hi
    have hp := interior_subset hi
    have diff := (c.cd _ (sub hp)).differentiableAt one_ne_zero
    have red : ReducedAt 1 T.l s (ram T.N p) :=
      (sol.onSet _ (sub hp)).full.reduced diff
    rw [pull_resid _ diff, red.res, map_zero, smul_zero]
    exact sh.res p (inc hp)
  · intro p hp _ e
    rcases eq_or_ne e 0 with rfl | ne
    · rw [map_zero]
    · exact ((fast sh (inc hp) (lt _ hp)).2 e ne).le
  · intro p hp
    rw [sh.axis _ (inc hp.1) hp.2, pull, pull,
      axis hk hd hh ht hy sol ⟨sub hp.1, hp.2⟩]
  · intro p hp
    have w : (ram T.N p).w = 0 := by rw [ram_w, show p.w = 0 from hp.2, depth_zero]
    rw [sh.bot _ (inc hp.1) hp.2, pull, pull, (sol.onSet _ (sub hp.1)).bot w]
    rfl

lemma choose_top (hh : T.Band h) (hK : IsCompact K)
    (sol : ∀ᶠ y in 𝓝ˢ K, T.OnSheet k h D r y) (ht : 0 < t) :
    ∃ g : ℝ → ℝ, (T.bay h g).Good ∧
      MapsTo (ram T.N) (T.bay h g).set (T.strip h t).set ∧
      ∀ y ∈ K, ∀ p ∈ (T.bay h g).set, deriv g p.v < p.w * rate T (r y) p := by
  let B := T.strip h 0
  let c y := rate T (r y)
  have rad : ∀ᶠ y in 𝓝ˢ K, RadialSpin (c y) := by
    filter_upwards [sol] with y hy p hp a ha
    have l : T.l (ram T.N (p.turn a)) = T.l (ram T.N p) :=
      T.base.inv.radialSpin (ram T.N p) hp a ha
    unfold c rate
    rw [hy.spin.radialSpin p hp a ha, l]; rfl
  have cont : ∀ z ∈ K ×ˢ B.set, ContinuousAt (uncurry c) z := by
    intro z hz
    have s := sol.self_of_nhdsSet _ hz.1
    have inc : z.2 ∈ T.sheet h := by
      change ram T.N z.2 ∈ (T.slab h).set
      rw [ram_fixed _ (hz.2.2.1.2.antisymm hz.2.2.1.1)]
      exact strip_sub hh.1.le hz.2
    have cr := ((cd_ram T.N (n := 0)).comp contDiff_snd).continuous.continuousAt (x := z)
    have cl := ((T.base.lapse _ (hh.sub inc)).1.continuousAt.comp (f := ram T.N ∘ Prod.snd) cr)
    have g := (mem_law_dom _).mp (s.dom _ inc)
    exact ((State.continuousAt_depthRate g).comp
      (f := fun z : Y × Pt => (r z.1 z.2, (ram T.N z.2).w, T.l (ram T.N z.2)))
      ((s.cd _ inc).continuousAt.prodMk (cr.fst.snd.prodMk cl))).div_const _
  have pos := (root_zero T.N).symm.trans_lt ((depth T.N).symm.strictMono ht)
  obtain ⟨g, d, hd, good, _, small, lt⟩ :=
    ThinBox.feasible (B := B) hK hh.good.time rfl rfl rad cont pos
  refine ⟨g, good, ?_, fun y hy p hp => lt.self_of_nhdsSet _ hy p
    ((T.bay h g).subset_grow hd.1.le hp)⟩
  intro p hp
  have s := small _ (Icc_subset_Icc le_rfl (le_add_of_nonneg_right hd.1.le) hp.1)
  refine ⟨hp.1, ⟨(depth_zero T.N).ge.trans ((depth T.N).monotone hp.2.1.1), ?_⟩, hp.2.2⟩
  exact (depth T.N).le_symm_apply.mp (hp.2.1.2.trans ((le_add_of_nonneg_right hd.1.le).trans s.le))

/-- Agreement, up to the scri boundary in ramified variables.
This is what allows returning to the original variables in spite of
the weight degeneracy there. -/
lemma tiny_agreement [FiniteDimensional ℝ Y] {n : ℕ}
    (hk : 2 ≤ k) (can : Problem.CanThin k n) (le : n ≤ T.n)
    (hh : T.Band h) (hd : T.Valid D)
    (hK : IsCompact K) (sub : K ⊆ T.U)
    (sol : ∀ᶠ y in 𝓝ˢ K, T.OnSheet k h D r y) :
    ∃ t ∈ Ioc 0 h, ∃ s, Joint k s K (T.strip h t).set ∧
      ∀ y ∈ K, (D.problem T.l y).Solves k (T.strip h t) (s y) ∧
        ∀ p, ram T.N p ∈ (T.strip h t).set → r y p = pull T.N (s y) p := by
  obtain ⟨t, ht, s, cd, S⟩ := tiny can le hh hd hK sub
  obtain ⟨g, good, inc, lt⟩ := choose_top hh hK sol ht.1
  obtain ⟨m, pos, small⟩ := good.top_lower rfl
  let u := min t (depth T.N m)
  have ut : u ≤ t := min_le_left ..
  have pu : 0 < u := lt_min ht.1
    ((depth_zero T.N).symm.trans_lt ((depth T.N).strictMono pos))
  refine ⟨u, ⟨pu, ut.trans ht.2⟩, s, fun z hz => cd z ⟨hz.1, strip_mono ut hz.2⟩, ?_⟩
  intro y hy
  refine ⟨(S _ hy).mono rfl rfl (strip_mono ut), fun p hp => compare hk hd hh ht (sub hy)
    (S _ hy) (sol.self_of_nhdsSet _ hy) good inc (lt _ hy) ?_⟩
  have pw := (depth T.N).le_iff_le.mp (hp.2.1.2.trans (min_le_right _ _))
  exact ⟨hp.1, ⟨(depth T.N).le_iff_le.mp ((depth_zero T.N).le.trans hp.2.1.1),
    pw.trans (small _ hp.1)⟩, hp.2.2⟩

end

/-!
## Return to the ordinary chart

The formula undoing the ramification is used at positive depth.
Extend at zero by the individual narrow-square solution. Outside
the quadrant we can interpolate to arrange regularity and strong
convergence at positive depth, since the transition is on a scale
shrinking to zero.
-/

section
open SmoothBranching.Extensions

/-! ### Congruence on boxes -/

section
variable {B : Box} {s u : Pt → State} {l : Pt → ℝ} {e : ℝ} {p : Pt}

lemma reduced_box (good : B.Good) (hp : p ∈ B.set)
    (cs : ContDiffAt ℝ 1 s p) (cu : ContDiffAt ℝ 1 u p)
    (sol : ReducedAt e l s p)
    (eq : ∀ᶠ q in 𝓝 p, q ∈ B.set → s q = u q) :
    ReducedAt e l u p where
  good := by rw [← eq.self_of_nhds hp]; exact sol.good
  res := by
    unfold apRes Law.resid
    rw [← eq.self_of_nhds hp, ← good.fd_box hp cs cu eq]
    exact sol.res

end

/-! ### Lifts -/

/-- Return of a solution upstairs to ordinary coordinates. -/
public structure Lift (k : ℕ) (h : ℝ) (D : Deck Y) (r u : Y → Pt → State) (y : Y) : Prop where
  spin : IsEquiv (u y)
  cd : ∀ p ∈ (T.slab h).set, ContDiffAt ℝ k (uncurry u) (y, p)
  pull_eq : ∀ p ∈ T.sheet h, pull T.N (u y) p = r y p
  bot : ∀ p ∈ (T.slab h).set, p.w = 0 → u y p = D.bot y p ∧ FullAt 1 T.l (u y) p

variable {T} {k : ℕ} {h : ℝ} {p : Pt}

section
variable {D : Deck Y}
    {r u s : Y → Pt → State} {y : Y}

lemma Lift.point (l : T.Lift k h D r u y) (hp : p ∈ (T.slab h).set) :
    ContDiffAt ℝ k (u y) p :=
  (l.cd p hp).fun_comp p (contDiffAt_const.prodMk contDiffAt_id)

lemma Lift.push_eq (l : T.Lift k h D r u y) (hp : p ∈ (T.slab h).set)
    (hw : p.w ≠ 0) : push T.N (r y) p = u y p := by
  rw [push, ← l.pull_eq _ (back_mem hp)]
  exact push_pull _ _ hw

lemma Lift.axis (l : T.Lift k h D r u y) (hd : T.Valid D) (hy : y ∈ T.U)
    (hh : T.Band h) (sh : T.OnSheet k h D r y) :
    EqOn (u y) D.corner (T.slab h).axis := by
  intro p hp
  rcases eq_or_ne p.w 0 with w | w
  · rw [(l.bot _ hp.1 w).1]
    exact (((hd.corner y hy).onSet _ (hh.axis hp).1).bot w).symm
  · rw [← l.push_eq hp.1 w, push, sh.axis _ (back_mem hp.1) hp.2]
    exact push_pull _ _ w

lemma Lift.reduced (l : T.Lift k h D r u y) (hk : 2 ≤ k) (hh : T.Band h)
    (sh : T.OnSheet k h D r y) (hp : p ∈ (T.slab h).set) :
    ReducedAt 1 T.l (u y) p := by
  have ck : 1 ≤ (k : ℕ∞ω) := by exact_mod_cast le_trans (by decide : 1 ≤ 2) hk
  have cu := (l.point hp).of_le ck
  rcases eq_or_ne p.w 0 with w | w
  · exact (l.bot p hp w).2.reduced (cu.differentiableAt one_ne_zero)
  have b := back_mem hp
  have c : ContDiffAt ℝ 1 (r y) (back T.N p) :=
    ((sh.cd _ b).of_le ck).fun_comp _ (contDiffAt_const.prodMk contDiffAt_id)
  have red := push_reduced T.N (show (back T.N p).w ≠ 0 from root_ne _ w)
    c (sh.dom _ b) (sh.res _ b)
  rw [ram_back] at red
  exact reduced_box hh.good hp (cd_push _ w c) cu red
    ((continuousAt_fst.snd.eventually_ne w).mono fun _ w h => l.push_eq h w)

/-! ### Gluing -/

lemma push_joint (hw : p.w ≠ 0)
    (c : ContDiffAt ℝ k (uncurry r) (y, back T.N p)) :
    ContDiffAt ℝ k (fun z : Y × Pt => push T.N (r z.1) z.2) (y, p) := by
  have b := (cd_back T.N (n := k) hw).fun_comp (y, p) contDiffAt_snd
  exact (cd_scale.contDiffAt.fun_comp _
    (((cd_weight T.N).contDiffAt.fun_comp _ b.fst.snd).inv
      (weight_ne T.N (root_ne _ hw)))).clm_apply (c.fun_comp (y, p) (contDiffAt_fst.prodMk b))

lemma extend {K : Set Y} {t ε : ℝ}
    (sh : ∀ y ∈ K, T.OnSheet k h D r y)
    (ht : 0 < t) (he : 0 < ε)
    (cs : Joint k s K (T.strip h t).set)
    (sol : ∀ y ∈ K, (D.problem T.l y).Solves k (T.strip h t) (s y) ∧
        ∀ p, ram T.N p ∈ (T.strip h t).set → r y p = pull T.N (s y) p) :
    ∃ u, (∀ y ∈ K, T.Lift k h D r u y) ∧
      (∀ y p, ε ≤ p.w → push T.N (r y) p = u y p) := by
  let a := min ε t
  have pos : 0 < a := lt_min he ht
  let x (p : Pt) := p.w / a
  have left {p} (hp : p ∈ (T.slab h).set) (lo : x p ≤ 1) : p ∈ (T.strip h t).set :=
    ⟨hp.1, ⟨hp.2.1.1, ((div_le_one pos).mp lo).trans (min_le_right _ _)⟩, hp.2.2⟩
  have right {p} (hi : 1 / 2 ≤ x p) : p.w ≠ 0 :=
    ((mul_pos (by norm_num : (0 : ℝ) < 1 / 2) pos).trans_le ((le_div_iff₀ pos).mp hi)).ne'
  refine ⟨fun y p => mix (x p) (s y p) (push T.N (r y) p), ?_,
    fun y p hi => (mix.high ((one_le_div pos).mpr ((min_le_left _ _).trans hi)) _ _).symm⟩
  intro y hy
  have c := sh y hy
  obtain ⟨S, eq⟩ := sol y hy
  refine ⟨mix.spin (fun _ _ _ _ => rfl) S.equiv (spin_push _ c.spin), ?_, ?_, ?_⟩
  · intro p hp
    exact mix.cd (n := k) (x := fun z => x z.2) (a := uncurry s)
      (b := fun z => push T.N (r z.1) z.2)
      (contDiffAt_snd.fst.snd.div_const a)
      (fun lo => cs (y, p) ⟨hy, left hp lo⟩)
      (fun hi => push_joint (right hi) (c.cd _ (back_mem hp)))
  · intro p hp
    unfold pull
    rw [mix.map]
    apply mix.eq
    · exact fun lo => (eq p (left hp lo)).symm
    · intro hi
      exact pull_push _ _ (fun w => right hi (by rw [ram_fixed _ w, w]))
  · intro p hp w
    have xp : x p < 1 / 2 := by simp [x, w]
    have sp := S.onSet p (left hp (xp.le.trans (by norm_num)))
    exact ⟨(mix.low xp.le _ _).trans (sp.bot w),
      sp.full.congr (((continuousAt_fst.snd.div_const a).eventually
        (gt_mem_nhds xp)).mono fun _ h => (mix.low h.le _ _).symm) EventuallyEq.rfl⟩

end

variable (T)

/-- The unramified solution, on a common slab. -/
public structure Surface (k : ℕ) where
  h : ℝ
  r : ℕ → Y → Pt → State
  u : ℕ → Y → Pt → State
  cover : T.Cover k h r
  lifts : ∀ᶠ z in atTop ×ˢ 𝓝ˢ T.K, T.Lift k h (T.D z.1) (r z.1) (u z.1) z.2
  strong : StrongNear k atTop (fun i => uncurry (u i)) (uncurry T.s)
    (T.K ×ˢ {p ∈ (T.slab h).set | 0 < p.w})

variable {T} {r u : ℕ → Y → Pt → State}

lemma back_pos (T : Stage Y) (w : 0 < p.w) : 0 < (back T.N p).w :=
  (root_zero _).symm.trans_lt ((depth _).symm.strictMono w)

lemma push_model (T : Stage Y) {y : Y} (w : 0 < p.w) :
    push T.N (T.model y) p = T.s y p := by
  rw [push, model, double_eq (T.back_pos w).le]
  exact push_pull _ _ w.ne'

lemma return_strong (c : T.Cover k h r) {ε : ℕ → ℝ} (lim : Tendsto ε atTop (𝓝 0))
    (eq : ∀ᶠ i in atTop, ∀ y p, ε i ≤ p.w → push T.N (r i y) p = u i y p) :
    StrongNear k atTop (fun i => uncurry (u i)) (uncurry T.s)
      (T.K ×ˢ {p ∈ (T.slab h).set | 0 < p.w}) := by
  intro z hz
  have near := c.strong (z.1, back T.N z.2) ⟨hz.1, back_mem hz.2.1⟩
  have b (x : Y × Pt) (hw : 0 < x.2.w) :
      ContDiffAt ℝ k (fun z : Y × Pt => (z.1, back T.N z.2)) x :=
    contDiffAt_fst.prodMk ((cd_back T.N hw.ne').comp _ contDiffAt_snd)
  filter_upwards [continuousAt_snd.fst.snd.eventually (lt_mem_nhds hz.2.2),
    (b z hz.2.2).continuousAt.eventually near] with x hw cx
  have s := (b x hw).tendsCAt.andThen cx
  have t : ContDiffAt ℝ k (fun z : Y × Pt => scale (weight T.N (back T.N z.2).w)⁻¹) x :=
    cd_scale.contDiffAt.fun_comp _
      (((cd_weight T.N).contDiffAt.fun_comp _ (b x hw).snd.fst.snd).inv
        (weight_ne _ (T.back_pos hw).ne'))
  have w : ContinuousAt (fun z : Y × Pt => z.2.w) x := continuousAt_snd.fst.snd
  refine (t.tendsCAt.clm_apply s).congr ?_
    ((w.eventually (lt_mem_nhds hw)).mono fun _ h => T.push_model h)
  filter_upwards [tendsto_fst.eventually eq, (lim.comp tendsto_fst).eventually_lt
    (w.tendsto.comp tendsto_snd) hw] with _ e h using e _ _ h.le

public lemma exists_surface [SolveAPI] [FiniteDimensional ℝ Y]
    {n : ℕ} (hk : 2 ≤ k) (le : k + 40 < T.n)
    (can : Problem.CanThin k n) (ne : n ≤ T.n) :
    Nonempty (T.Surface k) := by
  have := FiniteDimensional.proper ℝ Y
  obtain ⟨h, r, c⟩ := T.exists_cover le
  obtain ⟨V, o, sub, sh⟩ := parameter_margin c.valid
  obtain ⟨K, hK, inc, both⟩ := exists_compact_between T.base.compact (o.inter T.base.opened)
    (subset_inter sub T.base.subset)
  let ε (i : ℕ) := 1 / ((i : ℝ) + 1)
  have ext : ∀ᶠ i in atTop, ∃ u,
      (∀ y ∈ K, T.Lift k h (T.D i) (r i) u y) ∧
      ∀ y p, ε i ≤ p.w → push T.N (r i y) p = u y p := by
    filter_upwards [sh, T.base.perturb] with i sh hd
    have near : ∀ᶠ y in 𝓝ˢ K, T.OnSheet k h (T.D i) (r i) y :=
      Eventually.mono (o.mem_nhdsSet.mpr (both.trans inter_subset_left)) sh
    obtain ⟨t, ht, s, cd, sol⟩ := tiny_agreement hk can ne c.band hd hK
      (both.trans inter_subset_right) near
    exact extend near.self_of_nhdsSet ht.1 (by unfold ε; positivity) cd sol
  obtain ⟨u, hu⟩ := ext.choice
  refine ⟨h, r, u, c, ?_, return_strong c tendsto_one_div_add_atTop_nhds_zero_nat
    (hu.mono fun _ h => h.2)⟩
  filter_upwards [tendsto_fst.eventually hu, tendsto_snd.eventually
    (isOpen_interior.mem_nhdsSet.mpr inc)]
    with z h mem using h.1 _ (interior_subset mem)

end

/-!
## Restoring all equations near scri

In a slab, cut out a smaller slab ("bay") with outflow top. First
prove that the reduced solution agrees entirely with the corner
germ for an initial time interval of uniform length. With both
incoming faces thus controlled the subsidiary uniqueness theorem
gives the full AP system in the bay.
-/

@[expose] public section

variable {T} {k : ℕ} {h : ℝ} {f : ℝ → ℝ}

section

variable {D : Deck Y} {y : Y}

structure Holds (T : Stage Y) (k : ℕ) (h : ℝ) (f : ℝ → ℝ) (D : Deck Y)
    (u : Y → Pt → State) (y : Y) : Prop where
  cd : ∀ p ∈ (T.bay h f).set, ContDiffAt ℝ k (uncurry u) (y, p)
  sol : (D.problem T.l y).Solves k (T.bay h f) (u y)
  initial : ∀ p ∈ (T.bay h f).set, p.v ≤ T.a + T.δ → u y p = D.corner p
  clear : Clear T.l (u y) (T.bay h f)

variable {u r : Y → Pt → State}

private lemma restore (hk : 2 ≤ k)
    (hh : T.Band h) (good : (T.bay h f).Good)
    (sub : (T.bay h f).set ⊆ (T.slab h).set)
    (hd : T.Valid D) (hy : y ∈ T.U)
    (sh : T.OnSheet k h D r y) (lift : T.Lift k h D r u y)
    (clear : Clear T.l (u y) (T.bay h f)) :
    T.Holds k h f D u y := by
  let A := T.bay h f
  let B := { A with hi := T.a + T.δ }
  have cap : T.a + T.δ ≤ T.b + h := T.slack.le.trans (le_add_of_nonneg_right hh.1.le)
  have time : Icc B.lo B.hi ⊆ Icc A.lo A.hi := Icc_subset_Icc le_rfl cap
  have b : B.Good := ⟨lt_add_of_pos_right _ T.pos, fun _ hv => good.depth _ (time hv),
    fun _ hv => good.cd_bot _ (time hv), fun _ hv => good.cd_top _ (time hv)⟩
  have inc : B.set ⊆ A.set := fun _ hp => ⟨time hp.1, hp.2⟩
  have sq : B.set ⊆ T.square.set :=
    fun _ hp => ⟨hp.1, Icc_subset_Icc le_rfl hh.2.le (sub (inc hp)).2.1, hp.2.2⟩
  have order : (2 : ℕ∞ω) ≤ T.n := by exact_mod_cast T.two
  have ck : (2 : ℕ∞ω) ≤ k := by exact_mod_cast hk
  have one : (1 : ℕ∞ω) ≤ 2 := by decide
  have l p hp := (T.base.lapse p (hh.sub (sub hp))).1.of_le order
  have c p hp := (lift.point (p := p) (sub hp)).of_le ck
  have red p hp := lift.reduced (p := p) hk hh sh (sub hp)
  have cor := (hd.corner y hy).of_le order
  have c₁ p hp := (cor.cd p (sq hp)).of_le one
  have axis : EqOn (u y) D.corner A.axis :=
    fun _ hp => lift.axis hd hy hh sh ⟨sub hp.1, hp.2⟩
  have eq : EqOn (u y) D.corner B.set :=
    Uniqueness.unique_box (e := 1) b.tidy
      (fun _ hp => (l _ (inc hp)).of_le one)
      (fun _ hp => (c _ (inc hp)).of_le one)
      c₁ (fun _ hp => red _ (inc hp))
      (fun _ hp => (cor.onSet _ (sq hp)).full.reduced
        ((c₁ _ hp).differentiableAt one_ne_zero))
      (fun _ hp e => (clear _ (inc hp) e).le)
      (fun _ hp => axis ⟨inc hp.1, hp.2⟩)
      (fun _ hp => (lift.bot _ (sub (inc hp.1)) hp.2).1.trans
        ((cor.onSet _ (sq hp.1)).bot hp.2).symm)
  have faxis : ∀ p ∈ A.axis, FullAt 1 T.l (u y) p := by
    intro p hp
    have pb : p ∈ B.set := ⟨⟨hp.2.ge, hp.2.le.trans b.time.le⟩, hp.1.2⟩
    exact b.full_box pb ((l _ hp.1).differentiableAt (by decide)) (c₁ _ pb) ((c _ hp.1).of_le one)
      (cor.onSet _ (sq pb)).full (.of_forall fun _ hp => (eq hp).symm)
  have full := Uniqueness.restore_box good.tidy good.time l c
    (fun _ hp => T.base.inv _ hp.2.2) (fun _ hp => lift.spin _ hp.2.2)
    (fun _ hp => (T.base.lapse _ (hh.sub (sub hp))).2) red
    (fun _ hp e => (clear _ hp e).le)
    (fun _ hp => (faxis _ hp).a) (fun _ hp => (lift.bot _ (sub hp.1) hp.2).2)
  refine ⟨fun _ hp => lift.cd _ (sub hp), ⟨lift.spin, fun _ hp => lift.point (sub hp), ?_⟩,
    fun _ hp v => eq ⟨⟨hp.1.1, v⟩, hp.2⟩, clear⟩
  intro p hp
  refine ⟨full _ hp, fun hv => ?_, fun w => (lift.bot _ (sub hp) w).1⟩
  rw [axis ⟨hp, hv⟩]
  exact (cor.onSet _ (hh.axis ⟨sub hp, hv⟩).1).left hv

end

variable (T)

/-- A surface with an outflow-top bay where all equations hold.
Later, to solve in the remainder, we want strict outflow also
at a seam a little below this top for the reference solution. -/
structure Cove (k : ℕ) extends Surface T k where
  f : ℝ → ℝ
  good : (T.bay h f).Good
  narrow : ∀ v ∈ Icc T.a (T.b + h), f v ≤ h
  fast : ∀ y ∈ T.K, ∀ p ∈ (T.bay h f).set,
    deriv f p.v < (T.s y p).speed p.w (T.l p)
  valid : ∀ᶠ z in atTop ×ˢ 𝓝ˢ T.K, T.Holds k h f (T.D z.1) (u z.1) z.2

variable {T}

private lemma bay_sub (narrow : ∀ v ∈ Icc T.a (T.b + h), f v ≤ h) :
    (T.bay h f).set ⊆ (T.slab h).set :=
  fun _ hp => ⟨hp.1, Icc_subset_Icc le_rfl (narrow _ hp.1) hp.2.1, hp.2.2⟩

lemma exists_cove (S : T.Surface k) (hk : 2 ≤ k) :
    Nonempty (T.Cove k) := by
  have band := S.cover.band
  let L := (T.slab S.h).baseBox
  have g y (hy : y ∈ T.K) p (hp : p ∈ T.bulk.set) :
      (T.s y p).Good p.w (T.l p) := ((T.base.sol y (T.base.subset hy)).onSet _ hp).full.good
  obtain ⟨f, d, hd, good, _, narrow, fast⟩ :=
    ThinBox.exists_top (B := L) (s := T.s) (l := fun _ => T.l)
      T.base.compact band.good.time rfl rfl
      (Eventually.mono T.nearU fun _ hy => ⟨T.base.inv, (T.base.sol _ hy).equiv⟩)
      (by
        intro z hz
        have hp : z.2 ∈ (T.slab S.h).base := by rw [← band.good.baseBox_set]; exact hz.2
        have b := band.sub hp.1
        exact ⟨(T.base.lapse _ b).1.continuousAt.comp (f := Prod.snd) continuousAt_snd,
          (T.base.cd z ⟨T.base.subset hz.1, b⟩).continuousAt, g _ hz.1 _ b⟩)
      band.1
  let B := T.bay S.h f
  have width v (hv : v ∈ Icc T.a (T.b + S.h)) : f v ≤ S.h :=
    (le_add_of_nonneg_right hd.1.le).trans
      (narrow _ (Icc_subset_Icc le_rfl (le_add_of_nonneg_right hd.1.le) hv)).le
  have sub := bay_sub width
  have speed y (hy : y ∈ T.K) p (hp : p ∈ B.set) :=
    fast.self_of_nhdsSet y hy p (B.subset_grow hd.1.le hp)
  obtain ⟨ε, pos, clear⟩ := (eventually_mem_nhdsWithin.and
    (clear_margin (B := B) (s := T.s) (u := S.u) T.base.compact good T.base.inv
      (S.lifts.mono fun _ l => l.spin)
      (fun _ hy _ hp _ => speed _ hy _ hp)
      (by
        intro z hz
        have hp := sub hz.2.1
        have w := (good.depth _ hp.1).trans_eq hz.2.2.symm
        exact ⟨(T.base.lapse _ (band.sub hp)).1.continuousAt, g _ hz.1 _ (band.sub hp),
          (S.strong _ ⟨hz.1, hp, w⟩).self_of_nhds.tendsto⟩))).exists
  change 0 < ε at pos
  refine ⟨S, f, good, width, speed, ?_⟩
  filter_upwards [tendsto_fst.eventually T.base.perturb, tendsto_snd.eventually T.nearU,
    S.cover.valid, S.lifts, clear] with z hd hy sh l c
    using restore hk band good sub hd hy sh l (c.clear pos.le)

namespace Cove

variable (C : T.Cove k)

abbrev basin := T.bay C.h C.f

lemma sub : C.basin.set ⊆ (T.slab C.h).set := bay_sub C.narrow

lemma bulk : C.basin.set ⊆ T.bulk.set := C.sub.trans C.cover.band.sub

end Cove

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Ram.Stage
