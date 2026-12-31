module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5.Rig
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EO
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- cell univ
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyCalculus
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyRegularity
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySolve
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Compare
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Cone

/-!
# E5: one-step solve

* `fly`: one-step solve near zero in the rigged model. Solve repeatedly
  with fixed sensor readings on a whole step. By positive delay the time
  through which the actual equation is enforced grows by a fixed amount
  on each update. Exact support in the supported case follows from interior
  comparison on the complementary region.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5.Rig

set_option autoImplicit false
set_option synthInstance.maxSize 512
open scoped Accelerate

@[expose] public section
noncomputable section

open Set Filter Topology ER Wave Cyl Cyl.Stow

variable {n : ℕ} {R : ℝ}
variable {bc : Boundary}
variable {m : ℕ} {a L : ℝ} {s₀ : Settings} {g₀ : TenF} (r : Rig m bc R a L s₀ g₀)

local notation "I" => (Icc a (a+L))
local notation "W" => (strip a (a+L))

/-! ## One solve on the whole slab

This is much like `cauchy_near_classical`; here we need the endpoint jet estimate,
but only homogeneous equation and zero reference.
-/

private def TubeOK (a L : ℝ) (n : ℕ) (μ M : ℝ) (Q : QEq IdS) : Prop :=
  ∀ x ∈ strip a (a+L), ∀ z, ‖z‖ ≤ μ → QBound n Q x z M

private theorem zeroJet (t x) : (ydata (0 : TenF) t).jet x = 0 := by
  rw [jet_ydata (u := (0 : TenF)) (differentiableAt_const _), first_zero]

private def low (Q : QEq IdS) : TenF := fun x => Q.low (x, 0)

private theorem zeroSol (Q : QEq IdS) : QSol n I Q (-low Q) 0 := by
  refine ⟨fun _ _ => CAt.const _, fun x _ => ?_, data_zero.symm ▸ YPath.zero⟩
  rw [qacc_zero]
  change _ = low Q x + -low Q x
  rw [add_neg_cancel]
  exact pds_zero _

/-- Uniform full-slab Cauchy solution near zero, including endpoint jet control. -/
private theorem solveTube (hn : 110 ≤ n) (hlt : a < a+L)
    {μ M : ℝ} (hμ : 0 < μ) (hM : a+L-a ≤ M) :
    ∃ D : ℝ, ∃ δ > 0, ∀ {Q : QEq IdS} {y : Datum} {ε},
      TubeOK a L n μ M Q → QPer I Q → YHas n y → ynorm n y ≤ ε →
      (∀ x ∈ W, JetBound (n-1) (low Q) x ε) → ε ≤ δ →
      ∃ w, QSol n I Q 0 w ∧ ydata w a = y ∧
        Light a L n (D*ε) w ∧ JetsBd (n-3 : ℕ) w W (D*ε) ∧
        (∀ x ∈ W, QBound n Q x (first w x) M) := by
  obtain ⟨C, _, δ₀, hd, solve⟩ := cauchy_near IdS n (by omega) μ M hμ
  obtain ⟨A, _, toField⟩ := bd_of_jetBound (Ten ℝ) (n-1)
  obtain ⟨B, _, classic⟩ := QSol.classical_small IdS (n := n) (by omega) M
  let J := max (C * max A 1) 1
  have hJ : 0 < J := lt_max_of_lt_right one_pos
  have hA' : 0 < max A 1 := lt_max_of_lt_right one_pos
  refine ⟨max J (B*J),
    min (δ₀ / max A 1) (1 / J), lt_min (div_pos hd hA') (one_div_pos.mpr hJ), ?_⟩
  intro Q y ε ht hp hy hb hl he
  have he0 := (ynorm_nonneg ..).trans hb

  -- Solve, paying also for the cost of the source (in slice Sobolev).
  have ed : max A 1 * ε ≤ δ₀ := (le_div_iff₀' hA').mp (le_min_iff.mp he).1
  have alive : a ∈ I := left_mem_Icc.mpr hlt.le
  have tube : QTube n I Q (ydata 0) μ M := by
    intro t h x z hz
    rw [zeroJet, sub_zero] at hz
    exact ht _ h _ hz
  have ref t (_ : t ∈ I) : ynorm (n+1) (ydata (0 : TenF) t) ≤ M := by
    rw [data_zero, Pi.zero_apply, ynorm_zero]
    exact (sub_nonneg.mpr hlt.le).trans hM
  have yp : ynorm n (y - ydata 0 a) ≤ max A 1 * ε := by
    rw [data_zero, Pi.zero_apply, sub_zero]
    exact hb.trans (le_mul_of_one_le_left he0 (le_max_right ..))
  have per : SPer I (low Q) := fun t h => hp.low _ h 0
  have path := hPath_slice (n := n-1) (fun x hx => (hl x hx).smooth) per
  have lb t (h : t ∈ I) :
      Torus.hnorm (n-1 : ℕ) (slice (0 - -low Q) t) ≤ max A 1 * ε := by
    rw [zero_sub, neg_neg]
    exact (toField (per t h) (fun x => (hl _ h).slice)).le.trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) he0)
  obtain ⟨u, su, iu, bu, ju⟩ := solve (f := 0) hlt hM alive (zeroSol Q) ref hp tube ed hy yp
    HPath.zero path.neg lb
  simp only [data_zero, Pi.zero_apply, sub_zero] at bu
  simp only [zeroJet, sub_zero] at ju

  -- Recover a representative with a high jet bound. We have tube control at the solution.
  have seg t (h : t ∈ I) x z (hz : z ∈ segment ℝ 0 ((ydata u t).jet x)) :
      QBound (n-1) Q (X.cons t x) z M := by
    apply QBound.lower _ (Nat.sub_le n 1)
    apply ht _ h
    rw [← mem_closedBall_zero_iff]
    have hjet := mem_closedBall_zero_iff.mpr (ju t h x)
    exact (convex_closedBall 0 μ).segment_subset (Metric.mem_closedBall_self hμ.le) hjet hz
  have ed' : J * ε ≤ 1 := (le_div_iff₀' hJ).mp (le_min_iff.mp he).2
  have bu' t (h : t ∈ I) : ynorm n (ydata u t) ≤ J * ε := by
    apply (bu t h).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left ..) he0
  obtain ⟨w, sw, yw, jw⟩ := classic hlt su seg ed'
    (fun x hx => ((hl x hx).lower (by omega)).mono
      (le_mul_of_one_le_left he0 (le_max_right ..))) bu'

  -- Collect the estimates on w.
  have jets : JetsBd (n-3 : ℕ) w W (max J (B*J) * ε) := by
    refine (JetsBd.of_jetBound jw).mono ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) he0
  refine ⟨w, sw, (yw alive).trans iu,
    ⟨jets.lower (by exact_mod_cast show 102 ≤ n-3 by omega),
      sw.path, fun t h => ?_⟩, jets, ?_⟩
  · rw [yw h]
    exact (bu' t h).trans (mul_le_mul_of_nonneg_right (le_max_left ..) he0)
  · intro x hx
    apply ht _ hx
    obtain ⟨t, x, rfl⟩ : ∃ t y, X.cons t y = x := ⟨_, _, X.cons_tail x⟩
    rw [first, ← jet_ydata ((sw.smooth _ hx).diff (by decide)), yw (show t ∈ I from hx)]
    exact ju _ hx x

/-- Local-in-time uniqueness, used to iterate the reader update. -/
private theorem through {Q : QEq IdS} {M t} {u v : TenF}
    (hu : QSol n I Q 0 u) (hb : ∀ x ∈ W, QBound 1 Q x (first u x) M)
    (hv : COn 2 v W) (hs : ∀ x ∈ W, x 0 ≤ t → pds [0, 0] v x = Q.acc v x)
    (hi : ydata u a = ydata v a) :
    ∀ x ∈ W, x 0 ≤ t → first u x = first v x := by
  intro x hx hxt
  let S := strip a (x 0)
  have sub : S ⊆ W := fun _ h => ⟨h.1, h.2.trans hx.2⟩
  let p := fun y => Q.wp (y, u y)
  have hq : Energy.Quiet p (u - v) (pd 0 (u - v)) S := by
    refine Energy.quiet_sub (fun _ h => hu.smooth _ (sub h))
      (fun _ h => hv _ (sub h))
      (fun _ h => (hb _ (sub h)).wp.smooth)
      (fun _ h => (hb _ (sub h)).good)
      (fun _ h => (hb _ (sub h)).low.smooth) ?_
    intro y h
    rw [hu.eqn _ (sub h), hs _ (sub h) (h.2.trans hxt), Pi.zero_apply, add_zero,
      sub_self, sub_self]
  have ho : Outflow p (Icc a (x 0)) (fun _ => univ) := by
    constructor <;> simp [Wave.tube]
  have hz : ydata (u - v) a = 0 := by
    rw [data_sub hu.smooth hv (left_mem_Icc.mpr (hx.1.trans hx.2)), hi, sub_self]
  have allx := Energy.zero_outflow hx.1 ho hq.toRegular
    ⟨M, fun _ h => (hb _ (sub h)).wp.norm_le⟩
    (hq.mono (closure_minimal inter_subset_left (strip_closed ..)))
    (fun y _ => ⟨congrFun (congrArg Prod.fst hz) y, congrFun (congrArg Prod.snd hz) y⟩)
  apply sub_eq_zero.mp
  rw [first, first, ← Energy.jet_pd_sub (hu.smooth _ hx) (hv _ hx)]
  exact allx (subset_closure ⟨⟨hx.1, le_rfl⟩, by simp [Wave.tube]⟩)

/-! ## Paused equation (readings fixed) -/

private abbrev paused (p : Payload) (e : Bus s₀) := (r.recipe p).freeze e

/-- If we reach consistency through `t`, we have the true recipe equation
through `t + r.d` by strict delay. -/
private theorem update {p : Payload} {u v : TenF} {t : ℝ}
    (h : ∀ x ∈ W, x 0 ≤ t → first u x = first v x)
    {x : X 4} (hx : x 0 ≤ t + r.d) :
    (r.paused p (r.read v)).acc u x = (r.recipe p).acc u x := by
  rw [Recipe.acc, ← r.read_eq p v]
  unfold QSym.acc QSym.vel
  refine congrArg (HAdd.hAdd _) ?_
  refine r.delay p (mem_univ x) _ _ _ ?_
  intro j hj
  unfold Recipe.read Recipe.readJet
  congr 1
  funext y
  change (r.recipe p).sensor (y, first v y) j = (r.recipe p).sensor (y, first u y) j
  by_cases hy : y ∈ (r.recipe p).supp j
  · rw [h y (interior_subset ((r.placed p).sub j hy)).1 (by linarith only [hx, hj y hy])]
  · rw [Recipe.sensor_zero hy, Recipe.sensor_zero hy]

/-! ## Uniform estimates for paused equations -/

variable {r} in
private theorem Allows.paused_hop {p ε} (h : r.Allows ε p) (e x k) :
    (∀ z, (r.paused p e).wp (x, z) = (r.paused p e).wp (hop x k, z)) ∧
    (∀ j, (r.paused p e).low (x, j) = (r.paused p e).low (hop x k, j)) :=
  ⟨fun z => congrArg (fun c => r.sym.wp ((c, e), z)) (h.pack_hop x k).symm,
   fun j => congrArg (fun c => r.sym.low ((c, e), j)) (h.pack_hop x k).symm⟩

variable {r} in
private theorem Allows.paused_per {p ε} (h : r.Allows ε p) (e) :
    QPer I (r.paused p e) :=
  ⟨fun _ _ z => per_hop (f := fun x => (r.paused p e).wp (x, z))
      (fun _ _ _ => ((h.paused_hop ..).1 z).symm),
   fun _ _ j => per_hop (f := fun x => (r.paused p e).low (x, j))
      (fun _ _ _ => ((h.paused_hop ..).2 j).symm)⟩

private theorem le_huge {c : ℋ ℝ} (hc : Huge c) (a : ℝ) : Ev (a ≤ c) :=
  (hc.bound_one (show Cv a a from cv_const).dom).mono fun h => (le_abs_self a).trans h

section
open scoped EO

variable {ε : ℋ ℝ} {p : ℋ Payload}
variable {e : ℋ (Bus s₀)}

open scoped Wave.Nested in
/-- Compactness + margin + spatial periodicity give a uniform tube bound. -/
private theorem paused_tube (ht : Tiny ε) (hp : Ev (r.Allows ε p)) (he : Cv e 0) :
    ∃ μ > 0, ∃ M : ℝ, a+L-a ≤ M ∧ Ev (TubeOK a L m μ M (r.paused p e)) := by
  obtain ⟨μ, hμ, hm⟩ := r.margin
  refine ⟨μ, hμ, ?_⟩
  suffices ∃ M, 1 ≤ M ∧ Ev (a+L-a ≤ M ∧ TubeOK a L m μ M (r.paused p e)) from
    let ⟨M, _, h⟩ := this
    let ⟨ha, hb⟩ := Ev.and_iff.mp h
    ⟨M, by simpa using ha, hb⟩
  apply of_huge
  intro M hM
  have brickOK : Ev (∀ x ∈ brick a (a+L), ∀ z, ‖z‖ ≤ μ →
      QBound m (r.paused p e) x z M) := by
    refine Ev.forall_imp.mpr fun x hx => Ev.forall_imp.mpr fun z hz => ?_
    obtain ⟨x₀, hx₀, cx⟩ := exists_cv_mem (compact_brick ..) hx
    obtain ⟨z₀, hz₀, cz⟩ := exists_cv_mem (isCompact_closedBall 0 μ)
      (hz.mono fun h => mem_closedBall_zero_iff.mpr h)
    have safe := r.allows_ref.safe hm hμ.le hx₀.1
      ((norm_le_pi_norm z₀ none).trans (mem_closedBall_zero_iff.mp hz₀))
    have reg := r.sym_reg (k := m) safe 0
    have cp := (r.pack_cv ht.cv hp _ (hx.mono fun h => h.1) _ hx₀.1 cx).lower
      (show (m : ℕ∞) ≤ _ by exact_mod_cast Nat.le_add_right m 10)
    have cp := cp.prodMk (.const he)
    apply qbound_cv (Q₀ := r.paused r.ref 0) (x := x₀) (j := z₀)
    · have ci := CvJet.id (k := m)
        (cx.prodMk_nhds (cz.post (continuous_apply none).continuousAt))
      exact ((cp.comp ci.fst).prodMk ci.snd).smooth reg.wp
    · have ci := CvJet.id (k := m) (cx.prodMk_nhds cz)
      exact ((cp.comp ci.fst).prodMk ci.snd).smooth (reg.low z₀ rfl)
    · exact wp_good safe.2
    · evt [hp, hx, hz, tiny_le ht hμ] with hp hx hz hε
      exact wp_good (hp.safe hm hε hx.1 ((norm_le_pi_norm z none).trans hz)).2
    · exact tendsto_atTop.2 (le_huge hM)
  refine (le_huge hM _).and ?_
  evt [brickOK, hp]
  intro x hx z hz
  obtain ⟨k, hk⟩ := hop_brick hx
  exact qbound_move (brickOK _ hk z hz)
    (Eventually.of_forall fun y => hp.paused_hop e y k)

private theorem low_ref : low (r.paused r.ref 0) = 0 :=
  funext fun _ => r.at_base r.ref _

/-- Source (low term at zero) bound when readings are also O(ε). -/
private theorem low_bound (ht : Tiny ε) (hp : Ev (r.Allows ε p))
    (he : ordinary.Dom e ε) :
    ∃ C : ℝ, 1 ≤ C ∧ Ev (∀ x ∈ W, JetBound (m-1) (low (r.paused p e)) x (C*ε)) := by
  suffices JetDom (m-1 : ℕ) (low (r.paused p e)) W ε from
    of_huge fun _ hc => this.bound_jet hc ht.pos
  have brickDom : JetDom (m-1 : ℕ) (low (r.paused p e)) (brick a (a+L)) ε := by
    intro x hx
    obtain ⟨y, hy, c⟩ := exists_cv_mem (compact_brick ..) hx
    have f : Pulse (m-1 : ℕ) ε p x r.ref y :=
      ⟨ht, c, (r.ref_reg _ hy.1).lower (by enat_omega),
        (JetDom.of_bd (hp.mono Allows.bd) x (hx.mono fun h => h.1)).lower (by enat_omega)⟩
    have g : Pulse (m-1 : ℕ) ε (r.pack p) x (r.pack r.ref) y :=
      (Pulse.fixed ht c (r.proj.move_cAt.prodMk r.tap.gain_cAt)).prod f
    have b : Pulse (m-1 : ℕ) ε (fun _ => e) x (fun _ => 0) y :=
      .const ht c (by simpa using he)
    have u : Pulse (m-1 : ℕ) ε (low (r.paused p e)) x (low (r.paused r.ref 0)) y :=
      ((g.prod b).prod (Pulse.fixed ht c (CAt.const _))).post r.sym.low
        ((r.sym_reg (r.ref_safe hy.1) 0).low _ rfl)
    simpa only [low_ref, sub_zero] using u.diff
  intro x hx
  obtain ⟨k, hk⟩ := Ev.exists_iff.mp (hx.mono fun h => hop_brick h)
  apply (brickDom _ hk).translate.congr
  evt [hp]
  exact Eventually.of_forall fun y => (hp.paused_hop e y k).2 0

end

/-! ## Updating until all times are covered -/

/-- Small initial data, correctly supported when working at a supported boundary. -/
structure Seed (ε : ℝ) (y : Datum) : Prop where
  has : YHas m y
  bound : ynorm m y ≤ ε
  keeps : bc = .supp → DataKeeps r.ρ y

/-- Bounds on a solution (final or draft). -/
structure Record (y : Datum) (α : ℝ) (w : TenF) : Prop where
  init : ydata w a = y
  light : Light a L m α w
  jets : JetsBd (m-3 : ℕ) w W α
  keeps : bc = .supp → Keeps r.ρ I w

variable {r} in
theorem Record.mono {y α w β} (h : r.Record y α w) (hle : α ≤ β) : r.Record y β w :=
  ⟨h.init, h.light.mono hle, h.jets.mono hle, h.keeps⟩

private def Draft (p : Payload) (w : TenF) (t : ℝ) : Prop :=
  ∀ x ∈ W, x 0 ≤ t → pds [0, 0] w x = (r.recipe p).acc w x

section

variable {ε : ℋ ℝ} {p : ℋ Payload} {y : ℋ Datum}
  (ht : Tiny ε) (hp : Ev (r.Allows ε p)) (hy : Ev (r.Seed ε y))
include ht hp

private theorem fence {e : ℋ (Bus s₀)} {μ M}
    (hμ : 0 < μ) (hu : Ev (TubeOK a L m μ M (r.paused p e))) :
    Ev (bc = .supp → Fence r.ρ I (r.paused p e)) := by
  by_cases hs : bc = .supp
  · subst bc
    have h0 : JetsCv 0 W 0 (0 : TenF) := fun _ _ _ _ _ => .const cv_const
    evt [hp, hu, r.pack_flux ht.cv hp h0 (.inr ⟨rfl, rfl⟩)] with hp hu hf
    intro _
    have qb x (hx : x ∈ W) := (hu x hx 0 (by simpa using hμ.le)).lower
      (show 1 ≤ m from le_trans (by decide) r.order)
    refine ⟨r.tap.small,
      fun t h => (hp.paused_per e).wp t h 0,
      fun _ hx => (qb _ hx).wp.smooth,
      fun _ hx => (qb _ hx).good,
      fun _ hx => (qb _ hx).low.smooth, hf, ?_⟩
    intro x hx ho
    change (r.recipe p).low ((x, 0), e) = _
    rw [r.quiet rfl p x ⟨hx, ho⟩ _ e 0, r.at_base]
    exact hp.supp rfl x hx ho
  · exact Ev.all fun h => (hs h).elim

include hy

/-- One paused solve. Also gives support propagation by the fence. -/
private theorem obtain_record {e : ℋ (Bus s₀)} (he : ordinary.Dom e ε) :
    ∃ C : ℝ, Ev (∃ w, r.Record y (C*ε) w ∧ QSol m I (r.paused p e) 0 w ∧
      ∃ M, ∀ x ∈ W, QBound 1 (r.paused p e) x (first w x) M) := by
  obtain ⟨μ, hμ, M, hM, hu⟩ := r.paused_tube ht hp (he.cv_zero ht.cv)
  obtain ⟨A, hA, hl⟩ := r.low_bound ht hp he
  have ha := zero_lt_one.trans_le hA
  obtain ⟨D, δ, hd, solve⟩ :=
    solveTube (le_trans (by decide) r.order) r.lt hμ hM
  refine ⟨D*A, ?_⟩
  evt [hp, hy, hu, hl, ht.pos, tiny_le ht (div_pos hd ha), r.fence ht hp hμ hu]
    with hp hy hu hl he hδ hf
  obtain ⟨w, sw, iw, lw, jw, bw⟩ := solve hu (hp.paused_per e) hy.has
    (hy.bound.trans (le_mul_of_one_le_left he.le hA)) hl ((le_div_iff₀' ha).mp hδ)
  rw [mul_assoc]
  refine ⟨w, ⟨iw, lw, jw, fun hs => ?_⟩, sw, M,
    fun x hx => (bw x hx).lower (le_trans (by decide) r.order)⟩
  exact (hf hs).propagate r.lt.le sw.smooth
    (fun x hx => (sw.eqn x hx).trans (add_zero _)) (iw.symm ▸ hy.keeps hs)

/-- Successive drafts. Induct from negative relative time, so at first
we can ignore the consistency requirement and use null readings. -/
private theorem reach (k : ℕ) :
    ∃ C : ℝ, Ev (∃ w, r.Record y (C*ε) w ∧ r.Draft p w (a-1 + k*r.d)) := by
  induction k with
  | zero =>
    obtain ⟨C, hw⟩ := r.obtain_record ht hp hy (e := 0) .zero
    refine ⟨C, ?_⟩
    evt [hw]
    obtain ⟨w, recd, -⟩ := hw
    refine ⟨w, recd, fun x hx h => ?_⟩
    rw [Nat.cast_zero, zero_mul, add_zero] at h
    linarith only [h, hx.1]
  | succ k ih =>
    obtain ⟨A, ih⟩ := ih
    obtain ⟨v, hv⟩ := Ev.exists_iff.mp ih
    -- Solve again with v's readings; still small.
    have jd := JetDom.of_bd (hv.mono fun h => h.1.light.jets)
    obtain ⟨C, hw⟩ := r.obtain_record ht hp hy (r.read_dom ht
      ((jd.lower (by norm_num)).trans (Gauge.Dom.refl.const_mul A)))
    refine ⟨C, ?_⟩
    evt [hv, hw]
    obtain ⟨rv, dv⟩ := hv
    obtain ⟨w, recd, sw, M, bw⟩ := hw
    -- v and new w agree through the previous stopping time.
    have he := through (t := a-1 + k*r.d) sw bw rv.light.reg
      (fun x hx h => (dv x hx h).trans (by rw [Recipe.acc, read_eq]))
      (recd.init.trans rv.init.symm)
    refine ⟨w, recd, fun x hx h => ?_⟩
    rw [sw.eqn x hx, Pi.zero_apply, add_zero]
    apply r.update he
    simpa only [Nat.cast_succ, add_mul, one_mul, ← add_assoc] using h

private theorem reach_all :
    ∃ C : ℝ, Ev (∃ w, r.Record y (C*ε) w ∧ r.Flight p w) := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((L+1) / r.d)
  replace hk := (div_lt_iff₀ r.step).mp hk
  obtain ⟨C, hw⟩ := r.reach ht hp hy k
  refine ⟨C, ?_⟩
  evt [hw]
  obtain ⟨w, recd, hd⟩ := hw
  exact ⟨w, recd, recd.light.per, recd.light.reg,
    fun x hx => hd x hx (by linarith only [hk, hx.2]), recd.keeps⟩

end

theorem record_zero : r.Record 0 0 0 :=
  ⟨by rw [data_zero]; rfl, .zero le_rfl, .zero, fun _ _ _ _ => rfl⟩

variable {r} in
theorem Allows.flight_zero {p} (hp : r.Allows 0 p) : r.Flight p 0 := by
  have h := r.record_zero
  refine ⟨h.light.per, h.light.reg, fun x hx => ?_, h.keeps⟩
  have hz : source p x = 0 :=
    norm_le_zero_iff.mp (hp.source_bd.norm_le hx)
  rw [acc_zero, hz]
  exact pds_zero _

/-- Full-step nonlinear flight with quantitative bounds. -/
theorem fly :
    ∃ δ > 0, ∃ C, 1 ≤ C ∧ ∀ {ε p y}, ε ≤ δ → r.Allows ε p → r.Seed ε y →
      ∃ w, r.Record y (C*ε) w ∧ r.Flight p w := by
  -- Make the constants uniform. Size zero treated separately.
  let P ε C := ∀ p y, r.Allows ε p → r.Seed ε y →
    ∃ w, r.Record y (C*ε) w ∧ r.Flight p w
  have aux (ε C : ℋ ℝ) (ht : Tiny ε) (hc : Huge C) : Ev (P ε C) := by
    refine Ev.forall_iff.mpr fun p => Ev.forall_iff.mpr fun y =>
      Ev.imp_iff.mpr fun hp => Ev.imp_iff.mpr fun hy => ?_
    obtain ⟨D, hw⟩ := r.reach_all ht hp hy
    evt [hw, ht.pos, le_huge hc D] with hw he hd
    obtain ⟨w, recd, hf⟩ := hw
    exact ⟨w, recd.mono (mul_le_mul_of_nonneg_right hd he.le), hf⟩
  obtain ⟨δ, hd, C, hc, h⟩ := quantify aux
  refine ⟨δ, hd, C, hc, fun {ε p y} he hp hy => ?_⟩
  rcases hp.nonneg.eq_or_lt with h0 | h0
  · subst ε
    rw [mul_zero, hy.has.ynorm_eq_zero.mp (hy.bound.antisymm (ynorm_nonneg ..))]
    exact ⟨0, r.record_zero, hp.flight_zero⟩
  · exact h ε ⟨h0, he⟩ p y hp hy

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5.Rig
