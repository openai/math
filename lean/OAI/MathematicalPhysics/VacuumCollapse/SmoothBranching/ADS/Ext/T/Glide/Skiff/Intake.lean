module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Calibrate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.BeltGeometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads

/-!
# From Cartesian input to engine fuel

* `Primed`: conditions on an engine, including that we fed it
  (`Fed`) on some raw sheet satisfying `Checked`.
* From these to `Engine.Fueled`, and comparisons.
* Also here `through_limited` to turn a through-order estimate
  into a limited-size estimate on limited-size directions.

# Low sheet tests and changing zoom

* Use a slightly larger compact set `pad` to vary zoom.
  `Route.hull` is based on it.
* `Rich`: inequalities on the unboosted and pp sheets.
  `audit`: raw test. `Paid`: weaker consequences sufficient
  for preparing the engine.
* `rich`: prices (for the block) imply even `Rich`.
  `Silk` concerns the unboosted sheet, in particular approximating
  its first derivatives modulo conformal scaling. `Fresh` is
  for the pp sheet. Both are set up for taking several approximation
  steps with different costs.

# The size and slope of the boost

For boosts with the given size properties, we need a few prices
and low tests. In particular `parallel`: we get also the expected
slope, using that after boosting to the pp scale we see limited
coefficients (even in that direction).

# The metric over the hull

With the meridian geometry in place we can use the intake tests
and comparisons on Cartesian inputs.

* `Slip`: region, with a Cartesian patch over it (on a route e.g.
  the base or the larger hull).
* Symmetries, prices on changes, and (for raw input) recording the
  metric in both the unboosted and pp coordinates.
* Through order two we need some uniform Cartesian bounds; see
  `Engine.Sturdy`. For metrics finalized only after other choices
  it is important to have the bounds set in advance.
  We therefore treat persistence of some low tests through changes.
  For uniformity on a patch: reduce by symmetry and periodicity,
  and sandwich by an internal compact set, on which we can maximize.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Skiff

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open ZoomCalc Ultra ZoomCalc.Cart Sailor
open scoped ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise Swift

open Set Filter Topology Stage Motor

section
variable [Zoom]

/-! ## Tools for low bounds -/

section
variable {A B : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

section
variable {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R] [Reps A R] [RepsCart A R]
    [HasSupNorm A R]

theorem shadow_size {x : A} {a} (s : Shadows x a) : Shadows (size x) ‖a‖ :=
  (Reads.rep _).size.shadows ((s.tendsto (.rep _)).norm)

theorem limited_size {x : A} : Limited (size x) ↔ Limited x := by
  constructor
  · intro h
    obtain ⟨b,hb⟩ := h.bound
    have t := (Reads.rep _).size.ev_lt (.real _) ((le_abs_self _).trans_lt hb)
    have : FiniteDimensional ℝ R := RepsCart.finiteDimensional (A := A)
    have : ShadowReps A R := RepsCart.shadowReps
    obtain ⟨_,_,s⟩ := (Reads.rep x).exists_shadow_mem (isCompact_closedBall 0 b)
      (t.mono (fun h => Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact h.le)))
    exact s.limited
  · rintro ⟨_,s⟩
    exact (shadow_size s).limited

end

section
variable [GenericTheory] [ArcTheory]

omit [ArcTheory] in
theorem size_fun_le {ι : Type} [Finite ι] {v : ι → A} {r : K} (hr : 0 ≤ r) :
    size v ≤ r ↔ ∀ i, size (v i) ≤ r :=
  size_le_iff.trans ⟨fun ⟨_,h⟩ i => size_le_iff.mpr ⟨hr,fun j => h ⟨i,j⟩⟩,
    fun h => ⟨hr,fun i => (size_le_iff.mp (h i.1)).2 i.2⟩⟩

theorem through_limited {m : ℕ} {b : K} {f : A → B} {U : Set A}
    (t : Through m b U f) (l : Limited b)
    {x} (hx : x ∈ U) (h : HolAt f x)
    {n : ℕ} (hn : n ≤ m) {v : Fin n → A} (hv : Limited (size v)) :
    Limited (size (iterZ n f x v)) := by
  obtain ⟨r,hr⟩ := hv.bound
  have p : 0 < K.real r := (abs_nonneg _).trans_lt hr
  let v' := (K.real r)⁻¹ • v
  have lim : Limited (size (iterZ n f x v')) := by
    refine l.of_le (size_nonneg _) (t x hx n hn v' ((size_fun_le zero_le_one).mp ?_))
    dsimp only [v']
    rw [size_smul, abs_of_pos (inv_pos.mpr p), inv_mul_le_iff₀ p, mul_one]
    exact (le_abs_self _).trans hr.le
  rw [show v = fun i => K.real r • v' i from (smul_inv_smul₀ p.ne' v).symm,
    h.iterZ_dir_const_smul, size_smul]
  exact ((Limited.real r).pow n).abs.mul lim

end

variable {R S : Type} [Reps A R] [Reps B S]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [RepsCart A R]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [RepsCart B S]
variable [TransferTheory]

theorem Cut.ideal {U} {f : A → B} {g : R → S} {w : ℝ}
    (c : Cut w U f g) (hw : WideZ U)
    {x y} (hx : x ∈ U) (s : Shadows x y) (h : ContDiffAt ℝ ∞ g y)
    {n : ℕ} {v : Fin n → A} {u} (d : Shadows v u) :
    Shadows (iterZ n f x v) (iteratedFDeriv ℝ n g y u) := by
  have : ShadowReps B S := RepsCart.shadowReps
  apply (c.models.reads_iterZ c.tame (hw.near hx) (.rep _) (.rep _)).shadows
  exact ((h.iteratedFDeriv_right (i := n) (m := 0) (by
    rw [zero_add, ← WithTop.coe_natCast]
    exact WithTop.coe_le_coe.mpr le_top)).continuousAt.tendsto.comp
    (s.tendsto (.rep _))).eval (d.tendsto (.rep _))

end

variable [TransferTheory] [GenericTheory] [ArcTheory]
variable {c : Cruiser} {h : Harbor} {w : ℝ} {μ : Hy (Sheet ℝ)} {f : Sheet K}

theorem Checked.low (q : Checked c h w f μ) (a : h.Safe) :
    Wing.LowThree h.base f := by
  intro x hx n hn v hv
  let t := (target_zero a).cut
  have hf := q.cut.adapted.atZ hx
  have ht := t.adapted.atZ hx
  have d := through_limited q.near (.real _) hx (hf.sub ht) (hn.trans (by decide)) hv
  change Limited (size (iterZ n (fun z => f z - target h 0 z) x v)) at d
  rw [hf.iterZ_sub ht] at d
  rw [← sub_add_cancel (iterZ n f x v) (iterZ n (target h 0) x v)]
  refine (d.add (limited_size.mpr ?_)).of_le (size_nonneg _) (size_add_le ..)
  obtain ⟨y,hy,s⟩ := hx
  obtain ⟨_,u⟩ := limited_size.mp hv
  have m := model_smooth a (0,y) ⟨by simpa using a.pos.le,hy⟩
  exact (t.ideal base_bank.wide ⟨y,hy,s⟩ s
    (m.comp y (contDiffAt_const.prodMk contDiffAt_id)) u).limited

theorem Checked.rate (q : Checked c h w f μ) (a : h.Safe) :
    Rate w h.base f := by
  refine ⟨q.cut.adapted, fun x hx y d => ?_⟩
  have s := q.low a y (base_bank.mono q.width x hx d) 0 (by decide) 0
    (limited_size.mpr .zero)
  rw [iterZ_zero] at s
  exact (price_size.mp s.price).mono (neg_nonpos.mpr q.width)

end

/-! ## Engine inputs -/

variable [Request] [Design] [Block] [Ridge] [Loop] [Zoom]
variable {l : Lane}

/-- A certain width spent on the pp sheet. -/
def Fed (u : Route l) (w : ℝ) (e : Engine) : Prop :=
  ∃ μ : Hy (Sheet ℝ), Checked u.c u.h w (e.pp u.P) μ ∧
    (∀ [UIdx], e.raw.roll = u.c.run μ)

structure Primed (u : Route l) (t : ℝ) (k : Mode) (w : ℝ) (e : Engine) : Prop where
  fed : Fed u w e
  mag : e.mag.Valid t
  belt : (e.belt u.P).Link e.raw.belt
  boost : e.boost.Link e.raw.boost
  region : e.U = u.h.base
  symmetries : Symmetries e.g (e.patch u.P)
  rate : Rate (t * u.P.width k) (e.patch u.P) e.g
  det {z} : z ∈ e.U → (e.pp u.P z).det < -(1/2)
  gentle : Wing.Plain.Gentle e.U ((e.belt u.P).met e.g) (e.mag.pow u.P.depth)
  costs : 10^10 * w ≤ t * u.P.rollWidth k ∧ w ≤ t * u.P.width k

variable {u : Route l} {t w : ℝ} {k : Mode} {e : Engine}

theorem Calibrated.box (a : Calibrated u) (mag : Magnitude) :
    u.h.base ⊆ Belt.box ⟨mag,l⟩ :=
  fun _ ⟨x,hx,s⟩ => ⟨x,a.opened.extent (interior_subset (a.opened.room hx)),s⟩

theorem Calibrated.strip (a : Calibrated u) :
    u.P.more.strip ⊆ Skiff.deck u.c u.h := fun _ => a.deck

theorem Payload.link {g r R}
    (p : Payload u.c u.h w g r R) (a : Calibrated u) :
    Quay.Link u.P.more r R where
  val f := (p.cut f).models.mono a.strip
  tame f := (p.cut f).tame.mono a.strip
  symmetry := by
    have s : 100 * u.P.more.W < u.c.r := by
      rw [show 100 * u.P.more.W = 200 * u.W by change 100 * (2 * u.W) = _; ring]
      exact a.small
    exact p.symmetry.mono fun h x y b => h x y (b.1.trans s) (b.2.trans s)

variable [GenericTheory] [TransferTheory]

theorem Fed.payload (h : Fed u w e) (a : Calibrated u) :
    Payload u.c u.h w (e.pp u.P) e.roll e.raw.roll := by
  obtain ⟨μ,d,h⟩ := h
  have eq : (fun [UIdx] => e.raw.roll) = fun [UIdx] => u.c.run μ := by funext _; exact h
  rw [Engine.roll,eq]
  exact d.payload a.sound

variable [ArcTheory]

theorem Primed.fueled [Board.Theory] (d : Primed u t k w e) (a : Calibrated u) :
    e.Fueled u.P t k := by
  have p := d.fed.payload a
  refine {
    mag := d.mag
    belt := d.belt
    boost := d.boost
    link := p.link a
    loops := fun b => p.loops (a.deck b)
    rev := fun b => p.rev (a.deck b)
    path := by
      intro _ _ s b
      rw [d.region]
      obtain ⟨y,hy,h⟩ := (p.works (a.room b)).1 s
      exact ⟨y,interior_subset hy,h⟩
    orbit := by
      rw [← a.orient]
      exact fun b => (p.works (a.room b)).2.1
    profile := by
      rw [← a.orient]
      exact fun b => (p.works (a.room b)).2.2.2
    normal := fun b => (p.works (a.room b)).2.2.1
    low := fun f => through_weaken (p.low f) a.strip (K.real_strictMono.monotone a.covers)
    rate := fun f => (((p.rate f).restrict a.strip).mono d.costs.1)
    retreat := ?_
  }
  intro m
  obtain ⟨_,c,_⟩ := d.fed
  refine {
    symmetries := d.symmetries
    rate := d.rate
    gentle := d.gentle
    det := d.det
    box := by rw [d.region]; exact a.box e.mag
    margin := by rw [d.region]; exact base_bank _
    pp := by rw [d.region]; exact (c.rate a.sound.safe).mono d.costs.2
    pp_low := by rw [d.region]; exact c.low a.sound.safe
  }

namespace Fed

omit [GenericTheory] [TransferTheory] [ArcTheory] in
theorem mono (h : Fed u w e) {w'} (hw : w ≤ w') : Fed u w' e :=
  let ⟨_,q,d⟩ := h
  ⟨_,q.mono hw,d⟩

omit [GenericTheory] [TransferTheory] [ArcTheory] in
theorem roll_eq (h : Fed u w e) :
    ∃ μ : Hy (Sheet ℝ), Checked u.c u.h w (e.pp u.P) μ ∧ e.roll = roll u.c μ := by
  obtain ⟨μ,q,d⟩ := h
  have eq : (fun [UIdx] => e.raw.roll) = fun [UIdx] => u.c.run μ := by funext _; exact d
  refine ⟨μ,q,?_⟩
  rw [Engine.roll,eq]
  rfl

theorem stable (h : Fed u w e) (a : Calibrated u)
    {e' : Engine} (h' : Fed u w e') {r : ℝ}
    (d : ∀ x ∈ u.h.base, Price r (e.pp u.P x - e'.pp u.P x))
    (s) (hs : 0 < s) (hr : s + 10^11*w < r)
    (f x) (hx : x ∈ deck u.c u.h) :
    Price s (e.roll.val f x - e'.roll.val f x) := by
  obtain ⟨_,p,v⟩ := h.roll_eq
  obtain ⟨_,p',v'⟩ := h'.roll_eq
  rw [v,v']
  exact p'.stable a.sound p.toHeader d s hs hr f x hx

theorem price (h : Fed u w e) (a : Calibrated u)
    {b} (hb : b ∈ cabin) {r : ℝ}
    (d : ∀ x ∈ u.h.base, Price r (e.pp u.P x - u.h.target (b,x)))
    (s) (hs : 0 < s) (hr : s + 10^11*w < r)
    (f x) (hx : x ∈ deck u.c u.h) :
    Price s (e.roll.val f x - (ideal u.c u.h b).val f x) := by
  obtain ⟨_,p,v⟩ := h.roll_eq
  rw [v]
  exact p.price a.sound hb d s hs hr f x hx

omit [ArcTheory] in
theorem panel_ad (h : Fed u w e) (a : Calibrated u) (f) :
    Adapted (10^10*w) (panel u.c u.h) (e.roll.val f) :=
  ((h.payload a).cut f).adapted.restrict (fun _ hx => hx.1)

end Fed

end

section

open ZoomCalc Ultra ZoomCalc.Cart Sailor
open scoped ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise Swift

open Set Filter Topology Stage Motor

variable {l : Lane} {u : Route l}

def Route.big (u : Route l) : Harbor := {u.h with box := u.pad}

variable [Zoom]

abbrev Route.hull (u : Route l) := u.big.base

section
variable [Request] [Design] [Block] [Ridge] [Loop]

namespace Calibrated

omit [Zoom] in
theorem big (a : Calibrated u) : u.big.Safe := by
  let o := a.opened
  let s := o.safe
  have r : u.h.f.Runs u.h.V (interior u.pad) :=
    {s.runs with inside := fun x => o.room (interior_subset (s.runs.inside x))}
  exact ⟨s.sign,r,o.compact,@o.mirror,s.pos,o.smooth,s.reflect⟩

theorem sub_hull (a : Calibrated u) : u.h.base ⊆ u.hull :=
  fun _ ⟨x,hx,s⟩ => ⟨x,interior_subset (a.opened.room hx),s⟩

theorem hull_box (a : Calibrated u) (mag : Magnitude) :
    u.hull ⊆ Belt.box ⟨mag,l⟩ :=
  fun _ ⟨x,hx,s⟩ => ⟨x,a.opened.extent hx,s⟩

theorem pad_cut [TransferTheory] (a : Calibrated u) :
    Cut 0 u.hull (target u.h 0) (u.h.model 0) :=
  (target_zero a.big).cut

end Calibrated
end

/-! ## Sheet tests -/

def shear (len : K) : K :=
  len * K.real (2/(3*√3))

def slope (len : K) (i : Fin 2) : K :=
  if i = 0 then shear len else 0

structure Rich (u : Route l) (len a : K) (met pp : Sheet K) : Prop where
  close {z} : z ∈ u.hull → size (met z - keta 4) < 1 / 10^8
  first {z} : z ∈ u.hull → ∀ i,
    size (difZ met z (Pi.single i 1) - slope len i • met z) < a / 10^12
  det {z} : z ∈ u.hull → (pp z).det < -(3/4)
  near {z} : z ∈ u.hull → ∀ j : ℕ, j ≤ 110 → ∀ v : Fin j → KV 2, size v ≤ 2 →
    size (iterZ j (pp - target u.h 0) z v) < K.real (u.c.δ / 2)

structure Paid (u : Route l) (a : K) (met pp : Sheet K) : Prop where
  gentle : Wing.Plain.Gentle u.h.base met a
  det {z} : z ∈ u.h.base → (pp z).det < -(1/2)
  near : NearModel u.c u.h pp

def slopeR (len : ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then len * (2/(3*√3)) else 0

def audit (u : Route l) (len a : ℝ) (met pp : Sheet ℝ) : Prop :=
  ∀ z ∈ u.pad,
    ‖met z - eta 4‖ < 1 / 10^8 ∧
    (∀ i, ‖fderiv ℝ met z (Pi.single i 1) - slopeR len i • met z‖ < a / 10^12) ∧
    (pp z).det < -(3/4) ∧
    ∀ j : Fin 111, ∀ v : Fin j.val → V 2, ‖v‖ ≤ 2 →
      ‖iteratedFDeriv ℝ j.val (pp - u.h.model 0) z v‖ < u.c.δ / 2

theorem read_eta (n) : Reads (keta n) (eta n) := by
  intro i j
  simp only [keta,eta,Matrix.diagonal_apply]
  split
  · split
    · exact Reads.one.neg
    · exact .one
  · exact .zero

theorem read_slope {len : K} {r : Hy ℝ} (h : Reads len r) (i) :
    Reads (slope len i) (slopeR r i) := by
  unfold slope slopeR
  split
  · exact h.mul (.real _)
  · exact .zero

theorem read_unit (i : Fin 2) :
    Reads (Pi.single i 1 : KV 2) (Pi.single i 1) := by
  intro j
  simp only [Pi.single_apply]
  split
  · exact .one
  · exact .zero

private theorem read_close : Reads (1 / 10^8 : K) (1 / 10^8) :=
  Reads.one.div ((Reads.ofNat _).pow _) (by norm_num)

private theorem read_first {a : K} {r : Hy ℝ} (ha : Reads a r) :
    Reads (a / 10^12) (r / 10^12) :=
  ha.div ((Reads.ofNat _).pow _) (by norm_num)

private theorem read_det : Reads (-(3/4) : K) (-(3/4)) :=
  ((Reads.ofNat _).div (.ofNat _) (by norm_num)).neg

theorem mod_bounded {x : Hy ℝ} {b : ℝ} (h : Ev (|x| ≤ b)) : Moderate x :=
  (Moderate.const b).of_bound (.of_abs_le (h.mono fun hx => hx.trans (le_abs_self _)))

theorem mod_norm {R : Type} [NormedAddCommGroup R] {x : Hy R} {b : ℝ}
    (h : Ev (‖x‖ ≤ b)) : Moderate ‖x‖ :=
  mod_bounded (h.mono (by intros; rw [abs_norm]; assumption))

section
variable [Request] [Design] [Block] [Ridge] [Loop]

theorem Calibrated.hull_reads (c : Calibrated u)
    {x : Hy Test.XY} (h : Ev (x ∈ u.pad)) :
    ∃ z ∈ u.hull, Reads z x := by
  obtain ⟨_,b⟩ := c.opened.compact.exists_bound_of_continuousOn (f := id) continuousOn_id
  have m := mod_norm (h.mono fun hx => b _ hx)
  obtain ⟨z,s⟩ := m.exists_norm_value (A := KV 2)
  exact ⟨z,s.exists_shadow_mem c.opened.compact h,s⟩

variable {a len : K} {A L : Hy ℝ} {met pp : Sheet K} {M P : Hy (Sheet ℝ)} {w : ℝ}

theorem Rich.paid [GenericTheory] (t : Rich u len a met pp) (c : Calibrated u) :
    Paid u a met pp where
  gentle := ⟨fun h => (t.close (c.sub_hull h)).le,
    fun h i => ⟨_,(t.first (c.sub_hull h) i).le⟩⟩
  det h := (t.det (c.sub_hull h)).trans (by norm_num)
  near := fun _ h j hj v b => (t.near (c.sub_hull h) j hj v
    (((size_fun_le zero_le_one).mpr b).trans (by norm_num))).le

variable [TransferTheory]

theorem Rich.passes (t : Rich u len a met pp) (c : Calibrated u) (hw : 0 ≤ w)
    (hl : Reads len L) (ha : Reads a A)
    (m : Cut w u.hull met M) (p : Cut w u.hull pp P) :
    Ev (audit u L A M P) := by
  refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
  obtain ⟨x,hx,s⟩ := c.hull_reads hz
  have b := m.models hx s
  have n := base_bank.wide.near hx
  refine ((b.sub (read_eta 4)).size.ev_lt read_close (t.close hx)).and ?_
  refine Ev.and ?_ (((p.models hx s).det.ev_lt read_det (t.det hx)).and ?_)
  · exact eventually_all.mpr fun i =>
      ((m.models.reads_difZ m.tame n s (read_unit i)).sub
        ((read_slope hl i).smul b)).size.ev_lt (read_first ha) (t.first hx i)
  · have g := p.sub (c.pad_cut.mono hw)
    refine eventually_all.mpr fun j => ev_forall.mpr fun v => ev_imp.mpr fun hv => ?_
    obtain ⟨y,r⟩ := (mod_norm hv).exists_norm_value (A := Fin j.val → KV 2)
    exact (g.models.reads_iterZ g.tame n s r).size.ev_lt (.real _)
      (t.near hx j.val (Nat.le_of_lt_succ j.isLt) y (r.size.le (.ofNat _) hv))

theorem pays [GenericTheory] (c : Calibrated u) (hw : 0 ≤ w)
    (hl : Reads len L) (ha : Reads a A)
    (m : Cut w u.hull met M) (p : Cut w u.hull pp P)
    (t : Ev (audit u L A M P)) :
    Paid u a met pp := by
  have pad {x} (h : x ∈ u.h.base) : Ev (rep x ∈ u.pad) :=
    let ⟨_,hy,s⟩ := h
    s.tendsto (.rep _) (mem_interior_iff_mem_nhds.mp (c.opened.room hy))
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro x h
    have b := m.models (c.sub_hull h) (.rep _)
    exact (b.sub (read_eta 4)).size.le read_close
      ((t.and (pad h)).mono fun ⟨s,q⟩ => (s _ q).1.le)
  · intro x h i
    have b := m.models (c.sub_hull h) (.rep _)
    have d := m.models.reads_difZ m.tame (base_bank.wide.near (c.sub_hull h))
      (.rep _) (read_unit i)
    exact ⟨slope len i,(d.sub ((read_slope hl i).smul b)).size.le (read_first ha)
      ((t.and (pad h)).mono fun ⟨s,q⟩ => ((s _ q).2.1 i).le)⟩
  · intro x h
    exact ((p.models (c.sub_hull h) (.rep _)).det.le read_det
      ((t.and (pad h)).mono fun ⟨s,q⟩ => (s _ q).2.2.1.le)).trans_lt (by norm_num)
  · intro x h j hj v hv
    have g := p.sub (c.pad_cut.mono hw)
    refine (g.models.reads_iterZ g.tame (base_bank.wide.near (c.sub_hull h))
      (.rep _) (.rep _)).size.le (.real _) ?_
    have v2 := (Reads.rep _).size.ev_lt (.ofNat 2)
      (((size_fun_le zero_le_one).mpr hv).trans_lt (by norm_num))
    exact ((t.and (pad h)).and v2).mono fun ⟨⟨s,q⟩,z⟩ =>
      ((s _ q).2.2.2 ⟨j,Nat.lt_succ_of_le hj⟩ _ z.le).le

end

/-! ## Producing strict tests at block zoom -/

structure Fresh (u : Route l) (pp : Sheet K) : Prop where
  near {z} : z ∈ u.hull → ∀ j : ℕ, j ≤ 110 → ∀ v : Fin j → KV 2, Price 0 v →
    High 0 (iterZ j (pp - target u.h 0) z v)

structure Silk (u : Route l) (len : K) (d : ℝ) (met : Sheet K) : Prop where
  close {z} : z ∈ u.hull → High 0 (met z - keta 4)
  first {z} : z ∈ u.hull → ∀ i,
    High d (difZ met z (Pi.single i 1) - slope len i • met z)

variable {pp pp' met met' : Sheet K} {len : K} {d w : ℝ}

omit [Zoom] in
theorem profile_det {F : Type} [CommRing F] (v : F) : (profile v).det = -1 := by
  rw [Matrix.det_succ_column (profile v) 1, Finset.sum_eq_single 0]
  · have e : (profile v).submatrix (Fin.succAbove 0) (Fin.succAbove 1) =
        (1 : Matrix (Fin 3) (Fin 3) F) := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [e,Matrix.det_one,show profile v 0 1 = 1 from rfl]
    simp
  · intro i _ ne
    have : profile v i 1 = 0 := by fin_cases i; contradiction; rfl; rfl; rfl
    rw [this, mul_zero, zero_mul]
  · simp

theorem shifts {A R : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [Reps A R]
    [NormedAddCommGroup R] [NormedSpace ℝ R] [RepsCart A R]
    {x y : A} {z} (h : High 0 (x-y)) (s : Shadows y z) : Shadows x z := by
  have : ShadowPrice A R := RepsCart.shadowPrice
  exact s.on_disc h

theorem shadow_det {n : ℕ} {M : KMat n n} {A}
    (s : Shadows M A) : Shadows M.det A.det :=
  (Reads.rep _).det.shadows (continuous_id.matrix_det.continuousAt.tendsto.comp (s.tendsto (.rep _)))

theorem Fresh.high (h : Fresh u pp) {z} (hz : z ∈ u.hull) :
    High 0 (pp z - target u.h 0 z) := by
  have q := h.near hz 0 (by decide) 0 .zero
  rw [iterZ_zero] at q
  exact q

section
variable [Request] [Design] [Block] [Ridge] [Loop] [TransferTheory]

theorem Calibrated.hull_glint (c : Calibrated u) :
    Glint u.hull (target u.h 0) (u.h.model 0) where
  read _hx _ _ s := c.pad_cut.models _hx s
  smooth {x y} hx s := by
    obtain ⟨_,hy,q⟩ := hx
    obtain rfl := s.uniq q
    exact (model_smooth c.big (0,y) ⟨by simpa using c.big.pos.le,hy⟩).comp y
      (contDiffAt_const.prodMk contDiffAt_id)

theorem Fresh.shadow (h : Fresh u pp) (c : Calibrated u)
    {x y} (hx : x ∈ u.hull) (s : Shadows x y) :
    Shadows (pp x) (u.h.model 0 y) :=
  shifts (h.high hx) (c.hull_glint.shadow hx s)

theorem rich [GenericTheory] (c : Calibrated u) {a}
    (pos : 0 < a) (cost : ExactPrice d a)
    (f : Fresh u pp) (s : Silk u len d met) :
    Rich u len a met pp where
  close hx := (high_size.mpr (s.close hx)).shadows.lt read_close.shadow_const (by norm_num)
  det {x} hx := by
    obtain ⟨y,_,r⟩ := show ∃ y ∈ u.pad, Shadows x y from hx
    have w := shadow_det (f.shadow c hx r)
    rw [show (u.h.model 0 y).det = -1 from profile_det _] at w
    exact w.lt read_det.shadow_const (by norm_num)
  near hx _ j _ v := by
    have p := price_size.mp ((Shadows.ofNat 2).price.of_le (size_nonneg _) v)
    exact (high_size.mpr (f.near hx _ j _ p)).shadows.lt (.real _)
      (half_pos c.sound.service.δ_pos)
  first hx i := by
    have lo : Low d (a / 10^12) := by
      have t : Shadows (10^12 : K) (10^12 : ℝ) := (Shadows.ofNat _).pow _
      simpa only [sub_zero] using (cost.div (t.exactPrice (by norm_num))).low
    have k := (high_size.mpr (s.first hx i)).abs_lt lo
    rwa [abs_of_nonneg (size_nonneg _),abs_of_pos (div_pos pos (by norm_num))] at k

end

section
variable [Request] [Design] [Block] [Ridge] [Loop] [TransferTheory] [ArcTheory]

theorem fresh (c : Calibrated u) (hw : 0 ≤ w)
    (ad : Adapted w u.hull pp)
    {r : ℝ} (hr : 110*w < r)
    (p : ∀ x ∈ u.hull, Price r (pp x - target u.h 0 x)) :
    Fresh u pp where
  near hx j hj v hv := by
    have h := price_iter (ad.sub ((c.pad_cut.mono hw).adapted)).hol
      (base_bank.mono hw) p hx j v hv
    exact h.high (sub_pos.mpr
      ((mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hw).trans_lt hr))

theorem Fresh.change (f : Fresh u pp) (c : Calibrated u) (hw : 0 ≤ w)
    (ad : Adapted w u.hull pp) (ad' : Adapted w u.hull pp')
    {r : ℝ} (hr : 110*w < r)
    (p : ∀ x ∈ u.hull, Price r (pp' x - pp x)) :
    Fresh u pp' where
  near hx j hj v hv := by
    have t := price_iter (ad'.sub ad).hol (base_bank.mono hw) p hx j v hv
    rw [← sub_add_sub_cancel pp' pp]
    change High 0 (iterZ j (fun x => pp' x - pp x + (pp x - target u.h 0 x)) _ v)
    rw [((ad'.sub ad).atZ hx).iterZ_add
      ((ad.sub ((c.pad_cut.mono hw).adapted)).atZ hx)]
    exact (t.high (sub_pos.mpr
      ((mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hw).trans_lt hr))).add
        (f.near hx j hj v hv)

end

theorem price_slope (hl : Price d len) (i) : Price d (slope len i) := by
  unfold slope shear
  split
  · simpa only [add_zero] using hl.mul ((Shadows.real _).price)
  · exact .zero

section
variable [ArcTheory]

theorem dif_high (hw : 0 ≤ w)
    (h : ∀ x ∈ u.hull, Hol met (disc w x))
    {r : ℝ} (hr : d + w < r)
    (p : ∀ x ∈ u.hull, Price r (met x))
    {x} (hx : x ∈ u.hull) {v} (hv : Price 0 v) :
    High d (difZ met x v) := by
  have t := (h x hx).price_difZ_disc (fun _ hy => p _ (base_bank.mono hw x hx hy))
    mem_disc_self hv
  rw [add_zero] at t
  exact t.high (lt_sub_iff_add_lt.mpr hr)

theorem grad_high (hw : 0 ≤ w)
    (ad : Adapted w u.hull met)
    {r : ℝ} (hr : d + w < r) {C : KMat 4 4}
    (aff : ∀ x ∈ u.hull, Price r (met x - C - (shear len * x 0) • keta 4))
    {x} (hx : x ∈ u.hull) {v} (hv : Price 0 v) :
    High d (difZ met x v - (shear len * v 0) • keta 4) := by
  let e := fun z => met z - C - (shear len * z 0) • keta 4
  have h (z) (hz : z ∈ u.hull) : Hol e (disc w z) :=
    ((ad.hol z hz).sub (.const C)).sub (.smul (.mul (.const _) (Hol.id.apply _)) (.const _))
  have dv : HasDifZ e x v (difZ met x v - (shear len * v 0) • keta 4) := by
    have p := ((HasDifZ.const (shear len)).mul
      ((HasDifZ.id (x := x) (v := v)).apply 0)).smul (.const (keta 4))
    simpa using (((ad.atZ hx).hasDifZ v).sub (.const C)).sub p
  rw [← dv.difZ]
  exact dif_high hw h hr aff hx hv

theorem silk (hw : 0 ≤ w)
    {L p r : ℝ} (l : Price L len)
    (hp : 0 < p) (hd : d < L + p) (hr : d + w < r)
    (ad : Adapted w u.hull met)
    (close : ∀ x ∈ u.hull, Price p (met x - keta 4))
    {C : KMat 4 4}
    (aff : ∀ x ∈ u.hull, Price r (met x - C - (shear len * x 0) • keta 4)) :
    Silk u len d met where
  close hx := (close _ hx).high hp
  first {x} hx i := by
    have g : High d (difZ met x (Pi.single i 1) - slope len i • keta 4) := by
      simpa [slope,Pi.single_apply,eq_comm] using
        grad_high hw ad hr aff hx ((read_unit i).shadow_const.price)
    have q := g.sub (((price_slope l i).smul (close x hx)).high hd)
    rw [smul_sub, sub_sub_sub_cancel_right] at q
    exact q

theorem Silk.change (s : Silk u len d met) (hw : 0 ≤ w)
    (l : Price 0 len) (hd : 0 ≤ d)
    (ad : Adapted w u.hull met) (ad' : Adapted w u.hull met')
    {r : ℝ} (hr : d + w < r)
    (p : ∀ x ∈ u.hull, Price r (met' x - met x)) :
    Silk u len d met' where
  close {x} hx := by
    rw [← sub_add_sub_cancel (met' x) (met x)]
    exact ((p x hx).high ((add_nonneg hd hw).trans_lt hr)).add (s.close hx)
  first {x} hx i := by
    have q := dif_high hw (ad'.sub ad).hol hr p hx ((read_unit i).shadow_const.price)
    rw [(((ad'.atZ hx).hasDifZ _).sub ((ad.atZ hx).hasDifZ _)).difZ] at q
    have z : d < 0 + r := by
      rw [zero_add]; exact (le_add_of_nonneg_right hw).trans_lt hr
    have k := q.sub (((price_slope l i).smul (p x hx)).high z)
    rw [smul_sub,sub_sub_sub_comm] at k
    have k' := k.add (s.first hx i)
    rwa [sub_add_cancel] at k'

end

/-! ## Identifying the pp model -/

theorem reads_profile {a : K} {x : Hy ℝ} (h : Reads a x) :
    Reads (profile a) (profile x) := by
  intro i j
  simp only [profile_entry]
  split
  · exact (Reads.ofNat 2).neg.mul h
  · split
    · exact .one
    · exact .zero

variable [Request] [Design] [Block] [Ridge] [Loop] [TransferTheory]

theorem Calibrated.pp_eq (c : Calibrated u)
    {θ : KV 2} (ht : Shadows θ (0 : Test.XY))
    {x} (hx : x ∈ u.hull) :
    ppModel l θ x = u.h.target ((θ,0),x) := by
  have t : (θ, (0:K)) ∈ u.big.aux :=
    ⟨(0:Aux),by simpa using c.big.pos.le,ht.pair .zero⟩
  have e := (target_cut c.big).models (show ((θ,0),x) ∈ u.big.zone from ⟨t,hx⟩)
    (((Reads.rep θ).pair .zero).pair (.rep x))
  obtain ⟨z,hz,s⟩ := hx
  have b := c.opened.smooth 0 z (by simpa using c.opened.safe.pos.le) hz
  have d := (ht.pair s).reads_shadowZ (B := K) b ((Reads.rep _).pair (.rep _))
  unfold ppModel
  rw [← c.opened.potential]
  exact (reads_profile d).eq e (.of_forall rfl)

end

section

open ZoomCalc Ultra ZoomCalc.Cart Sailor
open scoped ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise Swift

open Set Filter Topology Stage Motor
open scoped Matrix

variable [Zoom]

def Upright (x : K) : Prop := ∃ r : ℝ, 0 < r ∧ Shadows x r

namespace Upright

variable {x y : K}

theorem pos (h : Upright x) : 0 < x :=
  let ⟨_,p,s⟩ := h
  s.pos p

theorem price (h : Upright x) : ExactPrice 0 x :=
  let ⟨_,p,s⟩ := h
  s.exactPrice p.ne'

theorem both (b : BothLimited x y) (hx : 0 < x) (hy : 0 < y) :
    Upright (x/y) := by
  obtain ⟨⟨r,s⟩,⟨t,w⟩⟩ := b
  have p := s.mul w
  rw [div_mul_div_cancel₀ hy.ne', div_self hx.ne'] at p
  exact ⟨r, lt_of_le_of_ne (s.nonneg (div_pos hx hy).le) (by
    have e := p.uniq .one
    intro k
    rw [← k,zero_mul] at e
    exact zero_ne_one e), s⟩

theorem interior (h : Upright x) :
    ∀ᶠ H : ℝ in atTop, Engine.Interior (K.real H) x := by
  obtain ⟨r,p,s⟩ := h
  filter_upwards [eventually_gt_atTop (1/r),eventually_gt_atTop r] with H l u
  exact ⟨Shadows.one.lt ((Shadows.real H).mul s) ((div_lt_iff₀ p).mp l),
    s.lt (.real H) u⟩

end Upright

theorem both_price {x y : K} {r}
    (b : BothLimited x y) (hx : 0 < x) (hy : 0 < y) (p : ExactPrice r y) :
    ExactPrice r x := by
  simpa only [zero_add,div_mul_cancel₀ _ hy.ne'] using (Upright.both b hx hy).price.mul p

def Parallel (b : Boost K) :=
  |3 * K.real (√3) * b.uz - b.ut| < 0.001 * b.ut

variable [Request] [Design] [Block] [Loop]
variable {a : Belt} {b : Boost K}

structure Trim (a : Belt) (b : Boost K) : Prop where
  sized : b.Sized a
  hpos : 0 < a.mag.h
  len : 0 < a.len

theorem Trim.ut (t : Trim a b) :
    Upright (b.ut * a.mag.h / a.len) := by
  rw [← div_div_eq_mul_div]
  exact .both t.sized.ut t.sized.ut_pos (div_pos t.len t.hpos)

theorem Trim.uz (t : Trim a b) :
    Upright (b.uz * a.mag.h / a.len) := by
  rw [← div_div_eq_mul_div]
  exact .both t.sized.uz t.sized.uz_pos (div_pos t.len t.hpos)

theorem Trim.vz (t : Trim a b) :
    Upright (b.vz / a.mag.h / a.len) := by
  rw [show b.vz / a.mag.h / a.len = b.vz / (a.len * a.mag.h) by
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,mul_inv_rev, mul_assoc]]
  exact .both t.sized.vz t.sized.vz_pos (mul_pos t.len t.hpos)

theorem Trim.prices (t : Trim a b) {r s}
    (l : ExactPrice r a.len) (h : ExactPrice s a.mag.h) :
    ExactPrice (r-s) b.ut ∧ ExactPrice (r-s) b.uz ∧ ExactPrice (r+s) b.vz :=
  ⟨both_price t.sized.ut t.sized.ut_pos (div_pos t.len t.hpos) (l.div h),
    both_price t.sized.uz t.sized.uz_pos (div_pos t.len t.hpos) (l.div h),
    both_price t.sized.vz t.sized.vz_pos (mul_pos t.len t.hpos) (l.mul h)⟩

theorem Trim.basis (t : Trim a b) {r s}
    (l : ExactPrice r a.len) (h : ExactPrice s a.mag.h) (p : 0 ≤ s) :
    Price (-s) (b.basis a) := by
  obtain ⟨x,y,z⟩ := t.prices l h
  have u := (Shadows.real (√3)).exactPrice (by positivity)
  have v : ExactPrice 0 (3 : K) := (Shadows.ofNat 3).exactPrice (by norm_num)
  intro i j; fin_cases i <;> fin_cases j
  · exact (((x.div l).div u).price.mono (by linarith only))
  · exact .zero
  · exact .zero
  · exact .zero
  · exact ((v.mul y).div l).price.mono (by linarith only)
  · exact ((v.mul z).div l).price.mono (by linarith only [p])
  all_goals first | exact .zero | exact Price.one.mono (neg_nonpos.mpr p)

/-! ## Slope at block -/

private def cost {F : Type} [Ring F] (u v : F) (m : Matrix (Fin 4) (Fin 4) F) :=
  (u * m 0 0 + v * m 1 0) * u + (u * m 0 1 + v * m 1 1) * v

omit [Request] [Design] [Block] [Loop] in
private theorem twice (m B : KMat 4 4) (p : B 2 0 = 0) (q : B 3 0 = 0) (k) :
    k^2 * (Bᵀ * m * B) 0 0 = cost (k * B 0 0) (k * B 1 0) m := by
  have e (i) : (Bᵀ * m) 0 i = B 0 0 * m 0 i + B 1 0 * m 1 i := by
    simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply,p,q,zero_mul,add_zero]
  rw [Matrix.mul_apply,Fin.sum_univ_four,p,q,mul_zero,mul_zero,add_zero,add_zero,e,e]
  unfold cost
  ring

omit [Request] [Design] [Block] [Loop] in
theorem shadow_entry {m n : ℕ} {M : KMat m n} {A} (h : Shadows M A) (i j) :
    Shadows (M i j) (A i j) :=
  ((Reads.rep _).entry i j).shadows
    (((continuous_apply_apply i j).tendsto _).comp (h (.rep _)))

private theorem scaled (m : KMat 4 4) :
    let B := b.basis a
    a.mag.h ^ 2 * (Bᵀ * m * B) 0 0 =
      cost (b.ut * a.mag.h / a.len / K.real (√3)) (3 * (b.uz * a.mag.h / a.len)) m := by
  intro B
  rw [twice _ B rfl rfl]
  congr 1
  · change _ * (b.ut / a.len / K.real (√3)) = _
    rw [← mul_div_assoc, ← mul_div_assoc,mul_comm a.mag.h]
  · change _ * (3 * b.uz / a.len) = _
    rw [← mul_div_assoc,mul_comm a.mag.h,mul_assoc,mul_div_assoc]

omit [Request] [Design] [Block] [Loop] in
private theorem null {u v : K} {m : KMat 4 4} {x y : ℝ}
    (hu : Shadows u x) (hv : Shadows v y)
    (hm : Shadows m (eta 4)) (hz : Shadows (cost u v m) 0)
    (hx : 0 < x) (hy : 0 < y) : y = x := by
  have e :=
    ((((hu.mul (shadow_entry hm 0 0)).add (hv.mul (shadow_entry hm 1 0))).mul hu).add
      (((hu.mul (shadow_entry hm 0 1)).add (hv.mul (shadow_entry hm 1 1))).mul hv)).uniq hz
  change (x * -1 + y * 0) * x + (x * 0 + y * 1) * y = 0 at e
  exact (sq_eq_sq₀ hy.le hx.le).mp (by linarith only [e])

theorem Trim.parallel (t : Trim a b) {m : KMat 4 4}
    (hm : Shadows m (eta 4)) (hh : Shadows a.mag.h 0)
    (hp : Limited ((b.basis a)ᵀ * m * b.basis a)) : Parallel b := by
  obtain ⟨x,hx,hu⟩ := t.ut
  obtain ⟨y,hy,hv⟩ := t.uz
  have he : 3 * y = x / √3 := by
    refine null (hu.div (.real _) (by positivity)) ((Shadows.ofNat 3).mul hv) hm ?_
      (by positivity) (by positivity)
    rw [← scaled]
    obtain ⟨_,s⟩ := hp
    simpa [sq] using (hh.pow 2).mul (shadow_entry s 0 0)
  have s : Shadows (0.001 : K) (0.001 : ℝ) := by
    rw [show (0.001 : K) = 1 / 1000 by norm_num,
      show (0.001 : ℝ) = 1 / 1000 by norm_num]
    exact Shadows.one.div (.ofNat _) (by norm_num)
  have e : |3 * (√3) * y - x| < 0.001 * x := by
    rw [mul_right_comm, he, div_mul_cancel₀ _ (by positivity), sub_self, abs_zero]
    positivity
  rw [mul_div_assoc] at hu hv
  have h := ((((Shadows.ofNat 3).mul (.real (√3))).mul hv).sub hu).abs.lt (s.mul hu) e
  have p := div_pos t.hpos t.len
  rw [← mul_assoc _ b.uz, ← sub_mul, abs_mul, abs_of_pos p, ← mul_assoc _ b.ut] at h
  exact (mul_lt_mul_iff_left₀ p).mp h

variable [Ridge] {l : Lane} {u : Route l}

theorem Calibrated.hull_nonempty (c : Calibrated u) : u.hull.Nonempty := by
  let y := (u.h.f.mid 0).z 0
  refine ⟨fun i => K.real (y i), c.sub_hull ⟨y,interior_subset (c.sound.safe.runs.inside 0),?_⟩⟩
  exact .pi fun _ => .real _

theorem parallel [TransferTheory] {d g}
    (t : Trim a b) (c : Calibrated u) (hh : Shadows a.mag.h 0)
    (s : Silk u a.len d (a.met g)) (f : Fresh u (b.pp a g)) :
    Parallel b := by
  obtain ⟨x,hx⟩ := c.hull_nonempty
  obtain ⟨_,_,r⟩ := show ∃ y ∈ u.pad, Shadows x y from hx
  exact t.parallel (shifts (s.close hx) (read_eta 4).shadow_const) hh
    (f.shadow c hx r).limited

end

open ZoomCalc Ultra ZoomCalc.Cart Sailor
open scoped ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise Swift

open Set Filter Stage Motor
open scoped Matrix

section
variable [Request] [Design] [Block] [Ridge] [Loop]
variable [Zoom]
variable {a : Belt} {g g' : MetricK} {h : Harbor} {d : ℝ}

structure Slip (a : Belt) (h : Harbor) (d : ℝ) : Prop where
  reg : a.Regular d
  box : h.base ⊆ a.box

abbrev patch (a : Belt) (h : Harbor) := Wing.patch a h.base

def pin {F : Type} (t y : F) (z : Fin 2 → F) := stack2 (vec2 t y) z

omit [Request] [Design] [Block] [Ridge] [Loop] [Zoom] in
theorem bot_pin {F : Type} (t y : F) (z) : bot2 (pin t y z) = z := by
  funext i; fin_cases i <;> rfl

theorem send_pin (t y z) : a.send4 (pin t y z) = a.send t y z := by
  rw [Belt.send4,bot_pin]
  rfl

theorem Slip.small (s : Slip a h d) {z} (hz : z ∈ h.base) :
    size z ≤ 20 :=
  (s.reg.box_small (s.box hz)).le.trans (by norm_num)

omit [Request] [Design] [Block] [Ridge] [Loop] in
theorem bot_disc {x y : KV 4} (h : y ∈ disc 0 x) :
    bot2 y ∈ disc 0 (bot2 x) := by
  obtain ⟨_,p,s⟩ := h
  refine ⟨_,p,fun i => ?_⟩
  fin_cases i
  · exact s 2
  · exact s 3

theorem patch_mono {U V} (h : U ⊆ V) :
    Wing.patch a U ⊆ Wing.patch a V :=
  fun _ ⟨z,hz,m⟩ => ⟨z,h hz,m⟩

theorem Slip.area (s : Slip a h d) :
    patch a h ⊆ a.area := patch_mono s.box

theorem in_patch {z} (hz : z ∈ h.base) (t y) :
    a.send t y z ∈ patch a h :=
  ⟨z,hz,t,y,rfl⟩

omit [Request] [Design] [Block] [Ridge] [Loop] in
theorem sym_restrict {U V} (p : Symmetries g V) (h : U ⊆ V) : Symmetries g U :=
  ⟨fun x => p.symm (h x),fun x => p.toric (h x),fun x => p.rev (h x)⟩

theorem Slip.bank (s : Slip a h d) : Bank d (patch a h) := by
  rintro _ ⟨z,hz,t,y,rfl⟩ x hx
  rw [← send_pin] at hx
  have r : pin t y z ∈ Belt.patch := by
    change size (bot2 (pin t y z)) ≤ 20
    rw [bot_pin]; exact s.small hz
  obtain ⟨q,hq,rfl⟩ := s.reg.send_disc r hx
  have m := bot_disc hq
  rw [bot_pin] at m
  exact in_patch (base_bank z hz m) _ _

/-! ## Symmetries -/

omit [Ridge] in
theorem commute (b : Boost K) :
    mask * b.basis a = b.basis a * mask := by
  ext i j
  rw [mask,Matrix.diagonal_mul,Matrix.mul_diagonal,mul_comm]
  fin_cases i <;> fin_cases j
  all_goals first | rfl | exact (zero_mul _).trans (zero_mul _).symm

omit [Request] [Design] [Block] [Ridge] [Loop] in
theorem change_basis (g e B : KMat 4 4)
    (eq : g = mask * e * mask)
    (h : mask * B = B * mask) :
    Bᵀ * g * B = mask * (Bᵀ * e * B) * mask := by
  have t := congrArg Matrix.transpose h
  rw [Matrix.transpose_mul,Matrix.transpose_mul,mask_transpose] at t
  rw [eq,← mul_assoc,← mul_assoc,t,mul_assoc _ mask B,h]
  simp only [mul_assoc]

omit [Request] [Design] [Block] [Ridge] [Loop] in
theorem congruence (u m f : KMat 4 4) (p : uᵀ * u = 1) :
    (u*f)ᵀ * (u * m * uᵀ) * (u*f) = fᵀ * m * f := by
  simp only [Matrix.transpose_mul,mul_assoc]
  rw [← mul_assoc uᵀ u f,p,one_mul,← mul_assoc uᵀ,p,one_mul]

omit [Request] [Design] [Block] [Ridge] [Loop] in
theorem symm_basis (m B : KMat 4 4) (h : m.IsSymm) : (Bᵀ * m * B).IsSymm := by
  rw [Matrix.IsSymm,Matrix.transpose_mul,Matrix.transpose_mul,
    Matrix.transpose_transpose,h.eq,mul_assoc]

section
variable [AxK.Theory]

theorem Slip.flip_met (s : Slip a h d) (k : Symmetries g (patch a h))
    {z} (hz : z ∈ h.base) :
    a.met g (reflect z) = mask * a.met g z * mask := by
  have y := s.reg.send_rev 0 0 z
  have f := s.reg.frame_rev 0 0 z
  rw [neg_zero] at y f
  have p : AxK.revMᵀ * AxK.revM = 1 := by rw [AxK.transpose_revM,AxK.revM_mul_self]
  have e := congruence _ (g (a.send 0 0 z)) (a.frame 0 0 z) p
  rw [AxK.transpose_revM] at e
  change a.met g (Belt.mirror z) = _
  unfold Belt.met Belt.pull
  rw [y,f,k.rev (in_patch hz _ _)]
  rw [Matrix.transpose_mul, show Belt.signM = mask from rfl,mask_transpose,← e]
  simp only [mul_assoc]

theorem Slip.paired (s : Slip a h d) (k : Symmetries g (patch a h)) (b : Boost K) :
    Paired h (b.pp a g) :=
  fun _ hz =>
    ⟨symm_basis _ _ (symm_basis _ _ (k.symm (in_patch hz _ _))),
      change_basis _ _ _ (s.flip_met k hz) (commute b)⟩

theorem Slip.shift (s : Slip a h d) (t y z) :
    a.send t y z = AxK.shiftT t (a.send 0 y z) := by
  simpa only [zero_add,add_zero,AxK.rot_zero] using s.reg.send_shift t 0 0 y z

theorem Slip.pull (s : Slip a h d) (k : Symmetries g (patch a h))
    (t y) {z} (hz : z ∈ h.base) :
    a.pull g t y z = a.met g z := by
  have i := s.reg.send_shift t y 0 0 z
  have f := s.reg.frame_shift t y 0 0 z
  simp only [zero_add] at i f
  unfold Belt.met Belt.pull
  rw [i,f,← s.shift,(k.toric (in_patch hz _ _)).axial]
  rw [s.shift t, (k.toric (in_patch hz _ _)).time]
  exact congruence _ _ _ (by rw [AxK.transpose_rotM, ← AxK.rotM_add,
    neg_add_cancel,AxK.rotM_zero])

end

theorem pp_ad (b : Boost K) {U w}
    (h : Adapted w U (a.met g)) :
    Adapted w U (b.pp a g) :=
  ((Adapted.const _).mul h).mul (.const _)

omit [Request] [Design] [Block] [Ridge] [Loop] in
theorem move_price {X Y B : KMat 4 4} {p q}
    (b : Price q B) (v : Price p (X - Y)) :
    Price (p + 2*q) (Bᵀ * X * B - Bᵀ * Y * B) := by
  have t : Price q Bᵀ := fun i j => b j i
  rw [show p + 2*q = q+p+q by ring, ← sub_mul, ← mul_sub]
  exact (t.matMul v).matMul b

theorem price_pp {b : Boost K} {z p q}
    (cost : Price q (b.basis a))
    (v : Price p (a.met g z - a.met g' z)) :
    Price (p + 2*q) (b.pp a g z - b.pp a g' z) :=
  move_price cost v

theorem Slip.price_met [GenericTheory] (s : Slip a h d)
    {p : ℝ} (v : ∀ x ∈ patch a h, Price p (g x - g' x))
    (z) (hz : z ∈ h.base) :
    Price p (a.met g z - a.met g' z) := by
  have b := s.reg.frame_bound 0 0 (s.small hz)
  have t := price_size.mp ((Shadows.ofNat 2).price.of_le (size_nonneg _) b)
  simpa only [Belt.met,Belt.pull,mul_zero,add_zero] using move_price t (v _ (in_patch hz 0 0))

/-! ## Raw input -/

omit [Request] [Design] [Block] [Ridge] [Loop] in
theorem pin_rate (U) : ShiftRate 0 U (pin (0:K) 0) := by
  refine .pi ?_
  intro i; fin_cases i
  · exact .const _
  · exact .const _
  · exact (ShiftRate.id le_rfl).apply 0
  · exact (ShiftRate.id le_rfl).apply 1

theorem Slip.pin_maps (s : Slip a h d) :
    MapsTo (pin 0 0) h.base Belt.patch := by
  intro z hz
  change size (bot2 (pin 0 0 z)) ≤ 20
  rw [bot_pin]; exact s.small hz

theorem Slip.pin_near (s : Slip a h d) {z} (hz : z ∈ h.base) :
    NearZ (pin 0 0 z) Belt.patch := by
  refine ⟨0,fun x hx => ?_⟩
  have v := bot_disc hx
  rw [bot_pin] at v
  exact s.small (base_bank _ hz v)

theorem frame_pin : (fun z => a.frame4 (pin 0 0 z)) = a.frame 0 0 := by
  funext z
  rw [Belt.frame4,bot_pin]; rfl

theorem Slip.met_rate [ArcTheory] (s : Slip a h d)
    {w} (hw : 0 ≤ w) (r : Rate w (patch a h) g) :
    Adapted w h.base (a.met g) := by
  have f := s.reg.send_rate.comp (pin_rate _) s.pin_maps le_rfl
  have b := s.reg.frame_rate.comp_shift (pin_rate _) s.pin_maps le_rfl le_rfl
  simp only [send_pin,add_zero] at f
  rw [frame_pin,add_zero] at b
  have t := r.comp_shift f (fun _ hz => in_patch hz 0 0) le_rfl hw
  rw [zero_add] at t
  have B := b.toAdapted.mono hw
  exact (B.transpose.mul t.toAdapted).mul B

omit [Request] [Design] [Block] [Ridge] [Loop] in
theorem draw_pin (z) : DrawsAt (pin (0:K) 0) (pin 0 0) z := by
  refine .pi ?_
  intro i; fin_cases i
  · exact .const .zero
  · exact .const .zero
  · exact (DrawsAt.id (a := z)).apply 0
  · exact (DrawsAt.id (a := z)).apply 1

theorem Slip.draw {r : Hy BeltR} (s : Slip a h d) (l : a.Link r)
    {z} (hz : z ∈ h.base) :
    DrawsAt (a.send 0 0) (r.send 0 0) z ∧ DrawsAt (a.frame 0 0) (r.frame 0 0) z := by
  have n := s.pin_near hz
  have t := s.reg.transfer l
  have p := (t.send.drawsAt t.send_tame n).comp (f := pin 0 0) (draw_pin z)
  have q := (t.frame.drawsAt t.frame_tame n).comp (f := pin 0 0) (draw_pin z)
  simp only [Belt.send4,BeltR.send4,bot_pin] at p
  simp only [Belt.frame4,BeltR.frame4,bot_pin] at q
  exact ⟨p,q⟩

variable {r : Hy BeltR} {R : Hy MetricR} {w : ℝ}

theorem Slip.cuts [TransferTheory] [ArcTheory] (s : Slip a h d) (l : a.Link r)
    (hw : d ≤ w) (t : RateZ R (patch a h) (-w) w) :
    Rate w (patch a h) (shadowMetric R) ∧
    Cut w h.base (a.met (shadowMetric R)) (r.met R) := by
  have b := s.bank.mono hw
  have c : Cut w _ (shadowMetric R) R := cut_shadow t b
  have v : Rate w (patch a h) (shadowMetric R) :=
    ⟨c.adapted,fun x hx _ hy => price_shadow t (b x hx hy)⟩
  refine ⟨v,?_,(s.met_rate (s.reg.w_nonneg.trans hw) v).hol⟩
  intro z hz
  obtain ⟨y,f⟩ := s.draw l hz
  have g := (c.draw _ (in_patch hz 0 0)).comp (f := a.send 0 0) y
  exact (f.transpose.matrix_mul g).matrix_mul f

def basisR (a : BeltR) (b : Boost ℝ) : Mat 4 4 :=
  diag2 (Matrix.of <| vec2
    (vec2 (b.ut / a.len / √3) 0)
    (vec2 (3 * b.uz / a.len) (3 * b.vz / a.len))) 1

def ppR (a : BeltR) (b : Boost ℝ) (g : MetricR) : Sheet ℝ :=
  fun z => (basisR a b)ᵀ * a.met g z * basisR a b

variable {b : Boost K} {B : Hy (Boost ℝ)}

omit [Ridge] in
theorem len_reads (l : a.Link r) : Reads a.len r.len :=
  (l.pow _).mul ((Reads.real _).congr (l.lane.mono fun e => congrArg Loop.L e.symm))

omit [Ridge] in
theorem basis_reads (l : a.Link r) (m : b.Link B) (p : 0 < a.len) :
    Reads (b.basis a) (basisR r B) := by
  have t := len_reads l
  have s : 0 < K.real (√3) := (Shadows.real _).pos (by positivity)
  intro i j
  fin_cases i <;> fin_cases j
  · exact (m.ut.div t p.ne').div (.real _) s.ne'
  · exact .zero
  · exact .zero
  · exact .zero
  · exact ((Reads.ofNat 3).mul m.uz).div t p.ne'
  · exact ((Reads.ofNat 3).mul m.vz).div t p.ne'
  all_goals first | exact .zero | exact .one

theorem Slip.cut_pp (s : Slip a h d) (l : a.Link r) (m : b.Link B)
    (v : Cut w h.base (a.met g) (r.met R)) :
    Cut w h.base (b.pp a g) (ppR r B R) where
  hol := (pp_ad b v.adapted).hol
  draw z hz :=
    let t := DrawsAt.const (a := z) (basis_reads l m s.reg.len_pos)
    (t.transpose.matrix_mul (v.draw z hz)).matrix_mul t

end

/-! ## An inverse bound -/

/-- Standard bound for inverse metric. -/
def Shield (H : ℝ) :=
  ∀ F : Mat 4 4, ‖F‖ ≤ 2 → ‖F * (eta 4)⁻¹ * Fᵀ‖ < H

theorem shield : ∀ᶠ H in atTop, Shield H := by
  have c : Continuous (fun F : Mat 4 4 => F * (eta 4)⁻¹ * Fᵀ) := by fun_prop
  obtain ⟨b,hb⟩ := (isCompact_closedBall 0 2).exists_bound_of_continuousOn c.continuousOn
  filter_upwards [eventually_gt_atTop b] with H h
  exact fun F f => (hb F (by simpa)).trans_lt h

theorem push_inv [Zoom] {g f : KMat 4 4} (t : f.det ≠ 0) :
    g⁻¹ = f * ((fᵀ * g * f)⁻¹) * fᵀ := by
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← mul_assoc f,
    Matrix.mul_nonsing_inv f (isUnit_iff_ne_zero.mpr t), one_mul, mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (by rwa [Matrix.det_transpose])), mul_one]

theorem shadow_push [Zoom] {u v : KMat 4 4} {F M} (f : Shadows u F)
    (m : Shadows v M) (d : M.det ≠ 0) :
    Shadows (u * v⁻¹ * uᵀ) (F * M⁻¹ * Fᵀ) := by
  have i := continuousAt_matrix_inv M (by
    rw [show Ring.inverse = (Inv.inv : ℝ → ℝ) from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ d)
  have t : Reads uᵀ (rep u)ᵀ := fun i j => (Reads.rep u) j i
  apply (((Reads.rep _).mul ((Reads.rep _).inv_mat ((shadow_det m).ne_zero d))).mul t).shadows
  exact ((f (.rep _)).mul (i.tendsto.comp (m (.rep _)))).mul
    ((continuous_id.matrix_transpose.tendsto F).comp (f (.rep _)))

theorem shield_applies [Zoom] [GenericTheory] {u v : KMat 4 4} {H}
    (b : Shield H) (f : size u ≤ 2) (m : Shadows v (eta 4)) :
    size (u * v⁻¹ * uᵀ) < K.real H := by
  obtain ⟨_,s⟩ := limited_size.mp ((Shadows.ofNat 2).limited.of_le (size_nonneg _) f)
  have d : (eta 4).det ≠ 0 := by
    rw [eta,Matrix.det_diagonal]
    refine Finset.prod_ne_zero_iff.mpr (fun i _ => ?_)
    split <;> norm_num
  exact (shadow_size (shadow_push s m d)).lt (.real _) (b _ ((shadow_size s).le (.ofNat _) f))

section
variable [Request] [Design] [Block] [Ridge] [Loop] [Zoom]
variable {a : Belt} {h : Harbor} {d : ℝ} {g : MetricK}

theorem Slip.inv_bound [GenericTheory] [AxK.Theory]
    (s : Slip a h d) (k : Symmetries g (patch a h))
    {H} (b : Shield H) (near : ∀ z ∈ h.base, High 0 (a.met g z - keta 4))
    {x} (hx : x ∈ patch a h) :
    size (g x)⁻¹ < K.real H := by
  obtain ⟨z,hz,t,y,rfl⟩ := hx
  rw [push_inv (s.reg.frame_det t y (s.small hz)).low.ne_zero]
  apply shield_applies b (s.reg.frame_bound t y (s.small hz))
  change Shadows (a.pull g t y z) _
  rw [s.pull k t y hz]
  exact shifts (near z hz) (read_eta _).shadow_const
end

/-! ## Hessian bounds -/

section
variable [Zoom]

/-- Rescaled Cartesian derivatives. -/
def blow (scale : K) (g : MetricK) (x : KV 4) (n : ℕ) (v : Fin n → KV 4) :=
  scale^n • iterZ n g x v

def Strength (scale : K) (U : Set (KV 4)) (g : MetricK) :=
  ∀ x ∈ U, ∀ n ≤ 2, ∀ v, Limited v → Limited (blow scale g x n v)

def Guard (scale : K) (U : Set (KV 4)) (g : MetricK) (H : ℝ) :=
  ∀ x ∈ U, ∀ n ≤ 2, ∀ v, size v ≤ 1 → size (blow scale g x n v) < K.real H

variable {scale : K} {U : Set (KV 4)} {g g' : MetricK} {w : ℝ}

theorem Strength.rate [GenericTheory] (s : Strength scale U g)
    (ad : Adapted w U g) (b : Bank w U) (hw : 0 ≤ w) :
    Rate w U g := by
  refine ⟨ad,fun x hx y hy => ?_⟩
  have m := s y (b x hx hy) 0 (by decide) 0 .zero
  rw [blow,pow_zero,one_smul,iterZ_zero] at m
  exact (price_size.mp (limited_size.mpr m).price).mono (neg_nonpos.mpr hw)

def QuietMove (scale : K) (U : Set (KV 4)) (g' g : MetricK) :=
  ∀ x ∈ U, ∀ n ≤ 2, ∀ v, Price 0 v → High 0 (blow scale g' x n v - blow scale g x n v)

theorem quiet_move [ArcTheory]
    (s : Price 0 scale) (b : Bank w U) (hw : 0 ≤ w)
    (a : Adapted w U g) (a' : Adapted w U g')
    {r} (hr : 2*w < r) (p : ∀ x ∈ U, Price r (g' x - g x)) :
    QuietMove scale U g' g := by
  intro x hx n hn v hv
  rw [blow,blow,← smul_sub, ← (a'.atZ hx).iterZ_sub (a.atZ hx)]
  apply ((s.pow n).smul (price_iter (a'.sub a).hol b p hx n v hv)).high
  rw [mul_zero,zero_add]
  exact sub_pos.mpr ((mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hw).trans_lt hr)

theorem Strength.change (s : Strength scale U g) (q : QuietMove scale U g' g) :
    Strength scale U g' := by
  intro x hx n hn v hv
  obtain ⟨_,d⟩ := s x hx n hn v hv
  exact (shifts (q x hx n hn v hv.price) d).limited

theorem Guard.change [GenericTheory] {H}
    (s : Guard scale U g (H-1)) (q : QuietMove scale U g' g) :
    Guard scale U g' H := by
  intro x hx n hn v hv
  have t := q x hx n hn v (price_size.mp (Shadows.one.price.of_le (size_nonneg _) hv))
  rw [← sub_add_cancel (blow _ g' x n v) (blow _ g x n v)]
  refine (size_add_le _ _).trans_lt ?_
  have p := (high_size.mpr t).shadows.lt .one zero_lt_one
  refine (add_lt_add p (s x hx n hn v hv)).trans_eq ?_
  rw [map_sub,map_one,add_sub_cancel]

section
variable {A R : Type} [Reps A R]

/- Internal sandwich. -/

omit [Zoom] in
theorem wedge {v V : Set A} (t : Hy (Set R))
    (small : ∀ a ∈ v, Ev (rep a ∈ t))
    (big : ∀ x : Hy R, Ev (x ∈ t) → ∃ a ∈ V, Reads a x) :
    ∃ w, CompactZ w ∧ v ⊆ w ∧ w ⊆ V := by
  refine ⟨{a ∈ V | ∃ x : Hy R, Ev (x ∈ t) ∧ Reads a x},
    ⟨t,?_,fun ha => ha.2⟩,?_,fun _ ha => ha.1⟩
  · intro x hx
    obtain ⟨_,ha,r⟩ := big x hx
    exact ⟨_,⟨ha,x,hx,r⟩,r⟩
  · intro a ha
    obtain ⟨b,hb,r⟩ := big _ (small a ha)
    obtain rfl := r.uniq (.rep a)
    exact ⟨hb,_,small _ ha,.rep _⟩

variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable [NormedAddCommGroup R] [NormedSpace ℝ R] [RepsCart A R] [HasSupNorm A R]

theorem finite_wedge [GenericTheory] {r : K} (l : Limited r) :
    ∃ v : Set A, CompactZ v ∧ {a | size a ≤ r} ⊆ v ∧ v ⊆ {a | Limited a} := by
  obtain ⟨b,h⟩ := l.bound
  refine wedge {x | ‖x‖ < b} (fun a ha => (Reads.rep a).size.ev_lt (.real _)
    ((show size a ≤ r from ha).trans_lt ((le_abs_self _).trans_lt h))) ?_
  intro x hx
  have t : Ev (‖x‖ ≤ b) := hx.mono fun h => le_of_lt h
  obtain ⟨a,s⟩ := (mod_norm t).exists_norm_value (A := A)
  exact ⟨a,limited_size.mp ((Limited.real _).of_le (size_nonneg _) (s.size.le (.real _) t)),s⟩
end

theorem shift_blow (k : Symmetries g U) {x} (h : NearZ x U) (t n v) :
    blow scale g (AxK.shiftT t x) n v = blow scale g x n v := by
  have e (x) : AxK.shiftT t x = x + vec4 t 0 0 0 := by
    funext i; fin_cases i
    · rfl
    all_goals exact (add_zero _).symm
  rw [blow,blow,e,← iterZ_add_const]
  congr 1
  exact iterZ_congr (eventually_of_mem (mem_nhdsZ.mpr h) (fun _ hx =>
    ((congrArg g (e _)).symm.trans ((k.toric hx).time t)))) n v

variable [GenericTheory]

theorem bounded_compact {A R : Type} [Reps A R] {U} {f : A → K}
    (c : CompactZ U) (l : LiftsOn f U) (b : ∀ x ∈ U, Limited (f x)) :
    ∀ᶠ H in atTop, ∀ x ∈ U, f x < K.real H := by
  rcases U.eq_empty_or_nonempty with rfl|h
  · simp
  obtain ⟨x,hx,g⟩ := c.exists_isMaxOn h l
  obtain ⟨a,t⟩ := (b x hx).bound
  filter_upwards [eventually_gt_atTop a] with _ v y hy using
    (g hy).trans_lt ((le_abs_self _).trans_lt (t.trans (K.real_strictMono v)))

theorem Strength.compact [TransferTheory] [FilterTheory]
    (s : Strength scale U g) (ad : Adapted w U g) (b : Bank w U)
    {V} (c : CompactZ V) (sub : V ⊆ U) :
    ∀ᶠ H in atTop, Guard scale V g H := by
  suffices t : ∀ n : Fin 3, ∀ᶠ H in atTop, ∀ x ∈ V, ∀ v, size v ≤ 1 →
      size (blow scale g x n v) < K.real H from
    (eventually_all.mpr t).mono fun _ t x hx n hn => t ⟨n,Nat.lt_succ_of_le hn⟩ x hx
  intro n
  obtain ⟨T,k,small,big⟩ := finite_wedge (A := Fin n.val → KV 4) Limited.one
  let f := fun x : KV 4 × (Fin n.val → KV 4) => size (blow scale g x.1 n x.2)
  have l : LiftsOn f (V ×ˢ T) :=
    (lifts_size.comp ((LiftsOn.const _).smul
      (ad.lifts.iterZ_local (fun x hx => ⟨b x hx,ad.hol x hx⟩) n.val))
      (mapsTo_univ _ _)).mono (prod_mono sub (subset_univ _))
  have d := bounded_compact (c.prod k) l (fun x hx =>
    limited_size.mpr (s x.1 (sub hx.1) n.val (Nat.le_of_lt_succ n.isLt) x.2 (big hx.2)))
  exact d.mono fun _ h x hx v hv => h (x,v) ⟨hx,small hv⟩

variable [Request] [Design] [Block] [Ridge] [Loop]
variable {a : Belt} {h : Harbor} {d : ℝ}

theorem Slip.compact_image (s : Slip a h d)
    {Y Z} (y : CompactZ Y) (z : CompactZ Z) (v : Z ⊆ h.base) :
    CompactZ (Function.uncurry (a.send 0) '' (Y ×ˢ Z)) := by
  refine (y.prod z).image ?_
  have p : LiftsOn (fun x => pin 0 x.1 x.2) (Y ×ˢ Z) := by
    refine .pi ?_
    intro i; fin_cases i
    · exact .const _
    · exact .fst .id
    · exact (LiftsOn.snd .id).apply 0
    · exact (LiftsOn.snd .id).apply 1
  have l := s.reg.send_rate.lifts.comp p (fun x hx =>
    show size (bot2 (pin 0 x.1 x.2)) ≤ 20 by rw [bot_pin]; exact s.small (v hx.2))
  exact l.congr (fun _ _ => send_pin _ _ _)

variable [AxK.Theory]

theorem short_y (t y z) :
    ∃ y', size y' ≤ 2*K.pi ∧ a.send t y z = a.send t y' z := by
  obtain ⟨k,h,u,v⟩ := IntK.exists_floor (y/(2*K.pi))
  have r := mul_pos (show (0:K)<2 by norm_num) K.pi_pos
  rw [le_div_iff₀ r] at u
  rw [div_lt_iff₀ r,add_mul,one_mul] at v
  refine ⟨y - k * (2*K.pi), ?_,?_⟩
  · rw [size_k,abs_of_nonneg (sub_nonneg.mpr u)]
    linarith only [v]
  · unfold Belt.send
    refine Eq.trans ?_ (AxK.polar_shiftZ_period _ h)
    congr 1
    funext i; fin_cases i
    · rfl
    · exact (sub_add_cancel _ _).symm
    · rfl
    · rfl

theorem Slip.guard [TransferTheory] [FilterTheory]
    (s : Slip a h d)
    (k : Symmetries g (patch a h))
    (f : Strength scale (patch a h) g)
    (ad : Adapted w (patch a h) g)
    (hw : d ≤ w)
    {V Z} (small : V ⊆ Z) (z : CompactZ Z) (v : Z ⊆ h.base) :
    ∀ᶠ H in atTop, Guard scale (Wing.patch a V) g H := by
  have l : Limited (2*K.pi) := (Shadows.ofNat 2).limited.mul (.real _)
  obtain ⟨_,y,p,_⟩ := finite_wedge (A := K) l
  have b := s.bank.mono hw
  have i := f.compact ad b (s.compact_image y z v)
    (image_subset_iff.mpr fun _ hx => in_patch (v hx.2) _ _)
  refine i.mono ?_
  rintro H d _ ⟨z,hz,t,y,rfl⟩ n hn e he
  obtain ⟨r,c,u⟩ := short_y (a := a) t y z
  have m := b.wide.near (in_patch (v (small hz)) 0 r)
  rw [u,s.shift,shift_blow k m]
  exact d _ ⟨(r,z),⟨p c,small hz⟩,rfl⟩ n hn e he

omit [GenericTheory] [AxK.Theory] in
theorem Calibrated.sandwich {l} {u : Route l} (c : Calibrated u) :
    ∃ Z, CompactZ Z ∧ u.h.base ⊆ Z ∧ Z ⊆ u.hull :=
  wedge u.pad
    (fun _ ⟨_,hy,s⟩ => s.tendsto (.rep _) (mem_interior_iff_mem_nhds.mp (c.opened.room hy)))
    (fun _ => c.hull_reads)

omit [AxK.Theory] in
theorem Guard.sturdy {e : Engine} {P : Pattern} {H : ℝ}
    (g : Guard ((e.belt P).len / e.mag.h) (e.patch P) e.g H)
    (i : ∀ x ∈ e.patch P, size (e.g x)⁻¹ < K.real H) :
    e.Sturdy P (K.real H) where
  inv := i _
  cart {x} hx n hn v hv := by
    have h := g x hx n hn v ((size_fun_le zero_le_one).mpr hv)
    rw [blow,size_smul] at h
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) (size_nonneg _)).trans_lt h
end

section
variable [Request] [Design] [Block] [Ridge] [Loop]

/-- Normalization for the Hessian bounds on block. -/
def yard (l : Lane) := (Belt.base l).len / hZ

theorem Slip.strength {l : Lane} {h d g}
    (s : Slip (.base l) h d) (m : HessCart l g) :
    Strength (yard l) (patch (.base l) h) g := by
  intro x hx n hn v hv
  have t := m x (s.area hx) n hn v hv
  rw [blow,yard,Belt.len,mul_comm _ (K.real _),mul_div_assoc,mul_pow,mul_smul]
  exact ((Limited.real _).pow n).smul t

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Skiff
