module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Observation
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Changing seams (Hb3)

Work on a periodic metric. First move finitely many seams by following the
step, or its restriction to one wing. Both ways — forward and backward
in time — since this is locally invertible; and likewise in converging
families. Keep track of spin on a wing.

Then for a pinned cell characterize continued stay in the box towards
one end. In particular we detect continuous families of such stays by
two criteria — one very late (uniform convergence in the tail), one on
a single seam — using finite motion to rule out excursions.

`Journey` is a cell, metric, and initial observation. Some terminology:

* `Seat`: visiting the box on a seam, in given coordinates
* `Approach`: visitors tend to an expected value in coordinates
  (on a wing, or in the whole box for `Sliding`)
* `Land`: convergence of samples (directions at a particular seam)
* `Cruise`: continued stay in the box up to one end
* `Fleet`: converging visits with cruise
* `Landing`: uniform landing in the tail

Provider for `TailAPI`. `Address.align` will also be useful for changing
cells.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology ContDiff FastInstances FastInstances.Normed
open scoped Matrix.Norms.Elementwise FastInstances.Elementwise
open scoped Snappy

open Bichar hiding Phase

/-! ## Visits to the box -/

/-- A ray in the presence of a cell. -/
structure Journey where
  c : Cell
  p : ℝ
  g : Met
  t : ℝ
  y : Bichar.Phase

def Address.trip (a : Address) (c : Cell) (p : ℝ) (g : Met) (s : End) : Journey :=
  ⟨c, p, g, a.x.1, a.direction c p g s⟩

structure Cell.Loop (c : Cell) (p : ℝ) (g : Met) : Prop where
  valid : c.Valid p g
  per : Function.Periodic g (tx p 0)

lemma Cell.Pinned.loop {c : Cell} {p g} (h : c.Pinned p g) : c.Loop p g := ⟨h.valid, h.per⟩

variable {c : Cell} {p : ℝ} {g : Met} {s : End} {a : Address}

lemma seam_add (p) (j : ℤ) : ((j+1:ℤ):ℝ) * p = p + j*p := by
  rw [Int.cast_add, Int.cast_one, add_mul, one_mul, add_comm]

lemma Cell.Loop.step (h : c.Loop p g) (j : ℤ) {u} (hu : ‖u‖ ≤ c.win.r) :
    Lives g (j*p) (c.dir u) ((j+1:ℤ)*p) ∧
      pRay g (j*p) (c.dir u) ((j+1:ℤ)*p) = c.dir (c.chart.step u) := by
  rw [← zero_add (j*p), seam_add, Echo.lives h.per, Echo.pRay h.per]
  exact ⟨h.valid.lives_dir (h.valid.outer hu), h.valid.seam hu⟩

namespace Journey

abbrev Ready (r : Journey) := r.c.Loop r.p r.g

def sample (r : Journey) (j : ℤ) := pRay r.g r.t r.y (j*r.p)
def x (r : Journey) (j : ℤ) := r.c.coords (r.sample j)

def visit (r : Journey) (j : ℤ) : Prop :=
  Lives r.g r.t r.y (j*r.p) ∧ r.c.inside (r.sample j)

/-- Visit in specified box coordinates. -/
structure Seat (r : Journey) (j : ℤ) (u : BP) : Prop where
  bound : ‖u‖ < r.c.win.r
  lives : Lives r.g r.t r.y (j*r.p)
  eq : r.sample j = r.c.dir u

variable {r : Journey} {j : ℤ} {u v : BP}

lemma visit.seat (h : r.visit j) (hr : r.Ready) : r.Seat j (r.x j) :=
  ⟨h.2.2.2, h.1, ((hr.valid.dir_coords h.2).trans (normed_eq h.1.rad_pRay)).symm⟩

lemma Seat.visit (h : r.Seat j u) (hr : r.Ready) : r.visit j :=
  ⟨h.lives, h.eq.symm ▸ hr.valid.inside_dir h.bound⟩

lemma Seat.x (h : r.Seat j u) (hr : r.Ready) : r.x j = u :=
  (congrArg r.c.coords h.eq).trans (hr.valid.coords_dir (hr.valid.outer h.bound.le))

lemma Seat.next (h : r.Seat j u) (hr : r.Ready) :
    Lives r.g r.t r.y ((j+1:ℤ)*r.p) ∧
      r.sample (j+1) = r.c.dir (r.c.chart.step u) := by
  obtain ⟨hl, he⟩ := hr.step j h.bound.le
  rw [← h.eq] at hl he
  have hu := h.lives.p_iff.mp hl
  exact ⟨hu, (h.lives.p_comp hu).symm.trans he⟩

lemma Seat.pair (h : r.Seat j u) (hr : r.Ready) (hv : r.Seat (j+1) v) :
    r.c.chart.step u = v := by
  have hn := (hr.valid.chart.step h.bound.le).1
  rw [← hv.x hr, Journey.x, (h.next hr).2, hr.valid.coords_dir hn.le]

lemma seat_next_iff (hr : r.Ready) (hu : ‖u‖ < r.c.win.r) (hv : ‖v‖ < r.c.win.r)
    (e : r.c.chart.step u = v) : r.Seat j u ↔ r.Seat (j+1) v := by
  subst v
  constructor
  · intro h
    exact ⟨hv, (h.next hr).1, (h.next hr).2⟩
  · intro h
    obtain ⟨l, e⟩ := hr.step j hu.le
    have l' := l.p_rev
    have he := l.p_back.trans (normed_eq (r.c.unit _))
    rw [e, ← h.eq] at l' he
    have h' := h.lives.p_iff.mp l'
    exact ⟨hu, h', (h.lives.p_comp h').symm.trans he⟩

/-- Address at a visit to a wing. -/
def ticket (r : Journey) (s : End) (j : ℤ) := r.c.decode r.p r.g s j r.t r.y

variable {w : Wing}

lemma Seat.ticket (h : r.Seat j (s.embed w)) (hr : r.Ready) :
    (r.ticket s j).x.2 = w :=
  (congrArg s.project (h.x hr)).trans (s.project_embed _)

lemma Seat.start (h : r.Seat j (s.embed w)) (hr : r.Ready) :
    (r.ticket s j).start r.c s = r.sample j :=
  (congrArg (fun x => r.c.dir (s.embed x)) (h.ticket hr)).trans h.eq.symm

lemma Seat.read (h : r.Seat j (s.embed w)) (hr : r.Ready) :
    (r.ticket s j).Good r.c r.p r.g s ∧
    (r.ticket s j).direction r.c r.p r.g s = normed r.y := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [h.ticket hr, ← s.norm_embed]
    exact h.bound
  · rw [h.start hr]
    exact h.lives.p_rev
  · rw [Address.direction, h.start hr]
    exact h.lives.p_back

end Journey

lemma Address.Good.seat (h : a.Good c p g s) :
    (a.trip c p g s).Seat a.i (s.embed a.x.2) :=
  ⟨h.bound_u, h.lives.p_rev, h.seam⟩

lemma Address.trip_shift (j : ℤ)
    (e : (a.shift c p g s j).direction c p g s = a.direction c p g s) :
    (a.shift c p g s j).trip c p g s = a.trip c p g s := by
  rw [trip, e]
  rfl

lemma Address.Travels.seat {k} (h : a.Travels c p g s k) (j : ℤ) (hj : j ∈ uIcc a.i k) :
    (a.trip c p g s).Seat j (s.embed (a.shift c p g s j).x.2) := by
  obtain ⟨ha, he⟩ := h.2.2 j hj
  rw [← trip_shift j he]
  exact ha.good.seat

/-! ## Finite journeys with variation -/

lemma propagate {i k : ℤ} {P : ℤ → Prop} (hi : P i)
    (h : ∀ j, j ∈ uIcc i k → j+1 ∈ uIcc i k → (P j ↔ P (j+1))) :
    ∀ j ∈ uIcc i k, P j := by
  intro j
  induction j using Int.inductionOn' (b := i) with
  | zero => exact fun _ => hi
  | succ j hj ih =>
    intro hk
    have hx : j ∈ uIcc i k := ⟨left_mem_uIcc.1.trans hj, le_trans (by omega : j ≤ j+1) hk.2⟩
    exact (h j hx hk).mp (ih hx)
  | pred j hj ih =>
    intro hk
    have hx : j ∈ uIcc i k := ⟨le_trans hk.1 (by omega), hj.trans left_mem_uIcc.2⟩
    exact (h _ hk (by simpa)).mpr (by simpa using ih hx)

variable {ι : Type} {l : Filter ι} {r : Journey} {R : ι → Journey}

namespace Journey

structure Varies (l : Filter ι) (R : ι → Journey) (r : Journey) : Prop where
  ready : r.Ready
  eventually : ∀ᶠ i in l, (R i).Ready
  box : TendsBox 1 l (fun i => (R i).c) r.c

structure Land (l : Filter ι) (R : ι → Journey) (j : ℤ) (y : Bichar.Phase) : Prop where
  lives : ∀ᶠ i in l, Lives (R i).g (R i).t (R i).y (j*(R i).p)
  sample : Tendsto (fun i => (R i).sample j) l (𝓝 y)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Approach (l : Filter ι) (R : ι → Journey) (e : E →L[ℝ] BP) (j : ℤ) (z : E) : Prop :=
  ∃ Z, Tendsto Z l (𝓝 z) ∧ ∀ᶠ i in l, (R i).Seat j (e (Z i))

abbrev Sliding (l : Filter ι) (R : ι → Journey) (r : Journey) (j : ℤ) :=
  Approach l R (.id ..) j (r.x j)

namespace Varies
open SmoothBranching.Extensions

variable (h : Varies l R r) {j : ℤ}
include h

lemma bound {u : BP} (hu : ‖u‖ < r.c.win.r) {U} (t : Tendsto U l (𝓝 u)) :
    ∀ᶠ i in l, ‖U i‖ < (R i).c.win.r := by
  filter_upwards [t.norm.eventually (gt_mem_nhds hu), h.box.fixed] with i h₁ h₂
  rwa [h₂.1]

lemma across [CompleteSpace E] {e : E →L[ℝ] BP} {z z' : E}
    (hz : r.Seat j (e z)) (hz' : r.Seat (j+1) (e z')) (hinj : Function.Injective e)
    {F : Journey → E → E} (tf : TendsCAt 1 l (fun i => F (R i)) (F r) z)
    (jac : Function.Bijective (fderiv ℝ (F r) z))
    (step : ∀ r : Journey, r.Ready → ∀ x, ‖e x‖ < r.c.win.r →
      r.c.chart.step (e x) = e (F r x)) :
    Approach l R e j z ↔ Approach l R e (j+1) z' := by
  have hv : z' = F r z := hinj ((hz.pair h.ready hz').symm.trans (step _ h.ready z hz.bound))
  subst z'
  constructor
  · rintro ⟨X, tx, hx⟩
    have ty := tf.tendsto_apply tx
    refine ⟨_, ty, ?_⟩
    filter_upwards [hx, h.eventually, h.bound hz'.bound ((e.continuous.tendsto _).comp ty)]
      with i hi hr hy
    exact (seat_next_iff hr hi.bound hy (step _ hr _ hi.bound)).mp hi
  · rintro ⟨Y, ty, hy⟩
    obtain ⟨H, _, tH, _, h₀, hf, _⟩ := tf.exists_inverse le_rfl (inv_of_bij jac)
    have tx := tH.tendsto_apply ty
    rw [h₀.self_of_nhds] at tx
    refine ⟨_, tx, ?_⟩
    filter_upwards [hy, h.eventually, h.bound hz.bound ((e.continuous.tendsto _).comp tx),
      (tendsto_id.prodMk ty).eventually hf] with i hi hr hx (he : F _ (H _ _) = _)
    exact (seat_next_iff hr hx hi.bound ((step _ hr _ hx).trans (congrArg e he))).mpr hi

lemma full (h₀ : r.visit j) (h₁ : r.visit (j+1)) :
    Sliding l R r j ↔ Sliding l R r (j+1) :=
  h.across (F := fun r => r.c.chart.step) (h₀.seat h.ready) (h₁.seat h.ready)
    (fun _ _ => id) (h.box.step _ h₀.2.2.2.le)
    (h.ready.valid.chart.dynamics.jac _ h₀.2.2.2.le) (fun _ _ _ _ => rfl)

lemma wing {v w} (h₀ : r.Seat j (s.embed v)) (h₁ : r.Seat (j+1) (s.embed w)) :
    Approach l R s.embed j v ↔ Approach l R s.embed (j+1) w := by
  have hz := h₀.bound
  apply h.across (F := fun r => r.c.chart.flap s) h₀ h₁
    (Function.LeftInverse.injective (s.project_embed))
  · exact (s.embed.contDiff.contDiffAt.tendsCAt.andThen (h.box.step _ hz.le)).post
      s.project.contDiff.contDiffAt
  · rw [s.norm_embed] at hz
    exact h.ready.valid.chart.jac_flap s hz
  · intro q hq x hx
    rw [s.norm_embed] at hx
    exact hq.valid.chart.step_embed s hx.le

lemma land_iff (hv : r.visit j) :
    Land l R j (r.sample j) ↔ Sliding l R r j := by
  have t := boxConvergence h.box h.ready.valid
  constructor
  · intro hg
    refine ⟨_, (t.coords hv.2).tendsto_apply hg.sample, ?_⟩
    filter_upwards [(tendsto_id.prodMk hg.sample).eventually (t.inside hv.2), h.eventually,
      hg.lives] with i hi hr hl
    exact visit.seat ⟨hl, hi⟩ hr
  · rintro ⟨X, tx, hx⟩
    have hu := hv.seat h.ready
    refine ⟨hx.mono (fun _ hi => hi.lives), ?_⟩
    rw [hu.eq]
    exact ((t.dir (h.ready.valid.outer hu.bound.le)).tendsto_apply tx).congr'
      (hx.mono fun _ hi => hi.eq.symm)

lemma delays {i k : ℤ} (hv : ∀ j ∈ uIcc i k, r.visit j) (hi : Sliding l R r i) :
    ∀ j ∈ uIcc i k, Sliding l R r j :=
  propagate hi fun _ h₀ h₁ => h.full (hv _ h₀) (hv _ h₁)

lemma visits (h₀ : Sliding l R r j) : ∀ᶠ i in l, (R i).visit j := by
  obtain ⟨_, _, hx⟩ := h₀
  filter_upwards [hx, h.eventually] with i hi hr using hi.visit hr

lemma coords (h₀ : Sliding l R r j) :
    Tendsto (fun i => (R i).x j) l (𝓝 (r.x j)) := by
  obtain ⟨_, tu, hx⟩ := h₀
  apply tu.congr'
  filter_upwards [hx, h.eventually] with i hi hr using (hi.x hr).symm

end Varies

end Journey

open Journey

namespace Address

variable {A : ι → Address} {C : ι → Cell} {G : ι → Met}

lemma seat_approach (h : ∀ᶠ i in l, (A i).Good (C i) p (G i) s)
    (ta : Tendsto A l (𝓝 a)) :
    Approach l (fun i => (A i).trip (C i) p (G i) s) s.embed a.i a.x.2 := by
  refine ⟨_, (tendsto_iff.mp ta).2.snd_nhds, ?_⟩
  filter_upwards [h, (tendsto_iff.mp ta).1] with i hi he
  rw [← he]
  exact hi.seat

lemma Travels.right {j} (h : a.Travels c p g s j) :
    (a.shift c p g s j).Valid c p g s ∧
      (a.shift c p g s j).direction c p g s = a.direction c p g s :=
  h.2.2 _ right_mem_uIcc

lemma Good.unit_dir (h : a.Good c p g s) :
    normed (a.direction c p g s) = a.direction c p g s :=
  normed_eq h.lives.rad_pRay

lemma Good.shift_self (h : a.Good c p g s) (hc : c.Valid p g) :
    a.shift c p g s a.i = a := h.decode hc

lemma Travels.persist {k} (ha : a.Travels c p g s k) (hc : c.Loop p g)
    (h : ∀ᶠ i in l, (C i).Loop p (G i) ∧ (A i).Valid (C i) p (G i) s)
    (tc : TendsBox 1 l C c) (ta : Tendsto A l (𝓝 a)) :
    (∀ᶠ i in l, (A i).Travels (C i) p (G i) s k) ∧
      Tendsto (fun i => (A i).shift (C i) p (G i) s k) l (𝓝 (a.shift c p g s k)) := by
  let R i := (A i).trip (C i) p (G i) s
  have hv : Varies l R (a.trip c p g s) := ⟨hc, h.mono (fun _ => And.left), tc⟩
  have near : ∀ j ∈ uIcc a.i k, Approach l R s.embed j (a.shift c p g s j).x.2 := by
    refine propagate ?_ (fun _ h₀ h₁ => hv.wing (ha.seat _ h₀) (ha.seat _ h₁))
    rw [ha.2.1.good.shift_self hc.valid]
    exact seat_approach (h.mono fun _ hi => hi.2.good) ta
  let B j i := (A i).shift (C i) p (G i) s j
  obtain ⟨hi, tx⟩ := tendsto_iff.mp ta
  have aux (j) (hj : j ∈ uIcc a.i k) :
      Tendsto (B j) l (𝓝 (a.shift c p g s j)) ∧
      ∀ᶠ i in l, (B j i).Valid (C i) p (G i) s ∧
        (B j i).direction (C i) p (G i) s = (A i).direction (C i) p (G i) s := by
    obtain ⟨_, tu, hx⟩ := near j hj
    have tb : Tendsto (fun i => (B j i).x.2) l (𝓝 (a.shift c p g s j).x.2) := by
      apply tu.congr'
      filter_upwards [hx, hv.eventually] with i hs hr using (hs.ticket hr).symm
    refine ⟨tendsto_iff.mpr ⟨.of_forall (fun _ => rfl), tx.fst_nhds.prodMk_nhds tb⟩, ?_⟩
    have ts := ((continuous_signed s).tendsto _).comp tb.fst_nhds
    filter_upwards [h, hx, ts.eventually (lt_mem_nhds (ha.2.2 j hj).1.sign)] with i hh hs hs'
    obtain ⟨hg, he⟩ := hs.read hh.1
    exact ⟨⟨hg, hs'⟩, he.trans hh.2.good.unit_dir⟩
  refine ⟨?_, (aux k right_mem_uIcc).1⟩
  have hu := (eventually_all_finite (finite_uIcc a.i k)).mpr (fun j hj => (aux j hj).2)
  filter_upwards [hi, h, hu] with i he hh ht
  exact ⟨by rw [he]; exact ha.1, hh.2, fun j hj => ht j (by rwa [← he])⟩

/-! ## Local agreement

If two slots represent the same family of rays with a fixed offset
of labels, this identification automatically respects visibility,
phase germs and even load. One-way, purely set-theoretic inclusion
in the second slot even suffices: the reparametrization will automatically
be smooth and of full rank, using the ambient decoders of addresses
from observation time and direction.
-/

def token (a : Address) (c : Cell) (p : ℝ) (g : Met) (s : End) :=
  (a.x.1, a.direction c p g s)

variable {c' : Cell} {p' : ℝ} {g' : Met} {b : Address} {d D : ℝ}

lemma Match.token (h : a.Match b s c p g c' p' g') :
    a.token c p g s = b.token c' p' g' s := Prod.ext h.time h.direction

lemma Match.decoder (h : a.Match b s c p g c' p' g') (hc' : c'.Valid p' g') :
    c'.decode p' g' s b.i a.x.1 (a.direction c p g s) = b := by
  rw [h.time, h.direction]
  exact h.right.good.decode hc'

lemma Good.immersion (h : a.Good c p g s) (hc : c.Valid p g) :
    ContDiffAt ℝ 1 (fun x => (Address.mk a.i x).token c p g s) a.x ∧
    Function.Injective (fderiv ℝ (fun x => (Address.mk a.i x).token c p g s) a.x) := by
  have ht : ContDiffAt ℝ 1 (fun x => (Address.mk a.i x).token c p g s) a.x :=
    contDiffAt_fst.prodMk (h.cd_direction hc)
  have hd := (h.cd_decode hc).differentiableAt_one.hasFDerivAt.comp a.x
    ht.differentiableAt_one.hasFDerivAt
  have he := hd.unique ((hasFDerivAt_id ..).congr_of_eventuallyEq
    ((eventually_iff.mp (h.nearby hc)).mono fun _ hx => congrArg Address.x (hx.decode hc)))
  exact ⟨ht, Function.LeftInverse.injective fun v => DFunLike.congr_fun he v⟩

def amount (c : Cell) (p : ℝ) (s : End) (D : ℝ) (i : ℤ) (x : Params) :=
  (mk i x).value c p s D

lemma change_readout (hc : c.Valid p g) {D} (hd : c.win.onClock s D a.x.2.1) :
    DifferentiableAt ℝ (amount c p s D a.i) a.x ∧
      0 < fderiv ℝ (amount c p s D a.i) a.x (0, 1, 0) := by
  let R : Params →L[ℝ] ℝ := (ContinuousLinearMap.fst ..).comp (ContinuousLinearMap.snd ..)
  have t : DifferentiableAt ℝ (c.chart.clock s D) (R a.x) :=
    (hc.chart.reg.cd_clock hd).differentiableAt (by decide)
  have h := ((t.hasDerivAt.hasFDerivAt.comp a.x R.hasFDerivAt).add_const (a.i:ℝ)).const_mul p
  change HasFDerivAt (amount c p s D a.i) _ _ at h
  refine ⟨h.differentiableAt, ?_⟩
  rw [h.fderiv]
  exact mul_pos hc.pos (mul_pos one_pos (hc.chart.deriv_clock_pos hd))

private lemma conjugate {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x y : Params} {H : Params → Params} (he : H x = y) (dh : DifferentiableAt ℝ H x)
    {u v : Params → Z} (hv : DifferentiableAt ℝ v y) (hu : u =ᶠ[𝓝 x] v ∘ H) :
    fderiv ℝ u x = (fderiv ℝ v y).comp (fderiv ℝ H x) := by
  subst y
  exact ((hv.hasFDerivAt.comp x dh.hasFDerivAt).congr_of_eventuallyEq hu).fderiv

def weight (a : Address) (c : Cell) (p : ℝ) (g : Met) (s : End) (D : ℝ) :=
  rad (a.loaded c p g s D).2

lemma Good.loaded (h : a.Good c p g s) (hc : c.Valid p g)
    (hd : c.win.onClock s D a.x.2.1) :
    a.loaded c p g s D = rescale (a.weight c p g s D) (a.direction c p g s) := by
  rw [← h.normed_loaded hc hd]
  exact (rescale_normed _).symm

lemma Good.pull_weight (h : a.Good c p g s) (hc : c.Valid p g)
    (hd : c.win.onClock s D a.x.2.1) (v) :
    fderiv ℝ (amount c p s D a.i) a.x v =
      a.weight c p g s D *
        (cov g a.x.1 (a.direction c p g s) ⬝ᵥ fderiv ℝ (observe c p g s a.i) a.x v) := by
  refine (h.pull hc hd v).symm.trans ?_
  have he : cov g a.x.1 (a.loaded c p g s D) =
      a.weight c p g s D • cov g a.x.1 (a.direction c p g s) := by
    rw [h.loaded hc hd]
    exact wav_smul _ _ (rad_nonneg _)
  rw [he, smul_dotProduct]
  rfl

lemma align (hc : c.Valid p g) (hc' : c'.Valid p' g')
    (hd : D ∈ Icc 0 c.win.bound) (hd' : D ∈ Icc 0 c'.win.bound)
    (h : a.Match b s c p g c' p' g') (hg : g (a.event c p g s) = g' (a.event c p g s))
    (hn : ∀ᶠ e in 𝓝 a, ∃ f : Address, f.i = b.i ∧ e.Match f s c p g c' p' g' ∧
      f.value c' p' s D = e.value c p s D + d) :
    b.value c' p' s D = a.value c p s D + d ∧
    a.loaded c p g s D = b.loaded c' p' g' s D ∧
    (a.Visible c p g s ↔ b.Visible c' p' g' s) ∧
    (∀ v, a.Reads c p g s D v ↔ b.Reads c' p' g' s D (fun z => v z + d)) := by
  have ha := h.left.good
  have hb := h.right.good
  let H (x : Params) := (c'.decode p' g' s b.i x.1 ((mk a.i x).direction c p g s)).x
  have he : H a.x = b.x := congrArg Address.x (h.decoder hc')
  obtain ⟨da, ja⟩ := ha.immersion hc
  have dh : ContDiffAt ℝ 1 H a.x := by
    have dt := hb.cd_decode hc'
    rw [← h.time, ← h.direction] at dt
    exact (cdComp da dt : _)
  have e : ∀ᶠ x in 𝓝 a.x, (mk a.i x).Match (mk b.i (H x)) s c p g c' p' g' ∧
      (mk b.i (H x)).value c' p' s D = (mk a.i x).value c p s D + d := by
    filter_upwards [eventually_iff.mp hn] with x
    rintro ⟨f, hi, hm, eq⟩
    have ef := hm.decoder hc'
    rw [hi] at ef
    change mk b.i (H x) = f at ef
    rw [ef]
    exact ⟨hm, eq⟩
  have dh' := dh.differentiableAt_one
  have jh : Function.Bijective (fderiv ℝ H a.x) := by
    rw [conjugate he dh' (hb.immersion hc').1.differentiableAt_one
      (e.mono fun _ hx => hx.1.token)] at ja
    have hi : Function.Injective (fderiv ℝ H a.x) :=
      fun _ _ hv => ja (by rw [ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, hv])
    exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  have dE : fderiv ℝ (observe c p g s a.i) a.x =
      (fderiv ℝ (observe c' p' g' s b.i) b.x).comp (fderiv ℝ H a.x) :=
    conjugate he dh' (hb.cd_event hc').differentiableAt_one (e.mono fun _ hx => hx.1.event)
  have vis : a.Visible c p g s ↔ b.Visible c' p' g' s := by
    have hv : Function.Bijective (fderiv ℝ (observe c p g s a.i) a.x) ↔
        Function.Bijective (fderiv ℝ (observe c' p' g' s b.i) b.x) := by
      rw [dE]; exact jh.of_comp_iff _
    exact ⟨fun ha => ⟨h.right, hv.mp ha.jac⟩, fun hb => ⟨h.left, hv.mpr hb.jac⟩⟩
  refine ⟨?_, ?_, vis, ?_⟩
  · have t := e.self_of_nhds.2
    rw [he] at t
    exact t
  · have d₁ := h.left.onClock hd
    have d₂ := h.right.onClock hd'
    have dA : fderiv ℝ (amount c p s D a.i) a.x =
        (fderiv ℝ (amount c' p' s D b.i) b.x).comp (fderiv ℝ H a.x) := by
      rw [← fderiv_add_const d]
      exact conjugate he dh' (change_readout hc' d₂).1 (e.mono fun _ hx => hx.2.symm)
    have hv := (change_readout hc d₁).2.ne'
    have hk : cov g a.x.1 (a.direction c p g s) = cov g' b.x.1 (b.direction c' p' g' s) := by
      rw [← h.direction, ← h.time, cov, cov]
      unfold event at hg
      rw [hg]
    have eq := ha.pull_weight hc d₁ (0, 1, 0)
    rw [eq] at hv
    rw [dA, dE, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      hb.pull_weight hc' d₂, ← hk] at eq
    rw [dE, ContinuousLinearMap.comp_apply] at hv
    rw [ha.loaded hc d₁, hb.loaded hc' d₂, h.direction,
      mul_right_cancel₀ (right_ne_zero_of_mul hv) eq]
  · have t : map H (𝓝 a.x) = 𝓝 b.x := by
      obtain ⟨L, hL⟩ := inv_of_bij jh
      have hs := dh.hasStrictFDerivAt (by decide)
      rw [← hL] at hs
      rw [← he]
      exact hs.map_nhds_eq_of_equiv
    intro v
    constructor
    · intro ha
      refine ⟨vis.mp ha.visible, ?_⟩
      rw [← t, eventually_map]
      filter_upwards [e, ha.agree] with x hx hy
      rw [hx.2, ← hx.1.event, hy]
    · intro hb
      refine ⟨vis.mpr hb.visible, ?_⟩
      have hb' := hb.agree
      rw [← t, eventually_map] at hb'
      filter_upwards [e, hb'] with x hx hy
      rw [hx.2, ← hx.1.event] at hy
      exact add_right_cancel hy

/-! ## Actual detuning -/

namespace Match

variable (h : a.Match b s c p g c p g) (hc : c.Loop p g) (hi : b.i = a.i+1)
include h hc hi

lemma step : c.chart.step (a.u s) = b.u s := by
  apply h.left.good.seat.pair hc
  have ht : a.trip c p g s = b.trip c p g s := by rw [trip, h.time, h.direction]; rfl
  rw [ht, ← hi]
  exact h.right.good.seat

lemma value (hd : c.chart.d = -(D^2)) (hD : D ∈ Icc 0 c.win.bound) :
    a.value c p s D = b.value c p s D := by
  have hs := h.step hc hi
  rw [u, hc.valid.chart.wings.next h.left.good.bound_u.le] at hs
  have hv : c.chart.stepD D a.x.2.1 = b.x.2.1 := by
    rw [Chart.stepD, hd, sub_neg_eq_add, add_sub_cancel_right]
    simpa only [u, fst_wing] using congrArg (fun u => u.1.1) hs
  have he := hc.valid.chart.clock.abel (h.left.onClock hD)
    (hv.symm ▸ (h.right.onClock hD))
  rw [Address.value, Address.value, ← hv, he, hi, Int.cast_add, Int.cast_one]
  ring

lemma screen [CurvatureAPI] (hs : c.Spins p g) :
    a.screen c p g s = Spin.rot (b.screen c p g s)
      (Spin.cis (c.chart.spin (c.datum p g) (axis a.x.2.1))) := by
  have ha := h.left.good
  have hz := hs _ ha.bound_u.le
  have eq := h.step hc hi
  have he : c.chart.spin (c.datum p g) (a.u s) = _ := hc.valid.chart.wings.spin ha.bound_u.le
  rw [eq, he, ← Echo.moved hc.per a.i, ← Echo.seamFrame hc.per a.i 0,
    ← Echo.seamFrame hc.per a.i p, zero_add, ← seam_add, ← hi] at hz
  obtain ⟨hl, hb⟩ := hc.step a.i ha.bound_u.le
  rw [eq, ← hi] at hb
  rw [← hi] at hl
  have comp := Spin.moved_comp hl ha.lives (c.seamFrame g (a.i*p) (a.u s))
  rw [hz, Spin.moved_rot, ← Spin.moved_normed,
    show normed (ray _ _ _ _) = b.start c s from hb] at comp
  rw [Address.screen, Address.screen, ← h.time]
  exact comp.symm

end Match

/-- Two collections of frames differ by a common rotation. -/
def Common {ι : Type} (E F : ι → Spin.Pair) : Prop :=
  ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ i, F i = Spin.rot (E i) z

lemma Common.self (E : ι → Spin.Pair) : Common E E :=
  ⟨1, norm_one, fun _ => (Spin.rot_one _).symm⟩

lemma Common.trans {E F H : ι → Spin.Pair} (h : Common E F) (h' : Common F H) : Common E H := by
  obtain ⟨z, hz, h₁⟩ := h
  obtain ⟨w, hw, h₂⟩ := h'
  exact ⟨z*w, by rw [norm_mul, hz, hw, one_mul], fun i => by rw [h₂, h₁, Spin.rot_rot]⟩

lemma Common.symm {E F : ι → Spin.Pair} (h : Common E F) : Common F E := by
  obtain ⟨z, hz, h₁⟩ := h
  have hn : z ≠ 0 := norm_ne_zero_iff.mp (hz ▸ one_ne_zero)
  exact ⟨z⁻¹, by rw [norm_inv, hz, inv_one],
    fun i => by rw [h₁, Spin.rot_rot, mul_inv_cancel₀ hn, Spin.rot_one]⟩

namespace Travels

variable {j k : ℤ} (ha : a.Travels c p g s k)
include ha

lemma adjacent (hj : j ∈ uIcc a.i k) (h₁ : j+1 ∈ uIcc a.i k) :
    (a.shift c p g s j).Match (a.shift c p g s (j+1)) s c p g c p g :=
  let u := ha.2.2 _ hj
  let v := ha.2.2 _ h₁
  ⟨u.1, v.1, rfl, u.2.trans v.2.symm⟩

variable (hc : c.Loop p g) (hd : c.chart.d = -(D^2)) (hD : D ∈ Icc 0 c.win.bound)
include hc hd hD

lemma label : ∀ j ∈ uIcc a.i k, (a.shift c p g s j).value c p s D = a.value c p s D := by
  apply propagate
  · rw [ha.2.1.good.shift_self hc.valid]
  · intro j hj h₁
    rw [(ha.adjacent hj h₁).value hc rfl hd hD]

lemma rotation [CurvatureAPI] (hs : c.Spins p g) (A : ι → Address)
    (h : ∀ i, (A i).i = a.i ∧ (A i).Travels c p g s k ∧
      (A i).value c p s D = a.value c p s D) :
    ∀ j ∈ uIcc a.i k, Common (fun i => (A i).screen c p g s)
      (fun i => ((A i).shift c p g s j).screen c p g s) := by
  let F j i := ((A i).shift c p g s j).screen c p g s
  apply propagate
  · have he : F a.i = (fun i => (A i).screen c p g s) := by
      funext i
      unfold F
      rw [← (h i).1, (h i).2.1.2.1.good.shift_self hc.valid]
    exact show Common _ (F a.i) by rw [he]; exact Common.self _
  intro j hj h₁
  suffices e : Common (F (j+1)) (F j) from ⟨(·.trans e.symm), (·.trans e)⟩
  let b := a.shift c p g s j
  refine ⟨Spin.cis (c.chart.spin (c.datum p g) (axis b.x.2.1)), Spin.norm_cis _, fun i => ?_⟩
  obtain ⟨hi, hb, hv⟩ := h i
  have hj' : j ∈ uIcc (A i).i k := by rwa [hi]
  have hm := hb.adjacent hj' (by rwa [hi])
  have eq : ((A i).shift c p g s j).x.2.1 = b.x.2.1 :=
    (hm.left.value_eq_iff (ha.2.2 _ hj).1 hc.valid rfl hD).mp
      ((hb.label hc hd hD j hj').trans (hv.trans (ha.label hc hd hD j hj).symm))
  rw [← eq]
  exact hm.screen hc rfl hs

lemma link :
    a.Match (a.shift c p g s k) s c p g c p g ∧
    (a.shift c p g s k).value c p s D = a.value c p s D + 0 :=
  ⟨⟨ha.2.1, ha.right.1, rfl, ha.right.2.symm⟩,
    (ha.label hc hd hD k right_mem_uIcc).trans (add_zero _).symm⟩

lemma passes [CurvatureAPI] : a.Shift c p g s D k := by
  have hm := (ha.link hc hd hD).1
  have hn := (ha.persist hc ((hm.left.nearby hc.valid).mono fun _ hi => ⟨hc, hi⟩)
    (hc.valid.tendsBox.of_le (by decide)) tendsto_id).1
  obtain ⟨-, hl, hv, hr⟩ := align hc.valid hc.valid hD hD hm rfl
    (hn.mono fun b hi => ⟨b.shift c p g s k, rfl, hi.link hc hd hD⟩)
  refine ⟨hm.right, hm.direction.symm, hm.event.symm, ha.label hc hd hD k right_mem_uIcc,
    hl.symm, hv.symm, fun {v} => ?_, fun hs => ?_⟩
  · simpa only [add_zero] using (hr v).symm
  · let U := {b : Address // b.i = a.i ∧ b.Travels c p g s k ∧
      b.value c p s D = a.value c p s D}
    obtain ⟨z, hz, he⟩ := ha.rotation hc hd hD hs (fun b : U => b.1) (fun b => b.2)
      k right_mem_uIcc
    exact ⟨z, hz, fun b hi ht hv => he ⟨b, hi, ht, hv⟩⟩

end Travels
end Address

/-! ## Infinite stay -/

def End.move {X : Type} : End → (X → X) → X → X → Prop
  | .stable, f, x, y => f x = y
  | .unstable, f, x, y => f y = x

lemma signed_signed (s) (x) : signed s (signed s x) = x := by cases s <;> simp [signed]

namespace Cell.Pinned

variable (h : c.Pinned p g)
include h

lemma f_le {x} (hx : |x| ≤ c.win.r) : c.chart.f x ≤ x := by
  simpa only [h.zero, zero_add] using h.valid.chart.f_le hx

lemma scalar {a : ℕ → ℝ} (hb : ∀ n, |a n| ≤ c.win.r)
    (hs : ∀ n, s.move c.chart.f (a n) (a (n+1))) :
    Tendsto a atTop (𝓝 0) ∧ (∀ n, 0 ≤ signed s (a n)) ∧
    Antitone (fun n => |a n|) ∧ (∀ n, a n = 0 ↔ a 0 = 0) := by
  have hm : Antitone (fun n => signed s (a n)) := antitone_nat_of_succ_le fun n => by
    cases s
    · exact (show a (n+1) = _ from (hs n).symm).trans_le (h.f_le (hb n))
    · exact neg_le_neg ((show a n = _ from (hs n).symm).trans_le (h.f_le (hb _)))
  have hb' : BddBelow (range (fun n => signed s (a n))) := by
    use -c.win.r
    rintro _ ⟨n, rfl⟩
    exact (abs_le.mp (by rw [abs_signed]; exact hb n)).1
  obtain ⟨x, t⟩ : ∃ x, Tendsto a atTop (𝓝 x) :=
    ⟨_, (((continuous_signed s).tendsto _).comp (tendsto_atTop_ciInf hm hb')).congr
      (fun n => signed_signed ..)⟩
  have hx := le_of_tendsto t.abs (.of_forall hb)
  have ts := t.comp (tendsto_add_atTop_nat 1)
  have hf := (h.valid.chart.cd_f hx).continuousAt.tendsto
  have he : c.chart.f x = x := by
    cases s
    · exact tendsto_nhds_unique ((hf.comp t).congr hs) ts
    · exact tendsto_nhds_unique ((hf.comp ts).congr hs) t
  have hz : x = 0 := by
    by_contra hn
    simpa only [he, h.zero, zero_add, lt_self_iff_false] using h.valid.chart.f_lt hx hn
  subst x
  have hp (n) : 0 ≤ signed s (a n) :=
    (signed_zero s).symm.trans_le (le_of_tendsto (((continuous_signed s).tendsto 0).comp t)
      ((eventually_ge_atTop n).mono fun _ hi => hm hi))
  have eq (n) : |a n| = signed s (a n) := (abs_signed ..).symm.trans (abs_of_nonneg (hp n))
  refine ⟨t, hp, by simpa only [eq], ?_⟩
  have e (n) : c.chart.f (a n) = 0 ↔ a n = 0 := by
    simpa only [show c.chart.f 0 = 0 from h.zero] using
      h.valid.chart.f_mono.injOn.eq_iff (abs_le.mp (hb n)) h.valid.chart.zero_Icc
  intro n
  induction n with
  | zero => exact Iff.rfl
  | succ n ih =>
    rw [← ih]
    cases s
    · simpa only [show c.chart.f (a n) = _ from hs n] using e n
    · simpa only [show c.chart.f (a _) = _ from hs n] using (e (n+1)).symm

lemma grow {x : Wing} (hx : ‖x‖ < c.win.r) (ha : 0 ≤ signed s x.1) :
    ∃ y : Wing, ‖y‖ < c.win.r ∧ 0 ≤ signed s y.1 ∧
      s.move c.chart.step (s.embed x) (s.embed y) := by
  obtain ⟨hx₁, hx₂⟩ : |x.1| < c.win.r ∧ ‖x.2‖ < c.win.r := max_lt_iff.mp hx
  cases s with
  | stable =>
    have hp : 0 ≤ c.chart.f x.1 := h.zero.symm.trans_le
      (h.valid.chart.f_mono.monotoneOn h.valid.chart.zero_Icc (abs_le.mp hx₁.le) ha)
    refine ⟨(c.chart.f x.1, (c.chart.step (End.stable.embed x)).1.2),
      max_lt_iff.mpr ⟨?_, ?_⟩, hp, h.valid.chart.step_wing (s := .stable) hx.le⟩
    · exact (abs_of_nonneg hp).trans_lt ((h.f_le hx₁.le).trans_lt (abs_lt.mp hx₁).2)
    · exact (h.valid.chart.stable_bound
        (u := End.stable.embed x) (by rw [End.norm_embed]; exact hx.le)).trans_lt hx₂
  | unstable =>
    have hp : x.1 ≤ 0 := neg_nonneg.mp ha
    have hc : ContinuousOn c.chart.f (Icc x.1 0) := h.valid.chart.diffOn_f.continuousOn.mono
      (Icc_subset_Icc (abs_le.mp hx₁.le).1 h.valid.chart.pos.le)
    obtain ⟨z, hz, e⟩ := intermediate_value_Icc hp hc ⟨h.f_le hx₁.le, hp.trans_eq h.zero.symm⟩
    have hb : |z| < c.win.r :=
      abs_lt.mpr ⟨(abs_lt.mp hx₁).1.trans_le hz.1, hz.2.trans_lt h.valid.chart.pos⟩
    obtain ⟨v, hv, eq⟩ := h.valid.chart.preimage hb hx₂
    rw [e] at eq
    exact ⟨(z, v), max_lt_iff.mpr ⟨hb, hv.trans_lt hx₂⟩, neg_nonneg.mpr hz.2, eq⟩

end Cell.Pinned

namespace Journey

structure Cruise (r : Journey) (s : End) (i : ℤ) : Prop where
  pin : r.c.Pinned r.p r.g
  visit : ∀ j, s.later i j → r.visit j

variable {i : ℤ}

lemma Seat.cruise (hr : r.c.Pinned r.p r.g) {w} (h : r.Seat i (s.embed w))
    (hp : 0 ≤ signed s w.1) : r.Cruise s i := by
  have aux (n) : ∃ z, r.Seat (s.reach i n) (s.embed z) ∧ 0 ≤ signed s z.1 := by
    induction n with
    | zero => rw [s.reach_zero]; exact ⟨_, h, hp⟩
    | succ n ih =>
      obtain ⟨z, hz, h₁⟩ := ih
      obtain ⟨y, hy, h₂, e⟩ := hr.grow ((s.norm_embed z).symm.trans_lt hz.bound) h₁
      have hb := (s.norm_embed y).trans_lt hy
      refine ⟨_, ?_, h₂⟩
      rw [s.reach_add]
      cases s
      · exact (seat_next_iff hr.loop hz.bound hb e).mp hz
      · apply (seat_next_iff hr.loop hb hz.bound e).mpr
        simpa [End.reach]
  refine ⟨hr, fun j hj => ?_⟩
  obtain ⟨n, rfl⟩ := hj.exists_reach
  obtain ⟨_, hv, _⟩ := aux n
  exact hv.visit hr.loop

def part (r : Journey) (s : End) (j : ℤ) := s.project (r.x j)
def long (r : Journey) (j : ℤ) := (r.x j).1.1

namespace Cruise

variable (h : r.Cruise s i) {j : ℤ}
include h

lemma later (hj : s.later i j) : r.Cruise s j :=
  ⟨h.pin, fun _ hk => h.visit _ (hj.trans hk)⟩

lemma seat (hj : s.later i j) : r.Seat j (r.x j) :=
  (h.visit j hj).seat h.pin.loop

lemma bound (hj : s.later i j) (s' : End) : ‖r.part s' j‖ < r.c.win.r :=
  (s'.norm_project_le _).trans_lt (h.seat hj).bound

lemma step (hj : s.later i j) :
    s.move r.c.chart.step (r.x j) (r.x (s.reach j 1)) := by
  have h₀ := h.seat hj
  have h₁ := h.seat (hj.trans (s.later_reach j 1))
  cases s
  · exact h₀.pair h.pin.loop h₁
  · apply h₁.pair h.pin.loop
    simpa [End.reach]

lemma rate : ∃ μ ∈ Ioo (0:ℝ) 1, ∀ j, s.later i j →
    ‖(r.part s (s.reach j 1)).2‖ ≤ μ * ‖(r.part s j).2‖ ∧
    ‖(r.part s.other j).2‖ ≤ μ * ‖(r.part s.other (s.reach j 1)).2‖ := by
  obtain ⟨μ, hμ, t⟩ := h.pin.valid.chart.dynamics.transverse
  refine ⟨μ, hμ, fun j hj => ?_⟩
  have e := h.step hj
  unfold part
  cases s <;> simp only [End.move] at e <;> rw [← e]
  · exact t _ (h.seat hj).bound.le
  · exact (t _ (h.seat (hj.trans (End.later_reach _ _ _))).bound.le).symm

lemma wing (hj : s.later i j) : s.embed (r.part s j) = r.x j := by
  obtain ⟨μ, hμ, t⟩ := h.rate
  have aux (n : ℕ) : ‖(r.part s.other j).2‖ ≤ μ^n * r.c.win.r := by
    induction n generalizing j with
    | zero =>
      rw [pow_zero, one_mul]
      exact (norm_snd_le _).trans (h.bound hj _).le
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      exact (t _ hj).2.trans (mul_le_mul_of_nonneg_left
        (ih (hj.trans (s.later_reach ..))) hμ.1.le)
  apply (s.embed_project_iff _).mpr
  exact norm_le_zero_iff.mp ((ge_of_tendsto
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hμ.1.le hμ.2).mul_const _)
    (.of_forall aux)).trans_eq (zero_mul _))

lemma decay : ∃ μ ∈ Ioo (0:ℝ) 1, ∀ n,
    ‖(r.part s (s.reach i n)).2‖ ≤ μ^n * ‖(r.part s i).2‖ := by
  obtain ⟨μ, hμ, t⟩ := h.rate
  refine ⟨μ, hμ, fun n => ?_⟩
  induction n with
  | zero => rw [pow_zero, one_mul, s.reach_zero]
  | succ n ih =>
    rw [pow_succ', mul_assoc, s.reach_add]
    exact (t _ (s.later_reach ..)).1.trans (mul_le_mul_of_nonneg_left ih hμ.1.le)

lemma scalar :
    Tendsto r.long s.towards (𝓝 0) ∧ 0 ≤ signed s (r.long i) ∧
    ∀ j, s.later i j → |r.long j| ≤ |r.long i| ∧ (r.long j = 0 ↔ r.long i = 0) := by
  have hb (n) : |r.long (s.reach i n)| ≤ r.c.win.r :=
    (norm_fst_le (r.part s _)).trans (h.bound (s.later_reach ..) _).le
  have hf {j} (hj : s.later i j) : (r.c.chart.step (r.x j)).1.1 = r.c.chart.f (r.long j) := by
    rw [← h.wing hj, h.pin.valid.chart.step_wing (h.bound hj _).le,
      End.embed_apply, fst_wing]
    rfl
  have hs (n) :
      s.move r.c.chart.f (r.long (s.reach i n)) (r.long (s.reach i (n+1))) := by
    rw [s.reach_add]
    have hj := s.later_reach i n
    have he := h.step hj
    cases s
    · exact (hf hj).symm.trans (congrArg (fun x => x.1.1) he)
    · exact (hf (hj.trans (End.later_reach ..))).symm.trans (congrArg (fun x => x.1.1) he)
  obtain ⟨t, tp, tm, te⟩ := h.pin.scalar hb hs
  rw [← s.map_reach i, tendsto_map'_iff]
  refine ⟨t, by simpa using tp 0, fun j hj => ?_⟩
  obtain ⟨n, rfl⟩ := hj.exists_reach
  simpa using And.intro (tm n.zero_le) (te n)

lemma norm (hj : s.later i j) : ‖r.part s j‖ ≤ ‖r.part s i‖ := by
  obtain ⟨μ, hμ, d⟩ := h.decay
  obtain ⟨n, rfl⟩ := hj.exists_reach
  exact max_le_max (h.scalar.2.2 _ hj).1 ((d n).trans (mul_le_of_le_one_left
    (norm_nonneg _) (pow_le_one₀ hμ.1.le hμ.2.le)))

lemma transverse (m : ℕ) :
    Tendsto (fun j : ℤ => (j:ℝ)^m • (r.part s j).2) s.towards (𝓝 0) := by
  obtain ⟨μ, hμ, d⟩ := h.decay
  rw [← s.map_reach i, tendsto_map'_iff]
  have t := ((tendsto_pow_const_mul_const_pow_of_lt_one m hμ.1.le hμ.2).const_mul (2^m)).mul_const
    ‖(r.part s i).2‖
  rw [mul_zero, zero_mul] at t
  apply squeeze_zero_norm' _ t
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop |signed s i|)] with n hn
  have hj : |(s.reach i n : ℝ)| ≤ 2*(n:ℝ) := by
    rw [← abs_signed s, s.signed_reach, two_mul]
    exact (abs_add_le ..).trans (add_le_add hn (abs_of_nonneg (Nat.cast_nonneg n)).le)
  rw [Function.comp_apply, norm_smul, Real.norm_eq_abs, abs_pow,
    ← mul_assoc _ _ (μ^n), ← mul_pow, mul_assoc]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hj m) (d n) (norm_nonneg _)
    (pow_nonneg ((abs_nonneg _).trans hj) _)

lemma zero_part : Tendsto (r.part s) s.towards (𝓝 0) :=
  h.scalar.1.prodMk_nhds (by
    have t := h.transverse 0
    simp only [pow_zero, one_smul] at t
    exact t)

lemma zero : Tendsto r.x s.towards (𝓝 0) := by
  have t := (s.embed.continuous.tendsto _).comp h.zero_part
  rw [map_zero] at t
  exact t.congr' ((s.eventually_later i).mono fun _ => h.wing)

lemma wing_seat (hj : s.later i j) : r.Seat j (s.embed (r.part s j)) := by
  rw [h.wing hj]
  exact h.seat hj

lemma read :
    (r.ticket s i).Stays r.c r.p r.g s ∧
    (r.ticket s i).direction r.c r.p r.g s = normed r.y :=
  let t := (h.wing_seat (s.later_self i)).read h.pin.loop
  ⟨⟨t.1, h.scalar.2.1⟩, t.2⟩

lemma valid :
    (r.ticket s i).Valid r.c r.p r.g s ↔ r.long i ≠ 0 := by
  constructor
  · intro ha e
    exact ha.sign.ne' (show signed s (r.long i) = 0 by rw [e, signed_zero])
  · intro e
    have he : signed s (r.long i) ≠ 0 :=
      fun hz => e (by rw [← signed_signed s (r.long i), hz, signed_zero])
    exact ⟨h.read.1.good, h.scalar.2.1.lt_of_ne he.symm⟩

end Cruise
end Journey

section
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

lemma scaled_tangent {f : X → Y} {u : ι → X} {k : ι → ℝ} {x v}
    (hd : DifferentiableAt ℝ f x) (hu : Tendsto u l (𝓝 x))
    (hv : Tendsto (fun i => k i • (u i - x)) l (𝓝 v)) :
    Tendsto (fun i => k i • (f (u i) - f x)) l (𝓝 (fderiv ℝ f x v)) := by
  have t := hu.sub_const x
  rw [sub_self] at t
  simpa only [add_sub_cancel] using hd.hasFDerivAt.hasFDerivWithinAt.lim t
    (.of_forall (fun _ => mem_univ _)) hv
end

lemma Cell.Valid.cd_core (hc : c.Valid p g) : ContDiffAt ℝ 5 c.dir 0 :=
  hc.cd_dir (hc.outer hc.zero_lt.le)

namespace Journey.Cruise

variable {i : ℤ} (h : r.Cruise s i)
include h

lemma sample_limit : Tendsto r.sample s.towards (𝓝 (r.c.dir 0)) :=
  (h.pin.valid.cd_core.continuousAt.tendsto.comp h.zero).congr'
    ((s.eventually_later i).mono fun _ hj => (h.seat hj).eq.symm)

lemma tangent {b} (ht : Tendsto (fun j : ℤ => (j:ℝ) * r.long j) s.towards (𝓝 b)) :
    Tendsto (fun j : ℤ => (j:ℝ) • (r.sample j - r.c.dir 0)) s.towards
      (𝓝 (fderiv ℝ r.c.dir 0 (axis b))) := by
  have tr := h.transverse 1
  simp only [pow_one] at tr
  have t : Tendsto (fun j : ℤ => (j:ℝ) • r.part s j) s.towards (𝓝 (b, 0)) := ht.prodMk_nhds tr
  have tv := (s.embed.continuous.tendsto _).comp t
  rw [End.embed_apply, wing_zero] at tv
  have hv : Tendsto (fun j : ℤ => (j:ℝ) • (r.x j - 0)) s.towards (𝓝 (axis b)) := by
    apply tv.congr'
    filter_upwards [s.eventually_later i] with j hj
    rw [Function.comp_apply, map_smul, h.wing hj, sub_zero]
  apply (scaled_tangent (h.pin.valid.cd_core.differentiableAt (by decide)) h.zero hv).congr'
  filter_upwards [s.eventually_later i] with j hj
  rw [(h.seat hj).eq]

end Journey.Cruise

lemma End.between {i j k : ℤ} (h : s.later i k) :
    j ∈ uIcc i k ↔ s.later i j ∧ s.later j k := by
  cases s
  · rw [stable_later, stable_later, uIcc_of_le (stable_later.mp h)]
    rfl
  · rw [unstable_later, unstable_later, uIcc_of_ge (unstable_later.mp h)]
    exact and_comm

namespace Address

lemma Stays.cruise (ha : a.Stays c p g s) (hc : c.Pinned p g) :
    (a.trip c p g s).Cruise s a.i :=
  ha.good.seat.cruise hc ha.sign

lemma Stays.tails (ha : a.Stays c p g s) (hc : c.Pinned p g) :
    a.Tails c p g s := by
  let r := a.trip c p g s
  have h : r.Cruise s a.i := ha.cruise hc
  have e : r.ticket s a.i = a := ha.good.shift_self hc.valid
  have ex : r.part s a.i = a.x.2 := congrArg (fun b => b.x.2) e
  refine ⟨h.visit, fun hj => (h.later hj).read.1,
    fun hj => (h.later hj).read.2.trans ha.good.unit_dir,
    fun hj => ((h.wing_seat hj).start hc.loop).symm, fun hj => ?_,
    fun hj => (h.norm hj).trans_eq (congrArg _ ex), ?_, h.zero_part, h.sample_limit, fun hz => ?_⟩
  · have t := h.valid
    rw [e] at t
    exact (h.later hj).valid.trans (((h.scalar.2.2 _ hj).2.not).trans t.symm)
  · rw [← ex]
    exact h.decay
  · have hv : Tendsto (fun j : ℤ => (j:ℝ) * r.long j) s.towards (𝓝 0) := by
      refine tendsto_nhds_of_eventually_eq ((s.eventually_later a.i).mono fun j hj => ?_)
      rw [(h.scalar.2.2 _ hj).2.mpr ((congrArg Prod.fst ex).trans hz), mul_zero]
    have t := h.tangent hv
    rw [show axis 0 = 0 from rfl, map_zero] at t
    exact t

end Address

lemma Cell.Pinned.match_zero (hc : c.Pinned p g) : c.chart.d = -(0^2) := by
  rw [hc.zero]; norm_num

lemma Cell.Pinned.range (hc : c.Pinned p g) : 0 ∈ Icc 0 c.win.bound :=
  ⟨le_rfl, hc.valid.chart.bound.le⟩

namespace Address.Valid

variable (ha : a.Valid c p g s) (hc : c.Pinned p g)
include ha hc

lemma travels {j} (hj : s.later a.i j) : a.Travels c p g s j := by
  have h := ha.stays.tails hc
  refine ⟨hj, ha, fun k hk => ?_⟩
  have ht := ((End.between hj).mp hk).1
  exact ⟨(h.valid ht).mpr ha, h.direction ht⟩

lemma moves [CurvatureAPI] {j} (hj : s.later a.i j) : a.Shift c p g s 0 j :=
  (ha.travels hc hj).passes hc.loop hc.match_zero hc.range

lemma towards : Tendsto (a.trip c p g s).long s.towards
    (𝓝[{x | 0 < signed s x}] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨(ha.stays.cruise hc).scalar.1,
    (s.eventually_later a.i).mono fun _ hj => (ha.travels hc hj).right.1.sign⟩

local notation "α" => Journey.long (trip a c p g s)

lemma peeled_long {j} (hj : s.later a.i j) : α j ≠ 0 :=
  ((ha.stays.cruise hc).later hj).valid.mp (ha.travels hc hj).right.1

lemma asymptote :
    Tendsto (fun j : ℤ => (j:ℝ) - 1 / α j + clockRes c.chart * Real.log (α j)) s.towards
      (𝓝 (a.value c p s 0 / p)) := by
  have t := ((hc.valid.residue s).comp (ha.towards hc)).const_sub (a.value c p s 0 / p)
  rw [sub_zero] at t
  apply t.congr'
  filter_upwards [s.eventually_later a.i] with j hj
  have e : p * (c.chart.clock s 0 (α j) + j) = a.value c p s 0 :=
    (ha.travels hc hj).label hc.loop hc.match_zero hc.range j right_mem_uIcc
  rw [← e, mul_div_cancel_left₀ _ hc.valid.pos.ne', Function.comp_apply, Real.log_abs]
  ring

lemma scalar : Tendsto (fun j : ℤ => (j:ℝ) * α j) s.towards (𝓝 1) := by
  have hv := (ha.stays.cruise hc).scalar.1
  have t := (((ha.asymptote hc).mul hv).sub (((Real.continuous_mul_log.tendsto _).comp hv)
    |>.const_mul (clockRes c.chart))).add_const 1
  rw [mul_zero, zero_mul, mul_zero, sub_zero, zero_add] at t
  apply t.congr'
  filter_upwards [s.eventually_later a.i] with j hj
  have hx := ha.peeled_long hc hj
  rw [Function.comp_apply]
  field_simp
  ring

variable [CurvatureAPI]

lemma sampled_ray {j} (hj : s.later a.i j) :
    ray g a.x.1 (a.loaded c p g s 0) (j*p) =
      rescale (c.load p s 0 ((a.trip c p g s).x j)) (a.samples c p g s j) := by
  let b := a.shift c p g s j
  have hm := ha.moves hc hj
  have hl := hm.valid.good.load_pos hc.valid (hm.valid.onClock hc.range)
  have hu : b.u s = (a.trip c p g s).x j := (ha.stays.cruise hc).wing hj
  rw [← hm.loaded, ← hu, (ha.stays.tails hc).sample hj, Address.loaded, ray_rescale hl]
  exact congrArg _ hm.valid.good.lives.back

lemma frequency :
    Tendsto (fun j : ℤ =>
      ((j:ℝ)^2)⁻¹ • (ray g a.x.1 (a.loaded c p g s 0) (j * p)).2)
      s.towards (𝓝 ((p / c.pitch 0) • (c.dir 0).2)) := by
  have h := ha.stays.cruise hc
  have z := hc.valid.zero_lt.le
  have vp := (hc.valid.cd_pitch z).continuousAt.tendsto.comp h.zero
  have w := (hc.valid.chart.clock.zero_slope s).comp (ha.towards hc)
  have wt := (w.div ((ha.scalar hc).pow 2) (by simp)).const_mul p
  rw [one_pow, div_one, mul_one] at wt
  apply ((wt.div vp (hc.valid.pitch_pos z).ne').smul h.sample_limit.snd_nhds).congr'
  filter_upwards [s.eventually_later a.i] with j hj
  rw [ha.sampled_ray hc hj, rescale_snd, smul_smul, Cell.load,
    Pi.div_apply, Pi.div_apply, Function.comp_apply, Function.comp_apply,
    mul_pow, mul_comm ((j:ℝ)^2), mul_div_mul_left _ _ (pow_ne_zero 2 (ha.peeled_long hc hj)),
    div_eq_mul_inv _ ((j:ℝ)^2), ← mul_assoc p, mul_comm _ (((j:ℝ)^2)⁻¹), mul_div_assoc]
  rfl

lemma tails : a.PeeledTail c p g s :=
  ⟨ha.travels hc, ha.moves hc, ha.scalar hc, (ha.stays.cruise hc).tangent (ha.scalar hc),
    ha.frequency hc⟩

end Address.Valid

lemma Cell.Pinned.cruise [CurvatureAPI] (hc : c.Pinned p g) : c.Tail p g :=
  ⟨fun {s i t y} h =>
    (show Cruise ⟨c, p, g, t, y⟩ s i from ⟨hc, h⟩).read,
    fun ha => ha.tails hc,
    fun ha => ha.tails hc⟩

/-! ## Bundles

For pinned cells in a converging box family, continued stay from a given
seam and convergence there persist **all along the tail**, with uniform
convergence to the bridge. Indeed they persist up to any finite time, and
thereafter one uses monotonicity.

Conversely, if we know we have a uniformly converging bundle, and an
address representation in the limit configuration, then to persist
continued stay from the original seam it suffices to know convergence at
any one later seam.
-/

lemma End.eventually_pair {P : ι × ℤ → Prop} (h : ∀ᶠ z in l ×ˢ s.towards, P z) :
    ∀ᶠ i in s.towards, ∀ᶠ z in l, ∀ j, s.later i j → P (z, j) := by
  obtain ⟨_, ha, _, hb, e⟩ := eventually_prod_iff.mp h
  obtain ⟨i, hi⟩ := eventually_towards.mp hb
  exact (s.eventually_later i).mono fun _ hj => ha.mono fun _ hz k hk => e hz (hi k (hj.trans hk))

namespace Journey

structure Landing (l : Filter ι) (R : ι → Journey) (s : End) (y : Bichar.Phase) : Prop where
  lives : ∀ᶠ z in l ×ˢ s.towards, Lives (R z.1).g (R z.1).t (R z.1).y (z.2*(R z.1).p)
  sample : Tendsto (fun z => (R z.1).sample z.2) (l ×ˢ s.towards) (𝓝 y)

structure Fleet (l : Filter ι) (R : ι → Journey) (r : Journey) (s : End) (i : ℤ) : Prop where
  varies : Varies l R r
  cruise : r.Cruise s i
  eventually : ∀ᶠ z in l, (R z).Cruise s i
  start : Sliding l R r i

variable {i j : ℤ}

lemma Cruise.norm_x (h : r.Cruise s i) (hj : s.later i j) :
    ‖r.x j‖ ≤ ‖r.x i‖ := by
  rw [← h.wing hj, ← h.wing (s.later_self i), s.norm_embed, s.norm_embed]
  exact h.norm hj

lemma Cruise.slide_iff (h : r.Cruise s i) (hv : Varies l R r) (hj : s.later i j) :
    Sliding l R r i ↔ Sliding l R r j := by
  have v : ∀ k ∈ uIcc i j, r.visit k :=
    fun _ hk => h.visit _ ((End.between hj).mp hk).1
  exact ⟨fun hi => hv.delays v hi _ right_mem_uIcc,
    fun hu => hv.delays (by rwa [uIcc_comm]) hu _ right_mem_uIcc⟩

namespace Fleet

variable (h : Fleet l R r s i)
include h

lemma slide (hj : s.later i j) : Sliding l R r j :=
  (h.cruise.slide_iff h.varies hj).mp h.start

lemma land (hj : s.later i j) : Land l R j (r.sample j) :=
  (h.varies.land_iff (h.cruise.visit _ hj)).mpr (h.slide hj)

lemma zero : Tendsto (fun z => (R z.1).x z.2) (l ×ˢ s.towards) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨j, hj, h₁⟩ := ((s.eventually_later i).and
    (h.cruise.zero.eventually (Metric.ball_mem_nhds _ he))).exists
  rw [dist_zero_right] at h₁
  have hx := (h.varies.coords (h.slide hj)).norm.eventually (gt_mem_nhds h₁)
  filter_upwards [(h.eventually.and hx).prod_mk (s.eventually_later j)] with z ⟨⟨hz, hu⟩, hk⟩
  rw [dist_zero_right]
  exact ((hz.later hj).norm_x hk).trans_lt hu

lemma landing : Landing l R s (r.c.dir 0) := by
  have hv := h.varies.ready.valid
  have t := (boxConvergence h.varies.box hv).dir (hv.outer hv.zero_lt.le)
  have hc := h.eventually.prod_mk (s.eventually_later i)
  refine ⟨hc.mono (fun _ hi => (hi.1.seat hi.2).lives),
    (t.tendsto.comp (tendsto_fst.prodMk h.zero)).congr' ?_⟩
  exact hc.mono fun _ hi => (hi.1.seat hi.2).eq.symm

lemma part : Tendsto (fun z => (R z).part s i) l (𝓝 (r.part s i)) :=
  (s.project.continuous.tendsto _).comp (h.varies.coords h.start)

lemma ticket (ht : Tendsto (fun z => (R z).t) l (𝓝 r.t)) :
    Tendsto (fun z => (R z).ticket s i) l (𝓝 (r.ticket s i)) :=
  Address.tendsto_iff.mpr ⟨.of_forall fun _ => rfl, ht.prodMk_nhds h.part⟩

lemma valid :
    ∀ᶠ z in l, (r.ticket s i).Valid r.c r.p r.g s →
      ((R z).ticket s i).Valid (R z).c (R z).p (R z).g s := by
  rw [eventually_imp_distrib_left, h.cruise.valid]
  intro hv
  have hx := h.part.fst_nhds.eventually (eventually_ne_nhds hv)
  exact (h.eventually.and hx).mono fun _ hi => hi.1.valid.mpr hi.2

end Fleet

lemma Cruise.fleet (h : r.Cruise s i)
    (hp : ∀ᶠ z in l, (R z).c.Pinned (R z).p (R z).g)
    (tc : TendsBox 1 l (fun z => (R z).c) r.c)
    (hb : Landing l R s (r.c.dir 0)) (hj : s.later i j)
    (hl : Land l R j (r.sample j)) : Fleet l R r s i := by
  have hv : Varies l R r := ⟨h.pin.loop, hp.mono (fun _ h => h.loop), tc⟩
  have hi := (h.slide_iff hv hj).mpr ((hv.land_iff (h.visit j hj)).mp hl)
  refine ⟨hv, h, ?_, hi⟩
  have he : ∀ᶠ z in l ×ˢ s.towards, (R z.1).visit z.2 :=
    hb.lives.and ((tendsto_fst.prodMk hb.sample).eventually
      ((boxConvergence tc h.pin.valid).inside (h.pin.valid.inside_dir h.pin.valid.zero_lt)))
  obtain ⟨k, hk, hu⟩ := ((s.eventually_later i).and (End.eventually_pair he)).exists
  have ht : ∀ᶠ z in l, ∀ j ∈ uIcc i k, (R z).visit j :=
    (eventually_all_finite (finite_uIcc ..)).mpr fun j hj =>
      hv.visits ((h.slide_iff hv ((End.between hk).mp hj).1).mp hi)
  filter_upwards [hp, hu, ht] with z hpz huz htz
  refine ⟨hpz, fun j hj => ?_⟩
  exact (le_total (signed s j) (signed s k)).elim
    (fun hj' => htz j ((End.between hk).mpr ⟨hj, hj'⟩)) (huz j)

lemma landing_iff (p : ℝ) (hp : ∀ z, (R z).p = p) (y) :
    Landing l R s y ↔ Bundle p s l (fun z => (R z).g) (fun z => (R z).t) (fun z => (R z).y) y := by
  constructor
  · intro h U hU
    obtain ⟨i, hi⟩ := (End.eventually_pair (h.lives.and (h.sample.eventually hU))).exists
    refine ⟨signed s i, hi.mono fun z hz j hj => ?_⟩
    rw [← hp z]
    exact hz j hj
  intro h
  have aux {U} (hU : U ∈ 𝓝 y) :
      ∀ᶠ z in l ×ˢ s.towards, Lives (R z.1).g (R z.1).t (R z.1).y (z.2*(R z.1).p) ∧
        (R z.1).sample z.2 ∈ U := by
    obtain ⟨b, hb⟩ := h U hU
    filter_upwards [hb.prod_mk (s.tendsto_signed.eventually (eventually_ge_atTop b))]
      with z ⟨hz, hj⟩
    rw [sample, hp]
    exact hz _ hj
  exact ⟨(aux univ_mem).mono fun _ => And.left, fun _ hU => (aux hU).mono fun _ => And.right⟩

end Journey

namespace Address

variable {A : ι → Address} {C : ι → Cell} {G : ι → Met}

lemma Stays.fleet (ha : a.Stays c p g s) (hc : c.Pinned p g)
    (h : ∀ᶠ i in l, (C i).Pinned p (G i) ∧ (A i).Stays (C i) p (G i) s)
    (tc : TendsBox 1 l C c) (ta : Tendsto A l (𝓝 a)) :
    Fleet l (fun i => (A i).trip (C i) p (G i) s)
      (a.trip c p g s) s a.i := by
  refine ⟨⟨hc.loop, h.mono (fun _ hi => hi.1.loop), tc⟩, ha.cruise hc, ?_, ?_⟩
  · filter_upwards [h, (tendsto_iff.mp ta).1] with i hi he
    rw [← he]
    exact hi.2.cruise hi.1
  · obtain ⟨X, tx, hx⟩ := seat_approach (h.mono fun _ hi => hi.2.good) ta
    unfold Sliding
    rw [ha.good.seat.x hc.loop]
    exact ⟨_, (s.embed.continuous.tendsto _).comp tx, hx⟩

lemma Stays.of_fleet (ha : a.Stays c p g s) (h : Fleet l R (a.trip c p g s) s a.i) :
    (Tendsto (fun z => (R z).t) l (𝓝 a.x.1) →
      Tendsto (fun z => (R z).ticket s a.i) l (𝓝 a)) ∧
    ∀ᶠ z in l, let b := (R z).ticket s a.i
      b.Stays (R z).c (R z).p (R z).g s ∧
      b.direction (R z).c (R z).p (R z).g s = normed (R z).y ∧
      (a.Valid c p g s → b.Valid (R z).c (R z).p (R z).g s) := by
  have e : (a.trip c p g s).ticket s a.i = a := ha.good.decode h.cruise.pin.valid
  constructor
  · intro ht
    have t := h.ticket ht
    rwa [e] at t
  · filter_upwards [h.eventually, h.valid] with z hz hv
    rw [e] at hv
    exact ⟨hz.read.1, hz.read.2, hv⟩

lemma local_bundle {t : ι → ℝ} {y : ι → Bichar.Phase}
    (hc : c.Pinned p g) (ha : a.Valid c p g s)
    (hb : Bundle p s l (fun _ => g) t y (c.dir 0))
    (ht : Tendsto t l (𝓝 a.x.1))
    (hy : Tendsto (fun i => normed (y i)) l (𝓝 (a.direction c p g s))) :
    let A := fun i => c.decode p g s a.i (t i) (y i)
    Tendsto A l (𝓝 a) ∧
      ∀ᶠ i in l, (A i).Valid c p g s ∧ (A i).direction c p g s = normed (y i) := by
  let R i : Journey := ⟨c, p, g, t i, y i⟩
  have hl : Land l R a.i ((a.trip c p g s).sample a.i) := by
    have hu := ht.prodMk_nhds (hy.prodMk_nhds (tendsto_const_nhds (x := a.i*p)))
    have hv := ha.good.lives.p_rev
    exact ⟨(hu.eventually hv.eventually).mono fun _ => lives_normed.mp,
      (hv.p_cd1.continuousAt.tendsto.comp hu).congr (fun _ => pRay_normed ..)⟩
  obtain ⟨tx, hx⟩ := ha.stays.of_fleet ((ha.stays.cruise hc).fleet (.of_forall (fun _ => hc))
    (hc.valid.tendsBox.of_le (by decide)) ((landing_iff p (fun _ => rfl) _).mpr hb)
    (s.later_self a.i) hl)
  exact ⟨tx ht, hx.mono fun _ h => ⟨h.2.2 ha, h.2.1⟩⟩

lemma finrank_wing : Module.finrank ℝ Wing = Module.finrank ℝ (V 3) := by
  simp [Wing, Side, V]

lemma visible_bundle {y : V 3 → Bichar.Phase} {x : V 3}
    (hc : c.Pinned p g) (ha : a.Valid c p g s)
    (hb : Bundle p s (𝓝 x) (fun _ => g) (fun _ => a.x.1) y (c.dir 0))
    (he : normed (y x) = a.direction c p g s)
    (hd : DifferentiableAt ℝ y x)
    (hs : Function.Surjective (fderiv ℝ (fun z => (y z).1) x)) :
    a.Visible c p g s := by
  have hl : Lives g a.x.1 (y x) (a.i*p) :=
    lives_normed.mp (by rw [he]; exact ha.good.lives.p_rev)
  have du := (diff_normed hl.start.2).comp x hd
  have ty : Tendsto (fun z => normed (y z)) (𝓝 x) (𝓝 (a.direction c p g s)) := by
    rw [← he]
    exact du.continuousAt
  let A z := c.decode p g s a.i a.x.1 (normed (y z))
  let F z := (A z).x.2
  let H v := ((mk a.i (a.x.1, v)).direction c p g s).1
  have eq : (fun z => (y z).1) =ᶠ[𝓝 x] H ∘ F := by
    filter_upwards [(local_bundle hc ha hb tendsto_const_nhds ty).2] with z h
    have e : A z = c.decode p g s a.i a.x.1 (y z) := by
      unfold A Cell.decode
      rw [pRay_normed]
    rw [← e] at h
    exact (congrArg Prod.fst h.2.symm : _)
  have df : DifferentiableAt ℝ F x := by
    have t := ha.good.cd_decode hc.valid
    rw [← he] at t
    exact ((t.differentiableAt_one.comp x (f := fun z => (a.x.1, normed (y z)))
      ((differentiableAt_const _).prodMk du)).snd : _)
  have ef : F x = a.x.2 := by
    unfold F A
    rw [he, ha.good.decode hc.valid]
  have dh : DifferentiableAt ℝ H (F x) := by
    rw [ef]
    exact (((ha.good.cd_direction hc.valid).differentiableAt_one.comp a.x.2
      (f := fun v => (a.x.1, v))
      ((differentiableAt_const _).prodMk differentiableAt_id)).fst : _)
  rw [eq.fderiv_eq, fderiv_comp x dh df, ef] at hs
  have hsur : Function.Surjective (fderiv ℝ H a.x.2) := by
    intro v
    obtain ⟨u, hu⟩ := hs v
    exact ⟨_, hu⟩
  exact (ha.visible_iff hc.valid).mpr
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank finrank_wing).mpr hsur, hsur⟩

end Address

theorem tailProvider [CurvatureAPI] : TailAPI where
  shift hc hp hd hD ha := ha.passes ⟨hc, hp⟩ hd hD
  tail := Cell.Pinned.cruise
  travels_stable hc hp ha h := ha.persist ⟨hc, hp⟩
    (h.mono fun _ hx => ⟨⟨hx.1, hx.2.1⟩, hx.2.2⟩)
  bundle {c p g s a ι l C G A} hc ha h tc ta :=
    (landing_iff (R := fun i => (A i).trip (C i) p (G i) s) p (fun _ => rfl) _).mp
      (ha.fleet hc h tc ta).landing
  of_bundle {c p g s a ι l C G t y} hc ha h tc hb hl ht := by
    let R i : Journey := ⟨C i, p, G i, t i, y i⟩
    have hu : Land l R a.i ((a.trip c p g s).sample a.i) :=
      ⟨hl, by rw [ha.good.seat.eq]; exact ht⟩
    exact (ha.of_fleet ((ha.cruise hc).fleet h tc
      ((landing_iff p (fun _ => rfl) _).mpr hb) (s.later_self a.i) hu)).2
  local_bundle := Address.local_bundle
  visible_of_bundle := Address.visible_bundle

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Hb.tailProvider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb
