module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabWorkshopPlans
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

open scoped Names

open_stabilization_methods

/-!
# The chamber linear IVP

`[Ha.RunAPI]`: well-posedness and a basic uniform price for
`Machine` on a time slab. Also interface to the direct physical formula
and time shifts.

The main usage starts from `Machine.Can`, for which all sufficiently
high levels (`20 ≤ s`) give a well-posed IVP on the slab with phase space
`Shop.state` and inhomogeneities in `Shop.force`, both at level s.
The specified linear solution operator works there: `Can.solve`.
Estimates extend down to level 1, applied to solutions at level 20.

Left endpoints should always be aligned: if there is a delay, we want
full sensing intervals available for every actuation. No alignment of
the right endpoint is necessary.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Ha

open Set Branching.Micro SmoothBranching.Micro Branching.Ground SmoothBranching.Ground SmoothBranching.Ultra

open scoped Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

section

/-- Left endpoint condition on the set of times under consideration. -/
def Delay.Window {I : Type} (d : Delay I) (T : Set ℝ) : Prop :=
  ∀ t ∈ T, ∃ a ≤ t, d.Aligned a ∧ Icc a t ⊆ T

abbrev Machine.Window {I : Type} (l : Machine I) := l.delay.Window

class RunAPI : Prop where
  runs {I : Type} [Fintype I] {l : Machine I} {c : Shop} {r a z : ℝ} :
    l.Ready c r (Icc a z) → a < z → l.Aligned a → l.Runs c a z
  price (I : Type) [Fintype I] (st : Stencil 3) (w : WaveChoice 3) (d : He.Damp)
      (r s C L : ℝ) {δ : ℝ} (hs : 1 ≤ s) (hδ : 0 < δ) :
    ∃ M : ℝ, ∀ {l : Machine I} {c : Shop} {a z : ℝ},
      l.Regular c r (Icc a z) C → a < z → l.Aligned a → l.Reaches r s →
      z - a ≤ L → (l.delay.count ≠ 0 → δ ≤ l.delay.span) →
      c.st = st → l.choice = w → l.damp = d →
      l.Estimate c s a z M

  op_eq {I : Type} [Fintype I] {l : Machine I} {c : Shop} {r C : ℝ} {T : Set ℝ}
      {u : Ground (I → ℝ)} :
    l.delay.Regular c r T C → l.Window T → u.Class 2 T →
    EqOn (l.op u) (l.raw u) T
  op_congr {I : Type} [Fintype I] {l : Machine I} {c : Shop} {r C : ℝ} {T : Set ℝ}
      {u v : Ground (I → ℝ)} :
    l.delay.Regular c r T C → l.Window T → u.Class 2 T → v.Class 2 T →
    EqOn u.j2 v.j2 T → EqOn (l.op u) (l.op v) T
  advance_reg {I : Type} [Fintype I] {l : Machine I} {c : Shop} {r C p : ℝ} {T T' : Set ℝ} :
    l.Regular c r T C → l.Aligned p → MapsTo (· + p) T' T →
    (l.advance p).Regular (c.advance p) r T' C
  advance_op {I : Type} [Fintype I] {l : Machine I} {c : Shop} {r C p : ℝ} {T T' : Set ℝ}
      {u : Ground (I → ℝ)} :
    l.delay.Regular c r T C → l.Aligned p → MapsTo (· + p) T' T →
    l.Window T' → u.Class 2 T →
    EqOn ((l.advance p).op (advance p u)) (advance p (l.op u)) T'

variable {I : Type} {l : Machine I} {c : Shop} {T T' : Set ℝ} {r s C p a z : ℝ}

namespace Delay

variable {d : Delay I}

theorem window_Icc (ha : d.Aligned a) : d.Window (Icc a z) :=
  fun _ ht => ⟨a, ht.1, ha, Icc_subset_Icc_right ht.2⟩

theorem window_Ici (ha : d.Aligned a) : d.Window (Ici a) :=
  fun _ ht => ⟨a, ht, ha, Icc_subset_Ici_self⟩

theorem window_of_empty (h : d.count = 0) : d.Window T :=
  fun t ht => ⟨t, le_rfl, fun hn => (hn h).elim, by simpa⟩

variable [Fintype I]

theorem Regular.span_pos (h : d.Regular c r T C) (hn : d.count ≠ 0) : 0 < d.span :=
  (h.schedule hn).1

theorem Regular.span_lb (h : d.Regular c r T C) : ∃ δ > 0, d.count ≠ 0 → δ ≤ d.span :=
  if hn : d.count ≠ 0 then ⟨_, h.span_pos hn, fun _ => le_rfl⟩
  else ⟨1, zero_lt_one, fun e => (hn e).elim⟩

theorem Regular.exists_aligned (h : d.Regular c r T C) (t : ℝ) :
    ∃ a ≤ t, d.Aligned a := by
  by_cases hn : d.count ≠ 0
  · exact ⟨(slabNo d.span t : ℝ) * d.span,
      (le_div_iff₀ (h.span_pos hn)).mp (Int.floor_le _), fun _ => ⟨_, rfl⟩⟩
  · exact ⟨t, le_rfl, fun e => (hn e).elim⟩

theorem Regular.window_univ (h : d.Regular c r T C) : d.Window univ := by
  intro t _
  obtain ⟨a, ha, ha'⟩ := h.exists_aligned t
  exact ⟨a, ha, ha', subset_univ _⟩

theorem Regular.window_Iic (h : d.Regular c r T C) : d.Window (Iic z) := by
  intro t ht
  obtain ⟨a, ha, ha'⟩ := h.exists_aligned t
  exact ⟨a, ha, ha', fun _ hx => hx.2.trans ht⟩

end Delay

namespace Machine

theorem NoDelay.window (h : l.NoDelay) : l.Window T := Delay.window_of_empty h

variable [Fintype I]

theorem Ready.window_univ (h : l.Ready c r T) : l.Window univ := by
  obtain ⟨_, h⟩ := h; exact h.delay.window_univ

variable [RunAPI]

theorem Ready.runs (h : l.Ready c r (Icc a z)) (haz : a < z) (ha : l.Aligned a) :
    l.Runs c a z := RunAPI.runs h haz ha

theorem Can.estimate (h : l.Can c s (Icc a z)) (haz : a < z) (ha : l.Aligned a)
    (hs : 1 ≤ s) : ∃ M, l.Estimate c s a z M := by
  obtain ⟨r, hr, C, h⟩ := h
  obtain ⟨δ, hδ, hspan⟩ := h.delay.span_lb
  obtain ⟨M, hM⟩ := RunAPI.price I c.st l.choice l.damp r s C (z - a) hs hδ
  exact ⟨M, hM h haz ha hr le_rfl hspan rfl rfl rfl⟩

variable {u v f : Ground (I → ℝ)} {x : Phase (I → ℝ)}

theorem Can.upgrade (h : l.Can c s (Icc a z)) (haz : a < z) (ha : l.Aligned a) (hs : 20 ≤ s)
    (hu : l.Sol c 20 (Icc a z) f u) (hx : (Phase.gauge s).mem (u.pair a))
    (hf : (c.force s (Icc a z)).mem f) : l.Sol c s (Icc a z) f u := by
  obtain ⟨_, h⟩ := h.estimate haz ha (le_trans (by norm_num) hs)
  exact h.upgrade hs hu hx hf

theorem Ready.solve (h : l.Ready c r (Icc a z)) (haz : a < z) (ha : l.Aligned a)
    (hx : (c.state 20 a).mem x)
    (hf : (c.force 20 (Icc a z)).mem f) :
    l.Sol c 20 (Icc a z) f (l.solve c a z (x, f)) ∧ (l.solve c a z (x, f)).pair a = x :=
  (h.runs haz ha).solve (h.erase.runs haz ha) haz hx hf

theorem Can.solve (h : l.Can c s (Icc a z)) (haz : a < z) (ha : l.Aligned a) (hs : 20 ≤ s)
    (hx : (c.state s a).mem x)
    (hf : (c.force s (Icc a z)).mem f) :
    l.Sol c s (Icc a z) f (l.solve c a z (x, f)) ∧ (l.solve c a z (x, f)).pair a = x := by
  obtain ⟨hu, he⟩ := h.ready.solve haz ha
    (Shop.state_mem_of_le hx hs) (Shop.force_mem_of_le hf hs)
  refine ⟨h.upgrade haz ha hs hu ?_ hf, he⟩
  rw [he]
  exact (Shop.state_mem.mp hx).2

theorem Can.cycle_mem (h : l.Can c s (Icc a z)) (haz : a < z)
    (ha : l.Aligned a) (hs : 20 ≤ s) (hx : (c.state s a).mem x) :
    (c.state s z).mem (l.cycle c a z x) := by
  have hu := (h.solve haz ha hs hx Shop.force_valid.zero_mem).1
  have hz := right_mem_Icc.mpr haz.le
  rw [cycle_apply hu.class_one hz]
  exact hu.pair_mem hz

theorem Ready.eq_solve (h : l.Ready c r (Icc a z)) (haz : a < z) (ha : l.Aligned a)
    (hu : l.Sol c 20 (Icc a z) f u) (hx : u.pair a = x) :
    EqOn u (l.solve c a z (x, f)) (Icc a z) := by
  obtain ⟨hv, he⟩ := hu.solve le_rfl haz (h.erase.runs haz ha) hx
  exact (h.runs haz ha).unique hu hv (hx.trans he.symm)

theorem Ready.trace_solve (h : l.Ready c r (Icc a z)) (haz : a < z) (ha : l.Aligned a)
    (hu : l.Sol c 20 (Icc a z) f u) (hx : u.pair a = x)
    {t : ℝ} (ht : t ∈ Icc a z) :
    u.pair t = Ground.trace t (l.solve c a z (x, f)) := by
  have hv := (hu.solve le_rfl haz (h.erase.runs haz ha) hx).1
  rw [hv.class_one.trace_eq ht]
  exact hu.class_one.pair_congr hv.class_one (Span.Icc haz) (h.eq_solve haz ha hu hx) ht

theorem Ready.endpoint (h : l.Ready c r (Icc a z)) (haz : a < z) (ha : l.Aligned a)
    (hu : l.Sol c 20 (Icc a z) f u) (hx : u.pair a = x) :
    u.pair z = l.cycle c a z x + Ground.trace z (l.solve c a z (0, f)) := by
  rw [h.trace_solve haz ha hu hx (right_mem_Icc.mpr haz.le),
    show (x, f) = (x, 0) + (0, f) by simp, map_add, map_add]
  rfl

theorem Ready.eq_cycle (h : l.Ready c r (Icc a z)) (haz : a < z) (ha : l.Aligned a)
    (hu : l.Sol c 20 (Icc a z) 0 u) (hx : u.pair a = x) :
    u.pair z = l.cycle c a z x :=
  h.trace_solve haz ha hu hx (right_mem_Icc.mpr haz.le)

theorem Ready.op_eq (h : l.Ready c r T) (hw : l.Window T) (hu : u.Class 2 T) :
    EqOn (l.op u) (l.raw u) T := by
  obtain ⟨_, h⟩ := h
  exact RunAPI.op_eq h.delay hw hu

theorem Ready.op_congr (h : l.Ready c r T) (hw : l.Window T) (hu : u.Class 2 T)
    (hv : v.Class 2 T) (he : EqOn u.j2 v.j2 T) :
    EqOn (l.op u) (l.op v) T := by
  obtain ⟨_, h⟩ := h
  exact RunAPI.op_congr h.delay hw hu hv he

theorem Regular.advance (h : l.Regular c r T C) (hp : l.Aligned p)
    (hm : MapsTo (· + p) T' T) :
    (l.advance p).Regular (c.advance p) r T' C :=
  RunAPI.advance_reg h hp hm

theorem Ready.advance (h : l.Ready c r T) (hp : l.Aligned p)
    (hm : MapsTo (· + p) T' T) :
    (l.advance p).Ready (c.advance p) r T' :=
  h.imp fun _ h => h.advance hp hm

theorem Can.advance (h : l.Can c s T) (hp : l.Aligned p)
    (hm : MapsTo (· + p) T' T) :
    (l.advance p).Can (c.advance p) s T' :=
  h.imp fun _ hr => ⟨hr.1, hr.2.advance hp hm⟩

-- Note `Ground.advance` qualification (vs `Machine.advance`).

theorem Ready.advance_op (h : l.Ready c r T) (hp : l.Aligned p)
    (hm : MapsTo (· + p) T' T) (hw : l.Window T') (hu : u.Class 2 T) :
    EqOn ((l.advance p).op (Ground.advance p u)) (Ground.advance p (l.op u)) T' := by
  obtain ⟨_, h⟩ := h
  exact RunAPI.advance_op h.delay hp hm hw hu

theorem Sol.advance (hu : l.Sol c s T f u) (h : l.Ready c r T) (hp : l.Aligned p)
    (hm : MapsTo (· + p) T' T) (hw : l.Window T') :
    (l.advance p).Sol (c.advance p) s T' (Ground.advance p f) (Ground.advance p u) where
  wave := hu.wave.imp fun _ w => Wave_advance w hm
  fits := hu.fits.advance hm
  smooth := hu.smooth.advance hm
  eqn t ht := by
    rw [h.advance_op hp hm hw hu.smooth ht]
    exact hu.eqn _ (hm ht)

theorem Sol.advance_period (hu : l.Sol c s T f u) (h : l.Ready c r T)
    (hl : l.Periodic p) (hc : c.Periodic p) (hm : MapsTo (· + p) T' T) (hw : l.Window T') :
    l.Sol c s T' (Ground.advance p f) (Ground.advance p u) := by
  simpa only [hl.advance, hc.advance] using hu.advance h hl.aligned hm hw

end Machine

end

/-! ## Budget versions -/

namespace Machine

variable {I : Type} [Fintype I] [RunAPI]
  {b : Budget} {l : Hy (Machine I)} {c : Hy Shop} {r s : ℝ} {a z : Hy ℝ}

theorem plan_basic (b : Budget) {C : ℝ}
    (h : Ev (l.Regular c r (Icc a z) C))
    (haz : Ev (a < z)) (ha : Ev (l.Aligned a)) (hlen : z - a ≲ 1)
    (hc : ∃ st : Stencil 3, Ev (c.st = st))
    (hw : ∃ w : WaveChoice 3, Ev (l.choice = w))
    (hd : ∃ d : He.Damp, Ev (l.damp = d))
    (hδ : ∃ δ : ℝ, 0 < δ ∧ Ev (l.delay.count ≠ 0 → δ ≤ l.delay.span)) :
    Plan b l c r a z where
  order := haz
  aligned := ha
  span := b.of_bound hlen
  ready := by filter_upwards [h] with _ h using h.ready
  bid s hs he := by
    obtain ⟨L, _, hl⟩ := hlen
    obtain ⟨st, hc⟩ := hc
    obtain ⟨w, hw⟩ := hw
    obtain ⟨d, hd⟩ := hd
    obtain ⟨δ, hδ, hp⟩ := hδ
    obtain ⟨M, hm⟩ := RunAPI.price I st w d r s C L hs hδ
    refine ⟨M, b.of_bound (.const _), ?_⟩
    filter_upwards [h, haz, ha, he, hl, hp, hc, hw, hd] with _ h haz ha he hl hp hc hw hd
    exact hm h.erase haz ha he ((le_abs_self _).trans (by simpa using hl)) hp hc hw hd

variable {R : Hy ℝ → Hy ℝ → Prop} [GRel R b] {d : Hy ℝ}
  {x : Hy (Phase (I → ℝ))} {f : Hy (Ground (I → ℝ))}

theorem Bid.solve (h : Bid b l c s a z)
    (hr : Ev (l.Ready c r (Icc a z)))
    (haz : Ev (a < z)) (ha : Ev (l.Aligned a)) (hlen : z - a ≲[b] 1)
    (hxm : Ev ((c.state 20 a).mem x))
    (hfm : Ev ((c.force (max s 20) (Icc a z)).mem f))
    (hx : GBound R (Phase.gauge s) x d)
    (hf : GBound R (WS (s - 1) 0 (Icc a z)) f d) :
    GBound R (Wave s (Icc a z)) (l.solve c a z (x, f)) d := by
  have hu : Ev (l.Sol c 20 (Icc a z) f (l.solve c a z (x, f)) ∧
      (l.solve c a z (x, f)).pair a = x) := by
    filter_upwards [hr, haz, ha, hxm, hfm] with _ hr haz ha hx hf
    exact hr.solve haz ha hx (Shop.force_mem_of_le hf (le_max_right ..))
  apply h.ws hlen (by filter_upwards [hu] with _ h using h.1) _ hfm hf
  exact hx.map (by filter_upwards [hu] with _ h _ hx; rwa [h.2])

theorem Plan.solve (h : Plan b l c r a z) (hs : 20 ≤ s) (he : Ev (l.Reaches r s))
    (hx : GBound R (c.state s a) x d)
    (hf : GBound R (c.force s (Icc a z)) f d) :
    GBound R (Wave s (Icc a z)) (l.solve c a z (x, f)) d :=
  (h.bid _ (le_trans (by norm_num) hs) he).solve h.ready h.order h.aligned h.span
    (by filter_upwards [hx.mem] with _ h using Shop.state_mem_of_le h hs)
    (by rw [max_eq_left hs]; exact hf.mem)
    (hx.map (.of_forall fun _ h => h.2))
    (hf.map (.of_forall fun _ h => h.ws))

theorem Bid.cycle (h : Bid b l c s a z) (hr : Ev (l.Ready c r (Icc a z)))
    (haz : Ev (a < z)) (ha : Ev (l.Aligned a))
    (hxm : Ev ((c.state 20 a).mem x))
    (hx : GBound R (Phase.gauge s) x d) :
    GBound R (c.state s z) (l.cycle c a z x) d := by
  have hu : Ev (l.Sol c 20 (Icc a z) 0 (l.solve c a z (x, 0)) ∧
      (l.solve c a z (x, 0)).pair a = x) := by
    filter_upwards [hr, haz, ha, hxm] with _ hr haz ha hx
    exact hr.solve haz ha hx Shop.force_valid.zero_mem
  have hw := h.hom (u := l.solve c a z (x, 0)) (d := d) (R := R)
    (by filter_upwards [hu] with _ hu using hu.1)
    (hx.map (by filter_upwards [hu] with _ h _ hx; rwa [h.2]))
  apply hw.map
  filter_upwards [haz, hu] with _ haz hu _ hw
  have hz := right_mem_Icc.mpr haz.le
  rw [cycle_apply hu.1.class_one hz]
  exact ⟨hu.1.fits _ hz, hw.pair _ hz⟩

theorem Plan.cycle (h : Plan b l c r a z) (hs : 20 ≤ s) (he : Ev (l.Reaches r s))
    (hx : GBound R (c.state s a) x d) : GBound R (c.state s z) (l.cycle c a z x) d :=
  (h.bid _ (le_trans (by norm_num) hs) he).cycle h.ready h.order h.aligned
    (by filter_upwards [hx.mem] with _ h using Shop.state_mem_of_le h hs)
    (hx.map (.of_forall fun _ h => h.2))

end Machine

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha
