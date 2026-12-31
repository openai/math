module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo.BowAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo.Spine
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo.ReelAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lite
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.LocalTools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow

/-!
# Tracks in the detuned geometry

For through itineraries (Ch, Cj, Vd).

Works with a live trial at one scale. Relates travel in the clamp
to floats over the limiting sky; assumes raw reel data in this
detuning (see `Cabin`), and uses the ReelAPI.

* `Hull.floats_of`: limiting geometry on any bounded interval,
  even with kicks just infinitesimal at YY.
* `Cabin.discount`: frequency accounting by breaking into stretches
  by limiting ends. On a bridge stretch get spell data after trimming
  bounded amounts.
* `Floats.sparse`: interpolation preparation away from few breaks.
* `Passage.spell`: given tickets at both ends (still images of a
  limiting shot, anchored to echoes), get spell data right up to
  their specified seams.
* `Passage.matched`: match their limiting labels through the slip.
  This will work over an entire itinerary without a global choice
  of deep representatives: at each end we can use any suitable
  ticket for the label calculation against the other end.
* `Seal`: endpoints with both ticket and face. A limiting match
  through a slip also matches actual labels up to infinitesimals.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow Ultra.UPar
open Ultra Param Code Set Filter Geometry Bichar
open Hb hiding Phase
open Stab (Venue Bench Stock Station generic Scope factory)
open scoped Topology

local notation "ly" => Budget.level YY

open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

/-! ## Clean trials -/

def wind [Bench] [Stock] [Scope] [UIdx] (τ : Trial) : Met :=
  Ch.metric (linT (factory τ.req))

def bay [Bench] [Stock] [Venue] [UIdx] (τ : Trial) : Cal.Site :=
  Venue.site (factory τ.req)

structure Tilt (P : ℝ) (g w : Met) : Prop where
  wind_regular : ∀ x, Bichar.Regular w x
  medium_periodic : Bichar.shift P w = w
  regular : ∀ x ∈ tube 0.1327, Bichar.Regular g x
  periodic : Bichar.shift P g = g
  conformal : ∀ x ∈ tube 0.1327, ∃ c : ℝ, 0 < c ∧ w x = c • g x

lemma open_tube (R : ℝ) : IsOpen (tube R) := by
  exact isOpen_lt (continuous_rad.comp continuous_sp) continuous_const

namespace Tilt
variable {P s t : ℝ} {g w : Met} {e : Phase} (h : Tilt P g w)
include h

lemma cov_eq (he : tx s e.1 ∈ tube 0.1327) : cov w s e = cov g s e := by
  obtain ⟨_, p, c⟩ := h.conformal _ he
  rw [cov, c, wav_scale p, cov]

lemma same (he : Through g (tube 0.1327) s e t) : ray w s e t = ray g s e t :=
  (he.conformal (open_tube _) (fun _ _ => h.wind_regular _) h.conformal).2

lemma through : Through w (tube 0.1327) s e t ↔ Through g (tube 0.1327) s e t :=
  through_conformal (open_tube _) h.regular (fun _ _ => h.wind_regular _) h.conformal

lemma through' {U : Set (V 4)} (hu : U ⊆ tube 0.1327) :
    Through w U s e t ↔ Through g U s e t := by
  constructor
  · intro ht
    have a := h.through.mp (ht.mono hu)
    exact ⟨a.lives, fun u hu => by rw [← h.same (a.sub hu)]; exact ht.mem u hu⟩
  · intro ht
    have a := ht.mono hu
    exact ⟨(h.through.mpr a).lives, fun u hu => by rw [h.same (a.sub hu)]; exact ht.mem u hu⟩

end Tilt

structure Hull [Cal.Device] [Built] [Bench] [Stock] [Venue] [Stone]
    [Scope] [Cal.Program] [Scale] (τ : Hy Trial) : Prop where
  live : Trial.Live τ
  medium (o : Hy ℝ) : Medium o (wind τ)
  tilt : Ev (Tilt cal.P (bay τ).i (wind τ))
  reg : Ev (∀ x ∈ tube 0.1327, Bichar.Regular sky.g x)
  metric : Ev (TendsCOn 12 (onFiber YY) (fun _ : UIdx => (bay τ).i) sky.g (tube 0.1327))

namespace Echo
variable {g : Met} {P s t : ℝ} {e : Phase}
  (h : Bichar.shift P g = g)
include h

lemma periodic : Function.Periodic g (tx P 0) := congrFun h

lemma shift (i : ℤ) : Bichar.shift (i * P) g = g := by
  have per : Function.Periodic (fun p => Bichar.shift p g) P :=
    fun p => (shift_shift p P g).symm.trans (congrArg _ h)
  simpa using per.int_mul i 0

lemma through (R : ℝ) (i : ℤ) :
    Through g (shell 0 R) (s - i * P) e (t - i * P) ↔ Through g (shell 0 R) s e t := by
  nth_rw 1 [← shift h i]
  rw [through_shift, sub_add_cancel, sub_add_cancel]
  intro z
  simp [shell, sp_add]

lemma ray_eq (i : ℤ) :
    ray g (s - i * P) e (t - i * P) = ray g s e t := by
  nth_rw 1 [← shift h i]
  rw [ray_shift, sub_add_cancel, sub_add_cancel]

end Echo

section
open scoped Ultra.LocalTactic Ultra.LocalTools
variable {d : Dust} {s t l r : Hy ℝ} {f : Hy Track}

lemma Close.lt (h : Close d t s) {x : Hy ℝ} (sx : Std YY x) (px : Ev (0 < x)) :
    Ev (t - s < x) :=
  (Budget.infinitesimal_level_iff.mp h.real.tiny x sx px).mono fun e => (le_abs_self _).trans_lt e

/-! ## Brief segments -/

lemma Brief.sub (h : Brief s t) {u : Hy ℝ} (hu : Ev (u ∈ uIcc s t)) : Brief s u :=
  Budget.Bound.trans ((ly).of_bound (.of_abs_le (hu.mono abs_sub_left_of_mem_uIcc))) h

lemma Beats.brief [Scale] {o : Hy ℝ} {m : Hy Met} {M : Medium o m} (h : Beats M d l r f)
    (hs : Ev (s ∈ Icc l r)) (ht : Ev (t ∈ Icc l r)) (b : Brief s t) :
    Ev (Through m (shell 0 0.13266) s (f.dir s) t) := by
  have rad : Ev (∀ u ∈ uIcc s t, rad (ray m s (f s) u).1 ≤ 0.13266) := by
    rw [ev_forall]
    intro u
    rw [ev_imp]
    intro hu
    have a : Ev (u ∈ Icc l r) := filter_all _ => uIcc_subset_Icc ¡hs ¡ht ¡hu
    have g := (h.step hs a (b.sub hu)).endpoint.1.rad.lt
      (.const 0.00001) (.of_forall (by norm_num))
    filter_upwards [g, (h.follows.ok a).right] with _ g k
    linarith only [g, k]
  filter_upwards [(h.step hs ht b).lives, rad] with _ lives a
  refine through_normed.mpr ⟨lives, fun u hu => ⟨rad_nonneg _, ?_⟩⟩
  rw [sp_tx]; exact a u hu

lemma shell_sub : shell 0 0.13266 ⊆ tube 0.1327 :=
  fun _ e => e.2.trans_lt (by norm_num)

private lemma through_limit {α : Type*} {l : Filter α} [l.NeBot] {g : Met} {f : α → Met}
    (h : Lite l f g (tube 0.1327)) {s t : ℝ} {u v : α → ℝ} {e : Phase} {d : α → Phase}
    (hs : Tendsto u l (𝓝 s)) (ht : Tendsto v l (𝓝 t)) (he : Tendsto d l (𝓝 e))
    (ne : e.2 ≠ 0)
    (a : ∀ᶠ i in l, Through (f i) (shell 0 0.13266) (u i) (d i) (v i)) :
    Through g (shell 0 0.13266) s e t := by
  obtain ⟨b, hb⟩ := exists_lt (min s t)
  obtain ⟨c, hc⟩ := exists_gt (max s t)
  have co := (isCompact_Icc (a := b) (b := c) |>.prod (isCompact_rad_le 0.13266)).image
    (txCLE 3).continuous
  have sk : (txCLE 3) '' (Icc b c ×ˢ {x | rad x ≤ 0.13266}) ⊆ shell 0 0.13266 := by
    rintro _ ⟨⟨t, x⟩, h, rfl⟩
    exact ⟨rad_nonneg _, show rad (sp (tx t x)) ≤ _ by rw [sp_tx]; exact h.2⟩
  refine (h.through_compact co (sk.trans shell_sub) hs he ht ne ?_).mono sk
  apply Eventually.frequently
  filter_upwards [a, (hs.min ht).eventually (le_mem_nhds hb),
    (hs.max ht).eventually (ge_mem_nhds hc)] with i p hb hc
  refine ⟨p.lives, fun t ht => ⟨(t, _), ⟨⟨hb.trans ht.1, ht.2.trans hc⟩, ?_⟩, rfl⟩⟩
  simpa only [mem_ofPred, sp_tx] using (p.mem t ht).2

namespace Hull
variable [Cal.Device] [Built] [Bench] [Stock] [Venue] [Stone]
  [Scope] [Cal.Program] [Scale] {τ : Hy Trial}
variable (h : Hull τ)
include h

lemma beats (q : Travels (wind τ) l r f) : Beats (h.medium l) .snow l r f :=
  .slow _ (.refl l) q

lemma brief (q : Beats (h.medium l) d l r f) (i : Hy ℤ)
    (hs : Ev (s ∈ Icc l r)) (ht : Ev (t ∈ Icc l r)) (b : Brief s t) :
    Ev (Through (bay τ).i (shell 0 0.13266) (s - i * cal.P) (f.dir s) (t - i * cal.P)) ∧
    Close d (pRay (bay τ).i (s - i * cal.P) (f.dir s) (t - i * cal.P)) (f.dir t) := by
  have a := q.brief hs ht b
  refine ⟨filter_all _ => (Echo.through (¡(h.tilt)).periodic _ i).mpr
    (((¡(h.tilt)).through' shell_sub).mp ¡a), ?_⟩
  refine Close.trans (Close.of_eq ?_) (q.step hs ht b).dir
  filter_upwards [h.tilt, a] with _ g a
  rw [pRay, Echo.ray_eq g.periodic i, ← g.same (g.through.mp (a.mono shell_sub))]
  exact pRay_normed ..

lemma lite : Ev (Lite (onFiber YY) (fun _ : UIdx => (bay τ).i) sky.g (tube 0.1327)) := by
  filter_upwards [h.metric, h.reg, h.tilt.fiber YY] with _ hm hr ht
  refine (plus_of_tends ⟨open_tube _, hr, ?_, fun z h => (hm z h).of_le (by decide)⟩
    (fun z h => (hm z h).of_le (by decide))).toLite
  intro z hz
  filter_upwards [tendsto_fst.eventually ht, tendsto_snd.eventually
    ((open_tube _).eventually_mem hz)]
  exact fun _ a b => a.regular _ b

lemma floats_of (q : Beats (h.medium l) d l r f) : Floats l r f where
  follows := q.follows
  join {s t i v w} hs ht a b := by
    have bs : Brief (i * cal.P) s := a.lim
    have bt : Brief (i * cal.P) t := b.lim
    obtain ⟨p, g⟩ := h.brief q i hs ht (bs.symm.trans bt)
    have y := (Close.trans (d := .fine) g.tiny b.dir).fiber b.se
    filter_upwards [h.lite, p.fiber YY, a.time.close.fiber a.st, a.dir.fiber a.se,
      b.time.close.fiber b.st, y, a.ok (q.follows.ok hs)] with _ j p x y z h ok
    have ne : v.e.2 ≠ 0 := rad_pos_iff.mp (ok.unit.symm ▸ zero_lt_one)
    have a := through_limit j x z y ne p
    have k := j.tendsto_ray (a.mono shell_sub) x y z
    exact ⟨a, tendsto_nhds_unique
      (((cd_normed (n := 0) a.lives.finish.2).continuousAt.tendsto).comp k) h⟩

lemma floats (q : Travels (wind τ) l r f) : Floats l r f :=
  h.floats_of (h.beats q)

lemma freq [Sky] (q : Beats (h.medium l) d l r f) {i : Hy ℤ} {v w : Hy Sight}
    (hs : Ev (s ∈ Icc l r)) (ht : Ev (t ∈ Icc l r))
    (a : View s f i v) (b : View t f i w) :
    Close .fine (rad (f t).2 / rad (f s).2)
      (rad (ray sky.g v.t v.e w.t).2) := by
  have bs : Brief (i * cal.P) s := a.lim
  have bt : Brief (i * cal.P) t := b.lim
  obtain ⟨p, -⟩ := h.brief q i hs ht (bs.symm.trans bt)
  have k := q.step hs ht (bs.symm.trans bt)
  have z := (k.rescale (k.left.mono fun n => inv_pos.mpr (rad_pos_iff.mpr n)))
  have y := z.endpoint.2.symm.close
    (Budget.Bound.trans z.freq.1 (unit_norm (k.left.mono fun n => rad_dir n)).1)
  refine .trans (.of_eq ?_) (.trans y.rad.tiny (.trans (.of_eq ?_) (.of_fiber
    (x := rad (ray (bay τ).i (s-i*cal.P) (f.dir s) (t-i*cal.P)).2)
    (by ustd [Sky.std, a.std, b.std]) ?_)))
  · filter_upwards [k.left] with _ n
    rw [rescale, rad_smul, abs_of_pos (inv_pos.mpr (rad_pos_iff.mpr n)), div_eq_inv_mul]
  · filter_upwards [p, h.tilt] with _ p g
    rw [← g.same (p.mono shell_sub), Echo.ray_eq g.medium_periodic i]
    rfl
  · filter_upwards [h.lite, (h.floats_of q).join hs ht a b, a.time.close.fiber a.st,
      a.dir.fiber a.se, b.time.close.fiber b.st] with _ j ab x y z
    exact continuous_rad.continuousAt.tendsto.comp
      (j.tendsto_ray (ab.through.mono shell_sub) x y z).snd_nhds

end Hull

/-! ## Reels -/

namespace Raw
variable [Scale] {r : Hy Reel} (h : Raw r)
include h

lemma base_valid : Ev (r.base.Valid r.P r.ref) := h.pinned.mono Cell.Pinned.valid

lemma box : Ev (TendsBox 8 (onFiber YY) (fun _ : UIdx => r.cell) r.base) :=
  h.cell.mono TendsCellAt.boxAt

variable [CellAPI]

lemma coords {e e₀ : Hy Phase} (s : Std YY e₀) (c : Close .fine e e₀)
    (he : Ev (r.base.inside e₀)) :
    Close .fine (r.cell.coords e) (r.base.coords e₀) ∧ Ev (r.cell.inside e) := by
  have a := c.fiber s
  constructor
  · apply Close.of_fiber (by ustd [s, h.std_base])
    exact filter_all _ => (((¡(h.box)).convergence ¡(h.base_valid)).coords ¡he).tendsto.comp
      (tendsto_id.prodMk ¡a)
  · apply (fiber_ev YY).mp
    exact filter_all _ => (tendsto_id.prodMk ¡a).eventually
      (((¡(h.box)).convergence ¡(h.base_valid)).inside ¡he)

lemma decode {u : Hy BP} {e : Hy Phase}
    (su : Std YY u) (hu : Ev (‖u‖ < r.base.win.r)) (c : Close .fine e (r.base.dir u)) :
    Close .fine (r.cell.coords e) u ∧ Ev (r.cell.inside e) := by
  obtain ⟨d, he⟩ := h.coords (by ustd [h.std_base, su]) c
    (filter_all _ => (¡(h.base_valid)).facts.inside_dir ¡hu)
  refine ⟨d.trans (Close.of_eq ?_), he⟩
  filter_upwards [h.base_valid, hu] with _ g k
  exact g.facts.coords_dir (k.le.trans g.chart.larger.le)

lemma sample {u : Hy BP} {i : Hy ℤ}
    (su : Std YY u) (hu : Ev (‖u‖ < r.base.win.r))
    (ok : Ev (f.Ok (r.seam i)))
    (c : Close .fine (f.dir (r.seam i)) (r.base.dir u)) :
    Close .fine (r.sample f i) u ∧ Ev (r.cell.dir (r.sample f i) = f.dir (r.seam i)) := by
  obtain ⟨d, he⟩ := h.decode su hu c
  exact ⟨d, filter_all _ => ((¡(h.valid)).facts.dir_coords ¡he).trans
    (normed_eq (rad_normed (¡ok).1))⟩

end Raw

lemma spill (p : Hy (ℝ → Prop)) (h : ∀ x : Hy ℝ, Huge YY x → Ev (p x)) :
    ∃ x : Hy ℝ, Std YY x ∧ Ev (p x) := by
  by_contra n
  obtain ⟨x, _, hx, e⟩ := std_overspill (k := YY) (p := fun i => ¬ p i)
    (fun _ si => ev_not.mpr (fun e => n ⟨_, si.map Nat.cast, e⟩))
  exact ev_not.mp e (h x (huge_natCast_iff.mpr hx))

section
variable [Cal.Device] [Cal.DeviceOK]

lemma Long.seam {i j : Hy ℤ} (h : Long (cal.time i) (cal.time j)) : Huge YY ((j : ℝ) - i) := by
  intro x sx
  filter_upwards [h (x*cal.P) (by ustd [sx, stdP])] with _ k
  rwa [← mul_lt_mul_iff_of_pos_right cal.P_pos, sub_mul]

lemma left_seam (l : Hy ℝ) {x : Hy ℝ} (sx : Std YY x) :
    ∃ i : Hy ℤ, Brief l (cal.time i) ∧ Ev (x ≤ cal.time i - l) := by
  refine ⟨cal.cycle (l+x) + 1, Brief.trans (s := l+x) ?_
    ((cycle_brief (l+x)).symm.trans (time_add_brief _ (.const 1))), ?_⟩
  · simpa only [Brief, add_sub_cancel_left] using sx.level_bound
  · exact .of_forall (le_sub_iff_add_le'.mpr (cal.cycle_lt_iff.mp (lt_add_one _)).le)

lemma right_seam (r : Hy ℝ) {x : Hy ℝ} (sx : Std YY x) :
    ∃ j : Hy ℤ, Brief (cal.time j) r ∧ Ev (x ≤ r - cal.time j) := by
  refine ⟨cal.cycle (r-x), (cycle_brief (r-x)).trans ?_, ?_⟩
  · simpa only [Brief, sub_sub_cancel] using sx.level_bound
  · exact .of_forall (le_sub_comm.mp (cal.time_le _))

end

section
/-! ### Reading the reel over a long stint near one bridge -/

variable [Cal.Device] [Built] [Bench] [Stock] [Venue] [Stone]

def reel [Scope] [UIdx] (τ : Trial) (n : Node) : Reel :=
  let m := Stone.gem (factory τ.req) n
  ⟨cal.P, bridgeRate n, m.D, τ.N n.bank, m.μ, m.offset, sky.g, sky.cell n, (bay τ).i, m.cell, wind τ⟩

variable {n : Hy Node} {i j : Hy ℤ}

lemma Mid.mem (m : Mid l r f (some n)) : Ev (n ∈ circuit.nodes) :=
  m.head.mem.mono keys_some.mp

namespace Mid
variable [Scope] [Scale] [Sky] [Cal.DeviceOK] [EndAPI] [DAGAPI] [CellAPI]
  {τ : Hy Trial} (m : Mid l r f (some n))
  (g : Floats l r f) (w : Raw (reel τ n))

include m g w

-- Along a long stutter (same node at both ends), deep seam samples are central.

lemma deep (li : Long l (cal.time i)) (ir : Long (cal.time i) r) :
    Close .fine ((reel τ n).sample f i) 0 ∧
    Ev ((reel τ n).cell.dir ((reel τ n).sample f i) = f.dir (cal.time i)) := by
  have ok := g.follows.ok (li.le.and ir.le)
  apply w.sample (.const 0) _ ok
  · obtain ⟨v, v'⟩ := exists_view ok (i := i) (by
      simp only [Calendar.time, sub_self]; exact (ly).of_bound .zero)
    refine v'.dir.trans (.of_eq ?_)
    have z : speck (cal.time i) i 0 := by unfold speck; simp only [Calendar.time, sub_self]; ugrow []
    filter_upwards [Sky.firm, m.mem, g.center m li ir v',
      (v'.time.close.symm.trans z.close).eq v'.st (.const 0)] with _ d hn a e
    unfold Sight.Center at a
    rw [a, e, (d.closedRay hn).zero]
    exact (d.about hn).center.symm
  · exact w.base_valid.mono fun g => (by rw [norm_zero]; exact g.chart.pos)

variable {ρ : Hy ℝ}

-- Spilling to get bounded trims before using the reel box.

lemma trimmed (sρ : Std YY ρ) (pos : Ev (0 < ρ)) :
    ∃ x : Hy ℝ, Std YY x ∧ Ev (0 < x ∧
      ∀ i, x ≤ cal.time i - l → x ≤ r - cal.time i →
        ‖(reel τ n).sample f i‖ ≤ ρ ∧
        (reel τ n).cell.dir ((reel τ n).sample f i) = f.dir (cal.time i)) := by
  apply spill (fun x => 0 < x ∧ ∀ i, x ≤ cal.time i - l → x ≤ r - cal.time i →
    ‖(reel τ n).sample f i‖ ≤ ρ ∧
    (reel τ n).cell.dir ((reel τ n).sample f i) = f.dir (cal.time i))
  intro x hx
  rw [ev_and, ev_forall]
  refine ⟨hx.pos, fun i => ev_imp.mpr fun a => ev_imp.mpr fun b => ?_⟩
  obtain ⟨c, e⟩ := m.deep g w (hx.mono a) (hx.mono b)
  have d := Budget.infinitesimal_level_iff.mp c.tiny ρ sρ pos
  simp only [sub_zero, abs_norm] at d
  exact (d.mono le_of_lt).and e

lemma spell (q : Travels (wind τ) l r f) (sρ : Std YY ρ) (pos : Ev (0 < ρ)) :
    ∃ (i j : Hy ℤ), Ev (l ≤ cal.time i) ∧ Ev (cal.time j ≤ r) ∧
      Brief l (cal.time i) ∧ Brief (cal.time j) r ∧ Spell (reel τ n) ρ i j f := by
  obtain ⟨x, sx, hx⟩ := m.trimmed g w sρ pos
  obtain ⟨i, a, c⟩ := left_seam l sx
  obtain ⟨j, b, d⟩ := right_seam r sx
  have lo : Ev (l ≤ cal.time i) := filter_all _ => sub_nonneg.mp ((¡hx).1.le.trans ¡c)
  have hi : Ev (cal.time j ≤ r) := filter_all _ => sub_nonneg.mp ((¡hx).1.le.trans ¡d)
  have ij := (a.symm.long m.long).brief b.symm
  exact ⟨i, j, lo, hi, a, b, q.mono lo ij.le hi, ij.seam, filter_all _ => fun _ hk =>
    (¡hx).2 _ ((¡c).trans (sub_le_sub_right (cal.time_strictMono.monotone hk.1) _))
      ((¡d).trans (sub_le_sub_left (cal.time_strictMono.monotone hk.2) _))⟩

-- Thus both duration and frequency estimates at passage cost.

lemma estimates [ReelAPI] (q : Travels (wind τ) l r f) :
    Lim (max 0 (r - l - Param.t * L)) ∧ f.freq r ≐[Budget.poly YY (r-l)] f.freq l := by
  obtain ⟨ρ, sρ, pos, box⟩ := ReelAPI.box w
  obtain ⟨i, j, c, d, a, b, p⟩ := m.spell g w q sρ pos
  have law := box.basic p
  constructor
  · refine Budget.Bound.trans (.of_le (.of_forall (le_max_left ..)) ?_)
      ((a.lim.add law.duration).add b.lim)
    filter_upwards [c, d] with _ c d
    change max _ _ ≤ _ + max 0 (cal.time j - cal.time i - Param.t * L) + _
    apply max_le
    · exact add_nonneg (add_nonneg (sub_nonneg.mpr c) (le_max_left ..)) (sub_nonneg.mpr d)
    · linarith only [le_max_right 0 (cal.time j - cal.time i - Param.t * L)]
  · have ij : Ev (cal.time i ≤ cal.time j) := p.travels.le
    have sz : cal.time j - cal.time i ≲[ly] r-l :=
      .of_le (ij.mono sub_nonneg.mpr) (filter_all _ => sub_le_sub ¡d ¡c)
    have dp : (↑j - i) * cal.P ≲[ly] r-l := by simpa only [sub_mul, Calendar.time] using sz
    have sub := (p.long.poly_le_iff (Budget.poly_powers YY (r-l))).mpr (by
      ugrow [dp, (NearStd.refl stdP).order_one (.of_forall cal.P_pos.ne'),
        Budget.level_le_poly YY (r-l), m.long.huge.same_poly])
    have k := Beats.slow (w.medium l) (.refl _) q
    have hi := c.and (filter_all _ => (¡ij).trans ¡d)
    have hj := Ev.and (filter_all _ => (¡c).trans ¡ij) d
    have fl : f.freq (cal.time i) ≐[ly] f.freq l := (k.step q.left hi a).freq
    have fr : f.freq r ≐[ly] f.freq (cal.time j) := (k.step hj q.right b).freq
    have fm : f.freq (cal.time j) ≐[Budget.poly YY ((j : ℝ)-i)] f.freq (cal.time i) :=
      law.frequency
    ugrow [fl, fr, fm, sub, Budget.level_le_poly YY (r-l)]

end Mid

end

/-! ## Frequency accounting over the spine -/

lemma exp_vs_poly {d k x y : Hy ℝ} (hd : Huge YY d) (sk : Std YY k) (pk : Ev (0 < k))
    (h : x ≲[Budget.poly YY d] y) :
    x ≲[ly] y * Real.exp (k*d) := by
  have kh := (NearStd.refl sk).order_one (pk.mono (·.ne'))
  have a : Huge YY (k*d) := hd.of_le_level (by ugrow [kh])
    (filter_all _ => mul_pos ¡pk ¡hd.pos)
  have le : Budget.poly YY d ≤ Budget.poly YY (k*d) :=
    (hd.poly_le_iff (Budget.poly_powers ..)).mpr (by
      ugrow [a.same_poly, kh, Budget.level_le_poly YY (k*d)])
  have le' : Budget.poly YY (k*d) ≤ Budget.subpow YY (Real.exp (k*d)) := by
    simpa only [Real.log_exp] using a.exp.poly_log_le
  have e := a.exp.bound_subpow_iff.mp ((h.mono le).mono le')
    1 (.const 1) (.of_forall one_pos)
  refine (ly).of_bound (.of_abs_le ?_)
  filter_upwards [e] with _ e
  rwa [Real.rpow_one, mul_comm, ← abs_of_pos (Real.exp_pos _), ← abs_mul] at e

lemma join_exp {x y z a b c : Hy ℝ}
    (h : x ≲[ly] y * Real.exp a) (k : y ≲[ly] z * Real.exp b) (e : Ev (b + a = c)) :
    x ≲[ly] z * Real.exp c :=
  (h.trans (k.mul (.refl _))).trans (.of_ev_eq (by
    filter_upwards [e] with _ e; rw [← e, Real.exp_add, mul_assoc]))

@[upar_def] def swell : Hy ℝ := 1.2 / Splan

section
variable [Scale]

/-- A charge for a stint; zero charge reflects a frequency discount. -/
structure Bill (l r : Hy ℝ) (f : Hy Track) (p : Hy ℝ) : Prop where
  slow : f.freq r ≲[Budget.poly YY L] f.freq l
  rise : f.freq r ≲[ly] f.freq l * Real.exp (swell*(r-l))
  fall : f.freq l ≲[ly] f.freq r * Real.exp (swell*(r-l))
  decay : f.freq r ≲[ly] f.freq l * Real.exp (p*L - (r-l)/(2*Splan))

@[local_rule] lemma locBill : local_pred% YY Bill := by
  local_fields; show_local

/-- Frequency loss also at most polylogarithmic. -/
structure Notes (l r : Hy ℝ) (f : Hy Track) (p : Hy ℝ) : Prop where
  bill : Bill l r f p
  rev : f.freq l ≲[Budget.poly YY L] f.freq r

@[local_rule] lemma locNotes : local_pred% YY Notes := by
  local_fields; show_local

namespace Bill
variable {p q : Hy ℝ}

lemma trans (h : Bill l s f p) (k : Bill s r f q) : Bill l r f (p+q) :=
  ⟨k.slow.trans h.slow, join_exp k.rise h.rise (.of_forall (by intro; ring)),
    join_exp h.fall k.fall (.of_forall (by intro; ring)),
    join_exp k.decay h.decay (.of_forall (by intro; ring))⟩

lemma mono (h : Bill l r f p) (ok : Scale.Ok) (e : Ev (p ≤ q)) : Bill l r f q :=
  { h with decay := h.decay.trans ((Budget.Bound.refl _).mul (.of_le
    (.of_forall (Real.exp_pos _).le)
    (filter_all _ => Real.exp_le_exp.mpr (sub_le_sub_right
      (mul_le_mul_of_nonneg_right ¡e (¡(ok.L_pos)).le) _)))) }

lemma discount [Built] (h : Bill l r f penalty) (ok : Scale.Ok) : Discount l r f := by
  refine ⟨h.slow, (h.decay.mono level_le_sub).trans (.of_ev_eq ?_), h.rise, h.fall⟩
  filter_upwards [ok.pos] with _ a
  rw [Real.rpow_def_of_pos a, ← Real.exp_add]
  unfold L
  rw [Real.log_inv]
  ring_nf

lemma of_poly (ok : Scale.Ok) (lr : Long l r) (near : NearTime l r)
    (duration : Lim (max 0 (r-l-Param.t*L)))
    (h : f.freq r ≐[Budget.poly YY (r-l)] f.freq l) :
    Notes l r f 1 := by
  have a : Std YY swell := by upar
  have b : Ev (0 < swell) := by upar
  have rise := exp_vs_poly lr a b h.1
  have le := (lr.huge.poly_le_iff (Budget.poly_powers ..)).mpr
    ((near.mono (Budget.level_le_poly ..)).trans ok.hugeL.same_poly.1)
  refine ⟨⟨h.1.mono le, rise, exp_vs_poly lr a b h.2, ?_⟩, h.2.mono le⟩
  obtain ⟨c, sc, e⟩ := lim_le duration
  have num : Ev (Param.t ≤ 1 ∧ swell ≤ 1/4 ∧ 4 ≤ 2*Splan) := by upar
  refine rise.trans ((Budget.Bound.refl _).mul (.of_le (.of_forall (Real.exp_pos _).le) ?_))
  filter_upwards [num, e, lr.lt, ok.L_pos, ok.hugeL c sc] with _ a e lr p q
  have total : r-l ≤ 2*L := by
    linarith only [(le_max_right _ _).trans e, q, mul_le_mul_of_nonneg_right a.1 p.le]
  have w := sub_nonneg.mpr lr.le
  apply Real.exp_le_exp.mpr
  linarith only [total, mul_le_mul_of_nonneg_right a.2.1 w,
    div_le_div_of_nonneg_left w (by norm_num) a.2.2]

lemma free (le : Ev (l ≤ r))
    (d : f.freq r ≲[ly] f.freq l * Real.exp (-(r-l)/(2*Splan)))
    (fall : f.freq l ≲[ly] f.freq r * Real.exp (swell*(r-l))) :
    Bill l r f 0 := by
  have nonneg := le.mono sub_nonneg.mpr
  have e : Real.exp (-(r-l)/(2*Splan)) ≲[ly] 1 := .of_le (.of_forall (Real.exp_pos _).le)
    (filter_all _ => Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr ¡nonneg) ¡(show Ev (0 ≤ 2*Splan) by upar)))
  have a : 1 ≲[ly] Real.exp (swell*(r-l)) := .of_le (.of_forall zero_le_one)
    (filter_all _ => Real.one_le_exp (mul_nonneg ¡(show Ev (0 ≤ swell) by upar) ¡nonneg))
  exact ⟨(show f.freq r ≲[ly] f.freq l by ugrow [e, d]).mono (Budget.level_le_poly ..),
    by ugrow [e, d, a], fall, by simpa only [zero_mul, zero_sub, neg_div] using d⟩

omit [Scale] in
lemma exp_ge (h : Lim s) : 1 ≲[ly] Real.exp s := by
  obtain ⟨c, sc, e⟩ := lim_le h.neg
  refine Budget.bound_level_iff.mpr ⟨Real.exp c, sc.map Real.exp,
    .of_forall (Real.exp_pos _), ?_⟩
  filter_upwards [e] with _ e
  rw [abs_one, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  exact Real.one_le_exp (by linarith only [e])

lemma short {o : Hy ℝ} {m : Hy Met} {M : Medium o m}
    (h : Beats M d l r f) (b : Brief l r) : Bill l r f 0 := by
  have a : f.freq r ≐[ly] f.freq l := (h.step h.left h.right b).freq
  apply free h.follows.le
  · have v := exp_ge (s := -(r-l)/(2*Splan)) (by
      simp only [div_eq_mul_inv]
      simpa only [one_mul] using b.lim.neg.mul (show Std YY (2*Splan)⁻¹ by upar).level_bound)
    ugrow [a, v]
  · have v : Lim (swell*(r-l)) := by
      simpa only [one_mul] using (show Std YY swell by upar).level_bound.mul b.lim
    ugrow [a, exp_ge v]

end Bill

lemma Notes.trans {p q : Hy ℝ} (h : Notes l s f p) (k : Notes s r f q) :
    Notes l r f (p+q) := ⟨h.bill.trans k.bill, h.rev.trans k.rev⟩

lemma Notes.mono {p q : Hy ℝ} (h : Notes l r f p) (ok : Scale.Ok) (e : Ev (p ≤ q)) :
    Notes l r f q := ⟨h.bill.mono ok e, h.rev⟩

end

variable [Cal.Device] [Built] [Bench] [Stock] [Venue] [Stone]
variable {p : Hy Spine}

namespace Path
variable (h : Path l r f p)
include h

lemma card : Ev (p.n ≤ circuit.nodes.card) := by
  have adj : Ev (∀ j < p.n, Adjacent circuit (p.node j) (p.node (j+1))) :=
    ev_forall.mpr fun _ => ev_imp.mpr h.adj
  classical
  filter_upwards [adj] with _ a
  have k : ∀ j ≤ p.n, j + rankN circuit (p.node j) ≤ circuit.nodes.card := by
    intro j hj
    induction j with
    | zero => rw [zero_add]; exact Finset.card_filter_le ..
    | succ j ih =>
      have := rankN_lt (a j hj)
      have := ih (le_of_lt hj)
      omega
  exact (Nat.le_add_right ..).trans (k _ le_rfl)

lemma seams : Ev (∀ j ≤ p.n+1, p.seam j ∈ Icc l r) := by
  filter_upwards [h.left, h.right, h.rising] with _ a b m
  rw [← a, ← b]
  exact fun _ hj => ⟨m.monotoneOn (Nat.zero_le _) hj (Nat.zero_le _),
    m.monotoneOn hj (Nat.le_refl _) hj⟩

lemma seam {j : Hy ℕ} (hj : Ev (j ≤ p.n+1)) : Ev (p.seam j ∈ Icc l r) :=
  filter_all _ => (¡(h.seams)) _ ¡hj

lemma le : Ev (l ≤ r) :=
  (h.seam (.of_forall le_rfl)).mono fun e => e.1.trans e.2

lemma bill [Scale]
    (step : ∀ j : Hy ℕ, Ev (j ≤ p.n) → Notes (p.seam j) (p.seam (j+1)) f 1) :
    Notes l r f (p.n + 1) := by
  let P (j : Hy ℕ) := Ev (j ≤ p.n) → Notes (p.seam 0) (p.seam (j+1)) f ((j : ℝ) + 1)
  have a : ∀ j : Hy ℕ, Std YY j → P j := by
    refine Local.induction (P := P) (by show_local) ?_ ?_
    · intro hj
      simpa using step 0 hj
    · intro j _ ih hj
      simpa only [Nat.cast_add, Nat.cast_one] using (ih (hj.mono Nat.le_of_lt)).trans (step _ hj)
  have last : Notes (p.seam 0) (p.seam (p.n+1)) f ((p.n : ℝ)+1) :=
    a _ h.std (.of_forall le_rfl)
  uswap last
  exact filter_all _ => Prod.ext ¡(h.left) ¡(h.right)

end Path

section
variable [Cal.Program] [Scope] [Scale]

/-- With reel data, and estimates on red stints. -/
structure Cabin (τ : Hy Trial) : Prop extends Hull τ where
  raw {n : Hy Node} : Ev (n ∈ circuit.nodes) → Raw (reel τ n)
  offset {n : Hy Node} : Ev (n ∈ circuit.nodes) → ∀ e : End,
    Close .fine ((reel τ n).offset e) (sky.offset n e)
  red_price {l r : Hy ℝ} {f : Hy Track} :
    Travels (wind τ) l r f → Mid l r f none →
    f.freq r ≲[ly] f.freq l * Real.exp (-(r-l)/Splan)
  red_floor {l r : Hy ℝ} {f : Hy Track} :
    Travels (wind τ) l r f → Mid l r f none →
    f.freq l ≲[ly] f.freq r * Real.exp (swell*(r-l))

namespace Cabin
variable {τ : Hy Trial} (h : Cabin τ)
include h

lemma red_duty (q : Travels (wind τ) l r f) (m : Mid l r f none) : Bill l r f 0 := by
  apply Bill.free q.le _ (h.red_floor q m)
  refine (h.red_price q m).trans ((Budget.Bound.refl _).mul (.of_le
    (.of_forall (Real.exp_pos _).le) ?_))
  filter_upwards [q.le, show Ev (0 < Splan) by upar] with _ le a
  rw [neg_div, neg_div, Real.exp_le_exp, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr le) a (by linarith only [a])

variable [Sky] [Cal.DeviceOK] [EndAPI] [DAGAPI] [CellAPI] [ReelAPI]

lemma pay_path (q : Travels (wind τ) l r f) (g : Floats l r f) (a : Path l r f p) :
    Notes l r f penalty := by
  have le : Ev ((p.n : ℝ) + 1 ≤ penalty) := a.card.mono fun e =>
    add_le_add (Nat.cast_le.mpr e) (by norm_num)
  refine Notes.mono (a.bill ?_) h.live.ok le
  intro j hj
  have s := (a.seam (hj.mono Nat.le_succ_of_le)).left
  have t := (a.seam (hj.mono Nat.succ_le_succ)).right
  have m := a.mid hj
  have f := q.mono s m.long.le t
  obtain ⟨b, c⟩ := m.estimates (g.restrict s m.long.le t) (h.raw m.mem) f
  exact Bill.of_poly h.live.ok m.long f.duration b c

lemma discount (q : Travels (wind τ) l r f) (g : Floats l r f) : Discount l r f := by
  refine Bill.discount ?_ h.live.ok
  have pn : Ev (0 ≤ penalty) := .of_forall (by intro; unfold penalty; positivity)
  rcases brief_or q.le with b | lr
  · exact (Bill.short (h.beats q) b).mono h.live.ok pn
  rcases g.partition lr with m | ⟨t, p, m, a⟩
  · exact (h.red_duty q m).mono h.live.ok pn
  rcases m with e | m
  · refine (h.pay_path (p := p) q g ?_).bill
    uswap a; exact e.mono Eq.symm
  · simpa only [zero_add] using
      (h.red_duty (q.mono (.of_forall le_rfl) m.long.le a.le) m).trans
        (h.pay_path (q.mono m.long.le a.le (.of_forall le_rfl)) (g.last (m.long.le.and a.le)) a).bill

lemma drop (q : Travels (wind τ) l r f) (g : Floats l r f)
    (d : f.freq r ≺[sub] f.freq l) : Red l f := by
  by_contra n
  apply d
  rcases brief_or q.le with b | lr
  · exact ((h.beats q).step q.left q.right b).freq.2.mono level_le_sub
  · obtain ⟨_, a⟩ := g.path_of lr n
    exact (h.pay_path q g a).rev.mono h.live.ok.huge.poly_log_le

end Cabin

end

/-! ## Sparse constraints -/

def Spine.knots (p : Spine) : Finset ℝ := (Finset.range (p.n+2)).image p.seam

def CleanCut (F : Hy (Finset ℝ)) (s t : Hy ℝ) : Prop :=
  ∀ u : Hy ℝ, Ev (u ∈ F) → Ev (u < s) ∨ Long t u

namespace Path
variable (h : Path l r f p)
include h

lemma knot_std : Std YY p.knots.card :=
  (h.std.map (·+2)).of_le (.of_forall (Finset.card_image_le.trans (Finset.card_range _).le))

lemma knot_left : Ev (l ∈ p.knots) := by
  filter_upwards [h.left] with _ e
  rw [← e]
  exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.zero_lt_succ _))

lemma locate (hs : Ev (s ∈ Icc l r)) :
    ∃ j : Hy ℕ, Ev (j ≤ p.n ∧ s ∈ Icc (p.seam j) (p.seam (j+1))) := by
  suffices Ev (∃ j, j ≤ p.n ∧ s ∈ Icc (p.seam j) (p.seam (j+1))) from ev_exists.mp this
  filter_upwards [hs, h.left, h.right] with _ hs a b
  by_contra! z
  have k : ∀ j ≤ p.n, p.seam (j+1) < s := by
    intro j hj
    induction j with
    | zero =>
      exact lt_of_not_ge fun le => z _ hj ⟨a.le.trans hs.1, le⟩
    | succ j ih =>
      exact lt_of_not_ge fun le => z _ hj ⟨(ih (le_of_lt hj)).le, le⟩
  exact (k _ le_rfl).not_ge (hs.2.trans b.ge)

lemma span [Sky] [Cal.DeviceOK] [EndAPI] [DAGAPI] [CellAPI] (g : Floats l r f)
    (hs : Ev (l ≤ s)) (st : Long s t) (tr : Ev (t ≤ r))
    (av : CleanCut p.knots s t) :
    ∃ n : Hy Node, Mid s t f (some n) := by
  obtain ⟨j, hj⟩ := h.locate (hs.and (st.after tr).le)
  have m := h.mid hj.left
  have k : Ev (p.seam (j+1) ∈ p.knots) :=
    hj.left.mono fun e => Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
  rcases av _ k with e | e
  · exact False.elim (ev_not.mp (e.mono not_le.mpr) hj.right.right)
  · have a := g.restrict (h.seam (hj.left.mono Nat.le_succ_of_le)).left m.long.le
      (h.seam (hj.left.mono Nat.succ_le_succ)).right
    exact ⟨_, a.submid m hj.right.left st e.le⟩

end Path

namespace Floats
variable [Sky] [Cal.DeviceOK] [EndAPI] [DAGAPI] [CellAPI] (h : Floats l r f)
include h

lemma red_before (m : Mid l r f none) (lt : Ev (l ≤ t)) (tr : Long t r) : Red t f :=
  (h.last (lt.and tr.le)).red_curve tr m.tail

/-- Any long stretch avoiding a finite list of knots (including
clearance to its right) is red at right or through stays near one node. -/
lemma sparse : ∃ F : Hy (Finset ℝ), Std YY F.card ∧
    ∀ {s t : Hy ℝ}, Ev (l ≤ s) → Long s t → Ev (t ≤ r) → CleanCut F s t →
      Red t f ∨ ∃ n : Hy Node, Mid s t f (some n) := by
  rcases brief_or h.follows.le with b | lr
  · exact ⟨∅, .const _, fun ls st tr => False.elim (b.no ((st.before ls).after tr))⟩
  rcases h.partition lr with m | ⟨u, p, a, g⟩
  · refine ⟨{r}, by simpa using (Std.const (k := YY) 1), fun ls st tr av => ?_⟩
    rcases av r (.of_forall (Finset.mem_singleton_self _)) with e | e
    · exact False.elim (ev_not.mp (e.mono not_le.mpr) (st.after tr).le)
    · exact .inl (h.red_before m (st.before ls).le e)
  refine ⟨p.knots, g.knot_std, fun ls st tr av => ?_⟩
  rcases a with k | m
  · have g' : Path l r f p := by uswap g; exact k.mono Eq.symm
    exact .inr (g'.span h ls st tr av)
  rcases av u g.knot_left with e | e
  · exact .inr (g.span (h.last (m.long.le.and g.le)) (e.mono le_of_lt) st tr av)
  · exact .inl ((h.init (m.long.le.and g.le)).red_before m (st.before ls).le e)

end Floats

/-! ## Tickets

The basis of a passage view is a "still": an anchor and
an exact limiting shot relative to the anchor. A ticket
requires that valid, and with a suitably deep choice of seam,
but it need not be far (it could be on the central leaf).
Two tickets on opposite ends suffice to observe the full
passage in coordinates, and for far tickets there is a
matching rule for their titles (the limiting labels including
echo lift).
-/

open Generic

structure Still where
  anchor : ℤ
  shot : Shot
  deriving Inhabited

def Still.idx (x : Still) : ℤ := x.anchor + x.shot.a.i
def Still.title [UIdx] (e : End) (x : Still) : ℝ :=
  sky.label e x.shot + x.anchor
def Still.sight [UIdx] (e : End) (x : Still) : Sight :=
  ⟨x.shot.time, sky.dir e x.shot⟩
def Still.entry (e : End) (x : Still) : BP := e.embed x.shot.wing

/-- Traveler matches this still. -/
def Shows (e : End) (x : Hy Still) (t : Hy ℝ) (f : Hy Track) : Prop :=
  View t f x.anchor (x.sight e)

variable [Scope] [Scale]

def Small (τ : Hy Trial) (n : Hy Node) (ρ : Hy ℝ) : Prop :=
  Std YY ρ ∧ Ev (0 < ρ) ∧ BoxLaw (reel τ n) ρ

structure Ticket (τ : Hy Trial) (n : Hy Node) (e : End) (x : Hy Still) : Prop where
  std : Std YY x.shot
  node : Ev (x.shot.node = n)
  peels : Ev (sky.Peels e x.shot)
  inset : Ev (0 < signed e (cal.time x.shot.a.i - x.shot.time))
  small : ∃ ρ : Hy ℝ, Small τ n ρ ∧ Ev (‖x.shot.wing‖ < ρ)

variable {τ : Hy Trial} {n : Hy Node} {ρ : Hy ℝ} {e : End} {x y : Hy Still}

namespace Ticket
variable (h : Ticket τ n e x)
include h

lemma std_node : Std YY n := (h.std.map Shot.node).congr h.node

lemma mem : Ev (n ∈ circuit.nodes) := by
  filter_upwards [h.peels, h.node] with _ p eq
  exact eq ▸ p.mem

lemma stays : Ev (x.shot.a.Stays (sky.cell n) cal.P sky.g e) := by
  filter_upwards [h.peels, h.node] with _ p eq
  rw [← eq]; exact p.stays

lemma key [Sky] [EndAPI] : Ev ((x.sight e).key sky e = some n) := by
  filter_upwards [Sky.firm, h.peels, h.node] with _ g p eq
  rw [← eq]; exact g.key_iff.mpr ⟨p.mem, p.stays.toEnds (g.about p.mem)⟩

lemma tag [Sky] [EndAPI] (a : Shows e x t f) : Tag e t f (some n) :=
  ⟨_, _, a, h.key⟩

variable [Cal.DeviceOK]

lemma brief (a : Shows e x t f) : Brief t (cal.time x.idx) :=
  Brief.trans (Brief.symm (View.lim a)) (time_add_brief _ (h.std.map (fun z => z.a.i)))

lemma deep (a : Shows e x t f) : Ev (0 < signed e (cal.time x.idx - t)) := by
  have k := Budget.infinitesimal_level_iff.mp (View.time a) _
    (by ustd [std_cal_time, h.std]) h.inset
  filter_upwards [k] with _ k
  rw [Still.idx, Calendar.time_add]
  cases e
  · exact sub_pos.mpr (by
      have := (abs_lt.mp k).2
      change t - cal.time x.anchor - x.shot.time < _ - _ at this
      linarith only [this])
  · apply neg_pos.mpr
    have := (abs_lt.mp k).1
    change -(-(_ - _)) < t - cal.time x.anchor - x.shot.time at this
    linarith only [this]

variable [CellAPI]

lemma sample (a : Shows e x t f) (g : Floats l r f) (w : Raw (reel τ n))
    (ht : Ev (t ∈ Icc l r)) (hi : Ev (cal.time x.idx ∈ Icc l r)) :
    Close .fine ((reel τ n).sample f x.idx) (x.entry e) := by
  have c := (g.seam ht a (h.std.map fun z => z.a.i) hi).2
  refine (w.sample (h.std.map fun z => e.embed z.wing) ?_ (g.follows.ok hi)
    (c.trans (.of_eq ?_))).1
  · filter_upwards [h.stays] with _ k
    rw [End.norm_embed]
    exact k.good.1
  · filter_upwards [w.base_valid, h.stays, h.node] with _ v k eq
    change pRay sky.g _ (x.shot.a.direction _ _ _ _) _ = _
    rw [eq]
    exact (v.facts.good k.good).seam

/-- Near enough to one cut, sample stays in the box by the
limiting inward stay. -/
lemma close_samples [Sky] [TailAPI] (a : Shows e x t f) (g : Floats l r f) (w : Raw (reel τ n))
    (sr : Std YY ρ) (hx : Ev (‖x.shot.wing‖ < ρ))
    (ht : Ev (t ∈ Icc l r)) {i : Hy ℤ} (hi : Ev (cal.time i ∈ Icc l r))
    (b : Brief t (cal.time i)) (later : Ev (e.later x.idx i)) :
    Ev (‖(reel τ n).sample f i‖ ≤ ρ ∧
      (reel τ n).cell.dir ((reel τ n).sample f i) = f.dir (cal.time i)) := by
  have si := seam_shift (View.lim a) b.symm
  have p := (g.seam ht a si (by simp only [add_sub_cancel]; exact hi)).2
  simp only [add_sub_cancel] at p
  let u : Hy BP := e.embed (x.shot.a.shift (sky.cell n) cal.P sky.g e (i-x.anchor)).x.2
  have su : Std YY u := by unfold u; ustd [Sky.std, h.std_node, stdP, h.std, si]
  have d : Ev (‖u‖ < (reel τ n).base.win.r ∧ ‖u‖ < ρ ∧
      pRay sky.g (x.sight e).t (x.sight e).e (↑(i-x.anchor) * cal.P) = (sky.cell n).dir u) := by
    filter_upwards [h.node, h.stays, w.pinned, hx, later] with _ hn k w hx later
    have l : e.later x.shot.a.i (i-x.anchor) := by
      cases e <;> simp only [End.stable_later, End.unstable_later, Still.idx] at later ⊢ <;> omega
    have q := w.tail.stays k
    simp only [u, End.norm_embed]
    refine ⟨(q.stays l).good.1, (q.norm l).trans_lt hx, ?_⟩
    change pRay sky.g _ (x.shot.a.direction _ _ _ _) _ = _
    rw [hn]
    exact q.sample l
  obtain ⟨c1, c2⟩ := w.sample su d.left (g.follows.ok hi)
    (p.trans (.of_eq d.right.right))
  refine Ev.and ?_ c2
  refine (c1.norm.mem_of_interior (su.map _) (sr.map Iio) ?_).mono fun e => le_of_lt e
  simpa only [interior_Iio, mem_Iio] using d.right.left

end Ticket

/-- Two ends of a passage (both on one bridge). -/
structure Passage (τ : Hy Trial) (n : Hy Node) (l r : Hy ℝ) (f : Hy Track)
    (x y : Hy Still) : Prop where
  left : Ticket τ n .stable x
  right : Ticket τ n .unstable y
  showsL : Shows .stable x l f
  showsR : Shows .unstable y r f
  travel : Travels (wind τ) l r f
  long : Long l r

namespace Passage
variable (h : Passage τ n l r f x y)
include h

lemma mid [Sky] [EndAPI] : Mid l r f (some n) :=
  ⟨h.long, h.left.tag h.showsL, h.right.tag h.showsR⟩

variable [Cal.DeviceOK]

lemma l_idx : Ev (l ≤ cal.time x.idx) :=
  (h.left.deep h.showsL).mono fun a => sub_nonneg.mp a.le

lemma r_idx : Ev (cal.time y.idx ≤ r) :=
  (h.right.deep h.showsR).mono fun a => sub_nonpos.mp (neg_pos.mp a).le

lemma between : Long (cal.time x.idx) (cal.time y.idx) :=
  (h.left.brief h.showsL).symm.long (h.long.brief (h.right.brief h.showsR))

lemma l_mem : Ev (cal.time x.idx ∈ Icc l r) :=
  h.l_idx.and (h.between.after h.r_idx).le

lemma r_mem : Ev (cal.time y.idx ∈ Icc l r) :=
  (h.between.before h.l_idx).le.and h.r_idx

variable [Cal.Program] [CellAPI] (b : Cabin τ)
include b

lemma l_sample : Close .fine ((reel τ n).sample f x.idx) (x.entry .stable) :=
  h.left.sample h.showsL (b.floats h.travel) (b.raw h.left.mem) h.travel.left h.l_mem

lemma r_sample : Close .fine ((reel τ n).sample f y.idx) (y.entry .unstable) :=
  h.right.sample h.showsR (b.floats h.travel) (b.raw h.left.mem) h.travel.right h.r_mem

lemma spell [Sky] [EndAPI] [DAGAPI] [TailAPI]
    (sr : Std YY ρ) (hx : Ev (‖x.shot.wing‖ < ρ)) (hy : Ev (‖y.shot.wing‖ < ρ)) :
    Spell (reel τ n) ρ x.idx y.idx f := by
  refine ⟨h.travel.mono h.l_idx h.between.le h.r_idx, h.between.seam,
    ev_forall.mpr fun i => ev_imp.mpr fun hi => ?_⟩
  have hm : Ev (cal.time i ∈ Icc l r) := filter_all _ =>
    ⟨(¡(h.l_idx)).trans (cal.time_strictMono.monotone (¡hi).1),
      (cal.time_strictMono.monotone (¡hi).2).trans ¡(h.r_idx)⟩
  have g := b.floats h.travel
  have w := b.raw h.left.mem
  rcases brief_or hm.left with a | a
  · apply h.left.close_samples h.showsL g w sr hx h.travel.left hm a
      (hi.left.mono End.stable_later.mpr)
  rcases brief_or hm.right with d | d
  · apply h.right.close_samples h.showsR g w sr hy h.travel.right hm d.symm
      (hi.right.mono End.unstable_later.mpr)
  obtain ⟨c, r⟩ := h.mid.deep g w a d
  refine Ev.and ?_ r
  have z := Budget.infinitesimal_level_iff.mp c.tiny _ sr
    (hx.mono fun hx => (norm_nonneg _).trans_lt hx)
  simp only [sub_zero, abs_norm] at z
  exact z.mono le_of_lt

end Passage

lemma Ticket.both {e' : End} (a : Ticket τ n e x) (b : Ticket τ n e' y) :
    ∃ ρ : Hy ℝ, Small τ n ρ ∧ Ev (‖x.shot.wing‖ < ρ) ∧ Ev (‖y.shot.wing‖ < ρ) := by
  obtain ⟨ρ, r, c⟩ := a.small
  obtain ⟨σ, s, d⟩ := b.small
  rcases Ultra.ev_or.mp (show Ev (ρ ≤ σ ∨ σ ≤ ρ) from .of_forall (le_total ..)) with g|g
  · exact ⟨_, s, filter_all _ => (¡c).trans_le ¡g, d⟩
  · exact ⟨_, r, c, filter_all _ => (¡d).trans_le ¡g⟩

/-- On a noncentral leaf. -/
def Opened (x : Hy Still) : Prop := Ev (x.shot.wing.1 ≠ 0)

def Reel.unit (w : Reel) := w.μ * w.P

def Reel.tap (w : Reel) (e : End) (i : ℤ) (f : Track) :=
  w.tag e i (w.sample f i).1.1

end

open Generic

section

namespace Raw
variable [Scale] {w : Hy Reel} (h : Raw w)
include h

lemma unit : w.unit ≐[ly] 1 := by
  unfold Reel.unit
  ugrow [h.speed, (NearStd.refl h.std_P).order_one (h.pos.mono (·.ne'))]

lemma clock {a b : Hy ℝ} {e : End} (s : Std YY b)
    (c : Close .fine a b)
    (g : Ev (w.base.win.onClock e 0 b)) :
    Close .fine (w.cell.chart.clock e w.D a) (w.base.chart.clock e 0 b) := by
  have d : Close .fine w.D 0 := by
    apply Close.of_real; simp only [sub_zero]; exact h.D
  apply Close.of_fiber (by ustd [h.std_base, s])
  filter_upwards [h.cell, d.fiber (.const 0), (h.opening.left.mono (·.le)).fiber YY,
    c.fiber s, g] with _ k d p c g
  have v := k.chart.clock d p (t := 1) zero_lt_one
    (by rw [mul_one]; exact g)
  have y := v.tendsto.comp (tendsto_id.prodMk (tendsto_const_nhds.prodMk_nhds
    (tendsto_const_nhds.prodMk_nhds c)))
  simpa [Function.comp_def] using y

lemma slip_label {a : Hy ℝ} (i : Hy ℤ) (ha : Ev (|a| ≤ w.base.win.r)) :
    Ev (w.tag .unstable i a = w.tag .stable i a + w.unit * w.N) := by
  filter_upwards [h.fixed, h.valid, h.opening, h.slip, ha] with _ eq g o s ha
  rw [← eq.1] at ha
  have k := g.chart.clock.slip o.1 o.2 ha
  unfold Reel.tag Reel.unit
  rw [s, sub_eq_iff_eq_add.mp k]
  ring

end Raw

lemma entry_fst (z : Still) (e : End) : (z.entry e).1.1 = z.shot.wing.1 := by
  cases e <;> rfl

variable [Cal.Device] [Built] [Bench] [Stock] [Venue] [Stone] [Scope] [Scale]
  {τ : Hy Trial} {n : Hy Node}
  {x y : Hy Still} {e : End}

namespace Ticket
variable (h : Ticket τ n e x)
include h

lemma far (o : Opened x) : Ev (sky.Far e x.shot) :=
  filter_all _ => (¡(h.peels)).far ¡o

lemma on_clock (w : Raw (reel τ n)) (o : Opened x) :
    Ev ((sky.cell n).win.onClock e 0 x.shot.wing.1) := by
  filter_upwards [w.base_valid, h.node, h.far o] with _ g n p
  have v := p.valid
  rw [n] at v
  exact v.onClock ⟨le_rfl, g.chart.bound.le⟩

lemma std_wing : Std YY x.shot.wing.1 := h.std.map (fun z => z.wing.1)

lemma signed (w : Raw (reel τ n)) (o : Opened x) :
    Ev (0 < Hb.signed e x.shot.wing.1) :=
  (h.on_clock w o).right.right.mono (fun a => a.resolve_left (not_not.mpr rfl))

lemma scalar_norm : Ev (|x.shot.wing.1| < (sky.cell n).win.r) := by
  filter_upwards [h.stays] with _ k
  exact (norm_fst_le _).trans_lt k.good.1

lemma title [Cal.Program] (b : Cabin τ) (o : Opened x)
    {a : Hy ℝ} (c : Close .fine a x.shot.wing.1) :
    (reel τ n).tag e x.idx a - (reel τ n).unit * x.title e ≺[ly] 1 := by
  have w := b.raw h.mem
  have p := (w.clock h.std_wing c (h.on_clock w o)).real
  have q := (b.offset h.mem e).real
  let d : Hy ℝ := ((reel τ n).cell.chart.clock e (reel τ n).D a -
      (reel τ n).base.chart.clock e 0 x.shot.wing.1)
      + ((reel τ n).offset e - sky.offset n e)
  have sm : d ≺[ly] 1 := Budget.StrictBound.add p q
  have sa : (reel τ n).unit * d ≺[ly] 1 := by ugrow [sm, w.unit]
  refine fun z => sa (z.trans (.of_ev_eq ?_))
  filter_upwards [h.node] with _ eq
  simp only [Reel.tag, Still.title, Still.idx, Reel.unit, reel, d, Generic.Scene.label,
    Address.value, eq, Shot.wing, Int.cast_add, sky]
  field_simp [cal.P_pos.ne']
  ring

end Ticket

/-- Limiting labels agree up to slip, with infinitesimal absolute residual. -/
def Matched (τ : Hy Trial) (n : Hy Node) (x y : Hy Still) : Prop :=
  y.title .unstable - x.title .stable - τ.N n.bank ≺[ly] 1

namespace Passage
variable [Cal.DeviceOK] [Cal.Program] [CellAPI] {l r : Hy ℝ} {f : Hy Track}
  (h : Passage τ n l r f x y) (b : Cabin τ)
include h b

lemma l_scalar :
    Close .fine ((reel τ n).sample f x.idx).1.1 x.shot.wing.1 :=
  ((h.l_sample b).fst.fst).trans (.of_eq (.of_forall (entry_fst ..)))

lemma r_scalar :
    Close .fine ((reel τ n).sample f y.idx).1.1 y.shot.wing.1 :=
  ((h.r_sample b).fst.fst).trans (.of_eq (.of_forall (entry_fst ..)))

variable [Sky] [EndAPI] [DAGAPI] [TailAPI]

lemma inbound (o : Opened x) : Inbound (reel τ n) x.idx y.idx f := by
  have w := b.raw h.left.mem
  have pos : Ev (0 < x.shot.wing.1) := h.left.signed w o
  have s := h.left.std_wing
  obtain ⟨_, ⟨sr, -, box⟩, hx, hy⟩ := h.left.both h.right
  refine (box.basic (h.spell b sr hx hy)).inbound ?_ ?_
  · exact ((h.l_scalar b).symm.lt s pos).mono (fun he => by linarith only [he])
  · have p := (h.l_scalar b).real
    change _ - _ ≺[ly] 1 at p
    ugrow [p, (NearStd.refl s).order_one (pos.mono (·.ne'))]

-- Left ticket far: sample even at right seam reads
-- left title, by stable clock transport.

lemma issued (o : Opened x) :
    (reel τ n).tap .stable y.idx f - (reel τ n).unit * x.title .stable ≺[ly] 1 := by
  have p := (h.inbound b o).tag
  have q := h.left.title b o (h.l_scalar b)
  unfold Reel.tap
  simpa only [sub_add_sub_cancel] using p.add q

-- And right ticket far: unstable clock reading applies there,
-- yielding the slip.

lemma matched (ox : Opened x) (oy : Opened y) : Matched τ n x y := by
  have w := b.raw h.left.mem
  have p := h.issued b ox
  have q := h.right.title b oy (h.r_scalar b)
  have e := w.slip_label y.idx (a := ((reel τ n).sample f y.idx).1.1) (by
    apply ((h.r_scalar b).norm.mem_of_interior
      (h.right.std_wing.map norm) (w.std_base.map (fun z => Iic z.win.r)))
    simp only [interior_Iic]
    exact h.right.scalar_norm)
  have u : (reel τ n).unit * (y.title .unstable - x.title .stable - (reel τ n).N) ≺[ly] 1 := by
    unfold Reel.tap at p
    refine fun z => (p.sub q) (z.trans (.of_ev_eq ?_))
    filter_upwards [e] with _ e
    rw [e]
    ring
  unfold Matched
  change _ - (reel τ n).N ≺[ly] 1
  ugrow [u, w.unit]

end Passage

end

lemma inset_late (e : End) {p : ℝ} (hp : 0 < p) (t : ℝ) :
    ∀ᶠ i : ℤ in e.towards, 0 < signed e (i*p - t) := by
  cases e
  · exact (tendsto_intCast_atTop_atTop.eventually (eventually_gt_atTop (t/p))).mono
      (fun _ g => sub_pos.mpr ((div_lt_iff₀ hp).mp g))
  · obtain ⟨j, hj⟩ := exists_int_lt (t/p)
    exact (eventually_le_atBot j).mono (fun _ h =>
      neg_pos.mpr (sub_neg.mpr ((lt_div_iff₀ hp).mp ((Int.cast_le.mpr h).trans_lt hj))))

-- Any sample on an end has ticket representation for that end.

lemma Firm.peel [EndAPI] [TailAPI] {d : Scene} {v : Sight} {n : Node} {e : End}
    (g : Firm d) (pos : 0 < d.P)
    (hv : v.Ok) (h : v.key d e = some n) {ρ : ℝ} (pr : 0 < ρ) :
    ∃ z : Shot, z.node = n ∧ z.time = v.t ∧ d.dir e z = v.e ∧
      d.Peels e z ∧ ‖z.wing‖ < ρ ∧ 0 < signed e (z.a.i*d.P - v.t) := by
  obtain ⟨m, a⟩ := Firm.key_node h
  obtain ⟨j, ha, hk⟩ := (a.late_stays (g.about m)).exists
  have q := (g.about m).toPinned.tail.stays ha
  rw [normed_eq hv.unit] at hk
  obtain ⟨i, l, deep, sm⟩ := ((e.eventually_later j).and ((inset_late e pos v.t).and
    (q.zero.eventually (Metric.ball_mem_nhds _ pr)))).exists
  let z : Shot := ⟨n, ((d.cell n).decode d.P d.g e j v.t v.e).shift (d.cell n) d.P d.g e i⟩
  have hd : d.dir e z = v.e := (q.direction l).trans hk
  refine ⟨z, rfl, rfl, hd, ⟨m, q.stays l, ?_⟩, ?_, deep⟩
  · rw [hd]
    exact hv.rad.trans (by norm_num)
  · rw [dist_zero_right] at sm
    exact sm

section
variable [Cal.Device] [Built] [Bench] [Stock] [Venue] [Stone] [Scope] [Cal.Program] [Scale] [Sky]

lemma Cabin.peel [ReelAPI] [EndAPI] [TailAPI] {e : End} {τ : Hy Trial} {v : Hy Sight}
    (h : Cabin τ) (i : Hy ℤ) (sv : Std YY v) (hv : Ev v.Ok) {n : Hy Node}
    (k : Ev (v.key sky e = some n)) :
    ∃ z : Hy Shot, Ticket τ n e ⟨i, z⟩ ∧ Ev (z.time = v.t ∧ sky.dir e z = v.e) := by
  have m := k.mono fun a => (Firm.key_node a).1
  obtain ⟨ρ, sr, pr, law⟩ := ReelAPI.box (h.raw m)
  have sn : Std YY n := (Sky.std.map (fun d => (d.c.nodes : Set Node))).of_mem_finite
    (.of_forall (Finset.finite_toSet _)) m
  have ex := filter_all _ => (¡Sky.firm).peel cal.P_pos ¡hv ¡k ¡pr
  change Ev _ at ex
  rw [Std.ev_exists (k := YY)] at ex
  · obtain ⟨z, sz, q⟩ := ex
    refine ⟨z, ⟨sz, q.left, q.right.right.right.left, ?_,
      ρ, ⟨sr, pr, law⟩, q.right.right.right.right.left⟩, q.right.left.and q.right.right.left⟩
    filter_upwards [q] with _ q
    rw [q.2.1]; exact q.2.2.2.2.2
  · ustd [Sky.std, sn, sr, sv]

end

section
variable [Scale] {s t a b u : Hy ℝ}

def SpanTime (s t : Hy ℝ) : Prop := Lim (t - s - Param.t*L)

lemma huge_stride (ok : Scale.Ok) (su : Std YY u) (p : Ev (0 < u)) : Huge YY (u * L) := by
  intro x sx
  filter_upwards [p, ok.hugeL (x/u) (by ustd [sx, su])] with _ h k
  rw [mul_comm]; exact (div_lt_iff₀ h).mp k

namespace SpanTime
variable (h : SpanTime s t)
include h

lemma lim : Lim (t - s - Param.t*L) := h

lemma move (l : Brief s a) (r : Brief t b) : SpanTime a b := by
  refine Budget.Bound.trans (.of_ev_eq (.of_forall ?_)) ((h.lim.add r.lim).sub l.lim)
  intro; ring

lemma lower (ok : Scale.Ok) (su : Std YY u) (p : Ev (u < Param.t)) :
    Huge YY (t-s-u*L) := by
  obtain ⟨c, sc, e⟩ := lim_le h.lim.neg
  have st : Std YY Param.t := by upar
  have hu : Huge YY ((Param.t-u)*L) := huge_stride ok (by ustd [st, su]) (p.mono sub_pos.mpr)
  intro x sx
  filter_upwards [e, hu (x+c) (by ustd [sx, sc])] with _ e a
  linarith only [e, a]

lemma long (ok : Scale.Ok) : Long s t := by
  simpa only [zero_mul, sub_zero, Long] using h.lower ok (.const 0) (by upar)

lemma near (ok : Scale.Ok) : NearTime s t := by
  have p : Param.t ≲[ly] 1 := (show Std YY Param.t by upar).level_bound
  unfold NearTime
  have e : t - s - Param.t * L ≲[ly] 1 := h.lim
  ugrow [p, e, ok.hugeL.one_strict]

end SpanTime
end

/-! ## Full endpoints

We relate tickets with both actual peeler data and centered-jet data
to crossing certificates. We call such a package a page.
-/

/-- Phase-space sample of the center. -/
def glyph (a : Face) : Track := fun _ => (sp a.center, sp a.stamp.k)

structure Page where
  still : Still
  sash : Sash
  addr : Address
  deriving Inhabited

def Page.time (p : Page) : ℝ := p.sash.time
def Page.face (p : Page) : Face := p.sash.face

variable [Cal.Device] [Built] [Bench] [Stock] [Venue] [Stone] [Scope] [Scale]

/-- The limiting ticket shows the actual endpoint stamp and represents
a specific peeler. -/
structure Seal (e : End) (τ : Hy Trial) (n : Hy Node) (p : Hy Page) : Prop where
  ticket : Ticket τ n e p.still
  opened : Opened p.still
  shows : Shows e p.still p.time (glyph p.face)
  peels : Peels (reel τ n) e p.sash
  read : Peeler (reel τ n) e p.sash p.addr
  index : Ev (p.addr.i = p.still.idx)
  echo : Close .fine p.addr.x.2 p.still.shot.wing

variable {τ : Hy Trial} {n : Hy Node} {p q : Hy Page}
  {x y : Hy Still} {e : End} {f : Hy Track} {s t : Hy ℝ}

lemma Seal.show_iff (h : Seal e τ n p) :
    Shows e p.still t f ↔ Blur t f p.time (glyph p.face) :=
  ⟨fun a => View.blur a h.shows, fun a => a.symm.view h.shows⟩

variable [Cal.Program]

-- Hence label compatibility with no need of a fixed seam.

lemma Seal.val (h : Seal e τ n p) (b : Cabin τ) :
    p.sash.val - (reel τ n).unit * p.still.title e ≺[ly] 1 := by
  obtain ⟨ρ, -, pr, r⟩ := h.read.reads
  obtain ⟨_, _, _, chart⟩ := h.read.sharp
  have a := h.ticket.title b h.opened h.echo.fst
  refine fun z => (a.sub chart.phase_center) (z.trans (.of_ev_eq ?_))
  filter_upwards [r, h.index, h.read.center, pr] with _ r i c pr
  have k : (reel τ n).label e p.addr = _ := (r p.addr.x (by simpa using pr.le)).1
  change _ = _ + p.sash.face.phase ((reel τ n).event e p.addr) at k
  rw [Reel.label, i, c] at k
  rw [k]; ring

lemma Matched.cross (h : Matched τ n p.still q.still) (b : Cabin τ)
    (l : Seal .stable τ n p) (r : Seal .unstable τ n q) :
    Cross (reel τ n) p.sash q.sash := by
  have m : (reel τ n).unit *
      (q.still.title .unstable - p.still.title .stable - τ.N n.bank) ≺[ly] 1 := by
    unfold Matched at h
    ugrow [h, (b.raw l.ticket.mem).unit]
  refine ⟨l.peels, r.peels, fun z => (((r.val b).sub (l.val b)).add m)
    (z.trans (.of_ev_eq (.of_forall ?_)))⟩
  intro
  change _ - (reel τ n).unit * τ.N n.bank = _
  ring

variable [Cal.DeviceOK] [Sky]

omit [Cal.Program] in
lemma Ticket.dated (h : Ticket τ n e x) (a : Shows e x s f) : Brief (x.title e * cal.P) s := by
  refine Brief.trans ?_ (View.lim a)
  have z : Std YY ((-(sky.label e x.shot))*cal.P) := by ustd [stdP, Sky.std, h.std]
  simpa only [Brief, Still.title, add_mul, sub_add_eq_sub_sub_swap, sub_self, zero_sub, neg_mul]
    using z.level_bound

omit [Sky] in
lemma Matched.duration (h : Matched τ n x y) (b : Cabin τ) (m : Ev (n ∈ circuit.nodes))
    (l : Brief (x.title .stable * cal.P) s) (r : Brief (y.title .unstable * cal.P) t) :
    SpanTime s t := by
  refine SpanTime.move ?_ l r
  unfold Matched at h
  have p : Lim ((y.title .unstable - x.title .stable - τ.N n.bank)*cal.P) := by
    simpa only [one_mul] using h.bound.mul stdP.level_bound
  refine Budget.Bound.trans (.of_ev_eq (.of_forall ?_)) (p.add (b.raw m).duration)
  intro; change _ = _ + (τ.N n.bank * cal.P - _)
  ring

lemma Matched.span (h : Matched τ n p.still q.still) (b : Cabin τ)
    (l : Seal .stable τ n p) (r : Seal .unstable τ n q) :
    SpanTime p.time q.time :=
  h.duration b l.ticket.mem (l.ticket.dated l.shows) (r.ticket.dated r.shows)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo
