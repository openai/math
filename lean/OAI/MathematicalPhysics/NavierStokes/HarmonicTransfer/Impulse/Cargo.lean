module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Impulse.Dock.Manifest
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-! # Loading the baseline -/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Impulse
namespace Dock
open Analysis.AsymptoticField Set Filter Topology TrigonometricField FiberEquations
open EmissionCurve.Shoal (et ex ea)
open scoped FastPack

/-!
## Admission estimates

A disc of fields on the short tile gives good jets on the impulse tile,
provided the reality/periodicity hold, and (for layer fields) there is
membership in the chosen spine. In particular, time derivative bounds
are simply by estimation on the longer duration; the pace rate is available
after restriction.
-/

section

open ThroughLayer

variable [Scale] [Params] [FarApart]

abbrev slow := ‖physK‖

lemma slow_inv (t) : (rate t)⁻¹ ≤ slow⁻¹ :=
  (inv_le_inv₀ (rate_pos t) (by tfast)).mpr
    (le_trans (show slow ≤ width⁻¹ by tfast) (le_max_left ..))

section

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] {a b : Tile X}

/-- Looping in both coordinates; real. -/
structure Loops (lap : Bool → X) (f : TrigonometricField a) : Prop where
  real : star f = f
  turns : ∀ i, f.Periodic (lap i)

section
variable {lap : Bool → X} {f g : TrigonometricField a}

omit [Params] [FarApart] in
lemma Loops.mul (h : Loops lap f) (k : Loops lap g) : Loops lap (f * g) :=
  ⟨by rw [star_mul, h.real, k.real, mul_comm], fun i => (h.turns i).mul (k.turns i)⟩
end

variable (hd : a.dom ⊆ b.dom) (hc : a.cap ⊆ b.cap)

omit [Params] [FarApart] in
lemma Loops.sub {lap : Bool → X} {f : TrigonometricField b} (h : Loops lap f) :
    Loops lap (restrict hd hc f) :=
  ⟨congrArg (restrict hd hc) h.real, fun i => (h.turns i).pull _ (fun _ _ _ => rfl)⟩

omit [Params] [FarApart] in
lemma restrict_jet (f : TrigonometricField b) {x} (hx : x ∈ a.dom) :
    JetBound b.cap (restrict hd hc f) x ‖f‖ :=
  (f.jet (hd hx)).congr (eventually_of_mem (a.isOpen.mem_nhds hx)
    (fun _ => restrict_apply hd hc f))

variable {c : Cloth a}
  (time : ∀ s : 𝓡, ‖s‖ ≤ slow⁻¹ → s • c.time.dir ∈ b.cap)
  (space : ∀ i, ∀ s : 𝓡, ‖s‖ ≤ ‖K‖⁻¹ → s • c.dir i ∈ b.cap)
include time

lemma admit_time {W : Weave c} {f : TrigonometricField b}
    (mem : restrict hd hc f ∈ W.alg) (loop : Loops c.lap f) :
    W.Fits (restrict hd hc f) :=
  ⟨mem, (loop.sub hd hc).turns, (loop.sub hd hc).real,
    rate_of_jet (fun _ _ => rate_pos _) (fun _ => restrict_jet hd hc f)
      (fun _ _ _ hs => time _ (hs.trans (slow_inv _)))⟩

include space

lemma admit_all {f : TrigonometricField b} (loop : Loops c.lap f) :
    c.major.Fits (restrict hd hc f) :=
  admit_time hd hc time (fun i =>
    rate_of_jet (fun _ _ => norm_K_pos) (fun _ => restrict_jet hd hc f)
      (fun _ _ => space i)) loop

lemma admit_disc (w : Watch ⟨TrigonometricField a⟩ (TrigonometricField.pd (b := a) c.time.dir))
    (hw : w.m = c.major.mood)
    {f : 𝓡 → TrigonometricField b} {M : ℝ} (disc : Disc f)
    (h : ∀ z : 𝓡, ‖z‖ < 1 → Loops c.lap (f z) ∧ ‖f z‖ ≤ M) :
    Jet w (fun p => restrict hd hc (f p.1)) M (slow * M) := by
  have d := disc.map ((restrict hd hc).restrictScalars 𝓡)
  have e z hz := (admit_all hd hc time space (h z hz).1).pair
  constructor
  · rw [hw]
    exact ⟨fun _ => d, fun hz => (e _ hz).mem,
      fun hz _ => (norm_restrict_le ..).trans (h _ hz).2⟩
  · rw [hw]
    refine ⟨fun _ => d.map ((TrigonometricField.pd (b := a) _).restrictScalars 𝓡),
      fun hz => ((e _ hz).pd _).mem,
      fun hz _ => ?_⟩
    rw [pd_restrict]
    exact (norm_restrict_le ..).trans ((cap_rate (by tfast) time _).trans
      (mul_le_mul_of_nonneg_left (h _ hz).2 (by tfast)))

end

section

omit [Params] [FarApart]

lemma slow_time (s : 𝓡) (hs : ‖s‖ ≤ slow⁻¹) : s • et ∈ lobby.cap := by
  rw [show s • et = ((s, 0), 0) by simp [et]]
  exact ⟨⟨⟨hs⟩, Segment.flimsyAxis.zero_mem_cap⟩, Segment.flimsyAxis.zero_mem_cap⟩

lemma time_cap (s : 𝓡) (hs : ‖s‖ ≤ slow⁻¹) : s • ((et, 0), 0) ∈ lobby.qSlab.cap := by
  rw [Prod.smul_mk, Prod.smul_mk, smul_zero]
  exact ⟨⟨slow_time s hs, yBand.tile.zero_mem_cap⟩, lobby.qBand.tile.zero_mem_cap⟩

lemma horizontal_cap (i) (s : 𝓡) (hs : ‖s‖ ≤ ‖K‖⁻¹) : s • lane i ∈ hall.cap := by
  exact lane_dir stop.tile.zero_mem_cap i hs

lemma lobby_dt (f) : ‖stop.page.dtL f‖ ≤ slow * ‖f‖ :=
  Spine.strip_le (by tfast) (cap_rate (by tfast) time_cap) _

end

lemma receiveL_dt (f) : page.dtL (receiveL f) = receiveL (stop.page.dtL f) := by
  funext b i
  rw [fld_dtL, receiveL_eq, receiveL_eq, fld_dtL]
  exact pd_restrict ..

lemma time_bound (f) : ‖page.dtL (receiveL f)‖ ≤ slow * ‖f‖ := by
  rw [receiveL_dt]
  exact (receiveL_le _).trans (lobby_dt f)

variable [EmissionCurve]

lemma admit_rim {f : 𝓡 → TrigonometricField hall} {M : ℝ} (disc : Disc f)
    (h : ∀ z : 𝓡, ‖z‖ < 1 → Loops lap (f z) ∧ ‖f z‖ ≤ M) :
    Jet walk (fun p => receiveH (f p.1)) M (slow * M) :=
  admit_disc (c := loom) hall_dom hall_cap (fun _ hs => stop.flimsy_le (slow_time _ hs))
    horizontal_cap walk rfl disc h

lemma admit_air {f : 𝓡 → TrigonometricField hall.sky} {M : ℝ} (disc : Disc f)
    (h : ∀ z : 𝓡, ‖z‖ < 1 → Loops highLoom.lap (f z) ∧ ‖f z‖ ≤ M) :
    Jet float (fun p => receiveC (f p.1)) M (slow * M) := by
  have k (v : Node) (s : 𝓡) (hv : s • v ∈ hall.cap) : s • (v, 0) ∈ hall.sky.cap := by
    rw [Prod.smul_mk, smul_zero]
    exact ⟨hv, Column.heightTile.zero_mem_cap⟩
  exact admit_disc (b := hall.sky) (c := highLoom)
    (Set.prod_mono hall_dom Subset.rfl) (Set.prod_mono hall_cap Subset.rfl)
    (fun _ hs => k _ _ (stop.flimsy_le (slow_time _ hs)))
    (fun i s hs => k _ _ (horizontal_cap i s hs)) float rfl disc h

abbrev Trim (f : lobby.FVol) := ∀ b i, Loops loom.q.lap (f b i)

variable (S : Spine loom)

lemma admit_layer {f} (l : Trim f) (m : S.Member (receiveL f)) :
    S.Fits (receiveL f) := by
  intro b i
  rw [receiveL_eq]
  have k := m b i
  rw [receiveL_eq] at k
  exact admit_time (c := loom.q) below below_cap time_cap k (l b i)

variable [PagesTheory]

lemma board {f : 𝓡 → lobby.FVol} {M : ℝ} (disc : Disc f)
    (h : ∀ z : 𝓡, ‖z‖ < 1 → Trim (f z) ∧ S.Member (receiveL (f z)) ∧ ‖f z‖ ≤ M) :
    Jet (swim S) (fun p => receiveL (f p.1)) M (slow * M) := by
  have g : Good S.mood (fun p => receiveL (f p.1)) M :=
    ⟨fun _ => disc.map (receiveL.restrictScalars 𝓡),
      fun hz => (admit_layer S (h _ hz).1 (h _ hz).2.1).pair.mem,
      fun hz _ => (receiveL_le _).trans (h _ hz).2.2⟩
  have d : Works S.mood S.mood page.dtL ceiling :=
    S.derivative (by tfast) _ (cap_rate (by tfast) (fun _ hs => slab_cap _ (ground_cap _ hs)))
  exact ⟨g, (d.map g).cost (fun _ hp => (time_bound _).trans
    (mul_le_mul_of_nonneg_left (h _ hp).2.2 (by tfast)))⟩

end

/-! ## Outer baseline inputs: rim and wind -/

section

open ChamberSolution ThroughLayer
open scoped FastScroll FastEnds

variable [Scale]

lemma _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Impulse.Jet.congr
    {A : Space} {t : A →L[𝓒] A} {w : Watch A t}
    {f g : Probe → A} {c d} (h : Jet w f c d)
    (e : ∀ p, Live p → g p = f p) : Jet w g c d :=
  ⟨h.val.congr (fun _ hz b => e (_, b) hz),
    h.dt.congr (fun _ hz b => congrArg t (e (_, b) hz))⟩

variable [Params] [FarApart] [EmissionCurve]

private lemma trace_rim {f : lobby.FVol} (hf : Trim f) {g : TrigonometricField hall}
    (b i) {q} (hq : q ∈ qBand.dom)
    (e : ∀ x ∈ hall.dom, f b i ((x, 0), q) = g x) :
    Loops lap g where
  real := TrigonometricField.ext fun x hx => by
    rw [star_apply, ← e x hx, ← star_apply, (hf b i).real]
  turns n := by
    intro x hx hx'
    rw [← e _ hx, ← e _ hx']
    have mem y (hy : y ∈ hall.dom) : ((y, 0), q) ∈ lobby.qSlab.dom :=
      ⟨⟨hy, yBand.lo_mem⟩, hq⟩
    have sum : ((x, 0), q) + loom.q.lap n = ((x + lap n, 0), q) := by
      change ((x, 0), q) + ((lap n, 0), 0) = _
      simp
    rw [← sum]
    exact (hf b i).turns n (mem _ hx) (by rw [sum]; exact mem _ hx')

private lemma chord_loops {f : ∀ s : Segment, TrigonometricField s.skin.sky} (h : Chord (ea, 0) f) :
    Loops highLoom.lap (f stop) where
  real := h.real stop
  turns
    | false => by
        have e : EmissionCurve.per • Frame.ez = highLoom.lap false := by
          change EmissionCurve.per • (ex, 0) = (EmissionCurve.per • ex, 0)
          simp
        rw [← e]
        exact h.periodic stop
    | true => by
        have e : (2 * cpi) • (ea, 0) = highLoom.lap true := by
          change (2 * cpi) • (ea, 0) = ((0, 2 * cpi), 0)
          simp [ea]
        rw [← e]
        exact fun _ hx hx' => (h.trig stop).periodic hx hx' (by simpa using wave_periodic 0)

variable [Skyline] [Layout] [Capacity] [Short] [ShortOK]

lemma book_loops {r : Request} (hr : r.OK) (j) :
    Trim ((inbox r).story.cell j) := by
  intro b i
  have g := (hr.good stop).sound.poised.cell j b i
  refine ⟨g.real, fun | false => ?_ | true => g.angular⟩
  rw [← zlap]
  exact g.periodic

lemma rim_loops {r : Request} (hr : r.OK) (s) : Loops lap (Short.rim stop r s) := by
  have g := hr.good stop
  have h := book_loops hr .h
  have trace x (hx : x ∈ hall.dom) :
      ((inbox r).story.rim s).h x = Short.rim stop r s x :=
    (congrArg (fun f : TrigonometricField lobby => f x) (g.height_eq s).symm).trans
      (restrict_apply _ _ _ hx)
  cases s
  · refine trace_rim h .inner .lf Strip.lf.start_mem (fun x hx => ?_)
    have k := (g.sound.laws.mech.height x hx).inner
    rw [fld_lev] at k
    exact k.trans (trace x hx)
  · refine trace_rim h .outer .rf Strip.rf.stop_mem (fun x hx => ?_)
    have k := (g.sound.laws.mech.height x hx).outer
    rw [fld_lev] at k
    exact k.trans (trace x hx)

lemma air_loops {r : Request} (hr : r.OK) (s) (j : Air.Key) :
    Loops highLoom.lap (j.get (Short.air stop r s)) := by
  have h := hr.atmosphere.chord s
  cases j
  · exact chord_loops h.φ
  · exact chord_loops h.r
  · exact chord_loops h.z
  · exact chord_loops h.ang

namespace Requests

variable {r} (h : Requests r)
include h

lemma rim (s) : Jet walk (fun p => (depot (r p.1)).raw.height s) thin low := by
  have g := admit_rim ((ShortOK.rim stop h.1 h.2).apply s) (fun z hz =>
    ⟨rim_loops (h.2 z hz) s, ((h.2 z hz).good stop).narrow s⟩)
  cases s
  · exact (g.mono le_rfl (by tfast)).congr (fun p hp => depot.rim (h.2 p.1 hp) .inner)
  · exact (g.mono le_rfl (by tfast)).congr (fun p hp => depot.rim (h.2 p.1 hp) .outer)

private def ceiling : Air.Key → ℝ
  | .pot => scalePowerNorm 1
  | _ => scalePowerNorm 0.001

private lemma air (s) (j : Air.Key) : Jet float
    (fun p => j.get ((depot (r p.1)).air s)) (ceiling j) (slow * ceiling j) := by
  have d := j.disc ((ShortOK.air stop h.1 h.2).apply s)
  simp only [depot, j.via]
  refine admit_air d (fun z hz => ⟨air_loops (h.2 z hz) s j, ?_⟩)
  have g := (h.2 z hz).good stop
  have v := g.wind s
  rw [Prod.norm_def, Prod.norm_def, max_le_iff, max_le_iff] at v
  cases j
  · exact (norm_fst_le _).trans (g.breeze s)
  · exact v.1
  · exact v.2.1
  · exact v.2.2

lemma sky (s) : Good float.m (fun p => ((depot (r p.1)).air s).φ) purse :=
  (h.air s .pot).val.mono (by unfold ceiling; tfast)

lemma wind (s) : TriJet float (fun p => ((depot (r p.1)).air s).v) pocket windCap :=
  TriJet.mono (c := scalePowerNorm 0.001) (d := slow * scalePowerNorm 0.001)
    ⟨h.air s .r, h.air s .z, h.air s .a⟩ (by tfast) (by tfast)

end Requests

end

/-!
## Primary layer fields

The specific weighted fields for which we need layer estimates are
listed in `Item`. Now suffice their size on the short scroll (all
times), together with micro membership on the impulse domain (also
for the coefficient). See `Loaded.stock`.

Reality, periodicity, discs are immediate. The smallness-gaining mass
bounds through the stack use positivity.
-/

section

open ChamberSolution ThroughLayer
open scoped FastScroll FastEnds

inductive Item | x | a | drift | m | wx | wa | wq | k

variable [Scale] [EmissionCurve]

abbrev radius : lobby.FVol := liftF (EmissionCurve.surface lobby).R
abbrev recip : lobby.FVol := liftF (EmissionCurve.ri lobby)

def Item.take : Item → stop.Tale → lobby.FVol
  | .x, s => s.film.u
  | .a, s => radius * s.film.v
  | .drift, s => s.film.w
  | .m, s => recip * s.film.m
  | .wx, s => s.thread.wx
  | .wa, s => s.thread.wa
  | .wq, s => s.thread.wq
  | .k, s => radius * s.thread.k

lemma Item.by_cell (j : Item) (P : (stop.Tale → lobby.FVol) → Prop)
    (h : ∀ i, P (fun s => s.cell i))
    (R : ∀ f, P f → P (fun s => radius * f s))
    (I : ∀ f, P f → P (fun s => recip * f s)) : P j.take := by
  cases j
  · exact h .u
  · exact R _ (h .v)
  · exact h .w
  · exact I _ (h .m)
  · exact h .wx
  · exact h .wa
  · exact h .wq
  · exact R _ (h .k)

omit [EmissionCurve] in
lemma product {a : Tile Face} [CellCap a] (f g : a.FVol) (b i x) :
    (f * g) b i x = f b i x * g b i x := rfl

variable [Params] [FarApart]
omit [EmissionCurve] in
lemma receiveL_mul (f g) : receiveL (f * g) = receiveL f * receiveL g := by
  funext b i
  exact TrigonometricField.ext fun x hx => by
    rw [product, receiveL_apply _ _ _ hx, receiveL_apply _ _ _ hx, receiveL_apply _ _ _ hx, product]

lemma trim_mul {f g} (h : Trim f) (k : Trim g) : Trim (f * g) :=
  fun b i => (h b i).mul (k b i)

section
variable [EmissionCurve.Props]

omit [FarApart] [EmissionCurve.Props] in
lemma high_stamp {a : Tile Face} [CellCap a] {f A}
    {F : TrigonometricField a} (h : EmissionCurve.Stamp F f A) (b i) :
    EmissionCurve.Stamp (liftF F b i) f A :=
  ⟨h.symbol, fun hx => by
    rw [liftF_apply, fst_apply _ hx, fst_apply _ hx.1]
    exact h.apply hx.1.1⟩

omit [EmissionCurve.Props] in
lemma high_trim {f A} {F : TrigonometricField lobby}
    (h : EmissionCurve.Stamp F f A) : Trim (liftF F) := by
  intro b i
  have k := high_stamp h b i
  refine ⟨k.star, fun | false => ?_ | true => ?_⟩
  · rw [← zlap]
    exact k.periodic
  · intro x hx hx'
    rw [k.apply hx', k.apply hx, map_add, show Frame.z (loom.q.lap true) = 0 by rfl, add_zero]

lemma radius_val (b i) {s : Site} (hs : s ∈ lobby.qSlab.dom) :
    radius b i s = ↑(EmissionCurve.r s.x) :=
  (high_stamp (EmissionCurve.stamp_R _) b i).apply hs
lemma recip_val (b i) {s : Site} (hs : s ∈ lobby.qSlab.dom) :
    recip b i s = ↑((EmissionCurve.r s.x)⁻¹) :=
  (high_stamp (EmissionCurve.stamp_ri _) b i).apply hs

omit [EmissionCurve.Props] in
lemma high_receive {f A} {F : TrigonometricField lobby} (h : EmissionCurve.Stamp F f A)
    {G : TrigonometricField tile} (k : EmissionCurve.Stamp G f A) :
    receiveL (liftF F) = liftF G := by
  funext b i
  exact TrigonometricField.ext fun x hx => by
    rw [receiveL_apply _ _ _ hx, (high_stamp h b i).apply (below hx), (high_stamp k b i).apply hx]

lemma radius_received : receiveL radius = platform.layer.w.R :=
  high_receive (EmissionCurve.stamp_R _) (EmissionCurve.stamp_R _)

lemma recip_received : receiveL recip = platform.layer.ri :=
  high_receive (EmissionCurve.stamp_ri _) (EmissionCurve.stamp_ri _)
end

variable [Capacity] [Short]

abbrev old := Short.book stop
abbrev cord (r : Request) := (inbox r).coeff

/-- Suffices for the baseline stock; just the primary bounds and membership. -/
structure Loaded (S : Spine loom) : Prop where
  size {r : Request} : r.OK → ∀ j : Item, ‖j.take (old r)‖ ≤ opening
  weave {r : Request} : r.OK → ∀ j : Item, S.Member (receiveL (j.take (old r)))
  wire {r : Request} : r.OK → S.Member (receiveL (cord r))

variable [Skyline] [Layout] [ShortOK] {r : Request}

lemma cord_trim (hr : r.OK) : Trim (cord r) := by
  intro b i
  change Loops _ (stop.weight _ b i)
  exact ⟨TrigonometricField.ext fun s hs => by
    rw [star_apply, stop.weight_apply _ _ _ hs, ← star_apply, (hr.good stop).valid.real],
    fun n s hs hs' => by
      rw [stop.weight_apply _ _ _ hs', stop.weight_apply _ _ _ hs,
        Prod.snd_add, show (loom.q.lap n).2 = 0 by rfl, add_zero]⟩

omit [FarApart] in
lemma cord_size (hr : r.OK) : ‖cord r‖ ≤ scalePowerNorm (-1) := by
  refine FiberEquations.norm_le_of_strip (fun b i => TrigonometricField.norm_le (fun x hx => ?_))
  change ‖stop.weight _ b i x‖ ≤ _
  rw [stop.weight_apply _ _ _ hx]
  exact (norm_apply_le ..).trans ((hr.good stop).valid.small b i)

lemma item_trim [EmissionCurve.Props] (hr : r.OK) (j : Item) : Trim (j.take (old r)) :=
  j.by_cell (fun f => Trim (f (old r))) (book_loops hr)
    (fun _ => trim_mul (high_trim (EmissionCurve.stamp_R _)))
      (fun _ => trim_mul (high_trim (EmissionCurve.stamp_ri _)))

namespace Requests
omit [FarApart]

variable {u} (h : Requests u)
include h

lemma cord_disc : Disc (fun z => cord (u z)) :=
  Disc.pi fun b => Disc.pi fun i =>
    (((ShortOK.wire h.1 h.2).apply b).apply i).cmap stop.weigh

lemma item_disc (j : Item) : Disc (fun z => j.take (old (u z))) :=
  j.by_cell (fun f => Disc (fun z => f (old (u z))))
    (Story.disc_iff.mp (ShortOK.story stop h.1 h.2)).1
    (fun _ => (Disc.const radius).mul) (fun _ => (Disc.const recip).mul)
end Requests

variable [EmissionCurve.Props]

section
omit [Skyline] [Layout] [ShortOK]
lemma old_a (r) : (depot r).a = receiveL (Item.a.take (old r)) := by
  rw [Item.take, receiveL_mul, radius_received]
  rfl
lemma old_k (r) : (depot r).raw.k = receiveL (Item.k.take (old r)) := by
  rw [Item.take, receiveL_mul, radius_received]
  rfl
lemma old_m (r) : (depot r).raw.m = receiveL (Item.m.take (old r)) := by
  rw [Item.take, receiveL_mul, recip_received]
  rfl
end

lemma sunny [Impulse.Before] (hr : r.OK) : Stack.Sunny (depot r).raw.m := by
  rw [old_m]
  constructor
  · intro b i
    rw [receiveL_eq]
    exact ((item_trim hr .m b i).sub below below_cap).real
  · intro b i s hs
    have hs' := below hs
    rw [receiveL_apply _ _ _ hs, Item.take, product, recip_val _ _ hs', cre_mul]
    rw [cre_ofReal, cim_ofReal, zero_mul, sub_zero]
    exact mul_nonneg (inv_pos.mpr (EmissionCurve.r_pos (Site.x s))).le
      (show 0 ≤ cre ((old r).film.m b i s) from (Before.positive hr b i hs').le)

namespace Loaded

variable [PagesTheory] {S : Spine loom} (h : Loaded S)
include h

lemma board_item {r} (hr : Requests r) (j : Item) :
    Jet (swim S) (fun p => receiveL (j.take (old (r p.1)))) opening low :=
  (board S (hr.item_disc j) (fun z hz =>
    let g := hr.2 z hz
    ⟨item_trim g j, h.weave g j, h.size g j⟩)).mono le_rfl (by tfast)

omit [EmissionCurve.Props] in
lemma board_cord {r} (hr : Requests r) :
    Good S.mood (fun p => (depot (r p.1)).coeff) (scalePowerNorm (-1)) :=
  (board S hr.cord_disc (fun z hz =>
    let g := hr.2 z hz
    ⟨cord_trim g, h.wire g, cord_size g⟩)).val

variable [Impulse.Before]

lemma narrow_m (hr : r.OK) : Thin platform (depot r).raw.m := by
  have v := depot.valid hr
  have s := sunny hr
  have n : ‖(depot r).raw.m‖ ≤ opening := by
    rw [old_m]
    exact (receiveL_le _).trans (h.size hr .m)
  have e : Stack.error * ‖(depot r).raw.m‖ ≤ thin :=
    (mul_le_mul_of_nonneg_left n Stack.error_nonneg).trans
      (show ‖eta‖ / Real.exp (-1e26) * opening ≤ thin by tfast)
  have both f := s.thin f (v.mount (ferry S) Spine.lift_le) e
  exact ⟨fun f => (both f).1, fun f => (both f).2⟩

theorem stock : Stock S := by
  intro r g
  exact {
    valid := fun p hp => depot.valid (g.2 p.1 hp)
    narrow := fun p hp => h.narrow_m (g.2 p.1 hp)
    dt := fun p hp => (time_bound (old (r p.1)).film.h).trans
      ((mul_le_mul_of_nonneg_left (((g.2 p.1 hp).good stop).height) (by tfast)).trans (by tfast))
    dtt := by
      intro p hp
      change ‖page.dtL (page.dtL (receiveL (old (r p.1)).film.h))‖ ≤ _
      rw [receiveL_dt]
      have s : 0 ≤ slow := by tfast
      exact (time_bound _).trans ((mul_le_mul_of_nonneg_left ((lobby_dt _).trans
        (mul_le_mul_of_nonneg_left (((g.2 p.1 hp).good stop).height) s)) s).trans (by tfast))
    rim := g.rim
    x := h.board_item g .x
    a := (h.board_item g .a).congr (fun _ _ => old_a _)
    m := (h.board_item g .m).congr (fun _ _ => old_m _)
    drift := h.board_item g .drift
    wx := h.board_item g .wx
    wa := h.board_item g .wa
    wq := h.board_item g .wq
    k := (h.board_item g .k).congr (fun _ _ => old_k _)
    weight := h.board_cord g
    sky := g.sky
    wind := g.wind }

end Loaded

end

end Dock
end HarmonicTransfer.Impulse

end

end OAI.MathematicalPhysics.NavierStokes
