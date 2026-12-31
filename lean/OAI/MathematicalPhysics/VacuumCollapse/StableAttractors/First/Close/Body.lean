module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Chart
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Logic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Macro
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Local
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CycleTrialAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobIntTorusEmb
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Transport
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.AnchorAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Scales

/-!
# Compact state balls, continuous inputs

Trial-wise macro facts in `Desk`. Joint compactness (including cube
parameter) follows by closed conditions on a high norm ball. Everything
here precedes noise selection. We also include the openness facts for
selection.

Road map:

* `Desk` lets us make the fixed-trial arguments (`desk` to get these
  facilities eventually). Continuity results for the state feed,
  `L`, etc., in the language of `Chart`, `Band`.
* `SmallCompact` API. Compactness of state balls (`Desk.joint`
  and corollaries) and of the inlet graph.
* Relative openness of passing strict versions of `FBall`, `Clears`.
* Continuity results: `B_cont`, `cap_chart`, `defect_chart`. Needed for
  testing statistical fields (before selection and after).
* Asymptotic statements on the state domain.

See interface to the selection problem in `Close.Access`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close

set_option autoImplicit false

open scoped Accelerate FastAdditive FastGear
attribute [local instance 950] FiniteDimensional.rclike_to_real -- faster synthesis

public section
noncomputable section

open scoped Dominance StableAttractors.Price

attribute [local instance] Run.curr

open scoped Topology
open Filter Set

/-- Get continuity on A by exhibiting a set with the prescribed graph over A,
and taking projections. Used with a compact set or a closed subset
of a product with a compactum. -/
theorem cont_via_graph {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    {A : Set Y} {z : Y → Z} (G : Set (Y × Z))
    (proj : ∀ S, IsClosed S → IsClosed (Prod.fst '' (G ∩ Prod.snd ⁻¹' S)))
    (hz : ∀ x ∈ A, ∀ t, t = z x ↔ (x, t) ∈ G) :
    ContinuousOn z A := by
  refine continuousOn_iff_isClosed.mpr fun S hS => ⟨_, proj S hS, ?_⟩
  ext x
  constructor
  · rintro ⟨hs, hx⟩
    exact ⟨⟨(x, z x), ⟨(hz x hx _).mp rfl, hs⟩, rfl⟩, hx⟩
  · rintro ⟨⟨⟨y, t⟩, ⟨h, hs⟩, rfl⟩, hy⟩
    obtain rfl := (hz y hy t).mpr h
    exact ⟨hs, hy⟩

theorem H.fixed_bd [Run] {Y : Type} [Gear Y] {t : ℝ} {f : ℋ Y} {r : ℋ ℝ}
    (h : H t f r) :
    Ev (Gear.Bd per t f (freq*|r|)) := by
  have m : Ev (Gear.norm per t f ≤ freq*|r|) := by
    dominance only [N_facts, h.norm]
  exact h.has.and m

theorem box_of_H [Run] {Y T : Type} [Gear Y] [Nonempty T] {t : ℝ}
    {f : ℋ (T → Y)} {r : ℋ ℝ} {A : ℋ (Set T)}
    (h : ∀ x : ℋ T, Ev (x ∈ A) → H t (f x) r) :
    Ev (Box t f A) := by
  have m : Ev (∀ x ∈ A, Gear.Bd per t (f x) (freq * |r|)) :=
    Ev.forall_imp.mpr fun x hx => (h x hx).fixed_bd
  exact m.mono fun m => ⟨_, m⟩

variable {T : Type} [TopologicalSpace T] {A : Set T}

section
variable [Trial] {v : T → Met}

theorem Band.dy (h : Band 10 v A) (i : ℕ) (t : ℝ) :
    Band t (fun x => DSS.dy i (v x)) A := by
  obtain ⟨C, _, _, _, l⟩ := DSS.uniform_pass (Mat 4) Reg.ready 10 t
  refine h.via _ ⟨C*DSS.level i ^ (t-10), ?_⟩
    (fun _ _ hy hz => (DSS.dy_temp i).op_sub Reg.ready hy.2 hz.2)
  intro y r b
  exact Gear.field_bd.mpr ⟨DSS.op_zero .., (l _).bd b.1.2 (dss b)⟩

open MeasureTheory in
private theorem Band.mass (h : Band 10 v A) (i : ℕ) (k : ℤ) (t : ℝ) :
    ContinuousOn (fun x => norm2 (Torus.μ 3) (slice (v x) i k t)) A := by
  intro x hx
  apply tendsto_iff_dist_tendsto_zero.mpr
  have q := h.dy i 10
  have l := ((q.gear x hx).const_mul (Torus.embedCost 4 0 10)).norm
  rw [mul_zero, norm_zero] at l
  apply squeeze_zero' (.of_forall fun _ => dist_nonneg) _ l
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [Real.dist_eq]
  refine (abs_norm2_sub_le (Reg.slice_mem (h.has y hy) ..)
    (Reg.slice_mem (h.has x hx) ..)).trans ?_
  have a := ((dss ((q.has y hy).sub (q.has x hx)).bd).ub per_pos k).eval priced
  rw [DSS.window_χ.loc_sub] at a
  refine (norm2_mono_real (memLp_const _) (fun z => a (X.cons t z))).trans ?_
  simp [norm2_const]

end

/-! ## Trial-wise setup -/

open Solve (levels music)

variable [Cut] {η j : ℝ}

/-- A work space with some macro solution properties in a single trial. -/
structure Desk [Trial] : Prop where
  seat : ∀ u ∈ cube, Seat u
  metric : Stable bg cube
  data : Band (m+50) wheel cube
  tall : m+50 ≤ ↑(depth/100 : ℕ)
  play : Solve.Performance (depth/100) per bank wheel refAt cube levels music

  dock : ∀ u ∈ cube, Red.Dock 1 per (anchor u) bank
  room : ∀ u ∈ cube, Red.Room 30 per (bg u) bank
  highB : ∀ u ∈ cube, ∀ y r, Gear.Bd per (m+3) y r →
    Gear.Bd per (m+4) ((anchor u).B y) (freq*|r|)
  highG : ∀ u ∈ cube, ∀ y r, Gear.Bd per (m+4) y r →
    Gear.Bd per (m+3) (Red.dG (wheel u) y) (freq*|r|)

omit [Cut] in
theorem compact_cube : IsCompact cube := by
  rw [show cube = Metric.closedBall 0 1 from Set.ext fun _ => mem_closedBall_zero_iff.symm]
  exact isCompact_closedBall ..

section
variable [Trial]

theorem broad_f : Chart (m-1) (fun x => x.2.1) Broad :=
  ⟨continuousOn_snd.fst, _, fun _ hx => (hx.2.f.hi.lower roomy)⟩

theorem broad_h : Chart m (fun x => x.2.2) Broad :=
  ⟨continuousOn_snd.snd, _, fun _ hx => (hx.2.h.metric.hi.lower roomy)⟩

theorem broad_map : MapsTo Prod.fst Broad cube := fun _ hx => hx.1

theorem feed_sum_band (t : ℝ) :
    Band t (fun x => (feed x.1 x.2).sum) Broad :=
  Band.sum fun i _ => (broad_h.band roomy roomy).dy i t

namespace Desk

private theorem signal : Band 30 (fun x => x.2.1) Broad :=
  broad_f.band roomy roomy

theorem music_band (D : Desk) :
    Band 30 (fun x => ((music x.1).M x.2.1).g) Broad := by
  refine signal.varying (fun x => (LinearMap.fst ..).comp (music x.1).M)
    (P := Met.Symm) (fun _ hx => hx.2.f_sym) (fun _ _ => Met.Symm.sub) (C := bank) ?_ ?_
  · intro x hx y r e b
    exact (((D.play.plays _ hx.1).metric y _ levels_30 ⟨e, b.has⟩ ⟨e, b.has⟩).lower roomy).mono
      (mul_le_mul_of_nonneg_left b.le bank_pos.le)
  · intro y e b x hx
    exact (D.play.cont y ⟨e, b⟩ x.1 hx.1).comp
      ((continuousOn_fst x hx).tendsto_nhdsWithin broad_map)

theorem cmd_band (D : Desk) :
    Band (m+50) (fun x => cmd x.1 x.2) Broad := by
  refine Band.lower (signal.varying (fun x => (LinearMap.snd ..).comp (music x.1).M)
    (P := Met.Symm) (fun _ hx => hx.2.f_sym) (fun _ _ => Met.Symm.sub)
    (C := bank) ?_ ?_) D.tall
  · intro x hx y r e b
    exact ((D.play.plays _ hx.1).cmd y ⟨e, b.has⟩).mono
      (mul_le_mul_of_nonneg_left (b.lower roomy).le bank_pos.le)
  · intro y e b x hx
    exact (D.play.cont_cmd y ⟨e, b⟩ x.1 hx.1).comp
      ((continuousOn_fst x hx).tendsto_nhdsWithin broad_map)

theorem feed_cont (D : Desk) : ContinuousOn (fun x => feed x.1 x.2) Broad := by
  refine (continuousOn_pi.mpr fun i => ?_).prodMk
    (D.cmd_band.fst.chart_gas roomy).cont
  exact ((broad_h.band roomy roomy).dy i 10).cont roomy

theorem cell_band (D : Desk) :
    Band (m+50) (fun x => (feed x.1 x.2).cell) Broad :=
  (feed_sum_band _).prod (D.cmd_band.fst.prod (.prod .zero .zero))

theorem L_band (D : Desk) {u : T → X 4} {v : T → Met}
    (hu : ContinuousOn u A) (mu : MapsTo u A cube)
    {s : ℝ} (hs : 5 ≤ s) (hs' : s ≤ m+48) (hv : Band (s+2) v A) :
    Band s (fun x => L (u x) (v x)) A :=
  (D.metric.comp mu).band_L hs
    ((D.data.fst.comp hu mu).lower (by price only [hs'])) hv

end Desk
end

/-! ## Some compact sets -/

open TopologicalSpace

section
omit [Cut]

variable {W : Type} [TopologicalSpace W] {B : Set W}

structure SmallCompact (A : Set T) : Prop where
  compact : IsCompact A
  metrizable : MetrizableSpace A

/-- Get countably many continuous functions separating points. -/
private theorem met_push [SecondCountableTopology T] [CompactSpace W] [T2Space W]
    {f : T → W} (hf : Continuous f) (hs : Function.Surjective f) :
    MetrizableSpace W := by
  let U (i : C(W, ℝ)) := {x : T × T | i (f x.1) ≠ i (f x.2)}
  obtain ⟨S, hc, he⟩ := isOpen_iUnion_countable U fun i =>
    isOpen_ne_fun (i.continuous.comp (hf.comp continuous_fst))
      (i.continuous.comp (hf.comp continuous_snd))
  have k : Continuous (fun x => fun i : S => i.val x) :=
    continuous_pi fun i => i.val.continuous
  have := hc.to_subtype
  apply (k.isClosedEmbedding ?_).isEmbedding.metrizableSpace
  intro x y eq
  obtain ⟨a, rfl⟩ := hs x
  obtain ⟨b, rfl⟩ := hs y
  by_contra n
  obtain ⟨i, h₁, h₂, -⟩ := exists_continuous_zero_one_of_isClosed
    isClosed_singleton isClosed_singleton (disjoint_singleton.mpr n)
  have h : (a, b) ∈ ⋃ i ∈ S, U i := by
    rw [he]
    refine mem_iUnion.mpr ⟨i, ?_⟩
    change i (f a) ≠ i (f b)
    rw [h₁ rfl, h₂ rfl]
    exact zero_ne_one
  obtain ⟨j, hj, m⟩ := mem_iUnion₂.mp h
  exact m (congrFun eq ⟨j, hj⟩)

namespace SmallCompact

theorem firstCountable (h : SmallCompact A) : FirstCountableTopology A :=
  have := h.metrizable
  inferInstance

theorem prod (h : SmallCompact A) (k : SmallCompact B) :
    SmallCompact (A ×ˢ B) := by
  have := h.metrizable
  have := k.metrizable
  exact ⟨h.compact.prod k.compact, (Homeomorph.Set.prod A B).isEmbedding.metrizableSpace⟩

theorem cube_set : SmallCompact cube :=
  ⟨compact_cube, inferInstance⟩

theorem bd [Trial] {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {s : ℝ} (hs : 2 < s) (r : ℝ) :
    SmallCompact {f : X 4 → E | Gear.Bd per s f r} :=
  ⟨Gear.isCompact_bd per_pos (by price only [hs]) _, metrizable_bd (by price only [hs]) _⟩

theorem image [T2Space W] (h : SmallCompact A)
    {f : T → W} (hf : ContinuousOn f A) :
    SmallCompact (f '' A) := by
  have := h.metrizable
  have := isCompact_iff_compactSpace.mp h.compact
  have k := h.compact.image_of_continuousOn hf
  have := isCompact_iff_compactSpace.mp k
  have p : Continuous (fun x : A => (⟨f x, mem_image_of_mem _ x.property⟩ : f '' A)) :=
    hf.domRestrict.subtype_mk _
  refine ⟨k, met_push p ?_⟩
  rintro ⟨_, x, hx, rfl⟩
  exact ⟨⟨x, hx⟩, rfl⟩

theorem closed (h : SmallCompact A) {S : Set T}
    (m : S ⊆ A) (s : IsClosed S) :
    SmallCompact S := by
  have := h.metrizable
  exact ⟨h.compact.of_isClosed_subset s m,
    (Topology.IsEmbedding.inclusion m).metrizableSpace⟩

theorem via_limit [T2Space T] (h : SmallCompact A) {S : Set T}
    (m : S ⊆ A) (p : ∀ x ∈ A, ∀ (l : Filter T) [l.NeBot], l ≤ 𝓝[A] x →
      (∀ᶠ y in l, y ∈ S) → x ∈ S) :
    SmallCompact S := by
  refine h.closed m (isClosed_iff_forall_filter.mpr fun x l _ hl hx => ?_)
  have u : ∀ᶠ y in l, y ∈ S := le_principal_iff.mp hl
  have v := u.mono m
  exact p x (h.compact.isClosed.mem_of_tendsto (tendsto_id'.mpr hx) v)
    l (le_inf hx (le_principal_iff.mpr v)) u

end SmallCompact
end

section
variable [Trial]

omit [Cut] in
theorem Band.limits {s : ℝ} {f : T → Met} (h : Band s f A)
    {x : T} (hx : x ∈ A) {l : Filter T} [l.NeBot] (hl : l ≤ 𝓝[A] x)
    {r : ℝ} (e : ∀ᶠ y in l, Gear.Bd per s (f y) r) :
    Gear.Bd per s (f x) r :=
  ⟨h.has x hx, le_of_tendsto ((h.norm x hx).mono_left hl) (e.mono fun _ hy => hy.le)⟩

namespace Desk

/-- Compactness of the joint ball. Start with the top norm conditions
(get compactness); then all other tests are continuous. -/
private theorem joint (D : Desk) (hj : Level j) (r : ℝ) :
    SmallCompact {x : X 4 × State | x.1 ∈ cube ∧ Ball x.1 j x.2 r} := by
  let b := r * powN (j-0.505)
  let A := cube ×ˢ {f : Met | Gear.Bd per (j+0) f b} ×ˢ
    {f : Met | Gear.Bd per (j+1) f b}
  have hA : SmallCompact A :=
    .prod .cube_set (.prod (.bd (by price only [hj.huge]) _) (.bd (by price only [hj.huge]) _))
  have hf : Chart (j+0) (fun x => x.2.1) A := ⟨continuousOn_snd.fst, _, fun _ hx => hx.2.1⟩
  have hv : Chart (j+1) (fun x => x.2.2) A := ⟨continuousOn_snd.snd, _, fun _ hx => hx.2.2⟩
  have h₁ := hf.band (by price only [hj.huge]) (t := 10) (by price only [hj.huge])
  have h₂ := hv.band (by price only [hj.huge]) (t := 10) (by price only [hj.huge])
  have h₃ : Band 8 (fun x => L x.1 x.2.2) A :=
    D.L_band continuousOn_fst (fun _ hx => hx.1) roomy roomy (h₂.lower roomy)
  refine hA.via_limit (fun _ hx => ⟨hx.1, hx.2.f.hi, hx.2.h.metric.hi⟩) ?_
  intro x hx l _ hl e
  refine ⟨hx.1, ?_, ?_, ⟨?_, hx.2.1⟩, ⟨?_, hx.2.2⟩, ?_, fun i hi k t => ?_⟩
  · exact Met.Symm.closed.mem_of_tendsto ((hf.cont x hx).mono_left hl)
      (e.mono fun _ hy => hy.2.f_sym)
  · exact Met.Symm.closed.mem_of_tendsto ((hv.cont x hx).mono_left hl)
      (e.mono fun _ hy => hy.2.h_sym)
  · exact (h₁.lower roomy).limits hx hl (e.mono fun _ hy => hy.2.f.lo)
  · exact (h₂.lower roomy).limits hx hl (e.mono fun _ hy => hy.2.h.metric.lo)
  · exact (h₃.lower roomy).limits hx hl (e.mono fun _ hy => hy.2.h.eqn)
  · exact le_of_tendsto ((h₂.mass i k t x hx).mono_left hl)
      (e.mono fun _ hy => hy.2.h.trace i hi k t)

theorem broad_small (D : Desk) : SmallCompact Broad :=
  D.joint (.inr rfl) _

theorem floor_small (D : Desk) (η : ℝ) : SmallCompact (floorSet η) :=
  D.joint (.inl rfl) _

private theorem fiber (D : Desk) (hj : Level j) (r : ℝ) {u : X 4} (hu : u ∈ cube) :
    IsCompact {x | Ball u j x r} := by
  have h := (D.joint hj r).compact
  apply (h.image continuous_snd).of_isClosed_subset _
    (fun x hx => ⟨(u, x), ⟨hu, hx⟩, rfl⟩)
  simpa [preimage, hu] using!
    h.isClosed.preimage (show Continuous (fun x : State => (u, x)) by fun_prop)

end Desk

theorem trays_eq (u : X 4) : trays u = feed u '' broad u := by
  refine insert_eq_of_mem ⟨0, Ball.zero (.inr rfl)
    (mul_nonneg (by norm_num) (powN_pos _).le), ?_⟩
  refine Prod.ext (funext fun i => ?_) ?_
  · exact DSS.op_zero_right _
  · exact congrArg Cell.β (map_zero (music u).M)

theorem Desk.trays_small (D : Desk) : SmallCompact (inletGraph trays) := by
  have e : inletGraph trays = (fun x => (x.1, feed x.1 x.2)) '' Broad := by
    ext ⟨u, p⟩
    change (u ∈ cube ∧ p ∈ trays u) ↔ _
    rw [trays_eq]
    constructor
    · rintro ⟨hu, x, hx, rfl⟩
      exact ⟨(u, x), ⟨hu, hx⟩, rfl⟩
    · rintro ⟨⟨u, x⟩, ⟨hu, hx⟩, eq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      exact ⟨hu, x, hx, rfl⟩
  rw [e]
  exact D.broad_small.image (continuousOn_fst.prodMk D.feed_cont)

end

/-! ## Openness -/

section
variable [Trial]

section
variable {Y : Type} [Gear Y] [AddCommGroup Y] [Module ℝ Y] [Gear.Lawful Y]
variable {v : T → Y} {r b : ℝ} {x : A}

omit [Cut] in
private theorem Band.nhds_bd {s : ℝ} (h : Band s v A) (hx : Gear.Bd per s (v x) r)
    (g : r < b) : ∀ᶠ y : A in 𝓝 x, Gear.Bd per s (v y) b :=
  (h.norm.domRestrict.continuousAt.eventually (gt_mem_nhds (hx.le.trans_lt g))).mono
    fun y hy => ⟨h.has y y.property, le_of_lt hy⟩

private theorem Band.nhds_f {q : ℝ} (h : Band (m+q) v A) (hx : FBall m q (v x) r)
    (g : r < b) : ∀ᶠ y : A in 𝓝 x, FBall m q (v y) b := by
  filter_upwards [
    (h.lower roomy).nhds_bd hx.lo g,
    h.nhds_bd hx.hi (mul_lt_mul_of_pos_right g (powN_pos _))] with _ a b using ⟨a, b⟩

end

theorem open_cap {a : T → Vec}
    (ha : Chart (m+2) a A) (b : ℝ) :
    IsOpen {y : A | ∃ r < b, FBall m (-1) (a y) r} := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro x ⟨r, hr, h⟩
  obtain ⟨s, g, hs⟩ := exists_between hr
  exact ((ha.band roomy roomy).nhds_f h g).mono fun _ k =>
    ⟨s, hs, k⟩

/-- Openness of passing with some room to spare. Use the **same lift**
nearby (the trace condition on it doesn't depend on the macro point). -/
theorem Desk.open_wave (D : Desk) {u : T → X 4} {a : T → Met}
    (mu : MapsTo u A cube) (hu : ContinuousOn u A)
    (ha : Chart (m+2) a A) (b : ℝ) :
    IsOpen {y : A | ∃ r < b, Clears (bg (u y)) (a y) r} := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro x ⟨r, hr, v, hv, e⟩
  obtain ⟨s, g, hs⟩ := exists_between hr
  have vhi : Gear.Has per (m+2) v := hv.metric.hi.has.lower roomy
  have Lc := D.L_band hu mu (s := m) roomy roomy
    (Band.const vhi)
  have z := (cone_XBall roomy).mono hv g.le
  have hc : Band (m+0) (fun y => a y - L (u y) v) A :=
    (ha.band roomy roomy).sub (Lc.lower roomy)
  filter_upwards [(Lc.lower roomy).nhds_bd hv.eqn g, hc.nhds_f e g]
    with y h e using ⟨s, hs, v, ⟨z.metric, h, z.trace⟩, e⟩

end

/-! ## Nonlocal reduction operators -/

open Red

private theorem highB [Run] :
    Ev (∀ u ∈ cube, ∀ y r, Gear.Bd per (m+3) y r →
      Gear.Bd per (m+4) ((anchor u).B y) (freq*|r|)) := by
  simp only [Ev.forall_iff, Ev.imp_iff]
  intro u hu y r hy
  have h := H.of_bd hy .refl
  exact ((Here.B_bound hu (h.lower roomy).has h).lower roomy).fixed_bd

private theorem highG [Run] :
    Ev (∀ u ∈ cube, ∀ y r, Gear.Bd per (m+4) y r →
      Gear.Bd per (m+3) (dG (wheel u) y) (freq*|r|)) := by
  simp only [Ev.forall_iff, Ev.imp_iff]
  intro u hu y r hy
  have h := H.of_bd hy .refl
  have e : m+3 = (↑(baseReg+3) : ℝ) := by price
  have h := Here.gas_bound hu (t := m+3) roomy
    (.all (.inr ⟨_, e⟩)) (h.lower roomy).has
    (h.lower (by rw [e, Nat.ceil_natCast]; price)).has (h.fst.lower roomy)
    (h.snd.fst.lower roomy)
  exact (h.lower roomy).fixed_bd

theorem desk [Run] : Ev Desk := by
  have a : Ev (∀ u ∈ cube, Seat u) :=
    Ev.forall_imp.mpr fun _ => Here.seat
  have b : Ev (Stable bg cube) := by
    have k : Ev (∀ u ∈ cube, ∀ z, z ≠ 0 →
        Temporal (bg u z) ∧ temporalSize (bg u z) ≤ bank) :=
      Ev.forall_imp.mpr fun _ => Here.temporal_bank
    exact k.mono fun k => ⟨_, k⟩
  have d : Ev (Box (m+50) wheel cube) :=
    box_of_H fun _ hu => Here.norm hu _
  have e : Ev (∀ u ∈ cube, Dock 1 per (anchor u) bank) :=
    Ev.forall_imp.mpr fun _ hu => (Here.banked hu).dock _
  have f : Ev (∀ u ∈ cube, Room 30 per (bg u) bank) :=
    Ev.forall_imp.mpr fun _ hu => (Here.banked hu).room _
  evt [a, b, d, wheel_closed, closed_height (m+50), music_height (m+50), performance,
    e, f, highB, highG] with a b d w ht m p e f h₁ h₂
  exact ⟨a, b, ⟨d, (w.2.lower (fun x hx => (w.1 x hx).1) ht).fst⟩, m, p, e, f, h₁, h₂⟩

namespace Desk

variable [Trial] [FirstCountableTopology A] {u : T → X 4} {f : T → Vec}

theorem B_cont (D : Desk)
    (hu : ContinuousOn u A) (mu : MapsTo u A cube)
    (h : Chart 10 f A) :
    ContinuousOn (fun x => (anchor (u x)).B (f x)) A := by
  obtain ⟨C, b⟩ := h.box
  have g := (D.data.fst.comp hu mu).cont roomy
  have a := continuous_B (Y := A) (K := max bank C) (g := fun x => bg (u x))
    (fun x => (D.dock _ (mu x.property)).weaken (le_max_left ..))
    (f := fun x => f x)
    (fun x => (b _ x.property).mono (le_max_right ..))
    (continuous_pi_iff.mp g.domRestrict)
    (continuous_pi_iff.mp h.cont.domRestrict)
  exact continuousOn_iff_continuous_domRestrict.mpr (continuous_pi a)

private theorem B_band (D : Desk) (hu : ContinuousOn u A) (mu : MapsTo u A cube)
    (h : Band (m+3) f A) :
    Band (m+3) (fun x => (anchor (u x)).B (f x)) A := by
  obtain ⟨_, b⟩ := h.box
  apply Chart.band (s := m+4) _ roomy roomy
  exact ⟨D.B_cont hu mu ((h.lower roomy).chart roomy),
    _, fun x hx => D.highB _ (mu hx) _ _ (b x hx)⟩

private theorem G_band (D : Desk) (hu : ContinuousOn u A) (mu : MapsTo u A cube)
    {v : T → Cell} (h : Band (m+4) v A) :
    Band (m+2) (fun x => dG (wheel (u x)) (v x)) A := by
  apply Chart.band (s := m+3) _ roomy roomy
  obtain ⟨_, b⟩ := h.box
  refine ⟨?_, _, fun x hx => D.highG _ (mu hx) _ _ (b x hx)⟩
  have w := (D.data.comp hu mu).chart_cell roomy
  have f := h.chart_cell roomy
  obtain ⟨C, k⟩ := ((w.lower (roomy : 30 ≤ m+50)).prod
    (f.lower roomy)).box
  have k' (x : A) := (k _ x.property).mono (le_max_right bank _)
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact continuous_pi (continuous_dG (Y := A) (c := fun x => wheel (u x))
    (fun x => (D.room _ (mu x.property)).weaken (le_max_left ..))
    (fun x => (k' x).fst.snd.fst)
    (continuous_pi_iff.mp w.fst.cont.domRestrict)
    (fun x => continuous_pi_iff.mp (continuous_pi_iff.mp w.snd.fst.cont.domRestrict x))
    (h := fun x => v x)
    (fun x => (k' x).snd.fst)
    (fun x => (k' x).snd.snd.fst)
    (continuous_pi_iff.mp f.fst.cont.domRestrict)
    (fun x => continuous_pi_iff.mp (continuous_pi_iff.mp f.snd.fst.cont.domRestrict x)))

theorem cap_chart (D : Desk) {a : T → Met}
    (mu : MapsTo u A cube) (hu : ContinuousOn u A)
    (ha : Chart (m+20) a A) :
    Chart (m+2) (fun x => capQuad (u x) (a x)) A := by
  have h := ha.band (t := m+3+1) roomy roomy
  have w := (D.data.comp hu mu).lower (t := m+3+1) roomy
  have s := D.metric.comp mu
  have p : 5 ≤ m+3 := roomy
  have y := s.ddiv p w.fst h (w.snd.snd.snd.lower roomy)
  have l := (s.weight p (w.fst.lower roomy) (h.lower roomy) y).neg.sub
    (s.ddiv p w.fst h (D.B_band hu mu y))
  exact (l.lower roomy).chart roomy

theorem defect_chart (D : Desk) {v : T → X 4 × State} {a : T → Met}
    (mv : MapsTo v A Broad) (hv : ContinuousOn v A)
    (ha : Chart (m+20) a A) :
    Chart (m+2) (fun x => defect (v x).1 (feed (v x).1 (v x).2) (a x)) A := by
  let u := fun x => (v x).1
  have mu : MapsTo u A cube := broad_map.comp mv
  have hu : ContinuousOn u A := hv.fst
  have h := ha.band (t := m+2+2) roomy roomy
  have w := (D.data.comp hu mu).lower (t := m+2+2) roomy
  have c := D.cell_band.comp hv mv
  have s := D.metric.comp mu
  have p : 5 ≤ m+2 := roomy
  have g : Band (m+2) (fun x => G (wheel (u x))) A :=
    ((s.ein p w.fst).sub (w.snd.snd.snd.lower roomy)).congr fun x hx =>
      (sub_eq_iff_eq_add.mpr (D.seat _ (mu hx)).ein)
  have y := s.ddiv (s := m+3) roomy (w.fst.lower roomy)
    (h.lower roomy) (w.snd.snd.snd.lower roomy)
  have l := (s.band_L p w.fst h).add ((D.B_band hu mu y).lower roomy)
  have z := h.add (c.fst.lower roomy)
  have q := (((g.add (D.G_band hu mu (c.lower roomy))).add l).add
    (s.band_Q p w.fst z)).add (s.band_T p w.fst z)
  exact q.chart roomy

end Desk

/-! ## State compactness at the floor and in fibers -/

variable [Run] {u : ℋ (X 4)}

theorem Here.floor_compact (hu : Here u) (η : ℝ) :
    Ev (IsCompact (domain η u)) :=
  (desk.and hu).mono fun h => h.1.fiber (.inl rfl) _ h.2

theorem Here.ball_closed (hu : Here u) :
    Ev (IsClosed {x | Ball u (m-1) x (2*R)}) :=
  (desk.and hu).mono fun h => (h.1.fiber (.inr rfl) _ h.2).isClosed

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close
