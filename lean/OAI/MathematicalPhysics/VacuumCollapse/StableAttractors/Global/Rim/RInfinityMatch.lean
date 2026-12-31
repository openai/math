module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Rim.RInfinityTube
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoGeodesicChange
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoGeodesicShoot
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoSTIso
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.HalfExtension
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDivide
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore

/-!
# Matching transverse rays and transition limits (V.R4.1–4.2)

In the presence of a common arriving ray (`Align`), obtain interior
overlap near its arrival and a C¹ identification of neighborhoods
even including the boundary (`Align.turn`). A ray here is represented
by two conformal traces in the two patches (see `Tube`), with an interior
state in common (the anchor). The first patch has extra properties: a
half-space model, and enough tangential regularity to solve uniquely
backwards from terminal states. We exploit this asymmetry about the edge:
begin by varying terminal or near-terminal states **on that side**.

* Interior transition; `Pair`ing states and playing traces with their
  common physical affine clock.
* Stability and limits (`Align.near`, `Align.limit`). Two legs: going
  back from terminal or near-terminal states to the anchor, and then
  from the anchor (i.e. nearby interior states) forward in the second patch.
  In particular we get one-sided limits along any interior perturbation
  of the first terminal state.
* Read the whole differential from an open family of null states (`Projection`,
  `Align.stops`). Now the limits are one-sided limits at the edge as such,
  and include the differential of the interior transition.
* Use this to construct a local C¹ identification in coordinates
  (`HalfExtension`, `Align.turn`). It maps boundaries to boundaries and normals to
  positive multiples of normals. Constancy of that scale along generators
  will need additional input; see `Comparison`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Rim

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology

open scoped Accelerate

/-!
Two conformal coordinate patches with interior placements into the same
physical spacetime T. In the application, T can already be taken to include
the continuation across the Cauchy horizon.
-/

variable (R : Rim)

abbrev metric := Conf.physical R.h R.omega

/-- Interior isometric embedding in T with a compatible orientation. -/
structure Port (T : ST) where
  τ : X 4 → X 4
  reg : (ST.coord R.inner R.metric τ).Regular 2
  place : X 4 → T
  emb : (ST.coord R.inner R.metric τ).IsoEmb T place

lemma phys_reg (x : X 4) (hx : x ∈ R.inner) : MetricAt 1 R.metric x :=
  (Conf.metric_physical (R.inner_reg x hx.1 hx.2) (R.smooth x hx.1) hx.2.ne').lower (by decide)

variable {R R' : Rim} {T : ST}
  {x y : X 4} {z w : State} {U : R.Tube} {V : R'.Tube} {p q : Path} {a b : ℝ}

def Wet (R : Rim) (z : State) := R.Good z ∧ 0 < R.level z
def Dry (R : Rim) (z : State) := R.Good z ∧ R.level z = 0

lemma Wet.mem (hz : R.Wet z) : z.1 ∈ R.inner := ⟨hz.1.dom, hz.2⟩
lemma Dry.mem (hz : R.Dry z) : z.1 ∈ R.edge := ⟨hz.1.dom, hz.2⟩

abbrev Tube.interval (U : R.Tube) := Ioo 0 U.b

lemma Tube.tr_level (U : R.Tube) (hp : p ∈ U.paths) (ha : a ∈ U.interval) :
    R.level (p a) = a := (U.traces hp).level (Ioo_subset_Icc_self ha)

lemma Tube.wet (U : R.Tube) (hp : p ∈ U.paths) (ha : a ∈ U.interval) : R.Wet (p a) :=
  ⟨(U.traces hp).good (Ioo_subset_Icc_self ha), by rw [U.tr_level hp ha]; exact ha.1⟩

lemma Tube.dry (U : R.Tube) (hp : p ∈ U.paths) : R.Dry (p 0) :=
  ⟨(U.traces hp).good U.zero, (U.traces hp).level U.zero⟩

namespace Port

variable (P : R.Port T) (Q : R'.Port T) (treg : T.Regular 2)

abbrev core := ST.coord R.inner R.metric P.τ

abbrev jac (x : X 4) := P.core.diff T.toAtlas P.place x

def speed (z : State) := (P.jac z.1).mv (R.level z ^ 2 • z.2)

/-- Lift a play to a physical ray. -/
theorem placed (rt : T.Regular 2) (hp : p ∈ U.paths) (ha : a ∈ U.interval) :
    T.Geodesic (fun t => P.place (U.play p a t).1) (P.speed ∘ U.play p a) (Ici 0) := by
  have r := P.reg.of_le (show 1 ≤ 2 by decide)
  have mem : MapsTo (fun t => (U.play p a t).1) (Ici 0) R.inner :=
    fun _ ht => (U.wet hp (U.marked hp ha ht).1).mem
  have h := (ST.geodesic_coord r R.phys_reg mem).mpr (U.play_geodesic hp ha)
  exact h.iso r (rt.of_le (by decide)) P.emb.iso

/-- Interior transition. -/
def move := (Function.invFunOn Q.place R'.inner) ∘ P.place

structure Over (x : X 4) : Prop where
  src : x ∈ R.inner
  dst : P.move Q x ∈ R'.inner
  eq : Q.place (P.move Q x) = P.place x

def ratio (x : X 4) := R'.omega (P.move Q x) / R.omega x

def ship (z : State) : State :=
  (P.move Q z.1, ((P.ratio Q z.1)^2)⁻¹ • fderiv ℝ (P.move Q) z.1 z.2)

/-- States representing the same physical position and affine velocity. -/
structure Pair (z w : State) : Prop where
  wet : R.Wet z
  wet' : R'.Wet w
  eq : Q.place w.1 = P.place z.1
  vec : Q.speed w = P.speed z

variable {P Q}

lemma move_eq (hy : y ∈ R'.inner) (e : Q.place y = P.place x) : P.move Q x = y := by
  unfold move; rw [Function.comp_apply, ← e]
  exact Q.emb.emb.inj.leftInvOn_invFunOn hy

lemma over (hx : x ∈ R.inner) (hy : y ∈ R'.inner) (e : Q.place y = P.place x) :
    P.Over Q x :=
  ⟨hx, (move_eq hy e).symm ▸ hy, by rw [move_eq hy e, e]⟩

lemma Pair.over (h : P.Pair Q z w) : P.Over Q z.1 :=
  Port.over h.wet.mem h.wet'.mem h.eq

lemma Pair.move (h : P.Pair Q z w) : P.move Q z.1 = w.1 :=
  move_eq h.wet'.mem h.eq

lemma Over.pos (h : P.Over Q x) : 0 < P.ratio Q x := div_pos h.dst.2 h.src.2

section
include treg

lemma Over.near (h : P.Over Q x) : ∀ᶠ y in 𝓝 x, P.Over Q y := by
  have op := Q.emb.iso.relOpen Q.reg treg (Atlas.open_euclid R'.open_inner)
  rw [← R.open_inner.nhdsWithin_eq h.src]
  have ht := (P.emb.map.mapAt h.src).tendsto
  filter_upwards [self_mem_nhdsWithin,
    ht (op.2 _ ⟨_, h.dst, h.eq⟩)] with _ hx hy
  obtain ⟨_, hy, e⟩ := hy
  exact over hx hy e

lemma Over.germ (h : P.Over Q x) : Q.place ∘ P.move Q =ᶠ[𝓝[R.inner] x] P.place := by
  filter_upwards [(h.near treg).filter_mono nhdsWithin_le_nhds] with _ hy
  exact hy.eq

lemma Over.iso (h : P.Over Q x) : P.core.IsoAt Q.core (P.move Q) x := by
  apply (Q.emb.isoAt h.dst).of_comp (S := P.core) (p := x) (f := P.move Q)
    P.reg Q.reg treg h.src
  · refine Q.emb.emb.tendsto_of_comp h.dst ?_ ?_
    · filter_upwards [(h.near treg).filter_mono nhdsWithin_le_nhds] with _ hy
      exact hy.dst
    · rw [h.eq]; exact (P.emb.map.cont x h.src).tendsto.congr' (h.germ treg).symm
  · exact (P.emb.isoAt h.src).congr P.reg h.src (h.germ treg)

lemma Over.reg (h : P.Over Q x) : CAt 1 (P.move Q) x :=
  (((h.iso treg).map.reg Atlas.euclid_mem h.src Atlas.euclid_mem h.dst).cAt
    (R.open_inner.mem_nhds h.src)).lower (by decide)

lemma Over.co (h : P.Over Q x) : ContinuousAt (P.ratio Q) x :=
  ((R'.smooth _ h.dst.1).continuousAt.comp (h.reg treg).continuousAt).div
    (R.smooth _ h.src.1).continuousAt h.src.2.ne'

lemma Over.diff (h : P.Over Q x) (v : X 4) :
    (P.core.diff Q.core.toAtlas (P.move Q) x).mv v = fderiv ℝ (P.move Q) x v := by
  have thick : Thick R.inner := by
    rw [Thick, R.open_inner.interior_eq]; exact subset_closure
  rw [Atlas.diff_euclid h.src h.dst, eJac_mv, eDeriv_of_cAt thick h.src (h.reg treg)]

/-- Conformality of the transition. -/
theorem Over.bil (h : P.Over Q x) (v w : X 4) :
    (R'.h (P.move Q x)).bil (fderiv ℝ (P.move Q) x v) (fderiv ℝ (P.move Q) x w) =
      P.ratio Q x ^ 2 * (R.h x).bil v w := by
  have e := (h.iso treg).bil h.src v w
  rw [h.diff treg, h.diff treg] at e
  change (R'.metric _).bil _ _ = (R.metric _).bil _ _ at e
  simp only [metric, Conf.physical, Mat.smul_bil, smul_eq_mul] at e
  unfold ratio
  field_simp [h.src.2.ne', h.dst.2.ne'] at e ⊢
  exact e

lemma Over.chain (h : P.Over Q x) (v : X 4) :
    (Q.jac (P.move Q x)).mv (fderiv ℝ (P.move Q) x v) = (P.jac x).mv v := by
  have e := Atlas.diff_congr (N := T.toAtlas) P.reg.good h.src (h.germ treg)
  have h₂ := ((Q.emb.map.of_le (show 1 ≤ 2 by decide)).mapAt h.dst)
  rw [h₂.diff_comp (M := P.core.toAtlas) (p := x) (f := P.move Q)
    ((h.iso treg).map.of_le (by decide))
    P.reg.good Q.reg.good treg.good h.src] at e
  rw [← h.diff treg, ← Mat.mm_mv, e]

lemma Over.speed (h : P.Over Q z.1) : Q.speed (P.ship Q z) = P.speed z := by
  unfold Port.speed ship level
  dsimp only
  rw [smul_smul]
  have e : R'.omega (P.move Q z.1)^2 * ((P.ratio Q z.1)^2)⁻¹ = (R.omega z.1)^2 := by
    unfold ratio
    field_simp [h.src.2.ne', h.dst.2.ne']
  rw [e, ← map_smul, h.chain treg]

lemma Pair.ship (h : P.Pair Q z w) : P.ship Q z = w := by
  have e := (h.over.speed treg).trans h.vec.symm
  have m : (P.ship Q z).1 = w.1 := h.move
  rw [speed, speed, level, level, m] at e
  have h₂ := Q.emb.emb.immersion _ h.wet'.mem e
  exact Prod.ext m (smul_right_injective _ (pow_pos h.wet'.2 2).ne' h₂)

lemma Pair.fderiv (h : P.Pair Q z w) :
    fderiv ℝ (P.move Q) z.1 z.2 = P.ratio Q z.1 ^ 2 • w.2 := by
  rw [← h.ship treg]
  unfold Port.ship; dsimp only
  rw [smul_inv_smul₀ (pow_pos h.over.pos 2).ne']

lemma Pair.cont (h : P.Pair Q z w) : Tendsto (P.ship Q) (𝓝 z) (𝓝 w) := by
  rw [← h.ship treg]
  change ContinuousAt _ _
  have hf : ContinuousAt Prod.fst z := continuousAt_fst
  have hr := h.over.reg treg
  have hd := ((hr.fderiv_c (l := 0) (by decide)).continuousAt.comp
    (f := Prod.fst) hf).clm_apply continuousAt_snd
  have hc := (((h.over.co treg).comp (f := Prod.fst) hf).pow 2).inv₀ (pow_pos h.over.pos 2).ne'
  exact (hr.continuousAt.comp (f := Prod.fst) hf).prodMk (hc.smul hd)

lemma Pair.near (h : P.Pair Q z w) :
    ∀ᶠ z' in 𝓝 z, R.Wet z' → P.Pair Q z' (P.ship Q z') := by
  filter_upwards [continuousAt_fst.eventually (h.over.near treg),
    (h.cont treg).eventually ((R'.q_reg h.wet'.1.dom).continuousAt.eventually
      (lt_mem_nhds h.wet'.1.pos))] with z' h' hp hw
  refine ⟨hw, ⟨⟨h'.dst.1, h'.dst.2.le, hp, ?_⟩, h'.dst.2⟩, h'.eq, h'.speed treg⟩
  have e := hw.1.null; unfold mass at e
  unfold mass Port.ship; dsimp only
  rw [Mat.bil_smul_left, Mat.bil_smul_right, h'.bil treg, e]
  simp

lemma Pair.play (hp : p ∈ U.paths) (hq : q ∈ V.paths)
    (ha : a ∈ U.interval) (hb : b ∈ V.interval)
    (h : P.Pair Q (p a) (q b)) {t : ℝ} (ht : 0 ≤ t) :
    P.Pair Q (U.play p a t) (V.play q b t) := by
  have uq := (Q.placed treg hq hb).unique (P.placed treg hp ha) treg
    ordConnected_Ici (self_mem_Ici (a := (0 : ℝ)))
  dsimp only [Function.comp_apply] at uq
  rw [U.play_zero hp ha, V.play_zero hq hb] at uq
  obtain ⟨u, v⟩ := uq h.eq h.vec
  exact ⟨U.wet hp (U.marked hp ha ht).1, V.wet hq (V.marked hq hb ht).1, u ht, v ht⟩

end

/-! ## Stability and boundary limits -/

variable (P Q)

/-- Alignment of a pair of terminal states, matching at a common
anchor on the physical ray. Plenary tubes for stability. -/
def Align (z w : State) :=
  ∃ (U : R.Tube) (V : R'.Tube), U.Plenary z ∧ ∃ p ∈ U.paths, p 0 = z ∧
    ∃ q ∈ V.paths, q 0 = w ∧ ∃ a ∈ U.interval, ∃ b ∈ V.interval,
      P.Pair Q (p a) (q b) ∧ V.Plenary (q b)

variable {P Q}

lemma Align.dry (h : P.Align Q z w) : R.Dry z ∧ R'.Dry w := by
  obtain ⟨U, V, _, p, hp, rfl, q, hq, rfl, _⟩ := h
  exact ⟨U.dry hp, V.dry hq⟩

def factor (R R' : Rim) (z w : State) := (R'.q w)⁻¹ / (R.q z)⁻¹

lemma Align.pos (h : P.Align Q z w) : 0 < factor R R' z w :=
  div_pos (inv_pos.mpr h.dry.2.1.pos) (inv_pos.mpr h.dry.1.1.pos)

/-- Align a terminal pair as soon as one ray from a plenary tube
lands in the other coordinates with a terminal state. -/
lemma align (P : R.Port T) (Q : R'.Port T) (rig : R.Rigidity)
    {V : R'.Tube} {q : Path} (hq : q ∈ V.paths) (pl : V.Plenary (q 0))
    {b} (hb : b ∈ V.interval)
    {Z : ℝ → State} (hw : R.Dry w) (lim : Tendsto Z atTop (𝓝 w))
    (matchup : ∀ᶠ t in atTop, P.Pair Q (Z t) (V.play q b t)) :
    ∃ z, P.Align Q z (q 0) := by
  obtain ⟨U, up, p, hp, rfl⟩ := exists_tube hw.1 hw.2
  obtain ⟨hs, f, tr, eq⟩ := up.back rig hp lim (matchup.mono fun _ h => h.wet.1)
  suffices ∀ᶠ t in atTop, P.Align Q (f t 0) (q 0) by
    obtain ⟨_, h⟩ := this.exists
    exact ⟨_, h⟩
  filter_upwards [matchup, tr.mem, eq, hs.eventually (gt_mem_nhds U.pos),
    (tr.eval U.zero tendsto_const_nhds).eventually up.near,
    (V.play_tendsto hq hb).eventually pl.near, eventually_ge_atTop 0]
    with t h hm e lt pu qv ht
  exact ⟨U, V, pu, _, hm, rfl, q, hq, rfl, _, ⟨h.wet.2, lt⟩, _,
    (V.marked hq hb ht).1, by rw [e]; exact h, qv⟩

variable {ι : Type} {l : Filter ι}
include treg

/-- For states approaching the anchor on the first side,
get a convergent family of traces on the second side. -/
private lemma Pair.lift {Z : ι → State}
    (hq : q ∈ V.paths) (hb : b ∈ V.interval)
    (h : P.Pair Q z (q b)) (pl : V.Plenary (q b))
    (hz : Tendsto Z l (𝓝 z)) (ez : ∀ᶠ i in l, R.Wet (Z i)) :
    ∃ q' b', V.Trends q' l q ∧ Tendsto b' l (𝓝 b) ∧
      ∀ᶠ i in l, P.Pair Q (Z i) (q' i (b' i)) ∧ V.Plenary (q' i (b' i)) := by
  have lim := (h.cont treg).comp hz
  have ev := (ez.and (hz.eventually (h.near treg))).mono fun _ hi => hi.2 hi.1
  obtain ⟨hb', q', tr, eq⟩ := pl.lift hq (Ioo_subset_Icc_self hb)
    (fun _ hm => (V.traces hm).unique_inner (V.traces hq) (Ioo_subset_Ioc_self hb))
    lim (ev.mono fun _ hi => hi.wet'.1)
  refine ⟨q', _, tr, hb', ?_⟩
  filter_upwards [eq, ev, lim.eventually pl.near] with i he h pl
  rw [Function.comp_apply, he]
  exact ⟨h, pl⟩

variable (rig : R.Rigidity)
include rig

lemma Align.near (h : P.Align Q z w) :
    ∀ᶠ z' in 𝓝 z, R.Dry z' → ∃ w', P.Align Q z' w' := by
  obtain ⟨U, V, up, p, hp, rfl, q, hq, rfl, a, ha, b, hb, h, vq⟩ := h
  let l := 𝓝[{z | R.Dry z}] (p 0)
  have ez : ∀ᶠ z in l, R.Dry z := self_mem_nhdsWithin
  have hz : Tendsto id l (𝓝 (p 0)) := tendsto_id.mono_left nhdsWithin_le_nhds
  obtain ⟨_, p', tr, eq⟩ := up.back rig hp hz (ez.mono fun _ hd => hd.1)
  obtain ⟨q', b', tr', lim, ev⟩ := h.lift treg hq hb vq
    (tr.eval (Ioo_subset_Icc_self ha) tendsto_const_nhds)
    (tr.mem.mono fun _ hm => U.wet hm ha)
  apply (eventually_nhdsWithin_iff (s := {z | R.Dry z})).mp
  filter_upwards [ez, hz.eventually up.near, tr.mem, eq, tr'.mem, ev,
    lim.eventually (isOpen_Ioo.mem_nhds hb)] with z hd up hp he hq pair hb
  exact ⟨_, U, V, up, _, hp, by rw [← hd.2]; exact he, _, hq, rfl, a, ha, _, hb, pair⟩

lemma Align.limit (h : P.Align Q z w) {Z : ι → State}
    (hz : Tendsto Z l (𝓝 z)) (ez : ∀ᶠ i in l, R.Wet (Z i)) :
    (∀ᶠ i in l, P.Over Q (Z i).1) ∧
      Tendsto (fun i => (P.move Q (Z i).1, P.ratio Q (Z i).1,
        fderiv ℝ (P.move Q) (Z i).1 (Z i).2)) l
        (𝓝 (w.1, factor R R' z w, factor R R' z w ^ 2 • w.2)) := by
  -- Backward to the anchor; ship to the second side.
  obtain ⟨U, V, up, p, hp, rfl, q, hq, rfl, a, ha, b, hb, h, vq⟩ := h
  obtain ⟨hs, p', tr, eq⟩ := up.back rig hp hz (ez.mono fun _ hw => hw.1)
  obtain ⟨q', b', tr', hb', ev⟩ := h.lift treg hq hb vq
    (tr.eval (Ioo_subset_Icc_self ha) tendsto_const_nhds)
    (tr.mem.mono fun _ hm => U.wet hm ha)
  -- Forward by elapsed physical time.
  let s := R.level ∘ Z
  let t i := R.time (p' i) a (s i)
  have pos : ∀ᶠ i in l, 0 < s i := ez.mono fun _ hw => hw.2
  have ht : Tendsto t l atTop := tr.endless ha tendsto_const_nhds hs pos
  have et := ht.eventually (eventually_gt_atTop 0)
  have pair : ∀ᶠ i in l, P.Pair Q (Z i) (V.play (q' i) (b' i) (t i)) := by
    filter_upwards [tr.mem, tr'.mem, eq, ev, et, pos, hs.eventually (gt_mem_nhds U.pos),
      hb'.eventually (isOpen_Ioo.mem_nhds hb)] with i hp hq he pair ht sp lt hb
    have hs : s i ∈ U.interval := ⟨sp, lt⟩
    rw [← show U.play (p' i) a (t i) = Z i from (U.play_time hp ha hs).trans he]
    exact pair.1.play treg hp hq ha hb ht.le
  -- Read limits.
  obtain ⟨lim, clock⟩ := tr'.play hb hb' ht
  have scale : Tendsto (fun i => P.ratio Q (Z i).1) l (𝓝 (factor R R' (p 0) (q 0))) := by
    apply (clock.div (tr.asymptotic ha tendsto_const_nhds hs pos) (U.rate_pos hp).ne').congr'
    filter_upwards [pair, et] with i h ht
    rw [Pi.div_apply, mul_div_mul_left _ _ ht.ne', ratio, h.move]
    rfl
  exact ⟨pair.mono (fun _ h => h.over),
    (lim.fst_nhds.congr' (pair.mono fun _ h => h.move.symm)).prodMk_nhds
      (scale.prodMk_nhds (((scale.pow 2).smul lim.snd_nhds).congr'
        (pair.mono fun _ h => (h.fderiv treg).symm)))⟩

end Port

abbrev N (R : Rim) := gradVec R.h R.omega
abbrev G (R : Rim) := Conf.gradSq R.h R.omega

/-- Features of the standard patch. -/
structure Standard (R : Rim) : Prop extends R.Rigidity where
  lor : ∀ x ∈ R.side, IsLorentz (R.h x)
  null : ∀ x ∈ R.side, R.G x = 0
  sign : ∀ x ∈ R.D, (x ∈ R.inner ↔ x 0 < 0) ∧ (x ∈ R.edge ↔ x 0 = 0)

lemma N_bil (hx : x ∈ R.D) (v : X 4) :
    (R.h x).bil (R.N x) v = fderiv ℝ R.omega x v := Conf.grad_bil (R.regular x hx) _ v

lemma N_cont (hx : x ∈ R.D) : ContinuousAt R.N x :=
  (Conf.c_grad (R.regular x hx) ((R.smooth x hx).lower (by decide))).continuousAt

lemma N_reg (full : R.Full) (hx : x ∈ R.D) : CAt 1 R.N x :=
  Conf.c_grad (full x hx) (R.smooth x hx)

lemma G_reg (full : R.Full) (hx : x ∈ R.D) : CAt 1 R.G x :=
  Conf.c_gradSq (full x hx) (R.smooth x hx)

lemma G_bil (hx : x ∈ R.D) : (R.h x).bil (R.N x) (R.N x) = R.G x :=
  (N_bil hx _).trans (Conf.gradSq_eq ..).symm

lemma to_side (hx : x ∈ R.inner) : x ∈ R.side := ⟨hx.1, hx.2.le⟩

lemma edge_side (hx : x ∈ R.edge) : x ∈ R.side := ⟨hx.1, hx.2.ge⟩

/-!
## Reading off the full differential

Any neighborhood on the transverse null cone spans the tangent space.
Here we work directly with transverse states projected along the normal,
itself null in the standard patch. The state limits from above can thus
also read off the differential on the normal (second difference of
projected vectors in a screen direction), hence on every vector.
-/

namespace Projection

def c (R : Rim) (z : State) := R.mass z / (2 * R.q z)

def π (R : Rim) (z : State) : State := (z.1, z.2 + c R z • R.N z.1)

lemma cont_c (hx : z.1 ∈ R.D) (hp : 0 < R.q z) : ContinuousAt (c R) z :=
  (R.mass_reg hx).continuousAt.div (continuousAt_const.mul (R.q_reg hx).continuousAt)
    (by positivity)

lemma cont (hx : z.1 ∈ R.D) (hp : 0 < R.q z) : ContinuousAt (π R) z :=
  continuousAt_fst.prodMk (continuousAt_snd.add ((cont_c hx hp).smul
    ((N_cont hx).comp (f := Prod.fst) continuousAt_fst)))

lemma fixed (h : R.Good z) : π R z = z := by simp [π, c, h.null]

lemma good (hx : z.1 ∈ R.side) (hp : 0 < R.q z) (hn : R.G z.1 = 0) :
    R.Good (π R z) := by
  have e := (Conf.gradSq_eq R.h R.omega z.1).symm.trans hn
  refine ⟨hx.1, hx.2, ?_, ?_⟩
  · simpa [q, π, N, e] using hp
  · unfold mass π
    simp only [Mat.bil_add_left, Mat.bil_add_right, Mat.bil_smul_left, Mat.bil_smul_right,
      smul_eq_mul]
    rw [(R.regular _ hx.1).symm.self_of_nhds.bil z.2 (R.N _), N_bil hx.1, N_bil hx.1, e]
    unfold c mass
    field_simp
    unfold q; ring

lemma direction (s : R.Standard) (hx : x ∈ R.side) :
    ∃ e : X 4, fderiv ℝ R.omega x e = 0 ∧ 0 < (R.h x).bil e e := by
  obtain ⟨u, _, hu⟩ := (s.lor x hx).exists_pos
  let A : X 4 →ₗ[ℝ] ℝ :=
    { toFun := (R.h x).bil u
      map_add' := Mat.bil_add_right _ _
      map_smul' := by intros; rw [Mat.bil_smul_right]; rfl }
  let D := (fderiv ℝ R.omega x).toLinearMap.prod A
  have ne : ¬ Function.Injective D := fun h => by
    simpa [X] using LinearMap.finrank_le_finrank_of_injective h
  obtain ⟨a, b, h, ne⟩ := Function.not_injective_iff.mp ne
  have z : D (a-b) = 0 := by rw [map_sub, h, sub_self]
  exact ⟨_, congrArg Prod.fst z, hu _ (sub_ne_zero.mpr ne) (congrArg Prod.snd z)⟩

lemma second {e : X 4} (hp : 0 < R.q z) (hz : fderiv ℝ R.omega z.1 e = 0)
    (he : 0 < (R.h z.1).bil e e) :
    c R (z.1, z.2+e) + c R (z.1, z.2-e) - 2 * c R z ≠ 0 := by
  convert! (div_pos he hp).ne' using 1
  simp only [c, q, mass, map_add, map_sub, hz, add_zero, sub_zero,
    Mat.bil_add_left, Mat.bil_add_right, Mat.bil_sub_left, Mat.bil_sub_right]
  ring

end Projection

open Projection

namespace Port

variable {P : R.Port T} {Q : R'.Port T}

/-- All the limits at an edge point. -/
structure Stops (P : R.Port T) (Q : R'.Port T) (x y : X 4) : Prop where
  left : x ∈ R.edge
  right : y ∈ R'.edge
  covers : ∀ᶠ t in 𝓝[R.inner] x, P.Over Q t
  trend : Tendsto (P.move Q) (𝓝[R.inner] x) (𝓝 y)
  ratio : ∃ a > 0, Tendsto (P.ratio Q) (𝓝[R.inner] x) (𝓝 a)
  diff : ∃ L, Tendsto (fderiv ℝ (P.move Q)) (𝓝[R.inner] x) (𝓝 L)

private lemma shifts {P : X 4 → Prop} {v} (h : ∀ᶠ w in 𝓝 v, P w) (u : X 4) :
    ∃ t : ℝ, 0 < t ∧ P (v + t • u) ∧ P (v - t • u) := by
  let l := 𝓝[>] (0:ℝ)
  have c : Tendsto (· • u) l (𝓝 (0:X 4)) := by
    simpa using (show Tendsto id l (𝓝 0) from tendsto_id'.mpr nhdsWithin_le_nhds).smul
      (tendsto_const_nhds (x := u))
  have p : Tendsto (fun t => v+t•u) l (𝓝 v) := by simpa using c.const_add v
  have m : Tendsto (fun t => v-t•u) l (𝓝 v) := by simpa using c.const_sub v
  have pos : ∀ᶠ t in l, 0 < t := self_mem_nhdsWithin
  exact (pos.and ((p.eventually h).and (m.eventually h))).exists

private lemma clm_limit {ι : Type} {l : Filter ι} {D : ι → X 4 →L[ℝ] X 4} {v : X 4}
    (h : ∀ᶠ w in 𝓝 v, ∃ y, Tendsto (fun i => D i w) l (𝓝 y)) :
    ∃ L, Tendsto D l (𝓝 L) := by
  obtain ⟨y, hy⟩ := h.self_of_nhds
  have H (u : X 4) : ∃ a, Tendsto (fun i => D i u) l (𝓝 a) := by
    obtain ⟨t, ht, ⟨z, hz⟩, _⟩ := shifts h u
    refine ⟨_, ((hz.sub hy).const_smul t⁻¹).congr (fun i => ?_)⟩
    simp [inv_smul_smul₀ ht.ne']
  choose a ha using H
  let M : Mat 4 := fun i j => a (axis _ j) i
  have hm : Tendsto (fun i => Mat.ofCLM (D i)) l (𝓝 M) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mp (ha _) i
  exact ⟨_, ((Mat.clmEquiv.continuous.tendsto M).comp hm).congr (fun _ => Mat.clm_ofCLM _)⟩

private lemma screen_limit (s : R.Standard) {x v : X 4} (hx : x ∈ R.side)
    (hp : 0 < R.q (x, v)) {l : Filter (X 4)} (hl : l ≤ 𝓝 x)
    {D : X 4 → X 4 →L[ℝ] X 4}
    (h : ∀ᶠ w in 𝓝 v, ∃ y, Tendsto (fun t => D t (π R (t, w)).2) l (𝓝 y)) :
    ∃ L, Tendsto D l (𝓝 L) := by
  have co : ∀ᶠ w in 𝓝 v, Tendsto (fun t => c R (t, w)) l (𝓝 (c R (x, w))) := by
    have ht := (R.q_reg (z := (x, v)) hx.1).continuousAt.comp
      (f := fun w => (x, w)) (continuousAt_const.prodMk continuousAt_id)
    filter_upwards [ht.eventually (lt_mem_nhds hp)] with w hw
    exact (cont_c hx.1 hw).tendsto.comp ((tendsto_id'.mpr hl).prodMk_nhds tendsto_const_nhds)
  suffices ∃ y, Tendsto (fun t => D t (R.N t)) l (𝓝 y) by
    obtain ⟨y, hy⟩ := this
    apply clm_limit (v := v)
    filter_upwards [co, h] with w hc hw
    obtain ⟨z, hz⟩ := hw
    refine ⟨_, (hz.sub (hc.smul hy)).congr (fun i => ?_)⟩
    simp [π]
  obtain ⟨u, hu, hu'⟩ := direction s hx
  obtain ⟨t, ht, ⟨cp, y, hy⟩, cm, z, hz⟩ := shifts (co.and h) u
  obtain ⟨w, hw⟩ := h.self_of_nhds
  let C a := c R (a, v+t•u) + c R (a, v-t•u) - 2 * c R (a, v)
  have hc : Tendsto C l (𝓝 (C x)) := (cp.add cm).sub (co.self_of_nhds.const_mul 2)
  have ne : C x ≠ 0 := Projection.second (z := (x, v)) (e := t • u) hp (by simp [hu]) (by
    rw [Mat.bil_smul_left, Mat.bil_smul_right, smul_eq_mul, smul_eq_mul]
    exact mul_pos ht (mul_pos ht hu'))
  refine ⟨_, ((hc.inv₀ ne).smul ((hy.add hz).sub (hw.const_smul (2:ℝ)))).congr' ?_⟩
  filter_upwards [hc.eventually (eventually_ne_nhds ne)] with i hi
  rw [inv_smul_eq_iff₀ hi]
  simp only [π, C, map_add, map_sub, map_smul]
  module

variable (reg : T.Regular 2) (s : R.Standard)
include reg s

lemma Align.perturb (h : P.Align Q z w) : ∀ᶠ ξ in 𝓝 z, ξ.1 ∈ R.edge →
    0 < R.q ξ ∧ ∃ w', P.Align Q (π R ξ) w' := by
  have hz := h.dry.1.1
  have ht : Tendsto (π R) (𝓝 z) (𝓝 z) :=
    by simpa [fixed hz] using (Projection.cont hz.dom hz.pos).tendsto
  filter_upwards [(R.q_reg hz.dom).continuousAt.eventually (lt_mem_nhds hz.pos),
    ht.eventually (h.near reg s.toRigidity)] with ξ hp he hx
  exact ⟨hp, he ⟨Projection.good (edge_side hx) hp (s.null _ (edge_side hx)), hx.2⟩⟩

theorem Align.stops (h : P.Align Q z w) : P.Stops Q z.1 w.1 := by
  have hx := h.dry.1.mem
  have hz := h.dry.1.1
  have H {v} (hp : 0 < R.q (z.1, v)) {w'} (ha : P.Align Q (π R (z.1, v)) w') :=
    let t : Tendsto (fun x => (x, v)) (𝓝[R.inner] z.1) (𝓝 (z.1, v)) :=
      (tendsto_id'.mpr nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
    ha.limit reg s.toRigidity ((Projection.cont (z := (z.1, v)) hx.1 hp).tendsto.comp t) (by
      have tq := (R.q_reg (z := (z.1, v)) hx.1).continuousAt.tendsto.comp t
      filter_upwards [self_mem_nhdsWithin, tq.eventually (lt_mem_nhds hp)] with x hm hp
      exact ⟨Projection.good (to_side hm) hp (s.null _ (to_side hm)), hm.2⟩)
  have ha : P.Align Q (π R z) w := by rwa [fixed hz]
  obtain ⟨covers, L⟩ := H hz.pos ha
  refine ⟨hx, h.dry.2.mem, covers, L.fst_nhds, ⟨_, ha.pos, L.snd_nhds.fst_nhds⟩, ?_⟩
  apply screen_limit s (edge_side hx) hz.pos nhdsWithin_le_nhds
  have t : Tendsto (fun v => (z.1, v)) (𝓝 z.2) (𝓝 z) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [t.eventually (h.perturb reg s)] with v hv
  obtain ⟨hp, _, ha⟩ := hv hx
  exact ⟨_, (H hp ha).2.snd_nhds.snd_nhds⟩

theorem Align.stops_near (h : P.Align Q z w) :
    ∀ᶠ x in 𝓝 z.1, x ∈ R.edge → ∃ y, P.Stops Q x y := by
  have t : Tendsto (fun x => (x, z.2)) (𝓝 z.1) (𝓝 z) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [t.eventually (h.perturb reg s)] with x hx he
  obtain ⟨_, _, ha⟩ := hx he
  exact ⟨_, ha.stops reg s⟩

end Port

/-! ## Factoring across the edge -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

lemma slope_lim {ι : Type} {l : Filter ι} {Y V : ι → X 4} {t : ι → ℝ}
    {v : X 4} {f : X 4 → E} (hf : CAt 1 f x)
    (hy : Tendsto Y l (𝓝 x)) (hv : Tendsto V l (𝓝 v)) (ht : Tendsto t l (𝓝 0)) :
    Tendsto (fun i => slopeAt f (Y i) (V i) (t i)) l (𝓝 (fderiv ℝ f x v)) := by
  have reg : CAt 0 (fun p => slopeAt f p.1 p.2.1 p.2.2) (x, v, 0) :=
    contDiffAt_slopeAt contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd hf (by simpa)
  simpa only [slopeAt_zero] using! reg.continuousAt.tendsto.comp
    (hy.prodMk_nhds (hv.prodMk_nhds ht))

end

open HalfExtension in
lemma divide {f : X 4 → ℝ} (hx : x 0 = 0) (hf : CAt 1 f x)
    (e : ∀ᶠ y in 𝓝 x, y 0 = 0 → f y = 0) :
    ∃ g, g x = fderiv ℝ f x step ∧
      ∀ᶠ y in 𝓝 x, ContinuousAt g y ∧ f y = -(y 0) * g y := by
  let g y := slopeAt f (A y) step (-(y 0))
  have reg : CAt 0 g x :=
    contDiffAt_slopeAt A.contDiff.contDiffAt contDiffAt_const (by fun_prop)
      (by simpa only [fix_A hx] using! hf)
      (by simpa [fix_A hx, hx] using! hf)
  refine ⟨g, by simp [g, fix_A hx, hx, slopeAt_zero], ?_⟩
  filter_upwards [(tendsto_A hx).eventually e, reg.eventually (by decide)] with y he hy
  refine ⟨hy.continuousAt, ?_⟩
  unfold g
  rw [← smul_eq_mul, smul_slopeAt, he A_zero, sub_zero, A_eq, neg_smul, add_neg_cancel_right]

/-- A pointwise conformal transition across. Use on an entire neighborhood.
Metric relation required on actual collar side only. -/
structure Turn (R R' : Rim) (f : X 4 → X 4) (a : X 4 → ℝ) (x : X 4) : Prop where
  src : x ∈ R.D
  dst : f x ∈ R'.D
  reg : CAt 1 f x
  cont : ContinuousAt a x
  pos : 0 < a x
  fact : R'.omega (f x) = a x * R.omega x
  metric : x ∈ R.side → ∀ v w, (R'.h (f x)).bil (fderiv ℝ f x v) (fderiv ℝ f x w) =
    a x ^ 2 * (R.h x).bil v w

namespace Port

variable {P : R.Port T} {Q : R'.Port T} (reg : T.Regular 2) (s : R.Standard)
open HalfExtension

abbrev cross (P : R.Port T) (Q : R'.Port T) := reflect (P.move Q)

include s
lemma neg_nhds (hx : x ∈ R.D) : 𝓝[HalfExtension.neg] x = 𝓝[R.inner] x := by
  apply nhdsWithin_eq_nhdsWithin hx R.openD
  exact Set.ext fun y => ⟨fun h => ⟨(s.sign _ h.2).1.mpr h.1, h.2⟩,
    fun h => ⟨(s.sign _ h.2).1.mp h.1, h.2⟩⟩

lemma Stops.cross (h : P.Stops Q x y) : P.cross Q x = y := by
  have hx : x ∈ HalfExtension.left := ((s.sign _ h.left.1).2.mp h.left).le
  rw [Port.cross, reflect_left hx]; apply fill_eq hx
  rw [neg_nhds s h.left.1]; exact h.trend

lemma Over.equal (h : P.Over Q x) : P.cross Q =ᶠ[𝓝 x] P.move Q :=
  reflect_neg _ ((s.sign _ h.src.1).1.mp h.src)

include reg

lemma Align.cross_reg (h : P.Align Q z w) : CAt 1 (P.cross Q) z.1 := by
  have h₀ := h.stops reg s
  refine (reflect_ok ?_ ((s.sign _ h₀.left.1).2.mp h₀.left)).1
  filter_upwards [R.openD.mem_nhds h₀.left.1, eventually_nhdsWithin_iff.mp h₀.covers,
    h.stops_near reg s] with y hy cv st yl
  rcases lt_or_eq_of_le (show y 0 ≤ 0 from yl) with hn|he
  · have hr := (cv ((s.sign y hy).1.mpr hn)).reg reg
    exact ⟨⟨_, hr.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩,
      ⟨_, (hr.fderiv_c (l := 0) (by decide)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩,
      fun _ => hr.diff1⟩
  · obtain ⟨_, hs⟩ := st ((s.sign y hy).2.mpr he)
    unfold Limit; rw [neg_nhds s hy]
    exact ⟨⟨_, hs.trend⟩, hs.diff, fun hn => (ne_of_lt (show y 0 < 0 from hn) he).elim⟩

lemma Align.fact (h : P.Align Q z w) :
    ∃ a : X 4 → ℝ, ∀ᶠ x in 𝓝 z.1, ContinuousAt a x ∧
      R'.omega (P.cross Q x) = a x * R.omega x := by
  have h₀ := h.stops reg s
  have d := h₀.left.1
  have hz := (s.sign _ d).2.mp h₀.left
  obtain ⟨b, bz, hb⟩ := divide hz ((R.smooth _ d).lower (by decide)) (by
    filter_upwards [R.openD.mem_nhds d] with x hx he
    exact ((s.sign x hx).2.mpr he).2)
  have dst : P.cross Q z.1 ∈ R'.D := by rw [h₀.cross s]; exact h₀.right.1
  have hr : CAt 1 (R'.omega ∘ P.cross Q) z.1 :=
    ((R'.smooth _ dst).lower (by decide)).comp _ (h.cross_reg reg s)
  obtain ⟨c, _, hc⟩ := divide hz hr (by
    filter_upwards [R.openD.mem_nhds d, h.stops_near reg s] with x hx st he
    obtain ⟨_, hs⟩ := st ((s.sign x hx).2.mpr he)
    rw [Function.comp_apply, hs.cross s]; exact hs.right.2)
  have bn : b z.1 ≠ 0 := by
    rw [bz, Ne, s.plane _ h₀.left]; norm_num [HalfExtension.step]
  refine ⟨fun x => c x / b x, ?_⟩
  filter_upwards [hb, hc, hb.self_of_nhds.1.eventually (eventually_ne_nhds bn)]
    with x hb hc ne
  refine ⟨hc.1.div hb.1 ne, hc.2.trans ?_⟩
  rw [hb.2]; field_simp

omit reg in
lemma side_ne (hx : x ∈ R.side) : (𝓝[R.inner] x).NeBot := by
  rw [← neg_nhds s hx.1]
  apply HalfExtension.ne
  rcases lt_or_eq_of_le hx.2 with hp|he
  · exact ((s.sign _ hx.1).1.mp ⟨hx.1, hp⟩).le
  · exact ((s.sign _ hx.1).2.mp ⟨hx.1, he.symm⟩).le

/-- Local identification across. -/
theorem Align.turn (h : P.Align Q z w) :
    P.cross Q z.1 = w.1 ∧ ∃ a : X 4 → ℝ, ∀ᶠ x in 𝓝 z.1,
      Turn R R' (P.cross Q) a x ∧
      (x ∈ R.inner → Q.place (P.cross Q x) = P.place x) := by
  have h₀ := h.stops reg s
  have dst : P.cross Q z.1 ∈ R'.D := by rw [h₀.cross s]; exact h₀.right.1
  obtain ⟨a, ha⟩ := h.fact reg s
  have hf := h.cross_reg reg s
  have own : ∀ᶠ x in 𝓝 z.1, x ∈ R.inner → P.Over Q x ∧ P.ratio Q x = a x := by
    filter_upwards [ha, eventually_nhdsWithin_iff.mp h₀.covers] with x hc ho hx
    exact ⟨ho hx, (div_eq_iff hx.2.ne').mpr (by rw [← ((ho hx).equal s).eq_of_nhds, hc.2])⟩
  have pos : 0 < a z.1 := by
    have := side_ne s (edge_side h₀.left)
    obtain ⟨b, bp, bt⟩ := h₀.ratio
    have eq : b = a z.1 := tendsto_nhds_unique
      (bt.congr' ((eventually_nhdsWithin_iff.mpr own).mono fun _ h => h.2))
      (ha.self_of_nhds.1.tendsto.mono_left nhdsWithin_le_nhds)
    rwa [← eq]
  refine ⟨h₀.cross s, a, ?_⟩
  filter_upwards [eventually_eventually_nhds.mpr own, ha,
    ha.self_of_nhds.1.eventually (lt_mem_nhds pos), hf.eventually (by decide),
    R.openD.mem_nhds h₀.left.1, hf.continuousAt.eventually (R'.openD.mem_nhds dst)]
    with x own ha pos hf dx dy
  refine ⟨⟨dx, dy, hf, ha.1, pos, ha.2, ?_⟩, fun hx => ?_⟩
  · intro hx u v
    have := side_ne s hx
    change CAt 1 _ _ at hf
    have hd (w) : CAt 0 (fun y => fderiv ℝ (P.cross Q) y w) x :=
      (hf.fderiv_c (l := 0) (by decide)).clm_apply contDiffAt_const
    have g : CAt 0 (R'.h ∘ P.cross Q) x :=
      (R'.regular _ dy).reg.comp _ (hf.lower (by decide))
    have L := (g.bil (hd u) (hd v)).continuousAt
    have B : CAt 0 (fun y => (R.h y).bil u v) x :=
      (R.regular _ dx).reg.bil contDiffAt_const contDiffAt_const
    have Rt := (ha.1.pow 2).mul B.continuousAt
    apply tendsto_nhds_unique (L.tendsto.mono_left (nhdsWithin_le_nhds (s := R.inner)))
    apply (Rt.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [eventually_nhdsWithin_iff.mpr own] with y hy
    have e := hy.1.equal s
    rw [Function.comp_apply, e.eq_of_nhds, e.fderiv_eq, hy.1.bil reg, hy.2]
    rfl
  · have ho := (own.self_of_nhds hx).1
    rw [(ho.equal s).eq_of_nhds, ho.eq]

end Port

lemma isMetric (hx : x ∈ R.D) : (R.h x).IsMetric :=
  ⟨(R.regular x hx).symm.self_of_nhds, (R.regular x hx).det⟩

lemma bil_ext (hx : x ∈ R.D) {v w : X 4} (h : ∀ u, (R.h x).bil v u = (R.h x).bil w u) :
    v = w := by
  funext i
  have e := h ((R.h x).inv.mv (Pi.single i 1))
  simpa [(isMetric hx).bil_inv_mv_right, dotProduct_single] using e

namespace Turn

variable {f : X 4 → X 4} {a : X 4 → ℝ}

lemma side (h : R.Turn R' f a x) : f x ∈ R'.side ↔ x ∈ R.side := by
  simp [Rim.side, h.dst, h.src, h.fact, mul_nonneg_iff_of_pos_left h.pos]

lemma inner (h : R.Turn R' f a x) : f x ∈ R'.inner ↔ x ∈ R.inner := by
  simp [Rim.inner, h.dst, h.src, h.fact, mul_pos_iff_of_pos_left h.pos]

lemma edge (h : R.Turn R' f a x) : f x ∈ R'.edge ↔ x ∈ R.edge := by
  simp [Rim.edge, h.dst, h.src, h.fact, h.pos.ne']

lemma bij (h : R.Turn R' f a x) (hx : x ∈ R.side) :
    Function.Bijective (fderiv ℝ f x) := by
  suffices i : Function.Injective (fderiv ℝ f x) from
    ⟨i, LinearMap.surjective_of_injective (f := (fderiv ℝ f x).toLinearMap) i⟩
  intro v w e
  apply bil_ext hx.1
  intro u
  apply mul_left_cancel₀ (pow_pos h.pos 2).ne'
  rw [← h.metric hx, ← h.metric hx, e]

local notation "Z" => (R'.omega ∘ f)

lemma z_reg (h : R.Turn R' f a x) : CAt 1 Z x :=
  ((R'.smooth _ h.dst).lower (by decide)).comp _ h.reg

lemma dz (h : R.Turn R' f a x) (v : X 4) :
    fderiv ℝ Z x v = fderiv ℝ R'.omega (f x) (fderiv ℝ f x v) := by
  rw [fderiv_comp _ ((R'.smooth _ h.dst).differentiableAt (by decide)) h.reg.diff1]
  rfl

lemma dz_edge (h : ∀ᶠ y in 𝓝 x, R.Turn R' f a y) (hx : x ∈ R.edge) (v : X 4) :
    fderiv ℝ Z x v = a x * fderiv ℝ R.omega x v := by
  have tx := h.self_of_nhds
  have ht : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
  have hy : Tendsto (fun t : ℝ => x+t•v) (𝓝[>] 0) (𝓝 x) := by
    simpa using (ht.smul (tendsto_const_nhds (x := v))).const_add x
  apply tendsto_nhds_unique (slope_lim tx.z_reg tendsto_const_nhds tendsto_const_nhds ht)
  have ho := (R.smooth x hx.1).lower (show 1 ≤ 2 by decide)
  apply ((tx.cont.tendsto.comp hy).mul (slope_lim ho tendsto_const_nhds
    (tendsto_const_nhds (x := v)) ht)).congr'
  filter_upwards [hy.eventually h, self_mem_nhdsWithin] with t ty ht
  simp only [Function.comp_apply, slopeAt, id_eq, (show 0 < t from ht).ne', ↓reduceIte,
    tx.fact, ty.fact, hx.2, smul_eq_mul]
  ring

lemma normal (h : ∀ᶠ y in 𝓝 x, R.Turn R' f a y) (hx : x ∈ R.edge) :
    fderiv ℝ f x (R.N x) = a x • R'.N (f x) := by
  have tx := h.self_of_nhds
  apply bil_ext tx.dst
  intro w
  obtain ⟨v, rfl⟩ := (tx.bij (edge_side hx)).2 w
  rw [tx.metric (edge_side hx), Mat.bil_smul_left, smul_eq_mul, N_bil tx.dst,
    ← tx.dz, dz_edge h hx, N_bil hx.1]
  ring

end Turn

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Rim
