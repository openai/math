module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Radial.Primitive
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads

/-!
# Running a radial sweep

Completes the sweep argument for `Pavilion`, with its real solver.
First, given a ready state and the current accuracy bounds, we check
regularity and rendering of the source of radial correction.

* Along a probe arc in the hot region we have arc control of metric
  fields; this passes to the wave gauge and its derivatives, then to the
  impulse.
* The real solver has to compute the correction, given real models of
  inputs and an available scale small compared with chamber widths.
  We give the algorithm in `Mirror`. No regularity is needed on the raw
  side. We only want the algorithm to work on the certified inputs.
* The real algorithm on a fixed spectator slice also works for
  obtaining joint lifts.

This achieves the next ready state and renders it. Then in `Visit`
we apply the short-strip analysis (see `Correction`, `Primitive`)
to show accuracy improves, allowing iteration. The strip gives us
short normal transport for controlling changes in the metric,
and enough of a dormant region on the incoming side to start the
normal integration for the gauge error as well.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Radial

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open ZoomCalc EE.Spot Ultra
open scoped Matrix

/-! ## Regularity along paths -/

variable [Zoom]

/-- Pointwise bounds for analytic operations on the hot metric and
gauge background. -/
def SoundAt (A : Mat) : Prop := Price 0 A ∧ Low 0 A.det

theorem SoundAt.det {A} (h : SoundAt A) : ExactPrice 0 A.det :=
  ⟨by simpa only [mul_zero] using h.1.detZ, h.2⟩

private theorem inv_arc [ArcTheory] {A : K → Mat} (ha : Arc A)
    (h : ∀ t ∈ delta, SoundAt (A t)) : Arc (fun t => (A t)⁻¹) :=
  ha.matrix_invZ (fun t ht => (h t ht).det.price) (h _ zero_mem_delta).2

private theorem root_arc [ElemTheory] {f : K → K} (ha : Arc f)
    (h : ∀ t ∈ delta, ExactPrice 0 (f t)) : Arc (fun t => (f t).sqrt) :=
  ha.sqrt (h _ zero_mem_delta).low fun t ht =>
    (h t ht).price.sub (h _ zero_mem_delta).price

private theorem vol_arc [ArcTheory] [ElemTheory] {f : K → K} (ha : Arc f)
    (h : ∀ t ∈ delta, ExactPrice 0 (f t)) : Arc (fun t => (K.sqrt |f t|)⁻¹) := by
  have hv : ∀ t ∈ delta, ExactPrice 0 (K.sqrt |f t|) := fun t ht => by
    simpa only [zero_div] using (h t ht).abs.sqrt (abs_nonneg _)
  refine Arc.inv (root_arc ?_ (fun t ht => (h t ht).abs))
    (fun t ht => (hv t ht).price) (hv _ zero_mem_delta).low
  simp only [← K.sqrt_sq_eq_abs]
  exact root_arc (ha.pow 2) fun t ht => by simpa only [mul_zero] using (h t ht).pow 2

private theorem kick_arc [ArcTheory] [ElemTheory] {A F : K → Mat} {c v : K → Point}
    (ha : Arc A) (hc : Arc c) (hf : Arc F) (hv : Arc v)
    (h : ∀ t ∈ delta, SoundAt (A t)) (hp : ∀ t ∈ delta, Price 0 (c t))
    (hl : Low 0 (Strip.sq (A 0) (c 0))) :
    Arc (fun t => kick (A t) (c t) (F t) (v t)) := by
  have i := inv_arc ha h
  have r : Arc (fun t => EE.raise (A t) (F t)) := (ha.mul hf).mul ha
  have s : Arc (fun t => Strip.sq (A t) (c t)) := hc.dotZ (i.mulVecZ hc)
  have p (t) (ht : t ∈ delta) : Price 0 (Strip.sq (A t) (c t)) := by
    have c := hp t ht
    exact (c.dotZ (((h t ht).1.matrix_invZ (h t ht).2).mulVec c)).mono (by simp)
  simp only [kick_eq]
  apply (s.inv p hl).smul
  refine .add (.smul (vol_arc ha.detZ (fun t ht => (h t ht).det)).neg ?_) ?_
  · exact r.sub (.smul (.mul (.const _) (.sum fun j _ => .sum fun k _ =>
      .mul (i j k) (r j k))) ha)
  · exact fun j k => .add (.mul (hc j) (hv k)) (.mul (hv j) (hc k))

/-- Control of a first jet along an individual arc. -/
structure JetArc (f : K → Point → Mat) (x : K → Point) : Prop where
  arc : Arc (fun t => f t (x t))
  dm : Arc (fun t => EE.Spot.dm (f t) (x t))
  cost : ∀ t ∈ delta, SoundAt (f t (x t))

namespace JetArc
variable [ArcTheory] {f g : K → Point → Mat} {x : K → Point}

private theorem Γ (hf : JetArc f x) : Arc (fun t => christ (f t) (x t)) :=
  fun i j k => .mul (.const _) (.sum fun m _ => .mul (inv_arc hf.arc hf.cost i m)
    (.sub (.add (hf.dm j k m) (hf.dm k j m)) (hf.dm m j k)))

theorem gauge (hf : JetArc f x) (hg : JetArc g x) :
    Arc (fun t => DeT.w (f t) (g t) (x t)) :=
  hf.arc.mulVecZ fun k => .sum fun i _ => .sum fun j _ =>
    .mul (inv_arc hf.arc hf.cost i j) (.sub (Γ hf k i j) (Γ hg k i j))

end JetArc

theorem Jet.Safe.cost {j c} (h : Safe 0 j c) : SoundAt j.g :=
  ⟨h.g.mono (by simp), h.det⟩

private theorem ray_arc [ArcTheory] [ElemTheory] {b : K → Spot} (hb : Arc b)
    (h : ∀ t ∈ delta, Belt (b t)) : Arc (fun t => ray (b t).2) := by
  have hs : Arc (fun t => space (b t).2) := fun i => hb.snd i.succ
  have ar : Arc (fun t => radius (b t).2) := root_arc (hs.dotZ hs) fun t ht => by
    change ExactPrice 0 (space (b t).2 ⬝ᵥ space (b t).2)
    rw [← radius_sq]
    simpa only [mul_zero] using (h t ht).exact.pow 2
  simp only [ray_eq]
  apply (ar.inv (fun t ht => (h t ht).exact.price) (h _ zero_mem_delta).exact.low).smul
  intro i
  cases i using Fin.cases
  · exact .const _
  · exact hs _

variable {S : Scheme} {a : Agenda} {i : ℕ} {g : Sheet}

namespace Trial
variable [ArcTheory] (T : Trial S a i g)
include T

theorem path_d {X : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
    {f : Spot → X} (hf : tracked (a.sleeves i).paths f)
    {b} (hb : b ∈ (a.sleeves i).paths) {v : K → Point} (hv : Arc v) :
    Arc (fun t => difZ (slice f (b t).1) (b t).2 (v t)) := by
  have h (t) (ht : t ∈ delta) :=
    holAt_slice (T.hol hf (T.layout.inHot b hb ht))
  apply arc_diag (fun t u => difZ (slice f (b t).1) (b t).2 (v u))
  · intro t ht
    exact hv.linear (h t ht).difZLinear
  intro u _
  refine arc_of_hasDifZ (fun t ht => (h t ht).hasDifZ _) ?_
  obtain ⟨w,hw⟩ := T.layout.fat b hb
  obtain ⟨q,hq⟩ := ZoomCalc.exists_price (v u)
  filter_upwards [eventually_high_nhdsZ (x := (0 : K)) (w-q)] with s hs
  rw [sub_zero] at hs
  have e : High w (s • v u) := (sub_add_cancel w q) ▸ hs.smul_price hq
  refine (hf _ (hw (0,s • v u) (.pair .zero e))).congr ?_
  intro t _
  change f ((b t).1 + 0, _) = _
  rw [add_zero]
  rfl

theorem along {f : Sheet} (hf : tracked (a.sleeves i).paths f)
    (hc : ∀ x ∈ (a.sleeves i).hot, SoundAt (f x))
    {b} (hb : b ∈ (a.sleeves i).paths) :
    JetArc (fun t => slice f (b t).1) (fun t => (b t).2) := by
  refine ⟨hf b hb, fun j => ?_, fun t ht => hc _ (T.layout.inHot b hb ht)⟩
  refine (T.path_d hf hb (.const (Pi.single j 1))).congr fun t ht => ?_
  dsimp only
  rw [Strip.dm_eq (holAt_slice (T.hol hf (T.layout.inHot b hb ht)))]
  rfl

omit [ArcTheory] in
theorem bg_cost (x) (hx : x ∈ (a.sleeves i).hot) : SoundAt (S.background x) :=
  ⟨T.law.bgTame.pay x hx, T.law.bgTame.det x hx⟩

theorem gap_path : tracked (a.sleeves i).paths (S.gapSheet g) := by
  intro b hb
  have bg := T.along T.law.bgArc T.bg_cost hb
  exact ((T.along T.now_path (fun _ hx => (T.safe hx).cost) hb).gauge bg).sub
    ((T.along T.seed_path (fun _ hx => (T.seed_safe hx).cost) hb).gauge bg)

theorem impulse_path [ElemTheory] : tracked (a.sleeves i).paths (S.impulse i g) := by
  intro b hb
  have h := T.layout.inHot b hb
  have hr := ray_arc (T.layout.arc b hb) (fun _ ht => T.layout.belt _ (h ht))
  have hn : Arc (S.gapN g ∘ b) := T.path_d T.gap_path hb hr
  exact kick_arc (T.now_path b hb) (T.layout.conormalArc b hb)
    (T.law.probe g T.now b hb).neg hn.neg
    (fun _ ht => (T.safe (h ht)).cost)
    (fun _ ht => T.layout.conormalPrice _ (h ht))
    (T.safe (h zero_mem_delta)).sq

end Trial

end

section

open ZoomCalc EE.Spot Ultra
open scoped Matrix

/-! ## Renderer -/

namespace Mirror

abbrev Table := MetricSlice ℝ
abbrev Vector := Loc ℝ
abbrev Board := Matrix (Fin 4) (Fin 4) ℝ

def chr (k : ℝ) (f : Table) (x : Vector) :=
  EE.christ (f x)⁻¹ (fun i => Render.difZ k f x (Pi.single i 1))

def gauge (k : ℝ) (bg f : Table) (x : Vector) :=
  f x *ᵥ DeT.trace (f x)⁻¹ (chr k f x - chr k bg x)

def gapRaw (k : ℝ) (bg f g : Table) :=
  gauge k bg g - gauge k bg f

def rayRaw (x : Vector) : Vector :=
  let y := fun i : Fin 3 => x i.succ
  (Real.sqrt (y ⬝ᵥ y))⁻¹ • Fin.cons 0 y

def kickRaw (A : Board) (c : Vector) (F : Board) (v : Vector) :=
  (c ⬝ᵥ A⁻¹ *ᵥ c)⁻¹ •
    ((-(Real.sqrt |A.det|)⁻¹) • EE.rev A A⁻¹ (EE.raise A F) + EE.sym c v)

/-- Clip the impulse and primitive: where a mask doesn't read to zero these
quantities are already small. This clipping avoids needing control on
representatives at points where the masks vanish in the zoom. -/
def clip (A : Board) := A.map fun v => max (-1) (min 1 v)

def forceRaw (k : ℝ) (take : Vector → ℝ) (c : Vector → Vector)
    (bg f g e : Table) (x : Vector) : Board :=
  take x • clip (kickRaw (g x) (c x) (- e x)
    (- Render.difZ k (gapRaw k bg f g) x (rayRaw x)))

def sideRaw (u : Bool) : ℝ := bif u then 1 else -1

def integrate (u : Bool) (put : Vector → ℝ) (f : Table) (x : Vector) : Board :=
  put x • clip (Render.intervalIntegral 0 1 (fun t =>
    t • f (x + (sideRaw u * t) • rayRaw x)))

def step (k : ℝ) (D : SceneData ℝ) (i : ℕ) (g : Table) : Table :=
  g + integrate D.upper (D.pattern i).put
    (forceRaw k (D.pattern i).take (D.pattern i).conormal D.background D.seed g (D.residual g))

def render (k : ℝ) (D : SceneData ℝ) : ℕ → Table
  | 0 => D.seed
  | i+1 => step k D i (render k D i)

def draw : Printer := fun k D => render k D D.turns

/-! ## Reading -/

variable [Zoom]

private theorem half : Reads (EE.half : K) (fun [UIdx] => (EE.half : ℝ)) := by
  simp only [EE.half, map_inv₀, map_ofNat]
  exact (.inv (.ofNat _) (by norm_num))

private theorem ray_read {x : Point} {y : Hy Vector}
    (hx : Reads x y) (h : 0 < radius x) : Reads (ray x) (rayRaw y) := by
  refine Reads.smul (.inv (.sqrt (.sum fun i _ => (hx i.succ).mul (hx i.succ))) h.ne') ?_
  intro i
  cases i using Fin.cases
  · exact .zero
  · exact hx _

private theorem kick_read {A F : Mat} {c v : Point}
    {A' F' : Hy Board} {c' v' : Hy Vector}
    (ha : Reads A A') (hc : Reads c c') (hf : Reads F F') (hv : Reads v v')
    (hd : A.det ≠ 0) (hn : Strip.sq A c ≠ 0) :
    Reads (kick A c F v) (kickRaw A' c' F' v') := by
  have h := ha.inv_mat hd
  have r : Reads (EE.raise A F) (EE.raise A' F') := (ha.mul hf).mul ha
  have hd' : K.sqrt |A.det| ≠ 0 := (K.sqrt_pos.mpr (abs_pos.mpr hd)).ne'
  unfold kickRaw
  rw [kick_eq]
  unfold Strip.sq dotProduct at *
  refine .smul (.inv (.sum fun j _ => (hc j).mul (h.mulVec hc j)) hn) ?_
  refine .add (.smul (ha.det.abs.sqrt.inv hd').neg ?_) ?_
  · unfold EE.rev EE.pair
    exact r.sub (.smul (half.mul (.sum fun j _ => .sum fun k _ => (h j k).mul (r j k))) ha)
  · exact fun j k => .add (.mul (hc j) (hv k)) (.mul (hv j) (hc k))

private theorem clip_read {m : K} {m' : Hy ℝ} {A : Mat} {A' : Hy Board}
    (hm : Reads m m') (h : m ≠ 0 → Reads A A' ∧ High 0 A) :
    Reads (m • A) (m' • clip A') := by
  by_cases hz : m = 0
  · subst m
    rw [zero_smul]
    intro i j
    refine reads_zero_iff.mpr (flat_iff.mpr fun p => ?_)
    refine ((reads_zero_iff.mp hm).lt p).mono fun h => lt_of_le_of_lt ?_ h
    change |m' * max (-1) (min 1 (A' i j))| ≤ _
    rw [abs_mul]
    apply mul_le_of_le_one_right (abs_nonneg _)
    exact abs_le.mpr ⟨le_max_left .., max_le (by norm_num) (min_le_left ..)⟩
  obtain ⟨ha,hp⟩ := h hz
  apply hm.smul
  intro i j
  have e := ((hp.apply i).apply j).abs_lt_mon
  rw [mon_zero, abs_lt] at e
  have f := Reads.max (.neg .one) (.min .one (ha i j))
  rw [min_eq_right e.2.le, max_eq_right e.1.le] at f
  exact f

/-! ## Reading the gauge -/

/-- Single scale usable for reading on discs of a specified width. -/
def ScaleOK (w : ℝ) (k : Hy ℝ) : Prop :=
  ∃ d, w ≤ d ∧ 0 < d ∧ ∃ z : K, Reads z k ∧ ExactPrice d z

theorem exists_scale (w : ℝ) : ∃ k : Hy ℝ, ScaleOK w k := by
  obtain ⟨d,hd⟩ := exists_gt (max w 0)
  exact ⟨_, d, (max_lt_iff.mp hd).1.le, (max_lt_iff.mp hd).2,
    mon d, .mon d, .mon d⟩

structure Page (w : ℝ) (U : Set Point) (f : MetricSlice K) (r : Hy Table) : Prop where
  model : ModelsOn f r U
  wide : ∀ x ∈ U, disc w x ⊆ U
  hol : ∀ x ∈ U, Hol f (disc w x)
  det : ∀ x ∈ U, (f x).det ≠ 0

section
variable [ArcTheory] [TransferTheory] [FilterTheory]
variable {w : ℝ} {k : Hy ℝ} {U : Set Point}
variable {bg f g : MetricSlice K} {b r s : Hy Table}

private theorem Page.christ (h : Page w U f r) (hk : ScaleOK w k) :
    ModelsOn (christ f) (chr k r) U := by
  intro x hx y hy
  have i := (h.model hx hy).inv_mat (h.det x hx)
  have d : Reads (dm f x) (fun j => Render.difZ k r y (Pi.single j 1)) := by
    obtain ⟨a,haw,ha,z,hk,hp⟩ := hk
    rw [Strip.dm_eq ⟨_, h.hol x hx⟩]
    intro j
    refine (h.model.mono (h.wide x hx)).render_difZ (h.hol x hx) hk hp ha haw hy ?_
    intro i
    simp only [Pi.single_apply]
    split
    · exact .one
    · exact .zero
  unfold chr EE.Spot.christ EE.christ
  exact fun j l n => half.mul (.sum fun p _ => (i j p).mul
    (((d l n p).add (d n l p)).sub (d p l n)))

theorem Page.models_gauge (h : Page w U f r) (hb : Page w U bg b)
    (hk : ScaleOK w k) :
    ModelsOn (DeT.w f bg) (gauge k b r) U := by
  intro x hx y hy
  have i := (h.model hx hy).inv_mat (h.det x hx)
  have c := h.christ hk hx hy
  have d := hb.christ hk hx hy
  unfold gauge DeT.w DeT.trace
  exact (h.model hx hy).mulVec fun j => .sum fun l _ => .sum fun n _ =>
    (i l n).mul ((c j l n).sub (d j l n))

end

end Mirror

variable [Zoom] {S : Scheme} {a : Agenda} {i : ℕ} {g : Sheet}

/-- Slice of hot sleeve. -/
def page (a : Agenda) (i : ℕ) (v : K) :=
  {x | (v,x) ∈ (a.sleeves i).hot}

theorem add_disc_right (v : K) (x : Point) (w : ℝ) :
    Set.MapsTo (fun y => (v,y)) (disc w x) (disc w (v,x)) := by
  rw [disc_prod]
  exact fun y hy => ⟨by simp, hy⟩

theorem hol_slice {X : Type} [Arcs X] {f : Spot → X} {v : K} {x : Point} {w : ℝ}
    (h : Hol f (disc w (v,x))) : Hol (slice f v) (disc w x) :=
  h.comp (.pair (.const _) .id) (add_disc_right ..)

namespace Trial
open Mirror

variable (T : Trial S a i g) {j : ℕ} {g' : Sheet}
variable {v : K} {k : Hy ℝ} {b r s : Hy Table}
include T

theorem wide (v : K) (x : Point) (hx : x ∈ page a i v) :
    disc a.scale.width x ⊆ page a i v :=
  fun _ hy => T.layout.stable (v,x) hx (add_disc_right v x _ hy)

private theorem ready_page (hg : Ready S a j g')
    (h : ModelsOn (slice g' v) r Set.univ) :
    Page a.scale.width (page a i v) (slice g' v) r :=
  ⟨h.mono (Set.subset_univ _), T.wide v, fun _ _ => hol_slice (hg.broad.hol _),
    fun _ hx => (T.safe_of_ready hg hx).det.ne_zero⟩

variable [ArcTheory] [TransferTheory] [FilterTheory]

private theorem gap_reads (hg : Ready S a j g')
    (hk : ScaleOK a.scale.width k)
    (hb : ModelsOn (slice S.background v) b (page a i v))
    (hf : ModelsOn (slice S.seed v) r Set.univ)
    (h : ModelsOn (slice g' v) s Set.univ) :
    ModelsOn (S.gap g' v) (gapRaw k b r s) (page a i v) := by
  have bg : Page a.scale.width (page a i v) (slice S.background v) b :=
    ⟨hb, T.wide v, fun _ hx => hol_slice (T.hol T.law.bgArc hx),
      fun _ hx => (T.bg_cost _ hx).2.ne_zero⟩
  intro x hx y hy
  exact ((T.ready_page hg h).models_gauge bg hk hx hy).sub
    ((T.ready_page T.laws.ready hf).models_gauge bg hk hx hy)

theorem gap_lifts (hg : Ready S a j g') (v : K) :
    LiftsOn (S.gap g' v) (page a i v) := by
  obtain ⟨k,hk⟩ := exists_scale a.scale.width
  obtain ⟨b,hb⟩ := T.law.bgLift.comp (.pair (.const v) .id)
    (show Set.MapsTo _ (page a i v) _ from fun _ hx => hx)
  obtain ⟨r,hr⟩ := T.laws.ready.broad.lifts.comp (.pair (.const v) .id)
    (U := Set.univ) (fun _ _ => trivial)
  obtain ⟨s,hs⟩ := hg.broad.lifts.comp (.pair (.const v) .id)
    (U := Set.univ) (fun _ _ => trivial)
  exact ⟨_, T.gap_reads hg hk hb hr hs⟩

variable [Cal.ZoomTheory] [ElemTheory]

theorem force_reads (hk : ScaleOK a.scale.width k)
    (hb : ModelsOn (slice S.background v) b (page a i v))
    (hf : ModelsOn (slice S.seed v) r Set.univ)
    (h : ModelsOn (slice g v) s Set.univ)
    {take : Hy (Mirror.Vector → ℝ)}
    (ht : ModelsOn (slice (S.pattern i).take v) take Set.univ)
    {c : Hy (Mirror.Vector → Mirror.Vector)}
    (hc : ModelsOn (slice (S.pattern i).conormal v) c (page a i v))
    {e : Hy Table} (he : ModelsOn (slice (S.error g) v) e (page a i v)) :
    ModelsOn (slice (S.force i g) v) (forceRaw k take c b r s e) Set.univ := by
  have gap := T.gap_reads T.now hk hb hf h
  intro x _ y hy
  unfold slice Scheme.force forceRaw
  apply clip_read (ht trivial hy)
  intro hn
  have hx := T.layout.takeSupp _ hn
  refine ⟨?_, (T.impulse_price hx).high (T.start.trans_le T.payments)⟩
  obtain ⟨d,hdw,hd,z,hz,hp⟩ := hk
  exact kick_read (h trivial hy) (hc hx hy) (he hx hy).neg
    ((gap.mono (T.wide v x hx)).render_difZ (hol_slice (T.hol T.gap_path hx))
      hz hp hd hdw hy (ray_read hy (T.layout.belt _ hx).pos)).neg
    (T.safe hx).det.ne_zero (T.safe hx).sq.ne_zero

theorem force_lifts : Lifts (S.force i g) := by
  obtain ⟨k,hk⟩ := exists_scale a.scale.width
  obtain ⟨b,hb⟩ := T.law.bgLift
  obtain ⟨f,hf⟩ := T.laws.ready.broad.lifts
  obtain ⟨now,h⟩ := T.now.broad.lifts
  obtain ⟨take,ht⟩ := T.layout.take.lifts
  obtain ⟨c,hc⟩ := T.layout.conormalLift
  obtain ⟨e,he⟩ := T.law.lift g T.now
  let draw : Hy (ℝ → Table) := fun v =>
    forceRaw k (fun y => take (v,y)) (fun y => c (v,y))
      (fun y => b (v,y)) (fun y => f (v,y)) (fun y => now (v,y)) (fun y => e (v,y))
  refine ⟨fun z => draw z.1 z.2, ?_⟩
  intro x _ y hy
  have hm : ModelsOn (slice (S.force i g) x.1) (draw y.1) Set.univ := by
    apply T.force_reads hk
    · exact fun _ hx _ hz => hb hx (hy.fst.pair hz)
    · exact fun _ _ _ hz => hf trivial (hy.fst.pair hz)
    · exact fun _ _ _ hz => h trivial (hy.fst.pair hz)
    · exact fun _ _ _ hz => ht trivial (hy.fst.pair hz)
    · exact fun _ hx _ hz => hc hx (hy.fst.pair hz)
    · exact fun _ hx _ hz => he hx (hy.fst.pair hz)
  exact hm trivial hy.snd

/-- Regularity of the source, finishing the ready-state update. -/
theorem day : Day S a i g := by
  have zero (x : Spot) (hx : (S.pattern i).take x = 0) : S.force i g x = 0 := by
    rw [Scheme.force, hx, zero_smul]
  have off (x) (hx : x ∉ (a.sleeves i).hot) :=
    zero x (not_ne_iff.mp (mt (T.layout.takeSupp x) hx))
  refine ⟨T, T.laws.scale.width, ⟨T.force_lifts, ?_⟩,
    fun x hx => off x (mt (T.layout.belt x) hx), zero,
    fun b hb ht => ht.smul (T.impulse_path b hb)⟩
  intro x
  by_cases hx : x ∈ (a.sleeves i).hot
  · exact (T.layout.take.hol x).smul (T.hol T.impulse_path hx)
  · exact (Hol.const 0).congr fun y hy => (off y fun h =>
      hx (T.layout.stable y h (by rw [disc_eq hy]; simp))).symm

end Trial

/-! ## Printing the update -/

namespace Mirror

private theorem side_read {u : Bool} {u' : Hy Bool} (h : Ev (u' = u)) :
    Reads (side u) (sideRaw u') := by
  have r : Reads (side u) (sideRaw u) := by
    cases u
    · exact .neg .one
    · exact .one
  exact r.congr (h.mono fun e => congrArg sideRaw e.symm)

variable [ArcTheory] [TransferTheory] [FilterTheory]
variable [Cal.ZoomTheory] [ElemTheory] [IntegrationTheory] [GenericAPI.BoundTheory]
variable [RenderIntegrationTheory] {k : Hy ℝ} {v : K} {D : Hy (SceneData ℝ)}

theorem step_read (T : Trial S a i g) (hk : ScaleOK a.scale.width k)
    (h : ModelsData S a v D)
    {r : Hy Table} (hg : ModelsOn (slice g v) r Set.univ) :
    ModelsOn (slice (g + S.patchAt i g) v) (step k D i r) Set.univ := by
  have mf := T.force_reads hk (h.background i T.turn) h.seed hg
    (h.take i T.turn) (h.conormal i T.turn) (h.residual i T.turn g T.now r hg)
  intro x _ y hy
  unfold step integrate slice Scheme.patchAt patch
  apply (hg trivial hy).add
  refine clip_read (h.put i T.turn trivial hy) fun hz => ?_
  refine ⟨?_, (double_price _ T.force_lifts T.force_price _).high
    (T.start.trans_le T.payments)⟩
  have hr := ray_read hy (T.layout.putSupp _ hz).pos
  unfold double SceneData.double
  exact render_boxZ_k .zero .one fun _ _ _ ht =>
    ht.smul (mf trivial (hy.add (((side_read h.upper).mul ht).smul hr)))

theorem renders (trial : ∀ i, i < S.turns → Trial S a i (S.run i))
    (hk : ScaleOK a.scale.width k) (h : ModelsData S a v D) (j) (hj : j ≤ S.turns) :
    ModelsOn (slice (S.run j) v) (render k D j) Set.univ := by
  induction j with
  | zero => exact h.seed
  | succ i ih =>
    rw [Scheme.run_next]
    exact step_read (trial i hj) hk h (ih (by omega))

theorem draws (hs : SweepLaw S a)
    (trial : ∀ i, i < S.turns → Trial S a i (S.run i))
    (h : ModelsData S a v D)
    {κ : K} (hk : Reads κ k) (hp : 0 < κ) (hc : High a.scale.width κ) :
    ModelsOn (slice S.output v) (draw k D) Set.univ := by
  obtain ⟨d,hd⟩ := exists_exact hp.ne'
  have hdw := hc.lt hd.low
  have hw : ScaleOK a.scale.width k :=
    ⟨d, hdw.le, hs.scale.width.trans_lt hdw, κ, hk, hd⟩
  intro x hx y hy
  exact (renders trial hw h S.turns le_rfl hx hy).congr
    (h.turns.mono fun e => by simp only [draw, e])

end Mirror
end

section

open ZoomCalc EE.Spot Filter
open scoped Matrix

variable [Zoom]

/-! ## The sweep on a short strip

Annotate a sweep day by one of its short strips. We use the
divergence law to recover small flux for the residual. We target
the negative residual and the negative old normal derivative of
the gauge gap, and the double primitive achieves the corresponding
impulse. Now the short-strip analysis applies to improve the
Einstein density, and also the gauge.
-/

section
variable {S : Scheme}

theorem gap_zero {v : K} {x : Point} {g : Sheet}
    (h : slice g v =ᶠ[nhdsZ x] slice S.seed v) :
    S.gap g v =ᶠ[nhdsZ x] 0 := by
  refine (eventually_eventually_nhdsZ h).mono fun y hy => ?_
  have m : dm (slice g v) y = dm (slice S.seed v) y := by
    funext i j k
    exact difZ_congr (hy.mono fun z hz => congrArg (fun M => M j k) hz) _
  rw [Scheme.gap, gaugeGap, Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
  unfold DeT.w christ
  rw [m, of_eventually_nhdsZ hy]

theorem dv_zero {x : Point} {f : Point → Point} (h : f =ᶠ[nhdsZ x] 0) :
    dv f x = 0 := by
  funext i j
  exact (difZ_congr (h.mono fun _ hy => congrFun hy j) _).trans (difZ_const ..)

theorem Ready.nice [Cal.ZoomTheory] {g : Sheet} {a i} (h : Ready S a i g) (v x) :
    Cal.niceM (slice g v) x :=
  Cal.niceM_zoom.mpr ⟨_, hol_slice (h.broad.hol _)⟩

end

theorem dm_zero {x : Point} {f : MetricSlice K} (h : f =ᶠ[nhdsZ x] 0) :
    dm f x = 0 := by
  funext i j k
  exact (difZ_congr (h.mono fun _ hy => congrArg (fun m => m j k) hy) _).trans (difZ_const ..)

theorem ddm_zero {x : Point} {f : MetricSlice K} (h : f =ᶠ[nhdsZ x] 0) :
    ddm f x = 0 :=
  funext fun i => funext fun j =>
    congrFun (dm_zero ((eventually_eventually_nhdsZ h).mono fun _ hy =>
      congrFun (dm_zero hy) j)) i

structure Visit (S : Scheme) (a : Agenda) (i : ℕ) (g : Sheet) (v : K) (s : Strip)
    : Prop extends Day S a i g where
  mem : s ∈ (a.sleeves i).strips v

variable {S : Scheme} {a : Agenda} {i : ℕ} {g : Sheet}

namespace Visit

variable {v : K} {s : Strip} (d : Visit S a i g v s) {x : Point}
include d

local notation "P" => a.scale.price i
local notation "E" => slice (S.error g) v
local notation "G" => slice g v
local notation "Gap" => S.gap g v
local notation "B" => slice S.background v
local notation "J" => slice (S.patchAt i g) v
local notation "Gnext" => g + S.patchAt i g
local notation "GapNext" => S.gap (Gnext) v

theorem fit : StripFits a.scale (a.stage i) (a.sleeves i) S.upper (S.pattern i) v s :=
  d.layout.fits v s d.mem

theorem hot (hx : x ∈ s.zone) : (v,x) ∈ (a.sleeves i).hot :=
  d.fit.hot x hx

theorem large : 1000 * s.fee ≤ P := by
  rw [d.fit.fee]
  price [d.payments, d.laws.scale.start, d.laws.scale.width, d.laws.scale.fee]

theorem cold (hx : x ∈ s.zone) (h : (v,x) ∈ (a.stage i).cold) :
    Price (P + 100000*s.fee) (E x) := by
  rw [d.fit.fee]
  exact (d.laws.cold i d.turn.le g d.now _ h
    (d.layout.hotZone (d.hot hx))).mono (add_le_add (min_le_left ..) le_rfl)

theorem residual_reg : s.Reg E where
  hol _ hU _ hb hm := d.law.probe g d.now _ (d.fit.path hU hb hm)
  lifts := (d.law.lift g d.now).comp (.pair (.const _) .id) fun _ hx => d.hot hx
  pays := ⟨_, fun _ hx => d.residual_price (d.hot hx)⟩

theorem inlet (hx : x ∈ s.inlet) : J =ᶠ[nhdsZ x] 0 :=
  (show ∀ᶠ _y in nhdsZ x, _ from d.fit.quiet x hx).mono fun _ hy => d.source.zero hy

theorem gap_inlet (hx : x ∈ s.inlet) : GapNext =ᶠ[nhdsZ x] 0 := by
  apply gap_zero
  have now : G =ᶠ[nhdsZ x] slice S.seed v := d.now.cold _ _ (d.fit.cold x hx)
  exact ((d.inlet hx).and now).mono fun y hy => by
    change G y + J y = _
    rw [hy.1, Pi.zero_apply, add_zero, hy.2]

theorem background : MildOn s.fee s.base s.zone B :=
  ⟨fun _ hx => Cal.niceM_zoom.mpr ⟨_, hol_slice (d.hol d.law.bgArc (d.hot hx))⟩,
    fun _ hx => (d.bg_cost _ (d.hot hx)).1.mono (by price [d.fit.short.fee]),
    fun _ hx => (d.bg_cost _ (d.hot hx)).2.mono d.fit.short.fee.le,
    d.law.bgTame.pay_d v s d.mem, d.law.bgTame.pay_dd v s d.mem⟩

variable [Cal.ZoomTheory] [ArcTheory]

theorem sound {j} {g' : Sheet} (hg : Ready S a j g') : s.Sound (slice g' v) := by
  have sf x (hx : x ∈ s.zone) := d.safe_of_ready hg (d.hot hx)
  have l (x : Point) := Strip.cauchy ((hol_slice (hg.broad.hol (v,x))).sub
    (hol_slice (d.laws.ready.broad.hol _))) (fun _ _ => hg.close _)
  have len : 2 * a.scale.width ≤ a.scale.start := by
    price [d.laws.scale.start, d.laws.scale.width, d.laws.scale.fee]
  have b := d.fit.short.base
  refine ⟨fun _ _ => hg.nice v _, fun _ _ => hg.symm _,
    fun x hx => (sf x hx).det.mono d.fit.short.fee.le,
    fun x hx => by rw [d.fit.c _ hx]; exact (sf x hx).sq.mono d.fit.short.fee.le,
    fun x hx => (sf x hx).g.mono (by price [d.fit.short.fee]),
    ?_, ?_⟩
  · intro x hx
    have e := (l x).1
    rw [dm_sub (hg.nice v x) (d.laws.ready.nice v x)] at e
    rw [← sub_add_cancel (dm (slice g' v) x) (dm (slice S.seed v) x)]
    exact (e.mono (by price [len,b,d.laws.scale.width])).add
      (d.law.seedTame.pay_d v s d.mem x hx)
  · intro x hx
    have e := (l x).2
    rw [ddm_sub (hg.nice v x) (d.laws.ready.nice v x)] at e
    rw [← sub_add_cancel (ddm (slice g' v) x) (ddm (slice S.seed v) x)]
    exact (e.mono (by price [len,b])).add (d.law.seedTame.pay_dd v s d.mem x hx)

variable [ElemTheory] [IntegrationTheory]

theorem target : s.Target P (-E) (- s.N Gap) := by
  have sy : s.SymmOn E := fun _ hx => d.law.symm g d.now _ (d.hot hx)
  have hp : s.Pays P E := fun _ hx => d.residual_price (d.hot hx)
  have flux := d.fit.short.flux_improves ((d.sound d.now).pay_christ d.fit.short)
    sy d.residual_reg hp
    (fun _ hx => (d.law.divergence g d.now d.acc _ _ (d.hot hx)).mono
      (by price [d.fit.short.base]))
    (fun x hx => by
      have hz := d.fit.short.inlet hx
      exact ((d.cold hz (d.fit.cold x hx)).mulVec (d.fit.short.pay_c x hz)).mono
        (by price [d.fit.short.fee]))
  refine ⟨fun x hx => (sy x hx).neg, fun x hx => (hp x hx).neg, ?_, ?_⟩
  · intro x hx
    rw [Pi.neg_apply, Strip.N, d.fit.n x hx]
    exact (d.gapN_price (d.hot hx)).neg
  · intro x hx
    rw [Strip.flux, Pi.neg_apply, Matrix.neg_mulVec]
    exact (flux x hx).neg

variable [GenericAPI.BoundTheory]

theorem patch_reg : s.Reg J where
  hol _ hU _ hb hm := d.source.arc (d.fit.reachable hU hb hm)
  lifts := d.uniform.lifts.comp (.pair (.const v) .id) fun _ _ => trivial
  pays := ⟨_, fun _ _ => d.small_patch _⟩

theorem primitive : s.Primitive P (s.impulse G (-E) (- s.N Gap)) J := by
  refine ⟨fun _ _ => d.toTrial.patch_symm _, d.patch_reg, ?_,
    fun x hx => by rw [of_eventually_nhdsZ (d.inlet hx)]; exact .zero,
    fun x hx => by rw [dm_zero (d.inlet hx)]; exact .zero,
    fun _ _ x hx => by dsimp only; rw [ddm_zero (d.inlet hx)]; simp⟩
  intro x hx
  have nn : s.N (s.N J) x = S.force i g (v,x) :=
    d.source.nn S.upper s v (fun _ h => ⟨_, d.fit.short.disc h⟩)
      (fun _ h => d.layout.belt _ (d.hot h)) d.fit.n d.fit.puts x hx
  have k : s.impulse G (-E) (- s.N Gap) x = S.impulse i g (v,x) := by
    rw [Strip.impulse, Pi.neg_apply, Pi.neg_apply, Strip.N, d.fit.n x hx, d.fit.c x hx]
    rfl
  rw [Pi.sub_apply, nn, k, Scheme.force]
  rcases d.fit.takes x hx with e | e
  · rw [e, one_smul, sub_self]
    exact .zero
  have h : Price (P + 100000*s.fee) (S.impulse i g (v,x)) := by
    have z : S.gapN g (v,x) = 0 :=
      (difZ_congr (gap_zero (d.now.cold _ _ e)) _).trans (difZ_const ..)
    rw [Scheme.impulse, z, neg_zero]
    exact ((d.safe (d.hot hx)).strike (d.cold hx e).neg .zero).mono (by price [])
  exact (((d.layout.takePrice _).smul h).mono (by price [d.fit.short.fee])).sub
    (h.mono (by price [d.fit.short.fee]))

variable [TransferTheory] [FilterTheory]

theorem gap_reg : s.Reg GapNext where
  lifts := (d.gap_lifts d.ready v).mono fun _ hx => d.hot hx
  pays := by
    refine ⟨-s.base - 19*s.fee, fun x hx => ?_⟩
    have tb := (Strip.tame d.fit.short d.background hx).refl 0
    exact ((Strip.tame d.fit.short (d.sound d.ready).mild hx).refl 0 |>.w tb).left.sub
      ((Strip.tame d.fit.short (d.sound d.laws.ready).mild hx).refl 0 |>.w tb).left
  hol U hU b hb hm := by
    have p := d.fit.path hU hb hm
    have bg := d.along d.law.bgArc d.bg_cost p
    have seed := d.along d.seed_path (fun _ hx => (d.seed_safe hx).cost) p
    have now := d.along d.now_path (fun _ hx => (d.safe hx).cost) p
    have next : JetArc (fun _ => G + J) b := by
      refine ⟨now.arc.add (d.patch_reg.hol U hU hb hm), ?_, fun t ht =>
        (d.safe_of_ready d.ready (d.layout.inHot _ p ht)).cost⟩
      have dmJ := (d.patch_reg.dm d.fit.short).hol U hU hb hm
      exact (now.dm.add dmJ).congr fun t ht =>
        (dm_add (d.now.nice v _) (d.patch_reg.nice d.fit.short
          (d.fit.short.boxes _ hU (hm ht)))).symm
    exact (next.gauge bg).sub (seed.gauge bg)

theorem gap_n : s.Pays (P+5000*s.fee) (s.N GapNext) := by
  intro x hx
  have h := d.primitive.gauge d.fit.short (d.sound d.now) d.target d.large d.background x hx
  have e : DeT.w (G + J) B - DeT.w G B = GapNext - Gap :=
    (sub_sub_sub_cancel_right _ _ (DeT.w (slice S.seed v) B)).symm
  have old : HolAt Gap x := ⟨_, hol_slice (d.hol d.gap_path (d.hot hx))⟩
  rw [e, sub_neg_eq_add, Pi.add_apply, Strip.N, Pi.sub_def,
    (d.gap_reg.atZ d.fit.short hx).difZ_sub old, Strip.N,
    sub_add_cancel] at h
  exact h

theorem gauge : s.Pays (P+s.fee) GapNext := by
  refine d.fit.short.integrate d.gap_reg
    (fun x hx => by rw [of_eventually_nhdsZ (d.gap_inlet hx)]; exact .zero)
    (fun x hx => (d.gap_n x hx).mono ?_)
  unfold Strip.gain
  price [d.fit.short.fee, d.fit.short.len, d.fit.short.base]

theorem gauge_d : s.Pays (P+s.fee) (dv GapNext) := by
  have hi i : s.AtInlet (P+s.fee) (Cal.D i GapNext) := by
    intro x hx
    have e : Cal.D i GapNext x = 0 :=
      (difZ_congr (d.gap_inlet hx) _).trans (difZ_const ..)
    rw [e]
    exact .zero
  have hp := d.fit.short.grad d.gap_reg d.gap_n (by price [d.fit.short.fee]) hi
  intro x hx
  rw [Strip.dv_eq (d.gap_reg.atZ d.fit.short hx)]
  exact price_pi_iff.mpr fun i => hp i x hx

theorem density :
    s.Pays (P+s.fee) (ein a.scale.Λ (G+J) - ein a.scale.Λ G - (-E)) :=
  (d.primitive.success d.fit.short (d.sound d.now) d.target d.large
    (d.laws.scale.cosmological.mono (by price [d.fit.short.fee]))).accuracy

end Visit

theorem Scale.price_add (s : Scale) (hp : 0 ≤ s.fee) (i : ℕ) :
    s.price (i+1) ≤ s.price i + s.fee := by
  unfold price
  push_cast
  price [hp]

variable [ArcTheory] [TransferTheory] [FilterTheory] [Cal.ZoomTheory]
variable [ElemTheory] [IntegrationTheory] [GenericAPI.BoundTheory]

theorem Visit.improve {v s} (d : Visit S a i g v s)
    {x} (hx : x ∈ s.zone) (hn : (v,x) ∈ (a.stage (i+1)).zone) :
    let g' := g + S.patchAt i g
    let p := a.scale.price (i+1)
    Price p (S.error g' (v,x)) ∧ Price p (S.gap g' v x) ∧ Price p (dv (S.gap g' v) x) := by
  intro g' p
  have hp : p ≤ a.scale.price i + s.fee := by
    rw [d.fit.fee]; exact a.scale.price_add d.laws.scale.fee.le _
  refine ⟨?_, (d.gauge x hx).mono hp, (d.gauge_d x hx).mono hp⟩
  have hsmall : small (a.scale.price i) (g' - g) := by
    rw [show g' - g = S.patchAt i g from add_sub_cancel_left ..]
    exact d.small_patch
  have h := d.law.gain g g' d.now d.ready hsmall (v,x) hn (d.hot hx)
  rw [Scheme.load, Scheme.load] at h
  rw [show S.error g' (v,x) =
    (S.error g' (v,x) - ein a.scale.Λ (slice g' v) x -
      (S.error g (v,x) - ein a.scale.Λ (slice g v) x)) +
    (ein a.scale.Λ (slice g' v) x - ein a.scale.Λ (slice g v) x - -S.error g (v,x)) by abel]
  exact h.add ((d.density x hx).mono hp)

/-- Improvement after one correction. -/
theorem Day.update (d : Day S a i g) :
    Accurate S (a.stage (i+1)).zone (a.scale.price (i+1)) (g + S.patchAt i g) := by
  let g' := g + S.patchAt i g
  let p := a.scale.price (i+1)
  have each v x (hx : (v,x) ∈ (a.stage (i+1)).zone) :
      Price p (S.error g' (v,x)) ∧ Price p (S.gap g' v x) ∧ Price p (dv (S.gap g' v) x) := by
    rcases d.layout.cover v x hx with h|⟨s,hs,hy⟩
    · have z : S.gap g' v =ᶠ[nhdsZ x] 0 := gap_zero (d.ready.cold v x h)
      rw [eq_of_eventuallyEq_nhdsZ z, dv_zero z]
      have hp : p ≤ a.scale.goal := min_le_left ..
      exact ⟨(d.laws.cold _ d.turn g' d.ready (v,x) h hx).mono
        (by price [hp,d.laws.scale.fee]), .zero, .zero⟩
    · exact Visit.improve ⟨d,hs⟩ hy hx
  exact ⟨fun y hy => (each y.1 y.2 hy).1, fun v x hx => (each v x hx).2.1,
    fun v x hx => (each v x hx).2.2⟩

theorem SweepLaw.run (h : SweepLaw S a) (i) (hi : i ≤ S.turns) :
    Ready S a i (S.run i) ∧ Accurate S (a.stage i).zone (a.scale.price i) (S.run i) := by
  induction i with
  | zero =>
    change _ ∧ Accurate _ _ _ S.seed
    rw [show a.scale.price 0 = a.scale.start by simp [Scale.price, h.scale.goal]]
    refine ⟨h.ready, h.starts, fun v x _ => ?_, fun v x _ => ?_⟩
    · rw [Scheme.gap, gaugeGap, sub_self]
      exact .zero
    · rw [dv_zero (gap_zero .rfl)]
      exact .zero
  | succ i ih =>
    have ⟨r,s⟩ := ih (by omega)
    have t : Trial S a i (S.run i) := ⟨h,hi,r,s⟩
    rw [Scheme.run_next]
    exact ⟨t.day.ready, t.day.update⟩

end

section
open ZoomCalc

theorem campaign [ArcTheory] [TransferTheory] [FilterTheory] [Cal.ZoomTheory]
    [ElemTheory] [IntegrationTheory] [GenericAPI.BoundTheory] [RenderIntegrationTheory] :
    Pavilion where
  run_success _ _ h := h.run
  sweep S a h := by
    have e : a.scale.price S.turns = a.scale.goal := min_eq_left h.scale.ends
    rw [← e]
    exact h.run _ le_rfl
  prints := by
    apply Classical.epsilon_spec
    refine ⟨Mirror.draw, ?_⟩
    intro _ S a h v D hd k κ
    refine Mirror.draws h (fun i hi => ?_) hd
    obtain ⟨r,s⟩ := h.run i hi.le
    exact ⟨h,hi,r,s⟩
  strip_compare hs _ _ _ hb hf hg hr _ hΛ _ he hq :=
    Strip.compare hs hb hf hg hr hΛ he hq
  disc_compare hw _ hc := Strip.disc_compare hw hc

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Room.Radial.campaign

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Radial
