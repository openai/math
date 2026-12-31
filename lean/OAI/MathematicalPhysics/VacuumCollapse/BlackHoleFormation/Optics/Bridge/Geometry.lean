module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.BridgeCore
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Bridge.Liouville
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Cyl.ArrivalAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps

/-!
# Geometry of the lens

We verify `CoreAPI` using arrival geometry (`Cyl.API`), smooth shooting
(`RayAPI`), and a local contact geometry computation (`Liouville`).
See also `Proof` (families and spherical seed).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false

@[expose] public section
noncomputable section
section
namespace Optics.Bridge
open SmoothBranching

open Set Filter Topology Kerr
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-!
## Local lens fields near rays

Regularity, contact identity and convergence where the shooting succeeds.
-/

section Shooting

lemma unit (z : sph 2) : rad (sph.incl z) = 1 := rad_eq_one.mpr z.2

lemma unit_param (s : Bool) (a : V 2) : rad (sph.param s a) = 1 :=
  rad_eq_one.mpr (sph.param_unit s a)

def Y (c : Cyl) (t : Bool) (q : Phase) := (c.shot t q).1.2

def slope (c : Cyl) (t : Bool) (q : Phase) := (c.shot t q).2.2

def weight (c : Cyl) (t : Bool) (q : Phase) := (c.shot t q).2.1

/-- Successful ray launch arriving within target chart t. -/
structure Live (c : Cyl) (M : ℕ) (t : Bool) (q : Phase) : Prop where
  good : c.Good 6 M
  out : c.Outflow
  hit : c.Hit q
  denom : sph.denom t (c.hit q) ≠ 0

variable {c : Cyl} {M : ℕ} {t : Bool} {q : Phase} [RayAPI]

namespace Live

lemma spec (h : Live c M t q) : c.ShootSpec q (c.shoot q) :=
  RayAPI.spec h.good (c.shoot_spec h.hit)

lemma smooth (h : Live c M t q) : c.ShootAt 6 q :=
  RayAPI.smooth h.good h.out h.hit

lemma eventually (h : Live c M t q) : ∀ᶠ p in 𝓝 q, Live c M t p := by
  have S := h.smooth
  filter_upwards [S.lives, S.hit.continuousAt.eventually
    ((sph.contDiff_denom t 1).continuous.continuousAt.eventually_ne h.denom)]
    with p hp hd
  exact ⟨h.good, h.out, hp, hd⟩

lemma shot (h : Live c M t q) : ContDiffAt ℝ 5 (c.shot t) q :=
  h.smooth.shot t h.denom

lemma identity (h : Live c M t q) (v : Phase) :
    weight c t q * (fderiv ℝ c.time q v - slope c t q ⬝ᵥ fderiv ℝ (Y c t) q v) = q.2 ⬝ᵥ v.1 := by
  have hh := ((h.shot.differentiableAt (by decide)).hasFDerivAt).fst
  change weight c t q * (fderiv ℝ (fun p => (c.shot t p).1.1) q v -
    slope c t q ⬝ᵥ fderiv ℝ (fun p => (c.shot t p).1.2) q v) = _
  rw [hh.fst.fderiv, hh.snd.fderiv]
  exact h.smooth.contact t h.denom v

lemma contact (h : Live c M t q) :
    ContactAt (Y c t) c.time (slope c t) (weight c t) q :=
  ⟨h.shot.fst.snd.of_le (by decide), h.shot.fst.fst.of_le (by decide),
   h.shot.snd.snd.of_le (by decide), h.shot.snd.fst.of_le (by decide),
   h.spec.weight_pos t, h.eventually.mono fun _ h' => h'.identity⟩

end Live

variable {f : V 3 → ℝ}

lemma hit_eq (g : c.Good 6 M) {z : sph 2} (h : c.Hit (launch f (sph.incl z))) :
    sph.incl ((c.lens f).hit z) = c.hit (launch f (sph.incl z)) := by
  dsimp only [Cyl.lens]
  rw [dite_eq_left (rad_eq_one.mp (RayAPI.spec g (c.shoot_spec h)).unit)]
  rfl

lemma X_eq {s : Bool} {a : V 2} (g : c.Good 6 M) (h : c.Hit (launch f (sph.param s a))) :
    (c.lens f).X s t a = Y c t (launch f (sph.param s a)) :=
  congrArg (sph.proj t) (hit_eq g (z := (sph.stereo s).symm a) h)

end Shooting

/-!
## Winning sources, successful launches and active slopes

A winning ray can be normalized at its source, and then agrees with the
forward shot. This lets us identify the lens fields. For each label, we get a
bijection from winning sources to active covectors.
-/

section Winners

def cut (c : Cyl) (f : V 3 → ℝ) (y : sph 2) :=
  c.cut (c.cap f) 0 (sph.incl y)

def point (c : Cyl) (f : V 3 → ℝ) (y : sph 2) :=
  c.face 0 (cut c f y) (sph.incl y)

def ray (c : Cyl) (f : V 3 → ℝ) (z : sph 2) :=
  c.shoot (launch f (sph.incl z))

def cov (c : Cyl) (f : V 3 → ℝ) (z : sph 2) :=
  c.endCov (ray c f z)

variable {c : Cyl} {f : V 3 → ℝ} {M : ℕ} {y z z' : sph 2} {r r' : Ray} {q : Phase}

lemma src (h : c.Launched q r) : r.src = tx 0 q.1 := by
  rw [Ray.src, Ray.pos, h.a, h.start]

variable [Cyl.API] (g : c.HasLens f M)
include g

lemma source : c.Source (c.cap f) := g.edge.source g.good

lemma front (y) : c.Front (c.cap f) (point c f y) :=
  (g.full _ g.edge.time _ (unit y)).front g.good (source g) g.edge.time (unit y)

lemma cut_mem (y) : cut c f y ∈ c.times := (front g y).mem.1

lemma label_point (y) : c.label 0 (point c f y) = sph.incl y :=
  g.good.label_face g.edge.time (cut_mem g y) (unit y)

lemma point_eq {Q} (h : c.Front (c.cap f) Q) (hy : c.label 0 Q = sph.incl y) :
    point c f y = Q := by
  rw [point, cut, ← hy, h.cut_label g.good (source g) g.edge.time]
  exact g.good.face_label g.edge.time h.mem h.x_eq

lemma point_exists {Q} (h : c.Front (c.cap f) Q) : ∃ y, point c f y = Q :=
  ⟨⟨_, rad_eq_one.mp (g.good.rad_label h.mem)⟩, point_eq g h rfl⟩

omit g in
private lemma unique (h : c.Good 6 M)
    (h₁ : c.Launched q r) (h₂ : c.Launched q r') :
    r.Same r' :=
  h₁.toEnds.unique h h₂.toEnds ((src h₁).trans (src h₂).symm)
    (by rw [h₁.a, h₂.a, Ray.mom, Ray.mom, h₁.start, h₂.start])

private lemma normalized (h : c.Winner (c.cap f) r)
    (hz : r.src = edgePt f (sph.incl z)) :
    c.Hit (launch f (sph.incl z)) ∧ (ray c f z).dst = r.dst ∧ cov c f z = c.endCov r := by
  have ha : ang r.src = sph.incl z := hz ▸ g.edge.ang_edgePt g.good (unit z)
  obtain ⟨r', h', -, hdst, hc, ha', hs, hm⟩ := h.normalized g.good g.edge (by decide)
  have hl : c.Launched (launch f (sph.incl z)) r' := by
    refine ⟨h'.toEnds, ha', ?_⟩
    rw [← r'.phase, hm, ← ha', ← Ray.src, hs, ha]
    rfl
  have hh : c.Hit (launch f (sph.incl z)) := ⟨r', hl⟩
  have S := c.shoot_spec hh
  have e := unique g.good S hl
  exact ⟨hh, (e.dst S.le).trans hdst, (e.endCov S.le c).trans hc⟩

private lemma shot (h : (c.lens f).wins y z) :
    c.Hit (launch f (sph.incl z)) ∧ (ray c f z).dst = point c f y := by
  obtain ⟨r, hr, hy, hz⟩ := h
  obtain ⟨hh, he, -⟩ := normalized g hr hz
  exact ⟨hh, he.trans (point_eq g (hr.front g.good) hy).symm⟩

theorem hit (h : (c.lens f).wins y z) :
    c.Hit (launch f (sph.incl z)) ∧ c.hit (launch f (sph.incl z)) = sph.incl y :=
  ⟨(shot g h).1, (congrArg (c.label 0) (shot g h).2).trans (label_point g _)⟩

lemma live_of_winner {s t : Bool} {a : V 2}
    (h : (c.lens f).Winner s t a) :
    Live c M t (launch f (sph.param s a)) := by
  obtain ⟨y, hy, hw⟩ := h
  obtain ⟨hh, he⟩ := hit g hw
  exact ⟨g.good, g.edge.out, hh, ne_of_eq_of_ne (congrArg _ he) hy⟩

theorem time (h : (c.lens f).wins y z) :
    (c.lens f).time z = cut c f y :=
  congrArg (fun Q => Q 0) (shot g h).2

lemma wins_iff_causal :
    (c.lens f).wins y z ↔ c.Causal (edgePt f (sph.incl z)) (point c f y) := by
  constructor
  · rintro ⟨r, hr, hy, hz⟩
    rw [← hz, point_eq g (hr.front g.good) hy]
    exact hr.toIsRay.causal g.good
  · intro h
    have hz := g.edge.mem_cap g.good (unit z)
    have F := front g y
    obtain ⟨r, hr, hs, hd⟩ := g.good.lift_scri h ((source g).positive _ hz)
      F.x_eq (fun nope => F.not_chron ⟨_, hz, nope⟩)
    exact ⟨r, ⟨hr, hs.symm ▸ hz, hd.symm ▸ F.not_chron⟩, hd.symm ▸ label_point g _, hs⟩

lemma active (h : (c.lens f).wins y z) :
    c.Active (c.cap f) (point c f y) (cov c f z) := by
  obtain ⟨r, hr, hy, hz⟩ := h
  exact ⟨r, hr, (point_eq g (hr.front g.good) hy).symm, (normalized g hr hz).2.2.symm⟩

lemma of_active {p} (h : c.Active (c.cap f) (point c f y) p) :
    ∃ z, (c.lens f).wins y z ∧ cov c f z = p := by
  obtain ⟨r, hr, hd, rfl⟩ := h
  have hs := (hr.toIsRay.normal g.good g.edge (by decide) hr.src hr.not_chron hr.lt).2.1
  let z : sph 2 := ⟨_, rad_eq_one.mp (rad_ang (g.good.depth_lt hr.src.1))⟩
  exact ⟨z,
    ⟨r, hr, hd.symm ▸ label_point g _, hs⟩, (normalized (z := z) g hr hs).2.2⟩

theorem exists_win (y) : ∃ z, (c.lens f).wins y z := by
  obtain ⟨_, h⟩ := (front g y).active g.good (source g)
  obtain ⟨z, hz, -⟩ := of_active g h
  exact ⟨z, hz⟩

lemma cut_pos (y) : 0 < cut c f y := by
  obtain ⟨_, h⟩ := exists_win g y
  have r := c.shoot_spec (shot g h).1
  rw [← time g h, ← r.a]
  exact r.lt

variable [RayAPI]

lemma cov_inj (h : (c.lens f).wins y z) (h' : (c.lens f).wins y z')
    (e : cov c f z = cov c f z') : z = z' := by
  have r := c.shoot_spec (shot g h).1
  have r' := c.shoot_spec (shot g h').1
  have eq := RayAPI.backward g.good r.toEnds r'.toEnds
    ((shot g h).2.trans (shot g h').2.symm) e 0 (r.a ▸ r.left) (r'.a ▸ r'.left)
  apply Subtype.ext
  change sph.incl z = sph.incl z'
  rw [← g.edge.ang_edgePt g.good (unit z), ← g.edge.ang_edgePt g.good (unit z'),
    ← tx_launch, ← tx_launch, ← src r, ← src r',
    Ray.src, Ray.src, r.a, r'.a, eq]

theorem single : (c.lens f).Single ↔ c.Single (c.cap f) := by
  constructor
  · intro h Q p p' ha ha'
    obtain ⟨y, rfl⟩ := point_exists g (ha.front g.good)
    obtain ⟨z, hz, rfl⟩ := of_active g ha
    obtain ⟨z', hz', rfl⟩ := of_active g ha'
    exact congrArg _ (h _ hz hz')
  · intro h y z hz z' hz'
    exact cov_inj g hz hz' (h _ _ _ (active g hz) (active g hz'))

end Winners

/-!
## Lens slopes, active covectors and gap tests

In scri charts the active covectors have components (1, −P) tangential to
the face, for P the lens slope. This identifies the gap tests up to their
formulation details (hole or positive-size hole).
-/

section Slopes

private abbrev lab (t : Bool) (a : V 2) := (sph.stereo t).symm a
private def coords (c : Cyl) (f : V 3 → ℝ) (t : Bool) (a : V 2) :=
  (cut c f (lab t a), a)

variable {c : Cyl} {f : V 3 → ℝ} {M : ℕ} {y z : sph 2} {t : Bool} {a : V 2}

private lemma lab_exists (h : y ∈ (sph.stereo t).source) : ∃ a, lab t a = y :=
  ⟨_, (sph.stereo t).left_inv h⟩

variable [Cyl.API] (g : c.HasLens f M)
include g

private lemma slope_cov (h : (c.lens f).wins (lab t a) z) :
    c.slope t (coords c f t a) (cov c f z) = (c.lens f).slope t z := by
  change _ = c.slope t ((c.lens f).time z, Y c t (launch f (sph.incl z))) (cov c f z)
  have e : Y c t (launch f (sph.incl z)) = a :=
    (congrArg (sph.proj t) (hit g h).2).trans (sph.proj_param ..)
  rw [time g h, e]
  rfl

theorem slopes (t) (a v : V 2) :
    let q := (c.cut (c.cap f) 0 (sph.param t a), a)
    (∃ z, (c.lens f).wins ((sph.stereo t).symm a) z ∧ (c.lens f).slope t z = v) ↔
    ∃ p, c.Active (c.cap f) (c.faceChart t q) p ∧ c.slope t q p = v := by
  constructor
  · rintro ⟨_, h, rfl⟩
    exact ⟨_, active (y := lab t a) g h, slope_cov (a := a) (t := t) g h⟩
  · rintro ⟨_, h, rfl⟩
    obtain ⟨_, hw, rfl⟩ := of_active g (y := lab t a) h
    exact ⟨_, hw, (slope_cov g hw).symm⟩

variable [RayAPI]

private lemma tip (h : (c.lens f).wins (lab t a) z) :
    c.Tip (c.faceChart t (coords c f t a)) (cov c f z) := by
  obtain ⟨_, hr, he, hc⟩ := active g h
  change c.Tip (point c f (lab t a)) _
  rw [← he, ← hc]
  exact RayAPI.tip g.good hr.toEnds

private lemma chart (t a) : c.ChartAt t (coords c f t a) :=
  RayAPI.chart g.good g.edge.time _ _ (cut_pos g _)

theorem distinct (t y) (hy : y ∈ (sph.stereo t).source) :
    InjOn ((c.lens f).slope t) (Set.ofPred ((c.lens f).wins y)) := by
  obtain ⟨a, rfl⟩ := lab_exists hy
  intro z h z' h' e
  exact cov_inj g h h' ((chart g t a).slope_inj (tip g h) (tip g h')
    (by rw [slope_cov g h, slope_cov g h', e]))

private lemma tangent (t a v) :
    grad x (point c f (lab t a)) ⬝ᵥ v = 0 ↔
      ∃ d, fderiv ℝ (c.faceChart t) (coords c f t a) d = v :=
  (chart g t a).tangent v

private lemma pair (h : (c.lens f).wins (lab t a) z) (d) :
    cov c f z ⬝ᵥ fderiv ℝ (c.faceChart t) (coords c f t a) d =
      d.1 + (c.lens f).slope t z ⬝ᵥ (-d.2) := by
  rw [(chart g t a).pair (tip g h), slope_cov g h, dotProduct_neg, sub_eq_add_neg]

private theorem to_gap : (c.lens f).Gap → c.Gap (c.cap f) := by
  rintro ⟨t, y, hy, v, l, r, hl, ⟨_, h, h₁⟩, ⟨_, h', h₂⟩, gap⟩
  obtain ⟨a, rfl⟩ := lab_exists hy
  let V := fderiv ℝ (c.faceChart t) (coords c f t a) (0, -v)
  have e {z} (hw : (c.lens f).wins (lab t a) z) :
      cov c f z ⬝ᵥ V = (c.lens f).slope t z ⬝ᵥ v := by
    simpa only [zero_add, neg_neg] using pair g hw (0, -v)
  obtain ⟨b, hb, hb'⟩ := exists_between hl
  refine ⟨_, V, (tangent g t a V).mpr ⟨_, rfl⟩, b, ?_,
    ⟨_, active g h, by rw [e h]; exact h₁.trans_lt hb⟩,
    ⟨_, active g h', by rw [e h']; exact hb'.trans_le h₂⟩⟩
  intro p hp he
  obtain ⟨_, hw, rfl⟩ := of_active g hp
  rw [e hw] at he
  exact gap _ hw (he.symm ▸ (show b ∈ Ioo l r from ⟨hb, hb'⟩))

private theorem of_gap : c.Gap (c.cap f) → (c.lens f).Gap := by
  rintro ⟨Q, v, hv, b, gap, ⟨p, h, h₁⟩, ⟨p', h', h₂⟩⟩
  let S := (· ⬝ᵥ v) '' {p | c.Active (c.cap f) Q p}
  have hc : IsCompact S :=
    (g.good.compact_active (source g)).image (continuous_id.dotProduct continuous_const)
  have hb : b ∈ Sᶜ := fun ⟨_, hp, he⟩ => gap _ hp he
  obtain ⟨l, r, ⟨hl, hr⟩, hole⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hc.isClosed.isOpen_compl.mem_nhds hb)
  have low : p ⬝ᵥ v ≤ l :=
    le_of_not_gt fun e => hole ⟨e, h₁.trans hr⟩ ⟨_, h, rfl⟩
  have high : r ≤ p' ⬝ᵥ v :=
    le_of_not_gt fun e => hole ⟨hl.trans h₂, e⟩ ⟨_, h', rfl⟩
  obtain ⟨y, rfl⟩ := point_exists g (h.front g.good)
  obtain ⟨t, hy⟩ : ∃ t, y ∈ (sph.stereo t).source :=
    ⟨_, (zero_lt_one.trans_le (sph.denom_side y)).ne'⟩
  obtain ⟨a, rfl⟩ := lab_exists hy
  obtain ⟨d, rfl⟩ := (tangent g t a _).mp hv
  obtain ⟨_, hw, rfl⟩ := of_active g h
  obtain ⟨_, hw', rfl⟩ := of_active g h'
  rw [pair g hw] at low
  rw [pair g hw'] at high
  refine ⟨_, _, hy, -d.2, l - d.1, r - d.1, sub_lt_sub_right (hl.trans hr) _,
    ⟨_, hw, le_sub_iff_add_le'.mpr low⟩, ⟨_, hw', sub_le_iff_le_add'.mpr high⟩, ?_⟩
  intro z hz e
  exact hole ⟨sub_lt_iff_lt_add'.mp e.1, lt_sub_iff_add_lt'.mp e.2⟩
    ⟨_, active g hz, pair g hz d⟩

theorem gap : (c.lens f).Gap ↔ c.Gap (c.cap f) :=
  ⟨to_gap g, of_gap g⟩

end Slopes

/-!
## Closedness of lens witnesses and uniform quadratic supports

Combine near-winner shooting theory (local) with compactness of the causal relation
and earliest arrivals (global). For the support inequality we produce competitors
by a local contact geometry argument near each winning phase, then uniformize.
-/

section Stability
open SmoothBranching.Extensions

variable {c : Cyl} {f : V 3 → ℝ} {M : ℕ} {y z : sph 2}
variable {ι : Type} {l : Filter ι}

private lemma incl (z : sph 2) : ContinuousAt sph.incl z :=
  continuous_subtype_val.continuousAt

private lemma evade_of_limit {P : ι → Prop}
    (h : ∀ u : Filter ι, ∀ [u.NeBot], u ≤ l → (∀ᶠ i in u, P i) → False) :
    ∀ᶠ i in l, ¬ P i := by
  by_contra! H
  have := frequently_iff_neBot.mp H
  exact h _ inf_le_left (mem_inf_of_right (mem_principal_self _))

section Closed

variable [Cyl.API] (g : c.HasLens f M) {ci : ι → Cyl} {fi : ι → V 3 → ℝ}
include g

private lemma wins_limit [l.NeBot] {yi zi : ι → sph 2}
    (hc : Cyl.Tends 6 M l ci c) (hf : Cyl.EdgeTends 6 l ci c fi f)
    (hy : Tendsto yi l (𝓝 y)) (hz : Tendsto zi l (𝓝 z))
    (h : ∀ᶠ i in l, ((ci i).lens (fi i)).wins (yi i) (zi i)) :
    (c.lens f).wins y z := by
  have S := hf.source hc
  have ty := (incl y).tendsto.comp hy
  have tz := (incl z).tendsto.comp hz
  dsimp only [Function.comp_def] at ty tz
  have pt : Tendsto (fun i => point (ci i) (fi i) (yi i)) l (𝓝 (point c f y)) := by
    refine hc.face g.edge.time (cut_mem g y) (unit y) tendsto_const_nhds ?_ ty
    exact hc.cut S (g.full _ g.edge.time _ (unit y)) g.edge.time (unit y)
      tendsto_const_nhds ty (hf.eventually.mono fun _ e => ⟨e.time, unit _⟩)
  have et : Tendsto (fun i => edgePt (fi i) (sph.incl (zi i))) l
      (𝓝 (edgePt f (sph.incl z))) := by
    have pol : ContDiff ℝ 1 (fun w : ℝ × V 3 => polar 0 w.1 w.2) :=
      contDiff_polar contDiff_const contDiff_fst contDiff_snd
    have e := (pol.continuous.tendsto _).comp
      (((hf.smooth _ (unit z)).tendsto_apply tz).prodMk_nhds tz)
    dsimp only [Function.comp_def] at e
    exact e
  refine (wins_iff_causal g).mpr (hc.causal g.edge.time et pt ?_)
  filter_upwards [h, hc.eventually, hf.eventually, hc.full S g.edge.time g.full]
    with i hi good edge full
  exact (wins_iff_causal ⟨good, edge, full⟩).mp hi

/-- All clauses of `Lens.Near` except closedness follow from convergence of
the shooting maps around winners. -/
private theorem near_of_closed [RayAPI]
    (hc : Cyl.Tends 6 M l ci c) (hf : Cyl.EdgeTends 6 l ci c fi f)
    (closed : ∀ y z, ¬ (c.lens f).wins y z →
      ∀ᶠ w in l ×ˢ 𝓝 (y, z), ¬ ((ci w.1).lens (fi w.1)).wins w.2.1 w.2.2) :
    Lens.Near l (fun i => (ci i).lens (fi i)) (c.lens f) := by
  have lt (z : sph 2) : TendsCAt 5 l (fun i => launch (fi i)) (launch f) (sph.incl z) :=
    (g.edge.valid g.good.w_lt (unit z)).launch_tends (by decide) (hf.smooth _ (unit z))
  have launch_limit (z : sph 2) :=
    tendsto_fst.prodMk ((lt z).tendsto.comp (tendsto_fst.prodMk
      ((incl z).tendsto.comp tendsto_snd)))
  simp only [Function.comp_def] at launch_limit
  refine ⟨closed, ?_, ?_, ?_⟩
  · intro y z hw
    obtain ⟨hh, -⟩ := hit g hw
    have T := RayAPI.tends hc g.edge.out hh
    apply tendsto_subtype_rng.mpr
    change Tendsto (fun w => sph.incl _) _ (𝓝 (sph.incl _))
    rw [hit_eq g.good hh]
    refine (T.hit.tendsto.comp (launch_limit z)).congr' ?_
    filter_upwards [tendsto_fst.eventually hc.eventually,
      (launch_limit z).eventually T.lives] with w good ok
    exact (hit_eq good ok).symm
  · rintro s t a ⟨y, hy, hw⟩
    obtain ⟨hh, he⟩ := hit g hw
    have T := RayAPI.tends hc g.edge.out hh
    have d := T.shot t (ne_of_eq_of_ne (congrArg _ he) hy)
    have lp := (sph.contDiff_param s 5).contDiffAt.tendsCAt.andThen (x := a)
      (lt ((sph.stereo s).symm a))
    refine ((lp.andThen d).fst.snd.of_le (by decide : (3 : ℕ∞ω) ≤ 5)).congr ?_ ?_
    · filter_upwards [tendsto_fst.eventually hc.eventually,
        (tendsto_fst.prodMk lp.tendsto).eventually T.lives] with w good ok
      exact (X_eq good ok).symm
    · filter_upwards [lp.contDiffAt.continuousAt.eventually
        (RayAPI.smooth g.good g.edge.out hh).lives] with a ok
      exact (X_eq g.good ok).symm
  · intro t y z hy hw
    obtain ⟨hh, he⟩ := hit g hw
    have d := (RayAPI.tends hc g.edge.out hh).shot t (ne_of_eq_of_ne (congrArg _ he) hy)
    have hz := d.snd.snd.tendsto.comp (launch_limit z)
    simp only [Function.comp_def] at hz
    exact hz

theorem near [RayAPI]
    (hc : Cyl.Tends 6 M l ci c) (hf : Cyl.EdgeTends 6 l ci c fi f) :
    Lens.Near l (fun i => (ci i).lens (fi i)) (c.lens f) := by
  apply near_of_closed g hc hf
  intro y z hz
  apply evade_of_limit
  intro u _ hu h
  have t := tendsto_fst.mono_left hu
  have t' := tendsto_snd.mono_left hu
  exact hz (wins_limit g (hc.reindex t) (hf.reindex t) t'.fst_nhds t'.snd_nhds h)

end Closed

/-! ### Support -/

private lemma uniform {X : Type} [TopologicalSpace X] [CompactSpace X]
    {P : ℝ → ι → X → Prop} (mon : Monotone P)
    (h : ∀ x : X, ∃ C, ∀ᶠ w in l ×ˢ 𝓝 x, P C w.1 w.2) :
    ∃ C, ∀ᶠ i in l, ∀ x, P C i x := by
  have h' : ∀ᶠ w in atTop ×ˢ l, ∀ x ∈ univ, P w.1 w.2 x := by
    refine isCompact_univ.eventually_all fun x _ => ?_
    obtain ⟨C, hC⟩ := h x
    filter_upwards [(tendsto_fst.comp tendsto_fst).eventually (eventually_ge_atTop C),
      ((tendsto_snd.comp tendsto_fst).prodMk tendsto_snd).eventually hC]
      with w ge hw
    exact mon ge _ _ hw
  simp only [mem_univ, true_implies] at h'
  exact h'.curry.exists

private def level (f : V 3 → ℝ) (q : Phase) := slack f q.1

variable [Cyl.API] [RayAPI] (g : c.HasLens f M) {t : Bool} {a : V 2}
include g

private lemma competitor {q : Phase} (h : Live c M t q)
    (h0 : level f q = 0) (ha : Y c t q = a) :
    cut c f ((sph.stereo t).symm a) ≤ c.time q := by
  have r := c.shoot_spec h.hit
  have hs : (c.shoot q).src ∈ c.cap f := by
    refine ⟨r.src_mem, r.a, ?_⟩
    rw [src r]
    exact sub_nonneg.mp h0.ge
  have hd : c.face 0 (c.time q) (sph.param t a) = (c.shoot q).dst := by
    rw [← ha]
    exact h.spec.chart t h.denom
  exact ((g.good.future_face (source g) g.edge.time (unit_param t a)).mp
    (hd.symm ▸ (show (c.shoot q).dst ∈ c.future (c.cap f) from
      ⟨_, hs, r.toIsRay.causal g.good⟩))).2

omit [Cyl.API] [RayAPI] in
private lemma valid (z : sph 2) : ValidAt 2 f (sph.incl z) :=
  (g.edge.valid g.good.w_lt (unit z)).of_le (by decide)

omit [Cyl.API] [RayAPI] in
private lemma normal (z : sph 2) (v : Phase) :
    let q := launch f (sph.incl z)
    fderiv ℝ (level f) q v = q.2 ⬝ᵥ v.1 := by
  have A := valid g z
  dsimp only
  unfold level
  rw [fderiv_fun_comp _ (A.slack_smooth.differentiableAt (by decide))
    differentiableAt_fst, fderiv_fst]
  exact (A.of_le (by decide)).pairing v.1

omit [RayAPI] in
private lemma lives (h : (c.lens f).wins ((sph.stereo t).symm a) z) :
    Live c M t (launch f (sph.incl z)) ∧ Y c t (launch f (sph.incl z)) = a := by
  obtain ⟨hh, he⟩ := hit g h
  exact ⟨⟨g.good, g.edge.out, hh, ne_of_eq_of_ne (congrArg _ he)
    ((sph.stereo t).map_target (Set.mem_univ a))⟩,
      (congrArg (sph.proj t) he).trans (sph.proj_param ..)⟩

theorem support (t) (x : V 2) :
    let L := c.lens f
    ∃ C : ℝ, ∀ᶠ ab in 𝓝 (x, x), ∀ z z',
      L.wins ((sph.stereo t).symm ab.1) z → L.wins ((sph.stereo t).symm ab.2) z' →
        L.time z' ≤ L.time z + L.slope t z ⬝ᵥ (ab.2 - ab.1) + C * ‖ab.2 - ab.1‖ ^ 2 := by
  apply uniform
  · intro C D le ab z h z' h₁ h₂
    exact (h z' h₁ h₂).trans (by gcongr)
  intro z
  let F := 𝓝 (x, x) ×ˢ 𝓝 z
  have tab : Tendsto Prod.fst F _ := tendsto_fst
  have tz : Tendsto Prod.snd F _ := tendsto_snd
  by_cases hw : (c.lens f).wins ((sph.stereo t).symm x) z
  · have L := (lives g hw).1
    have A := valid g z
    obtain ⟨C, hC⟩ := L.contact.support (S := level f)
      (A.slack_smooth.comp _ contDiffAt_fst) (normal g z) L.eventually
    have tl := (A.launch_smooth (l := 1) (by decide)).continuousAt.tendsto.comp
      ((incl z).tendsto.comp tz)
    have td := tab.snd_nhds.sub tab.fst_nhds
    simp only [sub_self] at td
    dsimp only [Function.comp_def] at tl
    refine ⟨C, ?_⟩
    filter_upwards [(tl.prodMk_nhds td).eventually hC] with w h z' h₁ h₂
    obtain ⟨_, hq, hs, ha, ht⟩ := h (normal g _)
    rw [(lives g h₁).2, add_sub_cancel] at ha
    exact (time g h₂).trans_le
      ((competitor g hq (hs.trans (valid g _).level) ha).trans ht)
  · have closed := (near g (.const (l := F) g.good) (.const g.edge)).closed _ _ hw
    have t₁ := ((sph.continuous_stereo_symm t).tendsto _).comp tab.fst_nhds
    exact ⟨0, (((tendsto_id.prodMk (t₁.prodMk_nhds tz)).eventually closed).mono
      fun _ h _ h₁ => (h h₁).elim)⟩

end Stability

/-! ## Core contract -/

theorem sound [Cyl.API] [RayAPI] {c : Cyl} {f M} (g : c.HasLens f M) :
    (c.lens f).Sound where
  exists_win := exists_win g
  hit _ _ h :=
    Subtype.ext ((hit_eq g.good (hit g h).1).trans (hit g h).2)
  distinct := distinct g
  support := support g
  near := near g (.const g.good) (.const g.edge)

theorem coreAPI [Cyl.API] [RayAPI] : CoreAPI where
  sound := sound
  hit := hit
  single g := single g
  gap g := gap g
  time := time
  slopes := slopes
  near g := near g

end Optics.Bridge
end

namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.Optics.Bridge.coreAPI

end Assembly.Main
end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
