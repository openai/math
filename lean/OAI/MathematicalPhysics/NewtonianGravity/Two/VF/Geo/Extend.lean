module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Geo.Persistence
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Setup.Seed

import OAI.MathematicalPhysics.NewtonianGravity.Slice
import OAI.MathematicalPhysics.NewtonianGravity.CAt.AutoCAt
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Linear

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Geo

namespace Extension

open Filter Symp
open scoped Topology ContDiff

/-! ### Lifting to space -/

open Setup.Seed hiding base
local notation "o" => Setup.Seed.base

variable {T : Setup} {x y : Quad → Port 2}

private def plan (z : Quad) : Input := (1, (z.1, 0), z.2)

private lemma plan_tendsto : Tendsto plan (𝓝 0) (𝓝 o) :=
  tendsto_const_nhds.prodMk_nhds
    ((continuousAt_fst.prodMk_nhds tendsto_const_nhds).prodMk_nhds continuousAt_snd)

private lemma reflect_tendsto : Tendsto reflect (𝓝 o) (𝓝 o) := by
  have e : reflect o = o := by simp only [reflect, Setup.Seed.base, map_zero]
  have h : ContinuousAt reflect o :=
    continuousAt_fst.prodMk ((Port.equator 3).continuous.continuousAt.comp continuousAt_snd)
  simpa only [e] using h.tendsto

/-- Spatial extension of one end. -/
private structure Lift (x : Quad → Port 2) (X : Input → Port 3) : Prop where
  smooth : CAt ∞ X o
  mirror : ∀ᶠ p in 𝓝 o, X (reflect p) = Port.equator 3 (X p)
  plane : ∀ᶠ z in 𝓝 0, X (plan z) = Port.incl (x z)

private lemma Lift.center {X} (l : Lift x X) :
    X o = Port.incl (x 0) := l.plane.self_of_nhds

private structure Lifted (T : Setup) (x y : Quad → Port 2) (X Y : Input → Port 3) : Prop where
  src : Lift x X
  dst : Lift y Y
  path : PortPath T.main T.main (fun _ => T.m) (fun _ => T.h)
    (fun p => T.spin p.1) X Y (𝓝 o)
  normal : ∀ᶠ p in 𝓝 o, (X p).1.2 = p.2.1.2
  bind : ∀ᶠ p in 𝓝 o, (X p).2.1 = p.2.2.1

/-! First obtain a `Lifted`, which doesn't prescribe final binding. -/

private lemma start (w : Wrinkle T.toStation T.σ x y 0) :
    ∃ X, Lift x X ∧ (∀ᶠ p in 𝓝 o, (X p).1.2 = p.2.1.2) ∧
      (∀ᶠ p in 𝓝 o, (X p).2.1 = p.2.2.1) := by
  let r : Input → Quad := fun p => (p.2.1.1, p.2.2)
  have dr : CAt ∞ r o := by unfold r; cd
  refine ⟨fun p => (((x (r p)).1, p.2.1.2), (x (r p)).2),
    ⟨?_, .of_forall fun _ => rfl, .of_forall fun _ => rfl⟩,
    .of_forall fun _ => rfl, dr.continuousAt.eventually w.src_bind⟩
  cd [w.src, dr]
  rfl

private abbrev Connect (T : Setup) (j : ℝ) (a b : Port 3) (e : Pair) :=
  PortHop T.main T.main T.m T.h j a b e

private lemma unique {a b e} (h : Connect T T.σ a b e)
    {ι : Type} {l : Filter ι} {j : ι → ℝ} {A B B' : ι → Port 3} {E E' : ι → Pair}
    (tj : Tendsto j l (𝓝 T.σ))
    (tb : Tendsto B l (𝓝 b)) (tb' : Tendsto B' l (𝓝 b))
    (te : Tendsto E l (𝓝 e)) (te' : Tendsto E' l (𝓝 e))
    (p : ∀ᶠ i in l, Connect T (j i) (A i) (B i) (E i))
    (p' : ∀ᶠ i in l, Connect T (j i) (A i) (B' i) (E' i)) :
    B =ᶠ[l] B' :=
  ((T.main.slice h.right .future).unique tj tb tb' (sub_self e ▸ te.sub te')
    (p.mono fun _ c => c.hop) (p'.mono fun _ c => c.hop)).1

private abbrev spin (T : Setup) (p : Input) := T.spin p.1

private lemma smooth_spin (T : Setup) : CAt ∞ (spin T) o := by
  unfold spin Setup.spin; cd

private lemma spin_limit (T : Setup) : Tendsto (spin T) (𝓝 o) (𝓝 T.σ) := by
  have e : spin T o = T.σ := T.spin_one
  simpa only [e] using (smooth_spin T).continuousAt.tendsto

private lemma project {a b e} (h : Connect T T.σ a b e)
    {X : Input → Port 3} (dx : CAt ∞ X o) (hx : X o = a) :
    ∃ Y E, Y o = b ∧ E o = e ∧ CAt ∞ Y o ∧ CAt ∞ E o ∧
      ∀ᶠ p in 𝓝 o, Connect T (spin T p) (X p) (Y p) (E p) := by
  obtain ⟨f, g, fb, ge, df, dg, fl⟩ := (T.main.slice h.left .past).exists_continuation
    (T.main.slice h.right .future) h.hop
  let u : Input → ℝ × Port 3 := fun p => (spin T p, X p)
  have eu : u o = (T.σ, a) := Prod.ext T.spin_one hx
  rw [← eu] at fb ge df dg fl
  have du : CAt ∞ u o := (smooth_spin T).prodMk dx
  have dy := df.comp _ du
  have de := dg.comp _ du
  refine ⟨_, _, fb, ge, dy, de, ?_⟩
  have safe {Z : Input → Port 3} (c : CAt ∞ Z o)
      (hz : T.main.safe 3 T.m T.h (T.σ, Z o)) :
      ∀ᶠ p in 𝓝 o, T.main.safe 3 T.m T.h (spin T p, Z p) :=
    (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
      ((spin_limit T).prodMk_nhds c.continuousAt.tendsto))).eventually
      ((T.main.isOpen_safe 3).mem_nhds hz)
  have ht : 0 < (g (u o)).1 := ge.symm ▸ h.time
  change (f ∘ u) o = b at fb
  filter_upwards [safe dx (hx.symm ▸ h.left), safe dy (fb.symm ▸ h.right),
    du.continuousAt.eventually fl, de.continuousAt.fst.eventually (lt_mem_nhds ht)]
  exact fun _ hl hr hp ht => ⟨hl, hr, hp, ht⟩

private lemma uncrossed (w : Wrinkle T.toStation T.σ x y 0) (hne : T.σ ≠ 0) :
    ∃ X Y, Lifted T x y X Y := by
  obtain ⟨X, l, hn, hb⟩ := start w
  obtain ⟨g, hg⟩ := w.path.fees
  have h : Connect T T.σ (Port.incl (x 0)) (Port.incl (y 0)) (g 0) :=
    hg.self_of_nhds.2.incl hne
  obtain ⟨Y, E, hy, he, dy, de, p⟩ := project h l.smooth l.center
  have ty := dy.continuousAt.tendsto
  have te := de.continuousAt.tendsto
  rw [hy] at ty
  rw [he] at te
  refine ⟨X, Y, l, ⟨dy, ?_, ?_⟩, PortPath.of_fees ?_ (δ := E) ?_, hn, hb⟩
  · -- Equivariance by uniqueness.
    have tm : Tendsto (fun q => Port.equator 3 (Y q)) (𝓝 o) (𝓝 (Port.incl (y 0))) := by
      have a := ((Port.equator 3).continuous.tendsto _).comp ty
      rw [Port.equator_self (by rfl)] at a
      exact a
    refine unique h (spin_limit T) (ty.comp reflect_tendsto) tm (te.comp reflect_tendsto) te
      (A := fun q => X (reflect q)) (reflect_tendsto.eventually p) ?_
    filter_upwards [l.mirror, p] with q eq c
    rw [eq]
    exact c.reflect
  · -- Agreement with planar passage by uniqueness.
    have incl_y : ContinuousAt (fun z => Port.incl (y z)) 0 :=
      Port.incl.continuous.continuousAt.comp w.dst.continuousAt
    refine unique h ((spin_limit T).comp plan_tendsto) (ty.comp plan_tendsto) incl_y
      (te.comp plan_tendsto) hg.self_of_nhds.1
      (A := fun z => X (plan z)) (plan_tendsto.eventually p) ?_
    filter_upwards [hg, l.plane] with z hz eq
    change Connect T (T.spin 1) _ _ _
    rw [T.spin_one, eq]
    exact hz.2.incl hne
  · filter_upwards [(smooth_spin T).ev, l.smooth.ev, dy.ev] with _ dj dx dy
    exact ⟨continuousAt_const, continuousAt_const, dj.continuousAt,
      dx.continuousAt, dy.continuousAt⟩
  · exact (de.ev.and p).mono fun _ h => ⟨h.1.continuousAt, h.2⟩

/-! Now impose the final binding by reparametrizing its input slot. -/

private def put (p : Input) (b : ℝ) : Input := (p.1, p.2.1, p.2.2.1, b)

private lemma rebind {f : Input → ℝ}
    (df : CAt ∞ f o) (mirror : ∀ᶠ p in 𝓝 o, f (reflect p) = f p)
    (plane : ∀ᶠ z in 𝓝 0, f (plan z) = z.2.2) :
    ∃ g : Input → ℝ, CAt ∞ g o ∧ g o = 0 ∧
      (∀ᶠ p in 𝓝 o, f (put p (g p)) = p.2.2.2) ∧
      (∀ᶠ p in 𝓝 o, g (reflect p) = g p) ∧
      (∀ᶠ z in 𝓝 0, g (plan z) = z.2.2) := by
  let h := fun z : Input × ℝ => f (put z.1 z.2) - z.1.2.2.2
  have d : CAt ∞ h (o, 0) := by unfold h put; cd [df]; rfl
  have e : (fun b => h (o, b)) =ᶠ[𝓝 0] id := by
    have t : Tendsto (fun b => (0, 0, b)) (𝓝 0) (𝓝 (0 : Quad)) :=
      tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)
    filter_upwards [t.eventually plane] with b hb
    change f _ - 0 = b
    rw [sub_zero]
    exact hb
  have i : (fderiv ℝ (fun b => h (o, b)) 0).IsInvertible := by
    rw [e.fderiv_eq, fderiv_id]
    exact ⟨.refl .., rfl⟩
  obtain ⟨g, hg, dg, eg, u⟩ := d.exists_implicit (by simp) e.self_of_nhds i
  refine ⟨g, dg, hg, eg.mono (fun _ h => sub_eq_zero.mp h), ?_, ?_⟩
  · have tg := dg.continuousAt.tendsto
    rw [hg] at tg
    have t : Tendsto (fun p => put p (g p)) (𝓝 o) (𝓝 o) :=
      continuousAt_fst.prodMk_nhds (continuousAt_snd.fst.prodMk_nhds
        (continuousAt_snd.snd.fst.prodMk_nhds tg))
    filter_upwards [(reflect_tendsto.prodMk_nhds tg).eventually u, t.eventually mirror, eg]
      with p hu hm hp
    apply hu.mp
    change f (reflect (put p (g p))) - _ = 0
    rw [hm]
    exact hp
  · have t : Tendsto (fun z => (plan z, z.2.2)) (𝓝 0) (𝓝 (o, 0)) :=
      plan_tendsto.prodMk_nhds continuousAt_snd.snd
    filter_upwards [t.eventually u, plane] with z hu hz
    exact hu.mp (sub_eq_zero.mpr hz)

private lemma lifted (w : Wrinkle T.toStation T.σ x y 0) (hne : T.σ ≠ 0) :
    ∃ X Y, Lifted T x y X Y ∧ ∀ᶠ p in 𝓝 o, (Y p).2.1 = p.2.2.2 := by
  obtain ⟨X, Y, l⟩ := uncrossed w hne
  have hm : ∀ᶠ p in 𝓝 o, (Y (reflect p)).2.1 = (Y p).2.1 := by
    filter_upwards [l.dst.mirror] with p hp
    rw [hp]
    rfl
  have hz : ∀ᶠ z in 𝓝 0, (Y (plan z)).2.1 = z.2.2 := by
    filter_upwards [l.dst.plane, w.dst_bind] with z e h
    rw [e]
    exact h
  obtain ⟨g, dg, hg, bind, mg, zg⟩ := rebind l.dst.smooth.snd.fst hm hz
  let r := fun p => put p (g p)
  have dr : CAt ∞ r o := by unfold r put; cd [dg]
  have er : r o = o := by unfold r; rw [hg]; rfl
  have tr := dr.continuousAt.tendsto
  rw [er] at tr
  have lift_r {a A} (h : Lift a A) : Lift a (fun p => A (r p)) := by
    refine ⟨?_, ?_, ?_⟩
    · cd [h.smooth, dr]; exact er
    · filter_upwards [tr.eventually h.mirror, mg] with p e hp
      unfold r
      rw [hp]
      exact e
    · filter_upwards [h.plane, zg] with z e hz
      unfold r
      rw [hz]
      exact e
  exact ⟨_, _, ⟨lift_r l.src, lift_r l.dst,
    l.path.comp tr (dr.ev.mono fun _ h => h.continuousAt),
    tr.eventually l.normal, tr.eventually l.bind⟩, bind⟩

/-! ### Orienting the planar wrinkle -/

variable {t : ℝ} {u v : Pair}

/-- Ray with one phase varying and the opposite center varying. -/
private structure Ray (x y : Quad → Port 2) (t : ℝ) (u : Pair) : Prop where
  move : (fderiv ℝ (face x) (t, 0) u).1 ≠ 0
  stop : (fderiv ℝ (face y) (t, 0) u).1 = 0
  phase : (fderiv ℝ (face y) (t, 0) u).2.2 ≠ 0

private lemma phase_form (z) : form4 z (0, 0, 1) = z.2.1 := by
  rw [form4_apply, canon_real_apply, canon_real_apply]
  simp

/-- With arbitrary bindings available, the two phase directions can't coincide. -/
private lemma ray
    (crease : Crease (face y) t)
    (hx : ∀ u, (fderiv ℝ (face x) (t, 0) u).2.1 = 0)
    (hy : ∀ u, (fderiv ℝ (face y) (t, 0) u).2.1 = 0)
    (X Y : Quad) (hX : X.2.1 = 0) (hY : Y.2.1 = 1)
    (pairing : ∀ u, form4 X (fderiv ℝ (face x) (t, 0) u)
      = form4 Y (fderiv ℝ (face y) (t, 0) u)) :
    ∃ u, Ray x y t u := by
  -- Pick a tangent giving the pure phase.
  have mem : (0, 0, 1) ∈ (fderiv ℝ (face y) (t, 0)).range := by
    rw [← crease.lag, mem_orth]
    rintro _ ⟨u, rfl⟩
    rw [phase_form]
    exact hy u
  obtain ⟨u, hu⟩ := mem
  change fderiv ℝ (face y) (t, 0) u = _ at hu
  refine ⟨u, ?_, by rw [hu], by rw [hu]; exact one_ne_zero⟩
  -- Test against a binding variation.
  intro hz
  have h := pairing u
  rw [hu, phase_form, hY, form4_apply, hz, map_zero, zero_add, canon_real_apply, hX, hx] at h
  simp at h

private lemma rays {S : Station} {j} (w : Wrinkle S j x y t) :
    (∃ u, Ray x y t u) ∧ (∃ v, Ray y x t v) := by
  let F := fderiv ℝ x (base t)
  let G := fderiv ℝ y (base t)
  have dx := w.src
  have dy := w.dst
  have xf (u) : fderiv ℝ (face x) (t, 0) u = F (u, 0) := by
    unfold face F
    fd lhs [dx]
  have yg (u) : fderiv ℝ (face y) (t, 0) u = G (u, 0) := by
    unfold face G
    fd lhs [dy]
  have xb (z) : (F z).2.1 = z.2.1 := by
    have h := AutoDiff.diffEq ℝ w.src_bind z
    fd [dx] at h
    exact h
  have yb (z) : (G z).2.1 = z.2.2 := by
    have h := AutoDiff.diffEq ℝ w.dst_bind z
    fd [dy] at h
    exact h
  have pair (z u) : form4 (F z) (fderiv ℝ (face x) (t, 0) u) =
      form4 (G z) (fderiv ℝ (face y) (t, 0) u) := by
    rw [xf, yg]
    exact (w.path.form (dx.differentiableAt (by simp)) (dy.differentiableAt (by simp)) _ _).symm
  have hx u : (fderiv ℝ (face x) (t, 0) u).2.1 = 0 := by rw [xf, xb]; rfl
  have hy u : (fderiv ℝ (face y) (t, 0) u).2.1 = 0 := by rw [yg, yb]; rfl
  exact ⟨ray w.crease_dst hx hy _ _ (xb _) (yb _) (pair (0, 0, 1)),
    ray w.crease hy hx _ _ (yb _) (xb _) (fun _ => (pair (0, 1, 0) _).symm)⟩

private lemma Ray.det (hu : Ray x y t u) (hv : Ray y x t v) :
    canon ℝ u v ≠ 0 := by
  rw [canon_real_apply]
  intro h
  have e1 : v.1 • (fderiv ℝ (face x) (t, 0) u).1 = 0 := by vector [h, hv.stop]
  have e2 : v.2 • (fderiv ℝ (face x) (t, 0) u).1 = 0 := by vector [h, hv.stop]
  have e : v = 0 :=
    Prod.ext ((smul_eq_zero.mp e1).resolve_right hu.move)
      ((smul_eq_zero.mp e2).resolve_right hu.move)
  exact hv.move (by rw [e, map_zero]; rfl)

private lemma Ray.reverse (h : Ray x y t u)
    (dx : CAt ∞ (face x) (t, 0)) (dy : CAt ∞ (face y) (t, 0)) :
    Ray (back x) (back y) t u := by
  constructor
  · rw [face_back (dx.differentiableAt (by simp)), Port.back_apply]
    have inj := Function.LeftInverse.injective (Center.back_back (d := 2))
    exact fun e => h.move (inj (e.trans (map_zero _).symm))
  · rw [face_back (dy.differentiableAt (by simp)), Port.back_apply]
    dsimp only
    rw [h.stop, map_zero]
  · rw [face_back (dy.differentiableAt (by simp)), Port.back_apply]
    exact neg_ne_zero.mpr h.phase

private lemma smooth_area {f : Pair → Quad} {z} (df : CAt ∞ f z) :
    CAt ∞ (area f) z := by unfold area; cd [df]

private lemma transverse {f : Pair → Quad} (cr : Crease f t) (df : CAt ∞ f (t, 0))
    (det : canon ℝ u v ≠ 0) :
    fderiv ℝ (area f) (t, 0) u ≠ 0 ∨ fderiv ℝ (area f) (t, 0) v ≠ 0 := by
  rw [canon_real_apply] at det
  by_contra! h
  apply cr.simple
  fd [smooth_area df]
  vector [det, h.1, h.2]

private lemma reverse_transverse {S : Station} {j} (w : Wrinkle S j x y t)
    (h : fderiv ℝ (area (face x)) (t, 0) v ≠ 0) :
    fderiv ℝ (area (face (back y))) (t, 0) v ≠ 0 := by
  have e : area (face (back y)) =ᶠ[𝓝 (t, 0)] fun z => -area (face x) z := by
    filter_upwards [area_back w.face_dst, w.same_area] with z e a using e.trans (congrArg _ a)
  rw [e.fderiv_eq, fderiv_fun_neg, neg_apply]
  exact neg_ne_zero.mpr h

/-! ### Choosing the axes as parameters -/

private def axis (t : ℝ) (u v z : Pair) : Pair :=
  (t, 0) + (z.1 • u + z.2 • v)

private lemma axis_zero : axis t u v (0, 0) = (t, 0) := by simp [axis]

private lemma smooth_axis : ContDiff ℝ ∞ (axis t u v) := by
  unfold axis; cd

private def adjust (t : ℝ) (u v : Pair) (x : Quad → Port 2) (z : Quad) :=
  x (axis t u v z.1, z.2)

/-- Derivatives on the new axes. -/
private lemma adjust_axes {z : Pair} (dx : DifferentiableAt ℝ (face x) (axis t u v z)) :
    fderiv ℝ (face (adjust t u v x)) z (1, 0) = fderiv ℝ (face x) (axis t u v z) u ∧
    fderiv ℝ (face (adjust t u v x)) z (0, 1) = fderiv ℝ (face x) (axis t u v z) v := by
  rw [show face (adjust t u v x) = (face x) ∘ axis t u v from rfl,
    fderiv_comp z dx (smooth_axis.differentiable (by simp) z)]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  unfold axis
  constructor
  · congr 1
    fd
    simp
  · congr 1
    fd
    simp

private lemma adjust_axes_zero (u v : Pair) (dx : CAt ∞ (face x) (t, 0)) :
    fderiv ℝ (face (adjust t u v x)) (0, 0) (1, 0) = fderiv ℝ (face x) (t, 0) u ∧
    fderiv ℝ (face (adjust t u v x)) (0, 0) (0, 1) = fderiv ℝ (face x) (t, 0) v := by
  rw [← axis_zero (t := t) (u := u) (v := v)]
  apply adjust_axes
  rw [axis_zero]
  exact dx.differentiableAt (by simp)

private lemma crease_adjust (cr : Crease (face x) t) (dx : CAt ∞ (face x) (t, 0))
    (det : canon ℝ u v ≠ 0) (hu : fderiv ℝ (area (face x)) (t, 0) u ≠ 0) :
    Crease (face (adjust t u v x)) 0 := by
  have ht : Tendsto (axis t u v) (𝓝 (0, 0)) (𝓝 (t, 0)) := by
    rw [← axis_zero (t := t) (u := u) (v := v)]
    exact smooth_axis.continuous.continuousAt
  have eq : (fun s => area (face (adjust t u v x)) (s, 0)) =ᶠ[𝓝 0]
      (fun s => canon ℝ u v * area (face x) (axis t u v (s, 0))) := by
    have hh := ht.comp (tendsto_id.prodMk_nhds tendsto_const_nhds)
    filter_upwards [hh.eventually dx.ev] with s hs
    obtain ⟨a, b⟩ := adjust_axes (z := (s, 0)) (hs.differentiableAt (by simp))
    rw [area, a, b, form4_det]
    rfl
  constructor
  · have dd : DifferentiableAt ℝ (face x) (axis t u v (0, 0)) := by
      rw [axis_zero]
      exact dx.differentiableAt (by simp)
    rw [show face (adjust t u v x) = (face x) ∘ axis t u v from rfl,
      fderiv_comp _ dd (smooth_axis.differentiable (by simp) _), axis_zero]
    refine cr.inj.comp ?_
    rw [injective_iff_map_eq_zero]
    intro z e
    change fderiv ℝ (axis t u v) (0, 0) z = 0 at e
    unfold axis at e
    fd at e
    rw [canon_real_apply] at det
    vector [det, e]
  · simpa only [axis_zero, cr.zero, mul_zero] using eq.self_of_nhds
  · rw [eq.deriv_eq, deriv_const_mul_field]
    refine mul_ne_zero det ?_
    unfold axis
    fd [smooth_area dx] <;> simp
    exact hu

private def Ready (T : Setup) : Prop :=
  ∃ x y, Wrinkle T.toStation T.σ x y 0 ∧
    Ray x y 0 (1, 0) ∧ Ray y x 0 (0, 1) ∧
    ‖(x 0).1‖ < T.r ∧ ‖(y 0).1‖ < T.r

private lemma ready_of (w : Wrinkle T.toStation T.σ x y t)
    (hu : Ray x y t u) (hv : Ray y x t v)
    (du : fderiv ℝ (area (face x)) (t, 0) u ≠ 0)
    (hx : ‖(x (base t)).1‖ < T.r) (hy : ‖(y (base t)).1‖ < T.r) :
    Ready T := by
  let r := fun z : Quad => (axis t u v z.1, z.2)
  have e : r 0 = base t := Prod.ext axis_zero rfl
  have dr : CAt ∞ r 0 := by unfold r; cd [smooth_axis (t := t) (u := u) (v := v)]
  have ht := dr.continuousAt.tendsto
  rw [e] at ht
  have dx : CAt ∞ (adjust t u v x) 0 := (e.symm ▸ w.src).comp _ dr
  have dy : CAt ∞ (adjust t u v y) 0 := (e.symm ▸ w.dst).comp _ dr
  refine ⟨adjust t u v x, adjust t u v y,
    ⟨w.path.comp ht (dr.ev.mono fun _ d => d.continuousAt),
    dx, dy, ht.eventually w.src_bind, ht.eventually w.dst_bind,
    crease_adjust w.crease w.face_src (hu.det hv) du⟩, ?_, ?_, ?_, ?_⟩
  · constructor
    · rw [(adjust_axes_zero u v w.face_src).1]; exact hu.move
    · rw [(adjust_axes_zero u v w.face_dst).1]; exact hu.stop
    · rw [(adjust_axes_zero u v w.face_dst).1]; exact hu.phase
  · constructor
    · rw [(adjust_axes_zero u v w.face_dst).2]; exact hv.move
    · rw [(adjust_axes_zero u v w.face_src).2]; exact hv.stop
    · rw [(adjust_axes_zero u v w.face_src).2]; exact hv.phase
  · exact show ‖(x (r 0)).1‖ < T.r from e.symm ▸ hx
  · exact show ‖(y (r 0)).1‖ < T.r from e.symm ▸ hy

private lemma ready (wr : Wrinkled T.toStation T.σ {z | ‖z‖ < T.r}) : Ready T := by
  obtain ⟨_, _, _, w, hx, hy⟩ := wr
  obtain ⟨⟨_, hu⟩, _, hv⟩ := rays w
  rcases transverse w.crease w.face_src (hu.det hv) with h | h
  · exact ready_of w hu hv h hx hy
  · exact ready_of w.reverse (hv.reverse w.face_dst w.face_src)
      (hu.reverse w.face_src w.face_dst) (reverse_transverse w h)
      (by rw [norm_back]; exact hy) (by rw [norm_back]; exact hx)

/-! ### Reading off the jet conditions for a seed -/

private lemma Lift.jet {X} (l : Lift x X) (dx : CAt ∞ (face x) (0, 0)) :
    ∀ᶠ z in 𝓝 (0, 0), ∀ u,
      fderiv ℝ X (plan (z, 0)) (0, (u, 0), 0) = Port.incl (fderiv ℝ (face x) z u) := by
  have t : Tendsto (fun z => (z, 0)) (𝓝 (0, 0)) (𝓝 (0 : Quad)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have e : (fun z => X (plan (z, 0))) =ᶠ[𝓝 (0, 0)] fun z => Port.incl (face x z) :=
    t.eventually l.plane
  filter_upwards [dx.ev, (plan_tendsto.comp t).eventually l.smooth.ev, e.eventuallyEq_nhds]
    with z dz dp h u
  have d := AutoDiff.diffEq ℝ h u
  change ContDiffAt ℝ ∞ X (plan (z, 0)) at dp
  unfold plan at d dp
  fd [dp, dz] at d
  exact d

private lemma Lift.simple {X} (l : Lift x X) (w : Wrinkle T.toStation T.σ x y 0) :
    fderiv ℝ (density X) o es ≠ 0 := by
  have t : Tendsto (fun z => (z, 0)) (𝓝 (0, 0)) (𝓝 (base 0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have b : (fun z => (face x z).2.1) =ᶠ[𝓝 (0, 0)] fun _ => 0 :=
    t.eventually w.src_bind
  have e : (fun z => density X (plan (z, 0))) =ᶠ[𝓝 (0, 0)] area (face x) := by
    filter_upwards [l.jet w.face_src, w.face_src.ev, b.eventuallyEq_nhds] with z h dz bz
    have d (u) : (fderiv ℝ (face x) z u).2.1 = 0 := by
      have eq := AutoDiff.diffEq ℝ bz u
      fd [dz] at eq
      exact eq
    rw [density, es, et, h, h, area, form4_apply, canon_real_apply _ (fderiv ℝ (face x) z (0, 1)).2,
      d, d, zero_mul, zero_mul, sub_self, add_zero]
    rfl
  have e' : (fun s => area (face x) (s, 0)) =ᶠ[𝓝 0] fun s => density X (plan ((s, 0), 0)) :=
    (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually e.symm
  have cdensity : CAt ∞ (density X) o := by unfold density; cd [l.smooth]
  have h : deriv (fun s => area (face x) (s, 0)) 0 ≠ 0 := w.crease.simple
  rw [e'.deriv_eq] at h
  unfold plan at h
  fd [cdensity] at h
  exact h
  rfl

private lemma Lift.jet_zero {X} (l : Lift x X) (dx : CAt ∞ (face x) (0, 0)) :
    fderiv ℝ X o es = Port.incl (fderiv ℝ (face x) (0, 0) (1, 0)) ∧
    fderiv ℝ X o et = Port.incl (fderiv ℝ (face x) (0, 0) (0, 1)) := by
  have h := (l.jet dx).self_of_nhds
  exact ⟨h _, h _⟩

end Extension
open Extension

/-- Produce a fold seed, choosing orientation and axes, then extending to space. -/
public theorem extend {T : Setup} (hne : T.σ ≠ 0) (wr : Wrinkled T.toStation T.σ {z | ‖z‖ < T.r}) :
    T.Seed := by
  obtain ⟨x, y, w, hu, hv, hx, hy⟩ := ready wr
  obtain ⟨X, Y, l, bind⟩ := lifted w hne
  obtain ⟨xs, xt⟩ := l.src.jet_zero w.face_src
  obtain ⟨ys, yt⟩ := l.dst.jet_zero w.face_dst
  refine ⟨X, Y, l.path, l.src.smooth, l.dst.smooth, l.normal, l.bind, bind,
    l.src.mirror, l.dst.mirror, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, l.src.simple w⟩
  · rw [l.src.center]; exact hx
  · rw [l.dst.center]; exact hy
  · rw [xs]; exact hu.move
  · rw [xt]; exact hv.stop
  · rw [ys]; exact hu.stop
  · rw [yt]; exact hv.move
  · rw [xt]; exact hv.phase
  · rw [ys]; exact hu.phase

end OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Geo
