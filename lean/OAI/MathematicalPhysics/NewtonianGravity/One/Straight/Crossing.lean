module

public import OAI.MathematicalPhysics.NewtonianGravity.One.GeometryOps
public import OAI.MathematicalPhysics.NewtonianGravity.One.Calculus
public import OAI.MathematicalPhysics.NewtonianGravity.One.Guard
public import OAI.MathematicalPhysics.NewtonianGravity.One.Gauge.ChartAPI
import OAI.MathematicalPhysics.NewtonianGravity.One.Leg.Middle
import OAI.MathematicalPhysics.NewtonianGravity.One.Train
import OAI.MathematicalPhysics.NewtonianGravity.One.Inverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Straight crossings near group references

Work near group images of reference legs (group in a box) at zero
energy and zero exterior angular momentum.

* Winding solve: given winding and either end's sticking array, solve
  for duration and the other end's sticking array. We use compactness
  in the regular locus (`Layouts.regular`) to get the necessary
  uniqueness and tameness.
* Crossing in coordinates, using shape charts and winding solves.
* Exact action on the quotient (`Lane.quotient`), so output
  quotient variables depend only on input quotient variables locally.
* Right inverse on the quotient, by crossing backwards.
* Slice/quotient determinant identity (`Lane.det`).

For composing tame estimates through the crossing and charts we keep
track of centers (see `Arrow`).
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Straight

open Filter
open scoped Topology FastNormed FastBox FastBoxCLM FastCoord

set_option maxSynthPendingDepth 3

variable {P : Problem} {α : Type} {l : Filter α}

public section
variable {a : α → ℝ}

abbrev Near {E : Type} [SeminormedAddCommGroup E] (l : Filter α) (a : α → ℝ)
    (x y : α → E) : Prop :=
  Tiny l a (fun i => x i - y i)

section
variable {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Tame map carrying one center to another. -/
structure Arrow (l : Filter α) (a : α → ℝ) (x : α → E) (y : α → F)
    (f : α → E → F) : Prop where
  hit : ∀ᶠ i in l, f i (x i) = y i
  tame (k : ℕ) : Tame k l a x f

variable {x x' : α → E} {y y' : α → F} {z : α → G} {f : α → E → F}

section
omit [NormedSpace ℝ E] [NormedSpace ℝ F]

lemma Near.of_eq (h : x =ᶠ[l] x') : Near l a x x' :=
  Tiny.zero.congr (h.mono fun _ e => (sub_eq_zero.mpr e).symm)

lemma Near.self (x : α → E) : Near l a x x := .of_eq .rfl

lemma Near.pair (hx : Near l a x x') (hy : Near l a y y') :
    Near l a (fun i => (x i, y i)) (fun i => (x' i, y' i)) :=
  Tiny.prod hx hy

lemma Near.fst {p p' : α → E × F} (h : Near l a p p') :
    Near l a (fun i => (p i).1) (fun i => (p' i).1) :=
  Tiny.fst h

lemma Near.snd {p p' : α → E × F} (h : Near l a p p') :
    Near l a (fun i => (p i).2) (fun i => (p' i).2) :=
  Tiny.snd h

end

namespace Arrow

lemma near (h : Arrow l a x y f) (hx : Near l a x' x) :
    Near l a (fun i => f i (x' i)) y :=
  ((h.tame 1).tiny hx).congr (h.hit.mono fun _ e => congrArg (_ - ·) e)

lemma moderate (h : Arrow l a x y f) : Moderate l a y :=
  (h.tame 0).moderate.congr h.hit

lemma ident (hx : Moderate l a x) :
    Arrow l a x x (fun _ p => p) :=
  ⟨EventuallyEq.rfl, fun _ => .id hx⟩

lemma const (hy : Moderate l a y) :
    Arrow l a x y (fun i _ => y i) :=
  ⟨EventuallyEq.rfl, fun _ => .const hy⟩

lemma comp {g : α → F → G} (hg : Arrow l a y z g) (hf : Arrow l a x y f) :
    Arrow l a x z (fun i e => g i (f i e)) :=
  ⟨(hg.hit.and hf.hit).mono fun _ p => (congrArg _ p.2).trans p.1,
    fun k => ((hg.tame (k + 1)).comp (hf.tame _) (Near.of_eq hf.hit)).of_le k.le_succ⟩

lemma pair {g : α → E → G} (hf : Arrow l a x y f) (hg : Arrow l a x z g) :
    Arrow l a x (fun i => (y i, z i)) (fun i e => (f i e, g i e)) :=
  ⟨(hf.hit.and hg.hit).mono fun _ p => Prod.ext p.1 p.2, fun k => (hf.tame k).prod (hg.tame k)⟩

variable {p : α → F × G} {s : α → E → F × G}

lemma fst (h : Arrow l a x p s) :
    Arrow l a x (fun i => (p i).1) (fun i e => (s i e).1) :=
  ⟨h.hit.mono fun _ e => congrArg _ e, fun k => (h.tame k).fst⟩

lemma snd (h : Arrow l a x p s) :
    Arrow l a x (fun i => (p i).2) (fun i e => (s i e).2) :=
  ⟨h.hit.mono fun _ e => congrArg _ e, fun k => (h.tame k).snd⟩

end Arrow
end

/-! ## Local solves

For convenience both operations use the **departure** winding, so at
the arrival we convert rows back to departure units. The buffer
argument `t` is a guess in departure units for duration. -/

abbrev Rows (P : Problem) := Y P.D.Ext P.D.d

abbrev Env (P : Problem) := Mass (SplitIx P.D.p) × ℝ × Gain

abbrev Shot (P : Problem) := (ℝ × Rows P) × ℝ

section

variable (e : Leg P.D.p)

/-- Return winding and arrival for given duration. -/
@[expose] def shoot (x : Env P × ℝ × Rows P) : ℝ × Rows P :=
  (e.winding x.1.1 x.1.2.1 0 x.2.1 x.2.2, e.step x.1.1 x.1.2.2 x.2.1 x.2.2)

/-- From departure and winding, solve for duration and arrival. -/
@[expose] def forward (x : Env P × Shot P) : ℝ × Rows P :=
  let t := e.duration x.1.1 x.1.2.1 x.2.1.1 x.2.1.2 0 x.2.2
  (t, e.step x.1.1 x.1.2.2 t x.2.1.2)

@[expose] def flip (k : Gain) (z : Rows P) : Rows P :=
  Y.rev (Y.scale k.1 k.2 z)

/-- From arrival and winding, solve for duration and departure. -/
@[expose] def backward (x : Env P × Shot P) : ℝ × Rows P :=
  let v := flip x.1.2.2 x.2.1.2
  let t := e.reverse.duration x.1.1 x.1.2.1 x.2.1.1 v 0 x.2.2
  (t, Y.rev (e.reverse.transfer x.1.1 t v))
end

end

-- An exact regular leg.
public structure Base (e : Leg P.D.p) (b : Env P) (t w : ℝ) (y z : Rows P) : Prop where
  m : b.1.Pos
  k : 0 < b.2.1
  gain : b.2.2.Pos
  reg : e.Regular b.1 0 t y
  wind : e.winding b.1 b.2.1 0 t y = w
  step : e.step b.1 b.2.2 t y = z

namespace Base

variable {e : Leg P.D.p} {b : Env P} {t w : ℝ} {y z : Rows P}
  (h : Base e b t w y z)
include h

lemma hit : shoot e (b, t, y) = (w, z) := by
  simp only [shoot, h.wind, h.step]

lemma forward_eq : forward e (b, (t, y), w) = (t, z) := by
  simp only [forward, Leg.duration_eq h.wind, h.step]

lemma flip_eq : flip b.2.2 z = Y.rev (e.transfer b.1 t y) := by
  rw [flip, ← h.step, Leg.step_apply, Y.scale_scale, mul_inv_cancel₀ h.gain.1.ne',
    mul_inv_cancel₀ h.gain.2.ne', Y.scale_same, one_smul]

lemma rev_reg : e.reverse.Regular b.1 0 t (flip b.2.2 z) := by
  rw [h.flip_eq]
  exact h.reg.reverse h.m

lemma rev_wind : e.reverse.winding b.1 b.2.1 0 t (flip b.2.2 z) = w := by
  rw [h.flip_eq, Leg.winding_reverse _ h.m h.reg.time_pos, h.wind]

lemma backward_eq : backward e (b, (t, z), w) = (t, y) := by
  simp only [backward, Leg.duration_eq h.rev_wind]
  rw [h.flip_eq, Leg.transfer_reverse _ h.m h.reg.time_pos, Y.rev_rev]

open NC

lemma nc_shoot : NCAt (shoot e) (b, t, y) := by
  unfold shoot
  nc [h.reg.energy, h.reg.time_pos, h.gain, h.m, h.k]

lemma nc_forward : NCAt (forward e) (b, (t, y), w) := by
  have pos : 0 < e.duration b.1 b.2.1 t y 0 w := by
    rw [Leg.duration_eq h.wind]
    exact h.reg.time_pos
  unfold forward
  nc [h.gain, h.m, h.k, h.reg, h.wind, pos]

omit h in
@[local nc] lemma nc_flip {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Coord X]
    {x : X} {g : X → Gain} {f : X → Rows P} (hg : NCAt g x) (hf : NCAt f x) :
    NCAt (fun i => flip (g i) (f i)) x := by
  unfold flip
  nc

lemma nc_backward : NCAt (backward e) (b, (t, z), w) := by
  have pos : 0 < e.reverse.duration b.1 b.2.1 t (flip b.2.2 z) 0 w := by
    rw [Leg.duration_eq h.rev_wind]
    exact h.reg.time_pos
  unfold backward
  nc [h.m, h.k, h.rev_reg, h.rev_wind, pos]

lemma unique {u : α → Env P × Shot P} {s : α → ℝ}
    (hu : Tendsto u l (𝓝 (b, (t, y), w))) (hs : Tendsto s l (𝓝 t)) :
    ∀ᶠ i in l, (shoot e ((u i).1, s i, (u i).2.1.2)).1 = (u i).2.2 ↔
      (forward e (u i)).1 = s i :=
  h.reg.eventually_winding_iff h.m h.k h.wind hu.fst_nhds.fst_nhds hu.fst_nhds.snd_nhds.fst_nhds
    hu.snd_nhds.fst_nhds.fst_nhds hu.snd_nhds.fst_nhds.snd_nhds tendsto_const_nhds
    hu.snd_nhds.snd_nhds hs

omit h in
lemma stitch (hm : b.1.Pos) (hg : b.2.2.Pos) (ht : 0 < t)
    (hw : e.reverse.winding b.1 b.2.1 0 t (flip b.2.2 z) = w) :
    shoot e (b, t, Y.rev (e.reverse.transfer b.1 t (flip b.2.2 z))) = (w, z) := by
  have h₁ := e.reverse.transfer_reverse hm ht (flip b.2.2 z)
  rw [Leg.reverse_reverse] at h₁
  apply Prod.ext
  · exact (by simpa only [Leg.reverse_reverse] using
      (e.reverse.winding_reverse hm ht (flip b.2.2 z)).trans hw :
      e.winding b.1 b.2.1 0 t _ = w)
  · simp only [shoot, Leg.step_apply, h₁]
    rw [flip, Y.rev_rev, Y.scale_scale, inv_mul_cancel₀ hg.1.ne', inv_mul_cancel₀ hg.2.ne',
      Y.scale_same, one_smul]

lemma consistent {u : α → Env P × Shot P} (hu : Tendsto u l (𝓝 (b, (t, z), w))) :
    ∀ᶠ i in l, (u i).1.1.Pos → (u i).1.2.2.Pos → 0 < (backward e (u i)).1 ∧
      shoot e ((u i).1, backward e (u i)) = ((u i).2.2, (u i).2.1.2) := by
  have hf : Tendsto (fun i => flip (u i).1.2.2 (u i).2.1.2) l (𝓝 (flip b.2.2 z)) :=
    ((nc_flip (x := (b, (t, z), w)) NCAt.id.fst.snd.snd
      NCAt.id.snd.fst.snd).continuousAt.tendsto).comp hu
  have hev := h.rev_reg.eventually_winding_duration h.m h.k h.rev_wind
    hu.fst_nhds.fst_nhds hu.fst_nhds.snd_nhds.fst_nhds hu.snd_nhds.fst_nhds.fst_nhds hf
    tendsto_const_nhds hu.snd_nhds.snd_nhds
  have ht := h.nc_backward.continuousAt.tendsto.comp hu
  rw [h.backward_eq] at ht
  exact (hev.and (ht.fst_nhds.eventually (lt_mem_nhds h.reg.time_pos))).mono fun _ p hm hg =>
    ⟨p.2, stitch hm hg p.2 p.1⟩

end Base

/-! ## Application on query families -/

public structure Lane (l : Filter α) (q : α → P.Query) (g : α → Gr P.D.d) : Prop where
  layouts : P.Layouts
  query : Tendsto q l P.queries
  box : ∀ᶠ i in l, g i ∈ Gr.box P.D.d

@[expose] public def env (r : P.Query) : Env P := (P.sep, P.κ, r.gain)

section
variable (q : α → P.Query) (g : α → Gr P.D.d) (i : α)

public abbrev cost := fun j => (q j).a
public abbrev tc := (g i).timeFactor * (q i).time
public abbrev wc := (g i).zeta * (q i).ω
public abbrev yc := (g i).act (q i).y
public abbrev zc := (g i).act (q i).next.y

end

/-- Data of a limiting leg. -/
public structure Limit (F : Filter α) (q : α → P.Query) (g : α → Gr P.D.d) where
  e : Leg P.D.p
  b : Env P
  t : ℝ
  w : ℝ
  y : Rows P
  z : Rows P
  base : Base e b t w y z
  leg : ∀ᶠ i in F, (q i).leg = e
  tb : Tendsto (fun i => env (q i)) F (𝓝 b)
  tt : Tendsto (tc q g) F (𝓝 t)
  tw : Tendsto (wc q g) F (𝓝 w)
  ty : Tendsto (yc q g) F (𝓝 y)
  tz : Tendsto (zc q g) F (𝓝 z)

namespace Lane

variable {q : α → P.Query} {g : α → Gr P.D.d} (h : Lane l q g)
include h

public lemma positive : ∀ᶠ i in l, (g i).Positive :=
  h.box.mono fun _ => Gr.positive_of_mem_box

public lemma exact : ∀ᶠ i in l, (q i).Exact := h.query.eventually h.layouts.exact

public lemma above : Above l (fun i => (q i).o) (cost q) :=
  P.above_a.comp_tendsto h.query

lemma base : ∀ᶠ i in l, Base (q i).leg (env (q i)) (tc q g i) (wc q g i) (yc q g i) (zc q g i) := by
  filter_upwards [h.exact, h.box, h.positive,
    h.query.eventually h.layouts.regular_pointwise] with i r b p reg
  exact ⟨P.sepMass_pos, P.t.k_pos P.m_pos, r.gain_pos, reg _ b, (q i).winding_gr p, by
    simp only [env, tc, yc, zc, r.step_gr p]⟩

public lemma limits : ∀ᶠ f in fibers l (fun i => (q i).o), Nonempty (Limit f.2 q g) := by
  filter_upwards [h.layouts.regular_limit h.query h.box, fibers_eventually _ h.base,
    (P.gain_compact.comp_tendsto h.query).fibers] with f r B k
  obtain ⟨e, t, y, he, ht, hy, hr⟩ := r
  obtain ⟨v, hv, lim⟩ := k
  change Tendsto (tc q g) _ _ at ht
  change Tendsto (yc q g) _ _ at hy
  let b : Env P := (P.sep, P.κ, v)
  let wz := shoot e (b, t, y)
  have hb : Base e b t wz.1 y wz.2 :=
    ⟨P.sepMass_pos, P.t.k_pos P.m_pos, hv, hr, rfl, by simp only [wz, shoot]⟩
  have tl : Tendsto (fun i => env (q i)) f.2 (𝓝 b) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds lim)
  have ts : Tendsto (fun i => (wc q g i, zc q g i)) f.2 (𝓝 wz) :=
    (hb.nc_shoot.continuousAt.tendsto.comp (tl.prodMk_nhds (ht.prodMk_nhds hy))).congr'
      ((he.and B).mono fun _ p => by
        simp only [Function.comp_apply]; exact p.1 ▸ p.2.hit)
  exact ⟨⟨e, b, t, wz.1, y, wz.2, hb, he, tl, ht, ts.fst_nhds, hy, ts.snd_nhds⟩⟩

public lemma env_mod : Moderate l (cost q) (fun i => env (q i)) := by
  refine (OuterBound.of_lim ?_).moderate h.above
  filter_upwards [h.limits] with _ ⟨r⟩ using ⟨_, r.tb⟩

public lemma shoot_arrow :
    Arrow l (cost q) (fun i => (env (q i), tc q g i, yc q g i))
      (fun i => (wc q g i, zc q g i)) (fun i => shoot (q i).leg) := by
  refine ⟨h.base.mono fun _ b => b.hit, fun _ => NCGuard.tame ?_ h.above⟩
  filter_upwards [h.limits] with _ ⟨r⟩
  exact ⟨_, _, r.leg, r.tb.prodMk_nhds (r.tt.prodMk_nhds r.ty), r.base.nc_shoot⟩

public lemma forward_guard {x : α → Env P × Shot P}
    (hx : Near l (cost q) x (fun i => (env (q i), (tc q g i, yc q g i), wc q g i))) :
    NCGuard l (fun i => (q i).o) (fun i => (q i).leg) x forward := by
  filter_upwards [h.limits, hx.fibers h.above] with _ ⟨r⟩ d
  have px := tendsto_of_sub_tendsto d (r.tb.prodMk_nhds ((r.tt.prodMk_nhds r.ty).prodMk_nhds r.tw))
  exact ⟨_, _, r.leg, px, r.base.nc_forward⟩

public lemma forward_arrow :
    Arrow l (cost q) (fun i => (env (q i), (tc q g i, yc q g i), wc q g i))
      (fun i => (tc q g i, zc q g i)) (fun i => forward (q i).leg) :=
  ⟨h.base.mono fun _ b => b.forward_eq,
    fun _ => (h.forward_guard (.self _)).tame h.above⟩

public lemma backward_arrow :
    Arrow l (cost q) (fun i => (env (q i), (tc q g i, zc q g i), wc q g i))
      (fun i => (tc q g i, yc q g i)) (fun i => backward (q i).leg) := by
  refine ⟨h.base.mono fun _ b => b.backward_eq, fun _ => NCGuard.tame ?_ h.above⟩
  filter_upwards [h.limits] with _ ⟨r⟩
  exact ⟨_, _, r.leg, r.tb.prodMk_nhds ((r.tt.prodMk_nhds r.tz).prodMk_nhds r.tw),
    r.base.nc_backward⟩

public lemma unique {x : α → Env P × Shot P}
    (hx : Near l (cost q) x (fun i => (env (q i), (tc q g i, yc q g i), wc q g i)))
    {s : α → ℝ} (hs : Near l (cost q) s (tc q g)) :
    ∀ᶠ i in l, (shoot (q i).leg ((x i).1, s i, (x i).2.1.2)).1 = (x i).2.2 ↔
      (forward (q i).leg (x i)).1 = s i := by
  rw [← transfer (fun i => (q i).o)]
  filter_upwards [h.limits, hx.fibers h.above, hs.fibers h.above] with _ ⟨r⟩ dx ds
  have px := tendsto_of_sub_tendsto dx (r.tb.prodMk_nhds ((r.tt.prodMk_nhds r.ty).prodMk_nhds r.tw))
  have uniq := r.base.unique px (tendsto_of_sub_tendsto ds r.tt)
  exact (r.leg.and uniq).mono fun _ p => p.1.symm ▸ p.2

public lemma consistent {x : α → Shot P}
    (hx : Near l (cost q) x (fun i => ((tc q g i, zc q g i), wc q g i))) :
    ∀ᶠ i in l, let r := backward (q i).leg (env (q i), x i)
      0 < r.1 ∧ shoot (q i).leg (env (q i), r) = ((x i).2, (x i).1.2) := by
  rw [← transfer (fun i => (q i).o)]
  filter_upwards [h.limits, hx.fibers h.above, fibers_eventually _ h.exact] with _ ⟨r⟩ d ex
  have px := r.tb.prodMk_nhds (tendsto_of_sub_tendsto d ((r.tt.prodMk_nhds r.tz).prodMk_nhds r.tw))
  exact (r.leg.and (ex.and (r.base.consistent px))).mono fun i p =>
    p.1.symm ▸ p.2.2 P.sepMass_pos p.2.1.gain_pos

end Lane

/-! ## Crossing, charts and quotient -/

@[expose] public section

abbrev ShapeCoord (P : Problem) := Shape P.D.p P.D.d
abbrev GroupCoord (P : Problem) := Gr P.D.d
abbrev Slice (P : Problem) := GroupCoord P × ShapeCoord P
abbrev Aug (P : Problem) := Slice P × ℝ
abbrev Fiber (P : Problem) := ShapeCoord P × ℝ

def writeAt (r : P.Query) (u : Slice P) := Gauge.encode r.y (0, u)
def readAt (r : P.Query) (z : Rows P) := (Gauge.decode r.y z).2

def stretch {d : ℕ} (u : Gr d × ℝ) := u.1.timeFactor * u.2

def args (r : P.Query) (x : Aug P) : Env P × Shot P :=
  (env r, (stretch (x.1.1, r.time), writeAt r x.1), x.2)

def drive (r : P.Query) (x : Aug P) :=
  forward r.leg (args r x)

lemma cross_eq (r : P.Query) (x : Aug P) :
    r.cross x = readAt r.next (drive r x).2 := by
  simp only [Problem.Query.cross, drive, args, env, forward, stretch, writeAt, Gauge.encode,
    readAt, Gauge.decode]

abbrev uc (P : Problem) (g : α → Gr P.D.d) (i : α) : Slice P := (g i, 0)

abbrev xc (q : α → P.Query) (g : α → GroupCoord P) := fun i => (q i).crossCenter (g i)

lemma shift_scale {q : α → P.Query} (hq : Tendsto q l P.queries) (j : ℤ) :
    Subscale l (fun i => ((q i).shift j).a) (cost q) := by
  apply Subscale.comp_tendsto (a := fun r : P.Query => (r.shift j).a) (b := Problem.Query.a) _ hq
  growth [P.a_regular.shift j, P.sep_h_u.trans P.sep_u_a]

/-- Good chart situation at one end. -/
structure Station (l : Filter α) (a : α → ℝ) (q : α → P.Query) (g : α → Gr P.D.d) : Prop where
  fit : Gauge.Fit l a (fun i => (q i).y)
  box : ∀ᶠ i in l, g i ∈ Gr.box P.D.d

variable {q : α → P.Query} {g : α → Gr P.D.d}

namespace Station

variable {a : α → ℝ} (h : Station l a q g)
include h

lemma room : Gauge.Room l a g := Gauge.room_box h.box

lemma moderate : Moderate l a (uc P g) := h.room.mod.prod (.const 0)

lemma patch : Gauge.Patch l a (fun i => (q i).y) g := h.fit.patch h.box

lemma write_arrow : Arrow l a (uc P g) (yc q g) (fun i => writeAt (q i)) := by
  have r : Arrow l a (fun i => Gauge.center P.D.p (g i)) (yc q g)
      (fun i => Gauge.encode (q i).y) :=
    ⟨h.patch.encode_center, h.patch.tame_encode⟩
  exact r.comp ((Arrow.const (.const 0)).pair (.ident h.moderate))

lemma decode_arrow :
    Arrow l a (yc q g) (fun i => Gauge.center P.D.p (g i))
      (fun i => Gauge.decode (q i).y) :=
  ⟨h.patch.decode_center, h.patch.tame_decode⟩

lemma read_arrow : Arrow l a (yc q g) (uc P g) (fun i => readAt (q i)) :=
  h.decode_arrow.snd

lemma read_write {u : α → Slice P} (hu : Near l a u (uc P g)) :
    ∀ᶠ i in l, Y.angular (writeAt (q i) (u i)) = 0 ∧
      readAt (q i) (writeAt (q i) (u i)) = u i :=
  (h.patch.decode_encode ((Near.self (fun _ => 0)).pair hu)).mono fun _ e =>
    ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩

lemma write_read {z : α → Rows P} (hz : Near l a z (yc q g)) :
    ∀ᶠ i in l, Y.angular (z i) = 0 → writeAt (q i) (readAt (q i) (z i)) = z i := by
  apply (h.patch.encode_decode hz).mono
  intro i e he
  rw [writeAt, ← he]
  exact e

end Station

namespace Lane

variable (h : Lane l q g)
include h

lemma base_lane : Lane l q (fun _ => gb _) :=
  ⟨h.layouts, h.query, Eventually.of_forall fun _ => Gr.gb_mem_box _⟩

lemma reindex {β : Type} {p : β → α} {l' : Filter β} (hp : Tendsto p l' l) :
    Lane l' (fun i => q (p i)) (fun i => g (p i)) :=
  ⟨h.layouts, h.query.comp hp, hp.eventually h.box⟩

lemma dep : Station l (cost q) q g :=
  ⟨h.layouts.fit.reindex h.query, h.box⟩

lemma arr : Station l (cost q) (fun i => (q i).next) g :=
  ⟨(h.layouts.fit.reindex (P.tendsto_next.comp h.query)).scale (shift_scale h.query 1), h.box⟩

lemma time_mod : Moderate l (cost q) (fun i => (q i).time) :=
  (h.layouts.time_unit.bound.comp_tendsto h.query).moderate h.above

lemma ω_mod : Moderate l (cost q) (fun i => (q i).ω) :=
  (h.layouts.ω_unit.bound.comp_tendsto h.query).moderate h.above

lemma moderate : Moderate l (cost q) (xc q g) :=
  h.dep.moderate.prod h.shoot_arrow.fst.moderate

lemma stretch_arrow :
    Arrow l (cost q) (fun i => (g i, (q i).time)) (tc q g) (fun _ => stretch) := by
  refine ⟨EventuallyEq.rfl, fun k => ?_⟩
  have f := Tame.id (k := k + 1) (h.dep.room.mod.prod h.time_mod)
  have u : ModUnit l (cost q) (fun i => (g i).sigma ^ (3 : ℕ)) := by growth [h.dep.room.sigmaU]
  exact ((f.fst.snd.snd.div (f.fst.snd.fst.pow 3) u).mul f.snd).of_le k.le_succ

lemma args_arrow :
    Arrow l (cost q) (xc q g) (fun i => (env (q i), (tc q g i, yc q g i), wc q g i))
      (fun i => args (q i)) := by
  have x := Arrow.ident h.moderate
  have t := h.stretch_arrow.comp (x.fst.fst.pair (.const h.time_mod))
  have y := h.dep.write_arrow.comp x.fst
  exact (Arrow.const h.env_mod).pair ((t.pair y).pair x.snd)

lemma drive_arrow :
    Arrow l (cost q) (xc q g) (fun i => (tc q g i, zc q g i)) (fun i => drive (q i)) :=
  h.forward_arrow.comp h.args_arrow

lemma cross_arrow :
    Arrow l (cost q) (xc q g) (uc P g) (fun i x => (q i).cross x) := by
  simp only [cross_eq]
  exact h.arr.read_arrow.comp h.drive_arrow.snd

lemma proj_arrow :
    Arrow l (cost q) (xc q g) (fun _ => (0 : Fiber P)) (fun i => (q i).fiberProj) := by
  constructor
  · apply h.positive.mono
    intro i p
    simp only [xc, Problem.Query.crossCenter, Problem.Query.fiberProj,
      mul_div_cancel_left₀ _ p.zeta.ne', sub_self, Prod.mk_zero_zero]
  · intro k
    have x := Tame.id (k := k + 1) h.moderate
    have w := x.snd.div x.fst.fst.snd.snd h.dep.room.zetaU
    exact (x.fst.snd.prod (w.sub (.const h.ω_mod))).of_le k.le_succ

lemma lift_arrow :
    Arrow l (cost q) (fun i => (g i, (0 : Fiber P))) (xc q g)
      (fun i => (q i).fiberLift) := by
  constructor
  · simp only [Problem.Query.fiberLift, Prod.fst_zero, Prod.snd_zero, zero_add]
    exact EventuallyEq.rfl
  · intro k
    have x := Tame.id (k := k) (h.dep.room.mod.prod (.const (0 : Fiber P)))
    exact (x.fst.prod x.snd.fst).prod (x.fst.snd.snd.mul (x.snd.snd.add (.const h.ω_mod)))

lemma move_arrow :
    Arrow l (cost q) (fun _ => 0) (fun _ => 0) (fun i => (q i).fiberMove) := by
  have b := h.base_lane
  have z := Arrow.ident (l := l) (a := cost q) (.const (0 : Fiber P))
  have x := b.lift_arrow.comp ((Arrow.const (.const _)).pair z)
  exact b.proj_arrow.comp ((b.cross_arrow.comp x).pair x.snd)

end Lane

def fire (r : P.Query) (u : ℝ × Rows P) := shoot r.leg (env r, u)

lemma fire_step (r : P.Query) (u : ℝ × Rows P) :
    (fire r u).2 = r.leg.step P.sep r.gain u.1 u.2 := by
  simp only [fire, shoot, env]

lemma fire_drive (r : P.Query) (x : Aug P) :
    (fire r ((drive r x).1, writeAt r x.1)).2 = (drive r x).2 := by
  simp only [fire, drive, shoot, forward, args]

namespace Lane

variable (h : Lane l q g)
include h

lemma track {x : α → Aug P} (hx : Near l (cost q) x (xc q g)) :
    ∀ᶠ i in l, fire (q i) ((drive (q i) (x i)).1, writeAt (q i) (x i).1) =
      ((x i).2, (drive (q i) (x i)).2) :=
  (h.unique (h.args_arrow.near hx) (h.drive_arrow.fst.near hx)).mono fun _ e =>
    Prod.ext (e.mpr rfl) (fire_drive ..)

/-- Witness a crossing by giving exact shooting data. -/
lemma match_cross {x : α → Aug P} (hx : Near l (cost q) x (xc q g))
    {s : α → ℝ} (hs : Near l (cost q) s (tc q g)) :
    ∀ᶠ i in l, ∀ z, fire (q i) (s i, writeAt (q i) (x i).1) = ((x i).2, z) →
      (q i).cross (x i) = readAt (q i).next z := by
  apply (h.unique (h.args_arrow.near hx) hs).mono
  intro i e z r
  have eq : (drive (q i) (x i)).1 = s i := e.mp (congrArg Prod.fst r)
  rw [cross_eq, ← fire_drive, eq, r]

/-- In fact exact at any positive group reference. -/
lemma any_center :
    ∀ᶠ i in l, ∀ g' : Gr P.D.d, g'.Positive →
      (q i).cross ((q i).crossCenter g') = (g', 0) := by
  have a := h.arr.fit
  have r := h.arr.patch.ready (Near.self _)
  filter_upwards [h.exact, r, h.dep.fit.tall.gram, a.tall.gram, a.angular]
    with i hi ry hy hz e g' p
  have ready : Gauge.Ready (q i).next.y 0 := ry.1
  simp only [Problem.Query.cross, Problem.Query.crossCenter,
    Gauge.makeY_center P.D.hd hy hi.angular, Leg.duration_eq ((q i).winding_gr p), hi.step_gr p]
  rw [← Gauge.makeY_center P.D.hd hz e, ready.readGr_makeY p, ready.readXi_makeY p]

end Lane

/-! ## Quotient equivariance -/

lemma write_eq (r : P.Query) (g' : GroupCoord P) (z : ShapeCoord P) :
    writeAt r (g', z) = g'.act (writeAt r (gb _, z)) := by
  simp only [writeAt, Gauge.encode, makeY, Gauge.unmap, map_zero, smul_zero, Gr.gb_Q,
    one_mul, Gr.gb_lengthFactor, Gr.gb_sigma, Y.scale_same, one_smul, Gr.act_apply]
  rw [Y.act_scale, Y.act_scale, Y.act_act]
  rfl

lemma fire_eq {r : P.Query} {t : ℝ} {y : Rows P} {w z}
    (h : fire r (t, y) = (w, z)) {g' : GroupCoord P} (p : g'.Positive) :
    fire r (g'.timeFactor * t, g'.act y) = (g'.zeta * w, g'.act z) := by
  simp only [fire, shoot, env, Prod.mk.injEq] at h
  simp only [fire, shoot, env, r.leg.winding_gr P.D.hd P.sepMass_pos p,
    r.leg.step_gr P.sepMass_pos p, h.1, h.2]

lemma read_proj (r : P.Query) {g' : GroupCoord P} (p : g'.Positive)
    (w : ℝ) (z : Rows P) :
    r.fiberProj (readAt r.next (g'.act z), g'.zeta * w) =
      r.fiberProj (readAt r.next z, w) := by
  have R := g'.isRot_Q P.D.hd
  simp only [readAt, Gauge.decode, Problem.Query.fiberProj, Gr.act_apply,
    Gauge.readXi_transform P.D.hd R p.lengthFactor p.sigma.ne',
    Gauge.readGr_zeta_transform P.D.hd R p.lengthFactor]
  rw [Gr.lengthFactor, mul_div_cancel₀ _ (pow_ne_zero _ p.sigma.ne'),
    mul_div_mul_left _ _ p.zeta.ne']

lemma unscale (r : P.Query) (x : Aug P) (p : x.1.1.Positive) :
    let x₀ := r.fiberLift (gb _, r.fiberProj x)
    x.1.1.zeta * x₀.2 = x.2 :=
  by simp only [Problem.Query.fiberLift, Problem.Query.fiberProj, sub_add_cancel, Gr.gb_zeta,
    one_mul, mul_div_cancel₀ _ p.zeta.ne']

/-- Lift the input quotient at identity. Take that shot, then
transform by the input group. This yields a shot for the actual input,
so we can read the output by local uniqueness. Now use invariance. -/
lemma Lane.quotient (h : Lane l q g) {x : α → Aug P} (hx : Near l (cost q) x (xc q g)) :
    ∀ᶠ i in l,
      (q i).fiberProj ((q i).cross (x i), (x i).2) =
        (q i).fiberMove ((q i).fiberProj (x i)) := by
  have b := h.base_lane
  let x₀ i := (q i).fiberLift (gb _, (q i).fiberProj (x i))
  let d i := drive (q i) (x₀ i)
  have hx₀ : Near l (cost q) x₀ (xc q (fun _ => gb _)) :=
    b.lift_arrow.near ((Near.self _).pair (h.proj_arrow.near hx))
  have ht : Near l (cost q) (fun i => (d i).1) (fun i => (q i).time) := by
    simpa only [tc, Gr.gb_timeFactor, one_mul] using b.drive_arrow.fst.near hx₀
  have hs := h.stretch_arrow.near (hx.fst.fst.pair ht)
  filter_upwards [h.match_cross hx hs, b.track hx₀, (h.dep.room.near hx.fst.fst).pos]
    with i uniq track p
  have hz := unscale (q i) (x i) p
  change (x i).1.1.zeta * (x₀ i).2 = _ at hz
  have ye : writeAt (q i) (x i).1 = (x i).1.1.act (writeAt (q i) (x₀ i).1) :=
    write_eq _ _ (x i).1.2
  have e := fire_eq track p
  rw [hz, ← ye] at e
  change _ = (q i).fiberProj ((q i).cross (x₀ i), (x₀ i).2)
  rw [uniq _ e, ← hz, read_proj _ p, cross_eq]

/-! ### Sending an exact shot

Given duration and sticking array near a group center, compute the
initial quotient data. Its quotient transfer agrees with reading the arrival
data when exterior angular momentum is zero. -/

def initial (r : P.Query) (u : ℝ × Rows P) : Fiber P :=
  r.fiberProj (readAt r u.2, (fire r u).1)

namespace Lane
variable (h : Lane l q g)
include h

lemma start_id :
    Arrow l (cost q) (fun i => (tc q g i, yc q g i)) (fun i => (tc q g i, yc q g i))
      (fun _ u => u) :=
  .ident h.backward_arrow.moderate

lemma fire_arrow :
    Arrow l (cost q) (fun i => (tc q g i, yc q g i)) (fun i => (wc q g i, zc q g i))
      (fun i => fire (q i)) :=
  h.shoot_arrow.comp ((Arrow.const h.env_mod).pair h.start_id)

lemma initial_arrow :
    Arrow l (cost q) (fun i => (tc q g i, yc q g i)) (fun _ => 0)
      (fun i => initial (q i)) :=
  h.proj_arrow.comp ((h.dep.read_arrow.comp h.start_id.snd).pair h.fire_arrow.fst)

lemma exact_shot {u : α → ℝ × Rows P}
    (hu : Near l (cost q) u (fun i => (tc q g i, yc q g i))) :
    ∀ᶠ i in l, Y.angular (u i).2 = 0 →
      (q i).fiberMove (initial (q i) (u i)) =
        (q i).fiberProj (readAt (q i).next (fire (q i) (u i)).2, (fire (q i) (u i)).1) := by
  have hx := (h.dep.read_arrow.near hu.snd).pair (h.fire_arrow.fst.near hu)
  filter_upwards [h.dep.write_read hu.snd, h.quotient hx, h.match_cross hx hu.fst]
    with i read quot path ang
  specialize path (fire (q i) (u i)).2 (by simp only [read ang])
  rw [initial, ← quot, path]

end Lane

lemma proj_lift (r : P.Query) (g' : GroupCoord P) (h : g'.zeta ≠ 0) (v : Fiber P) :
    r.fiberProj (r.fiberLift (g', v)) = v := by
  simp only [Problem.Query.fiberProj, Problem.Query.fiberLift, mul_div_cancel_left₀ _ h,
    add_sub_cancel_right]

lemma lift_proj (r : P.Query) (x : Aug P) (h : x.1.1.zeta ≠ 0) :
    r.fiberLift (x.1.1, r.fiberProj x) = x := by
  simp only [Problem.Query.fiberLift, Problem.Query.fiberProj, sub_add_cancel,
    mul_div_cancel₀ _ h]

end

/-! ## Moderate invertibility of the quotient derivative

Given quotient target near zero, lift (group in the box), encode there and run
backwards. The initial quotient data will map to the target.
-/

lemma d_comp {E B G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x : E} {y : B} {a : E → B} {b : B → G}
    {A : E →L[ℝ] B} {D : B →L[ℝ] G}
    (da : HasFDerivAt a A x) (db : HasFDerivAt b D y) (e : a x = y) :
    HasFDerivAt (fun z => b (a z)) (D.comp A) x := by
  subst y
  exact db.comp x da

def last (r : P.Query) (g : GroupCoord P) (v : Fiber P) : Shot P :=
  let x := r.fiberLift (g, v)
  ((g.timeFactor * r.time, writeAt r.next x.1), x.2)

def pull (r : P.Query) (g : GroupCoord P) (v : Fiber P) : ℝ × Rows P :=
  backward r.leg (env r, last r g v)

def back (r : P.Query) (g : GroupCoord P) (v : Fiber P) : Fiber P :=
  initial r (pull r g v)

namespace Lane

variable {q : α → P.Query} {g : α → Gr P.D.d} (h : Lane l q g)
include h

lemma target_lift :
    Arrow l (cost q) (fun _ => 0) (xc q g) (fun i v => (q i).fiberLift (g i, v)) :=
  h.lift_arrow.comp ((Arrow.const h.dep.room.mod).pair (.ident (.const _)))

lemma last_arrow :
    Arrow l (cost q) (fun _ => 0) (fun i => ((tc q g i, zc q g i), wc q g i))
      (fun i => last (q i) (g i)) :=
  ((Arrow.const h.start_id.fst.moderate).pair
    (h.arr.write_arrow.comp h.target_lift.fst)).pair h.target_lift.snd

lemma pull_arrow :
    Arrow l (cost q) (fun _ => 0) (fun i => (tc q g i, yc q g i))
      (fun i => pull (q i) (g i)) :=
  h.backward_arrow.comp ((Arrow.const h.env_mod).pair h.last_arrow)

lemma right_inv {v : α → Fiber P} (hv : Near l (cost q) v (fun _ => 0)) :
    ∀ᶠ i in l, (q i).fiberMove (back (q i) (g i) (v i)) = v i := by
  filter_upwards [h.exact_shot (h.pull_arrow.near hv), h.consistent (h.last_arrow.near hv),
    h.arr.read_write (h.target_lift.fst.near hv), h.exact, h.positive] with i shoot c read e p
  let u := pull (q i) (g i) (v i)
  let x := (q i).fiberLift (g i, v i)
  have ht : 0 < u.1 := c.1
  have eq : fire (q i) u = (x.2, writeAt (q i).next x.1) := c.2
  have h_ang : Y.angular (fire (q i) u).2 = 0 := by rw [eq]; exact read.1
  rw [fire_step, Leg.angular_step _ P.sepMass_pos _ ht] at h_ang
  have ang := (smul_eq_zero.mp h_ang).resolve_left e.gain_pos.multiplier_pos.ne'
  have hy : readAt (q i).next (writeAt (q i).next x.1) = x.1 := read.2
  rw [back, shoot ang, eq]
  change (q i).fiberProj (readAt (q i).next (writeAt (q i).next x.1), x.2) = _
  rw [hy]
  exact proj_lift _ _ p.zeta.ne' _

public lemma iso : ModIso l (cost q) (fun i => (q i).M) := by
  have f := h.move_arrow.tame 1
  have a : Arrow l (cost q) (fun _ => 0) (fun _ => 0) (fun i => back (q i) (g i)) :=
    h.initial_arrow.comp h.pull_arrow
  have ri : ∀ᶠ p in micro l (cost q) (fun _ => (0 : Fiber P)),
      (q p.1).fiberMove (back (q p.1) (g p.1) p.2) = p.2 :=
    (h.reindex micro_fst).right_inv tiny_micro
  refine ModIso.of_right_inv rfl f.fderiv.moderate (a.tame 1).fderiv.moderate ?_
  filter_upwards [tendsto_micro_self.eventually (eventually_micro_nhds ri), f.diff,
    (a.tame 1).diff, a.hit] with i eq df db e
  exact (d_comp db.hasFDerivAt df.hasFDerivAt e).unique
    ((hasFDerivAt_id _).congr_of_eventuallyEq eq)

end Lane

/-! ## The determinant identity

With the auxiliary winding variable retained we have a map
`x ↦ (f x, x.2)` fixing the center `x₀`. In adapted coordinates
(group, quotient) it is triangular, with identity in group directions
at the center. Thus the determinant at fixed winding is also the
determinant on the quotient. Here is a direct proof via
`det (1 + UV) = det (1 + VU)`: at first order the slice displacement
depends only on the quotient.
-/

section

variable {E B G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma swap_det (U : B →L[ℝ] E) (V : E →L[ℝ] B) :
    (1 + U.comp V).det = (1 + V.comp U).det := by
  let e := Module.finBasis ℝ E
  let b := Module.finBasis ℝ B
  change (LinearMap.id + U.toLinearMap.comp V.toLinearMap).det =
    (LinearMap.id + V.toLinearMap.comp U.toLinearMap).det
  rw [← LinearMap.det_toMatrix e, ← LinearMap.det_toMatrix b, map_add, map_add,
    LinearMap.toMatrix_id, LinearMap.toMatrix_id, LinearMap.toMatrix_comp _ b,
    LinearMap.toMatrix_comp _ e, Matrix.det_one_add_mul_comm]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ B] in
lemma d_eq {x : E} {a b : E → B} {A D : E →L[ℝ] B}
    (da : HasFDerivAt a A x) (db : HasFDerivAt b D x) (e : a =ᶠ[𝓝 x] b) (v : E) :
    A v = D v :=
  (da.unique (db.congr_of_eventuallyEq e)) ▸ rfl

local notation "Z" => E × ℝ

lemma same_det
    {x : Z} {g : G}
    {f : Z → E} {F : Z →L[ℝ] E}
    {p : Z → B} {Q : Z →L[ℝ] B}
    {m : B → B} {M : B →L[ℝ] B}
    {h : Z → G} {H : Z →L[ℝ] G}
    {lift : G × B → Z} {L : G × B →L[ℝ] Z}
    (df : HasFDerivAt f F x) (dp : HasFDerivAt p Q x)
    (dm : HasFDerivAt m M 0) (dh : HasFDerivAt h H x)
    (dl : HasFDerivAt lift L (g, 0))
    (xf : f x = x.1) (xp : p x = 0) (xh : h x = g)
    (inv : ∀ᶠ z in 𝓝 x, lift (h z, p z) = z)
    (section_right : ∀ᶠ b in 𝓝 (0 : B), p (lift (g, b)) = b)
    (fixed : ∀ᶠ a in 𝓝 g, f (lift (a, 0)) = (lift (a, 0)).1)
    (quot : ∀ᶠ z in 𝓝 x, p (f z, z.2) = m (p z)) :
    (fderiv ℝ (fun y => f (y, x.2)) x.1).det = M.det := by
  have pair : (h x, p x) = (g, 0) := Prod.ext xh xp
  have lx : lift (g, 0) = x := pair ▸ inv.self_of_nhds

  -- Differentiate the four identities.
  have decomp (v) : L (H v, Q v) = v :=
    d_eq (d_comp (dh.prodMk dp) dl pair) (hasFDerivAt_id x) inv v
  have onto (w) : Q (L (0, w)) = w := by
    have j := dl.comp 0 ((hasFDerivAt_const g _).prodMk (hasFDerivAt_id _))
    exact d_eq (d_comp j dp lx) (hasFDerivAt_id _) section_right w
  have fx (a) : F (L (a, 0)) = (L (a, 0)).1 := by
    have j := d_comp ((hasFDerivAt_id (𝕜 := ℝ) g).prodMk
      (hasFDerivAt_const (0 : B) _)) dl rfl
    exact d_eq (d_comp j df lx) j.fst fixed a
  have rel (v) : Q (F v, v.2) = M (Q v) :=
    d_eq (d_comp (df.prodMk (hasFDerivAt_id (𝕜 := ℝ) x).snd) dp (Prod.ext xf rfl))
      (d_comp dp dm xp) quot v

  let D := F - ContinuousLinearMap.fst ℝ E ℝ
  let U := (D.comp L).comp (ContinuousLinearMap.inr ℝ G B)
  let V := Q.comp (ContinuousLinearMap.inl ℝ E ℝ)
  have disp (v) : D v = U (Q v) := by
    have e : L (H v, 0) + L (0, Q v) = v := by
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add, decomp]
    have zero : D (L (H v, 0)) = 0 := sub_eq_zero.mpr (fx _)
    calc
      _ = D (L (H v, 0)) + D (L (0, Q v)) := by rw [← map_add, e]
      _ = _ := by rw [zero, zero_add]; rfl
  have left : fderiv ℝ (fun y => f (y, x.2)) x.1 = 1 + U.comp V := by
    refine (d_comp ((hasFDerivAt_id x.1).prodMk (hasFDerivAt_const x.2 _)) df rfl).fderiv.trans ?_
    refine ContinuousLinearMap.ext fun v =>
      show F (v, 0) = v + U (Q (v, 0)) from (sub_eq_iff_eq_add'.mp (disp (v, 0)))
  have right (v) : M (Q v) = Q v + V (U (Q v)) := by
    rw [← rel, ← disp]
    change Q (F v, v.2) = Q v + Q (F v - v.1, 0)
    rw [← map_add]
    exact congrArg _ (Prod.ext (add_sub_cancel _ _).symm (add_zero _).symm)
  have eq : M = 1 + V.comp U := by
    apply ContinuousLinearMap.ext
    intro w
    rw [← onto w]
    exact right _
  rw [left, eq, swap_det]
end

lemma near_pos {d} {g : Gr d} (hg : g.Positive) : ∀ᶠ v in 𝓝 g, v.Positive :=
  ((continuous_snd.fst.tendsto g).eventually (lt_mem_nhds hg.sigma)).and
    ((continuous_snd.snd.tendsto g).eventually (lt_mem_nhds hg.zeta))

public lemma Lane.det {q : α → P.Query} {g : α → Gr P.D.d} (h : Lane l q g) :
    ∀ᶠ i in l,
      (fderiv ℝ (fun z => (q i).cross (z, wc q g i)) (g i, 0)).det = (q i).M.det := by
  have quot : ∀ᶠ p in micro l (cost q) (xc q g),
      (q p.1).fiberProj ((q p.1).cross p.2, p.2.2) =
        (q p.1).fiberMove ((q p.1).fiberProj p.2) :=
    (h.reindex micro_fst).quotient tiny_micro
  filter_upwards [tendsto_micro_self.eventually (eventually_micro_nhds quot),
    (h.cross_arrow.tame 1).diff, (h.proj_arrow.tame 1).diff, (h.lift_arrow.tame 1).diff,
    (h.move_arrow.tame 1).diff, h.cross_arrow.hit, h.proj_arrow.hit, h.any_center, h.positive]
      with i eq df dp dl dm fc pc fixed pos
  refine same_det df.hasFDerivAt dp.hasFDerivAt dm.hasFDerivAt
    ((hasFDerivAt_id (𝕜 := ℝ) (xc q g i)).fst.fst) dl.hasFDerivAt
    fc pc rfl ?_ ?_ ?_ eq
  · exact ((continuous_fst.fst.tendsto (xc q g i)).eventually (near_pos pos)).mono
      fun z p => lift_proj _ z p.zeta.ne'
  · exact Eventually.of_forall fun _ => proj_lift _ _ pos.zeta.ne' _
  · apply (near_pos pos).mono
    intro v hv
    simp only [Problem.Query.fiberLift, Prod.fst_zero, Prod.snd_zero, zero_add]
    exact fixed v hv

end OAI.MathematicalPhysics.NewtonianGravity.One.Straight
