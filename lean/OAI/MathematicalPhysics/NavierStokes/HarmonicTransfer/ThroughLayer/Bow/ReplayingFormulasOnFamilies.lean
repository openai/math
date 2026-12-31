module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.SpoolAlgebra
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.Index

/-!
# Replaying the formulas on families

We need the evolution prescriptions to preserve

* discs,
* and separately, Chord.

Both can be viewed as nice subalgebras on *families* of fields
(possibly of different types). To see preservation for either
property the logic is identical; so let's prove it generically.
We express closure under pointwise limits, requiring convergence
only on a good subset (for discs, the open unit disc). This is
enough to pass e.g. to inverse as soon as we know smallness at
each good index. And we will supply closure properties for the
basic linear operations of the evolution.

Main results here in `Verse`:
* `build`: the invariant propagates to the recovered physical fields;
* `Play.drive`, `Tune.flux`, `Play.rate`, `Play.d0`, `Play.d1`: it then
  propagates to the sources and jump prescriptions.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.ThroughLayer.Bow
open Analysis.AsymptoticField Set FiberEquations
variable [Scale] {ι : Type}

section
open Filter Topology

/-- Sequentially closed real algebra on families. -/
structure Strand (D : Set ι) (A : ι → Type) [∀ i, NormedCommRing (A i)]
    [∀ i, NormedAlgebra 𝓒 (A i)] where
  Beat : (∀ i, A i) → Prop
  limit {f} {g : ℕ → ∀ i, A i} : (∀ n, Beat (g n)) →
    (∀ i ∈ D, Tendsto (fun n => g n i) atTop (𝓝 (f i))) → Beat f
  one : Beat (fun _ => 1)
  add {f g} : Beat f → Beat g → Beat (fun i => f i + g i)
  mul {f g} : Beat f → Beat g → Beat (fun i => f i * g i)
  smul (r : 𝓡) {f} : Beat f → Beat (fun i => (r : 𝓒) • f i)

variable {D : Set ι} {A : ι → Type} [∀ i, NormedCommRing (A i)]
    [∀ i, NormedAlgebra 𝓒 (A i)]

namespace Strand.Beat
variable {S : Strand D A} {f g : ∀ i, A i}

theorem congr (h : S.Beat f) (e : ∀ i ∈ D, f i = g i) : S.Beat g :=
  S.limit (g := fun _ => f) (fun _ => h) (fun i hi => e i hi ▸ tendsto_const_nhds)

theorem one : S.Beat (fun _ => 1) := S.one

theorem add (h : S.Beat f) (k : S.Beat g) :
    S.Beat (fun i => f i + g i) := S.add h k

theorem mul (h : S.Beat f) (k : S.Beat g) :
    S.Beat (fun i => f i * g i) := S.mul h k

theorem neg (h : S.Beat f) : S.Beat (fun i => -f i) := by
  simpa only [map_neg, map_one, neg_smul, one_smul] using S.smul (-1) h

theorem sub (h : S.Beat f) (k : S.Beat g) :
    S.Beat (fun i => f i - g i) := by simpa only [sub_eq_add_neg] using h.add k.neg

theorem pow (h : S.Beat f) (n : ℕ) : S.Beat (fun i => f i ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact .one
  | succ n ih => simp only [pow_succ]; exact ih.mul h

theorem zero : S.Beat (fun _ => 0) := by simpa only [sub_self] using one.sub S.one

theorem two : S.Beat (fun _ => 2) := by
  simpa only [one_add_one_eq_two] using one.add S.one

theorem three : S.Beat (fun _ => 3) :=
  (two.add S.one).congr (fun _ _ => by norm_num)

theorem frac (h : S.Beat f) (n : ℕ) : S.Beat (fun i => (n : 𝓒)⁻¹ • f i) := by
  simpa only [map_inv₀, map_natCast] using S.smul (n : 𝓡)⁻¹ h

theorem half (h : S.Beat f) : S.Beat (fun i => (2⁻¹ : 𝓒) • f i) := by
  simpa only [Nat.cast_ofNat] using h.frac 2

theorem third (h : S.Beat f) : S.Beat (fun i => (3⁻¹ : 𝓒) • f i) := by
  simpa only [Nat.cast_ofNat] using h.frac 3

theorem series {g : ℕ → ∀ i, A i} (h : ∀ n, S.Beat (g n))
    (w : ∀ i ∈ D, HasSum (fun n => g n i) (f i)) : S.Beat f := by
  refine S.limit (g := fun N i => ∑ n ∈ Finset.range N, g n i) ?_
    (fun i hi => (w i hi).tendsto_sum_nat)
  intro N
  induction N with
  | zero => simpa using (zero (S := S))
  | succ N ih => simpa only [Finset.sum_range_succ] using ih.add (h N)

variable [∀ i, CompleteSpace (A i)]

theorem inverse (h : S.Beat f) (e : ∀ i ∈ D, ‖f i - 1‖ < 1) :
    S.Beat (fun i => Ring.inverse (f i)) :=
  series (fun n => (one.sub h).pow n) (fun i hi => hasSum_inverse (e i hi))

variable [∀ i, IsUltrametricDist (A i)]

theorem root {a b c} (ha : S.Beat a) (hb : S.Beat b) (hc : S.Beat c)
    (na : ∀ i ∈ D, ‖a i‖ < 1)
    (nb : ∀ i ∈ D, ‖b i‖ ≤ 1) (nc : ∀ i ∈ D, ‖c i‖ ≤ 1) :
    S.Beat (fun i => Cub.root (a i) (b i) (c i)) := by
  refine S.limit (g := fun n i => Cub.approx (a i) (b i) (c i) n) ?_
    (fun i hi => Cub.tendsto (na i hi) (nb i hi) (nc i hi))
  intro n
  induction n with
  | zero => exact zero
  | succ n ih => exact (ha.add (hb.mul (ih.pow 2))).add (hc.mul (ih.pow 3))

theorem sqrt [∀ i, NormOneClass (A i)]
    (h : S.Beat f) (e : ∀ i ∈ D, ‖f i - 1‖ < 1) : S.Beat (fun i => Cub.sqrt (f i)) := by
  have m : S.Beat (fun _ => Cub.half) :=
    one.half.congr fun _ _ => by rw [Algebra.smul_def, mul_one]; rfl
  exact one.add (root (m.mul (h.sub one)) m.neg zero (fun i hi => Cub.half_small (e i hi))
    (fun _ _ => by rw [norm_neg, Cub.norm_half]) (fun _ _ => by simp))

end Strand.Beat
end

variable {B L C : ι → Type}
    [∀ i, NormedCommRing (B i)] [∀ i, NormedAlgebra 𝓒 (B i)]
    [∀ i, NormedCommRing (L i)] [∀ i, NormedAlgebra 𝓒 (L i)]
    [∀ i, NormedCommRing (C i)] [∀ i, NormedAlgebra 𝓒 (C i)]
    {X E : Type} [NormedCommRing E]

/-- Three strands and compatibility with the primitive operations. -/
structure Verse (D : Set ι)
    (p : ∀ i, Page X (B i) (L i) E)
    (g : ∀ i, Reel (B i) (L i))
    (c : ∀ i, Column X (B i) (C i) E) where
  base : Strand D B
  lane : Strand D L
  cloud : Strand D C
  R : base.Beat fun i => (g i).wall.R
  Z : base.Beat fun i => (g i).wall.Z
  nr : base.Beat fun i => (g i).wall.nr
  nz : base.Beat fun i => (g i).wall.nz
  ri : base.Beat fun i => (g i).ri
  gi : base.Beat fun i => (g i).gi
  free : lane.Beat fun i => (g i).free
  H : cloud.Beat fun i => (c i).H
  dt {f} : base.Beat f → base.Beat (fun i => (p i).dt (f i))
  dx {f} : base.Beat f → base.Beat (fun i => (p i).dx (f i))
  da {f} : base.Beat f → base.Beat (fun i => (p i).da (f i))
  dtL {f} : lane.Beat f → lane.Beat (fun i => (p i).dtL (f i))
  dxL {f} : lane.Beat f → lane.Beat (fun i => (p i).dxL (f i))
  daL {f} : lane.Beat f → lane.Beat (fun i => (p i).daL (f i))
  dq {f} : lane.Beat f → lane.Beat (fun i => (p i).dq (f i))
  mount {f} : lane.Beat f → lane.Beat (fun i => (p i).mount (f i))
  total {f} : lane.Beat f → base.Beat (fun i => (p i).total (f i))
  lift {f} : base.Beat f → lane.Beat (fun i => (p i).lift (f i))
  dtC {f} : cloud.Beat f → cloud.Beat (fun i => (c i).dt (f i))
  dxC {f} : cloud.Beat f → cloud.Beat (fun i => (c i).dx (f i))
  dhC {f} : cloud.Beat f → cloud.Beat (fun i => (c i).dh (f i))
  trC {f} : cloud.Beat f → base.Beat (fun i => (c i).tr (f i))
  liftC {f} : base.Beat f → cloud.Beat (fun i => (c i).lift (f i))
  scalar {f} : lane.Beat f → lane.Beat (fun i => (g i).invsq • f i)

namespace Verse
variable {D : Set ι}
    {p : ∀ i, Page X (B i) (L i) E}
    {g : ∀ i, Reel (B i) (L i)}
    {c : ∀ i, Column X (B i) (C i) E}
    (v : Verse D p g c)

/-- The invariant on all components of the solver state. -/
structure Song (y : ∀ i, Spool (B i) (L i)) : Prop where
  H : v.base.Beat fun i => (y i).H
  w : v.lane.Beat fun i => (y i).w
  ell : v.lane.Beat fun i => (y i).ell
  m : v.lane.Beat fun i => (y i).m
  X : v.lane.Beat fun i => (y i).X
  A : v.lane.Beat fun i => (y i).A

open Filter Topology in
theorem limit {y : ∀ i, Spool (B i) (L i)} {Y : ℕ → ∀ i, Spool (B i) (L i)}
    (h : ∀ n, v.Song (Y n))
    (t : ∀ i ∈ D, Tendsto (fun n => Y n i) atTop (𝓝 (y i))) : v.Song y where
  H := v.base.limit (fun n => (h n).H) (fun i hi => (t i hi).fst_nhds.fst_nhds)
  w := v.lane.limit (fun n => (h n).w) (fun i hi => (t i hi).fst_nhds.snd_nhds.fst_nhds)
  ell := v.lane.limit (fun n => (h n).ell) (fun i hi => (t i hi).fst_nhds.snd_nhds.snd_nhds)
  m := v.lane.limit (fun n => (h n).m) (fun i hi => (t i hi).snd_nhds.fst_nhds)
  X := v.lane.limit (fun n => (h n).X) (fun i hi => (t i hi).snd_nhds.snd_nhds.fst_nhds)
  A := v.lane.limit (fun n => (h n).A) (fun i hi => (t i hi).snd_nhds.snd_nhds.snd_nhds)

/-- The invariant on all air fields. -/
structure Tune (w : ∀ i, Air (C i)) : Prop where
  φ : v.cloud.Beat fun i => (w i).φ
  r : v.cloud.Beat fun i => (w i).v.r
  z : v.cloud.Beat fun i => (w i).v.z
  a : v.cloud.Beat fun i => (w i).v.a

/-- ... on all fields of the physical story. -/
abbrev Play (s) := StoryFamily v.base.Beat v.lane.Beat s

abbrev Reach (D : Set ι) (f : ∀ i, B i) := ∀ i ∈ D, ‖f i‖ < Column.reach

/-! ## Taylor -/

private theorem term {f r} (hf : v.cloud.Beat f) (hr : v.base.Beat r) (n : ℕ) :
    v.base.Beat (fun i => (c i).term (r i) n (f i)) := by
  induction n generalizing f with
  | zero => simp only [Tube.term_zero]; exact v.trC hf
  | succ n ih =>
    simp only [Tube.term_succ, Tube.intTerm_apply]
    exact (hr.mul (ih (v.dhC hf))).frac _

section
variable [∀ i, CompleteSpace (B i)] [∀ i, (c i).toTube.Sound]

theorem eval {f r} (hf : v.cloud.Beat f) (hr : v.base.Beat r) (e : Reach D r) :
    v.base.Beat (fun i => (c i).eval (r i) (f i)) :=
  .series (v.term hf hr) (fun i hi => (c i).hasSum_eval (e i hi) _)

theorem prim {f r} (hf : v.cloud.Beat f) (hr : v.base.Beat r) (e : Reach D r) :
    v.base.Beat (fun i => (c i).prim (r i) (f i)) := by
  refine .series (g := fun n i => (c i).intTerm (r i) n (f i)) ?_
    (fun i hi => (c i).hasSum_prim (e i hi) _)
  intro n
  simp only [Tube.intTerm_apply]
  exact (hr.mul (v.term hf hr _)).frac _

end

/-! ## Geometry -/

theorem b : v.base.Beat (fun i => (g i).b) := v.ri.mul v.gi

private theorem gauge : v.base.Beat (fun i => (g i).wall.g (p i).dx 0) := by
  have r := (v.dx v.R).add (Strand.Beat.zero.mul (v.dx v.nr))
  have z := (v.dx v.Z).add (Strand.Beat.zero.mul (v.dx v.nz))
  exact (v.nr.mul z).sub (v.nz.mul r)

private theorem slope : v.base.Beat (fun i => (g i).wall.gSlope (p i).dx) :=
  (v.nr.mul (v.dx v.nz)).sub (v.nz.mul (v.dx v.nr))

private theorem q : v.base.Beat (fun i => (g i).wall.q (p i).dx) :=
  ((v.nr.mul v.gauge).add (v.R.mul v.slope)).half

private theorem cubic : v.base.Beat (fun i => (g i).wall.c (p i).dx) :=
  (v.nr.mul v.slope).third

theorem quad : v.base.Beat (fun i => (g i).Q (p i)) := v.b.mul v.q

theorem cube : v.base.Beat (fun i => (g i).C (p i)) := v.b.mul v.cubic

theorem area {f} (h : v.base.Beat f) :
    v.base.Beat (fun i => (g i).wall.area (p i).dx (f i)) := by
  simp only [Wall.area_cubic, Wall.jac, Wall.r, zero_mul, add_zero]
  exact (((v.R.mul v.gauge).mul h).add (v.q.mul (h.pow 2))).add (v.cubic.mul (h.pow 3))

theorem radius {f} (h : v.lane.Beat f) :
    v.lane.Beat (fun i => (p i).r (g i).wall (f i)) :=
  (v.lift v.R).add (h.mul (v.lift v.nr))

theorem axis {f} (h : v.lane.Beat f) :
    v.lane.Beat (fun i => (p i).z (g i).wall (f i)) :=
  (v.lift v.Z).add (h.mul (v.lift v.nz))

abbrev Shaped (D : Set ι) (p : ∀ i, Page X (B i) (L i) E) (g : ∀ i, Reel (B i) (L i)) :=
  ∀ i ∈ D, (g i).Shape (p i)

theorem lower [∀ i, CompleteSpace (B i)] [∀ i, IsUltrametricDist (B i)]
    (shape : Shaped D p g) {f} (h : v.base.Beat f) (e : ∀ i ∈ D, ‖f i‖ < 1) :
    v.base.Beat (fun i => (g i).lower (p i) (f i)) :=
  h.root v.quad.neg v.cube.neg e
    (fun i hi => (norm_neg _).trans_le (shape i hi).Q)
    (fun i hi => (norm_neg _).trans_le (shape i hi).C)

section
variable [∀ i, CompleteSpace (L i)] [∀ i, IsUltrametricDist (L i)]

theorem lowerL (shape : Shaped D p g)
    {f} (h : v.lane.Beat f) (e : ∀ i ∈ D, ‖f i‖ < 1) :
    v.lane.Beat (fun i => (g i).lowerL (p i) (f i)) :=
  h.root (v.lift v.quad).neg (v.lift v.cube).neg e
    (fun i hi => (norm_neg _).trans_le (shape i hi).lQ)
    (fun i hi => (norm_neg _).trans_le (shape i hi).lC)

theorem jacInv (shape : Shaped D p g)
    {f} (h : v.lane.Beat f) (e : ∀ i ∈ D, ‖f i‖ < 1) :
    v.lane.Beat (fun i => (g i).jacInv (p i) (f i)) := by
  have δ : v.lane.Beat (fun i => (g i).delta (p i) (f i)) := by
    have a := (Strand.Beat.two.mul (v.lift v.quad)).mul h
    exact a.add ((Strand.Beat.three.mul (v.lift v.cube)).mul (h.pow 2))
  exact (v.lift v.b).mul ((v.lane.one.add δ).inverse
    (fun i hi => by rw [add_sub_cancel_left]; exact Reel.delta_small (shape i hi) (e i hi)))

end

/-! ## Air -/

private theorem er : v.cloud.Beat
    (fun i => ((c i).wall (g i).wall).er (c i).dx (c i).H) :=
  (v.dxC (v.liftC v.R)).add (v.H.mul (v.dxC (v.liftC v.nr)))

private theorem ez : v.cloud.Beat
    (fun i => ((c i).wall (g i).wall).ez (c i).dx (c i).H) :=
  (v.dxC (v.liftC v.Z)).add (v.H.mul (v.dxC (v.liftC v.nz)))

private theorem rC : v.cloud.Beat (fun i => ((c i).wall (g i).wall).r (c i).H) :=
  (v.liftC v.R).add (v.H.mul (v.liftC v.nr))

variable {v}

namespace Tune
variable {w : ∀ i, Air (C i)} (h : v.Tune w)
include h

private theorem N : v.base.Beat (fun i => (c i).N (g i).wall (w i).v) :=
  v.trC (v.rC.mul ((v.ez.mul h.r).sub (v.er.mul h.z)))

variable [∀ i, CompleteSpace (B i)] [∀ i, (c i).toTube.Sound]
variable {u} (k : v.base.Beat u) (e : Reach D u)
include k e

theorem K : v.base.Beat (fun i => (c i).K (g i).wall (u i) (w i).v) :=
  v.prim (v.rC.mul (((v.liftC v.nr).mul h.z).sub ((v.liftC v.nz).mul h.r))) k e

theorem G : v.base.Beat (fun i => (c i).G (g i).wall (u i) (w i).v) := by
  have g := ((v.liftC v.nr).mul v.ez).sub ((v.liftC v.nz).mul v.er)
  exact v.prim (g.mul h.a) k e

theorem bern : v.base.Beat (fun i => (c i).b (g i).wall (u i) (w i).v) := by
  have a := ((v.liftC v.nr).mul h.r).add ((v.liftC v.nz).mul h.z)
  have b := ((v.eval h.r k e).pow 2).add ((v.eval h.z k e).pow 2)
  exact (v.prim (v.dtC a) k e).neg.sub (b.add ((v.eval h.a k e).pow 2)).half

theorem pressure :
    v.base.Beat (fun i => (g i).pressure (p i) (c i) (w i) (u i)) :=
  (h.bern k e).sub (v.dt (v.trC h.φ))

theorem flux :
    v.base.Beat (fun i => (g i).flux (p i) (c i) (w i) (u i)) :=
  (h.N.sub (v.dx (h.K k e))).sub (v.da (h.G k e))

end Tune

/-! ## Emitting jumps -/

abbrev Low (D : Set ι) (S : ∀ i, Story (B i) (L i)) :=
  ∀ b, Reach D (fun i => ((S i).rim b).h)

namespace Play
variable {S : ∀ i, Story (B i) (L i)} (h : v.Play S)
include h

theorem read : v.Song (fun i => (g i).read (p i) (S i)) where
  H := v.ri.mul (v.area (h.rimH .inner))
  w := h.u.sub v.free
  ell := ((v.lift v.R).pow 2).mul h.v
  m := h.m
  X := h.wx
  A := h.wa.sub .one

variable [∀ i, CompleteSpace (B i)] [∀ i, (c i).toTube.Sound]
variable (e : Low D S) {w : ∀ i, Side → Air (C i)} (k : ∀ b, v.Tune (fun i => w i b))
include e k

theorem rate : v.base.Beat (fun i => (g i).jRate (c i) (S i) (w i)) := by
  have r b := (k b).bern (h.rimH b) (e b)
  exact ((r .outer).sub (r .inner)).sub ((h.rimP .outer).sub (h.rimP .inner))

theorem d0 : v.base.Beat (fun i => (g i).d0 (p i) (c i) (S i) (w i)) := by
  have r b := (k b).G (h.rimH b) (e b)
  exact (v.dt (v.total h.m)).add (v.da ((r .outer).sub (r .inner)))

theorem d1 : v.base.Beat (fun i => (g i).d1 (c i) (S i) (w i)) := by
  have r b := (k b).K (h.rimH b) (e b)
  exact v.ri.mul ((r .outer).sub (r .inner))

end Play

/-! ## Recovery and drive -/

variable (v)

theorem along {f} (h : v.lane.Beat f) :
    v.lane.Beat (fun i => (g i).along (p i) (f i)) :=
  (v.dtL h).add (v.free.mul (v.dxL h))

/-- Film and thread family properties before normalization and pressure. -/
structure Prelude (S : ∀ i, Story (B i) (L i)) : Prop where
  u : v.lane.Beat fun i => (S i).film.u
  vel : v.lane.Beat fun i => (S i).film.v
  w : v.lane.Beat fun i => (S i).film.w
  m : v.lane.Beat fun i => (S i).film.m
  h : v.lane.Beat fun i => (S i).film.h
  wx : v.lane.Beat fun i => (S i).thread.wx
  wa : v.lane.Beat fun i => (S i).thread.wa
  wq : v.lane.Beat fun i => (S i).thread.wq

structure Triple (t : ∀ i, Trip (L i)) : Prop where
  r : v.lane.Beat fun i => (t i).r
  z : v.lane.Beat fun i => (t i).z
  a : v.lane.Beat fun i => (t i).a

variable {v} {S : ∀ i, Story (B i) (L i)} {a : ∀ i, L i}
variable {y : ∀ i, Spool (B i) (L i)}

namespace Prelude
variable (mvt : v.Prelude S)
include mvt

theorem conv {f} (hf : v.lane.Beat f) :
    v.lane.Beat (fun i => (p i).D (S i).film (f i)) := by
  have a := (v.dtL hf).add (mvt.u.mul (v.dxL hf))
  exact (a.add (mvt.vel.mul (v.daL hf))).add (mvt.w.mul (v.dq hf))

theorem along {f} (hf : v.lane.Beat f) :
    v.lane.Beat (fun i => (p i).along (S i).thread (f i)) :=
  ((mvt.wx.mul (v.dxL hf)).add (mvt.wa.mul (v.daL hf))).add (mvt.wq.mul (v.dq hf))

theorem tangent :
    v.Triple (fun i => (p i).tangent (g i).wall (S i).film.h (S i).thread) :=
  ⟨mvt.along (v.radius mvt.h), mvt.along (v.axis mvt.h), (v.radius mvt.h).mul mvt.wa⟩

theorem tilt : v.lane.Beat (fun i => (g i).tilt (p i) (S i)) := by
  have t := mvt.tangent
  exact ((v.lift v.ri).pow 2).mul (((t.r.pow 2).add (t.z.pow 2)).add (t.a.pow 2))

theorem velocity : v.Triple (fun i => (p i).velocity (g i).wall (S i).film) :=
  ⟨mvt.conv (v.radius mvt.h), mvt.conv (v.axis mvt.h), (v.radius mvt.h).mul mvt.vel⟩

theorem accel : v.Triple (fun i => (p i).accel (g i).wall (S i).film) := by
  have d := mvt.velocity
  exact ⟨(mvt.conv d.r).sub (d.a.mul mvt.vel), mvt.conv d.z,
    (mvt.conv d.a).add (d.r.mul mvt.vel)⟩

variable (kk : v.lane.Beat fun i => (S i).thread.k)
include kk

theorem direction :
    v.Triple (fun i => (p i).direction (g i).wall (S i).film.h (S i).thread) :=
  ⟨kk.mul mvt.tangent.r, kk.mul mvt.tangent.z, kk.mul mvt.tangent.a⟩

variable (ha : v.lane.Beat a)
include ha

theorem tension :
    v.Triple (fun i => (p i).tension (g i).wall (a i) (S i).film.h (S i).thread) := by
  have d := mvt.direction kk
  exact ⟨ha.mul ((mvt.along d.r).sub (d.a.mul mvt.wa)), ha.mul (mvt.along d.z),
    ha.mul ((mvt.along d.a).add (d.r.mul mvt.wa))⟩

theorem inert : v.Triple (fun i => (g i).inert (p i) (a i) (S i)) := by
  have f := mvt.accel
  have t := mvt.tension kk ha
  exact ⟨f.r.sub t.r, f.z.sub t.z, f.a.sub t.a⟩

theorem source [∀ i, CompleteSpace (L i)] [∀ i, IsUltrametricDist (L i)]
    (shape : Shaped D p g) (low : ∀ i ∈ D, ‖(S i).film.h‖ < 1) :
    v.lane.Beat (fun i => (g i).source (p i) (a i) (S i)) := by
  have t := mvt.inert kk ha
  have n := ((v.lift v.nr).mul t.r).add ((v.lift v.nz).mul t.z)
  exact (mvt.m.neg.mul n).mul (v.jacInv shape mvt.h low)

end Prelude

namespace Song

theorem add {y'} (h : v.Song y) (k : v.Song y') : v.Song (fun i => y i + y' i) :=
  ⟨h.H.add k.H, h.w.add k.w, h.ell.add k.ell, h.m.add k.m, h.X.add k.X, h.A.add k.A⟩

theorem sub {y'} (h : v.Song y) (k : v.Song y') : v.Song (fun i => y i - y' i) :=
  ⟨h.H.sub k.H, h.w.sub k.w, h.ell.sub k.ell, h.m.sub k.m, h.X.sub k.X, h.A.sub k.A⟩

theorem flow (h : v.Song y) : v.Song (fun i => (g i).flow (p i) (y i)) :=
  ⟨v.dt h.H, v.along h.w, v.along h.ell, v.along h.m, v.along h.X, v.along h.A⟩

end Song

namespace Play
variable (h : v.Play S)
include h

private theorem pre : v.Prelude S :=
  ⟨h.u, h.v, h.w, h.m, h.h, h.wx, h.wa, h.wq⟩

private theorem continuity :
    v.lane.Beat (fun i => (p i).continuity (S i).film) := by
  have a := (v.dtL h.m).add (v.dxL (h.m.mul h.u))
  exact (a.add (v.daL (h.m.mul h.v))).add (v.dq (h.m.mul h.w))

theorem drive (ha : v.lane.Beat a) {f} (hf : v.base.Beat f) :
    v.Song (fun i => (g i).drive (p i) (a i) (S i) (f i)) := by
  have d := h.pre.inert h.k ha
  have t := h.read.flow
  have r := v.radius h.h
  have z := v.axis h.h
  constructor
  · exact v.ri.mul hf
  · have k := ((v.dxL h.pressure).add ((v.dxL r).mul d.r)).add ((v.dxL z).mul d.z)
    exact t.w.sub (v.scalar k)
  · have k := ((v.daL h.pressure).add ((v.daL r).mul d.r)).add ((v.daL z).mul d.z)
    exact t.ell.sub (k.add (r.mul d.a))
  · exact t.m.sub h.continuity
  · exact t.X.sub ((h.pre.conv h.wx).sub (h.pre.along h.u))
  · exact t.A.sub ((h.pre.conv h.wa).sub (h.pre.along h.v))

end Play

variable [∀ i, CompleteSpace (B i)] [∀ i, CompleteSpace (L i)]
    [∀ i, IsUltrametricDist (B i)] [∀ i, IsUltrametricDist (L i)]
    [∀ i, NormOneClass (L i)] [∀ i, (c i).toTube.Sound]

/-- Replay in evaluation order. -/
theorem build {w : ∀ i, Air (C i)}
    (shape : Shaped D p g)
    (small : ∀ i ∈ D, (g i).Small (p i) (y i))
    (tilt : ∀ i ∈ D, ‖(g i).tilt (p i) (S i) - 1‖ < 1)
    (inner : Reach D (fun i => (S i).inner.h))
    (low : ∀ i ∈ D, ‖(S i).film.h‖ < 1)
    (b : ∀ i ∈ D, (g i).Built (p i) (a i) ((g i).pressure (p i) (c i) (w i)) (y i) (S i))
    (ha : v.lane.Beat a) (hw : v.Tune w) (t : v.Song y) :
    v.Play S := by
  have start := v.gi.mul t.H
  have hi : v.base.Beat (fun i => (S i).inner.h) :=
    (v.lower shape start (fun i h => (small i h).inner)).congr (fun i h => (b i h).inner.symm)
  have ho : v.base.Beat (fun i => (S i).outer.h) :=
    (v.lower shape (start.add (v.b.mul (v.total t.m)))
      (fun i h => (small i h).outer)).congr (fun i h => (b i h).outer.symm)
  have m : v.Prelude S := {
    u := (t.w.add v.free).congr fun i h => (b i h).u.symm
    vel := (((v.lift v.ri).pow 2).mul t.ell).congr fun i h => (b i h).v.symm
    w := .congr .zero fun i h => (b i h).w.symm
    m := t.m.congr fun i h => (b i h).m.symm
    h :=
      (v.lowerL shape ((v.lift start).add ((v.lift v.b).mul (v.mount t.m)))
        (fun i h => (small i h).layer)).congr fun i h => (b i h).h.symm
    wx := t.X.congr fun i h => (b i h).wx.symm
    wa := (t.A.add .one).congr fun i h => (b i h).wa.symm
    wq := .congr .zero fun i h => (b i h).wq.symm
  }
  have k : v.lane.Beat (fun i => (S i).thread.k) :=
    ((v.lift v.ri).mul ((m.tilt.inverse tilt).sqrt (fun i h =>
      (norm_inverse_sub_one_le (tilt i h)).trans_lt (tilt i h)))).congr fun i h => (b i h).k.symm
  have src := m.source k ha shape low
  have pi : v.base.Beat (fun i => (S i).inner.p) :=
    (hw.pressure hi inner).congr fun i h => (b i h).pi.symm
  refine ⟨m.u, m.vel, m.w, m.m, m.h, ?_, m.wx, m.wa, m.wq, k, ?_, ?_⟩
  · exact ((v.lift pi).add (v.mount src)).congr fun i h => (b i h).press.symm
  · exact fun | .inner => hi | .outer => ho
  · exact fun
      | .inner => pi
      | .outer => (pi.add (v.total src)).congr fun i h => (b i h).po.symm

end Verse
end HarmonicTransfer.ThroughLayer.Bow

end

end OAI.MathematicalPhysics.NavierStokes
