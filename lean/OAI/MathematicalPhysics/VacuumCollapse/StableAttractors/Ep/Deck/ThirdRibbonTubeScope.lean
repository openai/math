module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcInterpolate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochCarrier
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcX

import Mathlib.Analysis.Normed.Module.FiniteDimension
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFamily
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcOnFiber
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord

/-!
# Three tiers of symbol bounds

We build extensively by composing maps that have several symbol
bounds at once. They often propagate together; hence the packaging
here. All at a point.

* `Scope`: the setting, with a **high** `K` tier (up to subpowers of `K`)
  at costs `c`, a **low** `K` tier at (typically much cheaper) costs
  `b`, and a **compact** tier (for ordinary bounds) at costs 1.
  Low and compact have derivative cutoffs. High and low also control
  squarefree parameter variation.

  E.g. `Deck.here` for estimating the tube embedding:
  high cost slow cap `R`, low cost inverse shutter width.
  Or `Deck.raw` for estimating it as function of ruling label and
  clock: anisotropic high costs, low cost 1.

* `Solid` bound: all three tiers with a common amplitude.
  `Glide`: also high estimates gain `R` on all
  positive-order derivatives. `Air` and `Fast` are variants
  (intended for time coordinates): no compact tier bound on the
  value itself; always amplitude 1.

* `Path`: suitable to pull back estimates across scopes by composition
  (`Fits` on every tier).

* `Gap`: a technique to upgrade estimates by charging higher costs
  for parameter variation.

At amplitude 1, with `R` at least order one:

```
                        Solid <------- Glide
                          |              |
                          v              v
                         Air <--------- Fast --------> Path R 1
```

A `Path` alone does not constrain values, but given a value bound
can be enough to go back to `Fast` or `Glide`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Deck

set_option autoImplicit false

public section
noncomputable section

open scoped Accelerate
open scoped Dominance

open Set Filter Function Topology

variable {n : ℕ}

/-! ## From family to slice -/

section

variable {P E F : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {p : ℋ P} {x : ℋ E} {f : ℋ (P → E → F)}

theorem local_fiber {z : ℋ (P × E)} (hf : UCAt ⊤ (uncurry f) z) (k : ℕ) :
    Ev (∀ᶠ y : P × E in 𝓝 z, CAt k (f y.1) y.2) := by
  evt [hf k le_top] with hh
  exact (hh.eventually (by simp)).mono fun y hy =>
    hy.comp (f := fun x => (y.1, x)) y.2 (contDiffAt_const.prodMk contDiffAt_id)

theorem slice_uc (hf : UCAt ⊤ (uncurry f) (p, x)) :
    UCAt ⊤ (f p) x :=
  fun k _ => (local_fiber hf k).mono fun h => h.self_of_nhds

theorem slice_diff (hf : UCAt ⊤ (uncurry f) (p, x)) :
    Ev (∀ᶠ z : P × E in 𝓝 (p, x), DifferentiableAt ℝ (f z.1) z.2) := by
  evt [local_fiber hf 1] with hh
  exact hh.mono fun _ h => h.differentiableAt (by decide)

end

/-! ## Changes in parameter costs -/

/-- `Weaker a b`: charging `b` would be a weaker estimate (other costs fixed). -/
@[expose] def Weaker (a b : ℋ (X n)) : Prop :=
  ∀ i : Fin n, K.g.Dom (a i) (b i)

/-- Transfer with margin. A positive-order parameter derivative pays. -/
@[expose] def Gap (R : ℋ ℝ) (a b : ℋ (X n)) : Prop :=
  ∀ i : Fin n, K.g.Dom (a i) (R⁻¹ ^ 10000 * b i)

theorem Weaker.refl (a : ℋ (X n)) : Weaker a a := fun _ => .refl

theorem Weaker.trans {a b c : ℋ (X n)} (h : Weaker a b) (h' : Weaker b c) :
    Weaker a c := fun i => (h i).trans (h' i)

theorem Gap.incl {R : ℋ ℝ} {a b : ℋ (X n)} (h : Gap R a b) (hr : Ev (1 ≤ R)) :
    Weaker a b := fun i => by dominance only [h i, hr]

/-! ## Scopes -/

section tiers

variable {I J : Type}

/-- Point and cost data in a three-tier estimate, with isotropic low cost.
Plot point `p`, space point `x`. Parameter costs `pc`, high and low spatial costs `c`, `b`.
Order limits for low and compact tiers: `k`, `j`. -/
structure Scope (n : ℕ) (E I : Type) where
  p : ℋ (X n)
  x : ℋ E
  pc : ℋ (X n)
  c : ℋ (I → ℝ)
  b : ℋ ℝ
  k : ℕ∞
  j : ℕ∞

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E I]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- `Sym` bounds, three tiers at amplitude `s`. -/
structure Scope.Solid (S : Scope n E I)
    (f : ℋ (X n → E → F)) (s : ℋ ℝ) : Prop where
  high : K.g.Sym ⊤ (uncurry f) (S.p, S.x) (Sum.elim S.pc S.c) s Mask.simple.left
  low : K.g.Sym S.k (uncurry f) (S.p, S.x) (Sum.elim S.pc (fun _ => S.b)) s Mask.simple.left
  compact : ordinary.Sym S.j (f S.p) S.x 1 s

/-- Suitable to pull back estimates at high costs `d` and low cost `l`, see `Scope.into`. -/
structure Scope.Path [Axes F J] (S : Scope n E I)
    (f : ℋ (X n → E → F)) (d : ℋ (J → ℝ)) (l : ℋ ℝ) : Prop where
  high : K.g.Fits ⊤ (uncurry f) (S.p, S.x) (Sum.elim S.pc S.c) d Mask.simple.left
  low : K.g.Fits S.k (uncurry f) (S.p, S.x) (Sum.elim S.pc (fun _ => S.b))
    (fun _ => l) Mask.simple.left
  compact : ordinary.Fits S.j (f S.p) S.x 1 1

/-- The scope to compose with. -/
@[expose] def Scope.into (S : Scope n E I)
    (f : ℋ (X n → E → F)) (d : ℋ (J → ℝ)) (l : ℋ ℝ) : Scope n F J :=
  ⟨S.p, f S.p S.x, S.pc, d, l, S.k, S.j⟩

namespace Scope

/-- Also saves a factor `R` on all positive-order derivatives in the high tier. -/
structure Glide (S : Scope n E I) (R : ℋ ℝ) (f : ℋ (X n → E → F)) (s : ℋ ℝ) : Prop
    extends S.Solid f s where
  glide : K.g.Drift ⊤ (uncurry f) (S.p, S.x) (Sum.elim S.pc S.c) (s * R⁻¹) Mask.simple.left

/-- Allowing noncompact zeroth derivative. -/
structure Air (S : Scope n E I) (f : ℋ (X n → E → F)) : Prop where
  high : K.g.Sym ⊤ (uncurry f) (S.p, S.x) (Sum.elim S.pc S.c) 1 Mask.simple.left
  low : K.g.Sym S.k (uncurry f) (S.p, S.x) (Sum.elim S.pc (fun _ => S.b)) 1 Mask.simple.left
  wind : ordinary.Drift S.j (f S.p) S.x 1 1

/-- `Air`, saving `R` as in `Glide`. -/
structure Fast (S : Scope n E I) (R : ℋ ℝ) (f : ℋ (X n → E → F)) : Prop
    extends S.Air f where
  glide : K.g.Drift ⊤ (uncurry f) (S.p, S.x) (Sum.elim S.pc S.c) R⁻¹ Mask.simple.left

variable {S : Scope n E I} {s z : ℋ ℝ} {f : ℋ (X n → E → F)}
  {d : ℋ (J → ℝ)} {l : ℋ ℝ}
  {R : ℋ ℝ}

/-! ### Conversions -/

theorem Solid.air (hf : S.Solid f 1) : S.Air f :=
  ⟨hf.high, hf.low, hf.compact.drift⟩

theorem Glide.fast (hf : S.Glide R f 1) : S.Fast R f :=
  ⟨hf.air, hf.glide.mono (by dominance only)⟩

theorem Fast.path [Axes F J] (hf : S.Fast R f) : S.Path f (fun _ => R) 1 :=
  ⟨hf.glide.fits (fun _ => by dominance only), hf.low.drift.fits_one, hf.wind.fits_one⟩

theorem Glide.path [Axes F J] (hf : S.Glide R f 1) :
    S.Path f (fun _ => R) 1 :=
  hf.fast.path

theorem Path.to_fast [Axes F J] [Fintype J]
    (hf : S.Path f (fun _ => R) 1)
    (hr : K.g.Dom (1 : ℋ ℝ) R)
    (hv : K.g.Dom (f S.p S.x) 1) :
    S.Fast R f := by
  have h := hf.high.drift (by dominance only [hr])
  exact ⟨⟨(h.mono (by dominance only [hr])).sym hv, hf.low.drift_one.sym hv,
    hf.compact.drift_one⟩, h⟩

theorem Path.to_glide [Axes F J] [Fintype J]
    (hf : S.Path f (fun _ => R) 1)
    (hr : K.g.Dom (1 : ℋ ℝ) R)
    (hv : ordinary.Dom (f S.p S.x) 1) :
    S.Glide R f 1 := by
  have h := hf.to_fast hr hv.of_ordinary
  exact ⟨⟨h.high, h.low, h.wind.sym hv⟩, h.glide.mono (by dominance only)⟩

theorem Solid.glide_one (hf : S.Solid f s) : S.Glide 1 f s :=
  ⟨hf, hf.high.drift.mono (by dominance only)⟩

/-! ### Solid bounds -/

namespace Solid

theorem val (hf : S.Solid f s) : ordinary.Dom (f S.p S.x) s := hf.compact.val

theorem mono (hf : S.Solid f s) (hs : ordinary.Dom s z) : S.Solid f z where
  high := hf.high.mono hs.of_ordinary
  low := hf.low.mono hs.of_ordinary
  compact := hf.compact.mono hs

theorem pair (hf : S.Solid f s) {g : ℋ (X n → E → G)} (hg : S.Solid g s) :
    S.Solid (fun q x => (f q x, g q x)) s where
  high := hf.high.prodMk hg.high
  low := hf.low.prodMk hg.low
  compact := hf.compact.prodMk hg.compact

theorem clm (hf : S.Solid f s) (L : F →L[ℝ] G) :
    S.Solid (fun q x => L (f q x)) s where
  high := hf.high.clm L
  low := hf.low.clm L
  compact := hf.compact.clm L

theorem const {a : ℋ F} (ha : ordinary.Dom a s) :
    S.Solid (fun _ _ => a) s where
  high := .const ha.of_ordinary
  low := .const ha.of_ordinary
  compact := .const ha

theorem fixed (a : F) : S.Solid (fun _ _ => a) 1 :=
  const (Gauge.Dom.const a)

theorem fst {f : ℋ (X n → E → F × G)} (hf : S.Solid f s) :
    S.Solid (fun q x => (f q x).1) s :=
  hf.clm (.fst ..)

theorem snd {f : ℋ (X n → E → F × G)} (hf : S.Solid f s) :
    S.Solid (fun q x => (f q x).2) s :=
  hf.clm (.snd ..)

theorem add {g : ℋ (X n → E → F)} (hf : S.Solid f s) (hg : S.Solid g s) :
    S.Solid (fun q x => f q x + g q x) s where
  high := hf.high.add hg.high
  low := hf.low.add hg.low
  compact := hf.compact.add hg.compact

theorem sub {g : ℋ (X n → E → F)} (hf : S.Solid f s) (hg : S.Solid g s) :
    S.Solid (fun q x => f q x - g q x) s where
  high := hf.high.sub hg.high
  low := hf.low.sub hg.low
  compact := hf.compact.sub hg.compact

theorem neg (hf : S.Solid f s) :
    S.Solid (fun q x => -f q x) s where
  high := hf.high.neg
  low := hf.low.neg
  compact := hf.compact.neg

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {g : ℋ (X n → E → G)}

theorem bilinear (hf : S.Solid f s) (hg : S.Solid g z) (B : F →L[ℝ] G →L[ℝ] H) :
    S.Solid (fun q x => B (f q x) (g q x)) (s * z) where
  high := hf.high.bilinear hg.high B
  low := hf.low.bilinear hg.low B
  compact := hf.compact.bilinear hg.compact B

theorem bilinear_one (hf : S.Solid f 1) (hg : S.Solid g 1) (B : F →L[ℝ] G →L[ℝ] H) :
    S.Solid (fun q x => B (f q x) (g q x)) 1 := by
  simpa only [mul_one] using hf.bilinear hg B

theorem smul {a : ℋ (X n → E → ℝ)} (ha : S.Solid a z) (hf : S.Solid f s) :
    S.Solid (fun q x => a q x • f q x) (z * s) :=
  ha.bilinear hf (ContinuousLinearMap.lsmul ℝ ℝ)

theorem times {f g : ℋ (X n → E → ℝ)} (hf : S.Solid f 1) (hg : S.Solid g 1) :
    S.Solid (fun q y => f q y * g q y) 1 :=
  (hf.smul hg).mono (by dominance only)

theorem congr (hf : S.Solid f s) {g : ℋ (X n → E → F)}
    (he : Ev (uncurry g =ᶠ[𝓝 (S.p, S.x)] uncurry f)) : S.Solid g s where
  high := hf.high.congr he
  low := hf.low.congr he
  compact := hf.compact.congr (by
    evt [he]
    exact he.comp_tendsto (tendsto_const_nhds.prodMk_nhds tendsto_id))

theorem eq (hf : S.Solid f s) {g : ℋ (X n → E → F)}
    (he : Ev (∀ q x, g q x = f q x)) : S.Solid g s :=
  hf.congr (he.mono fun h => Eventually.of_forall fun _ => h _ _)

theorem pi [Fintype J] {f : ℋ (X n → E → J → F)}
    (hf : ∀ i : J, S.Solid (fun q x => f q x i) s) : S.Solid f s where
  high := .pi fun i => (hf i).high
  low := .pi fun i => (hf i).low
  compact := .pi fun i => (hf i).compact

theorem apply [Fintype J] {f : ℋ (X n → E → J → F)}
    (hf : S.Solid f s) (i : J) : S.Solid (fun q x => f q x i) s :=
  hf.clm (.proj i)

theorem base (hf : S.Solid f s) :
    K.g.Sym S.k (f S.p) S.x (fun _ => S.b) s :=
  hf.low.onFiber

end Solid

/-- Loosen costs or lower derivative counts. -/
theorem Solid.change (hf : S.Solid f s)
    {pc : ℋ (X n)} {c : ℋ (I → ℝ)} {b : ℋ ℝ} {k j : ℕ∞}
    (hp : Weaker S.pc pc) (hc : ∀ i, K.g.Dom (S.c i) (c i))
    (hb : K.g.Dom S.b b) (hk : k ≤ S.k) (hj : j ≤ S.j) :
    ({ S with pc := pc, c := c, b := b, k := k, j := j } : Scope n E I).Solid f s where
  high := hf.high.cost (fun | .inl i => hp i | .inr i => hc i)
  low := (hf.low.lower hk).cost (fun | .inl i => hp i | .inr _ => hb)
  compact := hf.compact.lower hj

theorem Solid.weaken (hf : S.Solid f s) {pc : ℋ (X n)} (hp : Weaker S.pc pc) :
    ({ S with pc } : Scope n E I).Solid f s :=
  hf.change hp (fun _ => .refl) .refl le_rfl le_rfl

/-! ### Glide, Air, Fast -/

namespace Glide

theorem mono (hf : S.Glide R f s) (hz : ordinary.Dom s z) :
    S.Glide R f z where
  toSolid := hf.toSolid.mono hz
  glide := hf.glide.mono (by dominance only [hz])

theorem pair {g : ℋ (X n → E → G)}
    (hf : S.Glide R f s) (hg : S.Glide R g s) :
    S.Glide R (fun q y => (f q y, g q y)) s where
  toSolid := hf.toSolid.pair hg.toSolid
  glide := hf.glide.prodMk hg.glide

theorem const {a : ℋ F} (ha : ordinary.Dom a s) :
    S.Glide R (fun _ _ => a) s where
  toSolid := .const ha
  glide := .const _

theorem read (hf : S.Glide R f s)
    {pc : ℋ (X n)} {k j : ℕ∞} (hp : Weaker S.pc pc)
    (hk : k ≤ S.k) (hj : j ≤ S.j) :
    ({ S with pc, k, j } : Scope n E I).Glide R f s where
  toSolid := hf.change hp (fun _ => .refl) .refl hk hj
  glide := hf.glide.cost (fun | .inl i => hp i | .inr _ => .refl)

theorem congr (hf : S.Glide R f s) {g : ℋ (X n → E → F)}
    (he : Ev (uncurry g =ᶠ[𝓝 (S.p, S.x)] uncurry f)) : S.Glide R g s where
  toSolid := hf.toSolid.congr he
  glide := hf.glide.congr he

theorem eq (hf : S.Glide R f s) {g : ℋ (X n → E → F)}
    (he : Ev (∀ q x, g q x = f q x)) : S.Glide R g s :=
  hf.congr (he.mono fun h => Eventually.of_forall fun _ => h _ _)

theorem pi [Fintype J] {f : ℋ (X n → E → J → F)}
    (hf : ∀ i : J, S.Glide R (fun q x => f q x i) s) : S.Glide R f s where
  toSolid := .pi fun i => (hf i).toSolid
  glide := .pi fun i => (hf i).glide

theorem spend (hf : S.Glide R f s)
    (hz : K.g.Dom (1 : ℋ ℝ) z) (hl : K.g.Dom z R) : S.Glide z f s where
  toSolid := hf.toSolid
  glide := hf.glide.mono (by dominance only [hz, hl])

theorem fromBase (hr : K.g.Dom (1 : ℋ ℝ) R) {a : ℋ (X n → F)}
    (ha : K.g.Drift ⊤ a S.p S.pc (R⁻¹) Mask.simple)
    (hv : ordinary.Dom (a S.p) 1) :
    S.Glide R (fun q _ => a q) 1 := by
  have h := (ha.mono (by dominance only [hr])).sym hv.of_ordinary
  exact ⟨⟨h.liftLeft, (h.lower le_top).liftLeft, .const hv⟩,
    (ha.mono (by dominance only)).liftLeft⟩

end Glide

theorem Air.base (hf : S.Air f) : K.g.Sym S.k (f S.p) S.x (fun _ => S.b) 1 :=
  hf.low.onFiber

theorem Air.congr (hf : S.Air f) {g : ℋ (X n → E → F)}
    (he : Ev (uncurry g =ᶠ[𝓝 (S.p, S.x)] uncurry f)) : S.Air g where
  high := hf.high.congr he
  low := hf.low.congr he
  wind := hf.wind.congr (by
    evt [he]
    exact he.comp_tendsto (tendsto_const_nhds.prodMk_nhds tendsto_id))

theorem Air.weaken (hf : S.Air f) {pc : ℋ (X n)} (hp : Weaker S.pc pc) :
    ({ S with pc } : Scope n E I).Air f where
  high := hf.high.cost (fun | .inl i => hp i | .inr _ => .refl)
  low := hf.low.cost (fun | .inl i => hp i | .inr _ => .refl)
  wind := hf.wind

theorem Fast.clm (hf : S.Fast R f) (L : F →L[ℝ] G) : S.Fast R (fun q x => L (f q x)) where
  high := hf.high.clm L
  low := hf.low.clm L
  wind := hf.wind.clm L
  glide := hf.glide.clm L

theorem Fast.add (hf : S.Fast R f) {g : ℋ (X n → E → F)} (hg : S.Fast R g) :
    S.Fast R (fun q x => f q x + g q x) where
  high := hf.high.add hg.high
  low := hf.low.add hg.low
  wind := hf.wind.add hg.wind
  glide := hf.glide.add hg.glide

theorem Fast.pair (hf : S.Fast R f) {g : ℋ (X n → E → G)} (hg : S.Fast R g) :
    S.Fast R (fun q y => (f q y, g q y)) where
  high := hf.high.prodMk hg.high
  low := hf.low.prodMk hg.low
  wind := hf.wind.prodMk hg.wind
  glide := hf.glide.prodMk hg.glide

theorem Fast.congr (hf : S.Fast R f) {g : ℋ (X n → E → F)}
    (he : Ev (uncurry g =ᶠ[𝓝 (S.p, S.x)] uncurry f)) : S.Fast R g where
  toAir := hf.toAir.congr he
  glide := hf.glide.congr he

/-! ### Paths -/

section
variable [Axes F J] [Fintype J]

/-- Pullback (fiber composition). -/
theorem Path.next (hf : S.Path f d l)
    {g : ℋ (X n → F → G)} (hg : (S.into f d l).Solid g s) :
    S.Solid (fun q x => g q (f q x)) s where
  high := hg.high.fiber (f := uncurry g) (g := uncurry f) hf.high
  low := hg.low.fiber (f := uncurry g) (g := uncurry f) hf.low
  compact := hg.compact.comp (f := f S.p) (g := g S.p) (x := S.x) hf.compact

theorem Path.air (hf : S.Path f d l)
    {g : ℋ (X n → F → G)} (hg : (S.into f d l).Air g) :
    S.Air (fun q x => g q (f q x)) where
  high := hg.high.fiber (f := uncurry g) (g := uncurry f) hf.high
  low := hg.low.fiber (f := uncurry g) (g := uncurry f) hf.low
  wind := hg.wind.comp (f := f S.p) (g := g S.p) (x := S.x) hf.compact

theorem Path.glide
    (hf : S.Path f d l) {g : ℋ (X n → F → G)}
    (hg : (S.into f d l).Glide R g s) :
    S.Glide R (fun q x => g q (f q x)) s where
  toSolid := hf.next hg.toSolid
  glide := hg.glide.fiber (f := uncurry g) (g := uncurry f) hf.high

theorem Glide.next
    (hf : S.Glide R f 1) {g : ℋ (X n → F → G)}
    (hg : (S.into f (fun _ => R) 1).Glide z g s) :
    S.Glide z (fun q x => g q (f q x)) s :=
  hf.path.glide hg

/-- Pullback, allowing price and order changes. -/
theorem Path.read
    (hf : S.Path f d l) {g : ℋ (X n → F → G)}
    {pc : ℋ (X n)} {k j : ℕ∞}
    (hg : ({ S.into f d l with pc, k, j } : Scope n F J).Solid g s)
    (hp : Weaker pc S.pc) (hk : S.k ≤ k) (hj : S.j ≤ j) :
    S.Solid (fun q x => g q (f q x)) s :=
  hf.next (hg.change hp (fun _ => .refl) .refl hk hj)

end

section
variable [Axes F J] {d' : ℋ (J → ℝ)}

theorem Path.to (hf : S.Path f d l) {l' : ℋ ℝ}
    (hd : ∀ j, K.g.Dom (d' j) (d j)) (hl : K.g.Dom l' l) :
    S.Path f d' l' :=
  ⟨hf.high.cost_right hd, hf.low.cost_right (fun _ => hl), hf.compact⟩

theorem Path.add (hf : S.Path f d l) {g : ℋ (X n → E → F)} (hg : S.Path g d l) :
    S.Path (fun q x => f q x + g q x) d l where
  high := hf.high.add hg.high
  low := hf.low.add hg.low
  compact := hf.compact.add hg.compact

section
variable {M : Type} [Axes G M]

theorem Path.pair {g : ℋ (X n → E → G)} {d' : ℋ (M → ℝ)}
    (hf : S.Path f d l) (hg : S.Path g d' l) :
    S.Path (fun q y => (f q y, g q y)) (Sum.elim d d') l where
  high := hf.high.prodMk hg.high
  low := (hf.low.prodMk hg.low).cost_right (by rintro (_|_) <;> exact .refl)
  compact := (hf.compact.prodMk hg.compact).cost_right (by rintro (_|_) <;> exact .refl)

theorem pick_fits {P : Gauge} {c : ℋ (I → ℝ)} {x : ℋ E} {m : Mask I} {k : ℕ∞}
    {f : ℋ (E → F)} (hf : P.Fits k f x c d m)
    (L : F →L[ℝ] G) (σ : M → J)
    (h : ∀ j y, Axes.coord j (L y) = Axes.coord (σ j) y) :
    P.Fits k (fun y => L (f y)) x c (fun j => d (σ j)) m := by
  refine .of_scaled (hf.uc.clm L) fun j => ?_
  simp only [h]
  exact hf.scaled (σ j)

end

/-- Projection (more generally, copying coordinates) respects costs. -/
theorem pick (L : E →L[ℝ] F) (σ : J → I)
    (h : ∀ j y, Axes.coord j (L y) = Axes.coord (σ j) y) :
    S.Path (fun _ y => L y) (fun j => S.c (σ j)) S.b where
  high := pick_fits .snd_proj L σ h
  low := pick_fits .snd_proj L σ h
  compact := pick_fits .id L σ h

end

theorem path_id (S : Scope n E I) :
    S.Path (fun _ x => x) S.c S.b :=
  ⟨.snd_proj, .snd_proj, .id⟩

theorem path_coord (S : Scope n E I) (i : I) :
    S.Path (fun _ x => Axes.coord i x) (fun _ => S.c i) S.b :=
  pick (Axes.coord i) (fun _ => i) (fun _ _ => rfl)

section
variable [Axes F J] (S : Scope n (E × F) (I ⊕ J))

theorem path_fst :
    S.Path (fun _ x => x.1) (fun i => S.c (.inl i)) S.b :=
  pick (ContinuousLinearMap.fst ℝ E F) Sum.inl (fun _ _ => rfl)

theorem path_snd :
    S.Path (fun _ x => x.2) (fun i => S.c (.inr i)) S.b :=
  pick (ContinuousLinearMap.snd ℝ E F) Sum.inr (fun _ _ => rfl)

end

/-! ### Smooth postcomposition -/

/-- Postcomposition at unit costs preserves additional gains on drift. -/
private theorem post_gain [Axes F J] [Fintype J]
    {P : Gauge} {f : ℋ (E → F)} {g : ℋ (F → G)} {x : ℋ E} {c : ℋ (I → ℝ)} {m : Mask I}
    (hf : P.Drift ⊤ f x c s m) (h₁ : P.Drift ⊤ f x c 1 m) (hg : P.Drift ⊤ g (f x) 1 1) :
    P.Drift ⊤ (g ∘ f) x c s m := by
  refine .of_pd_after (hg.uc.comp hf.uc) (l := ⊤) le_rfl fun _ i hi => ?_
  have key := (h₁.fits_one.postSym (hg.fderiv_one (l := ⊤) le_top)).mask (m.after_le hi)
  refine ((key.eval (hf.pd_mask i le_top fun _ h => h)).mono (by dominance only)).congr ?_
  evt [hf.uc 1 le_top, hg.uc 1 le_top] with hf hg
  change CAt 1 f x at hf
  change CAt 1 g (f x) at hg
  filter_upwards [hf.ev (by simp), hf.continuousAt.eventually (hg.ev (by simp))] with y hy hy'
  exact pd_chain i hy'.diff1 hy.diff1

section
variable [FiniteDimensional ℝ F]

/-- Smooth postcomposition. Suffices to check smoothness at the standard part. -/
theorem Glide.smooth_at
    (hf : S.Glide R f 1) (g : F → G)
    (hg : ∀ a : F, Cv (f S.p S.x) a → CAt ⊤ g a) :
    S.Glide R (fun q x => g (f q x)) 1 := by
  let := Axes.ofBasis (Module.finBasis ℝ F)
  obtain ⟨a, ha⟩ := hf.val.exists_cv
  have hs := (CvJet.fixed (hg a ha) ha).sym
  have hk : K.g.Sym ⊤ g (f S.p S.x) 1 1 := hs.of_ordinary
  exact {
    high := hf.high.drift.fits_one.postSym hk
    low := hf.path.low.postSym (hk.lower le_top)
    compact := hf.path.compact.postSym (hs.lower le_top)
    glide := post_gain hf.glide hf.high.drift hk.drift
  }

theorem Glide.post (hf : S.Glide R f 1) (g : F → G)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    S.Glide R (fun q x => g (f q x)) 1 :=
  hf.smooth_at g fun _ _ => hg.contDiffAt

namespace Solid

/-- Smooth postcomposition. -/
theorem smooth_at (hf : S.Solid f 1) (g : F → G)
    (hg : ∀ a : F, Cv (f S.p S.x) a → CAt ⊤ g a) :
    S.Solid (fun q x => g (f q x)) 1 :=
  (hf.glide_one.smooth_at g hg).toSolid

/-- Version with smoothness near the standard part. -/
theorem smooth (hf : S.Solid f 1) (g : F → G)
    (hg : ∀ a : F, Cv (f S.p S.x) a → ∀ᶠ y in 𝓝 a, CAt ⊤ g y) :
    S.Solid (fun q x => g (f q x)) 1 :=
  hf.smooth_at g fun a ha => (hg a ha).self_of_nhds

theorem post (hf : S.Solid f 1) (g : F → G)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    S.Solid (fun q x => g (f q x)) 1 :=
  hf.smooth_at g fun _ _ => hg.contDiffAt

end Solid

end

/-! ### Derivative -/

/-- Allowing for taking one derivative. -/
@[expose] def step (S : Scope n E I) : Scope n E I := { S with k := S.k + 1, j := S.j + 1 }

theorem Glide.pd_step (hf : S.step.Glide R f s) (i : I)
    (hi : K.g.Dom (S.c i) R) (hb : K.g.Dom S.b 1) :
    S.Solid (fun q => pd i (f q)) s where
  high := (hf.glide.pd_fiber i (show (⊤ : ℕ∞) + 1 ≤ ⊤ from le_top)).mono (by
    change K.g.Dom (s * R⁻¹ * S.c i) _
    dominance only [hi])
  low := (hf.low.pd_fiber i (show S.k + 1 ≤ S.step.k from le_rfl)).mono (by
    change K.g.Dom (s * S.b) _
    dominance only [hb])
  compact := (hf.compact.pd i (show S.j + 1 ≤ S.step.j from le_rfl)).mono (by
    change ordinary.Dom (s * 1) s
    dominance only)

theorem Solid.down (hf : S.step.Solid f s) : S.Solid f s where
  high := hf.high
  low := hf.low.lower le_self_add
  compact := hf.compact.lower le_self_add

theorem Solid.of_axes [Axes F J] [Fintype J] {f : ℋ (X n → E → F →L[ℝ] G)}
    (hf : ∀ j, S.Solid (fun q x => f q x (axis F j)) s) :
    S.Solid f s where
  high := .of_columns fun j => (hf j).high
  low := .of_columns fun j => (hf j).low
  compact := .of_columns fun j => (hf j).compact

/-- Spending the glide gain on taking a spatial derivative. -/
theorem Glide.jet [Fintype I] {R : ℋ ℝ} {f : ℋ (X n → E → F)}
    (hf : S.step.Glide R f s)
    (hc : ∀ i, K.g.Dom (S.c i) R) (hb : K.g.Dom S.b 1) :
    S.Solid (fun q => fderiv ℝ (f q)) s :=
  .of_axes (fun i => hf.pd_step i (hc i) hb)

end Scope

end tiers

/-! ## Buying low derivatives and improved high drift -/

section
open scoped Price

variable {E F I : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E I]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : ℋ (X n → E → F)} {p : ℋ (X n)} {x : ℋ E}
  {R s z : ℋ ℝ}
  {a b : ℋ (X n)} {c d : ℋ (I → ℝ)}
  {k : ℕ∞}

private theorem find_left (w : List (Fin n ⊕ I)) :
    (∃ v : List I, v.map Sum.inr = w) ∨ ∃ i v, w.Perm (.inl i :: v) := by
  induction w with
  | nil => exact .inl ⟨[], rfl⟩
  | cons i w ih =>
    cases i with
    | inl i => exact .inr ⟨i, _, .refl _⟩
    | inr i =>
      rcases ih with ⟨v, rfl⟩ | ⟨j, v, h⟩
      · exact .inl ⟨i :: v, rfl⟩
      · exact .inr ⟨j, _, (h.cons _).trans (.swap ..)⟩

theorem scale_prod (hr : Ev (1 ≤ R)) (hc : ∀ i, K.g.Dom (c i) (R * d i))
    (w : List I) {k : ℕ} (hk : w.length ≤ k) :
    K.g.Dom (w.map c).prod (R ^ k * (w.map d).prod) := by
  induction w generalizing k with
  | nil =>
    simp only [List.map_nil, List.prod_nil, mul_one]
    dominance only [hr.mono (fun hi => one_le_pow₀ (n := k) hi)]
  | cons i w ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      simp only [List.map_cons, List.prod_cons, pow_succ]
      dominance only [ih (Nat.le_of_succ_le_succ hk), hc i]

/-- Any word differentiating a parameter has the budget.
Upgrade low spatial derivative bounds to mixed. We can pay `R`
for each letter by charging just the first parameter derivative. -/
theorem gap_cut {low : ℋ ℝ} (hr : Ev (1 ≤ R)) (hab : Gap R a b)
    (hk : k ≤ 10000) (hlow : K.g.Dom (1 : ℋ ℝ) low)
    (hf : K.g.Sym ⊤ (uncurry f) (p, x) (Sum.elim a (fun _ => R)) s Mask.simple.left)
    (hlo : K.g.Sym k (f p) x (fun _ => low) s) :
    K.g.Sym ⊤ (uncurry f) (p, x) (Sum.elim b (fun _ => R)) s Mask.simple.left ∧
    K.g.Sym k (uncurry f) (p, x) (Sum.elim b (fun _ => low)) s Mask.simple.left := by
  refine ⟨hf.cost (fun | .inl i => hab.incl hr i | .inr _ => .refl), hf.uc.lower le_top, ?_⟩
  intro w hl hw
  rcases find_left w with ⟨v, rfl⟩ | ⟨i, v, hp⟩
  · simp only [List.length_map] at hl
    have he : Ev (pds v (f p) x = pds (v.map Sum.inr) (uncurry f) (p, x)) := by
      evt [hf.uc v.length le_top] with hu
      exact pds_right v hu
    simp only [List.map_map, Function.comp_def, Sum.elim_inr]
    exact (hlo.bound v hl).congr he
  have hb := hf.bound w le_top hw
  have hv : v.length ≤ 10000 := by
    rw [hp.length_eq, List.length_cons] at hl
    exact Nat.le_trans (Nat.le_succ _) (by exact_mod_cast hl.trans hk)
  have tail := scale_prod
    (c := Sum.elim a (fun _ => R)) (d := Sum.elim b (fun _ => low)) hr
    (fun | .inl j => by simp only [Sum.elim_inl]; dominance only [hr, hab.incl hr j]
         | .inr _ => by simp only [Sum.elim_inr]; dominance only [hlow])
    v hv
  simp only [(hp.map _).prod_eq, List.map_cons, List.prod_cons, Sum.elim_inl] at hb ⊢
  dominance +defeq only [hb, tail, hab i]

theorem gap_prod (hr : Ev (1 ≤ R)) (hab : Gap R a b) (w : List (Fin n)) (hw : w ≠ []) :
    K.g.Dom (w.map a).prod (R⁻¹ ^ 10000 * (w.map b).prod) := by
  cases w with
  | nil => contradiction
  | cons i w =>
    simp only [List.map_cons, List.prod_cons]
    dominance only [hab i, Gauge.Dom.list_prod w (fun i _ => hab.incl hr i)]

variable [Fintype I]

/-- Interpolate spatial derivatives; a nonempty parameter word pays. -/
theorem gap_renew (hr : Ev (1 ≤ R)) (hm : K.Modt R) (hab : Gap R a b)
    (hn : ∀ i, Ev (c i ≠ 0))
    (hf : ∀ y : ℋ E, K.g.Box c (y - x) 1 →
      K.g.Sym ⊤ (uncurry f) (p, y) (Sum.elim a c) s Mask.simple.left)
    (hs : K.g.Dom s (R ^ 1000 * z))
    (hb : ∀ y : ℋ E, K.g.Box c (y - x) 1 → K.g.Dom (f p y) z) :
    K.g.Sym ⊤ (uncurry f) (p, x) (Sum.elim b c) z Mask.simple.left := by
  apply Gauge.renew_left hn
  · obtain ⟨r, hd⟩ : K.Modt (R ^ 1000) := by dominance only [hm]
    refine ⟨r, fun y hy => ((hf y hy).mono ?_).cost ?_⟩
    · dominance only [hs, hd]
    · exact fun | .inl i => hab.incl hr i | .inr _ => .refl
  · intro y hy w hw
    by_cases hw' : w = []
    · subst w
      simpa using hb y hy
    have hi := ((hf y hy).slice_left w hw).val
    dominance only [hi, hs, hr, gap_prod hr hab w hw']

/-- Save a derivative cost (`R`) at all orders. Input: on a box of scale `1/R`,
expensive estimates plus cheap first spatial derivative. Interpolate
for the map minus its value (`gap_renew`); MVT gives cheap zeroth order. -/
theorem gap_glide (hr : Ev (1 ≤ R)) (hm : K.Modt R) (hab : Gap R a b)
    (hf : ∀ y : ℋ E, K.g.Dom (y - x) R⁻¹ →
      K.g.Sym ⊤ (uncurry f) (p, y) (Sum.elim a (fun _ => R)) s Mask.simple.left ∧
      K.g.Drift 1 (f p) y 1 s) :
    K.g.Drift ⊤ (uncurry f) (p, x) (Sum.elim b (fun _ => R)) (s * R⁻¹) Mask.simple.left := by
  have hn : Ev (R ≠ 0) := hr.mono fun hi => by price
  have hx := hf x (by simp only [sub_self]; dominance only)
  suffices h : K.g.Sym ⊤ (uncurry fun q y => f q y - f p x) (p, x)
      (Sum.elim b (fun _ => R)) (s * R⁻¹) Mask.simple.left by
    simpa only [uncurry, sub_add_cancel] using! h.drift.add (.const (f p x))
  apply gap_renew (s := s) hr hm hab (fun _ => hn)
  · intro y hy
    simp only [Gauge.Box.iso hn, mul_one] at hy
    exact (hf y hy).1.sub (.const hx.1.val)
  · dominance only [hr]
  · intro y hy
    simp only [Gauge.Box.iso hn, mul_one] at hy
    exact hy.unit_segment fun z hz => (hf z (hy.segment_left hz)).2

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Deck
