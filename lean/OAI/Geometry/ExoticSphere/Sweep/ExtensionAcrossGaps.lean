import OAI.Geometry.ExoticSphere.Sweep.AnnularSlots
import OAI.Geometry.FramedLink.LoopConjugacy

/-!
Extend a local evaluation of loops to an arbitrary parameter value by comparing evaluations on
nearby admissible gaps.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Sweep
open Manifold.Gluing Set Function Filter _root_.Topology Skein.FramedFamily Skein.FramedCurve
  Skein.TangleCategory FramedLink
open scoped ContDiff
open Manifold.Surface (smoothCircle)

variable {M N : Manifold.Collars.CollaredPiece 2} {U V : Manifold.Collars.OrientedManifold 2}

namespace AnnularChart

/-- Blank track (needs to be short to make geometric sense). -/
def Blank (c : AnnularChart U M) (w : Frame M.inside.toOpenManifold) (i : Interval) :=
  ∀ x ∈ c.slots.zone i, w x = 0

def Gap (c : AnnularChart U M) (w : Frame M.inside.toOpenManifold) :=
  ∃ i : Interval, i.Short ∧ c.Blank w i

abbrev CanEnlarge (c : AnnularChart U M) (w : Frame M.inside.toOpenManifold) :=
  Interval.CanEnlarge (c.Blank w)

/-- Places away from projected wires. -/
def uncovered (c : AnnularChart U M) (w : Frame M.inside.toOpenManifold) : Set U.X :=
  {x | ∀ z, w (c.f (x,z)) = 0}

variable {c : AnnularChart U M} {w : Frame M.inside.toOpenManifold} {i j : Interval}

theorem Blank.pre (h : c.Blank w i) (p : Manifold.Collars.OrientedEmbedding V U) :
    (c.pre p).Blank w i :=
  fun _ ⟨x, e⟩ => h _ ⟨(onStrip p).f x, e⟩

theorem Gap.pre (h : c.Gap w) (p : Manifold.Collars.OrientedEmbedding V U) : (c.pre p).Gap w :=
  h.imp fun _ hi => ⟨hi.1, hi.2.pre p⟩

theorem Blank.mono (h : c.Blank w i) (s : i.Short) (l : j ≤ i) :
    c.Blank w j :=
  fun _ hx => h _ (c.slots.sub_zone s l hx)

theorem CanEnlarge.short (h : c.CanEnlarge w i) : i.Short :=
  let ⟨_, s, _, l⟩ := h
  s.mono l.le

theorem CanEnlarge.blank (h : c.CanEnlarge w i) : c.Blank w i :=
  let ⟨_, s, b, l⟩ := h
  b.mono s l.le

theorem CanEnlarge.gap (h : c.CanEnlarge w i) : c.Gap w :=
  ⟨_, h.short, h.blank⟩

def SmoothFamily (c : ℝ → AnnularChart U M) : Prop :=
  ∀ t ∈ seg, ∀ x, SmoothAt (R.prod (U.toOpenManifold.prod smoothCircle)) M.inside.toOpenManifold
    (fun p => (c p.1).f p.2) (t, x)

end AnnularChart

abbrev onMap (p : Manifold.Collars.OrientedEmbedding V U) : C(V.X, U.X) :=
  ⟨p.f, p.embedding.continuous⟩

abbrev onBasedLoop (p : Manifold.Collars.OrientedEmbedding V U) := postBasedLoopClass (onMap p)

set_option genInjectivity false
structure LocalReading (M : Manifold.Collars.CollaredPiece 2) (w : Frame M.inside.toOpenManifold)
    (Z : Type*) where
  read {U : Manifold.Collars.OrientedManifold 2} (c : AnnularChart U M) (h : c.Gap w) (d : BasedLoopClass U.X) : Z
  conj {U : Manifold.Collars.OrientedManifold 2} (c : AnnularChart U M) (h : c.Gap w) {d e} :
    Conjugate d e → read c h d = read c h e
  pre {U V : Manifold.Collars.OrientedManifold 2} (c : AnnularChart U M) (h : c.Gap w) (p : Manifold.Collars.OrientedEmbedding V U) (d) :
    read (c.pre p) (h.pre p) d = read c h (onBasedLoop p d)
  move {U : Manifold.Collars.OrientedManifold 2} (c : ℝ → AnnularChart U M) (h₀ : (c 0).Gap w) (h₁ : (c 1).Gap w) (d) (i : Interval) :
    AnnularChart.SmoothFamily c → i.Short → (∀ t ∈ seg, (c t).Blank w i) →
    read (c 0) h₀ d = read (c 1) h₁ d

namespace LocalReading
variable {w : Frame M.inside.toOpenManifold} {Z : Type*} (T : LocalReading M w Z)

/-- Descent relation. -/
def HasValue (c : AnnularChart U M) (d : BasedLoopClass U.X) (z : Z) :=
  ∃ (V : Manifold.Collars.OrientedManifold 2) (p : Manifold.Collars.OrientedEmbedding V U)
    (e : BasedLoopClass V.X) (h : (c.pre p).Gap w),
    Conjugate (onBasedLoop p e) d ∧ T.read (c.pre p) h e = z

theorem read_hasValue (c : AnnularChart U M) (h : c.Gap w) (d : BasedLoopClass U.X) :
    T.HasValue c d (T.read c h d) := by
  refine ⟨U, .refl U, d, h.pre _, ?_, rfl⟩
  suffices onBasedLoop (.refl U) d = d by rw [this]; exact .refl d
  obtain ⟨x, g⟩ := d
  induction g using Path.Homotopic.Quotient.ind
  rfl

variable {T} {c : AnnularChart U M} {z : Z}

theorem HasValue.conj {d e} (h : T.HasValue c d z) (g : Conjugate d e) :
    T.HasValue c e z :=
  let ⟨_, p, d', k, u, a⟩ := h
  ⟨_, p, d', k, u.trans g, a⟩

theorem HasValue.up {p : Manifold.Collars.OrientedEmbedding V U} {e}
    (h : T.HasValue (c.pre p) e z) :
    T.HasValue c (onBasedLoop p e) z := by
  obtain ⟨_, q, d, k, u, a⟩ := h
  refine ⟨_, q.comp p, d, k, ?_, a⟩
  have eq : onBasedLoop (q.comp p) d = onBasedLoop p (onBasedLoop q d) :=
    congrArg (Sigma.mk _) (Path.Homotopic.Quotient.map_comp (f := onMap q) (g := onMap p))
  rw [eq]
  exact u.post _

end LocalReading

end Sweep

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Sweep
open Manifold.Gluing Set Function Filter _root_.Topology Skein.FramedFamily Skein.FramedCurve
  Skein.TangleCategory FramedLink
open scoped ContDiff
open Manifold.Surface (smoothCircle)

variable {M N : Manifold.Collars.CollaredPiece 2} {U V : Manifold.Collars.OrientedManifold 2}

namespace AnnularChart

structure RelativelyCompactGap (c : AnnularChart U M) (w : Frame M.inside.toOpenManifold)
    (p : Manifold.Collars.OrientedEmbedding V U) (i : Interval) :
    Prop where
  short : i.Short
  compact : IsCompact (closure (range p.f))
  off : ∀ x ∈ closure (range p.f), ∀ z ∈ Icc i.lo i.hi, w (c.f (x, spin z)) = 0

theorem RelativelyCompactGap.blank {c : AnnularChart U M} {w : Frame M.inside.toOpenManifold}
    {p : Manifold.Collars.OrientedEmbedding V U} {i : Interval}
    (h : c.RelativelyCompactGap w p i) : (c.pre p).Blank w i := by
  rintro _ ⟨x, rfl⟩
  change w ((slot _ _).f x) = _
  rw [slot_f _ h.short]
  exact h.off _ (subset_closure ⟨_, rfl⟩) _
    ⟨i.mono.monotone x.2.2.1.le, i.mono.monotone x.2.2.2.le⟩

theorem RelativelyCompactGap.gap {c : AnnularChart U M} {w : Frame M.inside.toOpenManifold}
    {p : Manifold.Collars.OrientedEmbedding V U} {i : Interval}
    (h : c.RelativelyCompactGap w p i) : (c.pre p).Gap w :=
  ⟨_, h.short, h.blank⟩

theorem RelativelyCompactGap.near {P : Type*} [TopologicalSpace P] {c : P → AnnularChart U M}
    {w : P → Frame M.inside.toOpenManifold} {p : Manifold.Collars.OrientedEmbedding V U}
      {i : Interval} {t : P}
    (h : (c t).RelativelyCompactGap (w t) p i)
    (ct : Continuous (fun z : P × (U.X × Circle) => (c z.1).f z.2))
    (cl : IsOpen {z : P × M.inside.X | w z.1 z.2 = 0}) :
    ∀ᶠ t' in 𝓝 t, (c t').RelativelyCompactGap (w t') p i := by
  let f := fun z : P × (U.X × ℝ) => (z.1, (c z.1).f (z.2.1, spin z.2.2))
  have cs : Continuous spin :=
    continuous_iff_continuousAt.mpr fun x => (spin_here x).smoothAt.continuous
  have cf : Continuous f :=
    continuous_fst.prodMk (ct.comp (continuous_fst.prodMk
      (continuous_snd.fst.prodMk (cs.comp continuous_snd.snd))))
  obtain ⟨u, v, ou, _, tu, kv, hv⟩ := generalized_tube_lemma
    (s := {t}) isCompact_singleton (h.compact.prod (isCompact_Icc (a := i.lo) (b := i.hi)))
    (cl.preimage cf) (by rintro ⟨_, x, z⟩ ⟨rfl, hx, hz⟩; exact h.off x hx z hz)
  exact mem_of_superset (ou.mem_nhds (tu rfl)) fun r a =>
    ⟨h.short, h.compact, fun x hx z hz => hv (a := (_, (x, z))) ⟨a, kv ⟨hx, hz⟩⟩⟩

end AnnularChart

/-- Cohomology vanishing needed for slab liftability. -/
abbrev LowCohomologyVanishes (N : Manifold.Collars.CollaredPiece 2) :=
  Subsingleton (Topology.HermitianLine.Hc N.inside.X 0) ∧ Subsingleton
    (Topology.HermitianLine.Hc N.inside.X 1)

/-- Black cuts correctly to a track chamber. -/
def AnnularChart.CollaredStrip (c : AnnularChart U M) (w : Frame M.inside.toOpenManifold)
    (k : Interval) :=
  ∃ (N : Manifold.Collars.CollaredPiece 2) (e : Manifold.Collars.OrientedEmbedding U.cylinder.inside
      N.inside)
    (p : BoundaryPoints N) (b : Tangle N p)
    (f : Manifold.Collars.OrientedEmbedding N.inside M.inside),
    LowCohomologyVanishes N ∧ Surjective e.f ∧ (e.comp f = c.slot k) ∧
    pullFrame N.inside.toOpenManifold f.f w = b.w

structure AnnularChart.CollaredGap (c : AnnularChart U M) (w : Frame M.inside.toOpenManifold)
    (i : Interval) :
    Prop where
  short : i.Short
  blank : c.Blank w i
  lowCohomologyVanishes : LowCohomologyVanishes U.cylinder
  long (k : Interval) : k.Short → k.lo+1 ∈ i.openBall → k.hi ∈ i.openBall →
    c.CollaredStrip w k

abbrev RegularFrame (M : Manifold.Collars.CollaredPiece 2) (w : Frame M.inside.toOpenManifold) :=
  ∀ x, RegularFrameAt M.inside.toOpenManifold w x

structure GapExistence : Prop where
  dense {M U w} (c : AnnularChart U M) :
    RegularFrame M w → IsOpen (c.uncovered w) ∧ Dense (c.uncovered w)
  loopFamily {M U w} (c : AnnularChart U M) {I : Type} [Finite I] (d : I → BasedLoopClass U.X) :
    RegularFrame M w →
    ∃ (V : Manifold.Collars.OrientedManifold 2) (p : Manifold.Collars.OrientedEmbedding V U) (i : Interval), c.RelativelyCompactGap w p i ∧
    ∀ r, ∃ e, Conjugate (onBasedLoop p e) (d r)
  based {M U w} (c : AnnularChart U M) {I : Type} [Finite I] {x : U.X} (g : I → PathClass x x) :
    RegularFrame M w →
    ∃ (V : Manifold.Collars.OrientedManifold 2) (p : Manifold.Collars.OrientedEmbedding V U) (i : Interval), (c.pre p).CollaredGap w i ∧
    ∃ (y : V.X) (r : PathClass (p.f y) x) (f : I → PathClass y y),
      ∀ j, ((f j).map (onMap p)).trans r = r.trans (g j)
  unique {M w U} {Z : Type} (T : LocalReading M w Z) {c : AnnularChart U M} {d z z'} :
    RegularFrame M w → T.HasValue c d z → T.HasValue c d z' → z = z'

namespace GapExistence

theorem basedLoop (t : GapExistence) {w} (c : AnnularChart U M) (d : BasedLoopClass U.X)
    (s : RegularFrame M w) :
    ∃ (V : Manifold.Collars.OrientedManifold 2) (p : Manifold.Collars.OrientedEmbedding V U)
      (i : Interval), c.RelativelyCompactGap w p i ∧ ∃ e, Conjugate (onBasedLoop p e) d := by
  obtain ⟨_, _, _, h, k⟩ := t.loopFamily c (fun _ : Unit => d) s
  exact ⟨_, _, _, h, k ()⟩

end GapExistence

namespace LocalReading
variable {w : Frame M.inside.toOpenManifold} {Z : Type}

theorem descends (T : LocalReading M w Z) (t : GapExistence) (s : RegularFrame M w)
    (c : AnnularChart U M) (d : BasedLoopClass U.X) : ∃ z, T.HasValue c d z := by
  obtain ⟨_, p, _, h, e, k⟩ := t.basedLoop c d s
  exact ⟨_, _, p, e, h.gap, k, rfl⟩

def extendedValue (T : LocalReading M w Z) (t : GapExistence) (s : RegularFrame M w)
    (c : AnnularChart U M) (d : BasedLoopClass U.X) : Z :=
  (T.descends t s c d).choose

variable (T : LocalReading M w Z) (t : GapExistence) (s : RegularFrame M w)

theorem extendedValue_spec (c : AnnularChart U M) (d : BasedLoopClass U.X) :
    T.HasValue c d (T.extendedValue t s c d) := (T.descends t s c d).choose_spec

theorem extendedValue_gap (c : AnnularChart U M) (h : c.Gap w) (d) :
    T.extendedValue t s c d = T.read c h d :=
  t.unique T s (T.extendedValue_spec ..) (T.read_hasValue ..)

theorem extendedValue_conj (c : AnnularChart U M) {d e} (h : Conjugate d e) :
    T.extendedValue t s c d = T.extendedValue t s c e :=
  t.unique T s ((T.extendedValue_spec ..).conj h) (T.extendedValue_spec ..)

theorem extendedValue_pre (c : AnnularChart U M) (p : Manifold.Collars.OrientedEmbedding V U) (e) :
    T.extendedValue t s (c.pre p) e = T.extendedValue t s c (onBasedLoop p e) :=
  t.unique T s (T.extendedValue_spec ..).up (T.extendedValue_spec ..)

theorem extendedValue_eq_read {c : AnnularChart U M} {p : Manifold.Collars.OrientedEmbedding V U}
    (h : (c.pre p).Gap w) {d e}
    (r : Conjugate (onBasedLoop p e) d) :
    T.extendedValue t s c d = T.read (c.pre p) h e :=
  t.unique T s (T.extendedValue_spec ..) ⟨_, p, e, h, r, rfl⟩

end LocalReading

end Sweep

end

end OAI.Geometry.ExoticSphere
