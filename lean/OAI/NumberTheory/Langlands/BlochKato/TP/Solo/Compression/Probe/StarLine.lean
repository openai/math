module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stellar.Pin
public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Cables
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Tie

/-!
# The compressed star relation

Part of the proof of `SheerStarAPI`. We use the existing
star argument once more, for a new relation on
other arrays (think: smaller).

This file defines the relation and basic functoriality and
transfer lemmas. Note `rect`: surjectivity here follows
from the tie. Note also `lift`: surjectivity follows from
surjectivity on X alone, in the presence of the *ordinary*
isomorphisms for Γ.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Compression

open Studio Scale CX Studio.Stellar Function
open scoped Studio.Slices

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {E : Point} {I : Batch} {U P X : Hull E I K} {m : Dock U P X}
  {ι τ L : Type} [Fintype ι] [Fintype τ] [Fintype L]
  {k : Rack ι τ m}
  {J J' : Set (HD I K)} {d d' : HD I K} {i i' : ℤ}

/-- Fixed input and output maps testing transversality. -/
structure Probe (k : Rack ι τ m) (L : Type) [Fintype L] where
  u : Cord X.F τ L
  π : Cord P.F L τ
  xu : Steady X u
  proj : Steady P π
  firm : Firm u

namespace Probe

variable (q : Probe k L)

/-- Compressed analogue of `Stellar.line` for a single slot. -/
def chord (J : Set (HD I K)) (d : HD I K) (i : ℤ) : Tether where
  P := L → P.co J d i
  X := L → X.co J d i
  dotP p := ∀ l, p l ∈ P.dot J d i
  dotX x := ∀ l, x l ∈ X.dot J d i
  link p x := ∃ w,
    (w, through q.u x) ∈ k.gamma J d i ∧ through q.π w = p
  sub := by
    rintro _ x _ y ⟨w, hw, rfl⟩ ⟨v, hv, rfl⟩
    refine ⟨w - v, ?_, map_sub _ _ _⟩
    rw [map_sub]
    exact (k.gamma J d i).sub_mem hw hv

lemma good (tr : k.Track J d) : (q.chord J d i).Good := by
  rintro _ x ⟨w, hw, rfl⟩
  have dots := k.dots tr.spread tr.laid hw
  exact ⟨q.proj.dots dots.1, (q.xu.dots_iff (fun e => q.firm e)).mp dots.2⟩

lemma sheer (h : (q.chord J d i).Joint) : Sheer k q.u q.π J d i :=
  fun w _ hw => (h ⟨w, hw, rfl⟩).mp

/-- Lift a compressed link along an edge. We use Γ isomorphisms
to supply links at the source and to identify them at the target. -/
lemma lift (e : (q.chord J d i).Edge (q.chord J' d' i'))
    (tr : k.Track J' d') (source : (line k J d i).Iso)
    (target : (line k J' d' i').Iso) (hx : Surjective e.x) :
    e.Back := by
  intro p x h
  obtain ⟨y, hy, rfl⟩ := e.xnet.lift (q.good tr h).2 (hx _)
  obtain ⟨w, hw⟩ := source.2.x _ (q.xu.dots hy)
  have s : (q.chord J d i).link (through q.π w) y := ⟨w, hw, rfl⟩
  refine ⟨_, _, s, ?_, rfl⟩
  obtain ⟨v, hv, rfl⟩ := h
  obtain ⟨u, hu, eq⟩ := e.send s
  have eq' : u = v := (target.1.eq hu hv).mpr rfl
  exact eq.symm.trans (congrArg _ eq')

/-- Preservation of an ordinary isomorphism by compression.
The conditional form lets us cross bijective edges even away
from explicit angular bounds. -/
def Preserves (J : Set (HD I K)) (d : HD I K) (i : ℤ) : Prop :=
  (line k J d i).Iso → (q.chord J d i).Iso

lemma transfer (e : (q.chord J d i).Edge (q.chord J' d' i'))
    (tr : k.Track J' d')
    (old : (line k J d i).Iso ↔ (line k J' d' i').Iso)
    (hp : Bijective e.p) (hx : Bijective e.x) :
    q.Preserves J d i ↔ q.Preserves J' d' i' := by
  constructor
  · intro h y
    have x := old.mpr y
    exact (e.iso_iff (q.lift e tr x y hx.2) hp hx).mp (h x)
  · intro h x
    have y := old.mp x
    exact (e.iso_iff (q.lift e tr x y hx.2) hp hx).mpr (h y)

/-- Rectangular input upgraded to isomorphism of the compressed relation. -/
lemma rect (tr : k.Track J d) (iso : (line k J d i).Iso)
    (h : Sheer k q.u q.π J d i)
    (t : Tie E (P.dot J d i) (X.dot J d i)) :
    (q.chord J d i).Iso := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ x ⟨w, hw, rfl⟩
    refine ⟨h _ _ hw, ?_⟩
    rintro rfl
    have eq : w = 0 := (iso.1 hw).mpr (map_zero _)
    rw [eq]; exact map_zero _
  · -- The map on links to dotted P is injective; the map to dotted X is onto.
    let Z : Submodule E.R ((τ → P.co J d i) × (L → X.co J d i)) :=
      (k.gamma J d i).comap (LinearMap.id.prodMap (through q.u))
    have hz (z : Z) : (z.val.1, through q.u z.val.2) ∈ k.gamma J d i := z.property
    have hl (z : Z) : (q.chord J d i).link (through q.π z.val.1) z.val.2 :=
      ⟨_, hz z, rfl⟩
    let f := through q.π ∘ₗ LinearMap.fst _ _ _ ∘ₗ Z.subtype
    let g := LinearMap.snd _ _ _ ∘ₗ Z.subtype
    let F : Z →ₗ[E.R] (L → P.dot J d i) :=
      LinearMap.pi fun l => ((LinearMap.proj l).comp f).codRestrict _
        (fun z => (q.good tr (hl z)).1 l)
    let G : Z →ₗ[E.R] (L → X.dot J d i) :=
      LinearMap.pi fun l => ((LinearMap.proj l).comp g).codRestrict _
        (fun z => (q.good tr (hl z)).2 l)
    have fi : Injective F := by
      rw [injective_iff_map_eq_zero]
      intro z he
      have eq := h _ _ (hz z) (funext fun l => congrArg Subtype.val (congrFun he l))
      have zw : z.val.1 = 0 := (iso.1 (hz z)).mpr (by rw [eq]; exact map_zero _)
      exact Subtype.ext (Prod.ext zw eq)
    have go : Surjective G := by
      intro x
      obtain ⟨w, hw⟩ := iso.2.x (through q.u (fun l => x l)) (q.xu.dots (fun l => (x l).property))
      exact ⟨⟨(w, _), hw⟩, rfl⟩
    intro p hp
    obtain ⟨z, e⟩ := ((t.pow L).force F G fi go).1 (fun l => ⟨_, hp l⟩)
    exact ⟨_, _, hz z, funext fun l => congrArg Subtype.val (congrFun e l)⟩
  · intro x hx
    obtain ⟨w, hw⟩ := iso.2.x _ (q.xu.dots hx)
    exact ⟨_, _, hw, rfl⟩

/-- Compress a cable to an edge between compressed relations.
The only extra input is naturality against the two fixed maps. -/
def edge
    {p : P.co J d i →ₗ[E.R] P.co J' d' i'}
    {x : X.co J d i →ₗ[E.R] X.co J' d' i'}
    {v : ∀ A, k.allowed A → k.origin U A J d i →ₗ[E.R] k.origin U A J' d' i'}
    (h : Cable k p x v)
    (pn : ∀ w, through q.π (p ∘ w) = p ∘ through q.π w)
    (xn : ∀ y, through q.u (x ∘ y) = x ∘ through q.u y) :
    (q.chord J d i).Edge (q.chord J' d' i') where
  p := vec p
  x := vec x
  pnet := vec_net h.pnet
  xnet := vec_net h.xnet
  send := by
    rintro _ y ⟨w, hw, rfl⟩
    refine ⟨_, ?_, pn w⟩
    change (_, through q.u (x ∘ y)) ∈ _
    erw [xn]
    exact h.carry.forward hw

def res (s : k.Track J d) (t : k.Track J' d) (h : J ⊆ J') (i) :
    (q.chord J d i).Edge (q.chord J' d i) :=
  q.edge (restrict s t h i) (through_res _ h) (through_res _ h)

def up (s : k.Track J d) (t : k.Track J d') (h : d ≤ d') (i) :
    (q.chord J d i).Edge (q.chord J d' i) :=
  q.edge (climb s t h i) (through_up _ h) (through_up _ h)

/-! Compress the exact sequences of `Stellar.Pin`.
This section adapts `../../../Studio/Stellar/Pin`; in particular `solve` uses
the same descent lemma. Each time we need an edge surjective
on links, we use `lift`. -/

variable {a b e g : HD I K}
  (h : Stellar.Pin k J a d e)
include h

lemma attach (vp : (P.F.slot J d).Van 2) (vx : (X.F.slot J d).Van 2)
    (left : (q.chord J d 1).Cover)
    (old : (line k J e 1).Iso) (center : (q.chord J e 1).Iso) :
    q.Preserves (insert a J) e 1 := by
  intro target
  let r := q.res h.te h.tm (Set.subset_insert a J) 1
  have onto : r.Onto :=
    ⟨vec_surj (res_surj h.prow vp), vec_surj (res_surj h.xrow vx)⟩
  exact Tether.Edge.cokernel (q.up h.td h.te h.le 1) r
    ⟨vec_exact (h.prow.short.exact_H _), vec_exact (h.xrow.short.exact_H _)⟩
    (q.good h.te) (q.lift r h.tm old target onto.2) onto center left

def delta : (q.chord (insert a J) e 1).Edge (q.chord J d 2) :=
  q.edge h.out (through_delta _ h.prow rfl) (through_delta _ h.xrow rfl)

lemma exactPair :
    (q.res h.te h.tm (Set.subset_insert a J) 1).ExactPair (q.delta h) :=
  ⟨vec_exact (h.prow.exact_res_delta rfl), vec_exact (h.xrow.exact_res_delta rfl)⟩

structure Open : Prop where
  hit : (q.up h.td h.te h.le 1).Hit
  onto : Surjective (q.delta h).x

lemma solve (i : Stellar.Pin k J b e g) (hi : Stellar.Pin k J (a + b) d g)
    (oh : q.Open h) (oi : q.Open i)
    (target : (line k J d 2).Iso)
    (first : (line k (insert a J) e 1).Iso)
    (last : (q.chord (insert (a + b) J) g 1).Iso) :
    (q.chord J d 2).Joint := by
  let r := q.res h.te h.tm (Set.subset_insert a J) 1
  let t := q.up i.td i.te i.le 1
  let r' := q.res hi.te hi.tm (Set.subset_insert _ J) 1
  have widen (F : Fabric E.R (HD I K)) : F.Hop (insert a J) (insert (a + b) J) e g :=
    .widen (.up i.le) h.p.nonneg hi.p.nonneg
      (by rw [← h.eqn, ← hi.eqn, add_sub_cancel_right, add_sub_cancel_right])
  let w := q.edge (hop h.tm hi.tm (widen _) (widen _) (widen _) 1)
    (through_to _ i.le (widen _).run) (through_to _ i.le (widen _).run)
  refine Tether.Edge.descend r (q.delta h) t w r' (q.delta hi)
    ?_ ?_ ?_ ?_ (q.exactPair h) (q.exactPair hi)
    (q.good h.tm) (q.lift _ h.td first target oh.onto) last.1 oi.hit
  · exact fun z => funext fun t => pushes_res h.prow hi.prow i.le (widen _).run (z t)
  · exact fun z => funext fun t => pushes_res h.xrow hi.xrow i.le (widen _).run (z t)
  · exact fun z => funext fun t => pushes_delta h.prow hi.prow i.le (widen _).run rfl (z t)
  · exact fun z => funext fun t => pushes_delta h.xrow hi.xrow i.le (widen _).run rfl (z t)

lemma via (g : HD I K) (vx : (X.F.slot J g).Van 2) (cover : (q.chord J g 1).Cover)
    (tg : k.Track J g) {b : HD I K} (lb : Laid I.all b) (eqn : d + b = g)
    (p : P.F.Ratio J b a) (x : X.F.Ratio J b a)
    (u : ∀ A, k.allowed A → U.F.Ratio (insert (k.cut A) J) b a)
    (pc : ∀ A, k.allowed A → P.F.Monic (insert (k.cut A) J) b)
    (xc : ∀ A, k.allowed A → X.F.Monic (insert (k.cut A) J) b) :
    q.Open h := by
  refine ⟨?_, vec_surj (delta_surj_via h.x.pierce x.monic x.guard h.eqn eqn rfl vx)⟩
  have dg : d ≤ g := eqn ▸ le_add_of_nonneg_right p.monic.nonneg
  have ge : g + (a - b) ≤ e := by rw [← eqn, add_assoc, add_sub_cancel, h.eqn]
  have sp := p.stirs P.spin (lb.of_all I.e)
  have sx := x.stirs X.spin (lb.of_all I.e)
  have step := Cable.mk (sp.dots ge 1) (sx.dots ge 1)
    (k.carries_ratio tg h.te.laid lb p x u pc xc ge 1)
  let r := q.edge step (through_ratio _ p ge) (through_ratio _ x ge)
  exact (q.up h.td h.te h.le 1).hit_through (q.up h.td tg dg 1) r
    (fun z => funext fun l => up_via p.relay dg ge h.eqn.le _ (z l))
    (fun z => funext fun l => up_via x.relay dg ge h.eqn.le _ (z l)) cover

end Probe

end OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Compression
