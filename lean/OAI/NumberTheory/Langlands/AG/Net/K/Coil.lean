module

public import OAI.NumberTheory.Langlands.AG.Net.K.Canal
import OAI.NumberTheory.Langlands.FiniteProjective.AlgebraBasic
import OAI.NumberTheory.Langlands.AG.BComplex.BaseChange

/-!
# Coils

We package approximation arguments with the filter at top.
A coil is a perfect complex over a colimit, together with approximants at the
finite stages and transition arrows which are coherent and cartesian from
some stage on. A thread is an arrow over an entire such family, eventually
coherent, e.g. one obtained by pushing a stage arrow. This file proves
that threads are the same (mod eventual equality) as arrows at the colimit.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Fluid BComplex Filter

namespace Net.K
variable {k : Type} [CommRing k] {ι : Type} [Preorder ι]

variable {c d e : Canal k ι}

namespace Canal

structure Hom (c d : Canal k ι) where
  app (i) : c.R i ⟶ d.R i
  top : c.top ⟶ d.top
  map {i j} (a : i ≤ j) : c.map a ≫ app j = app i ≫ d.map a
  comm (i) : c.ιmap i ≫ top = app i ≫ d.ιmap i

/-- Identity. -/
def self (c : Canal k ι) : Hom c c where
  app _ := 𝟙 _
  top := 𝟙 _
  map _ := rfl
  comm _ := rfl

def Hom.trans (f : Hom c d) (g : Hom d e) : Hom c e where
  app i := f.app i ≫ g.app i
  top := f.top ≫ g.top
  map a := by rw [← Category.assoc, f.map, Category.assoc, g.map]; rfl
  comm i := by rw [← Category.assoc, f.comm, Category.assoc, g.comm]; rfl

end Canal

structure Coil (c : Canal k ι) (P : BComplex c.top) where
  perfect : P.IsPerf
  obj (i : ι) : BComplex (c.R i)
  leg (i) : ArrK (obj i) P
  map {i j} (a : i ≤ j) : ArrK (obj i) (obj j)
  base_leg (i) : ⌊leg i⌋ₐ = c.ιmap i
  base_map {i j} (a : i ≤ j) : ⌊map a⌋ₐ = c.map a
  ok (i : ι) : Prop
  ev : ∀ᶠ i in atTop, ok i
  mono {i j} (h : ok i) (a : i ≤ j) : ok j
  perf {i} (h : ok i) : (obj i).IsPerf
  leg_cart {i} (h : ok i) : Cart (leg i)
  map_cart {i j} (h : ok i) (a : i ≤ j) : Cart (map a)
  comm {i j} (h : ok i) (a : i ≤ j) : map a ≫ₐ leg j = leg i
  trans {i j l} (h : ok i) (a : i ≤ j) (b : j ≤ l) :
    map a ≫ₐ map b = map (a.trans b)

attribute [simp] Coil.base_leg Coil.base_map

variable {P : BComplex c.top} {Q : BComplex d.top} {R : BComplex e.top}

structure Thread (p : Coil c P) (q : Coil d Q) (f : Canal.Hom c d) where
  top : ArrK P Q
  app (i : ι) : ArrK (p.obj i) (q.obj i)
  bt : ⌊top⌋ₐ = f.top
  base (i) : ⌊app i⌋ₐ = f.app i
  ev : ∀ᶠ i in atTop, app i ≫ₐ q.leg i = p.leg i ≫ₐ top ∧
    ∀ ⦃j⦄ (a : i ≤ j), app i ≫ₐ q.map a = p.map a ≫ₐ app j

attribute [simp] Thread.bt Thread.base

namespace Thread

set_option backward.isDefEq.respectTransparency.types false in
def id (p : Coil c P) : Thread p p c.self where
  top := (complexes k).id _
  app _ := (complexes k).id _
  bt := Fluid.base_id ..
  base _ := Fluid.base_id ..
  ev := Eventually.of_forall fun i => ⟨by simp, fun j a => by simp⟩

variable {p : Coil c P} {q : Coil d Q} {r : Coil e R}
  {f f' : Canal.Hom c d} {g : Canal.Hom d e}

def trans (x : Thread p q f) (y : Thread q r g) : Thread p r (f.trans g) where
  top := x.top ≫ₐ y.top
  app i := x.app i ≫ₐ y.app i
  bt := by erw [Fluid.base_comp, x.bt, y.bt]; rfl
  base i := by erw [Fluid.base_comp, x.base, y.base]; rfl
  ev := by
    filter_upwards [x.ev, y.ev] with i a b
    exact ⟨by erw [Fluid.assoc, b.1, ← Fluid.assoc, a.1, Fluid.assoc],
      fun _ h => by erw [Fluid.assoc, b.2, ← Fluid.assoc, a.2, Fluid.assoc]⟩

lemma detect [Nonempty ι] [IsDirectedOrder ι] (x : Thread p q f) (y : Thread p q f')
    (b : ∀ i, f.app i = f'.app i) (e : x.top = y.top) :
    ∀ᶠ i in atTop, x.app i = y.app i := by
  obtain ⟨i, hp, hq, hx, hy⟩ := (p.ev.and (q.ev.and (x.ev.and y.ev))).exists
  have h : x.app i ≫ₐ q.leg i = y.app i ≫ₐ q.leg i := by rw [hx.1, hy.1, e]
  filter_upwards [eventually_ge_atTop i, Canal.detect (p.perf hp) (q.perf hq)
    (q.base_leg i) (q.leg_cart hq) (by simp [b]) h] with j a s
  exact (p.map_cart hp a).ext (by simp [b])
    (by rw [← hx.2, ← hy.2]; exact s a _ (q.base_map a))

end Thread

namespace Coil
variable {p : Coil c P} {q : Coil d Q} {i : ι}
  {U : BComplex (c.R i)} {V : BComplex (d.R i)}

structure Pin (p : Coil c P) (U : BComplex (c.R i)) where
  top : ArrK U P
  leg {j} (a : i ≤ j) : ArrK U (p.obj j)
  bt : ⌊top⌋ₐ = c.ιmap i
  base {j} (a : i ≤ j) : ⌊leg a⌋ₐ = c.map a
  ct : Cart top
  cart {j} (a : i ≤ j) : Cart (leg a)
  comm {j} (a : i ≤ j) : leg a ≫ₐ p.leg j = top
  trans {j l} (a : i ≤ j) (b : j ≤ l) : leg a ≫ₐ p.map b = leg (a.trans b)

def pin (p : Coil c P) (h : p.ok i) : p.Pin (p.obj i) where
  top := p.leg i
  leg a := p.map a
  bt := p.base_leg i
  base a := p.base_map a
  ct := p.leg_cart h
  cart a := p.map_cart h a
  comm a := p.comm h a
  trans a b := p.trans h a b

set_option backward.isDefEq.respectTransparency.types false in
lemma Pin.extend (u : p.Pin U) (v : q.Pin V) (f : Canal.Hom c d)
    {k₀ : ArrK U V} (hk : ⌊k₀⌋ₐ = f.app i) :
    ∃ x : Thread p q f, k₀ ≫ₐ v.top = u.top ≫ₐ x.top ∧
      ∀ {j} (a : i ≤ j), k₀ ≫ₐ v.leg a = u.leg a ≫ₐ x.app j := by
  obtain ⟨x, bx, hx⟩ := u.ct.lift f.top (k₀ ≫ₐ v.top) (by
    rw [Fluid.base_comp, hk, v.bt, u.bt, f.comm])
  have L (j) : ∃ y : ArrK (p.obj j) (q.obj j), ⌊y⌋ₐ = f.app j ∧
      ∀ (a : i ≤ j), k₀ ≫ₐ v.leg a = u.leg a ≫ₐ y := by
    by_cases a : i ≤ j
    · obtain ⟨y, b, h⟩ := (u.cart a).lift (f.app j) (k₀ ≫ₐ v.leg a)
        (by rw [Fluid.base_comp, hk, v.base, u.base, f.map])
      exact ⟨y, b, fun _ => h.symm⟩
    · exact ⟨hit _ 0, rfl, fun h => (a h).elim⟩
  choose y b h using L
  refine ⟨⟨x, y, bx, b, ?_⟩, hx.symm, fun a => h _ a⟩
  filter_upwards [eventually_ge_atTop i] with j a
  constructor
  · apply (u.cart a).ext (by simp [bx, b, f.comm])
    rw [← Fluid.assoc, ← h, Fluid.assoc, v.comm, ← hx,
      ← Fluid.assoc, u.comm]
  · intro l r
    apply (u.cart a).ext (by simp [b, f.map])
    rw [← Fluid.assoc, ← h, Fluid.assoc, v.trans,
      ← Fluid.assoc _ (u.leg a), u.trans, ← h]

set_option backward.isDefEq.respectTransparency.types false in
/-- Every arrow over the limit has a thread. -/
lemma lift [Nonempty ι] [IsDirectedOrder ι] (p : Coil c P) (q : Coil d Q)
    (f : Canal.Hom c d) {x : ArrK P Q} (b : ⌊x⌋ₐ = f.top) :
    ∃ y : Thread p q f, y.top = x := by
  obtain ⟨i, hp, hq⟩ := (p.ev.and q.ev).exists
  have bx : ⌊p.leg i ≫ₐ x⌋ₐ = f.app i ≫ d.ιmap i := by simp [b, f.comm]
  obtain ⟨j, a, k⟩ := ((eventually_ge_atTop i).and (Canal.lift_map
    (p.perf hp) (q.perf hq) (q.base_leg i) (q.leg_cart hq) bx)).exists
  obtain ⟨m, bm, em⟩ := k a _ _ (q.base_map a) (q.base_leg j) (q.comm hq a)
  obtain ⟨n, bn, en⟩ := (p.map_cart hp a).lift (f.app j) m (by simp [bm, f.map])
  obtain ⟨y, e, -⟩ := (p.pin (p.mono hp a)).extend (q.pin (q.mono hq a)) f bn
  change n ≫ₐ q.leg j = p.leg j ≫ₐ y.top at e
  refine ⟨y, (p.leg_cart hp).ext (by simp [b]) ?_⟩
  rw [← em, ← en, Fluid.assoc, e, ← Fluid.assoc, p.comm hp a]

lemma move {A B : CommAlgCat.{0} k} {P : BComplex A}
    (hp : P.IsPerf) (φ : A ⟶ B) :
    ∃ (Q : BComplex B) (v : ArrK P Q), Q.IsPerf ∧ ⌊v⌋ₐ = φ ∧ Cart v := by
  obtain ⟨Q, f, t⟩ := exists_bc P (ring φ)
  exact ⟨Q, hit _ f, hp.baseChange t, rfl, bc_cart t⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma seed (hu : U.IsPerf) (hp : P.IsPerf) {x : ArrK U P}
    (bx : ⌊x⌋ₐ = c.ιmap i) (cx : Cart x) :
    ∃ p : Coil c P, ∃ u : p.Pin U, u.top = x := by
  have mk (j) : ∃ Z : BComplex (c.R j), ∀ a : i ≤ j,
      ∃ y : ArrK U Z, Z.IsPerf ∧ ⌊y⌋ₐ = c.map a ∧ Cart y := by
    by_cases a : i ≤ j
    · obtain ⟨Z, h⟩ := move hu (c.map a)
      exact ⟨Z, fun _ => h⟩
    · exact ⟨single (ModuleCat.of _ (c.R j)) 0, fun h => (a h).elim⟩
  choose Z h using mk
  choose y hz b t using h
  have ml (j) : ∃ w : ArrK (Z j) P, ⌊w⌋ₐ = c.ιmap j ∧
      ∀ a, y j a ≫ₐ w = x := by
    by_cases a : i ≤ j
    · obtain ⟨w, bw, e⟩ := (t j a).lift (c.ιmap j) x (by simp [b, bx, c.comm])
      exact ⟨w, bw, fun _ => e⟩
    · exact ⟨hit _ 0, rfl, fun h => (a h).elim⟩
  have mm (j l : ι) (g : j ≤ l) : ∃ r : ArrK (Z j) (Z l), ⌊r⌋ₐ = c.map g ∧
      ∀ a, y j a ≫ₐ r = y l (a.trans g) := by
    by_cases a : i ≤ j
    · obtain ⟨r, br, e⟩ := (t j a).lift (c.map g) (y _ (a.trans g)) (by simp [b, c.trans])
      exact ⟨r, br, fun _ => e⟩
    · exact ⟨hit _ 0, rfl, fun h => (a h).elim⟩
  choose w bw ew using ml
  choose r br er using mm
  let p : Coil c P := {
    perfect := hp
    obj := Z
    leg := w
    map := r _ _
    base_leg := bw
    base_map := br _ _
    ok := (i ≤ ·)
    ev := eventually_ge_atTop i
    mono := le_trans
    perf := hz _
    leg_cart := fun a => (t _ a).of_comp (by rw [ew]; exact cx)
    map_cart := fun a _ => (t _ a).of_comp (by rw [er]; exact t ..)
    comm := fun a _ => (t _ a).ext (by simp [br, bw, c.comm])
      (by rw [← Fluid.assoc, er, ew, ew])
    trans := fun a _ _ => (t _ a).ext (by simp [br, c.trans])
      (by rw [← Fluid.assoc, er, er, er]) }
  exact ⟨p, ⟨x, y _, bx, b _, cx, t _, ew _, fun a g => er _ _ g a⟩, rfl⟩

lemma emit (hu : U.IsPerf) :
    ∃ (P : BComplex c.top) (p : Coil c P), Nonempty (p.Pin U) := by
  obtain ⟨P, x, hp, bx, cx⟩ := move hu (c.ιmap i)
  obtain ⟨p, u, -⟩ := seed hu hp bx cx
  exact ⟨P, p, ⟨u⟩⟩

end Coil
end Net.K
end OAI.NumberTheory.Langlands.AG
