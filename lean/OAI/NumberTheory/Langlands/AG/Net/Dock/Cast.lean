module

public import OAI.NumberTheory.Langlands.AG.Net.Dock
import OAI.NumberTheory.Langlands.AG.Net.K.Thread
import OAI.NumberTheory.Langlands.AG.Net.K.Spin

/-!
# Pad continuity: existence

Given a whole diagram at the limit, lift its restriction to the finite pad
and extend to the whole stage via descent. Its pullback at the limit is
identified with the original by comparison along the pier legs.
-/



open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Fluid Filter Net.K
open scoped InvSystem

namespace Net.Dock

variable {k : Type} [CommRing k]

section
variable {X : Fluid k} [Free X] {D E : KD X} {o : Pad X}
    {A B : CommAlgCat.{0} k} {P : BComplex A} {Q : BComplex B}

lemma compare (s : o.Covers) (d : Whole D) (e : Whole E)
    (l r : ArrK P Q)
    {a : ArrK P (D.val o.x)} {b : ArrK Q (D.val o.y)}
    {u : ArrK P (E.val o.x)} {v : ArrK Q (E.val o.y)}
    (ba : ⌊a⌋ₐ = ⌊u⌋ₐ) (bb : ⌊b⌋ₐ = ⌊v⌋ₐ)
    (ca : Cart a) (cb : Cart b) (cu : Cart u)
    (ld : l ≫ₐ b = a ≫ₐ D.map o.l) (rd : r ≫ₐ b = a ≫ₐ D.map o.r)
    (le : l ≫ₐ v = u ≫ₐ E.map o.l) (re : r ≫ₐ v = u ≫ₐ E.map o.r) :
    Like D E := by
  obtain ⟨m, bm, rfl⟩ := ca.lift (𝟙 _) u (by simp [ba])
  obtain ⟨n, bn, rfl⟩ := cb.lift (𝟙 _) v (by simp [bb])
  obtain ⟨f, h⟩ := Pad.hom s d.good d.strong e.along m n bm bn
    (ca.ext (by simp [bm, bn]) (by erw [← Fluid.assoc, ← ld, Fluid.assoc, le, Fluid.assoc]))
    (ca.ext (by simp [bm, bn]) (by erw [← Fluid.assoc, ← rd, Fluid.assoc, re, Fluid.assoc]))
  exact pad_like s d e f (by rw [h]; exact ca.of_comp cu)

end

variable {ι : Type} [Preorder ι]
  {X : Space k} {G : GD X} {S : InvSystem k ι} {π : ∀ i, X ⟶ S.obj i}
  {T : G.Tower π} {i : ι} {h : T.IsAffineLimit} {D : KD G.token}

section
variable {A B : CommAlgCat.{0} k} {x : S.obj i A} {y : S.obj i B}
  (p : Pier h x) (q : Pier h y) (f : (T.stage i).token.hom x y)

lemma leg_compat (j : Set.Ici i) (E : KD (T.stage j).token)
    {P : BComplex (p.c.R j)} {Q : BComplex (q.c.R j)}
    {l : ArrK P Q} {u : ArrK P (E.val (p.point j))} {v : ArrK Q (E.val (q.point j))}
    (e : l ≫ₐ v = u ≫ₐ E.map (p.rise q f j)) :
    l ≫ₐ v ≫ₐ E.map (q.leg j) = (u ≫ₐ E.map (p.leg j)) ≫ₐ
      E.map ((T.proj j).token.map (p.top q f)) := by
  erw [← Fluid.assoc, e, Fluid.assoc, Fluid.assoc, ← E.map_comp, ← E.map_comp,
    p.leg_square]

lemma base_leg (j : Set.Ici i) (E : KD (T.stage j).token)
    (a : Coil p.c (D.val p.pointTop))
    {u : ArrK (a.obj j) (E.val (p.point j))} (b : ⌊u⌋ₐ = 𝟙 _) :
    ⌊a.leg j⌋ₐ = ⌊u ≫ₐ E.map (p.leg j)⌋ₐ := by
  erw [base_comp, b, Category.id_comp, E.base_map, a.base_leg]
  rfl

variable [IsDirectedOrder ι]

lemma grow (d : Whole D) (a : Coil p.c (D.val p.pointTop)) (b : Coil q.c (D.val q.pointTop)) :
    ∃ l : Thread a b (p.hom q f),
      l.top = D.map (p.top q f) ∧ ∀ᶠ j in atTop,
        Cart (l.app j) ∧ l.app j ≫ₐ b.leg j = a.leg j ≫ₐ D.map (p.top q f) := by
  obtain ⟨l, e⟩ := a.lift b (p.hom q f) (x := D.map (p.top q f)) (D.base_map _)
  exact ⟨l, e, (l.cart (by rw [e]; exact d.cart _)).and
    (l.ev.mono fun _ t => t.1.trans (by rw [e]))⟩

end

variable [IsDirectedOrder ι] (s : Dock h i)

lemma faces {a : Coil s.p.c (D.val s.p.pointTop)}
    {b : Coil s.q.c (D.val s.q.pointTop)} {c : Coil s.r.c (D.val s.r.pointTop)}
    {f g u v} {l : Thread a b (s.p.hom s.q f)} {r : Thread a b (s.p.hom s.q g)}
    {e : Thread b c (s.q.hom s.r u)} {d : Thread b c (s.q.hom s.r v)}
    (hl : l.top = D.map (s.p.top s.q f)) (he : e.top = D.map (s.q.top s.r u))
    (hr : r.top = D.map (s.p.top s.q g)) (hd : d.top = D.map (s.q.top s.r v))
    (h : s.p.top s.q f ≫ₐ s.q.top s.r u = s.p.top s.q g ≫ₐ s.q.top s.r v)
    (hb : ∀ j, s.p.rise s.q f j ≫ₐ s.q.rise s.r u j =
      s.p.rise s.q g j ≫ₐ s.q.rise s.r v j) :
    ∀ᶠ j in atTop, l.app j ≫ₐ e.app j = r.app j ≫ₐ d.app j := by
  refine (l.trans e).detect (r.trans d)
    (fun j => congrArg (T.stage j).token.base (hb j)) ?_
  change l.top ≫ₐ e.top = r.top ≫ₐ d.top
  erw [hl, he, hr, hd, ← D.map_comp, ← D.map_comp, h]

include s

public lemma lift_diagram (d : Whole D) :
    ∀ᶠ j : Set.Ici i in atTop,
      ∃ E, Whole E ∧ Like D (pull (T.proj j).token E) := by
  obtain ⟨a⟩ := s.p.c.spin (d.perf s.p.pointTop)
  obtain ⟨b⟩ := s.q.c.spin (d.perf s.q.pointTop)
  obtain ⟨c⟩ := s.r.c.spin (d.perf s.r.pointTop)
  obtain ⟨l, hl, el⟩ := grow s.p s.q s.o.l d a b
  obtain ⟨r, hr, er⟩ := grow s.p s.q s.o.r d a b
  obtain ⟨x, hx, ex⟩ := grow s.q s.r s.o.e d b c
  obtain ⟨y, hy, -⟩ := grow s.q s.r s.o.d d b c
  obtain ⟨z, hz, -⟩ := grow s.q s.r s.o.t d b c
  filter_upwards [a.ev, b.ev, el, er, ex,
    s.faces hl hx hl hz s.padTop.left (fun j => (s.pad j).left),
    s.faces hr hx hl hy s.padTop.middle (fun j => (s.pad j).middle),
    s.faces hr hy hr hz s.padTop.right (fun j => (s.pad j).right)]
    with j ha hb lj rj xj left mid right
  obtain ⟨E, g, t, u, v, bu, bv, cu, le, re⟩ := Pad.extend (s.pad_covers j)
    (l.app j) (r.app j) (x.app j) (y.app j) (z.app j) left mid right
    (l.base j) (r.base j) (x.base j) (y.base j) (z.base j)
    (ok_iff.mpr (a.perf ha)) lj.1 rj.1 xj.1
  have e := whole g t
  exact ⟨E, e, compare s.padTop_covers d (e.pull _) (l.app j) (r.app j)
    (base_leg s.p j E a bu) (base_leg s.q j E b bv)
    (a.leg_cart ha) (b.leg_cart hb) (cu.comp (e.cart _)) lj.2 rj.2
    (leg_compat s.p s.q s.o.l j E le) (leg_compat s.p s.q s.o.r j E re)⟩

end Net.Dock
end OAI.NumberTheory.Langlands.AG
