module

public import OAI.NumberTheory.Langlands.AG.Net.K.Coil
public import OAI.NumberTheory.Langlands.AG.Net.K.Tri
import OAI.NumberTheory.Langlands.FiniteProjective.AlgebraBasic

/-!
# Threaded reflection

Contractibility, cartesianness and triangles reflect from the limit.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Fluid BComplex Filter

namespace Net.K
variable {k : Type} [CommRing k] {ι : Type} [Preorder ι]
variable [Nonempty ι] [IsDirectedOrder ι]
  {c d : Canal k ι} {P Q R : BComplex c.top}
  {p : Coil c P} {q : Coil c Q} {r : Coil c R}

namespace Thread

set_option backward.isDefEq.respectTransparency.types false in
lemma vertical (x : Thread p q c.self) (h : Cart x.top) :
    ∀ᶠ i in atTop, Cart (x.app i) := by
  obtain ⟨g, b, a, z⟩ := h.inverse x.bt
  obtain ⟨y, rfl⟩ := q.lift p c.self b
  filter_upwards [(x.trans y).detect (id p) (fun _ => rfl) a,
    (y.trans x).detect (id q) (fun _ => rfl) z] with i hi hj
  change x.app i ≫ₐ y.app i = _ at hi
  change y.app i ≫ₐ x.app i = _ at hj
  constructor
  · intro _ _ _ k e
    refine ⟨y.app i ≫ₐ k, ?_, ?_⟩
    · rw [base_comp, ← e, ← Category.assoc, ← base_comp, hj]
      simp [id]
    · rw [← Fluid.assoc, hi]
      exact Fluid.id_comp ..
  · intro _ _ _ _ _ e
    have := congrArg (fun h => y.app i ≫ₐ h) e
    rw [← Fluid.assoc, ← Fluid.assoc, hj] at this
    simpa [id] using this

lemma cart {S : BComplex d.top} {s : Coil d S} {f : Canal.Hom c d}
    (x : Thread p s f) (h : Cart x.top) :
    ∀ᶠ i in atTop, Cart (x.app i) := by
  obtain ⟨i, hi⟩ := p.ev.exists
  obtain ⟨V, g, hv, bg, cg⟩ := Coil.move (p.perf hi) (f.app i)
  obtain ⟨Z, z, ⟨v⟩⟩ := Coil.emit hv
  obtain ⟨y, t, tj⟩ := (p.pin hi).extend v f bg
  have cy := (p.pin hi).ct.of_comp (t ▸ cg.comp v.ct)
  obtain ⟨m, b, h'⟩ := cy.lift (𝟙 _) x.top (by simp)
  obtain ⟨u, rfl⟩ := z.lift s d.self b
  have hu := cy.of_comp (h'.symm ▸ h)
  filter_upwards [eventually_ge_atTop i, u.vertical hu,
    (y.trans u).detect x (fun _ => rfl) h'] with j a h₁ h₂
  have cj : Cart (y.app j) := ((p.pin hi).cart a).of_comp
    (by rw [← tj]; exact cg.comp (v.cart a))
  rw [← h₂]
  exact cj.comp h₁

end Thread

section Shift
omit [Nonempty ι] [IsDirectedOrder ι]

def Coil.shift (p : Coil c P) : Coil c P.shift where
  perfect := p.perfect
  obj i := (p.obj i).shift
  leg i := sh (p.leg i)
  map a := sh (p.map a)
  base_leg := by simp
  base_map := by simp
  ok := p.ok
  ev := p.ev
  mono := p.mono
  perf h := p.perf h
  leg_cart h := sh_cart (p.leg_cart h)
  map_cart h a := sh_cart (p.map_cart h a)
  comm h a := by rw [← sh_comp, p.comm h a]
  trans h a b := by rw [← sh_comp, p.trans h a b]

end Shift

section
variable {A : CommAlgCat.{0} k} {U V W W' : BComplex A}
  {x : ArrK U V} {y : ArrK V W} {z : ArrK W U.shift}
  {y' : ArrK V W'} {z' : ArrK W' U.shift}

set_option backward.isDefEq.respectTransparency.types false in
lemma Tri.change (t : Tri x y z) (t' : Tri x y' z') :
    ∃ m, ⌊m⌋ₐ = 𝟙 _ ∧ Cart m ∧ y ≫ₐ m = y' ∧ m ≫ₐ z' = z := by
  obtain ⟨_, rfl⟩ := exists_vhit x t.bx
  obtain ⟨u, bu, cu, rfl, e⟩ := t.compare
  obtain ⟨v, bv, cv, rfl, h⟩ := t'.compare
  obtain ⟨m, b, rfl⟩ := cu.lift (𝟙 _) v (by simp [bu, bv])
  exact ⟨m, b, cu.of_comp cv, Fluid.assoc .., cu.ext (by simp [b, t.bz, t'.bz])
    (by rw [← Fluid.assoc, h, e])⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma Tri.of_change (t : Tri x y z) (hu : U.IsPerf) (hv : V.IsPerf)
    (b : ⌊y'⌋ₐ = 𝟙 _) (c : ⌊z'⌋ₐ = 𝟙 _) {m : ArrK W W'}
    (h : ⌊m⌋ₐ = 𝟙 _) (a : Cart m) (e : y ≫ₐ m = y') (e' : m ≫ₐ z' = z) :
    Tri x y' z' := by
  obtain ⟨_, rfl⟩ := exists_vhit x t.bx
  obtain ⟨u, bu, cu, rfl, g⟩ := t.compare
  exact tri_compare hu hv b c (by simp [bu, h]) (cu.comp a)
    (by rw [← Fluid.assoc, e]) (by rw [Fluid.assoc, e', g])

lemma complete (hu : U.IsPerf) (hv : V.IsPerf) (b : ⌊x⌋ₐ = 𝟙 _) :
    ∃ (W : BComplex A) (y : ArrK V W) (z : ArrK W U.shift), W.IsPerf ∧ Tri x y z := by
  obtain ⟨f, rfl⟩ := exists_vhit x b
  exact ⟨cone f, cin f, cout f, hv.prod hu,
    tri_compare hu hv rfl rfl (base_id ..) (cart_id _) (Fluid.comp_id ..) (Fluid.id_comp ..)⟩

end

lemma Thread.tri (x : Thread p q c.self) (y : Thread q r c.self)
    (z : Thread r p.shift c.self) (t : Tri x.top y.top z.top) :
    ∀ᶠ i in atTop, Tri (x.app i) (y.app i) (z.app i) := by
  obtain ⟨i, hp, hq, hx, hxj⟩ := (p.ev.and (q.ev.and x.ev)).exists
  obtain ⟨V, g, h, hv, ht⟩ := complete (p.perf hp) (q.perf hq) (x.base i)
  obtain ⟨S, s, ⟨v⟩⟩ := Coil.emit hv
  obtain ⟨a, e, ej⟩ := (q.pin hq).extend v c.self ht.by_
  obtain ⟨b, f, fj⟩ := v.extend (p.shift.pin hp) c.self ht.bz
  have t' := ht.ascend (p.perf hp) (q.perf hq) p.perfect q.perfect
    (p.base_leg i) (q.base_leg i) v.bt (p.leg_cart hp) (q.leg_cart hq) v.ct
    hx e f x.bt a.bt b.bt
  obtain ⟨m, bm, cm, ea, eb⟩ := t'.change t
  obtain ⟨u, rfl⟩ := s.lift r c.self bm
  filter_upwards [eventually_ge_atTop i, p.ev, q.ev, u.vertical cm,
    (a.trans u).detect y (fun _ => rfl) ea, (u.trans z).detect b (fun _ => rfl) eb]
    with j k hpj hqj cu h₁ h₂
  have tj := ht.ascend (p.perf hp) (q.perf hq) (p.perf hpj) (q.perf hqj)
    (p.base_map k) (q.base_map k) (v.base k) (p.map_cart hp k) (q.map_cart hq k) (v.cart k)
    (hxj k) (ej k) (fj k) (x.base j) (a.base j) (b.base j)
  exact tj.of_change (p.perf hpj) (q.perf hqj) (y.base j) (z.base j)
    (u.base j) cu h₁ h₂

lemma zero_comm {A B : CommAlgCat.{0} k} {U : BComplex A} {V : BComplex B}
    (x : ArrK U V) : vhit 0 ≫ₐ x = x ≫ₐ vhit 0 := by
  obtain ⟨φ, f, rfl⟩ := hit_repr x
  erw [hit_comp, hit_comp]
  refine hit_ext' rfl (fun m => ?_)
  exact map_zero f.m

lemma Coil.zero (p : Coil c P) (h : P.IsZero) : ∀ᶠ i in atTop, (p.obj i).IsZero := by
  let x : Thread p p c.self := ⟨vhit 0, fun _ => vhit 0, rfl, fun _ => rfl,
    Eventually.of_forall fun _ => ⟨zero_comm _, fun _ _ => zero_comm _⟩⟩
  filter_upwards [(Thread.id p).detect x (fun _ => rfl) (vhit_eq.mpr h)] with i e
  exact vhit_eq.mp e

end Net.K
end OAI.NumberTheory.Langlands.AG
