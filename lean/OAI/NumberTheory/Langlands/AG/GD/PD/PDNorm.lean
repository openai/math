module

public import OAI.NumberTheory.Langlands.AG.GD.PD.PDGap
public import OAI.NumberTheory.Langlands.AG.GD.FreshHull

/-!
# Norm through a proper witness

Like `Crystal` (including short variants of some arguments),
but not limited to finite branches. Instead of configurations of
points, we want configurations of values. Separation:

* PDGap provides a gap-fiber, with boundedly many values and
  no collisions of values on specialization.
* Take relative powers; then the closure of distinct-value configurations
  (still groupoid-stable thanks to Airy).
  In that space, collisions cannot occur over a nonempty stable open
  (containing the gap-point), hence in particular over principal points.
* For very high powers the closure misses the principal fiber,
  since otherwise it would hit the gap-fiber.

Thus we can choose the configuration degree n occurring over
our principal point such that n+1 can't occur. Over a sufficiently
small neighborhood the configuration of n values is unique up
to permutation in each fiber (at field points): the product
works as our fiberwise norm.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.GD

open Set Function _root_.CategoryTheory Space QC

set_option autoImplicit false

namespace PD

open Crystal

variable {k : Type} [Field k] {X Y : Space k} {G : GD X} {H : GD Y}
    {f : Y ⟶ X} {F : Map H G f} {A : CommAlgCat.{0} k}

/-- Version of `Crystal.Power`, with "finite" generalized. -/
structure Power (F : Map H G f) (n : ℕ) where
  Z : Space k
  I : GD Z
  g : Z ⟶ X
  base : Map I G g
  cart : base.Cart
  cl : UniversallyClosed g
  leg : Fin n → Arm F base

namespace Power
variable {n : ℕ} (P : Power F n)

def tuple (z : P.Z A) : Fin n → Y A := fun i => (P.leg i).π.app z

lemma over (z : P.Z A) (i) : f.app (P.tuple z i) = P.g.app z :=
  (P.leg i).at_obj z

def Full : Prop := ∀ {B} (x : X B) (y : Fin n → Y B), (∀ i, f.app (y i) = x) →
  ∃ z, P.g.app z = x ∧ P.tuple z = y

lemma exists_full [ChartedAPI k] (cx : Charted X) (cy : Charted Y) (h : F.Cart)
    (hf : UniversallyClosed f) (n : ℕ) :
    ∃ P : Power F n, P.Full ∧ Charted P.Z := by
  induction n with
  | zero =>
    exact ⟨⟨X, G, _, refl _, cart_refl _, (ClosedImm.of_isIso _).universallyClosed, Fin.elim0⟩,
      fun x _ _ => ⟨x, rfl, funext fun i => Fin.elim0 i⟩,cx⟩
  | succ n ih =>
    obtain ⟨P,hP,c⟩ := ih
    let Q := (action h).pull P.base
    refine ⟨⟨_,_,_, Q.map.trans P.base, Q.cart.trans P.cart,
      (hf.pb_snd _).comp P.cl,
      Fin.cons (Arm.head h P.base) fun i => (P.leg i).along Q.map⟩, ?_, cy.pb c cx _ _⟩
    intro B x y e
    obtain ⟨z,ez,t⟩ := hP x (fun i => y i.succ) (fun i => e _)
    refine ⟨⟨(y 0,z),(e _).trans ez.symm⟩,ez,funext fun i => ?_⟩
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact congrFun t i

variable (L : ELine G) (s : Sections f L)

def val (z : P.Z A) {x} (e : P.g.app z = x) (i : Fin n) : L.sheaf.val.obj x :=
  s.evalOver _ ((P.over z i).trans e)

structure Correct (U : Set X.Pt) : Prop where
  reduced : Reduced P.Z
  distinct {K : Type} [Field K] [Algebra k K] (z : P.Z (CommAlgCat.of k K))
    {x} (e : P.g.app z = x) : point x ⊥ ∈ U → Injective (P.val L s z e)
  hit {K : Type} [Field K] [Algebra k K] (x : X (CommAlgCat.of k K))
    (y : Fin n → _) (e : ∀ i, f.app (y i) = x) :
    Injective (fun i => s.evalOver _ (e i)) → point x ⊥ ∈ range (ptMap P.g)

def sep : Set P.Z.Pt :=
  ⋂ i, ⋂ j, ⋂ (_ : i ≠ j), apart L s (P.leg i).comm (P.leg j).comm

lemma sep_test {K : Type} [Field K] [Algebra k K] (z : P.Z (CommAlgCat.of k K))
    {x} (e : P.g.app z = x) :
    point z ⊥ ∈ P.sep L s ↔ Injective (P.val L s z e) := by
  simp only [sep, mem_iInter, apart_test _ _ _ _ z e]
  exact ⟨fun h i j => not_imp_not.mp (h i j), fun h _ _ => h.ne⟩

lemma sep_open : IsOpen (P.sep L s) :=
  isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ =>
    isOpen_iInter_of_finite fun _ =>
      Sec.isOpen_nonvanishing _ (L.isLine.isBundle.pull _)

lemma sep_stable (h : P.Full) (v : (L.pull F).sheaf.Inv s) (nv : s.nonvanishing.Nonempty) :
    P.I.Stable (P.sep L s) := by
  obtain ⟨y,w⟩ := nv
  induction y using Pt.inductionField
  rename_i y
  obtain ⟨z,-,d⟩ := h (f.app y) (fun _ => y) (fun _ => rfl)
  have a (i) : ptMap (P.leg i).π (point z ⊥) ∈ s.nonvanishing := by
    rw [ptMap_point]
    change point (P.tuple z i) ⊥ ∈ _
    rw [d]
    exact w
  have u (i) := ((P.leg i).along_good L v (a i)).1
  refine .iInter fun i => .iInter fun j => .iInter fun _ =>
    EQC.Inv.stable (M := (L.pull P.base).sheaf) ?_ (L.isLine.isBundle.pull _)
  intro _ _ _ _ e
  exact (map_sub ((L.pull P.base).sheaf.act e) _ _).trans
    (congrArg₂ (· - ·) (u i e) (u j e))

lemma sep_closure {z m} (h : GapAt L s z m) :
    ∀ y ∈ closure (P.sep L s), ptMap P.g y = z → y ∈ P.sep L s := by
  intro y d e
  simp only [sep,mem_iInter]
  intro i j a
  refine h.apart_closed _ _ y (closure_mono ?_ d) e
  exact fun _ u => mem_iInter.mp (mem_iInter.mp (mem_iInter.mp u i) j) a

/-- Take the reduced closure of the distinct-value locus,
excluding bases of collisions to obtain correctness over U. -/
lemma configs [ChartedAPI k] (b : G.TileBase) (a : G.Airy) (c : F.Cart)
    (u : UniversallyClosed f) (cy : Charted Y)
    (v : (L.pull F).sheaf.Inv s) (nv : s.nonvanishing.Nonempty) {z m} (h : GapAt L s z m)
    (n : ℕ) :
    ∃ (P : Power F n) (U : Set X.Pt), G.Stable U ∧ IsOpen U ∧ z ∈ U ∧ P.Correct L s U := by
  obtain ⟨Q,q,r⟩ := exists_full b.obj cy c u n
  let T := closure (Q.sep L s)
  have g := Q.sep_stable L s q v nv
  have d := g.closure ((a.cart Q.base Q.cart).arr r).2
  have e := (b.pull Q.base Q.cart r).cart_red d isClosed_closure.isLocallyClosed
  let D := Q.I.redMap T
  refine ⟨⟨_,_,_, D.trans Q.base, e.trans Q.cart,
      (r.red_closed isClosed_closure).universallyClosed.comp Q.cl,
      fun i => (Q.leg i).along D⟩, _, (Q.cart.image (d.inter g.compl)).compl,
    (Q.cl.isClosedMap _ (isClosed_closure.inter (Q.sep_open L s).isClosed_compl)).isOpen_compl,
    ?_, reduced_red _, ?_, ?_⟩
  · rintro ⟨y,⟨t,n⟩,j⟩
    exact n (Q.sep_closure L s h y t j)
  · rintro _ _ _ ⟨y,hy⟩ x e k
    have : point y ⊥ ∈ Q.sep L s := by
      by_contra i
      exact k ⟨point y ⊥, ⟨(mem_red_iff y).mp hy _,i⟩, congrArg (point · ⊥) e⟩
    exact (Q.sep_test L s y e).mp this
  · intro _ _ _ x y e j
    obtain ⟨w,l,rfl⟩ := q x y e
    have t := subset_closure ((Q.sep_test L s w l).mpr j)
    obtain ⟨p,d⟩ := (range_red _).symm.subset t
    refine ⟨p, ?_⟩
    change ptMap ((Q.Z.red T).ι ≫ Q.g) p = _
    rw [ptMap_comp,d,ptMap_point,l]

variable {P L s} {U : Set X.Pt}

lemma Correct.one {P : Power F 1} (h : P.Correct L s U) :
    range (ptMap f) ⊆ range (ptMap P.g) := by
  rintro _ ⟨y,rfl⟩
  induction y using Pt.inductionField
  rename_i y
  exact h.hit _ (fun _ => y) (fun _ => rfl) (fun _ _ _ => Subsingleton.elim ..)

lemma Correct.bound (h : P.Correct L s U) {z m} (g : GapAt L s z m) (u : z ∈ U)
    (w : z ∈ range (ptMap P.g)) : n ≤ m := by
  obtain ⟨p,e⟩ := w
  induction p using Pt.inductionField
  rename_i p
  rw [ptMap_point] at e
  exact g.bound e (P.tuple p) (P.over p) (h.distinct p rfl (e.symm ▸ u))

section
variable {K : Type} [Field K] [Algebra k K] {Q : Power F (n+1)} {V : Set X.Pt}
    {x : X (CommAlgCat.of k K)}

lemma Correct.complete (h : P.Correct L s U) (q : Q.Correct L s V)
    (z) (e : P.g.app z = x)
    (u : point x ⊥ ∈ U) (m : point x ⊥ ∉ range (ptMap Q.g))
    (y) (d : f.app y = x) :
    s.evalOver y d ∈ range (P.val L s z e) := by
  by_contra i
  have j := Fin.cons_injective_iff.mpr ⟨i,h.distinct z e u⟩
  refine m (q.hit x (Fin.cons y (P.tuple z)) (Fin.cases d (fun i => (P.over z i).trans e)) ?_)
  refine Eq.mp (congrArg Injective ?_) j
  exact funext (Fin.cases rfl (fun _ => rfl))

lemma Correct.perm (h : P.Correct L s U) (q : Q.Correct L s V)
    (z w) (e : P.g.app z = x) (d : P.g.app w = x)
    (u : point x ⊥ ∈ U) (m : point x ⊥ ∉ range (ptMap Q.g)) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, P.val L s z e i = P.val L s w d (σ i) := by
  have v (i) : P.val L s z e i ∈ range (P.val L s w d) :=
    h.complete q w d u m _ ((P.over z i).trans e)
  choose a t using v
  have j : Function.Injective a := fun _ _ p => h.distinct z e u (by rw [← t, p, t])
  exact ⟨.ofBijective a ⟨j,Finite.surjective_of_injective j⟩, fun i => (t i).symm⟩

end

end Power

private lemma switch (p : ℕ → Prop) (h : p 1) {m} (g : ¬p (m+1)) :
    ∃ n, 0 < n ∧ p n ∧ ¬p (n+1) := by
  induction m with
  | zero => exact (g h).elim
  | succ m ih =>
    by_cases e : p (m+1)
    · exact ⟨_,m.succ_pos,e,g⟩
    · exact ih e

variable [ChartedAPI k] [TileAPI k]

lemma norm_line
    (b : G.TileBase) (a : G.Airy) (t : G.Tiled) (c : F.Cart)
    (u : UniversallyClosed f) (cy : Charted Y)
    {x} (p : G.PrincipalPoint x) (w : x ∈ range (ptMap f))
    (L : ELine G) {s : Sections f L} (v : (L.pull F).sheaf.Inv s)
    (nv : ∀ y, ptMap f y = x → y ∈ s.nonvanishing) :
    EPicR.cls L ∈ G.weakAt x := by
  obtain ⟨z,m,g⟩ := gap_tile L s b t c u v p nv
  choose P U stable op zU ok using Power.configs L s b a c u cy v
    (by obtain ⟨y,e⟩ := w; exact ⟨y,nv y e⟩) g
  have sur (n) (h : x ∈ range (ptMap (P n).g)) : Surjective (ptMap (P n).g) :=
    range_eq_univ.mp (p (P n).cl.isClosed_range (P n).cart.range h)
  obtain ⟨n,hn,d,o⟩ := switch (fun i => x ∈ range (ptMap (P i).g)) ((ok 1).one w)
    (m := m) (fun h => (ok _).bound g (zU _) (sur _ h z) |>.not_gt (Nat.lt_succ_self m))
  have i := p.mem_of_isOpen (stable n) (op n) ⟨z,zU n⟩
  have j := sur n d
  obtain ⟨y,rfl⟩ := d
  -- Norm as for finite branch.
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let leg (i) := Sec.along L.sheaf.val _ ((P n).leg i).comm s
  obtain ⟨M,e,r,w,h,k⟩ := product L leg Finset.univ_nonempty (P := (P n).base) (z := y)
    (fun i _ => ((P n).leg i).along_good L v
      (nv _ (by rw [← ptMap_comp, ((P n).leg i).comm])))
  apply unsmul hn
  have eq : EPicR.cls M = n • EPicR.cls L := by
    change RealCoeff.of M.cls = _
    rw [e, Finset.card_univ, Fintype.card_fin, map_nsmul]; rfl
  rw [← eq]
  refine t.weakAt_of_fiberwise b (P n).base (P n).cart (ok n).reduced (P n).cl j p M w h
    ((stable n).inter (P (n+1)).cart.range.compl)
    ((op n).inter (P (n+1)).cl.isClosed_range.isOpen_compl) ⟨i,o⟩ ?_
  intro K _ _ α β e m
  rw [e] at m
  obtain ⟨σ,d⟩ := (ok n).perm (ok (n+1)) α β e rfl m.1 m.2
  obtain ⟨fr⟩ := Line.Frame.nonempty L.val ((P n).g.app β)
  obtain ⟨l,el⟩ := k _ fr
  refine l.coeff_injective ((el α e).trans
    (Eq.trans (Fintype.prod_equiv σ _ _ ?_) (el β rfl).symm))
  intro i
  unfold leg
  rw [Sec.evalOver_along, Sec.evalOver_along]
  exact congrArg _ (d i)

lemma norm_shade
    (b : G.TileBase) (a : G.Airy) (t : G.Tiled) (c : F.Cart)
    (u : UniversallyClosed f) (cy : Charted Y)
    {x} (p : G.PrincipalPoint x) (w : x ∈ range (ptMap f))
    {r : EPicR G} (hr : RealCoeff.Rational r)
    {U} (h : EPicR.Shade (EPicR.pull F r) U)
    (d : ptMap f ⁻¹' {x} ⊆ U) : r ∈ G.weakAt x := by
  obtain ⟨n,hn,l,e⟩ := hr
  have := (EPicR.Shade.nsmul_iff hn).mpr h
  rw [← map_nsmul, e, EPicR.pull_of, EPicR.shade_of] at this
  obtain ⟨m,hm,q⟩ := this
  obtain ⟨L,g⟩ : ∃ L : ELine G, L.cls = m • l := Quotient.exists_rep _
  rw [← map_nsmul, ← g, EPic.pull_cls, EPic.cut_cls] at q
  obtain ⟨s,v,rfl⟩ := q
  apply unsmul hn
  apply unsmul hm
  rw [e, ← map_nsmul, ← g]
  exact norm_line b a t c u cy p w L v (fun _ i => d i)

end PD
end OAI.NumberTheory.Langlands.AG.GD
