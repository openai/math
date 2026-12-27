module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.MatrixRebase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Stitch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Reps

/-!
# Vectors across overlaps

Stitching related to external products and change of coefficients.
Use a relation (like `Read`) between points of the matrix sheaf and
global atoms of the stitched system. Extend it outside wide degrees
by matching degrees. On null seams this still determines the point.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2
open SharedCat Log

/-! ## Vectors of representations -/

section Icon
universe h
variable {I J K : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
  [Finite K] [LinearOrder K]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {V : Type*} [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
variable {A B C : Type*} [Category.{h} A] [Category.{h} B] [Category.{h} C]
  [Preadditive A] [Preadditive B] [Preadditive C]
  [HasVectors A] [HasVectors B] [HasVectors C]
variable {X : Sh I T (Obj A)} {Y : Sh J U (Obj B)} {Z : Sh K V (Obj C)}
variable {d : T} {d' : U} {d'' : V} {P : A} {Q : B} {R : C}
variable (e : (Γ X).obj d ≅ (reps _).obj P)

@[instance_reducible] def Pt.icon (v : Vec P) : Pt X :=
  ⟨d, (v.push (reps A)).ap e.inv⟩

namespace Pt

omit [LinearOrder I] [AddCommGroup T] [IsOrderedAddMonoid T]

@[simp] theorem deg_icon (v : Vec P) : (icon e v).deg = d := rfl

theorem icon_ap (v : Vec P) :
    (icon e v).val.ap e.hom = v.push (reps A) :=
  Vec.ap_hom_ap_inv _ _

theorem icon_hom (v : Vec P) :
    (icon e v).val.hom = (reps A).map v.hom ≫ e.inv := rfl

theorem icon_hom_comp (v : Vec P) :
    (icon e v).val.hom ≫ e.hom = (reps A).map v.hom := by simp [icon_hom]

theorem icon_injective : Function.Injective (icon e) := by
  intro v w h
  exact Vec.push_injective (reps A) (Vec.ap_injective e.inv
    (eq_of_heq (Pt.mk.inj h).2))

theorem exists_icon (x : Pt X) (h : x.deg = d) : ∃ v, x = icon e v := by
  subst d
  obtain ⟨v,z⟩ := Vec.push_surjective (reps A) (x.val.ap e.hom)
  exact ⟨v, congrArg (Pt.mk x.deg) (by rw [z, Vec.ap_inv_ap_hom])⟩

theorem icon_trans {P' : A} (f : P ≅ P') (v : Vec P') :
    icon (e ≪≫ (reps _).mapIso f) v = icon e (v.ap f.inv) :=
  congrArg (Pt.mk d) (by simp only [Iso.trans_inv, Functor.mapIso_inv, Vec.ap_comp, Vec.push_ap])


theorem icon_trans' {P' : A} (f : P ≅ P') (g : P' ⟶ P) (h : g ≫ f.hom = 𝟙 _) (v : Vec P') :
    icon (e ≪≫ (reps _).mapIso f) v = icon e (v.ap g) := by
  have hg : g = f.inv := (cancel_mono f.hom).mp (h.trans f.inv_hom_id.symm)
  rw [hg, icon_trans]

theorem icon_le {d' : T} {P' : A} (e' : (Γ X).obj d' ≅ (reps _).obj P')
    (i : d ≤ d') (f : P ⟶ P')
    (sq : (Γ X).map (homOfLE i) ≫ e'.hom = e.hom ≫ (reps _).map f)
    (v : Vec P) (w : Vec P') :
    icon e v ≤ icon e' w ↔ v.ap f = w := by
  have q : ((icon e v).val.ap ((Γ X).map (homOfLE i))).ap e'.hom =
      Vec.push (reps _) (v.ap f) := by
    rw [← Vec.ap_comp, sq, Vec.ap_comp, icon_ap, Vec.push_ap]
  constructor
  · rintro ⟨_,h⟩
    exact Vec.push_injective (reps A) (by rw [← q, h, icon_ap])
  · intro h
    exact ⟨i,Vec.ap_injective e'.hom (by rw [q, h, icon_ap])⟩

private theorem span_icon [VectorSpan A] [VectorSpanned A] :
    Vec.Span (X := (Γ X).obj d) (Set.range fun v => ((icon e v).val : Vec ((Γ X).obj d))) := by
  refine (((Vec.span_univ P).push (reps A)).iso e.symm).mono ?_
  rintro _ ⟨_,⟨v,-,rfl⟩,rfl⟩
  exact ⟨v,rfl⟩

end Pt

variable [VectorSpan A] [VectorSpan B] [VectorSpan C]
variable [VectorSpanned A] [VectorSpanned B] [VectorSpanned C]
variable {F : A ⥤ B} [F.Additive] [Vec.Push F] [Vec.SpanPush F] {τ : TMap T U}


theorem Txn.icon_sq (t : Txn (Obj.change F) τ X Y)
    (e' : (Γ Y).obj (τ d) ≅ (reps _).obj Q)
    (k : F.obj P ⟶ Q)
    (sq : ∀ v, t.pt (Pt.icon e v) = Pt.icon e' ((v.push F).ap k)) :
    (t.app d).hom ≫ e'.hom = (Obj.change F).map e.hom ≫ (reps _).map k := by
  apply ((Pt.span_icon e).push (Obj.change F)).ext (((Vec.span_univ Q).push (reps _)).spanned)
  rintro _ ⟨_,⟨v,rfl⟩,rfl⟩
  rw [Vec.ap_comp, Vec.ap_comp, Vec.push_ap, Pt.icon_ap, Obj.vec_change_reps]
  refine Eq.trans ?_ (Vec.push_ap (reps _) (v.push F) k).symm
  exact ((congrArg (Vec.ap e'.hom) (eq_of_heq (Pt.mk.inj (sq v)).2))).trans (Pt.icon_ap ..)

theorem Txn.icon_sq_id (t : Txn (Obj.change F) τ X Y)
    (e' : (Γ Y).obj (τ d) ≅ (reps _).obj (F.obj P))
    (sq : ∀ v, t.pt (Pt.icon e v) = Pt.icon e' (v.push F)) :
    (t.app d).hom ≫ e'.hom = (Obj.change F).map e.hom := by
  have h := t.icon_sq e e' (𝟙 _) (by simpa only [Vec.ap_id] using sq)
  rw [h, (reps _).map_id]; exact Category.comp_id _


theorem Txn.icon_sq_eq (t : Txn (Obj.change F) τ X Y) (i : τ d = d')
    (e' : (Γ Y).obj d' ≅ (reps _).obj Q)
    (k : F.obj P ⟶ Q)
    (sq : ∀ v, t.pt (Pt.icon e v) = Pt.icon e' ((v.push F).ap k)) :
    (t.app d).hom ≫ (Γ Y).map i.le.hom ≫ e'.hom =
      (Obj.change F).map e.hom ≫ (reps _).map k := by
  subst d'
  rw [homOfLE_refl, (Γ Y).map_id, Category.id_comp]
  exact t.icon_sq e e' k sq

variable {μ : BiAdd A B C} [Vec.Prod μ] [Vec.SpanProd μ] {σ : TMap₂ T U V}

theorem Stack.icon_sq_eq (t : Stack μ.day σ X Y Z) (i : σ d d' = d'')
    (e' : (Γ Y).obj d' ≅ (reps _).obj Q)
    (g : (Γ Z).obj d'' ≅ (reps _).obj R)
    (k : μ.obj P Q ⟶ R)
    (sq : ∀ v w, t.pt (Pt.icon e v) (Pt.icon e' w) =
      Pt.icon g ((Vec.prod μ v w).ap k)) :
    (t.app d d').hom ≫ (Γ Z).map i.le.hom ≫ g.hom =
      μ.day.map e.hom e'.hom ≫ (reps _).map k := by
  subst d''
  rw [homOfLE_refl, (Γ Z).map_id, Category.id_comp]
  apply ((Pt.span_icon e).prod (Pt.span_icon e') μ.day).ext
    (((Vec.span_univ R).push (reps _)).spanned)
  rintro _ ⟨_,⟨v,rfl⟩,_,⟨w,rfl⟩,rfl⟩
  rw [Vec.ap_comp, Vec.ap_comp, Vec.prod_ap, Pt.icon_ap, Pt.icon_ap, Obj.vec_day_reps]
  refine Eq.trans ?_ (Vec.push_ap (reps _) (Vec.prod μ v w) k).symm
  exact (congrArg (Vec.ap g.hom) (eq_of_heq (Pt.mk.inj (sq v w)).2)).trans (Pt.icon_ap ..)

end Icon


namespace Scalar.Eqv
open ScalarCore

universe coeff
variable {A I J : Type} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
variable {P S : Type*} {R R' : Type coeff} [Ring R] [Ring R']
  [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
  [Apart S] [Nulls S] [Mass P ℝ] [Mass S ℝ]
  [Controls P] [Controls S] [ControlsMass P] [ControlsMass S] [ControlsFlip S]
  [AtlasOf P]
variable {r : P} {hr : 0 ≤ mass r} {L : Plot R} {M : Support A R}
variable {L' : Plot R'} {M' : Support A R'}
variable {W : Scalar (WideLayout A S hr) L M} [W.Framed]
variable {W' : Scalar (WideLayout A S hr) L' M'} [W'.Framed]
variable {G H : Layout A P S r} {V : Scalar G L M} {V' : Scalar G L' M'}
variable {f : H ≤ WideLayout A S hr} {g : H ≤ G}
variable (e : (W.restrict f).Eqv (V.restrict g))
variable (e' : (W'.restrict f).Eqv (V'.restrict g))
variable {K : Type} [Finite K] [LinearOrder K]

section Point
variable [SeamSite S] (B : AxBlock A I)

/-- A point read on the stitched system. Always carries the degree.
If widths are nonnegative, gives an actual reading on a common wide
degree. Otherwise the point is determined by degree alone. -/
structure Thread (x : Pt (W.mat B)) (a : V.Atom) : Prop where
  deg : x.deg.inflate r B.k = a.deg
  over : a.Over B.s
  high : (∀ i, 0 ≤ x.deg.width i) →
    ∃ a₀, a₀.Over B.s ∧ V.unpack g a₀ = a ∧ W.Read B x (W.unpack f (e.symm.walk a₀))

variable {B} {C : AxBlock A J} {T : AxBlock A K}
variable {x : Pt (W.mat B)} {a : V.Atom}


omit [LinearOrder I] in
private theorem narrow {y : Pt (W.mat B)}
    (d : x.deg = y.deg) (h : ¬ ∀ i, 0 ≤ y.deg.width i) : x = y := by
  push Not at h
  obtain ⟨i,hi⟩ := h
  rcases x with ⟨D,v⟩
  rcases y with ⟨_,w⟩
  cases d
  exact congrArg (Pt.mk D) (Vec.ext ((W.isZero_Γ B i hi.le).eq_of_tgt _ _))

variable {e e'}

theorem Thread.eq (p : e.Thread B x a) {y c} (q : e.Thread B y c)
    (h : a = c) : x = y := by
  subst c
  have d := Twist.inflate_injective r B.k (p.deg.trans q.deg.symm)
  by_cases hw : ∀ i, 0 ≤ y.deg.width i
  · obtain ⟨a₀,-,rfl,rp⟩ := p.high (by rwa [d])
    obtain ⟨c,-,h,rq⟩ := q.high hw
    cases V.unpack_injective g h
    exact rp.unique rq
  · exact narrow d hw


theorem Thread.unique (p : e.Thread B x a) {y} (q : e.Thread B y a) : x = y :=
  p.eq q rfl

theorem Thread.rebase (p : e.Thread B x a) {y c} (q : e'.Thread B y c)
    (l : Rebase W W')
    (he : ScalarCore.Eqv.Sent l.F.f e.symm.toEqv e'.symm.toEqv)
    (h : Atom.Sent l.F.f a c) :
    (l.txn B).pt x = y := by
  have d := Twist.inflate_injective r B.k (p.deg.trans (h.deg.trans q.deg.symm))
  by_cases hw : ∀ i, 0 ≤ y.deg.width i
  · obtain ⟨a₀,-,rfl,rp⟩ := p.high (by rwa [d])
    obtain ⟨c₀,-,rfl,rq⟩ := q.high hw
    refine ((l.read rp).eq_iff rq).mpr ((l.atom_sent _).unique ?_)
    exact (Atom.Sent.unpack_iff f).mpr (he.walk ((Atom.Sent.unpack_iff g).mp h))
  · exact narrow d hw

theorem Thread.grow (p : e.Thread B x a) {u} (h : B.Sub u C) :
    e.Thread C ((W.grow u h).pt x) a where
  deg := (h.inflate r _).trans p.deg
  over := p.over.mono h.subset
  high hw := by
    have wx i : 0 ≤ x.deg.width i :=
      (hw (u i)).trans_eq (Twist.width_inflate r u x.deg i)
    obtain ⟨a₀,ha,rfl,rp⟩ := p.high wx
    exact ⟨a₀,ha.mono h.subset,rfl,rp.grow u h⟩


theorem Thread.stack (p : e.Thread B x a) {y c} (q : e.Thread C y c)
    {u v} (h : B.Sub u T) (k : C.Sub v T) (hd : Disjoint B.s C.s) :
    e.Thread T ((W.stack u v h k hd).pt x y) (V.mulAtom a c) where
  deg := by
    refine (h.inflate_joinMap k r x.deg y.deg).trans ?_
    rw [p.deg, q.deg, mulAtom, _root_.dite_eq_left (hd.mono p.over.live q.over.live)]
    rfl
  over := V.mulAtom_over (h.fork k hd) p.over q.over
  high hw := by
    change ∀ i, 0 ≤ (Twist.joinMap r u v x.deg y.deg).width i at hw
    rw [Twist.joinMap_apply] at hw
    have d := h.disjoint k hd
    have wx i : 0 ≤ x.deg.width i := by
      apply (hw (u i)).trans_eq
      rw [Twist.boxplus_width_of_notMem_right, Twist.width_inflate]
      exact fun g => Set.disjoint_left.mp d ⟨i,rfl⟩ (Twist.live_inflate_subset _ _ _ g)
    have wy i : 0 ≤ y.deg.width i := by
      apply (hw (v i)).trans_eq
      rw [Twist.boxplus_width_of_notMem_left, Twist.width_inflate]
      exact fun g => Set.disjoint_right.mp d ⟨i,rfl⟩ (Twist.live_inflate_subset _ _ _ g)
    obtain ⟨a₀,ha,rfl,rp⟩ := p.high wx
    obtain ⟨c₀,hc,rfl,rq⟩ := q.high wy
    refine ⟨_, (V.restrict g).mulAtom_over (h.fork k hd) ha hc, V.unpack_mul .., ?_⟩
    rw [e.symm.walk_mul ha hc hd, unpack_mul]
    exact rp.stack rq u v h k hd


variable (e B) in
theorem thread_unit : e.Thread B (W.unitPt B) V.unitAtom where
  deg := Twist.inflate_base ..
  over := V.unitAtom_over _
  high _ := by
    refine ⟨_, (V.restrict g).unitAtom_over B.s, V.unpack_unit g, ?_⟩
    rw [e.symm.walk_unit, unpack_unit]
    exact W.read_unitPt B

variable (e)

theorem thread {D} (d : B.Stitch G H D) (v : Vec (V.here d.onTw)) :
    e.Thread B (Pt.icon (e.stitch d) v) (V.localAtom d.onTw v) where
  deg := rfl
  over := .localAtom _ _
  high hw := by
    have p := d.null.wide_iff.mpr hw
    have d₀ := d.onHigh D rfl p
    refine ⟨(V.restrict g).localAtom d₀ v, .localAtom _ _, rfl, ?_⟩
    let w := v.ap (e.symm.hereApp d₀)
    refine W.read_of B p w ?_ rfl
    rw [e.stitch_high d p]
    let k := asIso (e.hereApp d₀)
    have z := Pt.icon_trans' (W.wideIso B p) k (e.symm.hereApp d₀) (e.hereApp_symm_self d₀) v
    exact z


theorem high {x a₀}
    (ha : a₀.Over B.s) (p : W.Read B x (W.unpack f (e.symm.walk a₀))) :
    e.Thread B x (V.unpack g a₀) where
  deg := by
    have h {y b} (q : W.Read B y b) : y.deg.inflate r B.k = b.deg := by cases q; rfl
    exact h p
  over := by obtain ⟨d,v⟩ := ha; exact .localAtom (d.inc g) v
  high _ := ⟨a₀,ha,rfl,p⟩

end Point

variable [ControlsAtlas P]
variable {ι : Type} (b : Budget ι) [SeamSite (Ctrl b.u S)]
variable (B : ι → AxBlock A I)

def FThread (x : Pt (W.fmat b B)) (a : ι → V.Atom) : Prop :=
  ∃ a₀ : ι → (V.restrict g).Atom, (∀ i, (a₀ i).Over (B i).s) ∧ (fun i => V.unpack g (a₀ i)) = a ∧
    W.FRead b B x (fun i => W.unpack f (e.symm.walk (a₀ i)))

variable {e e' b B} {C : ι → AxBlock A J} {T : ι → AxBlock A K}

theorem FThread.eq {x a} (p : e.FThread b B x a) {y c} (q : e.FThread b B y c)
    (h : ∀ i, a i = c i) : x = y := by
  obtain ⟨a₀,-,rfl,rp⟩ := p
  obtain ⟨c₀,-,rfl,rq⟩ := q
  have : a₀ = c₀ := funext fun i => V.unpack_injective g (h i)
  subst c₀
  exact rp.unique rq


variable {x : Pt (W.fmat b B)} {a : ι → V.Atom}

theorem FThread.unique (p : e.FThread b B x a) {y} (q : e.FThread b B y a) :
    x = y := p.eq q (fun _ => rfl)

theorem FThread.rebase (p : e.FThread b B x a) {y c} (q : e'.FThread b B y c)
    (l : Rebase W W')
    (he : ScalarCore.Eqv.Sent l.F.f e.symm.toEqv e'.symm.toEqv)
    (h : ∀ i, Atom.Sent l.F.f (a i) (c i)) :
    (l.ftxn b B).pt x = y := by
  obtain ⟨a₀,-,rfl,rp⟩ := p
  obtain ⟨c₀,-,rfl,rq⟩ := q
  refine ((l.fread rp).eq_iff rq).mpr ?_
  funext i
  exact (l.atom_sent _).unique
    ((Atom.Sent.unpack_iff f).mpr (he.walk ((Atom.Sent.unpack_iff g).mp (h i))))

theorem FThread.grow (p : e.FThread b B x a) {u} (h : ∀ i, (B i).Sub u (C i)) :
    e.FThread b C ((W.fgrow b u h).pt x) a :=
  let ⟨a₀,ha,q,rp⟩ := p
  ⟨a₀,fun i => (ha i).mono (h i).subset,q,rp.grow u h⟩

theorem FThread.eval [SeamSite S] (p : e.FThread b B x a) (i : ι) :
    e.Thread (B i) ((W.eval b B i).pt x) (a i) := by
  obtain ⟨a₀,ha,rfl,rp⟩ := p
  exact e.high (ha i) (rp.eval i)


theorem FThread.reidx (p : e.FThread b B x a)
    {κ : Type} {b' : Budget κ} [SeamSite (Ctrl b'.u S)]
    (j : κ → ι) (le : (b.comp j).Le b') (lin : Bound.Lin b'.u (b.u ∘ j)) :
    e.FThread b' (fun i => B (j i)) ((W.reidx B j le lin).pt x) (fun i => a (j i)) := by
  obtain ⟨a₀,ha,rfl,rp⟩ := p
  exact ⟨fun i => a₀ (j i), fun i => ha (j i), rfl, rp.reidx j le lin⟩

theorem FThread.stack (p : e.FThread b B x a) {y c} (q : e.FThread b C y c)
    {u v} (h : ∀ i, (B i).Sub u (T i)) (k : ∀ i, (C i).Sub v (T i))
    (hd : ∀ i, Disjoint (B i).s (C i).s) :
    e.FThread b T ((W.fstack b u v h k hd).pt x y) (fun i => V.mulAtom (a i) (c i)) := by
  obtain ⟨a₀,ha,rfl,rp⟩ := p
  obtain ⟨c₀,hc,rfl,rq⟩ := q
  refine ⟨fun i => (V.restrict g).mulAtom (a₀ i) (c₀ i),
    fun i => (V.restrict g).mulAtom_over ((h i).fork (k i) (hd i)) (ha i) (hc i),
    funext fun i => V.unpack_mul .., ?_⟩
  refine Eq.mpr (congrArg (W.FRead b T _) ?_) (rp.stack rq u v h k hd)
  funext i
  rw [e.symm.walk_mul (ha i) (hc i) (hd i), unpack_mul]


variable (e b B)

theorem fthread_unit : e.FThread b B (W.funitPt b B) (fun _ => V.unitAtom) := by
  refine ⟨fun _ => (V.restrict g).unitAtom,
    fun i => (V.restrict g).unitAtom_over _, rfl, ?_⟩
  dsimp only
  rw [e.symm.walk_unit, unpack_unit]
  exact W.read_funitPt b B

theorem fthread {D : Twist I (Ctrl b.u P) (Ctrl b.u S)} (hw : D.Wide)
    (d : H.Fits b (fun i => (B i).s) (fun i => (D.eval i).inflate r (B i).k))
    (v : Vec (V.obj (g.fits d))) :
    e.FThread b B (Pt.icon (e.fstitch b B hw d) v)
      (fun i => V.localAtom ((d.on i).inc g) (v.push (VP.evalOver i))) := by
  refine ⟨fun i => (V.restrict g).localAtom (d.on i) (v.push (VP.evalOver i)),
    fun i => .localAtom _ _, rfl, ?_⟩
  refine W.fread_of b B hw (v.ap (e.symm.app d)) ?_ rfl
  have hg : e.symm.app d ≫ e.app d = 𝟙 _ := by
    apply VP.Hom.ext
    intro i
    exact congrArg (fun u => u.raw) (e.hereApp_symm_self (d.on i))
  let k := asIso (e.app d)
  have z := Pt.icon_trans' (W.fwideIso b B hw) k _ hg v
  exact z

end Scalar.Eqv
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
