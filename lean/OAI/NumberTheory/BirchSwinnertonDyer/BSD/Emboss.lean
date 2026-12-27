module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Paint.Points
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.To
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RailCoherence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WeftCoherence

/-!
# Embossed vectors

In a section representative (at arbitrary twist) of a painted tray,
vectors embossed by integral points span, provided representability.
Exterior comparisons send products of such vectors to vectors embossed
by the product of integral points.

This reduces coherence laws on representatives to identities on
integral points: for example to check the associator, test on triple
pure vectors, and use the integral point associativity.
-/

set_option maxHeartbeats 30000

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD

open _root_.CategoryTheory CategoryTheory SharedCat P4 P2

namespace P2
variable {I J K : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
variable [Finite K] [LinearOrder K]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {V : Type*} [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
universe h
variable {P Q R : Type*} [Category.{h} P] [Category.{h} Q] [Category.{h} R]
    [Preadditive P] [Preadditive Q] [Preadditive R]
variable {X : Sh I T (Obj P)} {Y : Sh J U (Obj Q)} {Z : Sh K V (Obj R)}
variable {x : P} {y : Q} {z : R}
variable {t : T} {u : U} {v : V}
variable (r : RepAt X t x) (s : RepAt Y u y) (q : RepAt Z v z)


namespace Stack
section

variable {μ : BiAdd P Q R} {τ : TMap₂ T U V}
variable {t' : T} {u' : U} {v' : V}
variable {X' : Sh I T (Obj P)} {Y' : Sh J U (Obj Q)} {Z' : Sh K V (Obj R)}
variable {x' : P} {y' : Q} {z' : R}
variable {S : Stack μ.day τ X Y Z} {S' : Stack μ.day τ X' Y' Z'}
variable (r' : RepAt X' t' x') (s' : RepAt Y' u' y') (q' : RepAt Z' v' z')
variable (e : τ t u = v) (e' : τ t' u' = v')
variable {a : x ⟶ x'} {b : y ⟶ y'} {c : z ⟶ z'}

lemma compares
    {f : (Γ X).obj t ⟶ (Γ X').obj t'}
    {g : (Γ Y).obj u ⟶ (Γ Y').obj u'}
    {h : (Γ Z).obj v ⟶ (Γ Z').obj v'}
    (ha : r.Rel r' f a) (hb : s.Rel s' g b) (hc : q.Rel q' h c)
    (hfg : μ.day.map f g ≫ (S'.appTo e').hom = (S.appTo e).hom ≫ h) :
    μ.map a b ≫ (S'.repIsoTo e' r' s' q').hom = (S.repIsoTo e r s q).hom ≫ c := by
  have key := (ha.day μ hb).comp (S'.rel_repIsoTo e' r' s' q')
  rw [hfg] at key
  exact key.unique ((S.rel_repIsoTo e r s q).comp hc)

lemma Rel.compares
    {dt : T} {du : U} {dv : V}
    {f : Sat X X' dt} {g : Sat Y Y' du} {h : Sat Z Z' dv}
    (rel : S.Rel S' f g h)
    {lt : t + dt ≤ t'} {lu : u + du ≤ u'} {lv : v + dv ≤ v'}
    (ha : r.Rel r' (f.Γ.app _ _ lt) a)
    (hb : s.Rel s' (g.Γ.app _ _ lu) b)
    (hc : q.Rel q' (h.Γ.app _ _ lv) c) :
    μ.map a b ≫ (S'.repIsoTo e' r' s' q').hom = (S.repIsoTo e r s q).hom ≫ c := by
  refine Stack.compares _ _ _ _ _ _ _ _ ha hb hc ?_
  cases e; cases e'
  simpa using rel.comm t t' u u' lt lu

end
end Stack

variable [HasVectors P] [HasVectors Q] [HasVectors R]

namespace RepBy

/-- Turn a representative's vector into a graded point. -/
def asPt (a : Vec x) : Pt X := ⟨t,r.backVec a⟩

omit [LinearOrder I] [AddCommGroup T] [IsOrderedAddMonoid T] in
lemma asPt_injective : Function.Injective r.asPt := by
  intro a b h
  replace h : r.backVec a = r.backVec b := eq_of_heq (Pt.mk.inj h).2
  exact (r.rel_backVec a).unique (h.symm ▸ r.rel_backVec b)

lemma asPt_repIsoTxn {F : P ⥤ Q} [F.Additive] [Vec.Push F] {τ : TMap T U}
    (S : Txn (Obj.change F) τ X Y) (e : τ t = u) (a : Vec x) :
    s.asPt ((Vec.push F a).ap (S.repIsoTo e r s).hom) = S.pt (r.asPt a) := by
  cases e
  refine congrArg (Pt.mk _) ?_
  have h := (((r.rel_backVec a).push F).ap (S.rel_repIsoTo rfl r s)).backVec
  rw [Txn.appTo_rfl] at h
  exact h

lemma asPt_repIsoStack {μ : BiAdd P Q R} [Vec.Prod μ] {τ : TMap₂ T U V}
    (S : Stack μ.day τ X Y Z) (e : τ t u = v) (a : Vec x) (b : Vec y) :
    q.asPt ((Vec.prod μ a b).ap (S.repIsoTo e r s q).hom) = S.pt (r.asPt a) (s.asPt b) := by
  cases e
  refine congrArg (Pt.mk _) ?_
  have h := (((r.rel_backVec a).prod μ (s.rel_backVec b)).ap
    (S.rel_repIsoTo rfl r s q)).backVec
  rw [Stack.appTo_rfl] at h
  exact h

end RepBy
end P2

namespace P4.WX.Paint

variable {C : Context} {W V : WX C}
variable {P Q R : Type*} [Category.{0} P] [Category.{0} Q] [Category.{0} R]
    [Preadditive P] [Preadditive Q] [Preadditive R]
    [HasVectors P] [HasVectors Q] [HasVectors R]

section
variable (p : W.Paint P) [Vec.Push p.f]
variable {X : W.Tray} {t : W.T} {x : P}
variable (r : RepAt (p.tray X) t x)

/-- Vector in painted representative corresponds to an integral point. -/
def Emboss (u : Pt X.slot) (a : Vec x) : Prop :=
  r.asPt a = (p.txn X.w X.ps).pt u

lemma Emboss.unique {u} {a b} (ha : p.Emboss r u a) (hb : p.Emboss r u b) : a = b :=
  r.asPt_injective (ha.trans hb.symm)

lemma span_emboss [VectorSpan P] [Vec.SpanPush p.f]
    (hc : (reps _).essImage ((Γ X.slot).obj t)) :
    Vec.Span {a | ∃ u, p.Emboss r u a} := by
  obtain ⟨x,⟨e⟩⟩ := hc
  let s : RepAt X.slot t x := ⟨e.symm⟩
  refine (((Vec.span_univ x).push p.f).iso ((p.txn X.w X.ps).repIsoTo rfl s r)).mono ?_
  rintro _ ⟨_, ⟨a,-,rfl⟩,rfl⟩
  exact ⟨s.asPt a,s.asPt_repIsoTxn r _ _ a⟩
end

namespace Pair
variable {L M : W.Limb} {X : L.wx.Tray} {Y : M.wx.Tray} {Z : W.Tray}
variable {p : L.wx.Paint P} {q : M.wx.Paint Q} {t : W.Paint R}
variable {μ : BiAdd P Q R}
variable [Vec.Push p.f] [Vec.Push q.f] [Vec.Push t.f] [Vec.Prod μ]

lemma emboss (h : Pair L M p q t μ) (hp : h.Pointed)
    (w : Limb.QWeft L M (.clear _) X Y Z) {d e k}
    (eq : L.joinMap M d e = k)
    {x y z} (r : RepAt (p.tray X) d x) (s : RepAt (q.tray Y) e y)
    (r' : RepAt (t.tray Z) k z) {u v a b}
    (ha : p.Emboss r u a) (hb : q.Emboss s v b) :
    t.Emboss r' (w.stack.pt u v)
      ((Vec.prod μ a b).ap ((h.stack w).repIsoTo eq r s r').hom) :=
  (r.asPt_repIsoStack ..).trans
    ((congrArg₂ (h.stack w).pt ha hb).trans (h.stack_pt w hp u v))

end Pair
end P4.WX.Paint
end BSD

/-! ## Stamps: coherence in the exact layer -/

namespace BSD.P6.Exterior

open _root_.CategoryTheory CategoryTheory SharedCat P2 P3.Vol P4 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {I : Type} {u : I → ℝ}
variable {C : Context} {s t w a b z : Finset ℝ}

structure Stamp (hs : C.Zone s) (u : I → ℝ) where
  tray : (hs.wx u).Tray
  twist : (hs.wx u).T
  ess : (reps _).essImage ((Γ tray.slot).obj twist)
  obj : C.exactCat s u
  rep : RepAt ((hs.ink u).tray tray) twist obj

structure Match (d : SplitZone s t z)
    {hs : C.Zone s} {ht : C.Zone t} {hz : C.Zone z}
    (X : Stamp hs u) (Y : Stamp ht u) (Z : Stamp hz u) where
  w : d.Stitch hz u X.tray Y.tray Z.tray
  eq : d.tm hz u X.twist Y.twist = Z.twist

variable {hs : C.Zone s} {ht : C.Zone t} {hz : C.Zone z}
variable {X : Stamp hs u} {Y : Stamp ht u} {Z : Stamp hz u}

namespace Stamp

abbrev Emboss (X : Stamp hs u) := (hs.ink u).Emboss X.rep

lemma span (X : Stamp hs u) : Vec.Span {a | ∃ p, X.Emboss p a} :=
  (hs.ink u).span_emboss X.rep X.ess

end Stamp

namespace Match
section
variable {d : SplitZone s t z} (m : Match d X Y Z)

def iso : (hz.exactTensor d u).obj X.obj Y.obj ≅ Z.obj :=
  ((hz.inkPair d u).stack m.w).repIsoTo m.eq X.rep Y.rep Z.rep

lemma emboss {p q a b} (ha : X.Emboss p a) (hb : Y.Emboss q b) :
    Z.Emboss (m.w.stack.pt p q) ((Vec.prod _ a b).ap m.iso.hom) :=
  (hz.inkPair d u).emboss (hz.inkPair_pointed ..) m.w m.eq X.rep Y.rep Z.rep ha hb

def symm : Match d.symm Y X Z where
  w := m.w.swap
  eq := by rw [← d.tm_flip]; exact m.eq

lemma iso_symm :
    ((hz.exactKron d u).braid (hz.exactKron d.symm u) X.obj Y.obj).hom ≫ m.symm.iso.hom =
      m.iso.hom := by
  apply (X.span.prod Y.span (hz.exactTensor d u)).ext
    (Vec.span_univ _)
  rintro _ ⟨a,⟨p,ha⟩,b,⟨q,hb⟩,rfl⟩
  have v : (Vec.prod (hz.exactTensor d u) a b).ap
      ((hz.exactKron d u).braid (hz.exactKron d.symm u) _ _).hom =
      Vec.prod (hz.exactTensor d.symm u) b a :=
    Kronecker.vec_braid ..
  rw [Vec.ap_comp,v]
  apply (m.symm.emboss hb ha).unique
  change Z.Emboss (m.w.swap.stack.pt q p) _
  rw [m.w.pt_swap p q]
  exact m.emboss ha hb
end

section
variable {ha : C.Zone a} {hb : C.Zone b} {hw : C.Zone w}
  {A : Stamp ha u} {B : Stamp hb u} {U : Stamp hw u}
  {d : SplitZone s t a} {e : SplitZone t w b}
  {f : SplitZone a w z} {g : SplitZone s b z}
variable (D : Match d X Y A) (E : Match e Y U B) (F : Match f A U Z) (G : Match g X B Z)

lemma iso_assoc
    (pair : ∀ i j l n, F.w.pair i (D.w.pair i (j,l),n) = G.w.pair i (j,E.w.pair i (l,n))) :
    (hz.exactTensor f u).map D.iso.hom (𝟙 _) ≫ F.iso.hom =
      ((hz.exactAssoc d e f g u).app X.obj Y.obj U.obj).hom ≫
      (hz.exactTensor g u).map (𝟙 _) E.iso.hom ≫ G.iso.hom := by
  apply ((X.span.prod Y.span (ha.exactTensor d u)).prod
    U.span (hz.exactTensor f u)).ext (Vec.span_univ _)
  rintro _ ⟨_,⟨x,⟨p,hx⟩,y,⟨q,hy⟩,rfl⟩,k,⟨r,hk⟩,rfl⟩
  rw [Vec.ap_comp,Vec.ap_comp,Vec.ap_comp]
  rw [(hz.exactAssoc_pointed d e f g u).prod,Vec.prod_ap, Vec.prod_ap, Vec.ap_id, Vec.ap_id]
  have h : F.w.stack.pt (D.w.stack.pt p q) r = G.w.stack.pt p (E.w.stack.pt q r) :=
    WX.Limb.QWeft.pt_assoc
      ((f.limbL hz u).nestUnder (d.limbL ha u)) ((f.limbL hz u).nestUnder (d.limbR ha u))
      ((g.limbR hz u).nestUnder (e.limbL hb u)) ((g.limbR hz u).nestUnder (e.limbR hb u))
      D.w F.w E.w G.w pair p q r
  apply (F.emboss (D.emboss hx hy) hk).unique
  rw [h]
  exact G.emboss hx (E.emboss hy hk)

end
end Match
end BSD.P6.Exterior

end OAI.NumberTheory.BirchSwinnertonDyer
