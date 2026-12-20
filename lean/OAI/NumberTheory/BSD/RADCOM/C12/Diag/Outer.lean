module

public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Pack
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.NeutralTensor

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Diag
open Sheet Coh Filter

variable [UPTheory] {ι : Type*} [Small.{1} ι] {U : Ultrafilter ι}
  {W V D : Coh} [W.Here] [V.Here] [D.Here]
  {F : W.Strong V} {L : Joint U V D}

structure OuterData (F : W.Strong V) (L : Joint U V D) where
  g : (UP U (fun _ => W.N)).Map D.G
  [total : g.Total]
  [pp : g.PP]
  [sym : g.Sym]
  [length : g.LengthPreserving]
  [reflects : g.Reflects]

  link : Pack F L → g.Link
  tgt_link (P) : (link P).tgt = P.base
  src_link (P) (X : ι → W.N.Ob) :
    (P.n =ᶠ[U] fun i => (X i).widen) ↔ UP.Fits U X ∧ UP.ob U X = (link P).src
  iso_link (P) : (link P).iso = P.g.iso
  cut_link (P : Pack F L) {X : ι → W.N.Ob} {x : ι → W.N.Cut} :
    (P.n =ᶠ[U] fun i => (X i).widen) → (∀ᶠ i in U, x i ≤ (X i).full) →
    P.g.Cut (fun i => F.g.cut (W.νη.cut (x i))) ((link P).cut (UP.cut U x))
  arr_link (P Q : Pack F L) {X Y : ι → W.N.Ob} {f : ι → W.N.Arr} :
    (P.n =ᶠ[U] fun i => (X i).widen) → (Q.n =ᶠ[U] fun i => (Y i).widen) →
    (∀ᶠ i in U, f i :ₒ X i ⟶ Y i) →
    P.g.Arr Q.g (fun i => F.g.arr (W.νη.arr (f i))) ((link P).arr (link Q) (UP.arr U f))
  link_inj {P Q} : link P = link Q ↔ P.n =ᶠ[U] Q.n ∧ P.g.toLink = Q.g.toLink
  link_zero : link 0 = 0
  link_one : link 1 = 1
  link_plus (P Q) : link (P + Q) = link P ⊞ link Q
  link_mul (P Q) : link (P * Q) = link P * link Q
  surj (l : g.Link) {X : ι → W.N.Ob} : UP.Fits U X → UP.ob U X = l.src →
    ∃ P, link P = l ∧ P.NL ∧ P.n = (fun i => (X i).widen) ∧
      P.src = fun i => F.c.ob (X i).widen

attribute [instance] OuterData.total OuterData.pp OuterData.sym OuterData.length OuterData.reflects

structure Outer (F : W.Strong V) (L : Joint U V D) extends OuterData F L where
  lift_price {P : Pack F L} {y t} : P.Price y t →
    ∃ x, x ≤ (link P).src.full ∧ (link P).cut x = y
  lift_graph {P Q : Pack F L} {f} : P.Graph Q f →
    ∃ e, (e :ₒ (link P).src ⟶ (link Q).src) ∧ (link P).arr (link Q) e = f
  wit_iff {P : Pack F L} : P.NL → ∀ {y},
    (P.Wit y ↔ ∃ x, x ≤ (link P).src.full ∧ (link P).cut x = y)
  graph_iff {P Q : Pack F L} : P.NL → Q.NL → ∀ {f},
    (P.Graph Q f ↔ ∃ e, (e :ₒ (link P).src ⟶ (link Q).src) ∧ (link P).arr (link Q) e = f)

  realize : g.Link → Pack F L
  nl_realize (l) : (realize l).NL
  link_realize (l) : link (realize l) = l
  same {P Q : Pack F L} : P.NL → Q.NL → link P = link Q → P.Same Q

  obj : g.Link → D.C.Ob
  neutral_obj (l) : D.Neutral (obj l)
  eta_obj (l) : D.η.ob (obj l) = l.tgt
  obj_link {P : Pack F L} : P.NL → obj (link P) = P.tgt
  obj_zero : obj 0 = 0
  obj_one : obj 1 = 1
  obj_plus (l m) : obj (l ⊞ m) = obj l ⊞ obj m
  obj_mul (l m) : obj (l * m) = obj l * obj m

class OuterTheorem : Prop where
  exists_outer [UPTheory] {ι : Type*} [Small.{1} ι] {U : Ultrafilter ι} [FreeUl U]
    {W V D : Coh} [W.Here] [V.Here] [D.Here]
    (F : W.Strong V) (L : Joint U V D) : Nonempty (Outer F L)

namespace Outer

variable (o : Outer F L)

lemma tgt_realize (l) : (o.realize l).tgt = o.obj l := by
  rw [← o.obj_link (o.nl_realize l), o.link_realize]

lemma base_realize (l) : (o.realize l).base = l.tgt := by
  rw [← o.tgt_link, o.link_realize]

lemma wit_realize (l : o.g.Link) {x} (hx : x ≤ l.src.full) :
    (o.realize l).Wit (l.cut x) := by
  rw [o.wit_iff (o.nl_realize l), o.link_realize]
  exact ⟨_,hx,rfl⟩

lemma graph_realize (l m : o.g.Link) {f} (hf : f :ₒ l.src ⟶ m.src) :
    (o.realize l).Graph (o.realize m) (l.arr m f) := by
  rw [o.graph_iff (o.nl_realize l) (o.nl_realize m), o.link_realize, o.link_realize]
  exact ⟨_,hf,rfl⟩

lemma integral_obj (l m : o.g.Link) {f} (hf : f :ₒ l.src ⟶ m.src) :
    D.Integral (o.obj l) (o.obj m) (l.arr m f) := by
  rw [← o.tgt_realize, ← o.tgt_realize]
  exact (o.graph_realize l m hf).integral

end Outer
end OAI.NumberTheory.BSD.RADCOM.Diag
