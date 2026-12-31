module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Sheet
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.PorcelainSight

/-!
# Transporting through a finite room
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open Filter LatticeModifications
open scoped Ac

open PIT Coat

section
variable {A C D : Ac.{0}}

structure Lens (β : AF A D) (P : FullSub D) where
  mem (X) : P.mem (β X)

namespace Lens

variable {β : AF A D} {P : FullSub D} (u : Lens β P)

abbrev lift := P.lift β u.mem

variable {X X' : A} {Y Y' : D} {Z Z' : P.cat}

abbrev aim (s : IsoA (β X) Y) (q : IsoA Y (P.incl Z)) :
    IsoA (u.lift X) Z :=
  P.liftIso (s.trans q)

variable {s : IsoA (β X) Y} {q : IsoA Y (P.incl Z)}
variable {s' : IsoA (β X') Y'} {q' : IsoA Y' (P.incl Z')}
variable {f : Mor X X'} {g : Mor Y Y'} {h : Mor Z Z'}

lemma center
    (a : β.map f ≫ₐ s'.hom = s.hom ≫ₐ g)
    (b : g ≫ₐ q'.hom = q.hom ≫ₐ P.incl.map h) :
    u.lift.map f ≫ₐ (u.aim s' q').hom = (u.aim s q).hom ≫ₐ h := by
  change β.map f ≫ₐ s'.hom ≫ₐ q'.hom = (s.hom ≫ₐ q.hom) ≫ₐ P.incl.map h
  rw [← Mor.seq_assoc,a,Mor.seq_assoc,b,Mor.seq_assoc]

lemma side {p : Mor Z Z}
    (a : β.map f ≫ₐ s'.hom = s.hom ≫ₐ g)
    (b : P.incl.map p ≫ₐ q.inv ≫ₐ g ≫ₐ q'.hom = P.incl.map h) :
    p ≫ₐ (u.aim s q).inv ≫ₐ u.lift.map f ≫ₐ (u.aim s' q').hom = h := by
  change P.incl.map p ≫ₐ (q.inv ≫ₐ s.inv) ≫ₐ β.map f ≫ₐ s'.hom ≫ₐ q'.hom = P.incl.map h
  rw [← Mor.seq_assoc (β.map _),a]
  simpa using b

lemma detect (p : Mor Z Z) (h : (P.incl.map p).IsIso) : p.IsIso := h

end Lens

variable [Abel A] [Abel D] [Measured A] [EMeasured D]

structure Haze (β : AF A D) : Prop where
  exact : β.Exact
  pay (X) : elen D (β X) = ENNReal.ofReal (len A X)

namespace Haze
variable {β : AF A D} (h : Haze β)

abbrev lens : Lens β (foyer D) :=
  ⟨fun X => (h.pay X).trans_ne ENNReal.ofReal_ne_top⟩

lemma scales : h.lens.lift.Scales 1 where
  exact := AF.Exact.of_seq h.exact (foyer D).incl_faithful
  nonneg := zero_le_one
  len_mul X := by
    change (elen D (β X)).toReal = _
    rw [h.pay,one_mul,ENNReal.toReal_ofReal ((len A).nonneg X)]

end Haze

end

lemma af_step {C D : Ac} (α : AF C D) {X Y X' Y' : C} {s : IsoA X X'}
    {t : IsoA Y Y'} {f : Mor X Y} {g : Mor X' Y'}
    (h : f ≫ₐ t.hom = s.hom ≫ₐ g) :
    α.map f ≫ₐ (α.iso t).hom = (α.iso s).hom ≫ₐ α.map g := by
  change α.map f ≫ₐ α.map _ = α.map _ ≫ₐ _
  rw [← α.map_seq,← α.map_seq,h]

open PIT Supply Place Display Alps Coat

namespace Atlas
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {B : Backdrop} [QLinear B.N]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {x : Atlas F B U V} {k : x.Voyages} {n : x.Fleet} {T : I → Tray}
variable {c : Cabin}

abbrev till (x : Atlas F B U V) (f : Face) := x.old.recs.station U f

abbrev reader (x : Atlas F B U V) : Reader x.ferryO Idle := x.eyesO.reader U

abbrev clear (x : Atlas F B U V) := x.eyesO.ClearGlass

abbrev glow (f : Face) (m : Marked n c) := x.eyesO.Bounded (x.till f) m.left.box

namespace Cache.Receipt

variable {z : Cache k n T} {f : Face} {w : x.ways c} {m m' : Marked n c}
variable (r : z.Receipt w) (s : clear x)

abbrev backing := s.path.inlay U

abbrev bank : AF x.reader.heart.C (x.R w) := (backing s).seq r.α

lemma haze : Haze (r.bank s) where
  exact := (s.path.inlay_exact U).seq r.exact
  pay X := (r.isometry _).trans (s.path.elen_inlay U X)

abbrev money := (r.haze s).lens.lift

abbrev receipt (a : glow f m) : IsoA (r.bank s (x.reader.obj m.left))
    (r.α (x.roomO m.left.box)) :=
  r.α.iso (s.sightIso _ m.left a).symm

abbrev cod (a : glow f m) (b : z.Open f m) :
    IsoA (r.money s (x.reader.obj m.left)) ((z.guest f w).obj m.right) :=
  (r.haze s).lens.aim (r.receipt s a) (r.dollar b)

abbrev arrow (o : m.old m') :=
  (r.money s).map (x.reader.map m.left m'.left o)

variable (a : glow f m) (b : z.Open f m) (a' : glow f m') (b' : z.Open f m')
variable (o : m.old m')

lemma receipt_step :
    (r.bank s).map (x.reader.map m.left m'.left o) ≫ₐ (r.receipt s a').hom =
      (r.receipt s a).hom ≫ₐ r.α.map (mapO o) :=
  af_step r.α
    (s := (s.sightIso (x.till f) m.left a).symm)
    (t := (s.sightIso (x.till f) m'.left a').symm)
    (f := (backing s).map (x.reader.map m.left m'.left o)) (g := mapO o)
    (s.path.elbow_inv U _ _ (s.ok _ a) (s.ok _ a') (x.eyesO.map o))

variable {d : m.stamp m'} {p : m.stamp m}

lemma beat [Horizon] (h : r.Pays)
    (l : z.license f d) (e : m.p.Matches m'.p z o d) :
    r.arrow s o ≫ₐ (r.cod s a' b').hom =
      (r.cod s a b).hom ≫ₐ z.ink f w d :=
  (r.haze s).lens.center
    (q := r.dollar b) (q' := r.dollar b') (h := z.ink f w d)
    (r.receipt_step s a a' o)
    (coins b b' o l (h.nav _ _ o d e))

lemma rhyme
    (pl : z.license f p) (l : z.license f d) (e : r.Prize o p d) :
    (z.ink f w p).IsIso ∧
      z.ink f w p ≫ₐ (r.cod s a b).inv ≫ₐ r.arrow s o ≫ₐ (r.cod s a' b').hom =
        z.ink f w d :=
  have h := peg_money b b' o pl l e
  ⟨Lens.detect (P := foyer (x.R w)) (z.ink f w p) h.1, (r.haze s).lens.side
    (q := r.dollar b) (q' := r.dollar b') (h := z.ink f w d) (p := z.ink f w p)
    (r.receipt_step s a a' o) h.2⟩

end Cache.Receipt
end Atlas

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
