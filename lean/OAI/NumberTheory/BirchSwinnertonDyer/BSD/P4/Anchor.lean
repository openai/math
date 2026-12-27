module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Stencil
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Listen
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TreeWirePlay
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.SectionMap

/-!
# Extending operations from singleton layouts

A nominal Sat at paid poles (`Kit`) can always be realized as
an actual move in the singleton case, by sectional construction.
On general layouts the formula per-index (`Aye`) characterizes
uniquely, and reflects from larger layouts as soon as the Sats are
compatible. Thus we get moves satisfying the formula and independently
the Imprint by appealing to column criteria in larger layouts.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat _root_.CategoryTheory CategoryTheory

variable {C : Context}

namespace Ration

/-- From high sections with an entire ration. -/
structure Sheet {D : Type*} [Category* D] [Preadditive D]
    (r : Ration) (X Y : Wide (Place ℚ) D) where
  app {a b} : X.High a → Y.High b → r.Pay a b → (X.E a ⟶ Y.E b)
  natural {a b a' b'} (ha : X.High a) (hb : Y.High b) (aa : a ≤ a') (bb : b ≤ b')
      (h : r.Pay a b) (h' : r.Pay a' b') :
    X.inc ha aa ≫ app (ha.mono aa) (hb.mono bb) h' = app ha hb h ≫ Y.inc hb bb

namespace Sheet

variable {D : Type*} [Category* D] [Preadditive D]
variable {r : Ration} {X Y : Wide (Place ℚ) D} (f : r.Sheet X Y)
variable {g : Wide.Fee (Place ℚ)}

private def part (h : r.Admits g) : Wide.SectionMap X Y g where
  app ha hb p := f.app ha hb (h.pay p)
  natural ha hb aa bb _ _ := f.natural ha hb aa bb _ _

def hom : X ⟶ Y := (f.part r.spec).hom

private lemma eq (h : r.Admits g) : f.hom = (f.part h).hom := by
  refine Wide.Hom.ext_E _ _ fun a₀ => ?_
  obtain ⟨a,ha,le⟩ := X.exists_high_ge a₀
  obtain ⟨b,hb,le'⟩ := Y.exists_high_ge (r.fee.pay a ⊔ g.pay a)
  obtain ⟨u,v⟩ := sup_le_iff.mp le'
  exact ⟨a,b,le,ha,hb,(f.part r.spec).fits.allows u,(f.part h).fits.allows v,
    ((f.part r.spec).onE ha hb u).trans ((f.part h).onE ha hb v).symm⟩

lemma fits (h : r.Admits g) : f.hom.Fits g := by
  rw [f.eq h]
  exact (f.part h).fits

lemma allows {a b} (p : r.Pay a b) : f.hom.Allows a b :=
  let ⟨_,h,w⟩ := p.exists_fee
  (f.fits h).allows w

lemma onE {a b} (ha : X.High a) (hb : Y.High b) (p : r.Pay a b) :
    f.hom.onE ha hb (f.allows p) = f.app ha hb p :=
  let ⟨_,h,w⟩ := p.exists_fee
  (Wide.Hom.congr_onE (f.eq h) ..).trans ((f.part h).onE ha hb w)

end Sheet
end Ration

namespace WX.WireBox.Records

attribute [local irreducible] Γ Γmap
attribute [local instance_reducible] Matrix.map Matrix.of Equiv.refl

variable {W V : WX C}
variable {x y z : W.WireBox}
variable {X Y Z : W.α → TreeWire C}
variable (hx : x.Records X) (hy : y.Records Y)
variable {a b a' b' : W.Cap}

@[expose] def sendE (i : W.α)
    (ha : (X i).High (a i)) (hb : (Y i).High (b i))
    (f : x.coreE a ⟶ y.coreE b) :
    (X i).wide.E (a i) ⟶ (Y i).wide.E (b i) :=
  (hx.seesE a i ha).send (hy.seesE b i hb) f

lemma sendE_inc (aa : a ≤ a') (i) (ha ha') :
    hx.sendE hx i ha ha' (x.coreInc aa) = (X i).wide.inc ha (aa i) := by
  have := hx.send_inc aa i ha
  rw [refinesE_hom _ aa] at this
  exact this

lemma sendE_comp {c} (hz : z.Records Z) (i) (ha hb hc)
    (f : x.coreE a ⟶ y.coreE b) (g : y.coreE b ⟶ z.coreE c) :
    hx.sendE hz i ha hc (f ≫ g) =
      hx.sendE hy i ha hb f ≫ hy.sendE hz i hb hc g :=
  Box.SeesG.send_comp (hx.seesE a i ha) (hy.seesE b i hb) (hz.seesE c i hc) f g

lemma sendE_square (aa : a ≤ a') (bb : b ≤ b') (i) (ha hb)
    {f : x.coreE a ⟶ y.coreE b} {g : x.coreE a' ⟶ y.coreE b'}
    (ha' hb') (sq : f ≫ y.coreInc bb = x.coreInc aa ≫ g) :
    (X i).wide.inc ha (aa i) ≫ hx.sendE hy i ha' hb' g =
      hx.sendE hy i ha hb f ≫ (Y i).wide.inc hb (bb i) := by
  rw [← hx.sendE_inc aa i ha ha', ← hy.sendE_inc bb i hb hb',
    ← sendE_comp, ← sendE_comp, sq]

end WX.WireBox.Records

namespace WX.Pose.Lays

variable {W V : WX C}
variable {p q : W.Pose} {p' q' : V.Pose}
variable {X Y : W.α → Ribbon}
variable (hx : p.Lays X) (hy : q.Lays Y)
variable {d : W.T}

abbrev Stem := Sat hx.sys hy.sys

structure Kit (r : W.α → Ration) (_f : Stem hx hy d) : Prop where
  funded : W.Funded r
  paid {a b} : W.Pays r a b → hx.Paid hy d a b

/-- Acknowledgement on layout, at one point. -/
structure Aye (r : W.α → Ration) (f : Stem hx hy d)
    (i : W.α) (m : (X i).wide C ⟶ (Y i).wide C) : Prop where
  allows {a b} : W.Pays r a b → m.Allows (a i) (b i)
  app {a b} (pay : W.Pays r a b) (ha hb) :
    hx.records.sendE hy.records i ha hb (hx.sailE hy f a b) =
      m.onE ha hb (allows pay)

variable {hx hy} {r : W.α → Ration} {f : Stem hx hy d}
variable {i : W.α} {m n : (X i).wide C ⟶ (Y i).wide C}

lemma Sail.aye {t} (h : hx.Sail hy r t f) (i) : Aye hx hy r f i (t i) :=
  ⟨fun p => (h.onE p).allows i, fun p => (h.onE p).sees i⟩

namespace Kit

variable (k : Kit hx hy r f)
include k

lemma sail {t} (h : ∀ i, Aye hx hy r f i (t i)) :
    hx.Sail hy r t f :=
  ⟨k.funded,k.paid,fun p => ⟨fun i => (h i).allows p,fun i => (h i).app p⟩⟩

lemma unique (h : Aye hx hy r f i m) (j : Aye hx hy r f i n) : m = n := by
  refine Wide.Hom.ext_E _ _ fun a₀ => ?_
  obtain ⟨a,ha,le⟩ := ((X i).wide C).exists_high_ge a₀
  obtain ⟨b,hb⟩ := k.funded (Ctrl.const _ a)
  obtain ⟨c,hc,_⟩ := ((Y i).wide C).exists_high_ge 0
  have p := hb.weaken le_rfl (le_sup_left (b := Ctrl.const _ c))
  have hi : ((Y i).wide C).High ((b ⊔ Ctrl.const _ c : W.Cap) i) :=
    hc.mono le_sup_right
  exact ⟨a,_,le,ha,hi,h.allows p,j.allows p,
    (h.app p ha hi).symm.trans (j.app p ha hi)⟩

section
variable [Subsingleton W.α]

attribute [local irreducible] Γ Γmap

omit k in
private lemma pays_here {a b} (h : (r i).Pay a b) :
    W.Pays r (Ctrl.const _ a) (Ctrl.const _ b) := by
  intro j; rw [Subsingleton.elim j i]; exact h

private def sheet (i : W.α) : (r i).Sheet ((X i).wide C) ((Y i).wide C) where
  app {a b} ha hb _ := hx.records.sendE hy.records (a := Ctrl.const _ a) (b := Ctrl.const _ b) i ha hb
    (hx.sailE hy f (Ctrl.const _ a) (Ctrl.const _ b))
  natural {a b c d} ha hb aa bb p p' := hx.records.sendE_square hy.records
    (a := Ctrl.const _ a) (b := Ctrl.const _ b) (a' := Ctrl.const _ c) (b' := Ctrl.const _ d)
    (fun _ => aa) (fun _ => bb) i ha hb _ _
    (sailE_natural (k.paid (pays_here p)) (k.paid (pays_here p')) (fun _ => aa) (fun _ => bb))

omit k in
private lemma cap_const (i : W.α) (a : W.Cap) : ∃ x, a = Ctrl.const _ x := by
  refine ⟨a i, Ctrl.ext (funext fun j => ?_)⟩
  rw [Subsingleton.elim j i]; rfl

lemma exists_aye (i : W.α) :
    ∃ m, Aye hx hy r f i m := by
  refine ⟨(k.sheet i).hom, fun p => (k.sheet i).allows (p i), ?_⟩
  intro a b p ha hb
  obtain ⟨_,rfl⟩ := cap_const i a
  obtain ⟨_,rfl⟩ := cap_const i b
  exact ((k.sheet i).onE ha hb (p i)).symm

end

omit k

lemma exists_sail [Nonempty W.α] [Subsingleton W.α]
    {A B : Ribbon} {hx : p.Lays (fun _ => A)} {hy : q.Lays (fun _ => B)}
    {f : Stem hx hy d}
    (k : Kit hx hy r f) : ∃ m, hx.Sail hy r (fun _ => m) f := by
  obtain ⟨m,h⟩ := k.exists_aye Classical.ofNonempty
  refine ⟨m,k.sail fun i => ?_⟩
  rwa [Subsingleton.elim i Classical.ofNonempty]

end Kit

variable {j : V.α} {d' : V.T}
variable {hx' : p'.Lays (fun _ => X i)} {hy' : q'.Lays (fun _ => Y i)}
variable {g : Stem hx' hy' d'}

abbrev SheetTx (s : W.Step V)
    {Z : V.α → Ribbon} (hx : p.Lays X) (hz : p'.Lays Z)
    (a : s.MatchTray hx.box.toTray hz.box.toTray) :
    Txn (Step.obsG (.clear _) s) s.tm hx.sys hz.sys :=
  s.slotTxnG hx.records.valid.blank hz.records.valid.blank a

attribute [local irreducible] Γ Γmap

lemma Kit.reflect (k : Kit hx hy r f)
    (e : V.Extends j W i)
    (rel : ∀ a b, (SheetTx e.step hx hx' a).Rel (SheetTx e.step hy hy' b) f g)
    (H : hx'.Sail hy' (fun _ => r i) (fun _ => m) g) :
    Aye hx hy r f i m := by
  have step {a b} (p : W.Pays r a b) :
      V.Pays (fun _ => r i) (Ctrl.const _ (a i)) (Ctrl.const _ (b i)) :=
    fun _ => p i
  refine ⟨fun p => (H.onE (step p)).allows j, ?_⟩
  intro a b p ha hb
  let a' := Ctrl.const V.b.u (a i)
  let b' := Ctrl.const V.b.u (b i)
  have x := hx.records.seesE a (e.step.r j) ha
  have x' := hx'.records.seesE a' j ha
  have y := hy.records.seesE b (e.step.r j) hb
  have y' := hy'.records.seesE b' j hb
  have ax := e.step.matchBox_of_addr j e.covers.one (x.addr.trans x'.addr.symm)
  have by' := e.step.matchBox_of_addr j e.covers.one (y.addr.trans y'.addr.symm)
  have mx : e.step.tm (hx.top a) = hx'.top a' := ax.d
  have my : e.step.tm (hy.top b) = hy'.top b' := by'.d
  have fee : hx'.gain hy' a' b' ≤ e.step.tm.lin (hx.gain hy a b) := by
    rw [gain,gain,← TMap.sub_apply,mx,my]
  have rel' := Txn.Rel.advance (rel ax.toMatchTray by'.toMatchTray)
    (k.paid p) (H.paid (step p)) (Txn.fee_iff.mpr fee)
  have sq := rel'.comm_skip mx my (hx.gain_exact hy a b) (hx'.gain_exact hy' a' b')
  exact (Box.SeesG.send_step e.step x y x' y' ax by'
    (f := hx.sailE hy f a b) (f' := hx'.sailE hy' g a' b') sq).trans
      ((H.onE (step p)).sees j ha hb)

end WX.Pose.Lays
namespace Ribbon.Imprint

open WX WX.Pose.Lays Filter

variable {W : WX C} {X Y : Ribbon}

lemma promote {M : Type*} (pen : M → Pen C X Y) (P : M → Prop)
    (i : W.α) (hx : X.Valid C) (hy : Y.Valid C) (le : X.star ≤ Y.star)
    (φ : X.Signal Y)
    (unique : ∀ {m n}, P m → P n → m = n)
    (get : ∀ {V : WX C} [Nonempty V.α] [Subsingleton V.α] {j}, V.Extends j W i →
      ∀ {p q : V.Pose} (x : p.Lays (fun _ => X)) (y : q.Lays (fun _ => Y)),
        p.Canon → q.Canon →
        ∃ m, P m ∧ ∀ {Z : Ribbon} {r : V.Pose}
          (z : r.Lays (fun _ => Z)), Y.star ≤ Z.star → x.Column y z (pen m) φ) :
    ∃ m, P m ∧ Imprint (pen m) φ := by
  obtain ⟨v,e,⟨_,a,x⟩,_,b,y⟩ :=
    ((W.large_extends i).and (hx.lays_canon.and hy.lays_canon)).exists
  have : Nonempty v.w.α := ⟨v.i⟩
  have := e.covers.one
  obtain ⟨m,h,_⟩ := get e x y a b
  refine ⟨m,h,hx,hy,le,?_⟩
  intro Z lt
  filter_upwards [W.large_extends i] with v e
  have : Nonempty v.w.α := ⟨v.i⟩
  have := e.covers.one
  intro _ _ _ x y z a b
  obtain ⟨_,g,c⟩ := get e x y a b
  rw [unique h g]
  exact c z lt

end Ribbon.Imprint
namespace WX.Pose.Lays

open Ribbon

variable {W : WX C}
variable {p q : W.Pose} {X Y : W.α → Ribbon}
variable (hx : p.Lays X) (hy : q.Lays Y)
variable {d : W.T}

@[expose] def Produces (r : W.α → Ration) (f : Stem hx hy d)
    (φ : ∀ i, (X i).Signal (Y i)) : Prop :=
  ∃ t, hx.Sail hy r t f ∧ ∀ i, Imprint ((t i).localMap (.infinite ratInf)) (φ i)

variable {hx hy} {r : W.α → Ration} {f : Stem hx hy d}
variable {φ : ∀ i, (X i).Signal (Y i)}

lemma Kit.produce (k : Kit hx hy r f) (le : ∀ i, (X i).star ≤ (Y i).star)
    (get : ∀ i, ∀ {V : WX C} [Nonempty V.α] [Subsingleton V.α] {j}
      (e : V.Extends j W i) {p' q' : V.Pose}
      (x : p'.Lays (fun _ => X i)) (y : q'.Lays (fun _ => Y i)),
      p'.Canon → q'.Canon →
      ∃ (d' : V.T) (g : Stem x y d'), Kit x y (fun _ => r i) g ∧
        (∀ a b, (SheetTx e.step hx x a).Rel (SheetTx e.step hy y b) f g) ∧
        ∀ m, x.Sail y (fun _ => r i) (fun _ => m) g →
          ∀ {Z : Ribbon} {r' : V.Pose} (z : r'.Lays (fun _ => Z)), (Y i).star ≤ Z.star →
            x.Column y z (m.localMap (.infinite ratInf)) (φ i)) :
    hx.Produces hy r f φ := by
  have claim i : ∃ m, hx.Aye hy r f i m ∧ Imprint (m.localMap (.infinite ratInf)) (φ i) := by
    refine Imprint.promote _ _ (W := W) i (hx.valid i) (hy.valid i) (le i) _ k.unique ?_
    intro _ _ _ _ e _ _ x y cp cq
    obtain ⟨_,_,v,rel,col⟩ := get i e x y cp cq
    obtain ⟨m,s⟩ := v.exists_sail
    exact ⟨m,k.reflect e rel s,col m s⟩
  choose t h hp using claim
  exact ⟨t,k.sail h,hp⟩

lemma Sail.fits [Subsingleton W.α] {t} (h : hx.Sail hy r t f)
    (i : W.α) {c} (a : (r i).Admits c) : (t i).Fits c := by
  intro v b
  let l := Ctrl.const W.b.u ((c v).edge b)
  refine h.allows (v := Places.const _ v) (k := Ctrl.const _ b) (l := l) ?_ i
  intro j
  rw [Subsingleton.elim j i]
  change (r i).pole v (-b) (- -_)
  rw [neg_neg]
  exact a v _

end WX.Pose.Lays
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
