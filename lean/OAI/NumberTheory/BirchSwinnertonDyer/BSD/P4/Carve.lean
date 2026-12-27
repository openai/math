module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.SpectatorRibbon
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Thin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bill
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Promo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Deal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharpKnot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.More.Band


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P4.Ribbon
open Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {I : Type} (C : Context)

/-- Usable axes on the carving set. -/
def patchSet (s : I → Set ℝ) (i : I) := s i ∩ C.model.axes

namespace Carve

variable {C} {u : I → ℝ} {s : I → Set ℝ} {D : I → C.R.Rect} {X Y Z : I → Ribbon}
variable (x : Carve C u s D X) (y : Carve C u s D Y) (z : Carve C u s D Z)
include x

lemma patchBounds : BoundedCard (patchSet C s) :=
  x.bounds.mono fun _ => Set.inter_subset_left

lemma pocket : Pocket C (.quick u) (patchSet C s) (trunk C X s) :=
  ⟨x.trunk_skinny.ctrl.mono (Budget.quick_speed _),x.scalar,x.patchBounds,
    fun i _ e => ⟨x.axes_trunk i e,(x.trunk_skinny.valid i).subset e⟩,
    fun _ => Set.inter_subset_right⟩

lemma block (i) : C.Block (patchSet C s i) :=
  ⟨x.patchBounds.finite i,Set.inter_subset_right⟩

lemma cross (i) :
    Cross (C.inBlock (patchSet C s i)) (C.inBlock (D i).live)
      (C.inBlock (patchSet C s i ∪ (D i).live)) :=
  (x.block i).cross (x.more i).plain.block ((x.disjoint i).mono_left Set.inter_subset_left)


lemma specOver (i) : (C.specs.obj (D i)).over (C.inBlock (D i).live) :=
  (x.more i).plain.valid.over

abbrev core (_x : Carve C u s D X) (i) (v) :=
  ((trunk C X s i).wide C).band v

abbrev whole (_x : Carve C u s D X) (i) (v) :=
  ((X i).wide C).band v

lemma coreOver (i v a b) :
    ((x.core i v).B a b).over (C.inBlock (patchSet C s i)) :=
  fun _ _ => C.inBlock_mono (x.pocket.axes i) ((x.more i).src.over_B v a b _ _)

abbrev knot (i v a b) :
    Knot ((x.core i v).B a b) (C.specs.obj (D i)) ((x.whole i v).B a b) :=
  (trunk C X s i).peelB C (D i) (X i) v a b

lemma tight (i v a b) : (x.knot i v a b).Tight := (x.more i).tightB ..

variable {v : Place ℚ} {a b c d a' b' : ℝ}

abbrev map (i : I) (f : (x.core i v).B a b ⟶ (y.core i v).B c d) :
    (x.whole i v).B a b ⟶ (y.whole i v).B c d :=
  (x.knot i v a b).map (y.knot i v c d) f (𝟙 _)

variable (i : I)

lemma map_id : x.map x i (𝟙 ((x.core i v).B a b)) = 𝟙 _ :=
  (x.tight ..).map_id

lemma map_add (f g : (x.core i v).B a b ⟶ (y.core i v).B c d) :
    x.map y i (f+g) = x.map y i f + x.map y i g :=
  Knot.map_add₁ ..

lemma map_zero :
    x.map y i (0 : (x.core i v).B a b ⟶ (y.core i v).B c d) = 0 :=
  Knot.map_zero₁ ..

@[reassoc]
lemma map_comp {f : (x.core i v).B a b ⟶ (y.core i v).B c d}
    (hf : f.over (C.inBlock (patchSet C s i)))
    (g : (y.core i v).B c d ⟶ (z.core i v).B a' b') :
    x.map y i f ≫ y.map z i g = x.map z i (f ≫ g) := by
  rw [map,map,map,(y.tight ..).map_comp' _ _ (x.cross i)
    (x.specOver i) hf (x.specOver i).id, Category.id_comp]

def splitting {f : (x.core i v).B a b ⟶ (y.core i v).B c d}
    {g : (y.core i v).B c d ⟶ (z.core i v).B a' b'}
    {f' : (x.whole i v).B a b ⟶ (y.whole i v).B c d}
    {g' : (y.whole i v).B c d ⟶ (z.whole i v).B a' b'}
    (ef : x.map y i f = f') (eg : y.map z i g = g')
    (hf : f.over (C.inBlock (patchSet C s i))) (hg : g.over (C.inBlock (patchSet C s i)))
    (w : Wide.Splitting f g)
    (hr : w.r.over (C.inBlock (patchSet C s i))) (hs : w.s.over (C.inBlock (patchSet C s i))) :
    Wide.Splitting f' g' where
  r := y.map x i w.r
  s := z.map y i w.s
  zero := by rw [←ef,←eg,x.map_comp _ _ _ hf,w.zero,map_zero]
  i_r := by rw [←ef,x.map_comp _ _ _ hf,w.i_r,map_id]
  s_p := by rw [←eg,z.map_comp _ _ _ hs,w.s_p,map_id]
  total := by
    rw [←ef,←eg,y.map_comp _ _ _ hr,y.map_comp _ _ _ hg,←map_add,w.total,map_id]

end Carve
end BSD.P4.Ribbon

namespace BSD.P4
open P5 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {I : Type} {C : Context} {u : I → ℝ} {s : I → Set ℝ}

lemma Promo.deal {X Y : I → Raw C.R.A} {f : ∀ i, X i ⟶ Y i}
    (h : Promo C (.quick u) s f) : Deal .lin u f :=
  let ⟨o,a⟩ := P3.Vol.Lat.plotA_quick _ h.good
  ⟨o,a⟩

namespace Ribbon.Carve
variable {D : I → C.R.Rect} {X Y : I → Ribbon}
variable (x : Carve C u s D X) (y : Carve C u s D Y)

private lemma labeled (i v a b) : Nonempty (x.knot i v a b).Label :=
  ⟨(x.more i).label ..⟩

variable {v : I → Place ℚ} {a b c d : I → ℝ}

lemma affordable (hv : ExpLin u (fun i => (v i).sizeR)) (hc : ExpLin u c) (hd : ExpLin u d)
    {f : ∀ i, (x.core i (v i)).B (a i) (b i) ⟶ (y.core i (v i)).B (c i) (d i)}
    {r : Rate} (h : Affordable r u f)
    (over : ∀ i, (f i).over (C.inBlock (patchSet C s i))) :
    Affordable r u (fun i => x.map y i (f i)) :=
  h.by_knot (fun _ => (x.labeled ..).some) (fun _ => (y.labeled ..).some)
    (y.toSkinny.size hv hc hd) x.cross (fun _ => x.coreOver _ _ _ _) x.specOver over

lemma deal (hv : ExpLin u (fun i => (v i).sizeR)) (hc : ExpLin u c) (hd : ExpLin u d)
    {f : ∀ i, (x.core i (v i)).B (a i) (b i) ⟶ (y.core i (v i)).B (c i) (d i)}
    {r : Rate} (h : Deal r u f)
    (over : ∀ i, (f i).over (C.inBlock (patchSet C s i))) :
    Deal r u (fun i => x.map y i (f i)) := by
  have m := y.toSkinny.size hv hc hd
  constructor
  · exact h.ordinary.by_knot (fun _ => (x.labeled ..).some) (fun _ => (y.labeled ..).some)
      m.moderate x.cross (fun _ => x.coreOver _ _ _ _) x.specOver over
  · exact x.affordable y hv hc hd h.affordable over

lemma promo (hv : ExpLin u (fun i => (v i).sizeR)) (hc : ExpLin u c) (hd : ExpLin u d)
    {f : ∀ i, (x.core i (v i)).B (a i) (b i) ⟶ (y.core i (v i)).B (c i) (d i)}
    (h : Promo C (.quick u) (patchSet C s) f) :
    Deal .lin u (fun i => x.map y i (f i)) :=
  x.deal y hv hc hd h.deal h.over

end Ribbon.Carve
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
