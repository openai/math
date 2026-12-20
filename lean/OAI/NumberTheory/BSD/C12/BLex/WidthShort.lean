module

public import OAI.NumberTheory.BSD.C12.BLex.Short
public import OAI.NumberTheory.BSD.C12.BLex.WidthMove
public import OAI.NumberTheory.BSD.C12.BLex.BoxDefs
public import OAI.NumberTheory.BSD.C06.XP.Short
import OAI.NumberTheory.BSD.C06.LexCut.Good
import OAI.NumberTheory.BSD.C06.LexCut.Change

/-!
# Widths and short exact sequences

* `Short.good`: if first two good, so is the third.
* `Hom.exists_short`: strict mono + domain `HasGood` suffice to make a short sequence.
* Preserved by external products.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.BLex
open RankCircuits.EC (Geo)
open ShaFiniteness Stage AG Function

variable {E : Geo} {J : Scope} {W : Width} {D : Set Width} {A : AC}
variable {F G H : BLex (widthChart E J) A} {p : F.Hom G} {q : G.Hom H}

theorem Short.eval (h : Short p q) (ha : F.Good W) :
    (p.eval W).obj.Short (q.eval W).obj :=
  h.over.eval ha

theorem Short.good_of_exact (h : Short p q) (he : F.Exact) (hg : G.Good W) :
    H.Good W :=
  h.over.good_of_exact he hg

theorem Short.good_left_iff (h : Short p q) (ha : G.Good W) :
    F.Good W ↔ ∀ Z, DiagonalWidthIn J Z → Surjective (q.eval (W + Z)).obj :=
  h.over.good_left_iff ha

variable [stage.GradeAPI] [stage.SetupAPI]

theorem Short.of_grid (hd : IsGrid J D)
    (h : ∀ W ∈ D, (p.eval W).obj.Short (q.eval W).obj) : Short p q :=
  LexMod.Short.of_grid hd h

theorem Hom.strictMono_of_grid (p : F.Hom G) (hd : IsGrid J D)
    (hp : ∀ W ∈ D, Injective (p.eval W).obj ∧ (p.eval W).IsStrict) (U) :
    Injective (p.app U).obj ∧ (p.app U).IsStrict :=
  p.strictMono_of_cogen (hd.cogen E) (fun W => hp _ W.2) U

variable [LexSiteAPI]

theorem Short.good (h : Short p q) (ha : F.Good W) (hb : G.Good W) : H.Good W :=
  h.over.good ha hb

theorem Short.goodPD (h : Short p q) (ha : F.GoodPD) (hb : G.GoodPD) : H.GoodPD :=
  fun _ hw hp => h.good (ha _ hw hp) (hb _ hw hp)

theorem Short.hasGood [stage.PDDAPI] (h : Short p q) (ha : F.HasGood) (hb : G.HasGood) :
    H.HasGood := by
  obtain ⟨W,hf,hg⟩ := ha.exists_common hb
  exact ⟨W, h.good hf hg⟩

namespace Hom
variable [LexCogenAPI] (p) (hF : F.HasGood)
include hF

theorem exists_short (hp : ∀ U, Injective (p.app U).obj ∧ (p.app U).IsStrict) :
    ∃ (H : BLex (widthChart E J) A) (q : G.Hom H), Short p q :=
  p.exists_short_of_over (fun U => (hp U).2)
    (p.over.short_range_of_hasGood (fun U => (hp U).1) hF.over)

theorem exists_short_cogen {I : Type*} {B : I → (widthChart E J).Obj} (hc : LexMod.Cogen B)
    (hp : ∀ i, Injective (p.app (B i)).obj ∧ (p.app (B i)).IsStrict) :
    ∃ (H : BLex (widthChart E J) A) (q : G.Hom H), Short p q :=
  p.exists_short hF (p.strictMono_of_cogen hc hp)

theorem exists_short_grid (hd : IsGrid J D)
    (hp : ∀ W ∈ D, Injective (p.eval W).obj ∧ (p.eval W).IsStrict) :
    ∃ H q, Short p (q : G.Hom H) :=
  p.exists_short hF (p.strictMono_of_grid hd hp)

end Hom
end OAI.NumberTheory.BSD.BLex

namespace OAI.NumberTheory.BSD.BLex.Short
open ShaFiniteness Stage AG
open RankCircuits.EC (Geo)

variable {C : AC} [C.Tensor] {E : Geo}
  {s t u : Scope} {F G H : BLex (widthChart E s) C}
  {R : BLex (widthChart E t) C} {F' G' H' : BLex (widthChart E u) C}
  {p : F.Hom G} {q : G.Hom H} {p' : F'.Hom G'} {q' : G'.Hom H'}

variable [stage.GradeAPI]

variable [stage.SetupAPI]

theorem box_left_of_isMap (h : Short p q) (part : FParts₂ s t u)
    (good : F.HasGood)
    {x : IsBox₂ F R F'} {y : IsBox₂ G R G'} {z : IsBox₂ H R H'}
    (hp : x.IsMap y p R.id p') (hq : y.IsMap z q R.id q') :
    Short p' q' :=
  h.over.box_left_of_isMap part good (fun U => (R.obj U).flat) hp.over hq.over

theorem box_right_of_isMap (h : Short p q) (part : FParts₂ t s u)
    (good : F.HasGood)
    {x : IsBox₂ R F F'} {y : IsBox₂ R G G'} {z : IsBox₂ R H H'}
    (hp : x.IsMap y R.id p p') (hq : y.IsMap z R.id q q') :
    Short p' q' :=
  h.over.box_right_of_isMap part good (fun U => (R.obj U).flat) hp.over hq.over

variable [LexCogenAPI] [LexMod.XPStageAPI]

theorem box_left (h : Short p q) (part : FParts₂ s t u)
    (good : F.HasGood)
    (x : IsBox₂ F R F') (y : IsBox₂ G R G') (z : IsBox₂ H R H') :
    Short (x.map y p R.id) (y.map z q R.id) :=
  h.over.box_left part good (fun U => (R.obj U).flat) x.over y.over z.over

theorem box_right (h : Short p q) (part : FParts₂ t s u)
    (good : F.HasGood)
    (x : IsBox₂ R F F') (y : IsBox₂ R G G') (z : IsBox₂ R H H') :
    Short (x.map y R.id p) (y.map z R.id q) :=
  h.over.box_right part good (fun U => (R.obj U).flat) x.over y.over z.over

end OAI.NumberTheory.BSD.BLex.Short

namespace OAI.NumberTheory.BSD.BLex

open ShaFiniteness ShaFiniteness.Stage AG
open RankCircuits.EC (Geo)

variable {C : AC}

section
variable {S T : LexChart} {F G H : BLex T C}
variable {p : F.Hom G} {q : G.Hom H}
namespace Short

/-- Local surjectivity pulls through a precomposition cofinal on extension arrows. -/
theorem pre (h : Short p q) (r : LexChart.Pre S T)
    (he : ∀ (U : S.Obj) (V W : T.Obj) {f : (r.obj U).vb ⟶ᵥ V.vb} {g : V.vb ⟶ᵥ W.vb},
      VB.SES f g → ∃ (V' W' : S.Obj) (m : U.vb ⟶ᵥ V'.vb) (n : V'.vb ⟶ᵥ W'.vb)
        (k : V.vb ⟶ᵥ (r.obj V').vb), VB.SES m n ∧ r.map U V' m = k.comp f) :
    Short (p.pre r) (q.pre r) :=
  h.over.pre r he

theorem preIso {r s : LexChart.Pre S T} (h : Short (p.pre r) (q.pre r)) (e : r.Iso s) :
    Short (p.pre s) (q.pre s) :=
  h.over.preIso e

theorem twist (h : Short p q) (L : Line T.X) :
    Short (p.pre (.twist T L)) (q.pre (.twist T L)) :=
  h.over.twist L

end Short
end

variable {E : Geo} {I J : Scope} {W T : Width}
variable {F G H : BLex (widthChart E J) C}

theorem Short.shift [stage.GradeAPI] {p : F.Hom G} {q : G.Hom H}
    (h : Short p q) (ht : GoodWidthIn J T) :
    Short (p.shift ht) (q.shift ht) :=
  h.over.shift ht

variable [stage.GradeAPI] [stage.SetupAPI] {c : WidthAffine I J}

theorem Short.change {p : F.Hom G} {q : G.Hom H}
    (h : Short p q) (hg : F.ChangeGood c W) :
    Short (p.change c) (q.change c) :=
  h.over.change hg

end OAI.NumberTheory.BSD.BLex
