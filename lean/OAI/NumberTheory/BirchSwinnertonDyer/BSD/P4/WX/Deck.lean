module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Folio.Card
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Box.Sends
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RepBy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.AbsoluteCell
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SplitTest
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.BaseChange

/-!
# Cells of represented boxes

The insertion calculation gives absolute exactness in projective
coordinates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat

namespace P4.WX

variable {C : Context} (W : WX C)

/-- A sound box with chosen representative of its sections. -/
structure PitTile where
  box : W.Box
  sound : box.Sound
  vp : W.vp
  rep : RepBy box.sec vp

structure PitDeck (I : Type*) [Preorder I] where
  tile : I → W.PitTile
  refines : ∀ ⦃s t⦄, s ≤ t → (tile s).box.Refines (tile t).box

variable {W}

def PitTile.transfer {a b : W.PitTile} (r : a.box.Refines b.box) : a.vp ⟶ b.vp :=
  a.rep.send b.rep r.hom

abbrev Box.book (x : W.Box) : Folio W.T := ⟨x.ps,x.d⟩

lemma Box.Refines.book {x y : W.Box} (r : x.Refines y) : x.book ≤ y.book :=
  ⟨r.d, r.ps⟩

namespace PitDeck

variable {I : Type*} [Preorder I] (d : W.PitDeck I)

abbrev box (s : I) := (d.tile s).box
abbrev book (s : I) := (d.box s).book

lemma monotone : Monotone d.book :=
  fun _ _ h => (d.refines h).book

def vp : I ⥤ W.vp where
  obj s := (d.tile s).vp
  map f := PitTile.transfer (d.refines f.le)
  map_id s := by rw [PitTile.transfer, Box.Refines.hom_id, RepBy.send_id]
  map_comp {s t u} f g := by
    unfold PitTile.transfer
    rw [← RepBy.send_comp, Box.Refines.hom_comp]

private def adj {w : W.α → Wrd W.I} (x : W.Box) (e : x.w = w) :
    x.book.val (W.XG (.clear _) w) ≅ x.sec :=
  eqToIso (by subst w; rfl)

private lemma square {w} {x y : W.Box} (r : x.Refines y)
    (e : x.w = w) (f : y.w = w) :
    Folio.restrict (W.XG (.clear _) w) r.book ≫ (adj y f).hom =
    (adj x e).hom ≫ r.hom := by
  subst w
  rcases y with ⟨⟨w,ps⟩,b⟩
  have : w = x.w := f
  subst w
  let y : W.Box := ⟨⟨x.w,ps⟩,b⟩
  let X := W.XG (.clear _) x.w
  change _ ≫ 𝟙 _ = 𝟙 _ ≫ r.sends.hom
  rw [Category.comp_id, Category.id_comp, Box.SendsG.hom_mk]
  change (sections ..).map ((Folio.pages X).map (homOfLE r.book)) = _
  rw [Folio.pages_step X (x := x.book) (y := y.book) r.sends.step]

private def iso {w} (e : ∀ s, (d.box s).w = w) :
    d.monotone.functor ⋙ Folio.values (W.XG (.clear _) w) ≅ d.vp ⋙ reps _ :=
  NatIso.ofComponents
    (fun s => adj (d.box s) (e s) ≪≫ (d.tile s).rep.iso) fun {s t} f => by
      let r := d.refines f.le
      change Folio.restrict _ r.book ≫ (adj _ (e t)).hom ≫ (d.tile t).rep.iso.hom =
        ((adj _ (e s)).hom ≫ (d.tile s).rep.iso.hom) ≫ (reps _).map _
      rw [← Category.assoc, square r (e s) (e t), Category.assoc, Category.assoc,
        ((d.tile s).rep.rel_send (d.tile t).rep r.hom).hom]
      rfl

lemma absolute [Finite I] {c : Cell I} {k : Folio W.T} {s₀ : I}
    (bot : ∀ s, s₀ ≤ s)
    (r : Folio.Reduction c d.book k) {n : ℤ}
    (hk : ((cech W.I).cochain (k.page (W.XG (.clear _) (d.box s₀).w))).ExactAt n) :
    AbsoluteExactAt (c.cochain d.vp) n := by
  let w := (d.box s₀).w
  have e s : (d.box s).w = w := (d.refines (bot s)).w.symm
  rw [absoluteExactAt_reps]
  have h := (QRel.iso ((c.cochainIso (reps _) d.vp) ≪≫
    c.cochainFunctor.mapIso (d.iso e).symm))
  rw [h.exactAt]
  refine ((r.sections (W.XG (.clear _) w) d.monotone (fun s => ?_)
    (fun s => ?_)).exactAt n).mpr hk
  · rw [← e s]; exact (d.tile s).sound.blank.regular
  · rw [← e s]; exact (d.tile s).sound.conc

end PitDeck
end P4.WX
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
