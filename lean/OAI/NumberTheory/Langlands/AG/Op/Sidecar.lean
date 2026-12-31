module

public import OAI.NumberTheory.Langlands.Plaque
public import OAI.NumberTheory.Langlands.AG.Op.ColumnCap

/-!
# Product with an auxiliary orientation in a calibration identity
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG.Op

open Set _root_.CategoryTheory AG Space

variable {k : Type} [CommRing k] [BM (Space k)] [Biv (Space k)]
  {A D L Y P : Space k}

private lemma slide {B V : Space k} {a : A ⟶ L} {p : D ⟶ A}
    {f : B ⟶ A} {g : B ⟶ P} {q : V ⟶ D} {r : V ⟶ B}
    {m : V ⟶ L}
    (α : Op a) (β : Op p) (z : Op P.toPt)
    (ra : BRep a) (rp : BRep p) (rz : BRep P.toPt)
    (s : IsPullback g f P.toPt A.toPt)
    (t : IsPullback q r p f)
    (e : q ≫ p ≫ a = m) :
    (α.thenAs (z.base s) rfl).thenAs (β.base t)
        (show _ = m from congrArg (· ≫ a) t.w.symm |>.trans e) =
      (α.thenAs β rfl).thenAs (z.base (t.flip.paste_horiz s)) e := by
  rw [assoc _ _ _ ra (rz.base s) (rp.base t) _ _ t.w.symm e,
      interchange β _ rp (rz.base s) t rfl t.w.symm, base_base]
  exact (assoc _ _ _ ra rp (rz.base (t.flip.paste_horiz s)) _ e rfl e).symm

lemma sidecar_rule {a : A ⟶ L} {p : D ⟶ A} {q : D ⟶ Y}
    (α : Op a) (β : Op p)
    (x : Op Y.toPt) (w : Op (prod.lift q (p ≫ a)))
    (z : Op P.toPt) (h : AG.A P)
    (ra : BRep a) (rp : BRep p)
    (rx : BRep Y.toPt) (rw' : BRep (prod.lift q (p ≫ a))) (rz : BRep P.toPt)
    (e : α.thenAs β rfl = (x.base (prod.isPullback Y L)).thenAs w rfl) :
    (α.thenAs (z.base (prod.isPullback A P).flip) rfl).thenAs
      (capOut (AG.A.pull prod.snd h) _ (β.base (prod.map_fst_pb _ _))) rfl =
      ((x.thenAs ((capOut h _ z).base (prod.isPullback Y P).flip)
        (show _ = toPt _ from rfl)).base (prod.isPullback _ L)).thenAs
        (w.base (sidecar_pb ..)) rfl := by
  erw [thenAs_capOut ((rz.base (prod.isPullback A P).flip).comp ra)
      (rp.base (prod.map_fst_pb ..)),
    slide α β z ra rp rz (prod.isPullback _ _).flip (prod.map_fst_pb ..) rfl]
  have left := thenAs_capOut (rp.comp ra) (rz.base (prod.isPullback D P).flip)
    (α.thenAs β rfl) (z.base (prod.isPullback D P).flip) (AG.A.pull prod.snd h) rfl
  erw [← left, ← capOut_base (prod.isPullback D P).flip rz, e]
  have s := prod.isPullback Y L
  have s' := (prod.isPullback Y P).flip
  have t := prod.map_fst_pb prod.fst (X := Y ×ₛ P) L
  erw [thenAs_base _ _ rx (rz.base s') s t rfl, base_base]
  exact (slide (x.base s) w (capOut h _ z) (rx.base s) rw' rz
    (t.paste_horiz s') (sidecar_pb ..) rfl).symm

end OAI.NumberTheory.Langlands.AG.Op
