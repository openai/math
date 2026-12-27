module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Rotor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Aperture
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.PlainRes
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Faithful
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.RawOver

/-!
# Spark compatibility

Compute after transporting to a faithful actual studio. The
plain projective wire is a rectangle cell and its restriction
is canonical. To propagate to a larger star, use that increasing
a rectangle on a spoke slot is monic; so the cleared relation
suffices.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Raw
open SharedCat P2 P4
variable {C : Context}

lemma Sheet.spread_res {D E : Sheet C} (d : D ≤ E) :
    Sheet.spread d = D.lampDress.res E.lampDress :=
  (D.plain.res E.plain d).symm

lemma exists_faithful (R : P2.Realization) : ∃ M, (R.eval.obj M).Faithful := by
  refine ⟨CoeffMod.cyc 0, ?_⟩
  rw [R.eval_cyc]
  have := Log.Raw.faithful_baseChange _ R.reduce_zero_injective
  infer_instance

namespace Cabin.Shot

variable {b : Cabin C} {x y : b.Shot}

lemma cover (x : b.Shot) {p} (h : 0 ≤ p) : b.cover x.D ≤ x.upper p :=
  (b.cover_le_page ..).trans ((b.page_le_upper ..).trans (b.upper_mono _ _ h))

lemma Change.triangle (h : x.Change y) {p q} (hp : x.High p) (hq : y.High q)
    (l : (fee x y).pay p ≤ q) {s D} (c : b.Caption s D)
    (sx : s ≤ x.upper p) (sy : s ≤ y.upper q) :
    D.res (x.wire.dressE p) ≫ (step x y).onE hp hq (h.fits.allows l) =
      D.res (y.wire.dressE q) := by
  obtain ⟨M,_⟩ := exists_faithful C.R
  apply b.camera.play_inj M c (y.captionE hq)
  rw [b.camera.play_comp M c (x.captionE hp), b.camera.play_res M c _ sx, b.camera.play_res M c _ sy]
  obtain ⟨J,hx,hy,e⟩ := higher_upper x y p q
  let u : Folio.Sends (b.studio M) (x.upper p) (liftTo (y.upper q) J) :=
    Folio.sends_res _ hx (b.camera.killed M h)
  let w : Folio.Sends (b.studio M) (y.upper q) (liftTo (y.upper q) J) :=
    Folio.sends _ (Folio.le_of_subset hy (fun _ => id))
  have : Mono w.res := y.fits.mono M w e
  rw [← cancel_mono w.res, Category.assoc, b.camera.step M h hp hq l J hx hy u w,
    Folio.Sends.res_comp,Folio.Sends.res_comp]

lemma Change.spark (h : x.Change y) :
    (x.D.spark x.ribbon).map (step x y) =
      (y.D.spark y.ribbon).pre (Sheet.spread h.inc) := by
  obtain ⟨p,hp,pp⟩ := x.wide.exists_high_ge 0
  obtain ⟨q,hq,v⟩ := y.wide.exists_high_ge ((fee x y).pay p ⊔ 0)
  obtain ⟨l,qq⟩ := sup_le_iff.mp v
  change Wide.Global.map (U := x.D.lampDress.raw) _ _ =
    Wide.Global.pre (U := y.D.lampDress.raw) (U' := x.D.lampDress.raw) _ _
  rw [Sheet.spread_res h.inc, ← x.grants.of_res hp pp, ← y.grants.of_res hq qq,
    Wide.Global.of_map hp hq (h.fits.allows l), Wide.Global.of_pre]
  refine congrArg _ ?_
  exact (h.triangle hp hq l x.room.caption (x.cover pp)
    ((b.cover_mono h.inc).trans (y.cover qq))).trans
    (x.D.valid_lampDress.res_comp y.D.valid_lampDress (y.captionE hq).valid
      (Sheet.spread_refines h.inc) (y.grants.refines_E qq)).symm

end Cabin.Shot

namespace Sheet

variable {D E : Sheet C} {X Y : Ribbon}

lemma Grants.shot (h : D.Grants X) {b : Cabin C} (l : X.axes C ⊆ b.range) :
    ∃ x : b.Shot, D = x.D ∧ X = x.ribbon :=
  ⟨⟨D,X.star,X.scale,h.valid.pos,h.valid.arithmetic,h.footprint.trans l,
    Set.subset_union_left.trans l⟩, rfl, Ribbon.ext rfl h.base h.coeff rfl⟩

lemma propagates (d : D ≤ E) (x : D.Grants X) (y : E.Grants Y) (s : X.star ≤ Y.star) :
    (D.spark X).map (Ribbon.res C X Y) = (E.spark Y).pre (spread d) := by
  have u : C.Block (X.axes C) := ⟨x.valid.finite,x.valid.subset⟩
  have v : C.Block (Y.axes C) := ⟨y.valid.finite,y.valid.subset⟩
  obtain ⟨b,e⟩ := Cabin.exists_cabin (u.union v)
  obtain ⟨i,rfl,rfl⟩ := x.shot (Set.subset_union_left.trans e)
  obtain ⟨j,rfl,rfl⟩ := y.shot (Set.subset_union_right.trans e)
  exact (show i.Change j from ⟨d,s⟩).spark

end Sheet
end BSD.P3.Raw

end OAI.NumberTheory.BirchSwinnertonDyer
