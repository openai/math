module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.Biextensions.Pic
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.DualSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.HomOver

/-!
# Detection by compatible frames after base change
-/

@[expose] public section
noncomputable section
open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights

open AGp OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods

variable {k : Type} [CommRing k] {X Y : AGp (Sp k)}

lemma Biext.row_pic (B : Biext X Y) (y : Y.ratPt) :
    B.pic.row (Sec.ofRat y) = X.alg.X.pic (Depot.cut B.flip.L y) := by
  unfold Bi.row
  rw [← Bi.eval_swap, ← B.flip_pic, ← B.flip.pic_cut y _ _ rfl]
  simp

variable {A : Type} [CommRing A] {s : k →+* A}

structure RowFrames (B : Biext X Y) (y : Y.atPt s) where
  val {R : Type} [CommRing R] [IsLocalRing R] (i : A →+* R) :
    X.atPt (i.comp s) → Ink R
  move {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
    {i : A →+* R} {j : A →+* S} (φ : R →+* S) (h : φ.comp i = j)
    (x : X.atPt (i.comp s)) :
    val j (X.mapPt φ (by rw [← RingHom.comp_assoc,h]) x) =
      gap B.L φ x (Y.mapPt i rfl y) + Ink.map φ (val i x)

private lemma detect_aux [IsLocallyNoetherian (Sp A)]
    {B : Biext X Y} (bi : IsBi X Y B.pic)
    {X' Y' : AGp (Sp A)}
    (a : Cart (Sp.map s) X' X) (d : Cart (Sp.map s) Y' Y)
    (inj : Function.Injective (B.pic.base a d).row)
    (y : Y.atPt s) (c : RowFrames B y) :
    y = 0 := by
  have e : (Sp.map s).pt (Sp.pt (.id A)) = Sp.pt s := by simp
  obtain ⟨z,rfl⟩ := (d.pt e).surjective y
  suffices Sec.ofRat z = 0 by
    rw [(Sec.ofRat.injective (this.trans (map_zero _).symm)), map_zero]
  apply inj
  rw [(bi.base a d).row_zero, ← B.base_pic, Biext.row_pic]
  rw [Scheme.pic_eq_zero, Coupon.iff]
  refine ⟨⟨fun {R} _ _ {i} x => c.val i.toRingHom (a.pt (Sp.map_pt s i) x), ?_⟩⟩
  intro R S _ _ _ _ i j φ h x
  have k : φ.comp i.toRingHom = j.toRingHom := by rw [← h, Sp.toRingHom_map]
  rw [Depot.tr_cut, Biext.flip_L, gap_flop, Biext.base_L,
    gap_carry _ _ _ (Sp.map_pt s i), ratMap, d.pt_map e _ _ _ (Sp.pt_map ..),
    a.pt_map (Sp.map_pt s i) _ _ _ (by rw [Sp.pt_map, ← RingHom.comp_assoc, k])]
  exact c.move φ k _

lemma RowFrames.detect [DualTheory] [IsLocallyNoetherian (Sp A)]
    {B : Biext X Y} (dual : DualPair X Y B.pic)
    {L : Type} [Field L] (p : k →+* L) (q : L →+* A)
    (y : Y.atPt (q.comp p)) (c : RowFrames B y) : y = 0 := by
  let a := X.cart (Sp.map p)
  let d := Y.cart (Sp.map p)
  let a' := (X.baseChange (Sp.map p)).cart (Sp.map q)
  let d' := (Y.baseChange (Sp.map p)).cart (Sp.map q)
  have e := (Sp.map_comp q p).symm
  refine detect_aux dual.bi ((a'.comp a).cast e) ((d'.comp d).cast e) ?_ y c
  rw [Bi.base_cast, Bi.base_comp]
  exact (dual.fiber a d).base_row_injective a' d'

end OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights
