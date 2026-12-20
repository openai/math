module
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.Triangle
public import OAI.NumberTheory.BSD.RADCOM.C06.Label.MapTensor

/-!
# Triangles along links
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map.Link.MapsLabel
open Label

variable {C D : Sheet} [C.Length] [C.Ranked] [D.Length] [D.Ranked]
  {F : C.Map D} {a b c : F.Link} {X Y Z : C.Ob} {X' Y' Z' : D.Ob}
  {G : Type*} [MeasurableSpace G]

section
variable [F.PP] [F.LengthPreserving] [Mul G] [MeasurableMul₂ G]
  {L M N : Label X.End G} {L' M' N' : Label X'.End G}

lemma isProd (hl : a.MapsLabel L L') (hm : a.MapsLabel M M') (hn : a.MapsLabel N N')
    (h : IsProd L M N) : IsProd L' M' N' := by
  obtain rfl := hl.src; obtain rfl := hl.tgt
  have e := a.isometry_mapEnd.continuous
  rw [hl.eq_post, hm.eq_post, hn.eq_post]
  exact h.post e

lemma isProd_iff [CompleteSpace X.End] [StandardBorelSpace G]
    (hl : a.MapsLabel L L') (hm : a.MapsLabel M M') (hn : a.MapsLabel N N') :
    IsProd L' M' N' ↔ IsProd L M N := by
  refine ⟨fun h ↦ ?_, isProd hl hm hn⟩
  obtain rfl := hl.src; obtain rfl := hl.tgt
  have e := a.isometry_mapEnd.continuous
  rw [hl.eq_post, hm.eq_post, hn.eq_post] at h
  exact h.of_post e a.isometry_mapEnd.injective

end

variable [C.Tensor] [C.Rectangle] [C.ProductLength] [D.Tensor] [D.Rectangle] [D.ProductLength]
  [F.Sym]

section
variable {L : Label (X*Y).End G} {L' : Label (X'*Y').End G}
  {M : Label (Y*Z).End G} {M' : Label (Y'*Z').End G}
  {N : Label (X*Z).End G} {N' : Label (X'*Z').End G}

section
variable [Nonempty G]

lemma insertFactor (hn : (a*c).MapsLabel N N')
    (sx : a.src = X) (tx : a.tgt = X') (sy : b.src = Y) (ty : b.tgt = Y')
    (sz : c.src = Z) (tz : c.tgt = Z') :
    (a*b*c).MapsLabel (N.insertFactor Y) (N'.insertFactor Y') := by
  subst X X' Y Y' Z Z'
  refine ⟨rfl, rfl, fun s ↦ ?_⟩
  rwₒ [proj_insertFactor, proj_insertFactor, arr_comp _ (a*c*b), arr_comp _ (a*c*b)]
  rwₒ [arr_mul (a*c) b (a*c), hn.proj, arr_id, mul_assoc a c, mul_assoc a b,
    arr_mul, arr_mul, arr_swap, arr_swap, arr_id]

private lemma via23 (hm : (b*c).MapsLabel M M') (sx : a.src = X) (tx : a.tgt = X') :
    (a*b*c).MapsLabel ((M.tensorLeft X).rehost (X*Y*Z)) ((M'.tensorLeft X').rehost (X'*Y'*Z')) := by
  rw [mul_assoc a]
  exact (hm.tensorLeft sx tx).congr (rehost_same _ (by wt)).symm (rehost_same _ (by wt)).symm

end

variable [F.PP] [F.LengthPreserving] [Group G] [MeasurableMul₂ G]
  (hl : (a*b).MapsLabel L L') (hm : (b*c).MapsLabel M M') (hn : (a*c).MapsLabel N N')
  (sx : a.src = X) (tx : a.tgt = X') (sy : b.src = Y) (ty : b.tgt = Y')
  (sz : c.src = Z) (tz : c.tgt = Z')
include hl hm hn sx tx sy ty sz tz

lemma triangle (h : Triangle L M N) : Triangle L' M' N' :=
  (hl.tensorRight sz tz).isProd (hm.via23 sx tx) (hn.insertFactor sx tx sy ty sz tz) h

lemma triangle_iff [CompleteSpace (X*Y*Z).End] [StandardBorelSpace G] :
    Triangle L' M' N' ↔ Triangle L M N :=
  (hl.tensorRight sz tz).isProd_iff (hm.via23 sx tx) (hn.insertFactor sx tx sy ty sz tz)

end

variable [F.PP] [F.LengthPreserving] [Group G] [MeasurableMul₂ G]
  {L : Label (X*X).End G} {L' : Label (X'*X').End G}
  {U : Label X.End G} {U' : Label X'.End G}
  (hl : (a*a).MapsLabel L L')
include hl

lemma isCocycle (sx : a.src = X) (tx : a.tgt = X') (h : L.IsCocycle) : L'.IsCocycle :=
  hl.triangle hl hl sx tx sx tx sx tx h

lemma isCocycle_iff [CompleteSpace (X*X*X).End] [StandardBorelSpace G]
    (sx : a.src = X) (tx : a.tgt = X') : L'.IsCocycle ↔ L.IsCocycle :=
  hl.triangle_iff hl hl sx tx sx tx sx tx

lemma splits (hu : a.MapsLabel U U') (h : L.Splits U) : L'.Splits U' :=
  (hu.tensorRight hu.src hu.tgt).isProd hl (hu.tensorLeft hu.src hu.tgt) h

lemma splits_iff [CompleteSpace (X*X).End] [StandardBorelSpace G]
    (hu : a.MapsLabel U U') : L'.Splits U' ↔ L.Splits U :=
  (hu.tensorRight hu.src hu.tgt).isProd_iff hl (hu.tensorLeft hu.src hu.tgt)

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map.Link.MapsLabel
