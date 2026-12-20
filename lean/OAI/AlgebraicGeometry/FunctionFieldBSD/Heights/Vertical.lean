module

public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Pic
public import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.Localization
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.DimCrit
import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.Vertical

/-!
# Vertical classes

On the total space of a smooth morphism with geometrically integral
fibers, a line bundle extending from the generic fiber is unique up to
twist from the base.
-/

open CategoryTheory OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.Scheme.Hom

variable {S X : Scheme.{0}} [IsIntegral S] [IsLocallyNoetherian S]
  (reg : ∀ s, IsRegularLocalRing (S.Os s))
  (f : X ⟶ S) [Smooth f] [GeometricallyIntegral f]

open Order

omit [IsIntegral S] [IsLocallyNoetherian S] in
private lemma vertical_top (p : X.PrimeDiv) (hp : coheight (f p) = 1)
    (x : X) (hx : f x ≤ f p) : x ≤ p := by
  have ir := f.isIrreducible_preimage f.isOpenMap
    (isIrreducible_singleton (x := f p)).closure
  have gen := ir.isGenericPoint_genericPoint (isClosed_closure.preimage f.continuous)
  have le : (p : X) ≤ ir.genericPoint := gen.specializes (subset_closure rfl)
  have le' : f ir.genericPoint ≤ f p := specializes_iff_mem_closure.mpr gen.mem
  have lt : ¬ (p : X) < ir.genericPoint := by
    intro lt
    have h : 1 ≤ coheight ir.genericPoint :=
      hp.ge.trans ((coheight_anti le').trans (f.coheight_apply_le _))
    exact (by decide : ¬ (1 : ℕ∞) + 1 ≤ 1)
      ((add_le_add_left h 1).trans ((coheight_add_one_le lt).trans p.property.le))
  exact (show x ≤ ir.genericPoint from gen.specializes (specializes_iff_mem_closure.mp hx)).trans
    (by by_contra h; exact lt (lt_of_le_not_ge le h))

open IsLocalRing

omit [IsIntegral S] [IsLocallyNoetherian S] in
private lemma cut_vertical [IsIntegral X]
    (p : X.PrimeDiv) (hp : coheight (f p) = 1) {L : S.Line} {s : S.Raw}
    (h : L.CutsPrime s ⟨_,hp⟩) : (f.lineMap L).CutsPrime (f.rawMap s) p := by
  have unit (x : X) (hx : ¬ x ≤ p) : IsUnit (f.rawMap s x) :=
    (h.unit (f x) (mt (vertical_top f p hp x) hx)).map (f.mapOs x)
  refine ⟨h.reg.pull f,?_,unit⟩
  have hg : ¬ genericPoint X ≤ p := fun lt => one_ne_zero (p.property.symm.trans
    ((coheight_eq_zero_iff _).mpr ((Specializes.antisymm lt (genericPoint_specializes _)).eq)))
  have ne : Ideal.span {f.rawMap s p} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr
    (((h.reg.pull f).genericValue_ne_zero_iff p).mp (unit _ hg).ne_zero)
  have pr : (Ideal.span {f.rawMap s p}).IsPrime := by
    change (Ideal.span {f.mapOs p (s (f p))}).IsPrime
    rw [← Set.image_singleton, ← Ideal.map_span, h.prime]
    have := OAI.AlgebraicGeometry.FunctionFieldBSD.Neron.regular_fiber (f.smoothAt p).formal
      (f.smoothAt p).fpAt.essFiniteType
    exact (Ideal.Quotient.isDomain_iff_prime _).mp (IsRegularLocalRing.isDomain _)
  have : Ring.KrullDimLE 1 (X.Os p) := krullDimLE_of_coheight_le p.property.le
  exact eq_maximalIdeal (pr.isMaximal_of_ne_bot ne)

variable {Y T : Scheme.{0}} [IsIntegral T] [IsLocallyNoetherian T]
  {u : T ⟶ S} [Flat u] [Mono u] {j : Y ⟶ X} {g : Y ⟶ T}
  [AlgebraicGeometry.IsNoetherian X]

include reg

public theorem vertical_pic (sq : IsPullback j g f u) :
    j.picMap.ker ≤ f.picMap.range := by
  have : Flat j := MorphismProperty.of_isPullback (P := @Flat) sq.flip inferInstance
  have : Mono j := sq.mono_fst_of_mono
  have : Smooth g := MorphismProperty.of_isPullback (P := @Smooth) sq inferInstance
  have : GeometricallyIntegral g :=
    MorphismProperty.of_isPullback (P := @GeometricallyIntegral) sq inferInstance
  have := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian f
  have := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian g
  have rx (x : X) : IsRegularLocalRing (X.Os x) := (f.smoothAt x).regular
  apply j.picMap_ker_le_of_flat_mono rx
  intro p hp
  have hv : coheight (f p) = 1 := by
    apply le_antisymm ((f.coheight_apply_le _).trans p.property.le)
    rw [Order.one_le_iff_ne_zero, Ne, Scheme.coheight_eq_zero_iff]
    intro e
    obtain ⟨y,h,-⟩ := exists_preimage_of_isPullback sq _ _ (e.trans u.flat_genericPoint.symm)
    exact hp ⟨y,h⟩
  obtain ⟨L,s,h⟩ := LineBundle.exists_cutsPrime reg ⟨_,hv⟩
  rw [WeilDiv.toPic_of_cutsPrime rx (cut_vertical f p hv h)]
  exact ⟨S.pic L,rfl⟩

public theorem vertical_pic_ext (sq : IsPullback j g f u) (e : S ⟶ X) (he : e ≫ f = 𝟙 _)
    {a b : X.Pic} (h : j.picMap a = j.picMap b) (h' : e.picMap a = e.picMap b) : a = b := by
  have z : a - b ∈ j.picMap.ker := by rw [AddMonoidHom.mem_ker,map_sub,h,sub_self]
  obtain ⟨c,hc⟩ := vertical_pic reg f sq z
  have w := congrArg e.picMap hc
  rw [picMap_picMap, he, id_picMap, AddMonoidHom.id_apply, map_sub, h', sub_self] at w
  apply sub_eq_zero.mp
  rw [← hc,w,map_zero]

end AlgebraicGeometry.Scheme.Hom
