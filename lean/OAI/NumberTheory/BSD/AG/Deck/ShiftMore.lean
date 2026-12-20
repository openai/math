module
public import OAI.NumberTheory.BSD.AG.Deck.Shift
public import OAI.NumberTheory.BSD.AG.Metric.PointAPI
import OAI.NumberTheory.BSD.AG.Stage.Basic
import OAI.NumberTheory.ShaFiniteness.Green.Height

/-!
# More on shifts
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG.stage

set_option autoImplicit false

open RankCircuits.EC (Geo Pt)
open ShaFiniteness (Amb Defined)

variable (E : Geo) (F : Amb) {I J : Scope} (T : Axis → Pt)

theorem resize_comp_shift (h : J ⊆ I) :
    (resize E F false I J).comp (shift E F I T) =
      (shift E F J T).comp (resize E F false I J) := by
  refine Hom.ext _ _ fun p => ext_false rfl fun i hi => ?_
  rw [Hom.comp_apply, coord_resize hi, coord_shift _ _ _ _ (h hi), Hom.comp_apply,
    coord_shift _ _ _ _ hi, coord_resize hi, resize_fst]

variable {T}

theorem defined_alg (E : Geo) {k : ℕ} (hk : k ≠ 0) {t : Pt} (ht : k • t = 0) :
    t ∈ Defined E ShaFiniteness.alg :=
  ShaFiniteness.algebraic_of_tors E (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨k,Nat.pos_of_ne_zero hk,ht⟩)

theorem shift_comp_alg (J : Scope) {T' : Axis → Pt} {k : ℕ} (hk : k ≠ 0)
    (ht : k • T = 0) (ht' : k • T' = 0) :
    (shift E ShaFiniteness.alg J T').comp (shift E ShaFiniteness.alg J T) = shift E ShaFiniteness.alg J (T + T') :=
  shift_comp (fun i _ => defined_alg _ hk (congrFun ht i))
    (fun i _ => defined_alg _ hk (congrFun ht' i))

variable {E F}

private theorem ofPtAt_incl [Curve.PtAPI] {K : Amb} (h : F ≤ K) {t : Pt}
    (ht : t ∈ Defined E F) :
    (Curve E).map (S := LR.of K) (IntermediateField.inclusion h).toRingHom
      (Curve.ofPtAt E F t) = Curve.ofPtAt E K t := by
  let q := (Curve E).map (S := LR.of K) (IntermediateField.inclusion h).toRingHom
      (Curve.ofPtAt E F t)
  have hq : test q K.val.toRingHom = Curve.ofPt E t := by
    rw [← Curve.test_ofPtAt ht]
    exact ((Curve E).map_comp (R := LR.of F) (S := LR.of K) (T := LR.of ℂ)
      K.val.toRingHom (IntermediateField.inclusion h).toRingHom (Curve.ofPtAt E F t)).symm
  have := Curve.ofPtAt_toPt E K q
  rw [hq, Curve.toPt_ofPt] at this
  exact this.symm

theorem inclusion_comp_shift [Curve.PtAPI] {K : Amb} (h : F ≤ K)
    (ht : ∀ i ∈ J, T i ∈ Defined (i.color.geo E) F) :
    («change» E (IntermediateField.inclusion h).toRingHom false J).comp (shift E K J T) =
      (shift E F J T).comp («change» E (IntermediateField.inclusion h).toRingHom false J) := by
  refine Hom.ext _ _ fun x => Prod.ext rfl (funext fun i => ?_)
  rw [Hom.comp_apply, change_apply, Hom.comp_apply, shift_snd, shift_snd, change_apply,
    ← ofPtAt_incl h (ht _ i.property), ← Space.map_comp]

end OAI.NumberTheory.BSD.AG.stage
