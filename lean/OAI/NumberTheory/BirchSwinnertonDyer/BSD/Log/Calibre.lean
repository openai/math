module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.RelaxedStrict
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Budget.BudgetLight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.RankRaw
public import Mathlib.CategoryTheory.EpiMono

/-!
# From concrete gauges to tame matrices

Some utilities for working with strictness of virtual presentations.
For a light budget and concrete endpoints, modal goodness of an arrow
is equivalent to goodness in the ordinary tameness system. Even for
heavy budgets, one still has the forward direction.

We also give a criterion for relaxed strictness via two splittings:
a VP-level one and a raw tame one (not necessarily equal).
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Log

variable {I : Type} {R : Type*} [Ring R] {L : Plot R}
  {b : Budget I} {s : I → Subring R}

namespace Raw

variable {X Y : I → Raw R} {f : ∀ i, X i ⟶ Y i}

lemma goodObjs_iff (l : b.Light) :
    GoodObjs L b X ↔ (tameSys L).GoodObj b.u X := by
  rw [goodObj_iff]
  exact ⟨fun h => h.mono b.linLe_basic_u.le,
      fun h => h.mono l.basic_linLe.le⟩

lemma goodMaps_iff (l : b.Light)
    (hx : (tameSys L).GoodObj b.u X) (hy : (tameSys L).GoodObj b.u Y) :
    GoodMaps L b f ↔ (tameSys L).GoodMap b.u f := by
  rw [goodMap_iff hx hy]
  exact ⟨fun h => h.mono b.linLe_basic_u.le,fun h => h.mono l.basic_linLe.le⟩

end Raw

namespace VP

variable {X Y : VP L b s}
variable {f : ∀ i, X.raw i ⟶ Y.raw i}

lemma RelaxedStrict.goodObj (hx : X.RelaxedStrict) :
    (Raw.tameSys L).GoodObj b.u X.raw :=
  hx.good.mono b.linLe_basic_u.le

lemma IsConcrete.goodObj (hx : X.IsConcrete) :
    (Raw.tameSys L).GoodObj b.u X.raw :=
  hx.relaxedStrict.goodObj

lemma Good.goodMap (h : Good X Y f) (hx : X.IsConcrete) (hy : Y.IsConcrete) :
    (Raw.tameSys L).GoodMap b.u f :=
  Raw.goodMap (((good_iff_relaxedStrict hx.relaxedStrict hy.relaxedStrict f).mp h).mono
    b.linLe_basic_u.le)

lemma good_iff_goodMap (l : b.Light) (hx : X.IsConcrete) (hy : Y.IsConcrete) :
    Good X Y f ↔ (Raw.tameSys L).GoodMap b.u f :=
  (good_iff_relaxedStrict hx.relaxedStrict hy.relaxedStrict f).trans
    (Raw.goodMaps_iff l hx.goodObj hy.goodObj)

lemma RelaxedStrict.of_split (f : X ⟶ Y) (h : IsSplitMono f)
    (hy : Y.RelaxedStrict)
    (hf : L.Good b (matrices f.raw))
    (g : ∀ i, Y.raw i ⟶ X.raw i)
    (hg : L.Good b (matrices g))
    (e : ∀ i, f.raw i ≫ g i = 𝟙 _) :
    X.RelaxedStrict := by
  obtain ⟨p,hp⟩ := X.has
  change X.Licensed p at hp
  obtain ⟨⟨k⟩⟩ := h
  apply Compatible.test hp
  · have i : L.Good b (present (tautFam X.raw) (tautFam Y.raw) f.raw) := by
      rw [present_taut]
      exact hf
    have j := (good_iff_compatible hy hp.compatible _).mp k.retraction.good
    have q : (fun i => f.raw i ≫ k.retraction.raw i) = fun i => 𝟙 (X.raw i) :=
      congrArg Hom.raw k.id
    rw [← q]
    exact chart_join i j
  · have i := (good_iff_compatible hp.compatible hy _).mp f.good
    have j : L.Good b (present (tautFam Y.raw) (tautFam X.raw) g) := by
      rw [present_taut]
      exact hg
    simpa only [e] using chart_join i j


private lemma eq_good (x y : I → Raw R) (e : ∀ i, x i = y i)
    (h : L.Good b (pmatrix x)) :
    L.Good b (matrices (fun i => eqToHom (e i))) ∧
    L.Good b (matrices (fun i => eqToHom (e i).symm)) := by
  cases funext e
  exact ⟨h,h⟩

lemma RelaxedStrict.transfer (hx : X.RelaxedStrict) (f : X ⟶ Y)
    (h : IsIso f) (e : ∀ i, X.raw i = Y.raw i)
    (hf : ∀ i, f.raw i = eqToHom (e i)) :
    Y.RelaxedStrict := by
  have c (i) : (inv f).raw i ≫ eqToHom (e i) = 𝟙 _ := by
    rw [← hf]
    exact congrArg (fun g => Hom.raw g i) (IsIso.inv_hom_id f)
  have eq : (inv f).raw = fun i => eqToHom (e i).symm := by
    funext i
    rw [← cancel_mono (eqToHom (e i)),c,eqToHom_trans]
    rfl
  obtain ⟨a,d⟩ := eq_good _ _ e hx.good
  exact RelaxedStrict.of_split (inv f) inferInstance hx (eq.symm ▸ d) _ a c

end VP

end BSD.Log

end OAI.NumberTheory.BirchSwinnertonDyer
