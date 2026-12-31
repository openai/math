module

public import OAI.NumberTheory.Langlands.AG.QC.Linear
public import OAI.NumberTheory.Langlands.AG.QC.SmallSupport
public import OAI.NumberTheory.Langlands.AG.ExactBasic
public import OAI.NumberTheory.Langlands.AG.MorphismsDefs
import OAI.NumberTheory.Langlands.AG.QC.Abelian
import OAI.NumberTheory.Langlands.FiniteDesc
import Mathlib.RingTheory.Finiteness.Finsupp
import OAI.NumberTheory.Langlands.AG.SpaceBase

/-!
# Finiteness and support in short exact sequences
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Space

namespace QC

variable {k : Type} [CommRing k] {X : Space k}
variable {M N P : QC X}

/-- Every affine chart is noetherian. -/
def NoethCharts (X : Space k) : Prop :=
  ∀ ⦃A⦄ (x : X A), IsChart x → IsNoetherianRing A

lemma noethCharts_of_finiteType [IsNoetherianRing k]
    (h : LocallyFiniteType (toPt X)) : NoethCharts X := by
  intro A x hx
  have sq : IsPullback (𝟙 X) (toPt X ≫ (ptIso k).hom) (toPt X) (ptIso k).inv :=
    .of_horiz_isIso ⟨rfl⟩
  have : Algebra.FiniteType k A := RingHom.finiteType_algebraMap.mp (h.charts sq x hx)
  exact Algebra.FiniteType.isNoetherianRing k A

lemma zero_obj_subsingleton (h : IsZero M) {A} (x : X A) : Subsingleton (M.obj x) := by
  have e : 𝟙 M = 0 := h.eq_of_src _ _
  have l (m : M.obj x) : m = 0 := congrArg (fun f => f.app x m) e
  exact ⟨fun a b => (l a).trans (l b).symm⟩

lemma isZero_of_subsingleton (h : ∀ ⦃A⦄ (x : X A), Subsingleton (M.obj x)) : IsZero M := by
  rw [IsZero.iff_id_eq_zero]
  exact hom_ext (fun _ x _ => (h x).allEq _ _)

lemma IsFinite.zero (h : IsZero M) : M.IsFinite := by
  intro A x
  have := zero_obj_subsingleton h x
  infer_instance

lemma IsFinite.eq_empty (hm : M.IsFinite) : M.smallSupport = ∅ ↔ IsZero M := by
  constructor
  · intro e
    exact isZero_of_subsingleton fun _ x =>
      (hm.subsingleton_iff x).mpr (by rw [e]; exact fun _ h => h)
  · intro h
    apply Set.eq_empty_of_forall_notMem
    intro t
    induction t with
    | point A x p => exact (hm.subsingleton_iff x).mp (zero_obj_subsingleton h x) p

lemma IsFinite.quotient (hm : M.IsFinite) (f : M ⟶ N) [Epi f] : N.IsFinite := by
  intro A x
  have := hm x
  exact Module.Finite.of_surjective (f.appL x) (surjective_of_epi f x)

lemma smallSupport_quotient (f : M ⟶ N) [Epi f] : N.smallSupport ⊆ M.smallSupport := by
  intro t
  induction t using Pt.inductionField with
  | point _ x =>
    rw [smallSupport_field, smallSupport_field]
    rintro ⟨a,b,h⟩
    obtain ⟨a,rfl⟩ := surjective_of_epi f x a
    obtain ⟨b,rfl⟩ := surjective_of_epi f x b
    exact ⟨a,b,fun e => h (congrArg _ e)⟩

variable [IsScheme X] {f : M ⟶ N} {g : N ⟶ P}

lemma IsFinite.subobject (hn : N.IsFinite) (h : NoethCharts X) (f : M ⟶ N) [Mono f] :
    M.IsFinite := by
  apply isFinite_of_chart
  intro A x hx
  have := h x hx
  have := hn x
  exact Module.Finite.of_injective (f.appL x) ((mono_iff_chart f).mp inferInstance x hx)

lemma IsFinite.extension (hs : SEPair f g) (hm : M.IsFinite) (hp : P.IsFinite) :
    N.IsFinite := by
  apply isFinite_of_chart
  intro A x hx
  have := hm x
  have := hp x
  obtain ⟨-,e,h⟩ := (shortExact_iff_chart _).mp hs.shortExact x hx
  exact Module.Finite.of_exact (f := f.appL x) (g := g.appL x) e h

lemma smallSupport_subobject (f : M ⟶ N) [Mono f] (hm : M.IsFinite) (hn : N.IsFinite) :
    M.smallSupport ⊆ N.smallSupport := by
  intro t
  obtain ⟨A,x,hx,p,rfl⟩ := IsScheme.exists_chart t
  rw [← Set.mem_preimage, ← Set.mem_preimage, hm.smallSupport, hn.smallSupport]
  exact fun h => Module.support_subset_of_injective (f.appL x)
    ((mono_iff_chart f).mp inferInstance x hx) h

lemma smallSupport_extension (hs : SEPair f g) (hm : M.IsFinite) (hp : P.IsFinite) :
    N.smallSupport = M.smallSupport ∪ P.smallSupport := by
  have hn := IsFinite.extension hs hm hp
  ext t
  obtain ⟨A,x,hx,p,rfl⟩ := IsScheme.exists_chart t
  obtain ⟨i,e,h⟩ := (shortExact_iff_chart _).mp hs.shortExact x hx
  rw [← Set.mem_preimage, ← Set.mem_preimage, Set.preimage_union,
    hn.smallSupport, hm.smallSupport, hp.smallSupport,
    Module.support_of_exact (f := f.appL x) (g := g.appL x) e i h]

end QC
end OAI.NumberTheory.Langlands.AG
