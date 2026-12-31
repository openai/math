module

public import OAI.NumberTheory.Langlands.AG.WP.Aff
public import OAI.NumberTheory.Langlands.AG.WP.Arrow.ArrowIso
public import OAI.NumberTheory.Langlands.AG.QC.QCLocus

import OAI.NumberTheory.Langlands.SpacePullback
import OAI.NumberTheory.Langlands.AG.SpaceOpen

/-! # Off-axis open WP chart -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.WP
open Space
variable {k : Type} [CommRing k] {X Y : Space k} {I : Type}
  (w : Weights I) {E : I → QC X} {F : I → QC Y} {f : X ⟶ Y} {A : CommAlgCat.{0} k}

/-- Open where each block is nonvanishing. -/
def off (E : I → QC X) : Subsp (aff E) :=
  (aff E).onSet (⋂ i, QC.surjLocus (affV E i))

private lemma fin : (QC.unit X).IsFinite :=
  fun {A} _ => inferInstanceAs (Module.Finite A A)

lemma mem_off (p : aff E A) :
    (off E).mem p ↔ ∀ i, Function.Surjective (p.val.2.v i) :=
  (forall_congr' (fun _ => Set.mem_iInter)).trans
    (forall_comm.trans (forall_congr' fun i => (fin.surj_iff (affV E i) p).symm))

variable [Finite I]

lemma openImm_off (E : I → QC X) : OpenImm (off E).ι :=
  openImm_onSet (isOpen_iInter_of_finite (fun _ => fin.isOpen_surjLocus _))

def offι (E : I → QC X) : (off E).space ⟶ space w E :=
  (off E).ι ≫ affι w E

lemma openImm_offι (E : I → QC X) : OpenImm (offι w E) :=
  (openImm_off E).comp (openImm_affι w E)

namespace Arrow

variable (m : Arrow f E F)

/-- Restriction of the map to aff. -/
def affMap : aff E ⟶ aff F :=
  Pivot.u.slice.lift (Pivot.u.slice.ι ≫ m.coneMap w) fun p => p.property

lemma affMap_affι :
    m.affMap w ≫ affι w F = affι w E ≫ m.map w :=
  hom_ext fun _ p => (m.map_pt w (Pivot.u.slice_le w p.property)).symm

lemma preimage_boundary :
    (boundary w F).away.preimage (m.map w) = (boundary w E).away := by
  rw [← QC.Sec.away_pull _ (line w F).isLine.isBundle,← m.lineIso_boundary]
  unfold QC.Sec.away
  erw [QC.Sec.nonvanishing_map_iso]
  rfl

lemma aff_pb :
    IsPullback (m.affMap w) (affι w E) (affι w F) (m.map w) := by
  refine isPullback_of_app (m.affMap_affι w)
    (fun {_ _ _} _ g => (mono_iff_injective (affι w E)).mp inferInstance _ g) ?_
  intro A q p h
  have hp : (boundary w E).away.mem p := by
    rw [← m.preimage_boundary]
    exact (mem_affι w _).mpr ⟨q,h⟩
  obtain ⟨a,rfl⟩ := (mem_affι w _).mp hp
  exact ⟨a, (mono_iff_injective (affι w F)).mp inferInstance A
    ((congrArg (·.app a) (m.affMap_affι w)).trans h.symm), rfl⟩

variable {a : ∀ i, (QC.pull f).obj (F i) ⟶ E i} (h : ∀ i, QC.Surjective (a i))

omit [Finite I] in
lemma aff_linear (p : aff E A) (i v) :
    (((linear h).affMap w).app p).val.2.v i v = p.val.2.v i ((a i).app _ v) :=
  linear_vec w h p.val.2 i v

omit [Finite I] in
lemma mem_off_affMap (p : aff E A) :
    (off F).mem (((linear h).affMap w).app p) ↔ (off E).mem p := by
  rw [mem_off,mem_off]
  refine forall_congr' fun i => ?_
  rw [Function.Surjective]
  simp_rw [aff_linear]
  refine forall_congr' fun c => ?_
  exact ((h i _).exists (p := fun b => p.val.2.v i b = c)).symm

def offMap : (off E).space ⟶ (off F).space :=
  (off F).lift ((off E).ι ≫ (linear h).affMap w)
    fun p => (mem_off_affMap w h _).mpr p.property

omit [Finite I] in
lemma off_aff_pb :
    IsPullback (offMap w h) (off E).ι (off F).ι ((linear h).affMap w) :=
  isPullback_of_app rfl (fun {_ _ _} _ => Subtype.ext) fun {_} q p e =>
    ⟨⟨p,(mem_off_affMap w h _).mp (e ▸ q.property)⟩, Subtype.ext e.symm,rfl⟩

lemma off_pb :
    IsPullback (offMap w h) (offι w E) (offι w F) ((linear h).map w) :=
  (off_aff_pb w h).paste_vert ((linear h).aff_pb w)

end Arrow
end OAI.NumberTheory.Langlands.AG.WP
