module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Seal
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.Down
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.CommSq.HCart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Fastens
import OAI.NumberTheory.BirchSwinnertonDyer.FMExact
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull

/-!
# Docking global and Laurent slots
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category
open SharedCat FM Local
open Subobject _root_.CochainComplex CochainComplex

variable {C : Type*} [Category* C] [Abelian C]

lemma ses_iff_ap {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    IsSES f g ↔ Function.Injective (ap f) ∧ Function.Exact (ap f) (ap g) ∧
      Function.Surjective (ap g) := by
  constructor
  · intro h
    exact ⟨(FM.mono_iff_injective _).mp h.mono,
      (exact_iff_function_exact _).mp h.exact, (FM.epi_iff_surjective _).mp h.epi⟩
  · rintro ⟨h, k, l⟩
    exact {
      zero := ap_ext fun x => by rw [ap_comp, ap_zero, k]; exact ⟨x, rfl⟩
      exact := (exact_iff_function_exact _).mpr k
      mono := (FM.mono_iff_injective _).mpr h
      epi := (FM.epi_iff_surjective _).mpr l }

namespace Seal
variable [HasLimitsOfShape ℕᵒᵖ C] {p : Nat.Primes}
  {H G B R : CochainComplex C ℤ}
  {U : ∀ i, Slot p (H.X i)}
  {c t : ℝ} (s : Seal H U R c t)
  (g : G ⟶ H) (j : G ⟶ B)

/-- Globals landing in the net. -/
abbrev XN := (s.net_sub.pull g).complex
abbrev globals : s.XN g ⟶ G := (s.net_sub.pull g).ι

def localize : s.XN g ⟶ s.netC :=
  (s.net_sub.pull g).restrict s.net_sub g (fun i => by
    refine FM.le_iff.mpr fun {y} hy => ?_
    obtain ⟨x, hx, rfl⟩ := (mem_push ..).mp hy
    exact (mem_pull ..).mp hx)

@[reassoc] lemma localize_ι :
    s.localize g ≫ s.net_sub.ι = s.globals g ≫ g :=
  (s.net_sub.pull g).restrict_ι ..

lemma ap_localize (i : ℤ) (x) :
    ap (s.net i).arrow (ap ((s.localize g).f i) x) =
      ap (g.f i) (ap ((s.globals g).f i) x) := by
  simpa using! ap_congr (HomologicalComplex.congr_hom (s.localize_ι g) i) x

lemma ap_globals (i : ℤ) (y) :
    (∃ x, ap ((s.globals g).f i) x = y) ↔ ap (g.f i) y ∈ s.net i :=
  mem_iff.symm.trans (mem_pull ..)

/-- Excision for the net. -/
def Covers : Prop := Epi (g ≫ s.net_sub.π)

lemma covers_of_patch (a : ℝ) (ha : ∀ i, (U i).U a 0 ≤ s.net i)
    (P : ∀ i, Patch (U i) (g.f i)) :
    s.Covers g := by
  unfold Covers
  apply HomologicalComplex.epi_of_epi_f
  intro i
  change Epi (g.f i ≫ (s.net i).proj)
  rw [FM.epi_iff_surjective]
  intro z
  obtain ⟨y, rfl⟩ := surjective_ap (s.net i).proj z
  obtain ⟨x, hx⟩ := (FM.epi_iff_surjective _).mp ((P i).epi a 0) (ap ((U i).U a 0).proj y)
  rw [ap_comp, ← sub_eq_zero, ← map_sub, ap_proj_eq_zero] at hx
  refine ⟨x, ?_⟩
  rw [ap_comp, ← sub_eq_zero, ← map_sub, ap_proj_eq_zero]
  exact mem_of_le (ha i) hx

lemma square : CommSq (down.map (s.localize g)) (down.map (s.globals g))
    (down.map s.net_sub.ι) (down.map g) :=
  ⟨by rw [← Functor.map_comp, ← Functor.map_comp, s.localize_ι]⟩

section
variable {s g}

lemma Covers.ses (h : s.Covers g) :
    IsSES (s.globals g) (g ≫ s.net_sub.π) := by
  let : Epi (g ≫ s.net_sub.π) := h
  refine .of_f fun i => (ses_iff_ap ..).mpr
    ⟨injective_ap _, fun y => ?_, surjective_ap _⟩
  rw [Set.mem_range, s.ap_globals, HomologicalComplex.comp_f, ap_comp]
  exact ap_proj_eq_zero

lemma Covers.hCart (h : s.Covers g) : (s.square g).HCart := by
  rw [← CommSq.hCart_flip_iff]
  exact ((s.square g).flip.hCart_iff_cokernel (𝟙 _)
    (down.isSES_map h.ses)
    (down.isSES_map s.net_sub.isSES)
    (by rw [comp_id, Functor.map_comp])).mpr inferInstance
end

def entry : down.obj (s.XN g) ⟶ down.obj B ⊞ down.obj s.MC :=
  biprod.lift (down.map (s.globals g) ≫ down.map j)
    (down.map (s.localize g) ≫ down.map s.cross)

@[reassoc] lemma entry_fst :
    s.entry g j ≫ biprod.fst = down.map (s.globals g) ≫ down.map j :=
  biprod.lift_fst ..

@[reassoc] lemma entry_snd :
    s.entry g j ≫ biprod.snd = down.map (s.localize g) ≫ down.map s.cross :=
  biprod.lift_snd ..

/-- Integral complex via excision at the net. -/
abbrev KX := mappingFiber (s.entry g j)

abbrev iX : s.XN g ⟶ B := s.globals g ≫ j
abbrev toM : s.XN g ⟶ s.MC := s.localize g ≫ s.cross

variable (l : ℝ) (i : ℤ) (P : Patch (U i) (g.f i))

lemma emb_factors : (pull (g.f i) (s.net i)).Factors (P.emb l) :=
  image_le_iff.mp (by rw [P.range]; exact pull_mono _ (s.le_all l i))

def boarding : P.X l ⟶ (s.XN g).X i :=
  factorThru _ _ (s.emb_factors g l i P)

@[reassoc] lemma boarding_globals :
    s.boarding g l i P ≫ (s.globals g).f i = P.emb l :=
  factorThru_arrow ..

lemma moors : Fastens (P.loc l) (s.boarding g l i P) (s.set l i) ((s.localize g).f i) := by
  let V := (U i).U l 0
  have sq (z v) : ap ((s.localize g).f i) z = ap (s.set l i) v ↔
      ap (g.f i) (ap ((s.globals g).f i) z) = ap V.arrow v := by
    rw [← (injective_ap (s.net i).arrow).eq_iff, s.ap_localize, Buoy.set, ap_ofLE]
  constructor
  · refine ap_ext fun x => ?_
    rw [ap_comp, ap_comp, sq]
    dsimp only [V]
    rw [← ap_comp, ← ap_comp, s.boarding_globals_assoc, ← ap_comp (P.loc l), P.loc_arrow]
  · intro z v e
    rw [sq] at e
    obtain ⟨x, hx⟩ : ∃ x, ap (P.emb l) x = ap ((s.globals g).f i) z := by
      rw [← mem_imageSubobject, P.range, mem_pull, e]
      exact arrow_mem ..
    exact ⟨x, injective_ap ((s.globals g).f i) (by rw [← ap_comp, s.boarding_globals, hx]),
      injective_ap ((U i).U l 0).arrow (by rw [← ap_comp, P.loc_arrow, ap_comp, hx, e])⟩

  · intro n
    obtain ⟨x, hx⟩ := (FM.epi_iff_surjective _).mp (P.epi l 0)
      (ap V.proj (ap (s.net i).arrow n))
    replace hx := hx.symm
    rw [ap_comp, ← sub_eq_zero, ← map_sub, ap_proj_eq_zero] at hx
    obtain ⟨z, rfl⟩ := (s.ap_globals ..).mpr (by
      simpa using (s.net i).sub_mem (arrow_mem _ n) (mem_of_le (s.le_all l i) hx))
    obtain ⟨v, hv⟩ := mem_iff.mp hx
    exact ⟨v, z, injective_ap (s.net i).arrow (by
      rw [map_add, s.ap_localize, Buoy.set, ap_ofLE, hv, sub_add_cancel])⟩

end Seal
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing
