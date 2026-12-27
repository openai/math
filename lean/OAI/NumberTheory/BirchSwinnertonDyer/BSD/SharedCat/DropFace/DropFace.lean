module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FaceCochain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Decomp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Direction
public import OAI.NumberTheory.BirchSwinnertonDyer.LongExact

/-!
# Dropping a vertex

Decompose a simplex into a simplex and a cube.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open _root_.CategoryTheory CategoryTheory Limits HomologicalComplex

namespace DropFace

variable {ι : Type*} [LinearOrder ι] {J K : Finset ι} {z : ι}
  (s : CubeFr.Slice J K z) (d : ℤ)

def low (h : K ⊆ J) : Cell.Embedding ((simplex K).offset d) ((simplex J).offset d) where
  e := OrderEmbedding.ofMapLEIff (simplexFaceMap h) (by intros; rfl)
  deg _ := rfl
  inc _ _ := rfl

lemma mem_range_low (h : K ⊆ J) (t : Faces J) :
    t ∈ Set.range (low d h) ↔ t.val ⊆ K := by
  constructor
  · rintro ⟨u,rfl⟩; exact u.2.1
  · intro ht; exact ⟨⟨_,ht,t.2.2⟩,rfl⟩

lemma lower_low (h : K ⊆ J) : (low d h).Lower :=
  (low d h).lower fun _ _ le hy =>
    (mem_range_low ..).mpr (Finset.Subset.trans le ((mem_range_low ..).mp hy))

abbrev upper (J : Finset ι) (z : ι) : Set (Faces J) := {t | z ∈ t.val}

lemma closed : ((simplex J).offset d).ClosedUpper (upper J z) :=
  Cell.closedUpper _ fun _ _ h ht => h ht


abbrev cell (J : Finset ι) (z : ι) :=
  ((simplex J).offset d).part (upper J z) (closed d).two

abbrev high (J : Finset ι) (z : ι) : Cell.Embedding (cell d J z) ((simplex J).offset d) :=
  Cell.partEmb _ _ _

lemma decomp : Cell.Decomp (low d s.subset) (high d J z) where
  lower := lower_low ..
  isCompl := by
    rw [high, Cell.range_partEmb]
    have : Set.range (low d s.subset) = (upper J z)ᶜ := by
      ext t
      rw [mem_range_low]
      refine ⟨fun h hz => s.notMem (h hz), fun hz => ?_⟩
      rw [← s.erase_eq]
      exact Finset.subset_erase.mpr ⟨t.property.1,hz⟩
    rw [this]; exact isCompl_compl.symm

def equiv : Subsets K ≃o upper J z where
  toFun t := ⟨⟨(s.top t).val,(s.top t).property,
    Finset.insert_nonempty _ _⟩,Finset.mem_insert_self _ _⟩
  invFun u := ⟨u.val.val.erase z,
    (Finset.erase_subset_erase z u.val.property.1).trans s.erase_eq.le⟩
  left_inv t := Subtype.ext (Finset.erase_insert (s.absent t))
  right_inv u := Subtype.ext (Subtype.ext (Finset.insert_erase u.property))
  map_rel_iff' {t t'} := by
    change insert z t.val ⊆ insert z t'.val ↔ t.val ⊆ t'.val
    refine ⟨fun h => ?_, Finset.insert_subset_insert z⟩
    simpa [s.absent] using Finset.erase_subset_erase z h


def relabel : Cell.Change (cubeFr K) (cell d J z) (1+d) where
  e := equiv s
  sign t := Cube.signUnit z t.val * (-1)^t.val.card
  deg t := by
    change (t.val.card:ℤ) + _ = (insert z t.val).card + d
    rw [Finset.card_insert_of_notMem (s.absent t)]; omega
  inc t u := by
    simp only [Units.val_mul, Cube.signUnit_val]
    rw [mul_right_comm (Cube.sign z t.val)]
    erw [← Cube.inc_insert_insert (s.absent t) (s.absent u)]
    change Cube.inc t.val u.val * _ = _
    by_cases h : Cube.inc t.val u.val = 0
    · simp [h]
    · obtain ⟨i,hi,e⟩ := Cube.inc_ne_zero.mp h
      rw [show u.val.card = t.val.card + 1 by rw [← e,Finset.card_insert_of_notMem hi]]
      erw [Units.val_pow_eq_pow_val (-1 : ℤˣ), Units.val_pow_eq_pow_val (-1 : ℤˣ), pow_succ]
      simp [mul_assoc]


def insertVertex (K : Finset ι) (z : ι) : Subsets K ⥤ Finset ι :=
  (show Monotone (fun t : Subsets K => insert z t.val)
    from fun _ _ h => Finset.insert_subset_insert _ h).functor

attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category* C] [Abelian C] (X : Finset ι ⥤ C)

abbrev ker (J : Finset ι) (z : ι) :=
  (cell d J z).cochain ((high d J z).pull (faceIncl J ⋙ X))

def incl : ker d X J z ⟶ (faceCochain d J).obj X :=
  (high d J z).incl _ (decomp s d).upper

lemma ses : IsSES (incl s d X) ((faceRes d s.subset).app X) :=
  (decomp s d).ses _

def iso : (cubeFr K).cochain (insertVertex K z ⋙ X) ≅ (ker d X J z)⟦1+d⟧ :=
  (relabel s d).cochainIso ((high d J z).pull (faceIncl J ⋙ X))

def homology (i j : ℤ) (h : i + (1+d) = j) :
    ((cubeFr K).cochain (insertVertex K z ⋙ X)).homology i ≅
      (ker d X J z).homology j :=
  (homologyFunctor C _ i).mapIso (iso s d X) ≪≫
    ((homologyFunctor C (.up ℤ) 0).shiftIso (1+d) i j (by omega)).app _


lemma induction {P : ∀ J, K ⊆ J → Prop}
    (base : P K le_rfl)
    (step : ∀ J L z (s : CubeFr.Slice J L z) (h : K ⊆ L),
      P L h → P J (h.trans s.subset))
    (h : K ⊆ J) : P J h := by
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    rcases eq_or_lt_of_le h with e | hlt
    · subst J; exact base
    obtain ⟨z,hz,hK⟩ := Finset.exists_of_ssubset hlt
    exact step _ _ _ (.erase hz) (Finset.subset_erase.mpr ⟨h,hK⟩)
      (ih _ (Finset.erase_ssubset hz) _)

lemma bounds (h : K ⊆ J) (i : ℤ)
    (hX : ∀ J' L z, J' ⊆ J → CubeFr.Slice J' L z → K ⊆ L →
      ∀ n : ℤ, n < L.card → ((cubeFr L).cochain (insertVertex L z ⋙ X)).ExactAt n) :
    (i ≤ K.card + d → Mono (homologyMap ((faceRes d h).app X) i)) ∧
      (i < K.card + d → Epi (homologyMap ((faceRes d h).app X) i)) := by
  induction h using induction with
  | base =>
    rw [faceRes_id, NatTrans.id_app, homologyMap_id]
    exact ⟨fun _ => inferInstance, fun _ => inferInstance⟩
  | step J L z s h ih =>
    specialize ih fun J' L' z' le => hX J' L' z' (le.trans s.subset)
    have ker_zero (j : ℤ) (hj : j ≤ K.card + d) : IsZero ((ker d X J z).homology j) := by
      have := Finset.card_le_card h
      exact ((exactAt_iff_isZero_homology _ _).mp
        (hX J L z le_rfl s h (j - (1+d)) (by omega))).of_iso
          (homology s d X _ _ (by omega)).symm
    rw [faceRes_trans d h s.subset, NatTrans.comp_app, homologyMap_comp]
    constructor
    · intro hi
      have := ih.1 hi
      have := (ses s d X).les.mono_g i (ker_zero _ hi)
      infer_instance
    · intro hi
      have := ih.2 hi
      have := (ses s d X).les.epi_g i (ker_zero _ (by omega))
      infer_instance

end DropFace
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
