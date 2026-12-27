module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.CubeEnds
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Removals
public import Mathlib.CategoryTheory.Abelian.Basic

/-!
# The last face

Reading classes from the top term. For cubes: the universal map
killing incoming faces. With removals, it splits; the ordered
residual projects onto the resulting summand.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.P4.Sharp
open SharedCat

open HomologicalComplex Category Preadditive

variable {C : Type*} [Category* C] [Abelian C]

section
variable {K L : CochainComplex C ℤ} {n : ℤ}

lemma top_iso (k : K.IsStrictlyLE n) : IsIso (K.homologyι n) :=
  K.isIso_homologyι n (n + 1) (by simp) ((K.isZero_of_isStrictlyLE n (n + 1)).eq_of_tgt ..)

def topClass (k : K.IsStrictlyLE n) : K.X n ⟶ K.homology n :=
  have := top_iso k
  K.pOpcycles _ ≫ inv (K.homologyι n)

instance (k : K.IsStrictlyLE n) : Epi (topClass k) := by
  have := top_iso k
  unfold topClass
  infer_instance

lemma d_topClass (k : K.IsStrictlyLE n) (i : ℤ) :
    K.d i n ≫ topClass k = 0 := by
  have := top_iso k
  unfold topClass
  simp

lemma topClass_desc (k : K.IsStrictlyLE n) {Z : C} (f : K.X n ⟶ Z)
    (h : K.d (n - 1) n ≫ f = 0) :
    ∃ g : K.homology n ⟶ Z, topClass k ≫ g = f := by
  have := top_iso k
  exact ⟨K.homologyι n ≫ K.descOpcycles f _ (by simp) h, by simp [topClass]⟩

@[reassoc]
lemma topClass_map (k : K.IsStrictlyLE n) (l : L.IsStrictlyLE n) (f : K ⟶ L) :
    topClass k ≫ homologyMap f n = f.f n ≫ topClass l := by
  have := top_iso k
  have := top_iso l
  rw [← cancel_mono (L.homologyι n), assoc, homologyι_naturality]
  simp [topClass]

end

variable {ι : Type} [LinearOrder ι] {J : Finset ι}
attribute [local instance] Abelian.hasFiniteBiproducts

abbrev peak (J : Finset ι) : Subsets J := ⟨J, le_rfl⟩

variable (X : Subsets J ⥤ C)

abbrev crest := ((cubeFr J).cochain X).homology J.card

def crown : X.obj (peak J) ⟶ crest X :=
  (cubeFr J).ι X _ _ ≫ topClass (CubeFr.isStrictlyLE J X)

instance : Epi (crown X) := by
  have := (CubeFr.solo_self J).isIso_ι X
  unfold crown
  infer_instance

@[reassoc]
lemma crown_map {X Y : Subsets J ⥤ C} (f : X ⟶ Y) :
    crown X ≫ homologyMap ((cubeFr J).cochainMap f) J.card =
      f.app (peak J) ≫ crown Y := by
  rw [crown, crown, assoc, topClass_map _ (CubeFr.isStrictlyLE J Y)]
  rw [Cell.ι_cochainMap_assoc]

lemma face_crown {i : ι} {s : Subsets J} (h : AddsFr i s (peak J)) :
    X.map h.hom ≫ crown X = 0 := by
  have w := (CubeFr.solo_self J).ι_d X (j := s) rfl ((cubeFr J).step h.inc_ne)
  have e : Cube.sign i s • (X.map h.hom ≫ crown X) = 0 := by
    rw [← zsmul_comp, ← h.inc, crown]
    change ((cubeFr J).inc s _ • X.map (homOfLE h.le)) ≫ _ = _
    rw [← Cell.edge_of_le _ X h.le, ← assoc, ← w, assoc, d_topClass, comp_zero]
  have t := congrArg (Cube.sign i s • ·) e
  simpa [smul_smul, Cube.sign, ← mul_pow] using t

lemma crown_desc {Z : C} (f : X.obj (peak J) ⟶ Z)
    (k : ∀ ⦃i s⦄ (h : AddsFr i s (peak J)), X.map h.hom ≫ f = 0) :
    ∃ g : crest X ⟶ Z, crown X ≫ g = f := by
  obtain ⟨g, w⟩ := topClass_desc (CubeFr.isStrictlyLE J X)
    ((cubeFr J).π X _ (peak J) ≫ f) (by
      apply Cell.ι_ext
      intro s hs
      rw [comp_zero, Cell.ι_d_π_assoc _ X hs _ (by omega),
        Cell.edge_of_le _ _ (show s ≤ peak J from s.property)]
      by_cases d : (cubeFr J).inc s (peak J) = 0
      · rw [d, zero_smul, zero_comp]
      · obtain ⟨i, h⟩ := cubeFr_inc_ne_zero.mp d
        rw [zsmul_comp, k h, smul_zero])
  exact ⟨g, by rw [crown, assoc, w, Cell.ι_π_assoc _ _ (CubeFr.solo_self J).deg]⟩

variable {X}

abbrev projector (r : Removals X) : X.obj (peak J) ⟶ X.obj (peak J) :=
  (r.residual J.toList).app (peak J)

/-- Splitting the top-face quotient, by the residual projector. -/
lemma crown_section (r : Removals X) :
    ∃ s : crest X ⟶ X.obj (peak J), crown X ≫ s = projector r ∧ s ≫ crown X = 𝟙 _ := by
  obtain ⟨s, e⟩ := crown_desc X (projector r) fun _ _ h =>
    r.map_residual_eq_zero (Finset.mem_toList.mpr h.mem_base) h.notMem _
  refine ⟨s, e, (cancel_epi (crown X)).mp ?_⟩
  rw [← assoc, e, comp_id]
  exact r.residual_comp (fun _ h => Finset.mem_toList.mp h) _ (fun _ _ _ => face_crown X)

omit [LinearOrder ι]

/-- A sufficient criterion for surviving the residual. -/
lemma fixed (r : Removals X) {Z : C} (f : Z ⟶ X.obj (peak J))
    (k : ∀ ⦃i s⦄ (h : AddsFr i s (peak J)), f ≫ r.r h = 0) :
    f ≫ projector r = f := by
  suffices ∀ l : List ι, (∀ i ∈ l, i ∈ J) → f ≫ (r.residual l).app _ = f from
    this J.toList (fun _ h => Finset.mem_toList.mp h)
  intro l hl
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨s, h⟩ := AddsFr.of_mem (t := peak J) (hl i List.mem_cons_self)
    rw [r.residual_step h, comp_sub, ← assoc, k, zero_comp, sub_zero]
    exact ih fun j hj => hl j (List.mem_cons_of_mem _ hj)

omit [Abelian C] in
lemma wall_split (r : Removals X) {s t : Subsets J} (h : s ≤ t) :
    ∃ f, X.map (homOfLE h) ≫ f = 𝟙 _ := by
  induction m : t.val.card using Nat.strong_induction_on generalizing t with
  | h n ih =>
    rcases eq_or_lt_of_le h with e | lt
    · subst t; exact ⟨𝟙 _, by simp⟩
    obtain ⟨i, hi, ni⟩ := Finset.exists_of_ssubset (show s.val ⊂ t.val from lt)
    obtain ⟨u, edge⟩ := AddsFr.of_mem hi
    have g := edge.le_src h ni
    have gut : u.val ⊂ t.val := ⟨edge.le, fun k => edge.notMem (k hi)⟩
    obtain ⟨f, hf⟩ := ih _ ((Finset.card_lt_card gut).trans_eq m) g rfl
    refine ⟨r.r edge ≫ f, ?_⟩
    rw [show homOfLE h = homOfLE g ≫ edge.hom from Subsingleton.elim ..,
      X.map_comp, assoc, r.retract_assoc, hf]

end BSD.P4.Sharp

end OAI.NumberTheory.BirchSwinnertonDyer
