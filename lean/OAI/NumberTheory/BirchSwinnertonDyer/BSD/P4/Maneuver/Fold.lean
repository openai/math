module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Maneuver.Glue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Maneuver.Factors

/-!
# Refold two chain representatives in components

This step cancels the common even shift.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Maneuver

open BSD.SharedCat _root_.CategoryTheory CategoryTheory Category Limits _root_.HomologicalComplex HomologicalComplex Preadditive BiAdd

attribute [local instance] Abelian.hasFiniteBiproducts

set_option backward.isDefEq.respectTransparency false
section

variable {A : Type*} [Category* A] [Preadditive A] {d : ℤ}

/-- Place d higher. -/
abbrev loft (d : ℤ) : CochainComplex A ℤ ⥤ CochainComplex A ℤ :=
  shiftFunctor _ (-d)

lemma loft_d (X : CochainComplex A ℤ) (e : Even d) (n m) :
    ((loft d).obj X).d n m = X.d (n + -d) (m + -d) := by
  change (-d).negOnePow • _ = _
  rw [Int.negOnePow_even _ e.neg, one_smul]

lemma reflect_loft {X Y : CochainComplex A ℤ} {f g : X ⟶ Y}
    (h : Homotopy ((loft d).map f) ((loft d).map g)) :
    Nonempty (Homotopy f g) := by
  let e := shiftFunctorCompIsoId (CochainComplex A ℤ) (-d) d (neg_add_cancel d)
  have k := ((h.shift d).compRight (e.hom.app Y)).compLeft (e.inv.app X)
  rw [← Functor.comp_map, ← Functor.comp_map, e.hom.naturality, e.hom.naturality] at k
  simpa using Nonempty.intro k

end

variable {B A C D E J : Type*} [Category* B] [Category* A] [Category* C]
  [Category* D] [Category* E] [Category* J] [Abelian B] [Abelian A]
  [Abelian C] [Abelian D] [Abelian E] [Abelian J]
  {F : BiAdd B A D} {G : BiAdd A C E} {H : BiAdd D C J}
  {K : BiAdd B E J}
  {X : CochainComplex B ℤ} {N : CochainComplex A ℤ} {V : CochainComplex C ℤ}
  {U : CochainComplex D ℤ} {W : CochainComplex E ℤ}
  [CochainLower X] [CochainLower N] [CochainLower V]
  {d : ℤ}

def takeδ (N : CochainComplex A ℤ) (d n : ℤ) :
    N.X (d-(n+1)) ⟶ N.X (d-n) :=
  (n.negOnePow : ℤ) • N.d (d-(n+1)) (d-n)

def takeη (d : ℤ) (f : U ⟶ F.box X N) (n : ℤ) :
    U.X d ⟶ F.obj (X.X n) (N.X (d-n)) :=
  f.f d ≫ F.boxπ X N n (d-n) d (by omega)

def takeE (d : ℤ) (g : G.box N V ⟶ W) (n : ℤ) :
    G.obj (N.X (d-n)) (V.X n) ⟶ W.X d :=
  G.boxι N V (d-n) n d (by omega) ≫ g.f d

lemma takeη_comm (hu : Thin U d) (f : U ⟶ F.box X N) (n) :
    takeη d f n ≫ F.map (X.d n (n+1)) (𝟙 _) =
      takeη d f (n+1) ≫ F.map (𝟙 _) (takeδ N d n) := by
  have k := f.comm d (d+1)
  rw [hu.d, zero_comp] at k
  have a := k =≫ F.boxπ X N (n+1) (d-n) (d+1) (by omega)
  rw [assoc, F.d_boxπ' _ _ _ _ _ _ rfl
    (show d-(n+1)+1=d-n by omega) rfl, comp_add, comp_zsmul, zero_comp] at a
  simp only [Int.negOnePow_add, Int.negOnePow_one, mul_neg, mul_one, Units.val_neg,
    neg_smul, ← sub_eq_add_neg, sub_eq_zero] at a
  simp only [takeη, takeδ, assoc, map_zsmul₂, comp_zsmul, a]

lemma takeE_comm (hw : Thin W d) (ed : Even d) (g : G.box N V ⟶ W) (n) :
    G.map (𝟙 _) (V.d n (n+1)) ≫ takeE d g (n+1) =
      G.map (takeδ N d n) (𝟙 _) ≫ takeE d g n := by
  have k := (g.comm (d-1) d).symm
  rw [hw.d, comp_zero] at k
  have a := G.boxι N V (d-(n+1)) n (d-1) (by omega) ≫= k
  rw [G.boxι_d'_assoc _ _ _ _ _ _ (show d-(n+1)+1=d-n by omega) rfl
    (by omega), add_comp, zsmul_comp, comp_zero] at a
  rw [Int.negOnePow_sub, Int.negOnePow_even _ ed, one_mul] at a
  simp only [Int.negOnePow_add, Int.negOnePow_one, mul_neg, mul_one, Units.val_neg,
    neg_smul, ← sub_eq_add_neg, sub_eq_zero, assoc] at a
  rw [takeδ, takeE, takeE, map_zsmul₁, zsmul_comp, a, smul_smul,
    ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]


def fold (ed : Even d) (hu : Thin U d) (hw : Thin W d)
    (f : U ⟶ F.box X N) (g : G.box N V ⟶ W) :
    Factors F G X (fun n => N.X (d-n)) V (U.X d) (W.X d) where
  δ := takeδ N d
  η := takeη d f
  e := takeE d g
  δδ n := by simp [takeδ]
  η_comm := takeη_comm hu f
  e_comm := takeE_comm hw ed g

variable [CochainLower U] [CochainLower W]

/-- Identify the compressed start, placed d higher, with
the box against the thin vacuum. -/
def loftStart (H : BiAdd D C J) (V : CochainComplex C ℤ) [CochainLower V]
    (ed : Even d) (hu : Thin U d) :
    (loft d).obj (start H (U.X d) V) ≅ H.box U V :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => H.boxιIso (show d + (n + -d) = n by omega) (.inl hu)) (by
      rintro n _ rfl
      rw [loft_d _ ed, boxιIso_hom, H.boxι_d' _ _ _ _ _ _ rfl
        (show n + -d + 1 = n+1 + -d by omega) rfl, hu.d,
        map_zero₁, zero_comp, zero_add,
        Int.negOnePow_even _ ed, Units.val_one, one_smul]
      rfl)

def loftStop (K : BiAdd B E J) (X : CochainComplex B ℤ) [CochainLower X]
    (ed : Even d) (hw : Thin W d) :
    (loft d).obj (stop K X (W.X d)) ≅ K.box X W :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => K.boxιIso (show n + -d + d = n by omega) (.inr hw)) (by
      rintro n _ rfl
      rw [loft_d _ ed, boxιIso_hom, K.boxι_d' _ _ _ _ _ _
        (show n + -d + 1 = n+1 + -d by omega) rfl rfl,
        hw.d, map_zero₂, zero_comp, smul_zero, add_zero]
      rfl)

variable (σ : F.Assoc G H K)

open Assoc

@[reassoc]
lemma turn_half (hw : Thin W d) (g : G.box N V ⟶ W) (n m : ℤ) (h : d+n=m) :
    H.boxι (F.box X N) V d n m h ≫
      (σ.box X N V).hom.f m ≫ (K.boxMap (𝟙 X) g).f m =
    H.map (F.boxπ X N n (d-n) d (by omega)) (𝟙 _) ≫ (σ.app _ _ _).hom ≫
      K.map (𝟙 _) (takeE d g n) ≫ K.boxι X W n d m (by omega) := by
  apply ((F.boxParts X N d).map (H.right (V.X n))).ι_ext
  rintro ⟨⟨i,j⟩, hij⟩
  change i+j=d at hij
  change H.map (F.boxι X N i j d hij) (𝟙 _) ≫ _ = H.map (F.boxι X N i j d hij) (𝟙 _) ≫ _
  rw [← assoc, ← ιL_def _ _ _ _ _ _ _ _ _ _ (show i+j+n=m by omega) hij,
    ιL_box_assoc, comp_map_assoc]
  by_cases hi : i = n
  · subst i
    have : j = d-n := by omega
    subst j
    rw [ιR_def _ _ _ _ _ _ _ _ _ d _ (by omega), assoc, boxι_map, comp_map_assoc,
      boxι_π, id_f, id_comp, id_comp, H.map_id, id_comp]
    rfl
  rw [ιR_def _ _ _ _ _ _ _ _ _ _ _ rfl, assoc, boxι_map,
    (hw (j+n) (by omega)).eq_of_tgt (g.f (j+n)) 0,
    map_zero₂, zero_comp, comp_zero, comp_zero,
    F.boxι_π_ne _ _ _ _ _ _ _ hi, map_zero₁, zero_comp]

variable (ed : Even d) (hu : Thin U d) (hw : Thin W d)
  (f : U ⟶ F.box X N) (g : G.box N V ⟶ W)

@[reassoc]
lemma turn_pass :
    (loftStart H V ed hu).hom ≫
      H.boxMap f (𝟙 _) ≫ (σ.box X N V).hom ≫ K.boxMap (𝟙 _) g =
    (loft d).map ((fold ed hu hw f g).pass σ) ≫ (loftStop K X ed hw).hom := by
  ext m
  simp only [comp_f]
  let n := m + -d
  change H.boxι U V d n m (by dsimp [n]; omega) ≫ _ =
    ((fold ed hu hw f g).pass σ).f n ≫ K.boxι X W n d m (by dsimp [n]; omega)
  rw [boxι_map_assoc, turn_half σ hw, comp_map_assoc, id_f, id_comp, Factors.pass_f, assoc, assoc]
  rfl

theorem fold_turns {Y : CochainComplex J ℤ}
    {r : Y ⟶ start H (U.X d) V} {s : Y ⟶ stop K X (W.X d)}
    (h : Nonempty (Homotopy
      (((loft d).map r ≫ (loftStart H V ed hu).hom) ≫
        H.boxMap f (𝟙 _) ≫ (σ.box X N V).hom ≫ K.boxMap (𝟙 _) g)
      ((loft d).map s ≫ (loftStop K X ed hw).hom))) :
    (fold ed hu hw f g).Turns σ r s := by
  obtain ⟨k⟩ := h
  rw [assoc, turn_pass] at k
  apply reflect_loft (d := d)
  simpa using k.compRight (loftStop K X ed hw).inv

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Maneuver
