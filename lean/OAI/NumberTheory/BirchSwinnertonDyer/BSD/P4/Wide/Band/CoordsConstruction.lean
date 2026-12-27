module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.Tree.CoordsDyadic


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.Tree
open CategoryTheory BSD.Bound BSD.Depth BSD.Depth.DSeq
open Category Limits Preadditive

universe v u₀
variable {C : Type u₀} [Category.{v} C] [Preadditive C]
  [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]


variable {X : Band C} (F : X.Frame) {i j k l a b : ℤ}

/-- Insert a Laurent coefficient. -/
def insert (k l i : ℤ) : X.LA.obj i ⟶ X.B k l :=
  if h : (k:ℝ) ≤ i then vector F i l ≫ X.tr h le_rfl else 0

/-- Extract a Laurent coefficient. -/
def extract (k l i : ℤ) : X.B k l ⟶ X.LA.obj i :=
  if h : ((i+1:ℤ):ℝ) ≤ l then X.tr le_rfl h ≫ covector F i k else 0

lemma insert_mid {C : Type u₀} [Category.{v} C] [Preadditive C]
    [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
    {X : Band C} (F : X.Frame) {i k l : ℤ}
    (h : insert F k l i ≠ 0) : k ≤ i ∧ i < l := by
  unfold insert at h
  split at h
  · rename_i hi
    refine ⟨Int.cast_le.mp hi, ?_⟩
    by_contra! hl
    exact h (by rw [(X.empty (Int.cast_le.mpr hl)).eq_of_tgt (vector ..) 0, zero_comp])
  · exact (h rfl).elim

lemma extract_mid {C : Type u₀} [Category.{v} C] [Preadditive C]
    [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
    {X : Band C} (F : X.Frame) {i k l : ℤ}
    (h : extract F k l i ≠ 0) : k ≤ i ∧ i < l := by
  unfold extract at h
  split at h
  · rename_i hi
    refine ⟨?_, Int.lt_of_add_one_le (Int.cast_le.mp hi)⟩
    by_contra! hk
    have e : i+1 ≤ k := by omega
    exact h (by rw [(X.empty (Int.cast_le.mpr e)).eq_of_src (covector ..) 0, comp_zero])
  · exact (h rfl).elim

@[reassoc] lemma insert_tr (hi : k ≤ i) (hk : (a:ℝ) ≤ k) (hl : (b:ℝ) ≤ l) :
    insert F k l i ≫ X.tr hk hl = insert F a b i := by
  rw [insert,insert,_root_.dite_eq_left (Int.cast_le.mpr hi), _root_.dite_eq_left (hk.trans (Int.cast_le.mpr hi)),
    assoc,X.tr_tr,←X.tr_tr le_rfl hl (hk.trans (Int.cast_le.mpr hi)) le_rfl,
    vector_tr_assoc]

lemma insert_extract (hk : (k:ℝ) ≤ i) (hl : ((j+1 : ℤ):ℝ) ≤ l) :
    insert F k l i ≫ extract F k l j =
      vector F i (j+1) ≫ covector F j i := by
  rw [insert,extract,_root_.dite_eq_left hk,_root_.dite_eq_left hl,assoc,X.tr_tr_assoc,
      ←X.tr_tr_assoc le_rfl hl hk le_rfl, vector_tr_assoc,tr_covector]

lemma insert_unit (i : ℤ) : insert F i (i+1) i = 𝟙 _ := by
  rw [insert,_root_.dite_eq_left le_rfl,X.tr_refl,comp_id,vector_unit]

lemma insert_detect_zero {Y : C} (f : X.B k l ⟶ Y)
    (h : ∀ i, k ≤ i → i < l → insert F k l i ≫ f = 0) :
    f = 0 := by
  generalize hn : (l - k).toNat = n
  induction n generalizing k with
  | zero =>
    exact (X.empty (Int.cast_le.mpr (show l ≤ k by omega))).eq_of_src ..
  | succ n ih =>
    have hk : (k:ℝ) ≤ ↑(k+1 : ℤ) := Int.cast_le.mpr (by omega)
    have hl : ((k+1 : ℤ) : ℝ) ≤ l := Int.cast_le.mpr (by omega)
    have c : X.tr hk le_rfl ≫ f = 0 := by
      refine ih _ (fun i hi hi' => ?_) (by omega)
      rw [insert_tr_assoc _ hi,h _ (by omega) hi']
    have e := (F.split hk hl).factor_p f c
    have h' := h k le_rfl (by omega)
    rw [←e, insert_tr_assoc _ le_rfl, insert_unit,id_comp] at h'
    rw [←e,h',comp_zero]

def incline (k l : ℤ) : core (X.B k l) ⟶ X.LA :=
  X.LA.col (extract F k l) ⟨k, fun _ h => (extract_mid F h).1⟩

def project (k l : ℤ) : X.LA ⟶ core (X.B k l) :=
  X.LA.row (insert F k l) ⟨l, fun _ h => (insert_mid F h).2⟩

@[reassoc] lemma insert_incline (hk : k ≤ i) (hl : i < l) :
    coreMap (insert F k l i) ≫ incline F k l = X.LA.ιCore i := by
  apply col_ext
  intro (j : ℤ)
  rw [coreMap_comp_apply,ιCore_apply]
  change _ ≫ extract F k l j = _
  by_cases h : j = i
  · subst j
    rw [insert_extract _ (Int.cast_le.mpr hk) (Int.cast_le.mpr (by omega)), vector_unit,
        covector_unit,id_comp]
    simp
  · rw [Mat.id_ne (X:=X.LA) h]
    by_cases e : j+1 ≤ l
    · rw [insert_extract _ (Int.cast_le.mpr hk) (Int.cast_le.mpr e)]
      exact orthogonal _ _ _ (Ne.symm h)
    · rw [extract,_root_.dite_eq_right (fun a => e (Int.cast_le.mp a)), comp_zero]

lemma insert_ext {Y : DSeq C} {f g : core (X.B k l) ⟶ Y}
    (h : ∀ i, k ≤ i → i < l →
      coreMap (insert F k l i) ≫ f = coreMap (insert F k l i) ≫ g) : f = g := by
  apply col_ext
  intro y
  apply sub_eq_zero.mp
  apply insert_detect_zero F
  intro i hi hi'
  rw [comp_sub]
  apply sub_eq_zero.mpr
  simpa using ent_congr (h i hi hi') y ()

@[reassoc] lemma ι_project (i k l : ℤ) :
    X.LA.ιCore i ≫ project F k l = coreMap (insert F k l i) := ιCore_comp_row ..

lemma project_incline (k l : ℤ) :
    project F k l ≫ incline F k l = X.LA.mask (X.LA.mid k l) := by
  apply ιCore_ext
  intro i
  rw [ι_project_assoc]
  by_cases h : X.LA.mid k l i
  · rw [ιCore_mask _ _ h,insert_incline _ h.1 h.2]
  · have e : insert F k l i = 0 := by_contra fun e => h (insert_mid F e)
    rw [e,coreMap_zero,zero_comp,ιCore_mask_zero _ _ h]

def coordinates : X.Coords where
  incl := incline F
  proj := project F
  proj_incl := project_incline F
  incl_proj_tr a b := by
    apply insert_ext F
    intro i hi hi'
    rw [insert_incline_assoc _ hi hi',ι_project,coreMap_comp,insert_tr _ hi]
  incl_unit i := by
    rw [←insert_incline F (k:=i) (l:=i+1) le_rfl (by omega),insert_unit,coreMap_id,id_comp]

section Tame
variable {T : TameSys C} [T.Law] {I : Type} {u : I → ℝ}
  {W : I → Band C} {G : ∀ i, (W i).Frame}
  {p q r : I → ℤ}

lemma good_insert (hG : Frame.Tame T u G)
    (mp : Moderate u fun i => p i) (mq : Moderate u fun i => q i)
    (mr : Moderate u fun i => r i) :
    T.GoodMap u (fun i => insert (G i) (p i) (q i) (r i)) := by
  apply TameSys.GoodMap.glue (fun i => (p i:ℝ) ≤ r i)
  · exact (((good_vector hG mr mq).reindex Subtype.val).comp
      ((hG.reindex Subtype.val).here.obj.tr (mr.comp _) (mq.comp _) (mp.comp _) (mq.comp _)
        (fun i => i.property) (fun _ => le_rfl))).congr fun i =>
          by rw [insert, _root_.dite_eq_left i.property]
  · exact TameSys.GoodMap.zero.congr fun i => by rw [insert, _root_.dite_eq_right i.property]

lemma good_extract (hG : Frame.Tame T u G)
    (mp : Moderate u fun i => p i) (mq : Moderate u fun i => q i)
    (mr : Moderate u fun i => r i) :
    T.GoodMap u (fun i => extract (G i) (p i) (q i) (r i)) := by
  apply TameSys.GoodMap.glue (fun i => ((r i+1 : ℤ):ℝ) ≤ q i)
  · exact (((hG.reindex Subtype.val).here.obj.tr (mp.comp _) (mq.comp _) (mp.comp _)
      ((mr.int_add (.const ..)).comp _) (fun _ => le_rfl) (fun i => i.property)).comp
        ((good_covector hG mr mp).reindex Subtype.val)).congr fun i =>
          by rw [extract, _root_.dite_eq_left i.property]
  · exact TameSys.GoodMap.zero.congr fun i => by rw [extract, _root_.dite_eq_right i.property]

lemma test (hG : Frame.Tame T u G) :
    Coords.Test T u (fun i => coordinates (G i)) where
  obj := hG.here.obj
  incl mp mq :=
    .of_test (.core (hG.here.obj.B mp mq)) hG.obj.LA
      (.of_drop mp.neg (fun _ => Coords.incl_drop ..))
      fun _ _ r e y _ my _ =>
        good_extract ((hG.reindex r).mono e) (r:=y) ((mp.comp r).mono e) ((mq.comp r).mono e) my
  proj mp mq :=
    .of_test hG.obj.LA (.core (hG.here.obj.B mp mq))
      (.of_drop mq (fun _ => Coords.proj_drop ..))
      fun _ _ r e _ x _ mx =>
        good_insert ((hG.reindex r).mono e) (r:=x) ((mp.comp r).mono e) ((mq.comp r).mono e) mx

end Tame

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.make_coords_builder : Nonempty (Coords.Builder C) :=
  ⟨⟨coordinates, fun h _ _ r e => test ((h.reindex r).mono e)⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.Tree
