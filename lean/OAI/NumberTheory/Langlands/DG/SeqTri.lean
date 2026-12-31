module

public import OAI.NumberTheory.Langlands.GraphDelta
public import OAI.NumberTheory.Langlands.DG.SeqContract
public import OAI.NumberTheory.Langlands.DG.SeqConst
public import OAI.NumberTheory.Langlands.TriCat.StableOrth

/-!
# Sequences and towers in stable categories

* Evaluation at zero fully faithful on constants (and a little more).
* Stability of `IsConst` and `IsNull`.
* Triangle criterion for colimits and limits.
* `IsNull` ↔ `Contract` (1-shift bijective towards any object).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

open CategoryTheory Limits Category

variable {D : DGCat} [Stable D]

namespace seq

variable {X Y : Diag seq D}

local notation "T" => DGCat.triCat (seq ⤇ D)

omit [Stable D] in
lemma deltaSurj_iff :
    seqGraph.DeltaSurj X Y ↔
    ∀ b : ∀ i, X.ob i ⟶ Y.ob (i+1), ∃ a : ∀ i, X.ob i ⟶ Y.ob i,
      ∀ i, a i ≫ Y.step i - X.step i ≫ a (i+1) = b i := by
  constructor
  · intro h b
    let z : ∀ {i j : ℕ}, SeqEdge i j → (X.ob i ⟶ Y.ob j)
      | _, _, .gen k => b k
    obtain ⟨a, e⟩ := h (@z)
    exact ⟨a, fun i => e (SeqEdge.gen i)⟩
  · intro h b
    obtain ⟨a, e⟩ := h (fun i => b (SeqEdge.gen i))
    exact ⟨a, by rintro i j ⟨_⟩; exact e _⟩

lemma IsConst.bijective_zero (hx : IsConst X) (Y : Diag seq D) :
    Function.Bijective (fun f : X ⟶ Y => atV f 0) := by
  let : ∀ i, IsIso (X.step i) := hx
  constructor
  · obtain ⟨Y', sy⟩ := (T).exists_loop Y
    have detect : seqGraph.Detect X Y := (seqGraph.detect_iff_right sy).mpr (deltaSurj_iff.mpr fun b => by
      let a (n) : X.ob n ⟶ Y'.ob n := Nat.rec 0
        (fun i u => inv (X.step i) ≫ (u ≫ Y'.step i - b i)) n
      refine ⟨a, fun i => ?_⟩
      rw [show a (i+1) = inv (X.step i) ≫ (a i ≫ _ - b i) from rfl,
        IsIso.hom_inv_id_assoc, sub_sub_cancel])
    intro f g h
    refine sub_eq_zero.mp (detect (f-g) fun i => ?_)
    induction i with
    | zero => exact (atV_sub f g 0).trans (sub_eq_zero.mpr h)
    | succ i ih =>
      rw [← cancel_epi (X.step i), naturality, ih, zero_comp, comp_zero]
  · intro f
    let a (n) : X.ob n ⟶ Y.ob n :=
      Nat.rec f (fun i u => inv (X.step i) ≫ u ≫ Y.step i) n
    obtain ⟨g, e⟩ := full X Y a (fun i => IsIso.hom_inv_id_assoc (X.step i) (a i ≫ _))
    exact ⟨g, e 0⟩

lemma stable_isConst : (T).Stable IsConst := by
  let S : Diag seq D → Prop := fun Z => IsZero (Z.ob 0)
  have h : (T).Stable S := (TriCat.stable_zero _).comap (vert D (K := seq) 0).exact
  refine h.lorth.congr (fun X => ⟨fun x => ?_, fun hx Y y f => ?_⟩)
  · obtain ⟨f, e⟩ := from_const X
    have ef : atV f 0 = 𝟙 _ := by rw [e, DGCat.Obj.go_id]
    obtain ⟨Y, g, t⟩ := (T).cone f
    have y : S Y := (t.vertex 0).iso₁_iff.mp (by rw [ef];infer_instance)
    obtain ⟨s, hs⟩ := t.zero_iff.2.mp (x Y y g)
    have : IsIso f := ⟨s, (isConst_const _).bijective_zero _ |>.1 (by
      dsimp only
      rw [atV_comp, ef, id_comp]
      simpa only [atV_comp, ef, comp_id, atV_id] using congrArg (fun k : X ⟶ X => atV k 0) hs), hs⟩
    exact (isConst_const _).iso (asIso f)
  · exact (hx.bijective_zero _).1 ((show IsZero (Y.ob 0) from y).eq_of_tgt ..)

lemma stable_isNull : (T).Stable IsNull := stable_isConst.lorth

variable {Z : Diag seq D} {f : X ⟶ Y} {g : Y ⟶ Z}

lemma isColim_iff (t : (T).tri f g) : IsColim f ↔ IsConst Y ∧ IsNull Z :=
  ⟨fun h => ⟨h.isConst, (t.lorth_cone stable_isConst).mpr h.universal⟩,
   fun h => ⟨h.1, (t.lorth_cone stable_isConst).mp h.2⟩⟩

lemma isColim_iff' (t : (T).tri f g) : IsColim g ↔ IsConst Z ∧ IsNull X :=
  ⟨fun h => ⟨h.isConst, (t.lorth_iff stable_isConst).mpr h.universal⟩,
   fun h => ⟨h.1, (t.lorth_iff stable_isConst).mp h.2⟩⟩

omit [Stable D] in
lemma IsColim.uniq {f' : X ⟶ Z} (h : IsColim f) (h' : IsColim f') :
    ∃ e : Y ≅ Z, f ≫ e.hom = f' := by
  obtain ⟨u, hu⟩ := (h.universal _ h'.isConst).2 f'
  obtain ⟨v, hv⟩ := (h'.universal _ h.isConst).2 f
  dsimp only at hu hv
  refine ⟨⟨u, v, (h.universal _ h.isConst).1 ?_, (h'.universal _ h'.isConst).1 ?_⟩, hu⟩
  · dsimp only; rw [← assoc, hu, hv, comp_id]
  · dsimp only; rw [← assoc, hv, hu, comp_id]

variable {A B : D.Obj}

omit [Stable D] in
lemma IsConst.iso_const' (hx : IsConst X) (e : X.ob 0 ≅ A) :
    Nonempty (X ≅ const A) := by
  obtain ⟨u⟩ := hx.iso_const
  obtain ⟨v, _⟩ := full_iso (const (X.ob 0)) (const A) (fun _ => e)
    (fun i => by rw [const_step, const_step, id_comp, comp_id])
  exact ⟨u ≪≫ v⟩

lemma susp_const (s : D.triCat.susp A B) : (T).susp (const A) (const B) := by
  obtain ⟨X, t⟩ := (T).exists_susp (const A)
  have hx := (stable_isConst.susp t).mpr (isConst_const A)
  obtain ⟨e0⟩ := (t.map (vert D (K := seq) 0).exact).iso s
  obtain ⟨e⟩ := hx.iso_const' e0
  exact t.of_iso (Iso.refl _) e

lemma Contract.vanish (h : Contract X A) (s : D.triCat.susp B A) (h' : Contract X B)
    (f : X ⟶ const A) : f = 0 := by
  have delta : seqGraph.DeltaSurj X (const B) := deltaSurj_iff.mpr fun b => by
    obtain ⟨a, e⟩ := h'.solve b
    exact ⟨a, fun i => by rw [const_step, comp_id, sub_eq_iff_eq_add]; exact e i⟩
  exact (seqGraph.detect_iff_right (susp_const s)).mpr delta f
    (h.eq_zero (atV f) (fun i => by rw [naturality, const_step, comp_id]))

lemma Contract.of_vanish (s : D.triCat.susp A B)
    (ha : ∀ f : X ⟶ const A, f = 0)
    (hb : ∀ f : X ⟶ const B, f = 0) : Contract X A where
  eq_zero a h i := by
    obtain ⟨f, hf⟩ := to_const X A a h
    rw [← hf, ha f, atV_zero]
  solve b := by
    have delta := (seqGraph.detect_iff_right (susp_const s)).mp (fun f _ => hb f)
    obtain ⟨a, e⟩ := deltaSurj_iff.mp delta b
    exact ⟨a, fun i => by simpa only [const_step, comp_id, sub_eq_iff_eq_add] using e i⟩

lemma isNull_iff_contract : IsNull X ↔ ∀ A, Contract X A := by
  rw [isNull_iff]
  constructor
  · intro hx A
    obtain ⟨B, s⟩ := D.triCat.exists_susp A
    exact .of_vanish s (hx A) (hx B)
  · intro hx A
    obtain ⟨B, s⟩ := D.triCat.exists_loop A
    exact (hx A).vanish s (hx B)

lemma ProZero.isNull (h : ProZero X) : IsNull X :=
  isNull_iff_contract.mpr h.contract

end seq

namespace twr

variable {X Y : Diag twr D}

local notation "T" => DGCat.triCat (twr ⤇ D)

omit [Stable D] in
lemma deltaSurj_iff :
    twrGraph.DeltaSurj X Y ↔
    ∀ b : ∀ i, X.ob (i+1) ⟶ Y.ob i, ∃ a : ∀ i, X.ob i ⟶ Y.ob i,
      ∀ i, a (i+1) ≫ Y.back i - X.back i ≫ a i = b i := by
  constructor
  · intro h b
    let z : ∀ {i j : ℕ}, TwrEdge i j → (X.ob i ⟶ Y.ob j)
      | _, _, .gen k => b k
    obtain ⟨a, e⟩ := h (@z)
    exact ⟨a, fun i => e (TwrEdge.gen i)⟩
  · intro h b
    obtain ⟨a, e⟩ := h (fun i => b (TwrEdge.gen i))
    exact ⟨a, by rintro i j ⟨_⟩; exact e _⟩

lemma IsConst.bijective_zero (hy : IsConst Y) (X : Diag twr D) :
    Function.Bijective (fun f : X ⟶ Y => atV f 0) := by
  let : ∀ i, IsIso (Y.back i) := hy
  constructor
  · obtain ⟨X', sx⟩ := (T).exists_susp X
    have detect : twrGraph.Detect X Y := (twrGraph.detect_iff_left sx).mpr (deltaSurj_iff.mpr fun b => by
      let a (n) : X'.ob n ⟶ Y.ob n := Nat.rec 0
        (fun i u => (b i + X'.back i ≫ u) ≫ inv (Y.back i)) n
      refine ⟨a, fun i => ?_⟩
      rw [show a (i+1) = (b i + _ ≫ a i) ≫ inv (Y.back i) from rfl,
        assoc, IsIso.inv_hom_id, comp_id, add_sub_cancel_right])
    intro f g h
    refine sub_eq_zero.mp (detect (f-g) fun i => ?_)
    induction i with
    | zero => exact (atV_sub f g 0).trans (sub_eq_zero.mpr h)
    | succ i ih =>
      rw [← cancel_mono (Y.back i), ← naturality, ih, zero_comp, comp_zero]
  · intro f
    let a (n) : X.ob n ⟶ Y.ob n :=
      Nat.rec f (fun i u => (X.back i ≫ u) ≫ inv (Y.back i)) n
    obtain ⟨g, e⟩ := full X Y a (fun i => by
      rw [show a (i+1) = (X.back i ≫ a i) ≫ inv (Y.back i) from rfl]
      rw [assoc (_ ≫ _), IsIso.inv_hom_id, comp_id])
    exact ⟨g, e 0⟩

lemma stable_isConst : (T).Stable IsConst := by
  let S : Diag twr D → Prop := fun Z => IsZero (Z.ob 0)
  have h : (T).Stable S := (TriCat.stable_zero _).comap (vert D (K := twr) 0).exact
  refine h.rorth.congr (fun X => ⟨fun x => ?_, fun hx Y y f => ?_⟩)
  · obtain ⟨f, e⟩ := to_const X
    have ef : atV f 0 = 𝟙 _ := by rw [e, DGCat.Obj.down_id]
    obtain ⟨Y, g, t⟩ := (T).fiber f
    have y : S Y := (t.vertex 0).iso₂_iff.mp (by rw [ef];infer_instance)
    obtain ⟨s, hs⟩ := t.zero_iff.1.mp (x Y y g)
    have : IsIso f := ⟨s, hs, (isConst_const _).bijective_zero _ |>.1 (by
      dsimp only
      rw [atV_comp, ef, comp_id]
      simpa only [atV_comp, ef, id_comp, atV_id] using congrArg (fun k : X ⟶ X => atV k 0) hs)⟩
    exact (isConst_const _).iso (asIso f).symm
  · exact (hx.bijective_zero _).1 ((show IsZero (Y.ob 0) from y).eq_of_src ..)

lemma stable_isNull : (T).Stable IsNull := stable_isConst.rorth

variable {Z : Diag twr D} {f : X ⟶ Y} {g : Y ⟶ Z}

lemma isLim_iff (t : (T).tri f g) : IsLim g ↔ IsConst Y ∧ IsNull X :=
  ⟨fun h => ⟨h.isConst, (t.rorth_fiber stable_isConst).mpr h.universal⟩,
   fun h => ⟨h.1, (t.rorth_fiber stable_isConst).mp h.2⟩⟩

lemma isLim_iff' (t : (T).tri f g) : IsLim f ↔ IsConst X ∧ IsNull Z :=
  ⟨fun h => ⟨h.isConst, (t.rorth_iff stable_isConst).mpr h.universal⟩,
   fun h => ⟨h.1, (t.rorth_iff stable_isConst).mp h.2⟩⟩

omit [Stable D] in
lemma IsLim.uniq {f' : Z ⟶ Y} (h : IsLim f) (h' : IsLim f') :
    ∃ e : X ≅ Z, e.hom ≫ f' = f := by
  obtain ⟨v, hv⟩ := (h.universal _ h'.isConst).2 f'
  obtain ⟨u, hu⟩ := (h'.universal _ h.isConst).2 f
  dsimp only at hu hv
  refine ⟨⟨u, v, (h.universal _ h.isConst).1 ?_, (h'.universal _ h'.isConst).1 ?_⟩, hu⟩
  · dsimp only; rw [assoc, hv, hu, id_comp]
  · dsimp only; rw [assoc, hu, hv, id_comp]

abbrev Family (X : Diag twr D) (A : D.Obj) := ∀ i : ℕ, A ⟶ X.ob i

/-- `1 - shift` has trivial kernel and cokernel. -/
structure Contract (X : Diag twr D) (A : D.Obj) : Prop where
  eq_zero (f : Family X A) (hf : ∀ i, f (i+1) ≫ X.back i = f i) : ∀ i, f i = 0
  solve (a : Family X A) : ∃ f : Family X A, ∀ i, f i = a i + f (i+1) ≫ X.back i

variable {A B : D.Obj}

omit [Stable D] in
lemma IsConst.iso_const' (hx : IsConst X) (e : X.ob 0 ≅ A) :
    Nonempty (X ≅ const A) := by
  obtain ⟨u⟩ := hx.iso_const
  obtain ⟨v, _⟩ := full_iso (const (X.ob 0)) (const A) (fun _ => e)
    (fun i => by rw [const_back, const_back, id_comp, comp_id])
  exact ⟨u ≪≫ v⟩

lemma susp_const (s : D.triCat.susp A B) : (T).susp (const A) (const B) := by
  obtain ⟨X, t⟩ := (T).exists_susp (const A)
  have hx := (stable_isConst.susp t).mpr (isConst_const A)
  obtain ⟨e0⟩ := (t.map (vert D (K := twr) 0).exact).iso s
  obtain ⟨e⟩ := hx.iso_const' e0
  exact t.of_iso (Iso.refl _) e

lemma Contract.vanish (h : Contract X A) (s : D.triCat.susp A B) (h' : Contract X B)
    (f : const A ⟶ X) : f = 0 := by
  have delta : twrGraph.DeltaSurj (const B) X := deltaSurj_iff.mpr fun b => by
    obtain ⟨a, e⟩ := h'.solve (fun i => -b i)
    exact ⟨a, fun i => by
      rw [const_back, id_comp, ← neg_sub (a i), sub_eq_iff_eq_add.mpr (e i), neg_neg]⟩
  exact (twrGraph.detect_iff_left (susp_const s)).mpr delta f
    (h.eq_zero (atV f) (fun i => by rw [← naturality, const_back, id_comp]))

lemma Contract.of_vanish (s : D.triCat.susp B A)
    (ha : ∀ f : const A ⟶ X, f = 0)
    (hb : ∀ f : const B ⟶ X, f = 0) : Contract X A where
  eq_zero a h i := by
    obtain ⟨f, hf⟩ := from_const X A a h
    rw [← hf, ha f, atV_zero]
  solve b := by
    have delta := (twrGraph.detect_iff_left (susp_const s)).mp (fun f _ => hb f)
    obtain ⟨a, e⟩ := deltaSurj_iff.mp delta (fun i => -b i)
    exact ⟨a, fun i => by
      specialize e i
      rw [const_back, id_comp] at e
      rw [← sub_eq_iff_eq_add, ← neg_sub, e, neg_neg]⟩

lemma isNull_iff_contract : IsNull X ↔ ∀ A, Contract X A := by
  rw [isNull_iff]
  constructor
  · intro hx A
    obtain ⟨B, s⟩ := D.triCat.exists_loop A
    exact .of_vanish s (hx A) (hx B)
  · intro hx A
    obtain ⟨B, s⟩ := D.triCat.exists_susp A
    exact (hx A).vanish s (hx B)

end twr
end OAI.NumberTheory.Langlands.DG
