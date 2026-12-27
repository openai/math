module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Luff

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P4
open Category Limits Preadditive


/-!
# Luff: meromorphic edge identities
-/

namespace Basin

open Petal Bud

variable (B : Basin) (D : Design) (Y : Primary) {A : Petal} (p : Place ℚ)
  {x y : A.Bud} {i j : ℕ}

lemma gust_sq (A i) :
    B.gust D Y A i ≫ B.gust D Y A i = 0 := by
  refine Calm.ι_ext fun x => ?_
  by_cases h : i ∈ x.gaps
  · have s := up h
    rw [ι_gust_assoc _ _ _ s,zsmul_comp,assoc,ι_gust_zero _ _ _ (fun g => fresh _ g s.got)]
    simp
  · rw [ι_gust_zero_assoc _ _ _ h]; simp

lemma gust_one (ne : i ≠ j) (h : j ∉ x.gaps) :
    Calm.ι (B.wool D Y A) x ≫ B.gust D Y A i ≫ B.gust D Y A j = 0 := by
  by_cases g : i ∈ x.gaps
  · have s := up g
    rw [ι_gust_assoc _ _ _ s,zsmul_comp,assoc,ι_gust_zero _ _ _ (mt (s.gap ne).mpr h)]
    simp
  · rw [ι_gust_zero_assoc _ _ _ g]; simp

lemma gust_anti (A) (ne : i ≠ j) :
    B.gust D Y A i ≫ B.gust D Y A j = -(B.gust D Y A j ≫ B.gust D Y A i) := by
  refine Calm.ι_ext fun x => ?_
  rw [comp_neg]
  by_cases h : i ∈ x.gaps
  · by_cases g : j ∈ x.gaps
    · have s := up h
      have t := up g
      obtain ⟨w,u,v⟩ := s.diamond t ne
      rw [ι_gust_assoc _ _ _ s, zsmul_comp, assoc, ι_gust _ _ _ u, comp_zsmul, smul_smul,
          ι_gust_assoc _ _ _ t, zsmul_comp, assoc, ι_gust _ _ _ v, comp_zsmul, smul_smul,
          s.crossing t ne, neg_smul]
      have m : B.insertLeaf D Y s.add ≫ B.insertLeaf D Y u.add =
            B.insertLeaf D Y t.add ≫ B.insertLeaf D Y v.add :=
        (B.wheel_laws D Y (.infinite ())).ins_comm s.add u.add t.add v.add
      rw [reassoc_of% m]
    · rw [gust_one _ _ _ ne g, ι_gust_zero_assoc _ _ _ g]; simp
  · rw [gust_one _ _ _ ne.symm h, ι_gust_zero_assoc _ _ _ h]; simp

lemma wind_sq (A) :
    B.wind D Y A ≫ B.wind D Y A = 0 := by
  let g (i : A.leaves) := B.gust D Y A i
  suffices ∀ s, (∑ i ∈ s, g i) ≫ (∑ i ∈ s, g i) = 0 from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    rw [Finset.sum_insert h, comp_add, add_comp, add_comp,
      show g i ≫ g i = 0 from B.gust_sq .., ih, zero_add, add_zero,
      sum_comp, comp_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j hj => ?_
    exact eq_neg_iff_add_eq_zero.mp <| B.gust_anti D Y A (fun e => h ((Subtype.ext e : j = i) ▸ hj))

private lemma mix (ne : i ≠ j) :
    B.lull D Y A p i ≫ B.gust D Y A j = -(B.gust D Y A j ≫ B.lull D Y A p i) := by
  refine Calm.ι_ext fun x => ?_
  rw [comp_neg]
  by_cases h : i ∈ x.a.leaves
  · have s := down h
    by_cases g : j ∈ (x.shed h).gaps
    · have t := up g
      obtain ⟨w,u,v⟩ := s.diamond t ne
      rw [ι_lull_assoc _ _ _ _ s,zsmul_comp,assoc,ι_gust _ _ _ t,comp_zsmul,smul_smul,
          ι_gust_assoc _ _ _ u,zsmul_comp,assoc,ι_lull _ _ _ _ v,comp_zsmul,smul_smul]
      have e : x.sign i * (x.shed h).sign j = -(x.sign j * w.sign i) := by
        rw [u.sign i, s.sign j]
        rcases ne.lt_or_gt with h|h <;> simp [h,h.not_gt,mul_comm]
      have m : B.deleteLeaf D Y p s.add ≫ B.insertLeaf D Y t.add =
            B.insertLeaf D Y u.add ≫ B.deleteLeaf D Y p v.add :=
        (B.wheel_laws D Y p).mix_comm s.add u.add t.add v.add
      rw [e, neg_smul, reassoc_of% m]
    · rw [ι_lull_assoc _ _ _ _ s, zsmul_comp, assoc, ι_gust_zero _ _ _ g,
          ι_gust_zero_assoc _ _ _ (mt (s.gap ne).mpr g)]; simp
  · rw [ι_lull_zero_assoc _ _ _ _ h]
    by_cases g : j ∈ x.gaps
    · have t := up g
      rw [ι_gust_assoc _ _ _ t,zsmul_comp,assoc,ι_lull_zero _ _ _ _ (mt (t.leaf ne.symm).mpr h)]
      simp
    · rw [ι_gust_zero_assoc _ _ _ g]; simp

private lemma turn (hi : i ∈ A.leaves) :
    B.wind D Y A ≫ B.lull D Y A p i + B.lull D Y A p i ≫ B.wind D Y A =
      B.gust D Y A i ≫ B.lull D Y A p i + B.lull D Y A p i ≫ B.gust D Y A i := by
  rw [wind,sum_comp,comp_sum,← Finset.sum_add_distrib]
  rw [Finset.sum_eq_single_of_mem (⟨i,hi⟩ : A.leaves) (Finset.mem_univ _)]
  intro j _ hj
  rw [mix _ _ _ _ (fun e => hj (Subtype.ext e.symm)), add_neg_cancel]

@[reassoc] private lemma ι_block (hi : i ∈ A.leaves) (x : A.Bud) :
    Calm.ι (B.wool D Y A) x ≫ B.blockWind D Y A p i =
      (𝟙 _ - (B.wheel D Y p).tap x.a i) ≫ Calm.ι (B.wool D Y A) x := by
  have sq : x.sign i * x.sign i = 1 := by rcases x.sign_cases i with h|h <;> simp [h]
  rw [blockWind, turn _ _ _ _ hi, comp_sub, sub_comp, comp_add, comp_id]
  refine congrArg₂ (· - ·) (id_comp _).symm ?_
  rcases x.dichotomy hi with h|h
  · have s := up h
    rw [ι_gust_assoc _ _ _ s, zsmul_comp, assoc, ι_lull _ _ _ _ s,
        ι_lull_zero_assoc _ _ _ _ (x.fresh h), zero_comp, add_zero, comp_zsmul, smul_smul,
        ← s.same, sq, one_smul, Wheel.tap, dite_eq_right (x.fresh h)]
    have e : B.insertLeaf D Y s.add ≫ B.deleteLeaf D Y p s.add = 𝟙 _ :=
      (B.wheel_laws D Y p).section_del s.add
    rw [reassoc_of% e]
    exact (id_comp _).symm
  · have s := down h
    rw [ι_gust_zero_assoc _ _ _ (fun g => x.fresh g h), zero_comp, zero_add,
        ι_lull_assoc _ _ _ _ s, zsmul_comp, assoc, ι_gust _ _ _ s,
        comp_zsmul, smul_smul, s.same, sq, one_smul, Wheel.tap_eq _ s.add, assoc]
    rfl

private lemma ι_shield (x : A.Bud) (l : List ℕ) (hl : ∀ j ∈ l, j ∈ A.leaves) :
    Calm.ι (B.wool D Y A) x ≫ B.shield D Y A p l =
      (B.wheel D Y p).spool x.a l ≫ Calm.ι (B.wool D Y A) x := by
  induction l with
  | nil => rw [shield_nil, Wheel.spool_nil, id_comp, comp_id]
  | cons i l ih =>
    rw [shield_cons, ← assoc, ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)),
      assoc, ι_block _ _ _ _ (hl i (by simp)), Wheel.spool_cons, assoc]

private lemma spool_gone (x : A.Bud) (hx : x ≠ A.crown) :
    (B.wheel D Y p).spool x.a A.leaves.toList = 0 := by
  obtain ⟨i,hi⟩ := x.has_gap hx
  suffices ∀ l, i ∈ l → (B.wheel D Y p).spool x.a l = 0 from
    this _ (Finset.mem_toList.mpr (Finset.mem_sdiff.mp hi).1)
  intro l
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.mem_cons,Wheel.spool_cons]
    rintro (rfl|h)
    · rw [Wheel.tap,dite_eq_right (x.fresh hi),sub_self,comp_zero]
    · rw [ih h,zero_comp]

lemma shield_all (A) :
    B.shield D Y A p A.leaves.toList =
      Calm.π (B.wool D Y A) A.crown ≫ B.weight D Y p A ≫ Calm.ι (B.wool D Y A) A.crown := by
  refine Calm.ι_ext fun x => ?_
  rw [ι_shield (hl := fun _ => Finset.mem_toList.mp)]
  obtain rfl|ne := eq_or_ne x A.crown
  · rw [Calm.ι_π_self_assoc]
    rfl
  · rw [spool_gone (hx := ne), Calm.ι_π_ne_assoc _ ne, zero_comp, zero_comp]

@[reassoc] private lemma wind_block (A i) :
    B.wind D Y A ≫ B.blockWind D Y A p i = B.blockWind D Y A p i ≫ B.wind D Y A := by
  rw [blockWind,comp_sub,sub_comp,id_comp,comp_id,comp_add,add_comp,
    ← assoc,wind_sq,zero_comp,zero_add,assoc,assoc,wind_sq,comp_zero,add_zero]

@[reassoc] private lemma wind_shield (A l) :
    B.wind D Y A ≫ B.shield D Y A p l = B.shield D Y A p l ≫ B.wind D Y A := by
  induction l with
  | nil => simp [shield_nil]
  | cons i l ih =>
    rw [shield_cons,← assoc,ih,assoc,wind_block,assoc]

private lemma resolution (A l) :
    B.wind D Y A ≫ B.shelter D Y A p l + B.shelter D Y A p l ≫ B.wind D Y A +
      B.shield D Y A p l = 𝟙 _ := by
  induction l with
  | nil => simp [shelter_nil,shield_nil]
  | cons i l ih =>
    rw [shield_cons,shelter_cons,comp_add,add_comp,wind_shield_assoc,
        assoc,blockWind,comp_sub,comp_id,comp_add]
    rw [← ih]
    abel

lemma wind_crown (A) : Calm.ι (B.wool D Y A) A.crown ≫ B.wind D Y A = 0 := by
  rw [wind, comp_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [ι_gust_zero]
  simp [crown_gaps]

theorem wind_resolve (A) :
    B.wind D Y A ≫ B.sailback D Y A p + B.sailback D Y A p ≫ B.wind D Y A +
      Calm.π (B.wool D Y A) A.crown ≫ B.weight D Y p A ≫
        Calm.ι (B.wool D Y A) A.crown = 𝟙 _ := by
  rw [← shield_all]
  exact B.resolution ..

lemma lull_tail (A i) : B.lull D Y A p i ≫ Calm.π (B.wool D Y A) A.crown = 0 := by
  refine Calm.ι_ext fun x => ?_
  by_cases h : i ∈ x.a.leaves
  · have ne : x.shed h ≠ A.crown := by
      intro e
      have m := (down h).miss
      simp [e, crown_gaps] at m
    rw [ι_lull_assoc _ _ _ _ (down h), zsmul_comp, assoc, Calm.ι_π_ne _ ne]
    simp
  · rw [ι_lull_zero_assoc _ _ _ _ h]
    simp

lemma wind_tail (A) : B.sailback D Y A p ≫ Calm.π (B.wool D Y A) A.crown = 0 := by
  simp [sailback,shelter,sum_comp,lull_tail]

end Basin
namespace Calm.Fits

variable {R : P2.Realization} {X Y : Calm R} {a : Wide.Pole (Place ℚ)}

lemma total {K : Type} [Fintype K] {f : K → (X ⟶ Y)}
    (h : ∀ k, Fits (f k) a) : Fits (∑ k, f k) a :=
  Finset.sum_induction f (fun g => Fits g a) (fun _ _ => Fits.add) (Fits.zero _) fun _ _ => h _

lemma signed {f : X ⟶ Y} (hf : Fits f a) {z : ℤ} (h : z = 1 ∨ z = -1) :
    Fits (z • f) a := by
  rcases h with rfl|rfl
  · rw [one_smul]
    exact hf
  · rw [neg_smul,one_smul]
    exact hf.neg
end Calm.Fits

namespace Basin

open Petal Bud

variable (B : Basin) (D : Design) (Y : Primary) (A : Petal)

lemma wind_fits : Calm.Fits (B.wind D Y A) 0 := by
  unfold wind gust
  refine Calm.Fits.total fun i => Calm.Fits.total fun x => Calm.Fits.signed ?_ (x.val.sign_cases i)
  have h := (Calm.fits_π (B.wool D Y A) x.val).comp
    ((B.fits_insert D Y (up x.property).add).comp
      (Calm.fits_ι (B.wool D Y A) (x.val.grow x.property)))
  rwa [add_zero, add_zero] at h

variable (p : Place ℚ)

lemma lull_fits (i) : Calm.Fits (B.lull D Y A p i) (Finsupp.single p (D.chip p)) := by
  unfold lull
  refine Calm.Fits.total fun x => Calm.Fits.signed ?_ (x.val.sign_cases i)
  have h := (Calm.fits_π (B.wool D Y A) x.val).comp
    ((B.fits_delete D Y p (down x.property).add).comp
      (Calm.fits_ι (B.wool D Y A) (x.val.shed x.property)))
  rwa [add_zero, zero_add] at h

lemma blockWind_fits (i) :
    Calm.Fits (B.blockWind D Y A p i) (Finsupp.single p (D.chip p)) := by
  rw [blockWind,sub_eq_add_neg]
  have hg := (B.wind_fits D Y A).comp (B.lull_fits D Y A p i)
  rw [zero_add] at hg
  have hk := (B.lull_fits D Y A p i).comp (B.wind_fits D Y A)
  rw [add_zero] at hk
  exact ((Calm.Fits.id _).mono (Finsupp.single_nonneg.mpr (D.chip_nonneg p))).add (hg.add hk).neg

lemma shield_fits (l) :
    Calm.Fits (B.shield D Y A p l) (Finsupp.single p (l.length * D.chip p)) := by
  induction l with
  | nil => simpa [shield_nil] using Calm.Fits.id (B.luff D Y A)
  | cons i l ih =>
    rw [shield_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,Finsupp.single_add]
    exact ih.comp (B.blockWind_fits D Y A p i)

lemma shelter_fee (l : List ℕ) (j : Fin l.length) :
    Finsupp.single p ((l.drop (j.val+1)).length * D.chip p) + Finsupp.single p (D.chip p) ≤
    Finsupp.single p (l.length * D.chip p) := by
  rw [← Finsupp.single_add, List.length_drop, ← add_one_mul]
  apply Finsupp.single_le_single.mpr
  refine mul_le_mul_of_nonneg_right ?_ (D.chip_nonneg _)
  exact_mod_cast (show l.length - (j.val + 1) + 1 ≤ l.length by omega)

lemma shelter_fits (l) :
    Calm.Fits (B.shelter D Y A p l) (Finsupp.single p (l.length * D.chip p)) :=
  Calm.Fits.total fun j =>
    ((B.shield_fits D Y A p _).comp (B.lull_fits D Y A p _)).mono (shelter_fee D p l j)

lemma sailback_fits {n} (i : Rope.Center n) :
    Calm.Fits (B.sailback D Y (.cell n i) p) (D.bill p n) := by
  have h := B.shelter_fits D Y (.cell n i) p (Petal.cell n i).leaves.toList
  rw [Finset.length_toList, leaves_cell_card] at h
  exact h

lemma wool_low (x : A.Bud) (q) :
    ((B.wool D Y A x).X q).ceil ≤ ((B.skiff D Y A).X q).ceil := by
  let r a := (B.rock (B.dot D a)).prim Y q
  have leaves : (r x.a).leaves ⊆ (r A).leaves := by
    change (x.a.face.map B.axis).erase (B.axis x.a.center) ⊆
      (A.face.map B.axis).erase (B.axis A.center)
    rw [x.center]
    exact Finset.erase_subset_erase _ (Finset.map_subset_map.mpr x.face)
  have hb : (r x.a).buffer ≤ (r A).buffer :=
    Finset.sum_le_sum_of_subset_of_nonneg leaves fun _ _ _ => Spoke.cash_nonneg ..
  change (r x.a).ceil B.toContext ≤ (r A).ceil B.toContext
  exact sub_le_sub_right (add_le_add_right hb _) _

lemma luff_low (q) :
    ((B.luff D Y A).X q).ceil ≤ ((B.skiff D Y A).X q).ceil :=
  letI : Nonempty A.Bud := ⟨A.crown⟩
  ciSup_le fun x => B.wool_low D Y A x q

end Basin
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
