module

public import OAI.NumberTheory.BSD.MRP.StencilLaw
public import OAI.NumberTheory.BSD.Cat.Grid.CutDefs
public import OAI.NumberTheory.BSD.Cat.Mat.Reindex
import OAI.NumberTheory.BSD.MRP.SpanMore
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic
import OAI.NumberTheory.BSD.Cat.ScaleDefs
import OAI.NumberTheory.BSD.Cat.CutPi
import OAI.NumberTheory.BSD.Cat.Mat.Biproduct
import OAI.NumberTheory.BSD.Cat.TensPi
import OAI.NumberTheory.BSD.Cat.IsoCut

/-!
# Exact laws of stencil grading

We check validity of the composite stencil spans and the naturality
and conservation laws of stencil grading, including contraction of
permutation bit cost.
-/

public section

open OAI.NumberTheory.ShaFiniteness Stage Stage.Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.MRP
variable {C : Stage} [C.Tensor]

section
variable [C.Full] {X Y : C.Obj} {ι : Type*} [Finite ι]

theorem box_iSup_left (U : ι → X.Cut) (V : Y.Cut) :
    (⨆ i, U i) ⊗ₛ V = ⨆ i, U i ⊗ₛ V := by
  let := Fintype.ofFinite ι
  rw [← Finset.sup_univ_eq_iSup, Cut.finset_sup_tens, Finset.sup_univ_eq_iSup]

theorem box_iSup_right (U : X.Cut) (V : ι → Y.Cut) :
    U ⊗ₛ (⨆ i, V i) = ⨆ i, U ⊗ₛ V i := by
  let := Fintype.ofFinite ι
  rw [← Finset.sup_univ_eq_iSup, Cut.tens_finset_sup, Finset.sup_univ_eq_iSup]

end

namespace Stencil
variable {R S : Type} [Finite S] {Y : C.Obj}
    {ok : R → S → Prop} (D : Stencil Y ok) (X : S → C.Obj)

section Assembly
variable [C.Full]

theorem span_range [DecidableEq S] (r : R) :
    ((D.span X).incl r).range =
      ⨆ a : {s // ok r s}, (single X a.val).range ⊗ₛ (D.left r a).range := by
  classical
  rw [← Hom.map_top, ← Cut.pi_top, Cut.pi_eq_iSup, Hom.map_iSup]
  simp_rw [← Hom.comp_map, D.span_incl_single, Hom.map_top, Hom.range_tens]

theorem box_le_span_range [DecidableEq S] (s : S) (r : {r // ok r s}) :
    (single X s).range ⊗ₛ ((D.sector s).incl r).range ≤
      ((D.span X).incl r.val).range := by
  rw [D.span_range]
  exact le_iSup_of_le ⟨s, r.property⟩ le_rfl

variable [Finite R] [Preorder R]

theorem box_le_span_prior [DecidableEq S] (s : S) (r : {r // ok r s}) :
    (single X s).range ⊗ₛ (D.sector s).prior r ≤ (D.span X).prior r.val := by
  have e : (D.sector s).prior r =
      ⨆ i : {i // i < r}, ((D.sector s).incl i.val).range := by
    symm
    exact iSup_subtype
  rw [e, box_iSup_right]
  exact iSup_le fun i => (D.box_le_span_range X s i.val).trans
    ((D.span X).range_le_prior i.property)

variable {D}

theorem Valid.span_cover (h : D.Valid) :
    (⨆ r, ((D.span X).incl r).range) = ⊤ := by
  classical
  have e : (⊤ : (C.pi X).Cut) = ⨆ s, (single X s).range := by
    rw [← Cut.pi_top, Cut.pi_eq_iSup]
    simp_rw [Hom.map_top]
  refine top_unique ?_
  rw [← Cut.top_tens_top, e, box_iSup_left]
  refine iSup_le fun s => ?_
  rw [← (h s).cover, box_iSup_right]
  exact iSup_le fun r => le_iSup_of_le r.val (D.box_le_span_range X s r)

theorem Valid.span_kernel (h : D.Valid) (r : R) :
    ((D.span X).incl r).map ((D.span X).proj r).ker ≤ (D.span X).prior r := by
  classical
  rw [D.span_proj, Cut.piMap_ker, Cut.pi_eq_iSup, Hom.map_iSup]
  refine iSup_le fun a => ?_
  have ha : Function.Surjective (D.right r a) := (h a).surj _
  rw [← Hom.comp_map]
  change ((D.span X).incl r ∘ₒ single (D.sources X r) a).map _ ≤ _
  rw [D.span_incl_single, Hom.ker_id_tens_of_surjective ha, Hom.map_tens, Hom.map_top]
  exact le_trans (Cut.tens_mono le_rfl ((h a).kernel ⟨r, a.property⟩))
    (D.box_le_span_prior X a.val _)

theorem Valid.span_mass [C.TensorVol] (h : D.Valid) :
    ∑ᶠ r, ((D.span X).layer r).vol = (C.pi X ⊗ₒ Y).vol := by
  classical
  let := Fintype.ofFinite S
  let := Fintype.ofFinite R
  simp_rw [finsum_eq_sum_of_fintype]
  change ∑ r, (C.pi (D.lanes X r)).vol = _
  simp_rw [TensorVol.vol_tens, vol_pi, lanes, TensorVol.vol_tens]
  let e : (Σ r, {s // ok r s}) ≃ (Σ s, {r // ok r s}) :=
    { toFun := fun x => ⟨x.2.val, x.1, x.2.property⟩
      invFun := fun x => ⟨x.2.val, x.1, x.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.sum_sigma', Finset.sum_mul]
  let f (x : Σ s, {r // ok r s}) := (X x.1).vol * ((D.sector x.1).layer x.2).vol
  refine (e.sum_comp f).trans ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun s _ => ?_
  dsimp only [f]
  rw [← Finset.mul_sum, ← finsum_eq_sum_of_fintype, (h s).mass]

theorem Valid.span [C.TensorVol] (h : D.Valid) : (D.span X).Valid where
  surj r := by
    rw [D.span_proj]
    exact Hom.surjective_piMap fun a => Hom.id_tens_surjective ((h a).surj _) _
  cover := h.span_cover X
  kernel := h.span_kernel X
  mass := h.span_mass X

end Assembly

variable {X}

section Naturality
variable {X' : S → C.Obj}

private theorem intertwines (f : ∀ s, X s ⟶ₒ X' s) :
    (D.span X).Intertwines (D.span X') (Hom.piMap f ⊗ₕ Y.id)
      (fun r => Hom.piMap fun a : {s // ok r s} => f a.val ⊗ₕ (D.target r a).id) := by
  classical
  intro r
  refine ⟨Hom.piMap (fun a => f a.val ⊗ₕ (D.source r a).id), ?_, ?_⟩
  · rw [D.span_incl, D.span_incl, Hom.descPi_piMap, Hom.comp_descPi]
    simp only [Hom.tens_comp_tens, Hom.piMap_single, Hom.id_comp, Hom.comp_id]
  · rw [D.span_proj, D.span_proj, Hom.piMap_comp, Hom.piMap_comp]
    simp only [Hom.tens_comp_tens, Hom.id_comp, Hom.comp_id]

variable [C.Full] [Preorder R]

theorem map_gradeCut_le (f : ∀ s, X s ⟶ₒ X' s)
    {U V} (h : (Hom.piMap f).map U ≤ V) (r : R) :
    (Hom.piMap fun a : {s // ok r s} => f a.val ⊗ₕ (D.target r a).id).map (D.gradeCut U r) ≤
      D.gradeCut V r :=
  (D.intertwines f).map_gradeCut_le r (Y.tensRight.map_le_cut h)

theorem gradeCut_mono {U V : (C.pi X).Cut} (h : U ≤ V) (r : R) :
    D.gradeCut U r ≤ D.gradeCut V r :=
  (D.span X).gradeCut_mono r (Y.tensRight.cut_mono h)

theorem mask (s : Set S) {U V : (C.pi X).Cut} (h : (maskHom X s).map U ≤ V)
    (r : R) :
    (maskHom (D.lanes X r) {a | a.val ∈ s}).map (D.gradeCut U r) ≤ D.gradeCut V r := by
  classical
  let f (i : S) : (X i).End := if i ∈ s then (X i).id else 0
  have hf : maskHom X s = Hom.piMap f := by
    refine Hom.ext fun x => funext fun i => ?_
    change maskHom X s x i = f i (x i)
    rw [maskHom_apply]
    unfold f
    split <;> rfl
  have hg : maskHom (D.lanes X r) {a | a.val ∈ s} =
      Hom.piMap (fun a => f a.val ⊗ₕ (D.target r a).id) := by
    refine Hom.ext fun x => funext fun a => ?_
    change _ = (f a.val ⊗ₕ (D.target r a).id) (x a)
    by_cases ha : a.val ∈ s <;>
      simp only [maskHom_apply, Set.mem_ofPred, f, ha, ↓reduceIte, id_tens_id, Hom.zero_tens] <;>
      rfl
  rw [hf] at h
  rw [hg]
  exact D.map_gradeCut_le f h r

end Naturality

variable [C.Full] [C.TensorVol]

theorem embed_ext (Y : C.Obj) {Z : C.Obj} :
    Embed Y.vol (Y.tensRight.cut (X := Z)) where
  nonneg := Y.vol_nonneg
  top := Y.tensRight.cut_top
  mono := Y.tensRight.cut_mono
  len_eq := Y.scales_tensRight.len_cut
  inf := by
    let := C.tensorFlat_of_vol
    exact Y.tensRight.cut_inf

theorem cut_extF (Y : C.Obj) {Z : C.Obj} (F : Z.Flt) (t : ℝ) :
    cut (pushF Y.tensRight.cut F) t = Y.tensRight.cut (cut F t) :=
  (embed_ext Y).toPush.cut_push (Y := (Z ⊗ₒ Y).Flt) F t

namespace Valid
variable [LinearOrder R] {D} (h : D.Valid)
include h

section
variable [Finite R]

theorem cut_grade (F : (C.pi X).Flt) (r : R) (t : ℝ) :
    cut (D.grade F r) t = D.gradeCut (cut F t) r := by
  rw [grade, (h.span X).cut_gradeFlag, cut_extF]
  rfl

theorem gradeCut_bot (r : R) :
    D.gradeCut (X := X) ⊥ r = ⊥ := by
  rw [gradeCut, AddFun.cut_bot, (h.span X).gradeCut_bot]

theorem gradeCut_top (r : R) :
    D.gradeCut (X := X) ⊤ r = ⊤ := by
  rw [gradeCut, AddFun.cut_top, (h.span X).gradeCut_top]

/-- On cuts split by sectors, stencil grading is transparent. -/
theorem gradeCut_pi (U : ∀ s, (X s).Cut) (r : R) :
    D.gradeCut (Cut.pi U) r =
      Cut.pi (fun a => (D.target r a).tensRight.cut (U a.val)) := by
  apply le_antisymm
  · have hp : (Hom.piMap fun s => (U s).proj).map (Cut.pi U) ≤ ⊥ := by
      rw [Hom.gc _, Hom.comap_bot, Cut.piMap_ker]
      simp only [Cut.ker_proj, le_refl]
    have hg := D.map_gradeCut_le _ hp r
    rw [h.gradeCut_bot, Hom.gc _, Hom.comap_bot, Cut.piMap_ker] at hg
    simp_rw [Cut.ker_proj_tens_id] at hg
    simpa only [tensRight_cut] using hg
  · have hp : (Hom.piMap fun s => (U s).incl).map ⊤ ≤ Cut.pi U := by
      rw [Hom.map_top, Cut.piMap_range]
      simp only [Cut.range_incl, le_refl]
    have hg := D.map_gradeCut_le _ hp r
    rw [h.gradeCut_top, Hom.map_top, Cut.piMap_range] at hg
    exact hg

theorem grade_pi (F : ∀ s, (X s).Flt) (r : R) :
    D.grade (Flt.pi F) r =
      Flt.pi (fun a => pushF (D.target r a).tensRight.cut (F a.val)) := by
  apply cut_ext
  intro t
  rw [h.cut_grade, Flt.cut_pi, h.gradeCut_pi, Flt.cut_pi]
  simp_rw [cut_extF]

end

variable [Fintype R]

theorem sum_len_gradeCut (U : (C.pi X).Cut) :
    ∑ r, len (D.gradeCut U r) = Y.vol * len U :=
  ((h.span X).sum_len_gradeCut _).trans ((embed_ext Y).len_eq _)

theorem sum_len_grade (F : (C.pi X).Flt) :
    ∑ r, len (D.grade F r) = Y.vol * len F :=
  ((h.span X).sum_len_gradeFlag _).trans
    ((embed_ext Y).toGrade.len_push (Y := (C.pi X ⊗ₒ Y).Flt) F)

theorem sum_size_sq_grade (F : (C.pi X).Flt) :
    ∑ r, size (D.grade F r) ^ 2 = Y.vol * size F ^ 2 :=
  ((h.span X).sum_size_sq_gradeFlag _).trans
    ((embed_ext Y).toGrade.size_push_sq (Y := (C.pi X ⊗ₒ Y).Flt) F)

theorem sum_dist_sq_grade (F G : (C.pi X).Flt) :
    ∑ r, dist (D.grade F r) (D.grade G r) ^ 2 ≤ Y.vol * dist F G ^ 2 :=
  ((h.span X).sum_dist_sq_gradeFlag _ _).trans_eq
    ((embed_ext Y).dist_push_sq (Y := (C.pi X ⊗ₒ Y).Flt) F G)

end Valid
end Stencil
end OAI.NumberTheory.BSD.MRP

/-! ## Contraction of bit permutation cost

Consider grading on the sectors each repeated `I` times. Its inputs and
outputs can be rearranged (`swap`/`swapOut`) to copies, and furthermore
reindexed by any sector-dependent permutation. Naturality with respect to
the evaluations at copies shows that grading commutes with pulling back
along these operations after taking the same cut (or flag) on each copy:
it gives ≤, then we conclude equality by length.
-/

namespace OAI.NumberTheory.BSD.MRP.Stencil
noncomputable section

variable {C : Stage} {R S : Type} [Finite S]
    {Y : C.Obj} {ok : R → S → Prop} (D : Stencil Y ok)
    (X : S → C.Obj) (I : Type) [Finite I]

private abbrev times (s : S) : C.Obj :=
  C.copies I (X s)

private def swap :
    C.pi (times X I) ≅ₒ C.copies I (C.pi X) :=
  piSwap _

variable [C.Tensor]

private def swapOut (r : R) :
    C.pi (D.lanes (times X I) r) ≅ₒ C.copies I (C.pi (D.lanes X r)) :=
  (Iso.pi (fun _ => piTens _ _)).trans (swap (D.lanes X r) I)

variable [C.Full] [C.TensorVol] [Fintype R] [LinearOrder R]
    {D X I}

private theorem gradeCut_copies_aux (h : D.Valid) (τ : S → Equiv.Perm I)
    (U : (C.pi X).Cut) (r : R) :
    ((D.swapOut X I r).trans (ctrlReindex _ (τ ∘ Subtype.val))).hom.map
        (D.gradeCut (((swap X I).trans (ctrlReindex X τ)).symm.hom.map (Cut.pi (fun _ => U))) r) =
      Cut.pi (fun _ => D.gradeCut U r) := by
  let e := (swap X I).trans (ctrlReindex X τ)
  let z (r) := (D.swapOut X I r).trans (ctrlReindex _ (τ ∘ Subtype.val))
  let V := e.symm.hom.map (Cut.pi (fun _ => U))
  have le (r) : (z r).hom.map (D.gradeCut V r) ≤ Cut.pi (fun _ => D.gradeCut U r) := by
    refine Cut.le_pi.mpr fun i => ?_
    rw [← Hom.comp_map]
    let f (s) : times X I s ⟶ₒ X s := eval _ ((τ s).symm i)
    suffices (Hom.piMap f).map V ≤ U from D.map_gradeCut_le f this r
    change (eval _ i ∘ₒ e.hom).map V ≤ U
    have hv : e.hom.map V = Cut.pi (fun _ => U) := e.hom_map_eq_iff.mpr rfl
    rw [Hom.comp_map, hv, Cut.eval_map_pi]

  let := Fintype.ofFinite I
  have eq : ∑ r, len ((z r).hom.map (D.gradeCut V r)) =
      ∑ r, len (Cut.pi (fun _ : I => D.gradeCut U r)) := by
    simp_rw [Iso.hom_len_map]
    rw [h.sum_len_gradeCut]
    unfold V
    rw [Iso.hom_len_map]
    simp_rw [Cut.len_pi]
    rw [Finset.sum_comm, Finset.mul_sum, h.sum_len_gradeCut]
  apply eq_of_len_eq (le r)
  exact (Finset.sum_eq_sum_iff_of_le (fun a _ => len_mono (le a))).mp eq r (Finset.mem_univ _)

private theorem gradeCut_copies (h : D.Valid) (τ : S → Equiv.Perm I)
    (U : (C.pi X).Cut) (r : R) :
    (D.swapOut X I r).hom.map (D.gradeCut
        ((swap X I).symm.hom.map ((ctrlReindex X τ).hom.map (Cut.pi (fun _ => U)))) r) =
      (ctrlReindex _ (τ ∘ Subtype.val)).hom.map (Cut.pi (fun _ => D.gradeCut U r)) := by
  have he := gradeCut_copies_aux h (fun s => (τ s).symm) U r
  have e : ((fun s => (τ s).symm) ∘ (Subtype.val : {s // ok r s} → S)) =
      fun s => ((τ ∘ Subtype.val) s).symm := rfl
  rwa [e, ctrlReindex_symm, ctrlReindex_symm, Iso.symm_trans, Iso.trans_hom, Iso.trans_hom,
    Hom.comp_map, Hom.comp_map, Iso.hom_map_eq_iff, Iso.symm_symm, Iso.symm_symm] at he

private theorem gradeCut_copies_one (h : D.Valid) (U : (C.pi X).Cut) (r : R) :
    (D.swapOut X I r).hom.map
        (D.gradeCut ((swap X I).symm.hom.map (Cut.pi (fun _ => U))) r) =
      Cut.pi (fun _ => D.gradeCut U r) := by
  have he := gradeCut_copies h (1 : S → Equiv.Perm I) U r
  change Hom.map _ (D.gradeCut (Hom.map _ ((C.copies I _).id.map _)) _) = (C.copies I _).id.map _ at he
  rwa [Hom.id_map, Hom.id_map] at he

/-- Overlap of copies after grading as overlap of gradings with repeated sectors. -/
theorem Valid.permLen_gradeCut (h : D.Valid) (τ : S → Equiv.Perm I)
    (U V : (C.pi X).Cut) (r : R) :
    len (Cut.pi (fun _ : I => D.gradeCut U r) ⊓
        (ctrlReindex _ (τ ∘ Subtype.val)).hom.map (Cut.pi (fun _ => D.gradeCut V r))) =
      len (D.gradeCut ((piSwap (fun s (_ : I) => X s)).symm.hom.map
          (Cut.pi (fun _ => U))) r ⊓
        D.gradeCut ((piSwap (fun s (_ : I) => X s)).symm.hom.map
          ((ctrlReindex X τ).hom.map (Cut.pi (fun _ => V)))) r) := by
  rw [← gradeCut_copies h, ← gradeCut_copies_one h,
    ← Iso.hom_map_inf, Iso.hom_len_map]
  rfl

variable {κ : Type} [Finite κ]

private theorem grade_bits (h : D.Valid) (ρ : S → Equiv.Perm κ)
    (F : (C.pi X).Flt) (r : R) :
    (D.swapOut X (Bits κ) r).mapF (D.grade
        ((swap X (Bits κ)).symm.mapF ((bitPerm X ρ).mapF (Flt.copies (Bits κ) F))) r) =
      (bitPerm _ (ρ ∘ Subtype.val)).mapF (Flt.copies (Bits κ) (D.grade F r)) := by
  apply cut_ext
  intro t
  simp only [Iso.cut_mapF, h.cut_grade, Flt.cut_copies]
  exact gradeCut_copies h (fun s => Bits.reindex (ρ s)) _ _

private theorem grade_bits_one (h : D.Valid)
    (F : (C.pi X).Flt) (r : R) :
    (D.swapOut X (Bits κ) r).mapF
        (D.grade ((swap X (Bits κ)).symm.mapF (Flt.copies (Bits κ) F)) r) =
      Flt.copies (Bits κ) (D.grade F r) := by
  apply cut_ext
  intro t
  simp only [Iso.cut_mapF, h.cut_grade, Flt.cut_copies]
  exact gradeCut_copies_one h _ _

/-- Permutation cost contracts (in absolute length units with the
factor from extension by Y). -/
theorem Valid.perm (h : D.Valid) (ρ : S → Equiv.Perm κ) (F : (C.pi X).Flt) :
    ∑ r, permCost (ρ ∘ Subtype.val) (D.grade F r) ≤ Y.vol * permCost ρ F := by
  unfold permCost
  rw [← Finset.sum_div, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h' := h.sum_dist_sq_grade
    ((swap X (Bits κ)).symm.mapF (Flt.copies (Bits κ) F))
    ((swap X (Bits κ)).symm.mapF ((bitPerm X ρ).mapF (Flt.copies (Bits κ) F)))
  rw [Iso.dist_mapF] at h'
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun r _ => ?_)) h'
  rw [← grade_bits h, ← grade_bits_one h, Iso.dist_mapF]

theorem Valid.laws (h : D.Valid) (X : S → C.Obj) : D.Laws X where
  valid := h.span X
  cut_grade := h.cut_grade
  gradeCut_bot := h.gradeCut_bot
  gradeCut_top := h.gradeCut_top
  sum_len_gradeCut := h.sum_len_gradeCut
  sum_len_grade := h.sum_len_grade
  sum_size_sq_grade := h.sum_size_sq_grade
  mask := D.mask
  perm := h.perm
  gradeCut_mono := D.gradeCut_mono
  gradeCut_pi := h.gradeCut_pi
  grade_pi := h.grade_pi

end

theorem grading : Grading where
  laws h X := h.laws X

end OAI.NumberTheory.BSD.MRP.Stencil
