module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Detection.Signal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Detection.Bus
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorLength

/-! # Link the Taylor signal through a core bundle -/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Finset _root_.CategoryTheory CategoryTheory Limits MonoidalCategory
open scoped Classical
open BSD.H.Mat

namespace BSD.P2.Detection
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H SharedCat

variable {F : Level} {I : Type} {A : Arith} {depth : Pole → Depth A}

section

variable {r : Rate} (act : Action depth F r)

lemma act_sum {K : Type*} (f : K → Box r) (hf : ∀ i, Allowed F (f i)) (s : Finset K) :
    Allowed F (∑ i ∈ s, f i) ∧ act.act (∑ i ∈ s, f i) = ∑ i ∈ s, act.act (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [Allowed.zero]
  | insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,act.add (hf i) ih.1,ih.2]
    exact ⟨(hf i).add ih.1,rfl⟩

variable {X Y Z W : A.C} (f : GenHom X Y)

lemma gt_add (g h : GenHom Z W) : genTensor f (g+h) = genTensor f g + genTensor f h := by
  simp [genTensor,tensorHom_def]

lemma gt_sub (g h : GenHom Z W) : genTensor f (g-h) = genTensor f g - genTensor f h := by
  rw [eq_sub_iff_add_eq, ← gt_add, sub_add_cancel]

lemma gt_sum {K : Type*} [Fintype K] (g : K → GenHom Z W) :
    genTensor f (∑ i, g i) = ∑ i, genTensor f (g i) := by
  simp only [genTensor,tensor_sum,Preadditive.sum_comp,Preadditive.comp_sum]

lemma carries_tensor {d e : Depth A} (φ : X ⟶ Y) {g : GenHom Z W}
    (hg : Carries d e g) : Carries d e (genTensor (A.η.map φ) g) := by
  simpa using (Carries.map (d := 0) φ).tensor hg

end

variable {p : BudgetPlan F I} {b : ℕ}
variable (data : Data depth F)
variable (s : Signal p b) (a : Action depth F s.r)
variable {X Y Z : A.C}

def wave (f : X ⟶ Y) (M : Box s.r) := genTensor (A.η.map f) (a.act M)

lemma exists_entry (f : X ⟶ Y) (i j)
    (hf : Carries 0 (depth (p.w i j)) (A.η.map f)) :
    ∃ t : X ⊗ a.obj ⟶ Y ⊗ a.obj,
      A.η.map t = wave s a f (s.C i j) ∧
      (i ≠ j → (depth p.d).redMap t = 0) ∧
      (i = j → size (imageSubobject ((depth p.d).redMap t)) =
        size (imageSubobject ((depth p.d).redMap f))) := by
  classical
  by_cases h : i = j
  · subst j
    refine ⟨f ▷ _, ?_, fun h => (h rfl).elim, fun _ => ?_⟩
    · rw [wave,s.diag,a.one]
      simpa using (genTensor_map f (𝟙 a.obj)).symm
    · rw [Depth.redMap_whiskerRight,Depth.size_image_redTensorMap_id_right,
        a.rank,mul_one]
  · have hc := hf.tensor (a.carries (p.w_eff i j) p.d_eff (s.off h))
    rw [add_comm (depth (p.w i j)), Carries.shift_iff,Carries.from_zero_iff] at hc
    obtain ⟨u,hu⟩ := hc
    refine ⟨_,hu,fun _ => ?_,fun h' => (h h').elim⟩
    rw [Depth.redMap_comp,Depth.redMap_tr_self,comp_zero]

include data

/-- Left or right factor entry admits a location. -/
lemma exists_node [Bundle X] (f : X ⟶ Y) (M : Box s.r)
    (h : Budget F s.err M) :
    ∃ t, Locates (depth p.e) (wave s a f M) t := by
  have hc := a.carries s.err_eff .zero (M := M) (by simpa)
  rw [data.zero] at hc
  exact (carries_tensor f hc).exists_locates (data.coprm p.e_eff s.err_eff s.sep)

lemma residue_entry (f : X ⟶ Y) (i j) :
    Locates (depth p.e) (wave s a f (s.C i j - ∑ c, s.R j c * s.L i c)) 0 := by
  have he := s.err_eff
  have hw := p.w_eff i j
  have he' := data.coprm p.e_eff he s.sep
  apply (carries_tensor f
    (a.carries (hw.add (he.add he)) p.e_eff (s.residue i j))).locates_zero
  rw [data.add hw (he.add he),data.add he he]
  exact (data.coprm p.e_eff hw (p.w_sep i j)).add_right (he'.add_right he')

omit data in
lemma sig_allow (i j) : Allowed F (s.C i j) := by
  by_cases h : i = j
  · subst j; rw [s.diag]; exact .one
  · exact (s.off h).allows ((p.w_eff i j).valid.sub p.d_eff.valid)

lemma transfer (f : X ⟶ Z) (g : Z ⟶ Y) (i j)
    (l : Fin b → ((depth p.e).red (X ⊗ a.obj) ⟶ (depth p.e).red (Z ⊗ a.obj)))
    (r : Fin b → ((depth p.e).red (Z ⊗ a.obj) ⟶ (depth p.e).red (Y ⊗ a.obj)))
    (hl : ∀ c, Locates (depth p.e) (wave s a f (s.L i c)) (l c))
    (hr : ∀ c, Locates (depth p.e) (wave s a g (s.R j c)) (r c)) :
    Locates (depth p.e) (wave s a (f ≫ g) (s.C i j)) (∑ c, l c ≫ r c) := by
  have hL c := (s.left i c).allows s.err_eff.valid
  have hR c := (s.right j c).allows s.err_eff.valid
  obtain ⟨h1,h2⟩ := act_sum a _ (fun c => (hR c).mul (hL c)) univ
  have hs : Locates (depth p.e) (wave s a (f ≫ g) (∑ c, s.R j c * s.L i c))
      (∑ c, l c ≫ r c) := by
    rw [wave,h2,gt_sum]
    apply Locates.sum; intro c _
    rw [a.mul (hR c) (hL c),Functor.map_comp, ← genTensor_comp]
    exact (hl c).comp (hr c)
  have h := residue_entry data s a (f ≫ g) i j
  rw [wave,a.sub (sig_allow s i j) h1,gt_sub] at h
  simpa only [wave, sub_add_cancel,zero_add] using h.add hs

omit data

variable [Fintype I] {U V Q : I → A.C}
variable [∀ i, Neutral (U i)] [∀ i, Bundle (V i)]
variable [Bundle Z]
variable [∀ i, Neutral (Q i)] (q : ∀ i, Q i ⟶ V i) [∀ i, Epi (A.η.map (q i))]

include data s q

public theorem link (f : ∀ i, U i ⟶ Z) (g : ∀ j, Z ⟶ V j)
    (h : ∀ i j, Carries 0 (depth (p.w i j)) (A.η.map (f i ≫ g j))) :
    (∑ i, size (imageSubobject ((depth p.d).redMap (f i ≫ g i)))) * (depth p.e).cost ≤
      (b * (mass Z * (depth p.e).cost) + ∑ j, deg (V j)) * (depth p.d).cost := by
  obtain ⟨a⟩ := data.action s.r
  choose t hw hoff hdiag using fun i j => exists_entry s a _ i j (h i j)
  choose l hl using fun i c => exists_node data s a (f i) _ (s.left i c)
  choose r hr using fun j c => exists_node data s a (g j) _ (s.right j c)
  have hc (i j) : (depth p.e).redMap (t i j) = ∑ c, l i c ≫ r j c := by
    have hloc := Locates.map (v := depth p.e) (t i j)
    rw [hw] at hloc
    exact hloc.unique (transfer data s a _ _ i j _ _ (hl i) (hr j))
  have epi (i) : Epi (A.η.map (q i ▷ a.obj)) := by
    rw [← tensorHom_id, ← genTensor_map, genTensor]
    rw [A.η.map_id,tensorHom_id]
    infer_instance
  simpa only [hdiag,deg_tensor,deg_eq_zero a.obj,mass_tensor,a.rank,
    mul_zero,zero_add,mul_one] using bus (depth p.d) (depth p.e) t hoff
      (fun i => q i ▷ a.obj) l (fun c j => r j c) hc


end BSD.P2.Detection

end OAI.NumberTheory.BirchSwinnertonDyer
