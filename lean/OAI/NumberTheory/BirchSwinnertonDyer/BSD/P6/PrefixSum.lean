module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Block
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Reindex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic

/-!
# Explicit fast sums in PCat and FCat
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.P3.Vol

universe w w' v u₀

namespace BSD.P6

open SharedCat

variable {I : Type*} {T : Type} [Finite T]

private lemma common_growth (P : T → Growth) :
    ∃ Q : Growth, ∀ t, ∀ x : ℝ, 0 ≤ x → P t x ≤ Q x := by
  classical
  have aux (s : Finset T) : ∃ Q : Growth, ∀ t ∈ s, ∀ x : ℝ, 0 ≤ x → P t x ≤ Q x := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert t s _ ih =>
        obtain ⟨Q,hQ⟩ := ih
        refine ⟨P t + Q, fun t' ht' x hx => ?_⟩
        rw [Growth.add_apply]
        rcases Finset.mem_insert.mp ht' with rfl|h
        · exact le_add_of_nonneg_right (by positivity)
        · exact (hQ _ h _ hx).trans (le_add_of_nonneg_left (by positivity))
  let := Fintype.ofFinite T
  simpa only [Finset.mem_univ, forall_true_left] using aux Finset.univ

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C] [Linear ℝ C]
variable {W : C} {b : PBase W I}

namespace PCat

variable (X : T → PCat b)

abbrev sumList (i : I) : RList := RList.sigma (fun t => (X t).l i)

abbrev sumInc (t : T) (i : I) : (X t).l i ↪ sumList X i :=
  ⟨fun a => ⟨t, a⟩, by intro a b h; cases h; rfl⟩

open Classical in
def sumMat : PMatrix (End W) (sumList X) (sumList X) :=
  PMatrix.of fun i ⟨t,r⟩ ⟨u,c⟩ => if h : t = u then (X t).e i r (h.symm ▸ c) else 0

@[simp] theorem sumMat_diag (i t r c) :
    sumMat X i ⟨t,r⟩ ⟨t,c⟩ = (X t).e i r c := by
  simp [sumMat]

theorem sumMat_ne (i) {t u : T} (h : t ≠ u) (r c) :
    sumMat X i ⟨t,r⟩ ⟨u,c⟩ = 0 := by
  simp [sumMat, h]

theorem sumMat_isBlock (t : T) :
    PMatrix.IsBlock (sumInc X t) (X t).e (sumMat X) where
  diag _ _ _ := sumMat_diag ..
  row := by
    rintro i r ⟨u,c⟩ hc
    have h : t ≠ u := by rintro rfl; exact hc ⟨c,rfl⟩
    exact sumMat_ne X i h _ _
  col := by
    rintro i ⟨u,r⟩ c hr
    have h : u ≠ t := by rintro rfl; exact hr ⟨r,rfl⟩
    exact sumMat_ne X i h _ _

theorem sumMat_vertical : (sumMat X).Vertical b where
  depth := by
    rintro i ⟨t,r⟩ ⟨u,c⟩ h
    by_cases heq : t = u
    · subst heq
      rw [sumMat_diag]
      exact (X t).depth i r c h
    exact sumMat_ne X i heq r c
  supported := by
    rintro i ⟨t,r⟩ ⟨u,c⟩
    by_cases heq : t = u
    · subst heq
      rw [sumMat_diag]
      exact (X t).supported ..
    rw [sumMat_ne X i heq]
    exact zero_mem _
  weight := by
    rw [weight_iff]
    choose P hP using fun t => weight_iff.mp (X t).weight
    obtain ⟨Q,hQ⟩ := common_growth P
    refine ⟨Q, ?_⟩
    rintro ⟨i,⟨t,r⟩,⟨u,c⟩⟩ h hh
    change ocost (sumMat X i ⟨t,r⟩ ⟨u,c⟩) _ ≤ _
    by_cases heq : t = u
    · subst heq
      rw [sumMat_diag]
      refine le_trans ?_ (hP t ⟨i,r,c⟩ h hh)
      exact ocost_mono _ (by gcongr; apply hQ; positivity)
    rw [sumMat_ne X i heq]
    exact (ocost_zero _).trans_le bot_le

theorem sumMat_idem : sumMat X * sumMat X = sumMat X := by
  apply PMatrix.ext; rintro i ⟨t,r⟩ c
  have h := sumMat_isBlock X t
  by_cases hc : c ∈ Set.range (sumInc X t i)
  · obtain ⟨c,rfl⟩ := hc
    exact ((h.mul h).diag i r c).trans (by rw [(X t).idem]; exact (h.diag i r c).symm)
  exact ((h.mul h).row i r c hc).trans (h.row i r c hc).symm

@[instance_reducible] def sumObj : PCat b where
  l := sumList X
  e := sumMat X
  format := PFormat.sigma _ (fun t => (X t).format)
  depth := (sumMat_vertical X).depth
  supported := (sumMat_vertical X).supported
  weight := (sumMat_vertical X).weight
  idem := sumMat_idem X

@[instance_reducible] def sumBlock (t : T) : Block (X t) (sumObj X) where
  inc := sumInc X t
  depth _ _ := rfl
  isBlock := sumMat_isBlock X t

variable [CostLinear ℝ C]

/-- The explicit sigma sum. -/
@[instance_reducible] def sum : FastSum X :=
  Block.sum (sumBlock X)
    (by rintro _ ⟨t,a⟩; exact ⟨t,a,rfl⟩)
    (fun t u h i a a' heq =>
      h (congrArg (fun p : sumList X i => p.1) heq))

instance : HasFastSums (PCat b) := ⟨fun X => ⟨sum X⟩⟩
instance : Limits.HasFiniteBiproducts (PCat b) := HasFastSums.hasFiniteBiproducts

@[simp] theorem forward_sum_ι (t : T) : Forward ((sum X).ι t) :=
  (sumBlock X t).forward_ι

@[simp] theorem forward_sum_π (t : T) : Forward ((sum X).π t) :=
  (sumBlock X t).forward_π

theorem sum_l : (sum X).obj.l = sumList X := rfl
theorem sum_e : (sum X).obj.e = sumMat X := rfl

variable {X} {Y : PCat b}

theorem sum_ι_comp_mat (t : T) (f : (sum X).obj ⟶ Y) (i r c) :
    ((sum X).ι t ≫ f).mat i r c = f.mat i r ⟨t,c⟩ :=
  congrArg (fun M => M i r c) ((sumBlock X t).ι_comp_mat f)

theorem sum_comp_π_mat (f : Y ⟶ (sum X).obj) (t : T) (i r c) :
    (f ≫ (sum X).π t).mat i r c = f.mat i ⟨t,r⟩ c :=
  congrArg (fun M => M i r c) ((sumBlock X t).comp_π_mat f)

@[simp] theorem sum_lift_mat (f : ∀ t, Y ⟶ X t) (i t r c) :
    ((sum X).lift f).mat i ⟨t,r⟩ c = (f t).mat i r c := by
  rw [← sum_comp_π_mat, FastSum.lift_π]

@[simp] theorem sum_desc_mat (f : ∀ t, X t ⟶ Y) (i r t c) :
    ((sum X).desc f).mat i r ⟨t,c⟩ = (f t).mat i r c := by
  rw [← sum_ι_comp_mat, FastSum.ι_desc]

theorem forward_sum_lift {f : ∀ t, Y ⟶ X t} (h : ∀ t, Forward (f t)) :
    Forward ((sum X).lift f) :=
  letI := Fintype.ofFinite T
  Forward.sum (fun t _ => (h t).comp (forward_sum_ι _ _))

theorem forward_sum_desc {f : ∀ t, X t ⟶ Y} (h : ∀ t, Forward (f t)) :
    Forward ((sum X).desc f) :=
  letI := Fintype.ofFinite T
  Forward.sum (fun t _ => (forward_sum_π _ _).comp (h t))

theorem forward_from_sum {f : (sum X).obj ⟶ Y} :
    Forward f ↔ ∀ t, Forward ((sum X).ι t ≫ f) := by
  refine ⟨fun h t => (forward_sum_ι _ _).comp h, fun h => ?_⟩
  rw [show f = _ from ((sum X).ext_from ((sum X).ι_desc (fun t => (sum X).ι t ≫ f))).symm]
  exact forward_sum_desc h

theorem forward_to_sum {f : Y ⟶ (sum X).obj} :
    Forward f ↔ ∀ t, Forward (f ≫ (sum X).π t) := by
  refine ⟨fun h t => h.comp (forward_sum_π _ _), fun h => ?_⟩
  rw [show f = _ from ((sum X).ext_to ((sum X).lift_π (fun t => f ≫ (sum X).π t))).symm]
  exact forward_sum_lift h

theorem sum_reindex {J : Type*} {c : PBase W J} {r} (hr : b.CanReindex c r)
    (X : T → PCat b) :
    (sum X).map (reindex hr) = sum (fun t => (reindex hr).obj (X t)) := rfl

end PCat

namespace FCat

variable [CostLinear ℝ C] (X : T → FCat b)

/-- Explicit sigma sum in the forward category. -/
@[instance_reducible] def sum : FastSum X where
  obj := .of (PCat.sum (fun t => (X t).obj)).obj
  ι t := ⟨_, PCat.forward_sum_ι _ t⟩
  π t := ⟨_, PCat.forward_sum_π _ t⟩
  ι_π_self t := Hom.ext ((PCat.sum _).ι_π_self t)
  ι_π_ne h := Hom.ext ((PCat.sum _).ι_π_ne h)
  ι_del t := (PCat.sum _).ι_del t
  π_del t := (PCat.sum _).π_del t
  total := by
    intro _
    apply Hom.ext; rw [hom_sum]
    exact (PCat.sum _).total

instance : HasFastSums (FCat b) := ⟨fun X => ⟨sum X⟩⟩
instance : Limits.HasFiniteBiproducts (FCat b) := HasFastSums.hasFiniteBiproducts

theorem sum_forget : (sum X).map (forget b) = PCat.sum (fun t => (X t).obj) := rfl

end FCat

end BSD.P6

end OAI.NumberTheory.BirchSwinnertonDyer
