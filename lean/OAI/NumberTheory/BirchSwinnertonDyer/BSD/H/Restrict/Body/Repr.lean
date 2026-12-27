module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Score

/-!
# Cone representation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Body
open SharedCat CAT P2
open H2 hiding score

variable {X : Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {V : Type} {wt : V → ℝ} (A : Body X wt)

def cuts : X ≃o Inds A.C :=
  OrderIso.ofSurjective
    (OrderEmbedding.ofMapLEIff (fun x => ⟨A.χ x,A.χ_ind x⟩) (fun _ _ => A.χ_le))
    (fun u =>
      let ⟨x,h⟩ := A.χ_onto u.isInd
      ⟨x,Inds.ext h⟩)

@[simp] theorem val_cuts (x) : (A.cuts x).val = A.χ x := rfl
@[simp] theorem size_cuts (x) : size (A.cuts x) = size x := A.χ_vol x

@[simp] theorem size_rev (u) : size (A.cuts.symm u) = size u := by
  simpa using (A.size_cuts (A.cuts.symm u)).symm

@[simp] theorem χ_rev (u) : A.χ (A.cuts.symm u) = u.val := by
  rw [← A.val_cuts, A.cuts.apply_symm_apply]

@[simp] theorem dist_cuts (x y) : dist (A.cuts x) (A.cuts y) = dist x y := by
  rw [LengthLattice.dist_eq, ← map_sup, ← map_inf,
    size_cuts,size_cuts, ← LengthLattice.dist_eq]

theorem dist_χ_sq (x y) : dist (A.χ x) (A.χ y)^2 = dist x y :=
  (Inds.dist_sq_val (A.cuts x) (A.cuts y)).trans (A.dist_cuts x y)

@[fun_prop] theorem continuous_χ : Continuous A.χ :=
  Inds.continuous_val.comp (isometry_iff_dist_eq.mpr A.dist_cuts).continuous

include A in
theorem cut_complete : CompleteSpace X :=
  IsometryEquiv.completeSpace
    ⟨A.cuts.toEquiv, isometry_iff_dist_eq.mpr A.dist_cuts⟩

@[simp] theorem mass_eq : mass A.C = size (⊤ : X) := by simpa using A.size_cuts ⊤

@[simp] theorem χ_bot : A.χ ⊥ = 0 := by
  rw [← A.val_cuts, map_bot, Inds.val_bot]

@[simp] theorem χ_top : A.χ ⊤ = shift 1 0 := by
  rw [← A.val_cuts, map_top, Inds.val_top]

@[simp] theorem χ_inf (x y) : A.χ (x ⊓ y) = A.χ x ⊓ A.χ y := by
  rw [← A.val_cuts, map_inf, Inds.val_inf, A.val_cuts,A.val_cuts]

@[simp] theorem χ_sup (x y) : A.χ (x ⊔ y) = A.χ x ⊔ A.χ y := by
  rw [← A.val_cuts, map_sup, Inds.val_sup, A.val_cuts,A.val_cuts]


def score (c : A.C) : Score X :=
  (H2.score c).map A.cuts.symm (.of_orderIso _)

@[simp] theorem cuts_level (c) (t) :
    A.cuts ((A.score c).level t) = threshold t c := A.cuts.apply_symm_apply _

theorem χ_level (c) (t) : A.χ ((A.score c).level t) = (threshold t c).val := by
  rw [← A.val_cuts,A.cuts_level]

@[simp] theorem score_le {c d} : A.score c ≤ A.score d ↔ c ≤ d := by
  simpa only [score, Score.le_def, Score.level_map,
    OrderIso.le_iff_le] using (score_le_score (x := c) (y := d))

theorem score_injective : Function.Injective A.score :=
  fun _ _ h => (A.score_le.mp h.le).antisymm (A.score_le.mp h.ge)

@[simp] theorem score_eq {c d} : A.score c = A.score d ↔ c = d := A.score_injective.eq_iff

@[simp] theorem score_zero : A.score 0 = 0 := by simp [score]

@[simp] theorem score_shift (t : ℝ) (c) : A.score (shift t c) = (A.score c).shift t := by
  simp [score]

@[simp] theorem score_scale (t : ℝ) (c) : A.score (scale t c) = (A.score c).scale t := by
  simp [score]

theorem score_const (t : ℝ) : A.score (shift t 0) = Score.const t := by simp

@[simp] theorem score_nonneg {c} : 0 ≤ A.score c ↔ 0 ≤ c := by rw [← A.score_zero,score_le]
@[simp] theorem score_nonpos {c} : A.score c ≤ 0 ↔ c ≤ 0 := by rw [← A.score_zero,score_le]

@[simp] theorem score_le_const {c t} : A.score c ≤ Score.const t ↔ c ≤ shift t 0 := by
  rw [← A.score_const,score_le]
@[simp] theorem const_le_score {c t} : Score.const t ≤ A.score c ↔ shift t 0 ≤ c := by
  rw [← A.score_const,score_le]

@[simp] theorem bounded_score {c} : (A.score c).Bounded ↔ Bound 0 c := by
  rw [← H2.bounded_score]
  simp [Score.Bounded]

@[simp] theorem score_χ (x) : A.score (A.χ x) = Score.ind x := by
  rw [score, ← A.val_cuts, score_ind,Score.map_ind,A.cuts.symm_apply_apply]

variable [CompleteSpace X]

@[simp] theorem score_inf (c d) : A.score (c ⊓ d) = A.score c ⊓ A.score d := by
  rw [score, H2.score_inf]
  exact Score.map_inf_of _ _ _ _ (map_inf _)

@[simp] theorem score_sup (c d) : A.score (c ⊔ d) = A.score c ⊔ A.score d := by
  rw [score, H2.score_sup]
  exact Score.map_sup_of _ _ _ _ (map_sup _)

@[simp] theorem score_plus (c d) : A.score (plus c d) = A.score c + A.score d := by
  rw [score,H2.score_plus]
  exact Score.map_add_of _ _ _ _ (map_inf _) (map_sup _)

@[simp] theorem law_score (c) : (A.score c).law = disp 0 c := by
  rw [← H2.law_score]
  exact Score.ext_real_Ici fun a => by simp [score, -H2.law_score]

theorem pair_score (c d) :
    (A.score c).pair (A.score d) = (H2.score c).pair (H2.score d) :=
  Score.ext_real_rect fun a b => by
    rw [Score.pair_rect,Score.pair_rect,score,score,Score.level_map,Score.level_map,
      ← map_inf,A.size_rev]

@[simp] theorem inner_score (c d) : (A.score c).inner (A.score d) = pair c d := by
  rw [← H2.inner_score]
  rw [Score.inner,A.pair_score]; rfl

@[simp] theorem score_l2 (c) : (A.score c).L2 := by
  rw [Score.L2,A.law_score]
  exact disp_memLp ..

@[simp] theorem score_l1 (c) : (A.score c).L1 := (A.score_l2 c).l1

@[simp] theorem trace_score (c) : (A.score c).trace = vol c := by
  rw [Score.trace,A.law_score,disp_zero_mean]

@[simp] theorem d₂_score (c d) : (A.score c).d₂ (A.score d) = dist c d := by
  rw [← H2.d₂_score, Score.d₂, A.pair_score]; rfl

@[simp] theorem deg_score (c x) : (A.score c).deg x = pair c (A.χ x) := by
  rw [← A.inner_score,A.score_χ,Score.inner_ind (A.score_l2 _)]


theorem exists_score {f : Score X} (hf : f.L2) : ∃ c, A.score c = f := by
  let g := f.map A.cuts (.of_orderIso _)
  have hg : g.law = f.law := Score.ext_real_Ici fun a => by simp [g]
  obtain ⟨c,hc⟩ := H2.exists_score (f := g) (by rwa [Score.L2,hg])
  refine ⟨c, Score.ext fun a => ?_⟩
  simp [score,hc,g]

def point : Score X → A.C := Function.invFun A.score

omit [CompleteSpace X] in
@[simp] theorem point_score (c) : A.point (A.score c) = c :=
  Function.leftInverse_invFun A.score_injective c

variable {f g : Score X}

theorem score_point (hf : f.L2) : A.score (A.point f) = f :=
  Function.invFun_eq (A.exists_score hf)

theorem point_add (hf : f.L2) (hg : g.L2) :
    A.point (f+g) = plus (A.point f) (A.point g) := by
  obtain ⟨c,rfl⟩ := A.exists_score hf
  obtain ⟨d,rfl⟩ := A.exists_score hg
  rw [← A.score_plus]
  simp only [point_score]

theorem point_scale (hf : f.L2) (t) : A.point (f.scale t) = scale t (A.point f) := by
  obtain ⟨c,rfl⟩ := A.exists_score hf
  rw [← A.score_scale, A.point_score,A.point_score]

theorem vol_point (hf : f.L2) : vol (A.point f) = f.trace := by
  rw [← A.trace_score,A.score_point hf]

theorem norm_point (hf : f.L2) : dist 0 (A.point f) = f.d₂ 0 := by
  rw [dist_comm, ← A.d₂_score, A.score_point hf,A.score_zero]

theorem norm_sq_point (hf : f.L2) : dist 0 (A.point f) ^ 2 = f.inner f := by
  rw [← pair_self, ← A.inner_score,A.score_point hf]

theorem bound_point (hf : f.Bounded) : Bound 0 (A.point f) := by
  rwa [← A.bounded_score,A.score_point hf.l2]

omit [CompleteSpace X] in
@[simp] theorem point_ind (x) : A.point (Score.ind x) = A.χ x := by
  rw [← A.score_χ,A.point_score]

omit [CompleteSpace X] in
@[simp] theorem point_zero : A.point 0 = 0 := by rw [← A.score_zero,A.point_score]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Body
