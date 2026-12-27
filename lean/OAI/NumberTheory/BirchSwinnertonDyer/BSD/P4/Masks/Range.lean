module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Gear
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthBasic
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Exact

/-!
# The literal masks

The picked matrices are not just auxiliary: they act by Laurent
projectors! For one side S, their **range** in Laurent duration is
forced into all kernels at the complementary side, by a sharp budget
of dimensions. This will serve also for the global splitting argument
on perturbed depths.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open P2 P3.Jets Count Filter SharedCat _root_.CategoryTheory CategoryTheory Limits

variable {F : Level}

private lemma kernel_localize (z : Place F)
    {I J K : Type} [Fintype I] [Fintype J] (T : Matrix J I Qbar) (R : Matrix K I Qbar)
    (hT : ∀ i j, T i j ∈ F.toIntermediateField)
    (hk : ∀ x, T.mulVec x = 0 → R.mulVec x = 0)
    (x) (hx : (T.map (localize F z)).mulVec x = 0) :
    (R.map (localize F z)).mulVec x = 0 := by
  classical
  let t := T.toLin'
  obtain ⟨l,hl⟩ := LinearMap.exists_extend
    ((t.ker.liftQ R.toLin' (fun x => hk x)).comp t.quotKerEquivRange.symm.toLinearMap)
  let L := Matrix.toLin'.symm l
  have eq : R = L*T := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, LinearEquiv.apply_symm_apply]
    apply LinearMap.ext; intro y
    change _ = (l.comp t.range.subtype) ⟨t y,⟨y,rfl⟩⟩
    rw [hl, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  have eq' : R.map (localize F z) = L.map (localize F z) * T.map (localize F z) := by
    rw [eq]
    ext
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum]
    apply Finset.sum_congr rfl; intro _ _
    rw [mul_comm, localize_mul F z (hT _ _), mul_comm]
  rw [eq', ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]

namespace Gear
open Module

section
variable {σ : Scale} {c : Coords σ} {L : Type} [Field L]

abbrev vol (U : Spaces c L) := dimVol σ (fun n => finrank L (U n))

lemma vol_inf (U V : Spaces c L) : vol U + vol V - c.volume ≤ vol (U ⊓ V) := by
  rw [sub_le_iff_le_add']
  refine le_of_tendsto_of_tendsto ((tendsto_dimVol_finrank _).add (tendsto_dimVol_finrank _))
    (c.fits.add (tendsto_dimVol_finrank _)) ?_
  filter_upwards with n
  rw [← add_div, ← add_div, ← mul_add, ← mul_add]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (σ.s_pos n).le
  rw [← Nat.cast_add, ← Nat.cast_add, Nat.cast_le,
    ← Submodule.finrank_sup_add_finrank_inf_eq]
  refine Nat.add_le_add_right ?_ _
  simpa [Index.card] using Submodule.finrank_le (U n ⊔ V n)

lemma vol_range (M : Mat c c L) (U : Spaces c L)
    (h : ∀ᶠ n in σ.f, U n ≤ (M n).mulVecLin.ker) :
    vol (c := c) (fun n => (M n).mulVecLin.range) + vol U ≤ c.volume := by
  refine le_of_tendsto_of_tendsto ((tendsto_dimVol_finrank _).add (tendsto_dimVol_finrank _))
    c.fits ?_
  filter_upwards [h] with n hn
  rw [← add_div, ← mul_add]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (σ.s_pos n).le
  rw [← Nat.cast_add, Nat.cast_le]
  have eq := LinearMap.finrank_range_add_finrank_ker (M n).mulVecLin
  rw [finrank_pi] at eq
  exact le_trans (Nat.add_le_add_left (Submodule.finrank_mono hn) _) eq.le

lemma vol_top : vol (⊤ : Spaces c L) = c.volume := by
  apply congrArg (dimVol σ)
  ext n
  change finrank L (⊤ : Submodule L (c n → L)) = _
  simp [Index.card]

end

variable {I : Type} [Fintype I] {A : Program Unit}
  {T : Table (A.P ()) (A.a ()) I} {u : Factorial}
  (z : Place F)
variable {P : Plate A F () I}

variable (g : Gear u F A P.toTable) (hP : P.Full)

def zeros (g : Gear u F A T) (i : I) : Spaces (A.coords u F) z.Completion :=
  (A.canvas u F).localKers A.P A.a z () (T.pt i) (g.rows i)

def van (g : Gear u F A T) (S : Set I) : Spaces (A.coords u F) z.Completion :=
  ⨅ i ∈ S, g.zeros z i

def picked (g : Gear u F A T) (S : Set I) : Spaces (A.coords u F) z.Completion :=
  fun n => (Loc z (g.pick S) n).mulVecLin.range

lemma kills_local (i : I) :
    ∀ᶠ n in u.f, ∀ x ∈ g.zeros z i n, (Loc z (g.pick {i}) n).mulVec x = 0 := by
  classical
  rw [show g.pick {i} = g.part i by simp [pick]]
  exact (g.kills i).mono fun _ hn _ hx =>
    kernel_localize z _ _ (Canvas.matrix_mem A.P A.a F () (P.pt i) (P.good i) _ _ _) hn _ hx

lemma as_span (h i) :
    ((P.chart u z).jet i).van h (P.dep i) =
      (A.coords u F).span F z h (g.zeros z i) := by
  have hw : (A.canvas u F).Rows (g.rows i) (P.dep i)⁺ := by
    rw [posPart_of_nonneg (P.pos i).le]; exact g.rows_asymp i
  exact (A.canvas u F).van_localJet A.P A.a z () (P.pt i) A.pos (P.good i) hw h

lemma turn_singleton (h i) :
    ((P.chart u z).jet i).van h (P.dep i) ≤ kernelSubobject (g.turn z h {i}) :=
  (g.as_span ..).le.trans (span_le_laur_kernel (g.pick_loc z h {i}) (g.kills_local z i))

lemma loc_empty (g : Gear u F A T) : Loc z (g.pick ∅) = 0 := by
  classical
  simp only [pick, Set.toFinset_empty, Finset.sum_empty]
  ext; exact map_zero (localize F z)

lemma loc_insert (g : Gear u F A T) (S) (i : I) (hi : i ∉ S) :
    Loc z (g.pick (insert i S)) = Loc z (g.pick {i}) + Loc z (g.pick S) := by
  classical
  rw [← loc_add]
  simp [pick, Finset.sum_insert, hi]

lemma turn_kills (g : Gear u F A P.toTable) (h S) :
    (P.chart u z).K h S ≤ kernelSubobject (g.turn z h S) := by
  induction S, S.toFinite using Set.Finite.induction_on with
  | empty =>
    simp only [turn, loc_empty, laur_zero]
    exact le_kernelSubobject _ _ (by simp)
  | @insert i S hi _ ih =>
    have h1 := ((P.chart u z).K_le (h := h) (Set.mem_insert i S)).trans (g.turn_singleton z h i)
    have h2 := ((P.chart u z).K_anti h (Set.subset_insert i S)).trans ih
    apply le_kernelSubobject
    have eq : g.turn z h (insert i S) = g.turn z h {i} + g.turn z h S := by
      rw [turn, loc_insert _ _ _ _ hi, laur_add (g.pick_loc z h {i}) (g.pick_loc z h S)]
      rfl
    rw [eq, Preadditive.comp_add, Subobject.le_kernel_iff.mp h1, Subobject.le_kernel_iff.mp h2, add_zero]

open Subobject

lemma push_turn (g : Gear u F A P.toTable) (h S) :
    ((P.chart u z).K h Sᶜ).push (g.turn z h S) =
      ((P.chart u z).K h Sᶜ).push ((A.run u F z).incl (g.up z h)) := by
  rw [← g.turn_compl z h S]
  unfold push
  congr 1
  rw [Preadditive.comp_add, le_kernel_iff.mp (g.turn_kills z h Sᶜ), add_zero]

lemma lands (h S) :
    imageSubobject (g.turn z h S) ≤
      (A.coords u F).span F z (h + g.rough.down F z) (g.picked z S) :=
  laur_le_span (g.pick_loc z h S) (.of_forall fun _ x => ⟨x,rfl⟩)

lemma scan (h S) :
    (P.chart u z).K h Sᶜ ≤ (A.coords u F).span F z h (g.picked z S) := by
  rw [← Coords.pull_span _ (g.up z h), ← push_le_iff_le_pull, ← g.push_turn z h S]
  refine (push_mono _ le_top).trans ?_
  rw [push_top]
  exact g.lands ..

lemma silent (h S) :
    (A.coords u F).span F z h (g.van z S) ≤ (P.chart u z).K h S :=
  le_iInf₂ fun i hi => le_trans ((A.coords u F).span_mono
    (.of_forall (show g.van z S ≤ g.zeros z i from iInf₂_le i hi))) (g.as_span z h i).ge

lemma score (S) :
    vol (g.picked z S) + vol (g.van z S) ≤ (A.coords u F).volume := by
  refine vol_range _ _ ?_
  induction S, S.toFinite using Set.Finite.induction_on with
  | empty =>
    rw [loc_empty]
    exact .of_forall fun _ _ _ => Matrix.zero_mulVec _
  | @insert i S hi _ ih =>
    rw [loc_insert _ _ _ _ hi, van, iInf_insert]
    filter_upwards [ih, g.kills_local z i] with n ih hn x hx
    change (_ + _ : Matrix ..).mulVec x = 0
    rw [Matrix.add_mulVec, hn x hx.1, zero_add]
    exact ih hx.2

include hP
open Classical

lemma mass (S : Set I) :
    (1 - (∑ i ∈ S.toFinset, P.dep i) / (A.a () : ℝ)) * (A.coords u F).volume ≤
      vol (g.van z S) := by
  induction S, S.toFinite using Set.Finite.induction_on with
  | empty => simp [van, vol_top]
  | @insert i S hi _ ih =>
    rw [van, iInf_insert]
    apply le_trans _ (vol_inf _ (g.van z S))
    have eq := (A.canvas u F).dimVol_localKers A.P A.a z () _ A.pos
      (P.good i) (g.rows_asymp i)
    rw [max_eq_right (sub_nonneg.mpr ((div_le_one (by exact_mod_cast hP.pos)).mpr
      (hP.dep_le i)))] at eq
    change vol (g.zeros z i) = (1 - P.dep i / (A.a () : ℝ)) * (A.coords u F).volume at eq
    simp only [Set.toFinset_insert]
    rw [eq, Finset.sum_insert (by simpa), add_div]
    linarith

/-- At once: length of any subset read, presentation by simultaneous
kernels, and range identification (recovery on the complementary set). -/
lemma budget (h) (S : Set I) :
    (A.coords u F).span F z h (g.van z Sᶜ) = (P.chart u z).K h Sᶜ ∧
    (P.chart u z).K h Sᶜ = (A.coords u F).span F z h (g.picked z S) ∧
    ∀ d, size ((A.run u F z).image d ((P.chart u z).K h Sᶜ)) =
      (∑ i ∈ S.toFinset, P.dep i) / (A.a () : ℝ) * len ((A.run u F z).slot h d) := by
  let q := (∑ i ∈ S.toFinset, P.dep i) / (A.a () : ℝ)
  have upper : vol (g.picked z S) ≤ q * (A.coords u F).volume := by
    dsimp only [q]
    linarith [g.score z S, g.mass z hP S]
  have lower := g.mass z hP Sᶜ
  rw [show 1 - _ = q from sub_eq_iff_eq_add'.mpr (by
      dsimp only [q]
      rw [← add_div, Set.toFinset_compl, Finset.sum_compl_add_sum, hP.total,
        div_self (by exact_mod_cast hP.pos.ne')])] at lower
  have s := g.silent z h Sᶜ
  have t := g.scan z h S

  let sz d := size ∘ (A.run u F z).image (h := h) d
  let b d := q * len ((A.run u F z).slot h d)
  have U d : sz d ((A.coords u F).span F z h (g.picked z S)) ≤ b d := by
    unfold sz b Program.run Function.comp
    rw [Coords.image_span, size_slotSpan, Run.len_slot, Coords.run_weight, mul_comm (max d 0),
      ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right upper (by positivity)) (le_max_right _ _)
  have L d : b d ≤ sz d ((A.coords u F).span F z h (g.van z Sᶜ)) := by
    unfold sz b Program.run Function.comp
    rw [Coords.image_span, size_slotSpan, Run.len_slot, Coords.run_weight, mul_comm (max d 0),
      ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right lower (by positivity)) (le_max_right _ _)
  have m d : Monotone (sz d) := fun _ _ le => size_mono ((A.run u F z).image_mono d le)
  refine ⟨Run.eq_of_size _ s (fun d =>
      le_antisymm (m d s) ((m d t).trans ((U d).trans (L d)))),
    Run.eq_of_size _ t (fun d =>
      le_antisymm (m d t) (((U d).trans (L d)).trans (m d s))), fun d =>
    le_antisymm ((m d t).trans (U d)) ((L d).trans (m d s))⟩

lemma sends (h S) :
    imageSubobject (g.turn z h S) ≤ (P.chart u z).K (h+g.rough.down F z) Sᶜ :=
  (g.lands z h S).trans (g.budget z hP _ S).2.1.ge

include g in
lemma light : (P.chart u z).Light := by
  intro S h d
  have l := (g.budget z hP h Sᶜ).2.2 d
  rw [compl_compl] at l
  rw [l, (g.budget z hP h S).2.2 d, ← add_mul, ← add_div, Set.toFinset_compl,
    Finset.sum_compl_add_sum, hP.total, div_self (by exact_mod_cast hP.pos.ne'), one_mul]

end Gear
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks
