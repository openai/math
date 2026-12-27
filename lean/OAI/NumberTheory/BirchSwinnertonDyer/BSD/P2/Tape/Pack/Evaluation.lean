module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Pack.Book
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Damp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Loss
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Arith.ShiftAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Gap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Kernel

/-!
# Extra conditions via the joint evaluation

Fix an old phase profile J and an added list M of short phase profiles.
They are all disjoint (almost everywhere). We compute loss evaluating on the old kernel,
with target the direct sum of the new slots. This is an upper bound on
the sum of joint deficiency fees; these fees are genuine cokernel lengths
seen in reductions (we view them as colengths inside the reduced target).

Applies at width ≥ total mass, including equality. At the end we only
need strict > for the affine-remainder application.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits OrderDual

namespace BSD.P2.Tape.Pack

open H SharedCat Amplification

variable {ι : Type} [Fintype ι]

section

private lemma joint_kernel {C D : Type*} [Category* C] [Abelian C]
    [Category* D] [Abelian D] (G : C ⥤ D) [G.Additive]
    {X : C} {B : ι → C} (f : ∀ i, X ⟶ B i) :
    Subobject.pull (G.map (biproduct.lift f)) ⊥ =
      Finset.univ.inf (fun i => Subobject.pull (G.map (f i)) ⊥) := by
  refine eq_of_forall_le_iff fun S => ?_
  simp only [Finset.le_inf_iff, Finset.mem_univ, forall_true_left,
    Subobject.pull_bot, Subobject.le_kernel_iff]
  constructor
  · intro h i
    rw [← biproduct.lift_π f i, G.map_comp, ← Category.assoc, h, zero_comp]
  intro h
  rw [← Category.comp_id (S.arrow ≫ _), ← G.map_id,
    ← biproduct.total, G.map_sum, Preadditive.comp_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Category.assoc, ← G.map_comp, ← Category.assoc (biproduct.lift f), biproduct.lift_π,
    G.map_comp, ← Category.assoc, h, zero_comp]

end

variable {A : Arith}

section
variable {X Y : A.C} [Bundle Y]

/-- Evaluate f on the saturated piece S, with expected dimension.
Fee = colength of the reduced image. -/
private lemma budget_eval {S K : Cut X} (hs : Rational S)
    (f : X ⟶ Y) (hk : S ⊓ pullCut f ⊥ = K)
    (hr : size S - size K = mass Y) :
    Budget (fun d =>
      mass Y * d.cost - dirDist (d.spec S) (Subobject.pull (d.redMap f) ⊥))
      (deg Y - (cutDeg S - cutDeg K)) := by
  have gen : liftCut ((sat S).push f) = ⊤ := by
    refine eq_of_le_of_size_eq le_top ?_
    rw [liftCut_push, hs.liftCut_sat, size_pushCut, hk, hr, size_cut_top]
  have budget : subdeg ((sat S).push f) = cutDeg S - cutDeg K := by
    rw [subdeg_push, ← Subobject.pull_bot, ← hk, cutDeg, cutDeg,
      hs.sat_inf ((rational_bot Y).pull _), (rational_bot Y).sat_pull, sat_bot]
  intro σ _ D hd
  have h := Depth.sum_gap_le ⊤ ((sat S).push f) (s := Finset.univ) (D := D)
    (fun _ _ _ _ ne => hd ne) (by rw [gen]; exact le_top)
  rw [top_sup_eq, subdeg_top, budget] at h
  refine le_trans (le_of_eq (Finset.sum_congr rfl (fun i _ => ?_))) h
  dsimp only
  rw [← Torsion.dirDist_push, Depth.spec, Depth.π_push_redMap, Depth.gap,
    Subobject.push_top, Subobject.image_eq_top_iff.mpr inferInstance,
    dirDist_eq_size_sup_sub, dirDist_eq_size_sup_sub, top_sup_eq, sup_bot_eq,
    size_bot, sub_zero, ← Depth.deg_red, size_eq_subdeg (S := ⊤), subdeg_top]

end

open MeasureTheory in
structure Adds (F : Level) (J : Profile) (M : ι → Profile) (s : Set ℝ) (t : ι → Set ℝ) :
    Prop where
  old : J.Phase F
  phase : ∀ i, (M i).Phase F
  oldOn : On J s
  piece : ∀ i, On (M i) (t i)
  sep : ∀ᵐ z, ∀ i, M i z ≠ 0 → J z = 0 ∧ ∀ j, j ≠ i → M j z = 0
  narrow : ∀ i, ∃ x, t i ⊆ Set.Icc x (x+0.54)

def fee (T : Tape A) (J : Profile) (M : ι → Profile) (w : ℝ) (d : Depth A) : ℝ :=
  (∑ i, M i).mu * d.cost -
    dirDist (d.spec (T.kernel w J)) (Finset.univ.inf (fun i => T.muted d w (M i)))

variable {F : Level} {J : Profile} {M : ι → Profile} {s : Set ℝ} {t : ι → Set ℝ}
variable {T : Tape A} {E : Profile → ℝ} {w : ℝ}

namespace Adds

variable (a : Adds F J M s t)
include a

lemma tail : (∑ i, M i).Phase F := .sum fun i _ => a.phase i

omit [Fintype ι] in
lemma spoken (h : Agreement T F E) (i) : T.Spoken (M i) :=
  let ⟨x,hx⟩ := a.narrow i
  ⟨(h (a.phase i)).echo,x, Filter.Eventually.of_forall (fun z hz => hx (a.piece i z hz))⟩

omit [Fintype ι] in
private lemma meet (T : Tape A) [T.Base] (w) (r : Finset ι) :
    T.kernel w J ⊓ r.inf (fun i => T.kernel w (M i)) =
      T.kernel w (J + ∑ i ∈ r, M i) := by
  classical
  induction r using Finset.induction_on with
  | empty => simp
  | @insert i r hi ih =>
    have hp := (a.phase i).nonneg
    have hq : 0 ≤ J + ∑ j ∈ r, M j :=
      add_nonneg a.old.nonneg (Finset.sum_nonneg fun j _ => (a.phase j).nonneg)
    rw [Finset.inf_insert, inf_left_comm, ih, ← T.kernel_sup w hp hq,
      Finset.sum_insert hi, add_left_comm]
    apply T.kernel_congr _ (hp.trans le_sup_left) (add_nonneg hp hq)
    filter_upwards [a.sep] with z hz
    change max (M i z) ((J + ∑ j ∈ r, M j) z) = M i z + _
    by_cases h : M i z = 0
    · rw [h, zero_add]; exact max_eq_right (hq z)
    obtain ⟨hj,hr⟩ := hz i h
    have : ((J + ∑ j ∈ r, M j) z) = 0 := by
      rw [Profile.add_apply,Profile.sum_apply,hj,zero_add]
      exact Finset.sum_eq_zero fun j hj => hr j (ne_of_mem_of_not_mem hj hi)
    rw [this, add_zero]; exact max_eq_left (hp z)

variable [Shifts A] [H.Good A] [T.Good]

lemma allowed (h : Agreement T F E) (hw : (J + ∑ i, M i).mu ≤ w) :
    Budget (fee T J M w)
      ((∑ i, (w * (M i).nu + ξ E (M i))) -
        (cutDeg (T.kernel w J) - cutDeg (T.kernel w (J + ∑ i, M i)))) := by
  let B i := T.slot w (M i)
  let f i : T.obj w ⟶ B i := T.eval w (M i)
  have m : mass (⨁ B) = (∑ i, M i).mu := by
    rw [mass_biproduct, Profile.mu_sum]
    exact Finset.sum_congr rfl (fun i _ => (h (a.phase i)).echo.mass_slot _)
  have c : deg (⨁ B) = ∑ i, (w * (M i).nu + ξ E (M i)) := by
    rw [deg_biproduct]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [ξ, ← (h (a.phase i)).overtone]
    exact (a.spoken h i).slot_degree _
  have gen : pullCut (biproduct.lift f) ⊥ =
      Finset.univ.inf (fun i => T.kernel w (M i)) :=
    (joint_kernel A.η f).trans
      (Finset.inf_congr rfl fun i _ => (h (a.phase i)).echo.pull_eval_bot _)
  have feeEq : fee T J M w = fun d => mass (⨁ B) * d.cost -
      dirDist (d.spec (T.kernel w J)) (Subobject.pull (d.redMap (biproduct.lift f)) ⊥) := by
    ext d
    rw [m, fee]
    congr 2
    exact (joint_kernel d.R f).symm
  rw [← c, feeEq]
  apply budget_eval ((h a.old).rational _) _ (by rw [gen,a.meet])
  have wJ : J.mu ≤ w :=
    le_trans (by rw [Profile.mu_add]; simpa using a.tail.mu_nonneg) hw
  rw [T.size_kernel _ a.old.nonneg,T.size_kernel _ (a.old.add a.tail).nonneg,
    posPart_of_nonneg (sub_nonneg.mpr wJ), posPart_of_nonneg (sub_nonneg.mpr hw),
    Profile.mu_add,m]
  ring

lemma fee_anti (h : Agreement T F E) {x : ℝ} (le : w ≤ x) (v : FPlace F) (D) :
    fee T J M x (A.shiftAt F (.finite v) D) ≤ fee T J M w (A.shiftAt F (.finite v) D) := by
  obtain ⟨q,hq⟩ := exists_ne v.p
  let d := A.shiftAt F (.finite v) D
  let ker z := Finset.univ.inf (fun i => T.muted d z (M i))
  let f := T.radix q w x
  have pull : (ker x).pull (d.redMap f) = ker w := by
    refine eq_of_forall_le_iff fun S => ?_
    rw [← Subobject.push_le_iff_le_pull, Finset.le_inf_iff, Finset.le_inf_iff]
    refine forall₂_congr fun i _ => ?_
    rw [Subobject.push_le_iff_le_pull,
      (a.spoken h i).pull_radix_muted q le (A.shiftAt_coprm_shiftP F hq.symm _)]
  have r := (h a.old).rational
  have map := (d.spec_push_le (r w) f).trans
    (d.spec_mono ((r w).push f) (r x) (by
      rw [pushCut_le_iff, T.pull_radix_kernel q le a.old.nonneg]))
  refine sub_le_sub_left ?_ _
  change dirDist _ (ker w) ≤ dirDist _ (ker x)
  rw [← pull, ← Torsion.dirDist_push]
  exact dirDist_mono map le_rfl

end Adds

end BSD.P2.Tape.Pack

end OAI.NumberTheory.BirchSwinnertonDyer
