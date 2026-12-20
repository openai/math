module

public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.UI.Cost
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.UI
public import OAI.NumberTheory.BSD.RADCOM.C04.Completion.Criterion
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Sharp

/-!
# From local period test: asymptotic surjectivity
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Coh.TestRF
open OAI.NumberTheory.HeckeWeil.AR Sheet Filter Topology

variable {ι : Type*} {U : Ultrafilter ι}
  {W : ι → Coh} [∀ i, (W i).Here] {V : Coh} [V.Here]
  {P : GoodSet} {X : ∀ i, (W i).C.RF} {R : V.C.RF} {c : ℝ}

  (h : TestRF U P X R c)
include h

theorem rank_S (B : Box) (w : ℝ) :
    Tendsto (fun i => (W i).r ((X i).S B w)) U (𝓝 (c * R.ρ * B.mass)) :=
  h.rank (.slot B w)

theorem rank_T (w : ℝ) :
    Tendsto (fun i => (W i).r ((X i).T w)) U (𝓝 (c * R.ρ * max w 0)) :=
  h.rank (.tape w)

theorem valid : ∀ᶠ i in U, (X i).Valid :=
  h.laws.mono fun _ hi => hi.valid

theorem bundle_T (w : ℝ) : ∀ᶠ i in U, (W i).Bundle ((X i).T w) :=
  (h.neutral w).mono fun _ hi => hi.bundle

variable {p : Nat.Primes} (hp : p ∈ P) {d : ℝ} (hd : 0 ≤ d)
local notation "v" i:arg => Coh.place (W i) p

section Joint

variable {t : ℝ} {κ : Type} [Finite κ] {A : κ → Box} (part : Box.Period p t A)

theorem bundle_slots (A : κ → Box) (w : ℝ) :
    ∀ᶠ i in U, (W i).Bundle ((X i).slots A w).total :=
  (eventually_all.mpr (fun j => h.bundle_S (A j) w)).mono fun i hi =>
    ((W i).bundle_stack_iff _).mpr hi

include part in
theorem rank_slots (w : ℝ) :
    Tendsto (fun i => (W i).r ((X i).slots A w).total) U
      (𝓝 (c * R.ρ * (t * logPrime p))) := by
  let := Fintype.ofFinite κ
  simp only [r_stack,Table.slots_part]
  rw [←part.sum_mass,Finset.mul_sum]
  exact tendsto_finsetSum _ fun _ _ => h.rank_S ..

include hp hd part

theorem cost_base :
    Tendsto (fun i => (v i).cost d ((X i).joint A (t * logPrime p))) U (𝓝 0) := by
  have one : Tendsto (fun i => (v i).cost 1 ((X i).joint A (t * logPrime p))) U (𝓝 0) :=
    h.period hp part
  obtain ⟨n,hn⟩ := exists_nat_ge d
  have e := one.const_mul (n : ℝ)
  rw [mul_zero] at e
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds e
    (fun i => (v i).cost_nonneg hd _) (fun i => (v i).cost_le hd hn _)

theorem cost_joint {w : ℝ} (hw : t * logPrime p ≤ w) :
    Tendsto (fun i => (v i).cost d ((X i).joint A w)) U (𝓝 0) := by
  obtain ⟨q,hq,ne⟩ := P.exists_mem_ne p
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h.cost_base hp hd part) (.of_forall fun i => (v i).cost_nonneg hd _) ?_
  filter_upwards [h.laws,eventually_all.mpr (fun j => h.sharp (A j) hq hw)] with i hi hs
  refine (v i).cost_square hd (by wt) (by wt)
    ((hi.joint_hom A).rad q _ _).symm ?_
  change ((Ob.tensorLeft _).arr _).Epi
  rwₒ [Table.rad_slotsRadial, Map.arr_diagT]
  exact (Stack.iso_diag _ _ (fun j => (v i).redArr_on d (hs j).on)
    (fun j => (hs j).localIso ((W i).coprime (by simpa using ne.symm)) d hd)).epi

end Joint

variable {B : Box} {w : ℝ} (hw : B.h * logPrime p ≤ w)
include hp hd hw

theorem cost_eval :
    Tendsto (fun i => (v i).cost d ((X i).eval B w)) U (𝓝 0) := by
  obtain ⟨_,_,A,part,j,rfl⟩ := B.exists_period_mem p
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h.cost_joint hp hd part hw) (.of_forall fun i => (v i).cost_nonneg hd _) ?_
  filter_upwards [h.valid] with i hi
  rw [← hi.pr_joint A w j]
  exact (v i).cost_post hd ((X i).slots A w |>.epi_pr j) (by wt)

omit h hp hw in
theorem red_ker_codim_limit
    {S Z : ∀ i, (W i).C.Ob} {f : ∀ i, (W i).C.Arr}
    (hf : ∀ᶠ i in U, f i :ₒ S i ⟶ Z i)
    (bun : ∀ᶠ i in U, (W i).Bundle (Z i))
    {z : ℝ} (rank : Tendsto (fun i => (W i).r (Z i)) U (𝓝 z))
    (cost : Tendsto (fun i => (v i).cost d (f i)) U (𝓝 0)) :
    Tendsto (fun i => (W i).charge.codim ((v i).red d (S i)) ((v i).redArr d (f i)).ker)
      U (𝓝 (d * z)) := by
  rw [← sub_zero (d*z)]
  apply ((rank.const_mul d).sub cost).congr'
  filter_upwards [hf,bun] with i t b
  rw [← Completion.charge_im_codim ((v i).redArr_on d t).src,Place.cost,Charge.codim,
    ((v i).redArr_on d t).tgt, charge_obj,(v i).d_red hd b, place_weight,one_mul,sub_sub_cancel]

theorem red_eval_codim :
    Tendsto (fun i => (W i).charge.codim ((v i).red d ((X i).T w))
      ((v i).redArr d ((X i).eval B w)).ker) U (𝓝 (d * (c * R.ρ * B.mass))) :=
  red_ker_codim_limit hd (h.valid.mono fun _ hi => hi.eval ..)
    (h.bundle_S ..) (h.rank_S ..) (h.cost_eval hp hd hw)

omit hd hw in
theorem red_joint_codim {κ : Type} [Fintype κ] [Nonempty κ] {t} {A : κ → Box}
    (part : Box.Period p t A) (hw : t * logPrime p ≤ w) :
    Tendsto (fun i => (W i).charge.codim ((v i).red 1 ((X i).T w))
      (Finset.univ.inf' Finset.univ_nonempty fun j =>
        ((v i).redArr 1 ((X i).eval (A j) w)).ker))
      U (𝓝 (c * R.ρ * (t * logPrime p))) := by
  rw [← one_mul (_ * (t * logPrime p))]
  apply (red_ker_codim_limit zero_le_one (.of_forall fun i => (X i).joint_on A w)
    (h.bundle_slots ..) (h.rank_slots part w) (h.cost_joint hp zero_le_one part hw)).congr'
  filter_upwards [h.valid] with i hi
  rw [Completion.red_joint_ker hi]

omit hd in
theorem eval_len :
    Tendsto (fun i => len ((W i).η.arr ((X i).eval B w))) U (𝓝 (c * R.ρ * B.mass)) := by
  have t := h.red_eval_codim hp zero_le_one hw
  rw [one_mul] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' t (h.rank_S B w) ?_ ?_
  · filter_upwards [h.valid,h.bundle_S B w] with i hi b
    rw [← Completion.charge_im_codim ((v i).redArr_on 1 (hi.eval ..)).src]
    have l := (v i).defect_nonneg zero_le_one (hi.eval B w).tgt b
    rw [Place.defect,place_weight,mul_one,one_mul,sub_nonneg] at l
    exact l
  · filter_upwards [h.valid] with i hi
    rw [r, ← ((W i).η.arr_on (hi.eval ..)).tgt]
    exact Arr.len_le_tgt _

omit hd in
theorem eval_codim :
    Tendsto (fun i => ((W i).η.ob ((X i).T w)).codim ((X i).evalKer B w)) U
      (𝓝 (c * R.ρ * B.mass)) := by
  apply (h.eval_len hp hw).congr'
  filter_upwards [h.valid] with i hi
  rw [Table.evalKer, ← ((W i).η.arr_on (hi.eval B w)).src]
  exact eq_sub_of_add_eq (Arr.len_add_ker _)

end OAI.NumberTheory.BSD.RADCOM.Coh.TestRF
