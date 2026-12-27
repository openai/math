module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.ChargeDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore.Arith
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Length
import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Coprm

/-!
# Charge lattice at a single place
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits SharedCat

variable {A : Arith} {X Y : A.C}

namespace Modification

/-- (Nonpositive) gain in saturated degree. -/
@[expose] def gain (P : Subobject X) (U : Cut X) : ℝ :=
  subdeg (sat U ⊓ P) - cutDeg U

variable {U V : Cut X} {P Q : Subobject X}

theorem gain_bot [Bundle X] (P : Subobject X) : gain P ⊥ = 0 := by simp [gain]

theorem gain_top (P : Subobject X) : gain P ⊤ = subdeg P - deg X := by simp [gain]

theorem gain_down [Bundle X] (h : Rational U) (d : Depth A) :
    gain (d.down X) U = -d.cost * size U := by
  rw [gain, inf_comm, ← d.onSub_of_saturated _ h.saturated, d.subdeg_onSub, cutDeg,
      h.mass_sat]
  ring

theorem gain_delta_le (hu : Rational U) (hv : Rational V) (h : U ≤ V)
    (hp : liftCut P = ⊤) (hq : liftCut Q = ⊤)
    (hle : sat V ⊓ P ≤ sat U ⊔ Q) :
    gain P V - gain P U ≤ gain Q V - gain Q U := by
  have hsat := hu.sat_mono hv h
  have hδ (R : Subobject X) :
      gain R V - gain R U = subdeg (sat U ⊔ (sat V ⊓ R)) - cutDeg V := by
    have he := subdeg_modular (sat U) (sat V ⊓ R)
    rw [← inf_assoc, inf_eq_left.mpr hsat, subdeg_sat] at he
    unfold gain
    linarith
  rw [hδ, hδ]
  gcongr
  apply subdeg_le
  · rw [inf_comm _ Q, ← sup_inf_assoc_of_le Q hsat]
    exact sup_le (le_inf le_sup_left hsat) (le_inf hle inf_le_left)
  · simp only [liftCut_sup, liftCut_inf, hp, hq]

theorem gain_delta_eq (hu : Rational U) (hv : Rational V) (h : U ≤ V)
    (hp : liftCut P = ⊤) (hq : liftCut Q = ⊤)
    (hle : sat V ⊓ P ≤ sat U ⊔ Q)
    (hge : sat V ⊓ Q ≤ sat U ⊔ P) :
    gain P V - gain P U = gain Q V - gain Q U :=
  le_antisymm (gain_delta_le hu hv h hp hq hle) (gain_delta_le hu hv h hq hp hge)

end Modification

namespace Shift
open Modification
variable [Bundle X] (v : Shift A) (f : SimpleScore (Cut X))

/-- The generators, with no rationality hypothesis needed. -/
theorem onSub_le_patch (s : ℝ) :
    (v (-s)).onSub (sat (f.level s)) ≤ v.patch f := by
  rcases f.grid_grid.capture s with h | ⟨t, ht, hst, he⟩
  · simp [h]
  rw [v.patch_def, he]
  refine le_trans (Depth.onSub_anti (v.monotone (neg_le_neg hst)) _) ?_
  exact Finset.le_sup (f := fun s => (v (-s)).onSub (sat (f.level s))) ht

theorem patch_le {P : Subobject X} :
    v.patch f ≤ P ↔ ∀ s, (v (-s)).onSub (sat (f.level s)) ≤ P := by
  refine ⟨fun h s => (v.onSub_le_patch ..).trans h, fun h => ?_⟩
  rw [patch_def]
  exact Finset.sup_le (fun s _ => h s)

variable {f}

theorem down_le_patch {s : ℝ} (h : SimpleScore.const s ≤ f) :
    (v (-s)).down X ≤ v.patch f := by
  simpa [(SimpleScore.const_le_iff ..).mp h] using v.onSub_le_patch f s

@[simp] theorem liftCut_patch (f : SimpleScore (Cut X)) : liftCut (v.patch f) = ⊤ := by
  obtain ⟨s,hs⟩ := f.exhaustive
  have := liftCut_mono (v.onSub_le_patch f s)
  simpa [hs] using this

theorem patch_const (s : ℝ) :
    v.patch (SimpleScore.const s) = (v (-s)).down X := by
  refine le_antisymm ((v.patch_le _).mpr fun t => ?_) (v.down_le_patch le_rfl)
  by_cases h : t ≤ s
  · simpa [h] using Depth.onSub_anti (v.monotone (neg_le_neg h)) (⊤ : Subobject X)
  · simp [h]

@[simp] theorem patch_zero : v.patch (0 : SimpleScore (Cut X)) = ⊤ := by
  rw [SimpleScore.zero_eq, patch_const]
  simp

theorem patch_mono {g : SimpleScore (Cut X)}
    (hf : f.Rational) (hg : g.Rational)
    (h : f ≤ g) : v.patch f ≤ v.patch g := by
  rw [patch_le]
  exact fun s => ((v (-s)).onSub_mono ((hf _).sat_mono (hg _) (h s))).trans
    (v.onSub_le_patch ..)

theorem patch_le_test (hf : f.Rational) (s : ℝ) :
    v.patch f ≤ sat (f.strict s) ⊔ (v (-s)).down X := by
  rw [patch_le]
  intro t
  rcases le_or_gt t s with h|h
  · exact le_sup_of_le_right ((Depth.onSub_anti (v.monotone (neg_le_neg h)) _).trans
      (Depth.onSub_le_down ..))
  · exact le_sup_of_le_left ((Depth.onSub_le ..).trans
      ((hf _).sat_mono (hf.strict _) (f.level_le_strict h)))

private theorem subdeg_of_tests
    (hf : f.Rational) (hn : f ≤ 0) {P : Subobject X}
    (h : v.patch f ≤ P) (ht : ∀ s, P ≤ sat (f.strict s) ⊔ (v (-s)).down X) :
    subdeg P = deg X + v.weight * f.trace := by
  have hp : liftCut P = ⊤ := top_unique (by simpa using liftCut_mono h)
  rw [add_comm, ← sub_eq_iff_eq_add, ← gain_top, ← sub_zero (gain P _), ← gain_bot P,
      ← f.sum_jump _ f.grid_grid, SimpleScore.trace, ← f.sum_weighted_jump _ f.grid_grid,
      Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [SimpleScore.jump, SimpleScore.jump]
  by_cases hs : s ≤ 0
  · rw [gain_delta_eq (hf.strict _) (hf _) (f.strict_le_level _) hp
          (Q := (v (-s)).down X) (by simp)
          (inf_le_right.trans (ht s))
          (by
            rw [inf_comm, ← Depth.onSub_of_saturated _ _ (hf _).saturated]
            exact le_sup_of_le_right ((v.onSub_le_patch f s).trans h)),
        gain_down (hf _), gain_down (hf.strict _), v.cost_apply (neg_nonneg.mpr hs)]
    ring
  · have hl := hn s
    rw [SimpleScore.level_zero, _root_.ite_eq_right hs, le_bot_iff] at hl
    rw [hl, bot_unique ((f.strict_le_level _).trans hl.le)]
    simp

theorem subdeg_patch (hf : f.Rational) (hn : f ≤ 0) :
    subdeg (v.patch f) = deg X + v.weight * f.trace :=
  v.subdeg_of_tests hf hn le_rfl (v.patch_le_test hf)

/-- Test for containment. -/
theorem le_patch (hf : f.Rational) (hn : f ≤ 0) {P : Subobject X} :
    P ≤ v.patch f ↔ ∀ s, P ≤ sat (f.strict s) ⊔ (v (-s)).down X := by
  refine ⟨fun h s => h.trans (v.patch_le_test hf s), fun h => ?_⟩
  rw [← sup_eq_right]
  symm
  apply eq_of_subdeg_le le_sup_right (by simp [liftCut_sup])
  rw [subdeg_patch v hf hn, subdeg_of_tests v hf hn le_sup_right (fun s =>
    sup_le (h s) (v.patch_le_test hf s))]

theorem push_patch_le [Bundle Y] {g : SimpleScore (Cut Y)}
    (hf : f.Rational) (hg : g.Rational)
    (e : X ⟶ Y) (h : ∀ s, pushCut e (f.level s) ≤ g.level s) :
    (v.patch f).push e ≤ v.patch g := by
  rw [Subobject.push_le_iff_le_pull, patch_le]
  intro s
  rw [← Subobject.push_le_iff_le_pull, ← Depth.onSub_push]
  exact ((v (-s)).onSub_mono (((hf _).push_sat_le e).trans
    (((hf _).push e).sat_mono (hg _) (h s)))).trans (v.onSub_le_patch ..)

theorem patch_shift (hf : f.Rational) (hn : f ≤ 0) {a : ℝ} (ha : a ≤ 0) :
    v.patch (f.shift a) = (v (-a)).onSub (v.patch f) := by
  have hfa : ∀ s, Rational ((f.shift a).level s) := fun _ => hf _
  have hna : f.shift a ≤ 0 := by
    simpa using (SimpleScore.shift_mono (show f ≤ f from le_rfl) ha).trans (by simpa using hn)
  apply eq_of_subdeg_le _ (by simp)
  · have hmass := congrArg size (v.liftCut_patch f)
    rw [size_liftCut] at hmass
    rw [Depth.subdeg_onSub, subdeg_patch v hf hn, hmass, v.cost_apply (neg_nonneg.mpr ha),
      subdeg_patch v hfa hna, SimpleScore.trace_shift]
    exact le_of_eq (by ring)
  rw [patch_le]
  intro s
  rw [SimpleScore.level_shift]
  by_cases hs : s - a ≤ 0
  · rw [show -s = -(s-a) + -a by ring, v.map_add (neg_nonneg.mpr hs) (neg_nonneg.mpr ha),
      Depth.add_onSub]
    exact Depth.onSub_mono _ (v.onSub_le_patch ..)
  · have ht := hn (s - a)
    rw [SimpleScore.level_zero, _root_.ite_eq_right hs, le_bot_iff] at ht
    simp [ht]

end Shift

namespace Region
open Modification

variable {ι : Type*} [Fintype ι] (R : Region A ι)
    (f : ι → SimpleScore (Cut X)) {P : Subobject X}

theorem le_modify :
    P ≤ R.modify f ↔ ∀ i, P ≤ (R.shift i).patch (f i) := by
  simp [modify_def, Finset.le_inf_iff]

theorem modify_le_patch (i : ι) : R.modify f ≤ (R.shift i).patch (f i) :=
  (R.le_modify _).mp le_rfl i

theorem to_one (b : ι → ℝ) (i : ι) : R.shift i (b i) ≤ ∑ j, R.shift j (b j) :=
  Finset.single_le_sum (fun j _ => show 0 ≤ R.shift j (b j) by simp) (Finset.mem_univ i)

variable [Bundle X]

theorem modify_const (b : ι → ℝ) :
    R.modify (fun i => SimpleScore.const (b i)) = (∑ i, R.shift i (-b i)).down X := by
  rw [modify_def, Depth.down_finset_sum (fun _ _ _ _ h => R.coprm h ..)]
  simp_rw [Shift.patch_const]

@[simp] theorem modify_zero :
    R.modify (fun _ => (0 : SimpleScore (Cut X))) = ⊤ := by
  simp [SimpleScore.zero_eq, modify_const]

private def low (f : ι → SimpleScore (Cut X)) (i) := (f i).exhaustive.choose

omit [Fintype ι] in
private theorem down_le_patch_low (i : ι) :
    (R.shift i (-low f i)).down X ≤ (R.shift i).patch (f i) :=
  (R.shift i).down_le_patch ((SimpleScore.const_le_iff ..).mpr (f i).exhaustive.choose_spec)

variable {f}

theorem down_le_modify {b : ι → ℝ} (h : ∀ i, SimpleScore.const (b i) ≤ f i) :
    (∑ i, R.shift i (-b i)).down X ≤ R.modify f := by
  rw [R.le_modify]
  intro i
  refine le_trans ?_ ((R.shift i).down_le_patch (h i))
  rw [← Depth.onSub_top, ← Depth.onSub_top]
  exact Depth.onSub_anti (R.to_one (fun i => -b i) i) _

variable (f)

@[simp] theorem liftCut_modify : liftCut (R.modify f) = ⊤ := by
  have := liftCut_mono (R.down_le_modify (f := f) fun i =>
    (SimpleScore.const_le_iff ..).mpr (f i).exhaustive.choose_spec)
  simpa using this

/-- The lattice modification agrees with any component modulo the other shifts. -/
theorem local_modify (i : ι) :
    ∃ d : Depth A, (∀ s, d.Coprm (R.shift i s)) ∧
      d.onSub ((R.shift i).patch (f i)) ≤ R.modify f := by
  classical
  let s := Finset.univ.erase i
  refine ⟨∑ j ∈ s, R.shift j (-low f j), fun t => (Depth.coprm_sum_right (fun j hj =>
    R.coprm (Finset.mem_erase.mp hj).1.symm ..)).symm, (R.le_modify _).mpr ?_⟩
  intro j
  by_cases h : j = i
  · rw [h]; exact Depth.onSub_le ..
  refine le_trans ?_ (R.down_le_patch_low f j)
  rw [← Depth.onSub_top]
  apply le_trans (Depth.onSub_mono _ le_top)
  exact Depth.onSub_anti (Finset.single_le_sum (fun _ _ => by simp)
    (Finset.mem_erase.mpr ⟨h, Finset.mem_univ j⟩)) _

theorem gain_modify (U : Cut X) :
    gain (R.modify f) U = ∑ i, gain ((R.shift i).patch (f i)) U := by
  classical
  rw [modify_def]
  generalize (Finset.univ : Finset ι) = t
  induction t using Finset.induction_on with
  | empty => simp [gain, subdeg_sat]
  | @insert i t h ih =>
    rw [Finset.inf_insert, Finset.sum_insert h, ← ih]
    let P j := (R.shift j).patch (f j)
    let U' := sat U
    have hc := (Depth.coprm_sum_right (d := R.shift i (-low f i)) (s := t)
      (D := fun j => R.shift j (-low f j)) (fun j hj =>
        R.coprm (by rintro rfl; contradiction) ..)).onSub_sup U'
    have hh : (U' ⊓ P i) ⊔ (U' ⊓ t.inf P) = U' := by
      apply le_antisymm (sup_le inf_le_left inf_le_left)
      apply hc.ge.trans
      apply sup_le_sup
      · exact le_inf (Depth.onSub_le ..)
          ((Depth.onSub_le_down ..).trans (R.down_le_patch_low ..))
      · apply le_inf (Depth.onSub_le ..)
        refine Finset.le_inf fun j hj => le_trans ?_ (R.down_le_patch_low _ _)
        rw [← Depth.onSub_top]
        apply le_trans (Depth.onSub_mono _ le_top)
        exact Depth.onSub_anti (Finset.single_le_sum (fun _ _ => by simp) hj) _
    have he := subdeg_modular (U' ⊓ P i) (U' ⊓ t.inf P)
    rw [hh, show U' ⊓ P i ⊓ (U' ⊓ t.inf P) = U' ⊓ (P i ⊓ t.inf P) from inf_inf_inf_comm .. |>.trans (by simp)] at he
    change gain (P i ⊓ t.inf P) U = gain (P i) U + gain (t.inf P) U
    dsimp [gain, cutDeg]
    linarith

variable {f}

theorem subdeg_modify (hf : ∀ i, (f i).Rational) (hn : ∀ i, f i ≤ 0) :
    subdeg (R.modify f) = deg X + ∑ i, R.weight i * (f i).trace := by
  rw [add_comm, ← sub_eq_iff_eq_add, ← gain_top, gain_modify]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [gain_top, Shift.subdeg_patch _ (hf _) (hn _), add_sub_cancel_left]

theorem modify_mono {g : ι → SimpleScore (Cut X)}
    (hf : ∀ i, (f i).Rational) (hg : ∀ i, (g i).Rational)
    (h : ∀ i, f i ≤ g i) : R.modify f ≤ R.modify g := by
  rw [le_modify]
  exact fun i => (R.modify_le_patch ..).trans (Shift.patch_mono _ (hf _) (hg _) (h i))

theorem push_modify_le [Bundle Y] {g : ι → SimpleScore (Cut Y)}
    (hf : ∀ i, (f i).Rational) (hg : ∀ i, (g i).Rational)
    (e : X ⟶ Y) (h : ∀ i s, pushCut e ((f i).level s) ≤ (g i).level s) :
    (R.modify f).push e ≤ R.modify g := by
  rw [le_modify]
  exact fun i => (Subobject.push_mono _ (R.modify_le_patch ..)).trans
    (Shift.push_patch_le _ (hf _) (hg _) _ (h i))

theorem modify_shift (hf : ∀ i, (f i).Rational) (hn : ∀ i, f i ≤ 0)
    {a : ι → ℝ} (ha : ∀ i, a i ≤ 0) :
    R.modify (fun i => (f i).shift (a i)) =
      (∑ i, R.shift i (-a i)).onSub (R.modify f) := by
  symm
  apply eq_of_subdeg_le _ (by simp)
  · have hh : ∀ i, (f i).shift (a i) ≤ 0 := by
      intro i
      simpa using SimpleScore.shift_mono (hn i) (ha i)
    have hm := congrArg size (R.liftCut_modify f)
    rw [size_liftCut] at hm
    rw [Depth.subdeg_onSub, subdeg_modify _ hf hn, subdeg_modify _ (by exact fun i s => hf i _) hh,
        hm, Depth.cost_sum, Finset.mul_sum, add_sub_assoc, ← Finset.sum_sub_distrib]
    refine le_of_eq (congrArg (deg X + ·) (Finset.sum_congr rfl fun i _ => ?_))
    rw [SimpleScore.trace_shift, Shift.cost_apply _ (neg_nonneg.mpr (ha i))]
    unfold weight
    ring
  rw [le_modify]
  intro i
  rw [Shift.patch_shift _ (hf _) (hn _) (ha i)]
  exact (Depth.onSub_anti (R.to_one (fun i => -a i) i) _).trans
    (Depth.onSub_mono _ (R.modify_le_patch ..))

end Region
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H
