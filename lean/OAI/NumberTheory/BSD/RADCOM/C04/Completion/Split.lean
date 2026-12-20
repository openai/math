module
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Loss.Defect

public import OAI.NumberTheory.BSD.RADCOM.C04.Completion.Criterion
public import OAI.NumberTheory.BSD.RADCOM.C04.Completion.Other
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Subdivision

/-!
# Stacking lower depths via late subdivisions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Completion
open Sheet Coh Filter Topology

variable {W : Coh} [W.Here]

local notation "R" p:arg d:arg => Ob.tensorLeft (Coh.Place.tape (Coh.place W p) d)

omit [W.Here] in
theorem stacked_depth [W.Strict] (v : W.Place) {f : W.C.Arr} {A B}
    (h : W.Isogeny A B f) {d : ℝ} (hd : 0 ≤ d)
    {ι : Type} [Fintype ι] {X : ι → W.C.Ob} (m : ι → W.C.Arr)
    (on : ∀ i, m i :ₒ B ⟶ X i)
    (surj : ∀ y : ι → W.C.El, (∀ i, y i ∈ (v.red d (X i)).full) →
      ∃ x ∈ (v.red d B).full, ∀ i, v.redArr d (m i) x = y i)
    (lo : ι → ℝ) (nn : ∀ i, 0 ≤ lo i) (le : ∀ i, lo i ≤ d)
    (z : ∀ i, v.Vanishes (lo i) (m i ⊚ f)) :
    ∑ i, W.d (v.red (lo i) (X i)) ≤ v.defect d f := by
  let S := stack fun i ↦ v.red (lo i) (X i)
  let k i := v.down d (lo i) (X i) ⊚ v.redArr d (m i)
  have down i := v.down_on (nn i) (le i) (X i)
  have hk (i) : k i :ₒ v.red d B ⟶ S.part i :=
    (down i).comp (v.redArr_on d (on i))
  have e : (S.lift (v.red d B) k).Epi := by
    rw [S.epi_lift_iff hk]
    intro y hy
    choose y' hy' ea using fun i ↦ (v.epi_down d (lo i) (X i)).surj (y := y i)
      (by rw [(down i).tgt]; exact hy i)
    obtain ⟨x,hx,eb⟩ := surj y' (fun i ↦ by rw [← (down i).src]; exact hy' i)
    exact ⟨x,hx,fun i ↦ by unfold k; rw [Arr.comp_apply,eb,ea]⟩
  change ∑ i, W.d (S.part i) ≤ _
  rw [← W.d_stack, v.defect_of_eta_epi hd h.on.tgt h.target h.generic.epi,
    W.d_epi_eq (S.lift_on ..) e, le_sub_iff_add_le, add_le_add_iff_left]
  apply (v.tor_red hd B).strict.mono_le (by wt)
  have hf := h.on
  apply (S.ker_lift_iff hk).mpr
  refine ⟨by wt, fun i ↦ ?_⟩
  rwₒ [← Arr.map_eq_bot_iff, ← Arr.im_comp]
  unfold k
  rwₒ [Arr.comp_assoc, ← Place.redArr_comp, v.down_redArr (nn i) (le i) ((on i).comp hf),
    Arr.im_comp]
  exact le_bot_iff.mp ((Arr.map_le_im ..).trans (z i).le)

namespace Seed
variable {s : Seed W} {B A D : Box} {u v v' w x : ℝ} {p q r : Nat.Primes}
open Arr (comp_assoc comp_id id_comp)

def approxRF (s : Seed W) : W.C.RF :=
  RF.make s.T (fun B ↦ .make (s.U B) (s.rad B)) s.π s.res

theorem approx_valid (s : Seed W) : s.approxRF.Valid
  | .tape e => s.h.tape.valid e
  | .slot B e => s.rad_on B e.p e.src e.tgt
  | .eval B w => s.π_on B w
  | .res B A w => s.res_on B A w

theorem approx_period {ι : Type} [Finite ι] {Y : ι → Box}
    (s : Seed W) (hp : p ∈ s.P) (part : B.Split Y) :
    ∀ᶠ w in atTop, (W.place p).LocalEpi (s.approxRF.joint Y w) := by
  obtain ⟨κ,_,Z,per⟩ := part.extend_period p
  have e := eventually_localEpi_period s.approx_valid s.h hp
    (fun A ↦ (s.good A).mono fun w g ↦ ⟨g.bundle,g.rank,ker_red_π g zero_le_one⟩) per
  filter_upwards [e] with w ew
  intro d hd
  exact s.approx_valid.epi_arr_joint_sub (R p d) (ew d hd) Sum.inl (Sum.inl_injective)

theorem eventual_floor {ι : Type} [Fintype ι] {Y : ι → Box}
    (s : Seed W) (hp : p ∈ s.P) (part : B.Split Y) (hx : 0 ≤ x) :
    ∀ᶠ u in atTop, ∃ d, 0 ≤ d ∧
      ∑ i, (Y i).lowDepth p x * s.size (Y i) ≤
        (W.place p).defect d (s.rad B p u (u+x)) := by
  let lo i := (Y i).lowDepth p x
  have nn i : 0 ≤ lo i := (Y i).lowDepth_nonneg ..
  obtain ⟨d,hd,le⟩ : ∃ d, 0 ≤ d ∧ ∀ i, lo i ≤ d := by
    obtain ⟨d,h⟩ := (Set.finite_range lo).bddAbove
    exact ⟨max 0 d,le_max_left .., fun i ↦ (h (Set.mem_range_self i)).trans (le_max_right ..)⟩
  have steps := eventually_all.mpr (fun i ↦ s.step B (Y i))
  have lower := eventually_all.mpr (fun i ↦ s.lower (Y i) hp hx)
  have t : Tendsto (fun u ↦ u+x) atTop atTop :=
    tendsto_atTop_mono (fun _ ↦ le_add_of_nonneg_right hx) tendsto_id
  filter_upwards [s.late B, steps, t.eventually steps, lower, t.eventually (s.approx_period hp part)]
    with u late stepU stepV van sur
  refine ⟨d,hd,le_trans ?_ (stacked_depth _ (late.isog hp (le_add_of_nonneg_right hx)) hd
    _ (fun i ↦ s.res_on B (Y i) _) ?_ lo nn le ?_)⟩
  · apply Finset.sum_le_sum
    intro i _
    rw [Place.d_red _ (nn i) (stepV i).tgt.bundle, (stepV i).tgt.rank, place_weight, one_mul]
  · intro y hy
    obtain ⟨t,_,e⟩ := (s.approx_valid.epi_arr_joint_iff (R p d) Y (u+x)).mp (sur d hd) y hy
    exact ⟨_, ((W.place p).redArr_on d (s.π_on B (u+x))).apply_mem t, fun i ↦ by
      rwₒ [← Arr.comp_apply, ← Place.redArr_comp,(stepV i).comm (part.le i)]
      exact e i⟩
  · intro i
    rw [res_rad (stepU i) (stepV i)]
    exact (van i).pre (by wt)

end Seed
end OAI.NumberTheory.BSD.RADCOM.Completion
