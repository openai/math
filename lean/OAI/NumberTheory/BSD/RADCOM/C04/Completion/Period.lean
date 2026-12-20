module

public import OAI.NumberTheory.BSD.RADCOM.C04.Completion.Pass

/-!
# Period at the boundary
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Completion
open Sheet Coh Filter Topology

variable {W : Coh} [W.Here]

namespace Seed
variable {s : Seed W} {B A D : Box} {u v v' w x : ℝ} {p q r : Nat.Primes}
open Arr (comp_assoc comp_id id_comp)

variable [W.FormComplete]

variable (s) {ι : Type} [Fintype ι] {Y : ι → Box} {h : ℝ}

local notation "R" p:arg d:arg => Ob.tensorLeft (Coh.Place.tape (Coh.place W p) d)

theorem above (hp : p ∈ s.P) (part : Box.Period p h Y) (hw : h * logPrime p < w) :
    (W.place p).LocalEpi (s.rf.joint Y w) := by
  have := part.nonempty
  have ok := s.laws.valid
  have fw : 0 ≤ w := le_trans (mul_nonneg part.nonneg (logPrime_pos p).le) hw.le
  obtain ⟨q,hq,ne⟩ := s.P.exists_mem_ne p
  obtain ⟨v,hv,ev⟩ : ∃ v, 0 ≤ v ∧ (W.place p).LocalEpi (s.rf.joint Y (w+v)) :=
    let ⟨u,hu,e⟩ := ((eventually_ge_atTop w).and (s.rf_period_late hp part)).exists
    ⟨u-w,sub_nonneg.mpr hu,by rwa [add_sub_cancel]⟩
  obtain ⟨d,hd,le⟩ : ∃ d, 0 < d ∧ ∀ i, d ≤ (Y i).lowDepth p ((w+v)-v) := by
    let a i := (Y i).lowDepth p ((w+v)-v)
    refine ⟨Finset.univ.inf' Finset.univ_nonempty a,?_,
      fun i ↦ Finset.inf'_le a (Finset.mem_univ i)⟩
    apply (Finset.lt_inf'_iff _).mpr
    exact fun i _ ↦ ((Y i).lowDepth_pos ..).mpr (by rwa [part.thick i,add_sub_cancel_right])
  have z : (W.place p).Vanishes d (s.rf.joint Y (w+v) ⊚ s.rf.tape.rad p v (w+v)) := by
    rwₒ [Place.vanishes_comp]
    apply (ok.ker_arr_joint_iff (R p d) Y (w+v) _).mpr
    constructor
    · change _ ≤ ((W.place p).red d (s.rf.T (w+v))).full
      wt
    · intro i
      apply ((W.place p).vanishes_comp d (g := s.rf.eval (Y i) (w+v)) (by wt)).mp
      rw [(s.laws.eval_hom _).rad]
      exact ((s.rf_lower _ hp (le_add_of_nonneg_left fw)).mono hd.le (le i)).pre (by wt)
  have span := s.h.tape.two hq hp ne fw hv
  have epi := Place.localEpi_from_two hd
    (show ((s.rf.tape.rad q w (w+v)).copair (s.rf.tape.rad p v (w+v))).Epi from span.epi)
    (by wt) (by wt) ev z
  rw [(s.laws.joint_hom _).rad] at epi
  intro t ht
  have iso : ((W.place p).redArr t ((s.rf.slotsRadial Y).rad q w (w+v))).Iso :=
    ok.slots_isoRad (R p t) Y q (fun i _ _ l ↦ s.rf_other (Y i) hp hq ne.symm l t ht)
      (le_add_of_nonneg_right hv)
  rwₒ [← iso.epi_comp_iff_right, ← Place.redArr_comp]
  exact epi t ht

theorem boundary_epi (hp : p ∈ s.P) (part : Box.Period p h Y) (hw : h * logPrime p ≤ w) :
    (W.place p).LocalEpi (s.rf.joint Y w) := by
  have := part.nonempty
  have ok := s.laws.valid
  have strict := ((W.place p).tor_red zero_le_one (s.rf.T w)).strict
  have bun (B) : W.Bundle (s.rf.S B w) := s.bundle_S B w
  have rk (B) : W.r (s.rf.S B w) = s.rf.ρ * B.mass := s.r_S B w
  apply (localEpi_period_iff ok part (fun _ ↦ bun _) (fun _ ↦ rk _)).mpr
  have lim : Tendsto (fun t ↦ s.rf.ρ * (t * logPrime p)) (𝓝[<] h)
      (𝓝 (s.rf.ρ * (h * logPrime p))) :=
    tendsto_const_nhds.mul ((tendsto_id'.mpr nhdsWithin_le_nhds).mul tendsto_const_nhds)
  apply le_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with t ht
  change t < h at ht
  by_cases nn : 0 ≤ t
  · have thin := part.resize nn
    have hit := s.above hp thin ((mul_lt_mul_of_pos_right ht (logPrime_pos p)).trans_le hw)
    refine ((localEpi_period_iff ok thin (fun _ ↦ bun _) (fun _ ↦ rk _)).mp hit).trans ?_
    apply sub_le_sub le_rfl
    refine strict.mono_le ?_ ?_
    · rw [← red_joint_ker ok]
      wt
    · apply Finset.inf'_mono_fun
      intro i _
      have ha : (Y i).band.box t ≤ Y i := Box.band_box_le (by rw [part.thick]; exact ht.le)
      rwₒ [← s.laws.res_eval ha, Place.redArr_comp]
      exact Arr.ker_le_ker_comp ..
  · refine (mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ s.rf.ρ from W.r_nonneg _)
      (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge nn) (logPrime_pos p).le)).trans ?_
    rw [← red_joint_ker ok]
    exact sub_nonneg.mpr (strict.mono_le le_rfl (by wt))

theorem periodRF : s.rf.PeriodRF s.P where
  toRFLaws := s.laws
  tape := s.h.tape
  bundle_S := s.bundle_S
  rank_S := s.r_S
  other B _ _ hp hq ne _ _ le := s.rf_other B hp hq ne le
  period {p} hp {h} {κ} _ {A} part := by
    let := Fintype.ofFinite κ
    apply (s.boundary_epi hp part le_rfl).localIso (s.rf.joint_on ..) (s.bundle_T _)
      ((W.bundle_stack_iff _).mpr (fun _ ↦ s.bundle_S ..))
    have tape : s.rf.tape.IsTape s.P := s.h.tape
    have r (B) (u) : W.r (s.rf.S B u) = s.rf.ρ * B.mass := s.r_S ..
    rw [W.r_stack]
    simp only [Table.slots_part,r,← Finset.mul_sum,part.sum_mass]
    exact (tape.rank _).trans (by rw [max_eq_left (mul_nonneg part.nonneg (logPrime_pos p).le)]; rfl)
      |>.le

end Seed
end OAI.NumberTheory.BSD.RADCOM.Completion
