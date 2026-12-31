module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.TraceDefinition
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.PathBasic
import OAI.Analysis.IncompressibleFlow.Vorticity.Basic

/-! # Execution certificate composition

In particular, the passive gain bounds compose multiplicatively,
even if the velocity on each half is correct only on a right-open
interval there.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.IncompressibleFlow.Vorticity
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

public section
open Set
open scoped ContDiff Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector

namespace VorticityPreparation.LocalizedVorticity

variable {L a b c : ℝ} {ν ν' : ℝ → ℂ} {v v' : ℝ → VF}

/-! ## Passive gain -/

namespace Gain
variable {g g' : ℝ}

/-- Through any prefix. -/
theorem bound_at (h : Gain L ν v a b g) {w : ℝ → VF} {A : ℝ}
    (hw : Advects L ν v w (Icc a b)) (hA : SupLe (w a) A) {t} (ht : t ∈ Icc a b) :
    SupLe (w t) (g * A) :=
  h.bound le_rfl ht.1 ht.2 (hw.restrict le_rfl ht.2) hA

theorem restrict {s t} (h : Gain L ν v a b g) (hs : a ≤ s) (ht : t ≤ b) :
    Gain L ν v s t g :=
  ⟨h.one_le, fun hl hm hr => h.bound (hs.trans hl) hm (hr.trans ht)⟩

theorem mono (h : Gain L ν v a b g) (hle : g ≤ g') : Gain L ν v a b g' where
  one_le := h.one_le.trans hle
  bound hs hst ht hw hA :=
    (h.bound hs hst ht hw hA).mono (mul_le_mul_of_nonneg_right hle hA.nonneg)

theorem congr_Ico (h : Gain L ν v a b g) (hn : EqOn ν' ν (Ico a b))
    (hv : EqOn v' v (Ico a b)) :
    Gain L ν' v' a b g where
  one_le := h.one_le
  bound hs hst ht hw :=
    have sub := Ico_subset_Ico hs ht
    h.bound hs hst ht (hw.congr_Ico (hn.symm.mono sub) (hv.symm.mono sub) (eqOn_refl ..))

theorem join {v₁ v₂} (h₁ : Gain L ν v₁ a c g) (h₂ : Gain L ν v₂ c b g')
    (hv₁ : EqOn v v₁ (Ico a c)) (hv₂ : EqOn v v₂ (Ico c b)) :
    Gain L ν v a b (g * g') where
  one_le := one_le_mul_of_one_le_of_one_le h₁.one_le h₂.one_le
  bound {s t A w} hs hst ht hw hA := by
    have h := h₁.congr_Ico (eqOn_refl ..) hv₁
    have k := h₂.congr_Ico (eqOn_refl ..) hv₂
    have pg := zero_le_one.trans h.one_le
    have pg' := zero_le_one.trans k.one_le
    rcases le_total t c with htc | hct
    · exact (h.mono (le_mul_of_one_le_right pg k.one_le)).bound hs hst htc hw hA
    rcases le_total c s with hcs | hsc
    · exact (k.mono (le_mul_of_one_le_left pg' h.one_le)).bound hcs hst ht hw hA
    rw [mul_comm g, mul_assoc]
    exact k.bound le_rfl hct ht (hw.restrict hsc le_rfl)
      (h.bound hs hsc le_rfl (hw.restrict le_rfl hct) hA)

end Gain

/-! ## Chopped paths -/

namespace Track

variable {J K : Track} {f g i : VF}

namespace Chopped

variable {E R : ℝ} (h : Chopped L ν v a b f g J E R)
include h

theorem le : a ≤ b := by
  induction h with
  | segment le => exact le
  | join _ _ l r => exact l.trans r
  | mono _ _ _ ih => exact ih

theorem nonneg : 0 ≤ E ∧ 0 ≤ R := by
  induction h with
  | segment _ _ _ err rough => exact ⟨err.nonneg, (jetSupNorm_nonneg ..).trans rough⟩
  | join _ _ l r => exact ⟨add_nonneg l.1 r.1, add_nonneg l.2 r.2⟩
  | mono _ e r ih => exact ⟨ih.1.trans e, ih.2.trans r⟩

theorem start : WellField L f := by
  induction h with
  | segment le adv => exact adv.slice ⟨le_rfl, le⟩
  | join _ _ l => exact l
  | mono _ _ _ ih => exact ih

theorem reg (hL : 0 < L) : CxRPer ∞ L J (Icc a b) := by
  induction h with
  | segment _ adv => exact adv.reg.cxRPer hL isCompact_Icc
  | join _ _ l r => exact splice_reg rfl l r
  | mono _ _ _ ih => exact ih

theorem congr_Ico (hn : EqOn ν' ν (Ico a b)) (hv : EqOn v' v (Ico a b)) :
    Chopped L ν' v' a b f g J E R := by
  induction h with
  | segment le adv out err rough =>
      exact .segment le (adv.congr_Ico hn hv (eqOn_refl ..)) out err rough
  | @join a _ b _ _ _ _ _ _ _ _ _ l r hl hr =>
      have left := Ico_subset_Ico (le_refl a) r.le
      have right := Ico_subset_Ico l.le (le_refl b)
      exact .join (hl (hn.mono left) (hv.mono left)) (hr (hn.mono right) (hv.mono right))
  | mono _ e r ih => exact (ih hn hv).mono e r

end Chopped

variable {r : Room} {S T : MotionSchedule} {e : Env} {p q : Budget}

/-- A segment and its final cut constitute a track. -/
theorem Good.segment (hle : S.a ≤ S.b)
    (adv : Advects r.L e.ν (r.velocity S e J) J S.I) (start : J S.a = f)
    (bound : ∀ t ∈ S.I, SupLe (J t) p.amp)
    (gain : Gain r.L e.ν (r.velocity S e J) S.a S.b p.gain)
    (out : WellField r.L g)
    (rough : bcNorm 1 (g - J S.b) ≤ p.rough)
    (err : SupLe (g - J S.b) p.err) : Good r S e p f g J := by
  subst f
  exact ⟨.segment hle adv out err rough, gain, bound _ ⟨le_rfl, hle⟩, bound⟩

namespace Good

variable (h : Good r S e p f g J)
include h

theorem le : S.a ≤ S.b := h.chopped.le

theorem err_nonneg : 0 ≤ p.err := h.chopped.nonneg.1

theorem reg (hL : 0 < r.L) : CxRPer ∞ r.L J S.I := h.chopped.reg hL

theorem mono (hpq : p ≤ q) : Good r S e q f g J :=
  ⟨h.chopped.mono hpq.2.2.2 hpq.2.1, h.gain.mono hpq.2.2.1,
   h.start_le.mono hpq.1, fun _ ht => (h.bound _ ht).mono hpq.1⟩

theorem seq (k : Good r T e q g i K) (hj : S.b = T.a) :
    Good r (S.seq T) e (p.seq q) f i (splice S.b J K) := by
  let v := r.velocity (S.seq T) e (splice S.b J K)
  have hl : EqOn v (r.velocity S e J) (Ico S.a S.b) := fun _ ht => velocity_seq_before ht.2
  have hr : EqOn v (r.velocity T e K) (Ico S.b T.b) := fun _ ht => velocity_seq_after ht.1
  exact {
    chopped := .join (h.chopped.congr_Ico (eqOn_refl ..) hl)
      (Chopped.congr_Ico (hj ▸ k.chopped) (eqOn_refl ..) hr)
    gain := h.gain.join (hj ▸ k.gain) hl hr
    start_le := h.start_le.mono (le_max_left ..)
    bound := splice_all hj (fun _ w => SupLe w _)
      (fun _ ht => (h.bound _ ht).mono (le_max_left ..))
      (fun _ ht => (k.bound _ ht).mono (le_max_right ..))
  }

end Good

theorem Hol.seq {U : Set ℂ} {J K : ℂ → Track} (h : Hol S.I J U) (k : Hol T.I K U)
    (hj : S.b = T.a) :
    Hol (S.seq T).I (fun z => splice S.b (J z) (K z)) U := by
  intro t ht x
  rcases lt_or_ge t S.b with hlt | hle
  · simp only [splice, ite_eq_left hlt]; exact h t ⟨ht.1, hlt.le⟩ x
  · simp only [splice, ite_eq_right hle.not_gt]; exact k t ⟨hj.ge.trans hle, ht.2⟩ x

end Track

theorem ProbeNear.mono {r S e f J ε ε'} (h : ProbeNear r S e f J ε) (le : ε ≤ ε') :
    ProbeNear r S e f J ε' := by
  intro u A hu hb
  obtain ⟨z, adv, start, bound⟩ := h hu hb
  exact ⟨z, adv, start, fun _ ht => (bound _ ht).mono
    (mul_le_mul_of_nonneg_right le hb.nonneg)⟩

end VorticityPreparation.LocalizedVorticity

end

end OAI.MathematicalPhysics.NavierStokes
