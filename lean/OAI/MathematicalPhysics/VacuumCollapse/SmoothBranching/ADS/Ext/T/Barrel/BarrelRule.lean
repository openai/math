module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Barrel.Barrel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Passage to the ring after diagonalization
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Barrel

set_option autoImplicit false

noncomputable section

section

open Ultra Seed.Chamber
open scoped ContDiff FastInstances FastInstances.Normed Matrix.Norms.Elementwise

variable [Request] [Design] [Scene] [Sparse]

private theorem depth_big (n : ℕ) : Ev (n ≤ S 215) :=
  Sparse.infinite (by decide) (by decide) _

private theorem loss_bound : loss ≲[Seed.loss] 1 := by
  have hlarge : Huge 0 h⁻¹ := by
    intro x hx
    obtain ⟨a,e⟩ := std_zero_iff.mp hx
    price [e]
  unfold loss Seed.loss
  rw [hlarge.bound_subpow_iff]
  intro ε he p
  obtain ⟨a,e⟩ := std_zero_iff.mp he
  price [p,e]

private theorem above (n : ℕ) : d ^ (S 425 : ℝ) ≲[Seed.loss] h ^ n := by
  unfold Seed.loss
  price []

private theorem forget_loss {x y : Hy ℝ} (bound : Ev (|x| ≤ loss * y)) :
    x ≲[Seed.loss] y := by
  calc x ≲[Seed.loss] loss * y := .of_abs_le (bound.mono fun h => h.trans (le_abs_self _))
       _ ≲[Seed.loss] y := by simpa using loss_bound.mul (.refl y)

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {q : Hy (V 4)} {f : Hy (V 4 → F)}

private theorem mute (h0 : Ev (Mute f q)) (n : ℕ) :
    AllJetAt Seed.loss (h ^ n) f q := by
  intro k
  apply JetAt.of_std_pds (h0.mono fun h => h.1.of_le (WithTop.coe_le_coe.mpr le_top))
  intro l _
  refine .trans (.of_abs_le ?_) (above n)
  filter_upwards [h0, depth_big _] with i g g1
  rw [abs_norm]
  exact (g.2 l g1).trans (le_abs_self _)

private theorem raised {p u : Hy ℝ} (pos : Ev (0 < u))
    (cd : Ev (ContDiffAt ℝ ∞ f q)) (hu : Ev (Raised p u f q)) :
    TiltAt Seed.loss p (rate u) f q where
  nz := pos.mono fun hp i => by unfold rate; split <;> simp [hp.ne']
  cd k := cd.mono fun h => h.of_le (WithTop.coe_le_coe.mpr le_top)
  bound l := forget_loss (by
    filter_upwards [hu, depth_big l.length] with i g g1
    rw [abs_norm, ← mul_assoc]
    exact g l g1)

section
variable {k : Hy KCore} {a : Hy Field} {spin : Hy (Bool → ℝ)} {w : Hy Winding} {A : Hy Bands}
variable (hC : Ev (Clear k a spin w A))
include hC

private theorem speeds : Speeds k.g spin where
  error b := forget_loss (hC.mono fun h => h.error b)
  null_error b _ hq := forget_loss ((hC.and hq).mono fun h => h.1.null_error b _ h.2)

private theorem tuning : Tuning w where
  many := by
    have e := hC.mono fun h => h.many
    price [e]
  subpower := .trans (.of_le (.of_forall (Nat.cast_nonneg _)) (hC.mono fun h => h.max_depth)) loss_bound
  gap b K hK := by
    have lo := (hC.and hK).mono fun h => (h.1.gap b _ h.2.1 h.2.2).1
    have hi := (hC.and hK).mono fun h => (h.1.gap b _ h.2.1 h.2.2).2
    refine ⟨forget_loss hi, ?_⟩
    have lp : Ev (0 < loss) := .of_forall (Real.rpow_pos_of_pos d_pos _)
    price [lo, loss_bound, lp]

private theorem amplitudes : Amplitudes band w A where
  regular := hC.mono fun h => h.regular
  range _ hK := by
    have e := (hC.and hK).mono fun h => h.1.range _ h.2
    price [e, (tuning hC).many]
  soft _ hq :=
    raised (.of_forall (add_pos_of_pos_of_nonneg h_pos
      (add_nonneg (abs_nonneg _) (abs_nonneg _))))
      ((hC.and hq).mono fun h => h.1.regular.soft_cd _ h.2)
      ((hC.and hq).mono fun h => h.1.soft _ h.2)
  hard _ _ hq :=
    raised (.of_forall h_pos)
      ((hC.and hq).mono fun h => h.1.regular.amp_cd _ _ h.2)
      ((hC.and hq).mono fun h => h.1.hard _ _ h.2)
  mixed _ _ hm hq :=
    raised (.of_forall h_pos)
      ((hC.and hq).mono fun h => h.1.regular.amp_cd _ _ h.2)
      ((hC.and (hm.and hq)).mono fun h => h.1.mixed _ _ h.2.1 h.2.2)
  rapid _ q hq hn := by
    have gt : Ev (loss * h < normalGap q) := by
      by_contra hm
      apply hn (forget_loss ?_)
      filter_upwards [ev_not.mpr hm] with i h
      exact (abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))).trans_le (le_of_not_gt h)
    exact mute ((hC.and (hq.and gt)).mono fun h => h.1.rapid _ _ h.2.1 h.2.2)

private theorem ring : RingGood k a :=
  ⟨spin, speeds hC, band, w, A, by norm_num [band], tuning hC, amplitudes hC,
    fun _ hq => mute ((hC.and hq).mono fun h => h.1.expanded _ h.2)⟩

end

end

section
open Ultra

public theorem rule : Rule where
  ring _ _ _ h h' := by
    obtain ⟨_, e⟩ := ev_exists.mp ((h.and h').mono fun h => h.1 _ _ h.2)
    obtain ⟨_, e⟩ := ev_exists.mp e
    obtain ⟨_, e⟩ := ev_exists.mp e
    exact Barrel.ring e

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Barrel.rule

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Barrel
