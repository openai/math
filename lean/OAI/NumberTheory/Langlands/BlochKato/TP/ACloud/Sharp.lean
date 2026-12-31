module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Tether.Shear
public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Slope

/-! Sharp padding estimate. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace ACloud

open Set Filter
open scoped NNReal ENNReal Pointwise Topology

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]
variable (A : ACloud E X)

theorem nonempty (r) : (A.ball r).Nonempty := ⟨_, A.zero _⟩

theorem tether_of (S : Set X) (h : ∀ r, 0 < r → E.h S (A.ball r) ≠ ∞) :
    E.Tether S {0} := by
  refine ⟨Ioi (0:ℝ≥0), ⟨⟨1,mem_Ioi.mpr zero_lt_one⟩⟩, fun r => A.ball r, ?_, ?_,
    fun r => ⟨A.compact _, h _ r.property⟩⟩
  · intro i j
    rcases le_total i j with e|e
    · exact ⟨i, .rfl, A.mono e⟩
    · exact ⟨j, A.mono e, .rfl⟩
  · rw [← A.sep]
    exact fun _ w => A.right fun s hs => mem_iInter.mp w ⟨s,hs⟩

theorem tether (hf : A.rank ≠ ∞) (r) : E.Tether (A.ball r) {0} :=
  A.tether_of _ fun _ hs => by rw [A.h_eq hs]; exact A.H_fin hf _

theorem H_pad (hf : A.rank ≠ ∞) (a b) :
    A.H a + A.H b ≤ A.H ((1+b)*a+b) := by
  rw [← A.h_mul (show 0 < 1+b by positivity) a]
  refine le_trans ?_ ((A.tether hf ((1+b)*a)).shear A.stone (A.stable _)
    (A.compact b) (A.nonempty _) (A.nonempty _) (fun _ u _ v => A.add u v)
    (A.compact 1))
  refine add_le_add (E.h_mono .rfl ?_) le_rfl
  rintro _ ⟨_,u,_,v,rfl⟩
  exact A.sub u v

theorem H_upper (b : ℝ≥0) :
    A.H b ≤ A.rank * .ofReal (Real.log ((1+b : ℝ≥0) : ℝ)) := by
  rcases eq_or_ne b 0 with rfl|nz
  · rw [A.H_small zero_le]
    exact zero_le
  have hb : 1 < 1+b := lt_add_of_pos_right _ (pos_iff_ne_zero.mpr nz)
  by_cases h : A.rank = ∞
  · have : 0 < Real.log ((1+b:ℝ≥0):ℝ) := Real.log_pos (by exact_mod_cast hb)
    rw [h, ENNReal.top_mul (ENNReal.ofReal_pos.mpr this).ne']
    exact le_top
  have step (n : ℕ) : ∃ a, 1 + a = (1+b)^n ∧ A.H b * n ≤ A.H a := by
    induction n with
    | zero => exact ⟨0,by simp,by simp⟩
    | succ n ih =>
      obtain ⟨a,e,v⟩ := ih
      rw [Nat.cast_succ, mul_add, mul_one, pow_succ', ← e]
      exact ⟨_, by ring, (add_le_add_left v _).trans (A.H_pad h a b)⟩
  refine ge_of_tendsto (A.tendsto_power hb) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by simp))]
  obtain ⟨a,e,v⟩ := step n
  rw [← e]
  exact v.trans (A.H_mono le_add_self)

theorem rank_zero_iff : A.rank = 0 ↔ A.tame = ⊥ := by
  constructor
  · intro h
    have tiny (r : ℝ≥0) : A.ball r ⊆ A.ball 0 :=
      fun _ w => A.right fun s hs =>
        A.stone.reflect (A.compact s)
          (show E.h (A.ball r) (A.ball s) = 0 by
            rw [A.h_eq hs]
            refine nonpos_iff_eq_zero.mp ((A.H_upper _).trans ?_)
            rw [h, zero_mul]) w
    apply bot_unique
    intro x hx
    change x = 0
    rw [← mem_singleton_iff, ← A.sep]
    apply A.fee_zero_iff.mp
    refine nonpos_iff_eq_zero.mp (le_of_forall_pos_le_add fun c hc => ?_)
    obtain ⟨r,v⟩ := hx c hc
    rw [zero_add]
    exact E.payMono v fun _ w => tiny r w
  · intro h
    have sub (r) : A.ball r ⊆ A.ball 1 := by
      intro x w
      have := A.bounded w
      rw [h, Submodule.mem_bot] at this
      exact this.symm ▸ A.zero 1
    refine nonpos_iff_eq_zero.mp ?_
    have hs : A.H (amp 1) = 0 := (A.stable _).h_subset (sub _)
    simpa [hs] using A.rank_mul 1

end ACloud

end OAI.NumberTheory.Langlands.BlochKato.TP
