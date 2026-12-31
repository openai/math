module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Solver
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.ClimateBasic
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Extract
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.ShieldStatement

/-!
# Resources at scalar cuts

Common toolkit: paying for scalar cuts and obtaining register
guarantees, scheduling pieces one after another.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open scoped FastVector

namespace VorticityPreparation.LocalizedVorticity.Book

open Set

/-! ## Paying at scalar cuts -/

section
open scoped Finance

variable {c : Caps} {E : ℝ}

namespace Fees

/-! More rules, e.g. charging the actual cost for `unit`. -/

@[scoped trop_rule] theorem unit (p : Cell) :
    p.unit = p.E ^ (-3.05 : ℝ) * p.h := rfl

@[scoped trop_rule] theorem regRad (p : Cell) :
    p.regRad = p.N ^ (0.1 : ℝ) := rfl

@[scoped trop_rule] theorem fee :
    c.fee E = c.Q⁻¹ * (c.cell E).unit := rfl

end Fees
open scoped Fees

variable [c.Funds]

theorem duty_fee (h : c.Allows E) : c.fee E ∈ c.Duties := by
  constructor <;> finance [h]

end

end VorticityPreparation.LocalizedVorticity.Book

/-! ## Register at those cuts -/

namespace VorticityPreparation.LocalizedVorticity.Book

/-- The kit chosen at the cap spacing supplies the profile register. -/
theorem kit_good [Wash.API] : ForCaps fun c => c.kit.Good c.N := by
  intro _ _ h
  exact h.grows_N.tendsto.eventually Wash.canonical_kit.good

theorem washRent [Wash.API] : ForReels fun c _ => c.kit.Good c.N :=
  ForReels.of_caps (@kit_good _)

/-- Reduction to unit input packets in homogeneous estimates. -/
theorem via_unit {r A} {f : VF} (hf : IsPacket r f) (hb : SupLe f A) :
    ∃ x, IsPacket r x ∧ SupLe x 1 ∧ f = (A : ℂ) • x := by
  rcases hb.nonneg.eq_or_lt with he | hp
  · subst A
    refine ⟨0, IsPacket.zero r, SupLe.zero.mono zero_le_one, ?_⟩
    rw [smul_zero]
    exact funext fun x => norm_le_zero_iff.mp (hb x)
  refine ⟨_, hf.smul (A : ℂ)⁻¹, (hb.smul _).mono ?_, ?_⟩
  · rw [norm_inv, Complex.norm_of_nonneg hp.le, inv_mul_cancel₀ hp.ne']
  · rw [smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hp.ne')]

end VorticityPreparation.LocalizedVorticity.Book

namespace VorticityPreparation.LocalizedVorticity.Register.Good

open SDK
variable {r : Register} {N : ℝ} (h : r.Good N) {m : Mode}
include h

theorem test_profile : TestVF m (fun _ => r.profile) := by
  refine TestVF.const fun x => ?_
  ext i
  exact Complex.conj_eq_iff_im.mp (congrArg (fun v : C3 => v i) (h.real x))

theorem test_read {A} {f : ℂ → VF} (hc : ∀ z ∈ disk, Continuous (f z))
    (hb : ∀ z ∈ disk, SupLe (f z) A) (ht : TestVF m f) :
    Test m (fun z => r.read (f z)) := by
  cases m
  · exact hol_field_op r.read (fun _ _ _ _ => map_sub _ _ _) (fun _ _ _ => map_smul _ _ _)
      (fun _ _ _ => h.read_bd) Metric.isOpen_ball hc hb (TestVF.hol_iff.mp ht)
  · intro z hz
    apply Complex.conj_eq_iff_im.mp
    rw [← h.read_conj]
    congr 1
    ext x i
    exact Complex.conj_eq_iff_im.mpr (ht x i z hz)

end VorticityPreparation.LocalizedVorticity.Register.Good

namespace VorticityPreparation.LocalizedVorticity.Caps

open scoped Finance
variable {c : Caps} {E : ℝ} [c.Funds] {f : VF}

theorem Canon.sup (h : c.Canon E f) (hE : c.Allows E) (hr : c.reg.Good c.N) :
    SupLe f 11 := by
  rw [← sub_add_cancel f c.reg.profile]
  exact (h.near.add hr.bd).mono (by linarith [show E⁻¹ ≤ 1 by pay [hE]])

theorem canon_profile (hE : c.Allows E) (hr : c.reg.Good c.N) :
    c.Canon E c.reg.profile := by
  refine ⟨hr.toIsPacket.mono (by unfold Cell.regRad; pay), hr.read_profile, ?_⟩
  rw [sub_self]
  exact SupLe.zero.mono (by pay [hE])

end VorticityPreparation.LocalizedVorticity.Caps

/-! ## Scheduling -/

namespace VorticityPreparation.LocalizedVorticity.Book
open Set

variable {c : Caps} {ι : Type}

namespace Paid

variable {S T : MotionSchedule} {a b d : ℝ} {A B : Set R3}

theorem le (h : Paid c A a b S) : S.a ≤ S.b := h.2.2.1

theorem seat (h : Paid c A a b S) (hAB : A ⊆ B) : Paid c B a b S :=
  ⟨h.1, h.2.1, MotionSchedule.Performs.seat c h.2.2 hAB⟩

theorem match_time (h : Paid c A a b S) (k : Paid c B b d T) : S.b = T.a :=
  h.2.1.trans k.1.symm

theorem seq (h : Paid c A a b S) (k : Paid c A b d T) :
    Paid c A a d (S.seq T) :=
  ⟨h.1, k.2.1, h.2.2.seq k.2.2 (h.match_time k)⟩

end Paid

/-- Prepend a score; keep the same profile function. -/
def Tip.pre (T : Tip ι) (S : MotionSchedule) : Tip ι := ⟨S.seq T.score, T.profile⟩

/-- Scores lined up. -/
structure Consecutive (S T : MotionSchedule) : Prop where
  left : S.a ≤ S.b
  right : T.a ≤ T.b
  eq : S.b = T.a

variable {S T : MotionSchedule}

theorem Paid.consecutive {A B a b d}
    (h : Paid c A a b S) (k : Paid c B b d T) : Consecutive S T :=
  ⟨h.le, k.le, h.match_time k⟩

theorem Consecutive.left_subset (h : Consecutive S T) : S.I ⊆ (S.seq T).I :=
  MotionSchedule.left_subset h.eq h.right

theorem Consecutive.right_subset (h : Consecutive S T) : T.I ⊆ (S.seq T).I :=
  MotionSchedule.right_subset h.eq h.left

/-- There is enough time on this interval for n
steps with this duration floor. -/
abbrev Steps (d : ℝ) (n : ℕ) (a b : ℝ) :=
  b - a ∈ Icc (n * d) 1

namespace Steps

variable {d a b : ℝ} {n m : ℕ}

theorem one (h : Steps d 1 a b) : b - a ∈ Icc d 1 := by
  simpa only [Steps, Nat.cast_one, one_mul] using h

theorem split (h : Steps d (n + m) a b) (hd : 0 ≤ d) :
    ∃ t, Steps d n a t ∧ Steps d m t b := by
  rw [Steps, Nat.cast_add, add_mul, mem_Icc] at h
  refine ⟨a + n * d, ?_, ?_⟩
  · rw [Steps, add_sub_cancel_left]
    exact ⟨le_rfl, (le_add_of_nonneg_right (by positivity)).trans (h.1.trans h.2)⟩
  · rw [Steps, sub_add_eq_sub_sub]
    exact ⟨le_sub_iff_add_le'.mpr h.1, (sub_le_self _ (by positivity)).trans h.2⟩

end Steps

theorem Polished.pre {E} {P : Tip ι} (h : Polished c E P) (g : Consecutive S P.score) :
    Polished c E (P.pre S) :=
  let sub := g.right_subset
  { profiles := fun hw => h.profiles (hw.mono sub)
    heater := fun hw hk hb hp => h.heater (hw.mono sub) hk hb (hp.mono sub)
    test_profile := fun ht hw => h.test_profile (ht.mono sub) (fun z hz => (hw z hz).mono sub) }

/-! ## Splicing light paths -/

open SDK
variable {m : Mode}

structure Exposure (c : Caps) (S : MotionSchedule) (q J : ℝ → VF) : Prop where
  proxy : c.Proxy S.I q
  eq : EqOn q (c.proxyOf J) S.J

namespace Consecutive
variable {q J K : ℝ → VF} (h : Consecutive S T)
include h

theorem leftJ : S.J ⊆ (S.seq T).J :=
  Ico_subset_Ico le_rfl (h.eq.trans_le h.right)

theorem rightJ : T.J ⊆ (S.seq T).J :=
  Ico_subset_Ico (h.left.trans h.eq.le) le_rfl

theorem expose_left (e : Exposure c (S.seq T) q (splice S.b J K)) :
    Exposure c S q J :=
  ⟨e.proxy.mono h.left_subset, fun _ ht => by
    rw [e.eq (h.leftJ ht)]
    simp [Caps.proxyOf, splice, ht.2]⟩

theorem expose_right (e : Exposure c (S.seq T) q (splice S.b J K)) :
    Exposure c T q K :=
  ⟨e.proxy.mono h.right_subset, fun t ht => by
    rw [e.eq (h.rightJ ht)]
    simp [Caps.proxyOf, splice, (h.eq.trans_le ht.1).not_gt]⟩

end Consecutive

theorem pace_zero {I k B} (h : 0 ≤ B) : Pace I k B 0 :=
  fun _ _ _ _ => JetBoundAt.zero.weaken h

theorem pace_splice {k B J K} (h : S.b = T.a) (j : Pace S.I k B J) (k' : Pace T.I k B K) :
    Pace (S.seq T).I k B (splice S.b J K) :=
  splice_all h (fun _ => Jets k B) j k'

theorem tape_box {J I} (h : TestTape m I J) :
    TestTape m univ (fun z => I.indicator (J z)) := by
  intro t _
  by_cases a : t ∈ I
  · simp only [indicator_of_mem a]
    exact h _ a
  · simp only [indicator_of_notMem a]
    exact TestVF.zero

theorem tape_glue {J K I} (j : TestTape m I J) (k : TestTape m I K) (s) :
    TestTape m I (fun z => splice s (J z) (K z)) := by
  intro t ht
  by_cases h : t < s
  · simpa only [splice, ite_eq_left h] using j t ht
  · simpa only [splice, ite_eq_right h] using k t ht

end VorticityPreparation.LocalizedVorticity.Book

end

end OAI.MathematicalPhysics.NavierStokes
