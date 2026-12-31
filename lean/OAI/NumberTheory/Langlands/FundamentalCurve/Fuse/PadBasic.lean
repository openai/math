module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Pad
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore

/-!
# Basics of single tape
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Fuse

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ}
variable {p q : Nat.Primes} {u v w : ℝ} {X Y Z : Box L}
variable {A B : Tape P L} {D E : Box L}

open Jet

namespace Pad

variable [Ambient R] (ha : Pad A)
include ha

lemma use (p : Nat.Primes) : p ∈ A.uses := ha.uses ▸ Set.mem_univ _

lemma weight (p : Nat.Primes) : (P.place p).weight = 1 :=
  ha.valid.places.weight (ha.use p)

lemma good (p : Nat.Primes) : (P.spec p).Good :=
  ha.valid.places.spec (ha.use p)

lemma ev_epic (hv : D.mass < v) : (A.ev D v).Epic :=
  ha.spec.slots.ev_epic hv

lemma ker (hv : 0 ≤ v) (D : Box L) :
    (jetSource (tag A)).ker v D.profile = (A.evG D v).ker :=
  ha.setup.label.kernel_profile ha.valid hv D

lemma code (hv : 0 ≤ v) (D : Box L) :
    (test P).Code (A.T v) (A.evG D v).ker := by
  refine ⟨?_,Bundle.rational_ker (A.T v) (A.S D v) _⟩
  rw [← ha.ker hv]
  exact ha.sections.core_ker hv _

lemma evG_epic (hv : D.mass < v) : (A.evG D v).Epic :=
  Bundle.epic_map _ _ (ha.ev_epic hv)

omit ha in
lemma shift_profile (D : Box L) (z : TimeGroup Unit) :
    D.profile.right z = (D.shift z.1.toAdd).profile := by
  ext x
  rw [Profile.right_apply, Box.profile_apply, Box.profile_apply]
  simp only [Prod.fst_mul, Prod.fst_inv, toAdd_mul, toAdd_inv, Box.shift_age,
    Box.shift_band, FBand.region, Set.mem_Ioc, FBand.shift_lo, FBand.shift_hi]
  simp only [← sub_eq_add_neg, lt_sub_iff_add_lt, sub_le_iff_le_add]

lemma act (hv : 0 ≤ v) (D : Box L) (z : TimeGroup Unit) :
    (test P).act (A.T v) z (A.evG D v).ker = (A.evG (D.shift z.1.toAdd) v).ker := by
  rw [← ha.ker hv, ← ha.ker hv, ← shift_profile]
  exact ha.sections.act_ker hv _ _

end Pad

lemma rk_push {X Y : R.G} (f : Mor X Y) (U) :
    rk (f.push U) = gap U f.ker := by
  rw [← Mor.pull_bot, ← Mor.gap_gc, gap, inf_bot_eq, Sb.rk_bot, sub_zero]

lemma model_support {z : TimeGroup Unit} (hz : z ∈ tsupport X.profile) :
    z.1.toAdd ∈ Set.Icc X.band.lo X.band.hi := by
  let x (z : TimeGroup Unit) := z.1.toAdd
  have sup : Function.support (X.profile (G := Unit)) ⊆ x ⁻¹' Set.Icc X.band.lo X.band.hi := by
    intro z h
    rw [Function.mem_support, Box.profile_apply] at h
    split at h
    · rename_i hz
      exact ⟨hz.1.le,hz.2⟩
    · exact (h rfl).elim
  exact closure_minimal sup (isClosed_Icc.preimage (by unfold x; fun_prop)) hz

lemma mass_shift (D : Box L) (z : ℝ) : (D.shift z).mass = D.mass := by
  simp [Box.mass]

end OAI.NumberTheory.Langlands.FundamentalCurve.Fuse
