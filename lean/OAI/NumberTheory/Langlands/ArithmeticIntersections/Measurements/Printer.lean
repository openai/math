module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Uniform
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Charts.Net
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Printer.State
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Charts.Read
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Total

/-!
# Lower semicontinuity for uniform printer states
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Charts

open Filter Arith _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed Vertical Oscillator OC Literal
open scoped Ac PrimeCentral Topology ENNReal

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable {N L : Type} [Finite L] {X : Roster B N} {p : Nat.Primes} (S : Station X)

local notation "Good" => Net (X := X) (p := p) (L := L)
local notation "c" => S.samples.loc p

variable [Process]

theorem net_bill {K : Kit X.s p N L} (h : K.Good) (hb : K.Bus)
    {T : Stamp X.s p N L} (hT : T.Legal K.osc) (hn : T.rack = .nil) :
    Good (fun i => bill (c i) K T) := by
  obtain ⟨t,u,hb⟩ := hb
  change Good (fun i => ⨆ w, ⨆ (_ : UsesStock K.stock w),
    ⨆ z, X.f.cap (S.reader p i) K.osc noPenalty z (roll w T))
  apply net_iSup; intro w
  apply net_iSup; intro hw
  apply net_iSup; intro z
  have e := (rack_roll w T).trans hn
  have : IsEmpty (roll w T).rack.I := by rw [e]; infer_instance
  refine net_read S (ta := t) (tb := u) ?_ ?_
    (Process.valid X.f noPenalty z h.toValid (hw.roll_legal h.legal hT))
  · rintro (j|j)
    · exact (hb j j.property).1
    · exact isEmptyElim j.1
  · rintro (j|j)
    · exact (hb j j.property).2
    · exact isEmptyElim j.1


variable [Nontrivial N] [RawLaw] [Assembly.Theorem]
variable {a : Apt N} {P : UpgradeProgram p L}
variable {A : Printer P a} (h : A.atlas.Uniform)
include h

theorem net_trial (m r b) : Good (fun i => A.trial (c i) m r b) := by
  let j : X.world p := Classical.ofNonempty
  let z i := A.ticket (c i) m r
  have eq (i : X.world p) :
      A.trial (c i) m r b =
        (bill (c i) ((z j).finalKit b) .one).shift (-(z j).offset : ℝ) := by
    obtain ⟨hK,hx,hb⟩ := h.same (S.fixed p i) (S.fixed p j) m
    have hk : (z i).finalKit b = (z j).finalKit b := by
      have hz : (z i).signal = (z j).signal :=
        congrArg (fun x => run x P.polynomial r) hx
      exact congrArg₂ (fun K s => K.add (full X.f (0,0) s b)) hK hz
    have ho : (z i).offset = (z j).offset := hb
    change (bill (c i) ((z i).finalKit b) .one).shift (-(z i).offset : ℝ) = _
    rw [ho,hk]
  simp_rw [eq]
  exact (net_bill S ((z j).good_final b) (h.bus (c j) m) Stamp.legal_one rfl).shift _

variable [Helpers] [ExactAddAPI]

theorem net_limit (r b) : Good (fun i => A.limit (c i) r b) := by
  refine net_of_approx fun ε hε => ?_
  obtain ⟨m,hm⟩ := (A.uniform_fixed r b hε).exists
  exact ⟨_,net_trial S h m r b,fun i => (hm _).1,fun i => (hm _).2⟩

theorem net_state (t r b) : Good (fun i => (A.state (c i) t r b).val) :=
  (net_limit S h r b).vert t


end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Charts

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Filter Oscillator OC Literal

variable {p : ℕ} [Fact p.Prime] {N M : Type} [Nontrivial N] [Finite M]
variable [RawLaw] [Assembly.Theorem] [Process] [Helpers] [ExactAddAPI]
variable (s : Script) [h : @VerticalSystem.Law s.system]
variable {a : Apt N} {P : UpgradeProgram p M}

theorem Printer.eq_upgrade (A : Printer P a) (c : LocalScene p N) (t r b) :
    A.state c t r b = s.upgrade c P a t r b := by
  obtain hempty|_ := isEmpty_or_nonempty M
  · exact Subsingleton.elim ..
  let := s.system
  let U : Ultrafilter ℕ := .of atTop
  have hu : U.toFilter ≤ atTop := Ultrafilter.of_le _
  apply eq_of_forall_ge_iff
  intro z
  rw [← State.free_const U, ← State.free_const U,
    ← A.state c t r b |>.pull_id, ← (s.upgrade c P a t r b).pull_id]
  refine Iff.trans ?_ (VerticalSystem.free_upgrade_iff (c := fun _ => c)
    (x := fun _ => z) (P := P) (a := a) hu).symm
  refine ⟨fun h => ⟨h.mono le_rfl (fun _ => ?_), A.detect_state hu h⟩, fun h =>
    nonpos_iff_eq_zero.mp ((A.gap_state h.1 h.2 b).trans_eq (by simp))⟩
  simpa using A.record_le_state c t r b

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
