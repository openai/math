module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Printer.Limit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Value
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.StageState
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Printer.Meaning
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldReflect
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldScalar

/-!
# Detect and pay for grades
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {N M L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Finite L] [∀ n, Finite (Ls n)]

variable [Finite M] [Nontrivial N]
variable [RawLaw] [Assembly.Theorem]
variable {a : Apt N} {P : UpgradeProgram p M}
variable [Process] [Helpers]

namespace Printer

variable (A : Printer P a)
variable {b t : ℝ} {f : L → M} {D : Stage p N κ} {u v w : World D}
variable {m : Ω → ℕ} {hm : Tendsto m D.U atTop} {e : Perms Ω}

open Assembly Assembly.Model
open MeasureTheory

variable [ExactAddAPI]

variable {U : Ultrafilter ℕ} (hU : U.toFilter ≤ atTop)
  (c : ℕ → LocalScene p N) (x : ∀ n, State (c n).D.data L)

variable (r : P.R → QpBar p)

lemma approxStack (b t : ℝ) (f : L → M) (e : Perms Ω) :
    Probe.Approx D.U
      ((A.stack D D.tail (fun _ => r) t f e).price b)
      (fun n => ((D.c n).D.vert t (A.limit (D.c n) r b)).pull (f ∘ κ n)) := by
  rw [A.price_stack]
  refine Probe.Approx.pull ⟨?_,?_⟩ (fun n => f ∘ κ n)
  · intro ε he
    filter_upwards [(A.approx_limit r b D.tail D.c).le ε he] with n h
    rw [← Scene.vert_shift]
    exact Scene.vert_mono _ _ h
  · intro ε he
    filter_upwards [(A.approx_limit r b D.tail D.c).ge ε he] with n h
    rw [← Scene.vert_shift]
    exact Scene.vert_mono _ _ h

lemma detect
    (h : Probe.WeakLE U (fun n => ((c n).D.vert t (A.limit (c n) r b)).pull f)
      (fun n => (x n).val)) :
    Grade ((⊥ : World (stateStage hU c x)).value P a t f r) b := by
  let D := stateStage hU c x
  let s := A.stack D D.tail (fun _ => r) t f 1
  have hp : Probe.WeakLE U (s.price b) D.bg :=
    (A.approxStack (D := D) r b t f 1).le.trans h
  have hc : World.Free ⊥ (s.buy b) :=
    s.cost_buy ((Probe.WeakLE.refl.mul hp).trans (.of_le (fun n => (x n).mul_self.le)))
  have he (B) := ((s.in_buy b).ledger.holds B).of_free hc
  have hm := A.means_value (s.in_buy b)
  have hg := (hm.grade_iff b).mpr ⟨hm.live,(s.paid_buy b).full.read⟩
  apply hg.of_norm_le
  rw [← World.map_value _ _ _ _ _ hc.le he, Good.norm_map_free hc]


omit [Finite M] [ExactAddAPI] in
lemma afford {Z : Raw p Ls} {d}
    (hm : w.Means t Z (w.value P a t f r))
    (hg : Grade (w.value P a t f r) d) (b : ℝ) :
    w.Afford (D.full (0,t) Z b) (max (b - d) 0 * (Λ Plane).real P.target) := by
  refine World.Afford.of_gt (fun k hk => ?_)
  let g (e : ℝ) := max (e - d) 0 * (Λ Plane).real P.target
  have h : Continuous g := by unfold g; fun_prop
  have hk' : ∀ᶠ e in nhdsWithin b (Set.Ioi b), g e < k :=
    (h.continuousWithinAt).eventually (gt_mem_nhds hk)
  obtain ⟨e,hek,he⟩ := (hk'.and self_mem_nhdsWithin).exists
  obtain ⟨v,hv,hg⟩ := Good.upgrade _ P.noncentral (w.on_value ..) hg e hek
  have hc : w.Cost v k := hv
  exact hc.afford hm.live.isOpen.legal_full
    (World.Val.full (((hm.extend hc.le).grade_iff _).mp hg) b he)


lemma upper
    (hf : State.Free U x (fun n => (c n).D.record (0,t) f)) {d}
    (hd : Grade ((⊥ : World (stateStage hU c x)).value P a t f r) d)
    (b : ℝ) :
    Probe.WeakLE U (fun n => ((c n).D.vert t (A.limit (c n) r b)).pull f)
      (fun n => (x n).val.shift (max (b - d) 0 * (Λ Plane).real P.target : ℝ)) := by
  let D := stateStage hU c x
  have he (B) : D.rawData.Holds ⊥ (0,t) (f ⁻¹' B) := by
    rw [stateStage_holds hU c x]
    exact free_record_iff.mp hf B
  let u : World D := ⟨fun n => ledger (D.c n) t f, .of_forall fun _ => good_ledger⟩
  have hl : u.Ledger t f := .of_forall fun _ => .refl _
  have eqn (n) : u.account n = (x n).val * ((c n).D.record (0,t) f).val :=
    congrArg _ bill_ledger
  have hu : Probe.WeakLE U u.account (fun n => (x n).val) := by
    rw [funext eqn]
    exact ((Probe.WeakLE.refl (x := fun n => (x n).val)).mul (Probe.weakLE_state.mpr hf)).trans
      (.of_le (fun n => (x n).mul_self.le))
  obtain ⟨e,k⟩ := A.fits D.tail (fun _ => r) hl
  have hm := A.means_value k.inside
  have hgrade : Grade (k.install.value P a t f r) d := by
    rw [← World.map_value _ _ _ _ _ bot_le he]
    exact hd.of_norm_le (Good.norm_map_le ..)

  have hprice := k.upper (afford r hm hgrade b)
  refine (A.approxStack (D := D) r b t f e).ge.trans
    ((Probe.WeakLE.of_le ?_).trans (hprice.trans (hu.shift _)))
  intro n
  have h1 : 1 ≤ u.account n := by
    rw [eqn, ← State.val_sup]
    exact State.one_le _
  exact (one_mul _).symm.le.trans (mul_le_mul_left h1 _)

end Printer

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
