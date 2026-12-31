module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Printer.Meaning
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.ExactAddAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.RawBase
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldScalar

/-!
# Asymptotic absorption of trials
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
variable [Process] [Helpers] [ExactAddAPI]

namespace World
variable {D : Stage p N κ} {w : World D} {t b : ℝ}

lemma Means.has_full {x} {Y Z : Raw p Ls}
    (hy : w.Means t Y x) (hz : w.Means t Z x) (hp : w.Has (D.full (0,t) Y b)) :
    w.Has (D.full (0,t) Z b) := by
  have hn := (hz.sub hy).null_iff.mpr (sub_self _)
  have hd := Val.full (hn (b+1)) b (lt_add_one _)
  simpa only [sub_add_cancel] using
    has_full_add hd hp (hz.sub hy).live.liveAt hy.live.liveAt

end World

omit [Finite M] [Nontrivial N] [RawLaw] [Assembly.Theorem] [Process] [Helpers] [ExactAddAPI] in
lemma Stack.In.extend {D : Stage p N κ} {u v : World D} {t} {f : L → M}
    {s : Stack D t f} (h : s.In u) (hu : u ≤ v) : s.In v :=
  (h.and (World.sub hu)).mono fun _ k => k.1.trans k.2

namespace Printer

variable (A : Printer P a)
variable {m m' : ℕ → ℕ} {D : Stage p N (.fixed M)}
variable {d : ℝ} {r : ℕ → P.R → QpBar p}

omit [ExactAddAPI] in
lemma price_trial (hm : Tendsto m D.U atTop) (e : Perms ℕ) (b : ℝ) :
    (A.stack D hm r 0 id e).price b =
      fun n => A.trial (D.c n) (m n) (r n) b := by
  simp [A.price_stack,Scene.vert_zero]

lemma absorb (hm : Tendsto m D.U atTop) (hm' : Tendsto m' D.U atTop)
    (he : D.bg = 1) (hr : ∀ n j, Grade (r n j) d) (b) :
    Probe.WeakLE D.U
      ((fun n => A.trial (D.c n) (m n) (r n) b) *
       (fun n => A.trial (D.c n) (m' n) (r n) b))
      (fun n => A.trial (D.c n) (m n) (r n) b) := by
  let s := A.stack D hm r 0 id 1
  -- First put ourselves in the world with the first trial installed in full.
  -- Arrange to take the second trial with fresh names over it.
  obtain ⟨e,k⟩ := A.fits hm' r (s.in_buy b).ledger
  let s' := A.stack D hm' r 0 id e
  have hin : s.In k.install := (s.in_buy b).extend k.free.le
  -- In the joint world (second prefix installed), the signals have
  -- exactly the same model evaluation. Thus the second can be paid too.
  have hp : k.install.Has (D.full (0,0) s'.signal b) :=
    (A.means_bounded hin hr).has_full (A.means_bounded k.inside hr)
      ((s.paid_buy b).extend k.free.le)
  have hu := (k.upper_free hp).shift (fun n => -(s.z n).offset)
  rw [← A.price_trial hm 1, ← A.price_trial hm' e]
  change Probe.WeakLE D.U (s.price b * s'.price b) (s.price b)
  simp_rw [show s.price b = _ from funext (s.price_eq (b := b) he),
    Pi.mul_def, Probe.shift_mul]
  exact hu

end Printer

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
