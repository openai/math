module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Sharp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.FreqBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierUltraDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances

/-!
# Basic scales for seam analysis

Compare Rh (especially Rh1.2). Both statistical evolutions use probability,
but a good deal of the seam analysis consists of deterministic estimates
on chosen outcomes. Here are our conventions.

Work on the fixed period torus of one slice. Estimates are nonstandard.
The large frequency is `N`; soft bounds may lose `N^ε` for every ε,
sharp constants may **not**. This distinction matters particularly at
order `N⁻¹`.

* `Sob` uses the Fourier `torGauge`. Thus even in negative order we assert
  continuity (not a problem for us).
* `Macro` is sharp smooth control (each order); `Active` permits losses of
  subpowers, and powers of frequency corresponding to derivative count.
* `Paid s` means we could consign this field directly to a remainder at
  Sobolev order `s`, charging the budget at the next, sharp order `N⁻¹`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped FastInstances
open Stat Micro Ultra

abbrev Stage (E : Type) := Hy (V 3 → E)

local notation "N" => Freq.N
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smooth through all standard orders and periodic. -/
structure Smooth (u : Stage E) : Prop where
  per : Ev (TPer u)
  cd (k : ℕ) : Ev (ContDiff ℝ k u)

abbrev Sob (R : Hy ℝ → Hy ℝ → Prop) (s : ℝ) (u : Stage E) (c : Hy ℝ) : Prop :=
  GBound R (torGauge (sob s)) u c

def Macro (u : Stage E) (c : Hy ℝ) : Prop :=
  ∀ k : ℕ, Sob sharp.Bound k u c

def Active [Freq] (u : Stage E) (c : Hy ℝ) : Prop :=
  ∀ k : ℕ, Sob subpow.Bound k u (N^k * c)

/-- Also has pointwise control without additional cost. -/
structure Wide [Freq] (u : Stage E) (c : Hy ℝ) : Prop where
  active : Active u c
  bound (x : Hy (V 3)) : ‖u x‖ ≲ₛ c

structure Paid [Freq] (s : ℝ) (u : Stage E) : Prop where
  active : Active u 1
  bill : Sob sharp.Bound s u N⁻¹

/-! ## Elementary closure -/

variable {u v : Stage E} {s : ℝ} {c d : Hy ℝ} {ι : Type} {t : Finset ι}
variable {f : Hy (ι → V 3 → E)}

namespace Sob

variable {R : Hy ℝ → Hy ℝ → Prop} {b : Budget}

theorem congr (hu : Sob R s u c) (h : Ev (u = v)) : Sob R s v c :=
  GBound.congr hu h

theorem mono (hu : Sob b.Bound s u c) {b' : Budget} (h : b ≤ b') : Sob b'.Bound s u c :=
  GBound.mono hu h

theorem neg (hu : Sob R s u c) : Sob R s (-u) c :=
  (torGauge_evValid _).neg hu

variable [g : GRel R b]
include g

theorem bound (hu : Sob R s u c) : Sob b.Bound s u c :=
  GBound.bound hu

theorem trans (hu : Sob R s u c) (h : c ≲[b] d) : Sob R s u d :=
  GBound.trans hu h

theorem trans_rel (hu : Sob b.Bound s u c) (h : R c d) : Sob R s u d :=
  GBound.trans_rel hu h

theorem zero : Sob (E := E) R s 0 c :=
  (torGauge_evValid _).zero

theorem add (hu : Sob R s u c) (hv : Sob R s v c) : Sob R s (u + v) c :=
  (torGauge_evValid _).add hu hv

theorem sub (hu : Sob R s u c) (hv : Sob R s v c) : Sob R s (u - v) c :=
  (torGauge_evValid _).sub hu hv

theorem sum (h : ∀ i ∈ t, Sob R s (f i) c) : Sob R s (∑ i ∈ t, f i) c :=
  (torGauge_evValid _).sum h

end Sob

namespace Macro

theorem congr (hu : Macro u c) (h : Ev (u = v)) : Macro v c :=
  fun k => (hu k).congr h

theorem trans (hu : Macro u c) (h : c ≲[sharp] d) : Macro u d :=
  fun k => (hu k).trans h

theorem zero : Macro (E := E) 0 c := fun _ => .zero

theorem neg (hu : Macro u c) : Macro (-u) c := fun k => (hu k).neg

theorem add (hu : Macro u c) (hv : Macro v c) : Macro (u + v) c :=
  fun k => (hu k).add (hv k)

theorem sub (hu : Macro u c) (hv : Macro v c) : Macro (u - v) c :=
  fun k => (hu k).sub (hv k)

end Macro

namespace Active

variable [Freq]

theorem congr (hu : Active u c) (h : Ev (u = v)) : Active v c :=
  fun k => (hu k).congr h

theorem trans (hu : Active u c) (h : c ≲[subpow] d) : Active u d :=
  fun k => (hu k).trans ((Budget.Bound.refl _).mul h)

theorem zero : Active (E := E) 0 c := fun _ => .zero

theorem neg (hu : Active u c) : Active (-u) c := fun k => (hu k).neg

theorem add (hu : Active u c) (hv : Active v c) : Active (u + v) c :=
  fun k => (hu k).add (hv k)

theorem sub (hu : Active u c) (hv : Active v c) : Active (u - v) c :=
  fun k => (hu k).sub (hv k)

end Active

variable [Freq]

theorem Macro.active [Later] (hu : Macro u c) : Active u c := by
  intro k
  apply ((hu k).mono sharp_le).trans
  have hk : Ev (1 ≤ N^k) := Freq.huge.one_lt.mono fun h => one_le_pow₀ h.le
  fgrow [hk]

namespace Paid

theorem congr (hu : Paid s u) (h : Ev (u = v)) : Paid s v :=
  ⟨hu.active.congr h, hu.bill.congr h⟩

theorem zero : Paid (E := E) s 0 := ⟨.zero, .zero⟩

theorem neg (hu : Paid s u) : Paid s (-u) := ⟨hu.active.neg, hu.bill.neg⟩

theorem add (hu : Paid s u) (hv : Paid s v) : Paid s (u + v) :=
  ⟨hu.active.add hv.active, hu.bill.add hv.bill⟩

theorem sub (hu : Paid s u) (hv : Paid s v) : Paid s (u - v) :=
  ⟨hu.active.sub hv.active, hu.bill.sub hv.bill⟩

end Paid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh
