module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Ticket
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Probe.AsymLE
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.WorldCost

/-!
# Trial pricing in worlds
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {N M L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Finite L] [∀ n, Finite (Ls n)]

variable {D : Stage p N κ} {w : World D}
variable {t : ℝ} {f : L → M}

/-- A stack of increasingly accurate tickets. -/
structure Stack (D : Stage p N κ) (t : ℝ) (f : L → M) where
  m : Ω → ℕ
  tendsto : Tendsto m D.U atTop
  z (n) : Ticket (D.c n) t (f ∘ κ n) (m n)

/-- Total accounting across samples. -/
def World.account (w : World D) (n : Ω) :=
  total (D.c n) (D.bg n) (w.k n) .one

namespace Stack
variable (s : Stack D t f)

def price (b : ℝ) (n) := (s.z n).price b
def signal : Raw p Ls := fun n => (s.z n).signal

/-- Installed prefixes. -/
def In (w : World D) : Prop :=
  ∀ᶠ n in D.U, (s.z n).kit.Sub (w.k n)

/-- World accepts these tickets. -/
def Fits (w : World D) : Prop :=
  ∀ᶠ n in D.U, (s.z n).Fits (w.k n)

lemma In.ledger {s : Stack D t f} (h : s.In w) : w.Ledger t f :=
  h.mono fun n k => (s.z n).bounded.sub.trans k

def buy (b : ℝ) : World D :=
  ⟨fun n => (s.z n).finalKit b,.of_forall fun n => (s.z n).good_final b⟩

lemma in_buy (b) : s.In (s.buy b) := .of_forall fun _ => Kit.sub_add

lemma paid_buy (b) : (s.buy b).Has (D.full (0,t) s.signal b) :=
  .of_stock (.of_forall fun _ => Set.subset_union_right)

lemma price_eq {b} (he : D.bg = 1) (n) :
    s.price b n = ((s.buy b).account n).shift (-(s.z n).offset : ℝ) := by
  unfold World.account total
  rw [he, Pi.one_apply, one_mul]
  rfl

lemma small {r : ℝ} (hr : 0 < r) : ∀ᶠ n in D.U, tolerance (s.m n) ≤ r :=
  (tendsto_one_div_add_atTop_nhds_zero_nat.comp s.tendsto).eventually (ge_mem_nhds hr)

variable {s} {b r : ℝ}

lemma cost_buy [Finite M] [Process] [Helpers] (hp : Probe.WeakLE D.U (D.bg * s.price b) D.bg) :
    World.Free ⊥ (s.buy b) :=
  fun r hr => (hp r hr).mono fun n hn => (s.z n).spend_final hn

namespace Fits

/-- Installing prefix. -/
def install (h : s.Fits w) : World D :=
  ⟨fun n => (w.k n).union (s.z n).kit,
   h.mono fun _ k => (k.bounded (P := 1)).target⟩

lemma free (h : s.Fits w) : w.Free h.install := by
  intro r hr
  filter_upwards [h,s.small hr] with n h hr
  exact h.bounded.spend (by linarith)

lemma inside (h : s.Fits w) : s.In h.install :=
  h.mono fun _ k => k.in_union


variable [Process] [Helpers]

lemma upper (h : s.Fits w) (hq : h.install.Afford (D.full (0,t) s.signal b) r) :
    Probe.WeakLE D.U (w.account * s.price b) (fun n => (w.account n).shift r) := by
  intro ε hε
  filter_upwards [h,s.small (half_pos hε), hq (r+ε/2) (by linarith)] with n k hs hq
  rw [Probe.shift_shift, ← EReal.coe_add]
  exact (k.upper (P := D.bg n) hq).trans
    (Probe.shift_mono le_rfl (EReal.coe_le_coe (by linarith)))

lemma upper_free (h : s.Fits w) (hq : h.install.Has (D.full (0,t) s.signal b)) :
    Probe.WeakLE D.U (w.account * s.price b) w.account := by
  simpa using h.upper hq

end Fits
end Stack

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
