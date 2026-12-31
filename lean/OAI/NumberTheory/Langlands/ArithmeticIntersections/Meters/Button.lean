module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.EtchHeat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Written.WrittenDigit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.RubbingOps

/-!
# Pinhole etchings
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]


open Measurements Digit Epoch

namespace Button

variable {p : ℕ} [Fact p.Prime] {D E : Type} [AddCommGroup D] [AddCommGroup E]
variable [Finite D] [Finite E]
variable [VerticalSystem] {N : Type} [Nontrivial N] {r : Epoch p N}
variable {f w m : ℝ} {U V : DShell p D} {x y : r.Clip (fun _ => D)}

def incline (f w : ℝ) := Real.log (w / f)

/-- In the object chart, the baseline is multiplied by f.
In the measurement chart it is multiplied by w. -/
def image (f w m : ℝ) (U : DShell p D) :=
  rescale (incline f w) (Digit.delta (f*m) U)

structure Trace (f w m : ℝ) (U : DShell p D) (x : r.Clip (fun _ => D)) : Prop where
  shell : IsShell U
  etch : r.Etch x (image f w m U)

structure Raw (f w m : ℝ) (U : DShell p D) (x : r.Clip (fun _ => D)) : Prop where
  shell : IsShell U
  rubbed : r.Rubbed (incline f w) x (Digit.delta (f*m) U)

open Classical in
def press (ok : Prop) (f w m : ℝ) (U : DShell p D) (r : Epoch p N) :
    r.Clip (fun _ => D) :=
  if ok ∧ PPower p D ∧ Stony (Digit.delta (f*m) U) then
    r.rub (incline f w) (Digit.delta (f*m) U)
  else r.heat (m*w)


omit [VerticalSystem] in
lemma exp (hf : 0 < f) (hw : 0 < w) : Real.exp (incline f w) = w / f :=
  Real.exp_log (div_pos hw hf)

variable {ok : Prop} [PeriodAPI] [PacketAPI]

omit [PeriodAPI] [PacketAPI] in
lemma off (h : ¬ ok) :
    press ok f w m U r = r.heat (m*w) := ite_eq_right (fun k => h k.1)



section
variable [Digit.RowAPI]

lemma written :
    Written p (fun a => press ok f w m U a.r) := by
  unfold press
  by_cases h : ok ∧ PPower p D ∧ Stony (Digit.delta (f*m) U)
  · simp only [ite_eq_left h]
    let := h.2.1
    exact Written.rub _ h.2.2
  simp only [ite_eq_right h]
  exact Written.heat _

lemma tame (hm : 0 ≤ m*w) :
    r.Tame (fun _ => 1) (press ok f w m U r) := by
  unfold press
  split
  · rename_i h
    let := h.2.1
    exact (r.rub_rubbed _ h.2.2).tame
  exact r.heat_tame tendsto_const_nhds hm

omit [PeriodAPI] in
lemma on [PPower p D] (h : ok) (hu : IsShell U) (k : Stony (Digit.delta (f*m) U)) :
    Raw f w m U (press ok f w m U r) :=
  ⟨hu, by rw [press, ite_eq_left ⟨h, inferInstance,k⟩]; exact r.rub_rubbed _ k⟩

end

variable [PPower p D]

omit [PacketAPI] in
lemma Raw.trace (h : Raw f w m U x) : Trace f w m U x := ⟨h.shell,h.rubbed.etch⟩

omit [PeriodAPI] [PacketAPI] [PPower p D] in
lemma Raw.stony (h : Raw f w m U x) : Stony (Digit.delta (f*m) U) :=
  h.rubbed.cert.choose_spec.1.stony


lemma Raw.direct [PPower p E] {V : DShell p E} {y}
    (h : Raw f w m U x) (k : Raw (r := r) f w m V y) :
    Raw f w m (Digit.direct U V) (bothClip x y) where
  shell := h.shell.direct k.shell
  rubbed := by rw [← Digit.direct_delta]; exact h.rubbed.direct k.rubbed

lemma Raw.project [PPower p E] (h : Raw f w m U x) (e : D ≃+ E) :
    Raw f w m (Digit.project (e : D →+ E) U)
      (pull (fun _ => e.symm.toEquiv) x) where
  shell := h.shell.project e.surjective
  rubbed := by rw [← project_delta]; exact h.rubbed.project e

variable (hf : 0 < f) (hw : 0 < w)
local notation "g" => physical p D
include hf hw

lemma Trace.curve (h : Trace f w m U x) (k : Trace f w m V y) :
    r.Curve (fun _ => 1) x y (w^2 * ((g).dSq U V / f^2)) := by
  have l := h.etch.curve k.etch
  rw [image,image,dSq_rescale (h.shell.delta _) (k.shell.delta _)] at l
  erw [(g).dSq_delta_delta h.shell k.shell, exp hf hw] at l
  convert l using 1
  ring


lemma trace_heat (hz : 0 ≤ m) :
    Trace f w m (g).std (r.heat (m*w)) where
  shell := (g).valid_std
  etch := by
    rw [image,rescale_delta,rescale_std,exp hf hw,← mul_assoc,div_mul_cancel₀ _ hf.ne',mul_comm w]
    exact r.heat_etch (mul_nonneg hz hw.le)

lemma Trace.spread {z} (h : Trace f w m U x) (k : Trace f w (m+z) (g).std y) :
    let v := w^2 * ((g).dSq U (g).std / f^2 - 2*z*((g).cost U / f) + z^2 * (g).mass)
    r.Curve (fun _ => 1) x y v ∧ r.Curve (fun _ => 1) y x v := by
  intro v
  have e : v = (g).dSq (image f w m U) (image f w (m+z) (g).std) := by
    rw [image,image,dSq_rescale (h.shell.delta _) (k.shell.delta _)]
    erw [(g).dSq_delta_delta h.shell k.shell,(g).cost_std,exp hf hw]
    unfold v
    field_simp; ring
  rw [e]
  exact ⟨h.etch.curve k.etch, by rw [(g).dSq_comm]; exact k.etch.curve h.etch⟩

omit hf hw [VerticalSystem] [PacketAPI] in
lemma stable (h : IsShell U) {a b t} (k : BetweenOn a b U (-logP p) 0)
    (ht : 0 ≤ t+a) :
    Stony (Digit.delta t U) :=
  ⟨h.delta _,_,zero_le_one.trans (le_max_right (t+b+1) _),
    k.delta ht (lt_of_lt_of_le (lt_add_one _) (le_max_left ..))⟩

end Button
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
