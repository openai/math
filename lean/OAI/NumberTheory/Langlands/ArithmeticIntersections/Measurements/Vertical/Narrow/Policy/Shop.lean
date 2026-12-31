module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Process
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Helpers
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Layer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Append
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Printed
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.KitGood
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.Till
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.Counter

/-!
# Shop for narrow robustness
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Policy

open Oscillator Exposure

variable {p : ℕ} [Fact p.Prime] {N L : Type} {c : LocalScene p N}
variable (P : Policy c L) (B : Set Var) (K : Kit c.s p N L)

def outlets : Scope c.D.data L :=
  (fun d : Desk c L => ⟨d.M,d.g,d.base⟩) '' {d | d.Tests P B K}

private abbrev token (s : Counter c L) (e : Equiv.Perm Var) : Desk c L :=
  ⟨s.L,s.key,e,s.bg,s.H,s.T⟩

private theorem outlets_eq :
    P.outlets B K = outlet (fun s => ∃ e, (token s e).Tests P B K) := by
  refine Set.ext fun _ => ?_
  constructor
  · rintro ⟨d,h,rfl⟩
    change d.Tests .. at h
    exact ⟨⟨d.M,d.g,d.bg,d.H,d.T⟩,⟨⟨h.good,h.legal⟩,d.e,h⟩,rfl⟩
  · rintro ⟨s,⟨-,e,h⟩,rfl⟩
    exact ⟨_,h,rfl⟩

variable [Finite L]

def shelf : State c.D.data L := (P.outlets B K).till

variable [Process] [Literal.Helpers]

private theorem shop : Shop c (P.outlets B K) := by
  rw [outlets_eq]
  apply outlet_shop
  rintro s J e l ⟨e',h⟩ j r f
  have a := l.add j f
  exact ⟨e', h.pins,
    P.closed l.1 l.2 (s.extends_kit ..) a.1
      (.union_printed ((r.rename j e).pull _) l.1 ((j.rename e).pull _) f.compat)
      h.allows,
    a.1, a.2, h.sub.trans (s.extends_kit ..)⟩

theorem tariff {z} (hz : Resident c z) {b : ℝ} (hb : 0 ≤ b) :
    (P.shelf B K).gap z ≤ ENNReal.ofReal b ↔ Fund P B K z.val b := by
  rw [shelf, Scope.toll _ (P.shop B K z hz) hb]
  refine ⟨fun h _ k => h _ ⟨_,k,rfl⟩,?_⟩
  rintro h _ ⟨_,k,rfl⟩
  exact h _ k

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Policy
