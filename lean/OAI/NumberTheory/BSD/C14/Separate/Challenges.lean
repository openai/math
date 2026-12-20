module

public import OAI.NumberTheory.BSD.C14.Separate.Market
import OAI.NumberTheory.ShaFiniteness.Flags.ChamberLevel

/-!
# Normalized readings and challenges for stabilization
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C14.Separate
open ShaFiniteness HeckeWeil.AR

variable {σ : Type*} {B : Bank σ} (s : Seed) (m : Gauge B)

/-- Scaled reading. -/
def normRead {α : Type*} (r : TapeBits → α) : B.X :=
  dil s.β⁻¹ (m.read r)

section
variable {α : Type*} {r : TapeBits → α}

lemma normRead_on {I : Finset ℕ} (hr : Balanced r) (h : DependsOn r I) :
    B.On (bits I) (normRead s m r) :=
  (m.read_on hr h).dil _

lemma normRead_neutral (r : TapeBits → α) : B.Neutral (normRead s m r) :=
  (m.read_neutral _).dil _

lemma act_normRead (hr : Balanced r) (g : Gate) :
    B.act g (normRead s m r) = normRead s m (fun w => r (g⁻¹ w)) := by
  rw [normRead, B.act_dil, m.act_read_comp hr]; rfl

lemma normRead_prod {β : Type*} {f : TapeBits → β}
    (h : Balanced (fun w => (r w, f w))) :
    normRead s m (fun w => (r w, f w)) = cadd (normRead s m r) (normRead s m f) := by
  rw [normRead, m.toMeter.read_prod h, dil_cadd]; rfl

lemma normRead_opp {I : Finset ℕ} (hr : Balanced r) (h : DependsOn r I) :
    ∃ x : B.X, B.On (bits I) x ∧ B.Neutral x ∧ cadd (normRead s m r) x = 0 := by
  have hx : m.Ch I (normRead s m r) := (m.toMeter.ch_read hr h).dil _
  obtain ⟨y, ⟨z, hz, rfl⟩, e⟩ := hx.exists_opp
  refine ⟨_, ?_, m.eval_neutral _, e⟩
  have := m.eval_over hz
  rw [← coe_bits] at this
  exact this

end

/-- External word with a proposed shift. -/
structure Probe (u : Param) where
  J : Finset ℕ
  α : Type
  r : TapeBits → α
  bal : Balanced r
  dep : DependsOn r J
  f : α → u.Γ

namespace Probe

variable {u : Param} (c : Probe u)

def ctrl : TapeBits → u.Γ := c.f ∘ c.r
def score : B.X := normRead s m c.r
def gate (y : Reg u.Γ) : Gate := y.subGate c.ctrl

lemma ctrl_dep : DependsOn c.ctrl c.J := fun _ _ h => congrArg c.f (c.dep h)

lemma score_on : B.On (bits c.J) (c.score s m) := normRead_on s m c.bal c.dep

lemma neutral : B.Neutral (c.score s m) := normRead_neutral s m _

variable {y : Reg u.Γ}

lemma control (hd : Disjoint y.bits c.J) : y.Control c.ctrl :=
  Reg.control hd c.ctrl_dep

lemma on {I : Finset ℕ} (hy : y.bits ⊆ I) :
    (c.gate y).On (↑(I ∪ c.J : Finset ℕ)) :=
  Reg.subGate_on (fun _ h => Finset.mem_union_left _ (hy h))
    (fun _ _ e => c.ctrl_dep fun _ h => e _ (Finset.mem_union_right _ h))

lemma act_fix (hd : Disjoint y.bits c.J) (k : TapeBits → u.Γ) :
    B.act (y.subGate k) (c.score s m) = c.score s m := by
  rw [score, normRead, B.act_dil,
    m.act_read_fix c.bal ((Reg.control hd c.dep).eq_subGate k)]

lemma combine (c' : Probe u) (hd : Disjoint c.J c'.J)
    (hc : Disjoint y.bits c.J) (hc' : Disjoint y.bits c'.J) :
    ∃ d : Probe u, d.J = c.J ∪ c'.J ∧
      d.score s m = cadd (c.score s m) (c'.score s m) ∧
      d.gate y = (c.gate y)⁻¹ * c'.gate y := by
  have hp := c.bal.prod c'.bal c.dep c'.dep (Finset.disjoint_coe.mpr hd)
  let d : Probe u := {
    J := c.J ∪ c'.J
    α := c.α × c'.α
    r := fun w => (c.r w, c'.r w)
    bal := hp
    dep := fun _ _ e => Prod.ext
      (c.dep fun _ i => e _ (Finset.mem_union_left _ i))
      (c'.dep fun _ i => e _ (Finset.mem_union_right _ i))
    f := fun x => -c.f x.1 + c'.f x.2 }
  refine ⟨d, rfl, normRead_prod s m hp, ?_⟩
  change y.subGate (-c.ctrl + c'.ctrl) = _
  rw [(c.control hc).neg.subGate_add (c'.control hc'), (c.control hc).subGate_neg]; rfl

lemma trivial (y : Reg u.Γ) :
    ∃ d : Probe u, d.J = ∅ ∧ d.score s m = 0 ∧ d.gate y = 1 := by
  refine ⟨⟨∅, Unit, fun _ => (), ?_, fun _ _ _ => rfl, 0⟩, rfl, ?_, y.subGate_zero⟩
  · exact balanced_subsingleton _
  · change dil _ (m.read (fun _ => ())) = _
    rw [Meter.read_subsingleton, dil_zero]

end Probe
end OAI.NumberTheory.BSD.C14.Separate
