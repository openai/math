module
public import OAI.NumberTheory.BSD.RADCOM.C03.Strong.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Envelope.Transport
import OAI.NumberTheory.BSD.RADCOM.Pressure.PinLimit
import OAI.NumberTheory.BSD.RADCOM.Pressure.Strong
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohLaw
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Map
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map
import OAI.NumberTheory.BSD.RADCOM.Hub.Compare.PressureIso

/-!
# Pinning under strong maps

Reflection of regularity. Strong-map builder theorem reduced
to envelope transport.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Filter Topology

variable {W V : Coh} {A : W.C.Ob} {B : V.C.Ob} {X : W.G.Cut} {Y : V.G.Cut}

/-- Preservation of pin cost implies preservation of degrees.
See also `Deg.ClosedLaw.tendsto_pinCost_diag_iff`. -/
theorem Reg.preserve_of_pin [W.Metric] [V.Metric]
    (hx : W.Reg A X) (hb : V.Bundle B)
    (eq : ∀ t, 0 ≤ t → (V.D B).pinCost Y t t = (W.D A).pinCost X t t) :
    V.Reg B Y ∧ V.deg B Y = W.deg A X := by
  have lim := hx.bundle.good.tendsto_pinCost_diag hx
  obtain ⟨hy,he⟩ := hb.good.closedLaw.tendsto_pinCost_diag_iff (x := Y) |>.mp
    (lim.congr' ((eventually_ge_atTop 0).mono fun t ht => (eq t ht).symm))
  exact ⟨hy, neg_injective he⟩

namespace Strong

section
variable [W.Strict] [V.Strict]

/-- Strong maps reflect regularity. -/
theorem reg_iff [W.Metric] [V.Metric] (F : W.Strong V)
    (hx : X ≤ (W.η.ob A).full) :
    V.Reg (F.c.ob A) (F.g.cut X) ↔ W.Reg A X := by
  refine ⟨fun hy => ?_, F.reg⟩
  have ha := F.bundle_iff.mp hy.bundle
  exact (hy.preserve_of_pin ha fun _ ht => (F.pinCost ha hx (add_nonneg ht ht)).symm).1

end

namespace Builder
variable {g : W.G.Map V.G} [g.Total] [g.PP] [g.Sym] [g.Strict]
variable {R : W.C.Ob → V.C.Ob → Prop}
variable (h : Builder W V g R)
include h

theorem logbook : Envelope.Logbook W V g R where
  left r := (h.bundle r).1
  right r := (h.bundle r).2
  eta := h.η
  one := h.one
  mul := h.mul
  plus := h.plus
  covers ha := by
    obtain ⟨_,_,f,r,hf,i⟩ := h.ess ha
    exact ⟨_,_,r,f.inv,(by simp [hf.src,hf.tgt]),i.inv⟩

theorem P (r : R A B)
    {ι : Type*} [Fintype ι] (p : Pens ι W.G.Cut) (t : ℝ)
    (hp : p.Nonneg) (hle : ∀ i, p.tgt i ≤ (W.η.ob A).full) :
    (V.D B).P (p.map g.cut) t = (W.D A).P p t := by
  let e := (Fintype.equivFin ι).symm
  rw [← Deg.P_reindex_equiv _ (p.map g.cut) t e, ← Deg.P_reindex_equiv _ p t e]
  exact h.P_fin r (p.reindex e) t (fun i => hp (e i)) (fun i => hle (e i))

theorem pinCost (r : R A B) (hx : X ≤ (W.η.ob A).full) {t s : ℝ} (ht : 0 ≤ t+s) :
    (V.D B).pinCost (g.cut X) t s = (W.D A).pinCost X t s := by
  have : g.ClosedSub := ⟨fun _ _ => Sheet.Map.Total.all _⟩
  have : g.LengthPreserving := .of_rk (fun _ _ => h.rk _)
  rw [Deg.pinCost, Deg.pinCost, g.len_cut (Sheet.Map.Total.all _) hx,
    ← h.P r (.single (t+s) X) _ (fun _ => ht) (fun _ => hx)]
  rfl

variable [W.Metric] [V.Metric]

theorem preserves (r : R A B) (hx : W.Reg A X) :
    V.Reg B (g.cut X) ∧ V.deg B (g.cut X) = W.deg A X :=
  hx.preserve_of_pin (h.bundle r).2 fun _ ht => h.pinCost r hx.le (add_nonneg ht ht)

variable [W.Strict] [V.Strict]

theorem build_of_transport [Envelope.Transports] :
    ∃ F : Strong W V, F.toMap.Over g ∧ ∀ ⦃A B⦄, R A B → F.c.ob A = B := by
  obtain ⟨F,hF,e⟩ := Envelope.Transports.extend h.logbook h.rk (fun _ _ _ => h.preserves)
  refine ⟨⟨F,?_⟩,hF,e⟩
  intro A ha
  change F.Uniform A
  obtain ⟨A',B,r,f,hf,i⟩ := h.logbook.covers ha
  refine F.uniform_of_iso ha hf i ?_
  intro n p t hp le
  rw [e r, funext hF.cut]
  exact h.P_fin r p t hp le

end Builder

theorem buildTheory [Envelope.Transports] : BuildTheory where
  build h := h.build_of_transport

end Strong
end OAI.NumberTheory.BSD.RADCOM.Coh
