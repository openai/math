module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabaret.GProgram
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Lodge
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabaret.RActivation
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall.Lane.ClearLane

/-!
# Concert on G parquet lanes via yearly climate
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabaret

open ArithmeticIntersections

open _root_.Filter _root_.Topology LatticeModifications Supply PIT Anchor Stereo
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {g : Config F}
    [Arith.HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
    [VelocityKit.{0}] [Serre.Available.{0}]
    {S : Finset Nat.Primes} {s : Stage g.d.N}
    {W : Pallas g} {D : Daylight g.setup} {I : Type}
    {U : UFrame I} {x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I} {b : Pins}

namespace CardG

variable {a a' : CardG W S s I}

omit [Serre.Available] in
lemma sings (p : W.Stroll) (hS : g.S₀ ⊆ S)
    (h : a.Lane U x) (h' : a'.Lane U x) (b : Pins) :
    Sings W.good (a.plan b) (a'.plan b) U x.shape := by
  obtain ⟨L,w⟩ := p.lodge S hS s U x h.variegated
  exact ⟨_,_,_,_,_,_, w _ _ _ _ h, w _ _ _ _ h',
    p.shares S hS s U _ a.hd a.hs _ a'.hd a'.hs,
    p.shares S hS s U _ a'.hd a'.hs _ a.hd a.hs⟩

lemma aims (desk : ClimateDesk W.good) (h : a.Lane U x)
    (hx : b.x ∈ x.shape) (hv : Velocity (a.plan b) U) :
    (a.plan b).Aims U := by
  refine ⟨?_, hv _ (.inl rfl), hv _ (.inr rfl), _, desk.spin _, fun H => ?_⟩
  · rfl
  exact eventually_all.mpr fun i => h.climate.venue _ (Finset.mem_image_of_mem _ hx) i H

end CardG

theorem governsG (p : W.Stroll) (k : Club D W.good) (desk : ClimateDesk W.good) :
    GovernsG D W := by
  intro S s I U w shop b x E C wide a a' μ μ' hS sub hx hy h l r
  have c : Concert W.good (a.plan b) (a'.plan b) E C.f x.shape := by
    refine ⟨sub,hx,hy,
      CardG.aims desk l.lane hx l.velocity,
      CardG.aims desk r.lane hx r.velocity,
      CardG.sings p hS l.lane r.lane b,?_⟩
    filter_upwards [l.lane.epoch E, r.lane.epoch E] with i i₁ i₂
    exact CardG.sings p hS i₁ i₂ b
  obtain ⟨a₁,a₂,-⟩ := c.couple k h l.pay r.pay
  have := h.ci
  apply joint a₁ a₂
  intro t w Ω
  obtain ⟨z,tz,lz,rz⟩ := c.share k (stipend_pos h t w) (l.pay t w) (r.pay t w) Ω
  exact ⟨z,tz.mono (fun _ zi => Slot.Tatted.swatch zi),lz,rz⟩


end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabaret
