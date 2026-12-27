module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Gilt.Sheet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Msg.Dispatch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Msg.Press

/-!
# A drop with readings even at the pin's own prime
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Gilt
open _root_.CategoryTheory CategoryTheory SharedCat P3.Raw Pin Fax

variable {C : Context} (m : Msg) (β c : ℝ) {W : WX C} [Subsingleton W.α]

structure Ore (i : W.I) (d : ℕ) extends m.Drop W i 0 β c d where
  loaded : m.Loaded (dur 0 β) c d
  trace (s : W.Probe) :
    ((m.source_solid W i (dur 0 β)).test s).Rel
      ((m.target_solid W i (dur 0 β) c).test s)
      val (Sat.ofNat (m.send s.sense (s.cuts W.dial [m.q W i (dur 0 β)]) i c d))

variable (C) in
lemma lode : ∀ᶠ d in clears, m.Loaded (dur 0 β) c d ∧
    ∀ (W : WX C) [Subsingleton W.α], Nonempty W.α →
      ∀ i : W.I, Nonempty (Ore m β c i d) := by
    obtain ⟨D,pos,h⟩ := m.deliver C
    have v : ∀ᶠ d in clears, price m.p D (dur 0 β) c ∣ d :=
      clears_iff.mpr ⟨_,price_pos m.p pos (dur 0 β) c, fun _ a => a⟩
    filter_upwards [m.load (dur 0 β) c,v] with d k dvd
    refine ⟨k, fun W _ _ i => ?_⟩
    obtain ⟨f,a,_⟩ := (h _ _ _ dvd).2 W i
    have e : Fax.Msg.Printed d f := by simpa using a 1 (by simpa)
    exact ⟨⟨⟨_, k.paid, a.away k.paid⟩, k, fun s => (e s).ofNat⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Gilt
