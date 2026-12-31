module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Atelier.Tracks

/-!
# Retaining the signals

A criterion for Plays that does not even specify the displacement:
in a recipe descendant, hold the inputs and *one* output.

The reason is combinatorial. If a signal returning from the call
can be read at some axial site, that site's position has to be a
late shift (relative to the call's center). Trace dependence back
to red pad and blue pad separately, using that they have different
rear sites.

Here we use stripe within [1,2], as in §R.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Atelier

variable {lens : Unit} [Observer lens]

open Desk _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal Thin Filter
open scoped RealInnerProductSpace ENNReal Topology Classical
open Real (log exp)

set_option autoImplicit false

variable [VerticalSystem] {V : Venue} {L : Type} [Finite L] [Nonempty L]

open Tracks

namespace Shuttle

variable {a : Bundle V} {o : Pole} {B : Spools} (m : Shuttle a o B)
    (ρ : m.step.frame.C → ℕ)

def rear (u : Bool) : Dial ℕ :=
  Dial.wire ρ (m.step.offset (some u))

lemma offset (i) :
    m.step.offset i = -Dial.wire (m.step.slot i) (input a o B i).port.y := by
  rw [Step.offset,show Dial.wire m.step.extra (m.step.pos i) = 0 by rfl, zero_sub]

lemma read_rear (u σ) :
    m.rear ρ u σ = -(o.sign * (length u * σ (ρ (m.step.slot (some u) 0)))) := by
  rw [rear,m.offset]; rfl

lemma apart (h : m.step.frame.Realizes ρ) :
    ¬ Near (m.next ρ) (m.rear ρ false) (m.rear ρ true) := by
  intro near
  have e := near (σ := fun i => if i < m.next ρ then 1 else 0)
    (τ := fun _ => 0) (fun i k => ite_eq_right (not_lt.mpr k))
  have lo (u) : ρ (m.step.slot (some u) 0) < m.next ρ :=
    m.step.slot_lt_extra h _ _ _
  cases o <;> norm_num [read_rear,lo,length,Pole.sign] at e

lemma front : Near (m.next ρ) (Dial.wire ρ m.finish.port.y) 0 := by
  rw [m.finish_place,Near,sub_zero]
  exact fun _ _ h => congrArg (o.sign * ·) (h _ le_rfl)

lemma sides_not_axial (i : Side V (a.file.L × B.both)) :
    Dial.wire (ρ ∘ m.step.extra) (cast o i).x ≠ 0 := by
  intro e
  have k := DFunLike.congr_fun e (fun _ => 1)
  simp [cast,Rod.bare,Dial.tick] at k


lemma spots (u : Bool) {s t} (k : ∀ j, j ≠ some u → m.step.pr j s = m.step.pr j t)
    {y} (d : Detect m.step.file ρ s t y) :
    Near (m.next ρ) y 0 ∨ y = m.rear ρ u := by
  rcases follow _ _ _ k d with
    ⟨_,⟨r,l,_,rfl,_⟩,rfl⟩|⟨⟨r,l,x,rfl⟩,_⟩
  · change r ∈ (input a o B (some u)).port ::ₘ {Rod.post 0 (info id)} at l
    rcases Multiset.mem_cons.mp l with rfl|l
    · left
      apply Near.of_eq
      rw [m.offset]
      exact add_neg_cancel _
    · obtain rfl := Multiset.mem_singleton.mp l
      right
      exact zero_add _
  · rcases Multiset.mem_cons.mp l with rfl|l
    · left
      have h := m.front ρ
      rw [m.finish_place] at h
      exact h
    · obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp l
      exact (m.sides_not_axial ρ i x).elim

lemma crossroads (h : m.step.frame.Realizes ρ) {z y : Dial ℕ}
    (see : ∀ u, ∃ s t, (∀ j, j ≠ some u → m.step.pr j s = m.step.pr j t) ∧
      ∃ x, Detect m.step.file ρ s t x ∧ Near (m.next ρ) (x+z) y) :
    Near (m.next ρ) (Dial.wire ρ m.finish.port.y + z) y := by

  by_contra off
  have k u : Near (m.next ρ) (m.rear ρ u + z) y := by
    obtain ⟨s,t,eq,x,d,n⟩ := see u
    rcases m.spots ρ u eq d with p|rfl
    · exact (off (((near_add ..).mpr ((m.front ρ).trans p.symm)).trans n)).elim
    · exact n
  exact m.apart ρ h ((near_add ..).mp ((k false).trans (k true).symm))

end Shuttle


namespace Reel

variable {a : Bundle V} {A : Angle V} {c : Call a.file.L} {H : ℕ}
  {r : Reel a A c H} {R : ℝ} {G : File V} {f : G.L → r.Channel}

theorem retaining (size : r.Size R) (small : c.stripe.b ≤ 2)
    (h : Travel r.m.finish.file G f)
    {τ} (t : G.A.Realizes τ) {y} (read : Caught G τ y (r.floor.pull f))
    {b} (output : Caught G τ y (info (r.y b ∘ f))) (w) :
    r.Plays w (inspect G τ y) f := by
  obtain ⟨n,hτ⟩ := Finite.exists_le τ
  obtain ⟨ρ,k,d,_,low,z,pad,tr⟩ := h τ t (n+1) (fun i => (hτ i).trans_lt (Nat.lt_succ_self _))
  have late : Near (r.m.next ρ) (Dial.wire ρ r.m.finish.port.y + z) y := by
    apply r.m.crossroads ρ k
    intro u
    obtain ⟨s,v,diff,eq⟩ := size.touch small b u
    obtain ⟨p,q,rfl,rfl,a⟩ := tr s v
    obtain ⟨x,l,n⟩ := a y (output.detect diff)
    exact ⟨_,_,eq,x,l,n.mono (low _).le⟩
  refine ⟨read.home w,ρ,k,_,late,w.free ?_⟩
  intro σ
  simpa [Raster.vert,Raster.pull,inspect,Bundle.page,← Pad.vert_pull,Pad.vert_vert,
    ← add_assoc,sub_eq_add_neg] using Pad.vert_mono (pad σ) (-y σ)

end Reel

end Atelier

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
