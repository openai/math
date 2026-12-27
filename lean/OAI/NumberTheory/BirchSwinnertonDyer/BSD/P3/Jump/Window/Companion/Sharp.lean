module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Window.Companion.Lift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Dial.Branch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Fixed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Actor.Bounce
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Actor.Fast

/-! # Sharp jump at high coefficients

* On a small time event we are loud for an appropriate dial and margin,
  hence have a strict forward step on the untilt quotient.
* Close it up to get the sharp rule there; see `Seed.sharp`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Set _root_.CategoryTheory CategoryTheory

namespace BSD.P3.Jump
open SharedCat Common.Hodge Marker


open FM
attribute [-simp] End.one_def End.mul_def

variable {p : Nat.Primes}

open Topology CategoryTheory.Limits
open scoped RankMetric

namespace Window.Companion
variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
    {W : Window p C} {n : ℕ} (c : W.Companion n)

open Phase


def actor : Actor p W.room :=
  ⟨c.time, c.scalar, c.range, c.countable, fun _ _ => (c.central ..).symm⟩

lemma vanishes : c.actor.Vanishes W.D := c.vanish

open AInf (θ teich)

lemma loud {D : Dial p} {j : ℤ} {k : ℕ} {B}
    (h : D.Covers (j-k) B) :
    D.Loud c k (c.actor.twist j) (c.time B) (reach (c.air.time B)) := by
  have hr : ∀ ⦃f⦄, f ∈ reach (c.time B) → ap c.drop f ∈ reach (c.air.time B) := by
    rw [← c.rho_time]; exact fun _ => (c.rho_links _).reach_mem
  refine ⟨c.time.idempotent B,c.time_neutral B,fun _ => c.scalar_neutral _,h.tuned c.air,fun hx => hr hx,?_⟩
  intro b f hf
  change ap _ (c.scalar ((AInf.phi^j) (teich _)) ❯ f) = _
  rw [c.rho_links,AInf.phi_zpow_teich,c.rho_teich]
  have e : (TiltInt.phi^j) (shoot p k b) = phi (j-k) b := by
    rw [sub_eq_add_neg,phi_add]
    simp only [phi,zpow_neg,zpow_natCast]
    rfl
  rw [e]
  exact c.air.tune_act h b (hr hf)


lemma step_near {j x lo hi w}
    (hl : lo < wave p j x) (hu : wave p j x < hi) (hw : w < wave p j x) :
    ∃ U ∈ 𝓝 x, ∀ B, MeasurableSet B → B ⊆ U →
      ∀ a, W.Step (c.actor.space B) (c.actor.ash j) (θ a) (c.actor.twist j a) lo hi w := by
  obtain ⟨k,D,ne,h₁,h₂,d,margin⟩ :=
    Dial.margin_exists p seedOri n W.D (wave_pos p j x) hl hu hw
  have e : wave p j x / p^k = wave p (j-k) x := by
    rw [wave,wave,zpow_sub₀ (prime_pos p).ne',zpow_natCast]
    ring!
  rw [e] at h₁ h₂
  obtain ⟨U,hU,h⟩ := Dial.covers_nhds ne h₁ h₂
  exact ⟨U,hU,fun B hb hs => (c.loud (h.subset hb hs)).step margin⟩

lemma seed (u) : c.actor.Seed (W.fixed u) where
  time B := ((c.time_neutral B).desk u).constant
  scalar a := ((c.scalar_neutral a).desk u).constant
  size := W.fixed_sized _
  near {_ _} hi hj {_ _ _} hw hs hl hr := by
    obtain ⟨U,hU,h⟩ := c.step_near (sub_lt_iff_lt_add'.mpr hl)
      (lt_sub_iff_add_lt'.mpr hr) hs
    exact ⟨U,hU,fun B hb hsub a => h B hb hsub a u hi.le hj.le hw (by linarith) (by linarith)⟩

lemma sharp (u) : c.actor.Sharp (W.fixed u) :=
  (c.seed u).sharp (c.seed u.flip)

end Window.Companion
end BSD.P3.Jump

end OAI.NumberTheory.BirchSwinnertonDyer
