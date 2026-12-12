module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Parameters
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.HolomorphicLaw
import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.PermutationIdentities

/-!
Phase disk stamps.
Adapted from Panel stamps etc. in PeriodBounds.GateCosts.PanelTransport.

This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.Activity
open OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel Circuit CAT ComplexGL Shear
open GateCosts GateCosts.Panel

variable {F : ThermalInput} [F.Policy]
  {A B : Type} [Nonempty A] [Nonempty B]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- Disk through all stamped points. -/
def DiskWitness (a : Panel F 0 0 A) (w : ℂ → A → ℂ) :=
  ∃ p : C(Circle,F.room a.cart.reel),
    Transit a.cart a.cart (fun _ => ride F 0 (note F (w 0))) a.x (wCenter p) ∧
    ∀ z : Circle, Transit a.cart a.cart (fun _ => ride F 0 (note F (w z))) a.x (p z)

variable {a : Panel F 0 0 A} {b : Panel F 0 0 B} {w : ℂ → A → ℂ}

lemma DiskWitness.pass (d : DiskWitness a w) {e : A ≃ B} (link : a.Link b e)
    {v : ℂ → B → ℂ} (wv : ∀ z x, w z x = v z (e x)) :
    DiskWitness b v := by
  obtain ⟨p,h,k⟩ := d
  obtain ⟨g,ha,-⟩ := show a.Link b e from link
  let f : F.room a.cart.reel → F.room b.cart.reel := Reel.perform a.cart.birth b.cart.birth g
  have wet : WMap f := Reel.wMap_perform ..
  have carry {z x} (t : Transit a.cart a.cart (fun _ => ride F 0 (note F (w z))) a.x x) :
      Transit b.cart b.cart (fun _ => ride F 0 (note F (v z))) b.x (f x) := by
    have e' : wire e (note F (w z)) = note F (v z) := by
      simp [note,wire_wave,wv,Function.comp_def]
    refine ((Transit.symm link).trans (t.trans ⟨g,ha,rfl⟩)).same ?_
    intro
    rw [← e',ride_wire]
    rw [show invG (F.mapG 0 e) = F.mapG 0 e.symm by focus_hatch; hatch!; intros; rfl]
  let q : C(Circle,F.room b.cart.reel) := ⟨_,wet.continuous.comp p.continuous⟩
  exact ⟨q,(wet.map p q (fun _ => rfl)) ▸ carry h,fun z => carry (k z)⟩

lemma DiskWitness.left (d : DiskWitness a w) (b : Panel F 0 0 B) :
    DiskWitness (a.pair b) (fun z x => w z x.1) := by
  obtain ⟨p,h,k⟩ := d
  have carry {z x} (t : Transit a.cart a.cart (fun _ => ride F 0 (note F (w z))) a.x x) :
      Transit (a.pair b).cart (a.pair b).cart
        (fun _ => ride F 0 (note F (fun v => w z v.1))) (a.pair b).x (x ⊠ b.x) := by
    have e : note F (fun v : A×B => w z v.1) = (note F (w z)).kronecker 1 := by
      rw [← wave_zero]
      simp only [note,wave_kron,Pi.zero_apply,add_zero]
    have τ : Transit (a.cart.pair b.cart) (a.pair b).cart (fun _ => F.zipG 0 A B)
        (x ⊠ b.x) (x ⊠ b.x) := Transit.turn (a.cart.pair b.cart) ..
    refine ((a.zip b).symm.trans ((t.pair (.refl ..)).trans τ)).same ?_
    intro
    rw [e,ride_kron,ride_one]
  let q : C(Circle,F.room (a.cart.reel ◇ b.cart.reel)) :=
    ⟨_,continuous_pack.comp (p.continuous.prodMk (continuous_const (y := b.x)))⟩
  have t : WMap₂ (fun (x : F.room a.cart.reel) (y : F.room b.cart.reel) => x ⊠ y) :=
    PreservesInterpolation.wMap_pack (self := Reel.instPreservesInterpolationRep (X := F.sea.Lake))
  have m := t.map p (ContinuousMap.const _ b.x) q (fun _ => rfl)
  rw [wCenter_const] at m
  refine ⟨q,?_,fun z => carry (k z)⟩
  erw [← m]
  exact carry h

lemma difference {x y : F.room a.cart.reel} {v w : A → ℂ}
    (p : Transit a.cart a.cart (fun _ => ride F 0 (note F v)) a.x x)
    (q : Transit a.cart a.cart (fun _ => ride F 0 (note F w)) a.x y) :
    a.Stamp (fun i => v i - w i) (dist x y) := by
  obtain ⟨z,g⟩ := q.symm.relaunch x
  refine ⟨z,(p.trans g).same ?_,?_⟩
  · have e : note F (fun i => v i - w i) = (note F w)⁻¹ * note F v := by
      simp only [note,← wave_neg,← wave_add]
      congr 1
      funext i
      simp only [Pi.add_apply,Pi.neg_apply]
      ring
    intro
    rw [e,ride_mul,ride_inv]
  · rw [g.dist q.symm,div_self (Reel.shrink_pos _).ne',one_mul]

end OAI.AlgebraicGeometry.ZilberPink.Grid.Activity
