module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Furnace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Array
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.KHullTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI

/-!
# Optical gate tests

ADS `dann`, F.D9–11. Extracting a slot commutes with multiplying
by the clock-independent factor in a fiber of optical arguments.
This lets us test gate properties through hull and closure.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Raw Place
open scoped ArrayFast

variable [Zoom] [Request] [Design] [Forecast] [Size] [Socket] {m : Menu}
variable {Ω : Avg.Port} {A : Ether} {P : Space (Site (Fin (G.dim m)))}

local notation "Panel" m:arg => View (Fin (G.dim m))

/-- Seat test at extra optical parameter q. -/
def glassSeat (F : Panel m → KC) (q : K4) (d : PixelSite) (l : Label m) :=
  seat (fun z => F (z.1, z.2.1, z.2.2, q)) d l

section
variable (q : K4) (d : PixelSite)

private def panelWindow (k : Label m) : Panel m :=
  (d.1, enc k.1 k.2 d.2.1, d.2.2, q)

private theorem panelLifts : Lifts (panelWindow (m := m) q d) :=
  .pair (.const _) (.pair (liftsOn_enc (.fst .id) (.snd .id) (.const _)) (.const _))

private theorem normal_test [HullTheory] [IntegrationTheory] (l : Label m) (c : KC) :
    Hull.IsNormal (fun F (_ : Unit) (_ : K) => c * glassSeat (F ()) q d l) := by
  have h := Hull.normal_kernel unitZ (fun (_ : Unit) => ())
    (k := fun _ (_ : K) k => waveZ (-l) k * c)
    (u := fun _ _ => panelWindow q d)
    (fun _ => (((LiftsOn.const _).pairZ (.snd .id)).wave).mul (.const _))
    (fun _ => (panelLifts q d).comp (.snd .id) (fun _ _ => trivial))
  apply h.congr
  intro F _
  funext _ _
  simp only [mul_assoc]
  exact (fourierCoeffZ_apply _ _).symm.trans
    (fourierCoeffZ_smul c (fun t => F () (panelWindow q d t)) l)

end

variable [HullTheory] [IntegrationTheory]
variable {d d' : PixelSite} {q : K4} {l : Label m} {c : KC}

private theorem hull_test
    {F : Unit → Panel m → KC} (hf : Hull (color View.site View.angle A P).unit F)
    (he : ∀ a, A a → a d.1 (d.2.2, q) = a d'.1 (d'.2.2, q))
    (hp : ∀ g, P g → seat g d l = c * seat g d' l) :
    glassSeat (F ()) q d l = c * glassSeat (F ()) q d' l := by
  have n := (normal_test q d l 1).sub (normal_test q d' l c)
  simp only [one_mul] at n
  apply sub_eq_zero.mp
  refine congrFun (congrFun (hf.mapElim (Q := fun f => f = 0)
    Hull.stable_eq_zero n ?_) ()) 0
  intro k hk _
  obtain ⟨a, g, ha, hg, hk⟩ := hk
  have r (x) : glassSeat (k ()) q x l = a x.1 (x.2.2, q) * seat g x l := by
    rw [hk]
    exact fourierCoeffZ_smul (a x.1 (x.2.2, q)) (fun t => g (panelWindow q x t).site) l
  funext _ _
  simp only [Pi.sub_apply, Pi.zero_apply, r]
  rw [he a ha, hp g hg, mul_left_comm, sub_self]

variable [FourierTheory] {F : Panel m → KC}

/-- Optical gate comparison. -/
theorem tint_test (h : Tint Ω A P F) (hc : Price 0 c)
    (hd : (d.2.2, q) ∈ Ω) (hd' : (d'.2.2, q) ∈ Ω)
    (he : ∀ a, A a → a d.1 (d.2.2, q) = a d'.1 (d'.2.2, q))
    (hp : ∀ g, P g → seat g d l = c * seat g d' l) :
    glassSeat F q d l = c * glassSeat F q d' l := by
  apply eq_of_price
  intro p
  obtain ⟨f, hf, ha⟩ := Lucid.Shade.approx h p
  have err (x) (hx : (x.2.2, q) ∈ Ω) :
      Price p (glassSeat F q x l - glassSeat (f ()) q x l) := by
    have lift : Lifts (F ∘ panelWindow q x) := by
      apply LiftsOn.limit
      intro r
      obtain ⟨g, hg, k⟩ := Lucid.Shade.approx h r
      exact ⟨_, (hg.lifts ()).comp (panelLifts q x) (fun _ _ => trivial),
        fun t _ => (k () (x := panelWindow q x t) hx).sub_symm⟩
    rw [show glassSeat F q x l = fourierCoeffZ (F ∘ panelWindow q x) l from rfl,
        show glassSeat (f ()) q x l = fourierCoeffZ (f () ∘ panelWindow q x) l from rfl,
        ← fourierCoeffZ_sub]
    exact price_fourierCoeffZ ((lift.sub ((hf.lifts ()).comp
      (panelLifts q x) (fun _ _ => trivial))).mono (Set.subset_univ _))
        (fun t _ => ha () (x := panelWindow q x t) hx) _
  apply (err d hd).sub_trans
  rw [hull_test hf he hp, ← mul_sub]
  simpa only [zero_add] using hc.mul (err d' hd').sub_symm

theorem tint_zero (h : Tint Ω A P F) (hx : (d.2.2, q) ∈ Ω)
    (hp : ∀ f, P f → seat f d l = 0) :
    seat (fun z => F (z.1,z.2.1,z.2.2,q)) d l = 0 :=
  (tint_test h .zero hx hx (fun _ _ => rfl)
    (fun f hf => (hp f hf).trans (zero_mul _).symm)).trans (zero_mul _)

/-- Sky symmetry follows from symmetry of the zero-label slot in the
underlying scalar space, when the ether also has the symmetry. -/
theorem tint_congr {a a' : Air} {θ : K} {z : K4 × K4} {J : Air → OH}
    (h : Tint Ω A P (fun v => J v.1 v.2.2))
    (he : ∀ c, A c → c a z = c a' z)
    (hp : ∀ f, P f → seat f (a, θ, z.1) 0 = seat f (a', θ, z.1) 0)
    (hz : z ∈ Ω) :
    J a z = J a' z := by
  have k := tint_test (d := (a, θ, z.1)) (d' := (a', θ, z.1)) (q := z.2) (l := 0)
    h .one hz hz he (fun f hf => (hp f hf).trans (one_mul _).symm)
  simpa only [glassSeat, seat, fourierCoeffZ_const _ .zero, ite_true, one_mul] using k

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine
