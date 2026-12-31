module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Desk
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Rose.Pivot
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fat

/-!
# From desk storage to root detector
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace

set_option backward.isDefEq.lazyProjDelta false
open LatticeModifications Supply PIT Emission Cuisine Tide Stereo Cache
open Podium Galley DG _root_.CategoryTheory Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
variable {a o : Room K r} {e : Link a o}
variable {M : Type} [GeneralizedBooleanAlgebra M]
variable [Db.Law]

variable {t : Twin} {p : JointTest a t}

open Classical in
def Desk.sensor (d : Desk (mark a t) p) : Sensor p where
  lens := d.lens
  spot v :=
    if h : day p v then (report (box p v)).across (d.read h).inv
    else ⟨0,0⟩

lemma Desk.spot (d : Desk (mark a t) p) {v} (h : day p v) :
    d.sensor.spot v = ((report (box p v)).across (d.read h).inv) := dite_eq_left h

set_option backward.isDefEq.respectTransparency.types false in
lemma Desk.Fast.good (c : Calm a t.face) {d : Desk (mark a t) p} (g : d.Fast) :
    d.sensor.Good where
  bounded := g.bounded
  clear v h := by
    rw [d.spot h]
    exact (Brine.clear_report (c.mini (g.buoy h))).across _
  arrow {v w} f hv hw := by
    rw [d.spot hv, d.spot hw]
    have l := c.mini (g.buoy hv)
    have r := c.mini (g.buoy hw)
    exact Brine.Spot.Seen.across (arrow_aboard l r _) _ _ _
      (by rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]; exact g.comm f hv hw)

variable {ρ : Jacquard a M} {Ω : M} {σ : Strait t}
    {v : JointWord a t} {k : Chest M v}

def Chest.keep (k : Chest M v) (ds : ∀ p : JointTest a t, Desk (mark a t) p) : Keeper M v where
  tgt := k.tgt
  cash := k.cash
  tap := k.tap
  sensor p := (ds p).sensor

lemma Desk.Reads.pays (c : Calm a t.face) {ds : ∀ p : JointTest a t, Desk (mark a t) p}
    (g : (ds p).Fast) (jack : Jackpot ρ Ω t.face (price p (header v)))
    (h : (ds p).Reads ρ Ω k) : (k.keep ds).Pays ρ Ω p where
  rich := by
    obtain ⟨hv,i,_⟩ := h
    exact (jack.rich (g.buoy hv)).iso i.symm
  pays {R B A s u b f} l w rose grades weights inv seen := by
    obtain ⟨hv,i⟩ := h
    have bu := (g.buoy hv).equal grades weights
    have match' : Match a.U l.hom := {
      grades := grades.symm
      rate := ⟨fun _ => 1, tendsto_const_nhds, by simp [weights]⟩
      half := by
        filter_upwards [inv.hom_inv] with j hj
        exact ⟨l.inv.val j, Or.inl hj⟩
    }
    have h' := rose.follow l.hom (c.mini bu) (jack.slide bu match')
    apply h'.pay (c.mini (g.buoy hv)) ((ds p).read hv) i
    erw [← (ds p).spot hv]
    exact seen

lemma Chest.Full.keeper (c : Calm a t.face)
    (jack : ∀ {ℓ}, σ.Wide ℓ → Jackpot ρ Ω t.face ℓ)
    (h : k.Full (mark a t) σ ρ Ω) :
    ∃ ds, (k.keep ds).Valid σ ρ Ω := by
  choose ds g j using h.desk
  exact ⟨ds, {
    good p := (g p).good c
    pays p hw := (j p hw).pays c (g p) (jack hw)
    taps := h.taps
  }⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
