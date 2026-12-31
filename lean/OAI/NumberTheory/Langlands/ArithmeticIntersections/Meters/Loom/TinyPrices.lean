module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Conservatory.TinySky
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Loom.Clothes
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Conservatory.Roof.CloudRoof

/-!
# Canonical measurability on tailored inputs
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters


namespace Loom
open Arith Measurements Filter _root_.MeasureTheory
open scoped Ac PF.PrimeCentral _root_.Topology

variable {rawFog : UFrame ℕ} [RawFree rawFog]
variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]

open Conservatory Patchwork

variable [Full B.R] {D : Type}
variable {c : Conservatory B} {p : Nat.Primes} {L : LabelCat B.R.Bs (Shelf D)} [L.Law]
variable {A A' : Row L.cat}

omit [Full B.R] in
theorem obs_real {f : ∀ s, c.space p s → EReal} {g} (h : haze.ObsLim f g)
    (fin : ∀ i, g i ∈ Set.Ioo ⊥ ⊤) :
    (∀ᶠ s in haze.f, ∀ u, f s u ∈ Set.Ioo ⊥ ⊤) ∧
      haze.ObsLim (fun s u => (f s u).toReal) (fun i => (g i).toReal) := by
  have : ∀ s, Nonempty (c.space p s) := fun s => (c.means p s).nonempty
  refine ⟨haze.eventually_forall.mpr
    (fun t => (h t).eventually (isOpen_Ioo.mem_nhds (fin _))),fun t => ?_⟩
  have k := fin (haze.cls t)
  exact (EReal.tendsto_toReal k.2.ne k.1.ne').comp (h t)

variable [VerticalSystem] [TestAPI]
variable (hv : ∀ i : c.Sky p, ((c.harp i).film L).Lawful)
variable {x : c.Cloud p L A}

include hv



theorem Tailored.measurable {y : c.Cloud p L A'} (hx : Tailored x) (hy : Tailored y)
    (f : Mor A.obj A'.obj) {J} (hj : 0 < J) :
    Measurable[c.drizzle p] (x.val f y J) := by
  obtain ⟨_,_,_,hc⟩ := hx
  obtain ⟨_,_,_,hd⟩ := hy
  exact Tiny.mist_obs _ _ (Bolt.layout hc.used hd.used hv
    (Floats.fixed ∅) (Floats.fixed ∅) f hj) (.of_forall (hc.visible hd _ _ f J))

variable {y : c.Cloud p L A}

lemma Tailored.measurable_Q (hx : Tailored x) (hy : Tailored y) {J} (hj : 0 < J) :
    Measurable[c.drizzle p] (x.Q y J) := by
  have k : Continuous (expAt J) :=
    continuous_iff_continuousAt.mpr (fun _ => expAt.tendsto hj tendsto_const_nhds tendsto_id)
  exact (k.measurable.comp (hx.measurable hv hy (aid _) hj)).ennreal_toReal.div_const A.dim

variable [HaveSys] [Finite D]

theorem Tailored.cash (r : c.Roof p L) (hx : Tailored x) (hy : Tailored y) :
    Measurable[c.drizzle p] (fun i => dist (r.send x i) (r.send y i)) := by
  let f (n : ℕ) := (n+1 : ℝ)
  have ft : Tendsto f atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  let : MeasurableSpace (c.Sky p) := c.drizzle p
  refine measurable_of_tendsto_metrizable
    (f := fun n i => Real.sqrt (f n ^ 2 * (x.Q y (f n) i + y.Q x (f n) i - 2))) ?_
    (tendsto_pi_nhds.mpr fun i => ?_)

  · intro n
    have hp : 0 < f n := by unfold f; positivity
    exact (measurable_const.mul
      (((hx.measurable_Q hv hy hp).add (hy.measurable_Q hv hx hp)).sub_const 2)).sqrt
  · simpa only [Real.sqrt_sq dist_nonneg] using! ((r.limit x y i).comp ft).sqrt

end Loom
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
