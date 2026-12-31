module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Haze

/-!
# Ray coupons and ultralimits
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss
open EN Lab BT MeasureTheory

universe u v w
variable {K : LabelKit} {G : Geo K}
variable {I : Type v} {U : Ultrafilter I} {J : Type w} {V : Ultrafilter J}
variable {R : Room.{u} G} {A : Lab K} 


open _root_.Filter Topology

variable {q : I → ℝ → State G A}

/-- Compatible unit rays have a limit unit ray. -/
lemma Sail.puff (U : Ultrafilter I) (h : ∀ i, Sail (q i)) :
    Sail (fun t => Gauss.puff U (fun i => q i t)) where
  zero := by simp only [(h _).zero]; exact puff_zero
  speed := by
    have light {t} (ht : 0 ≤ t) : Light U (fun i => q i t) :=
      ⟨_, Eventually.of_forall fun i => ((h i).zero ▸ (h i).speed ht le_rfl).le⟩
    intro s t hs ht
    exact tendsto_nhds_unique ((light hs).dist (light ht))
      (tendsto_const_nhds.congr (fun i => ((h i).speed hs ht).symm))

attribute [local instance] Room.flat

/-- Coupon limit agrees with the threshold of the limit ray.
Each (c_i) need only have the right count and contain all finite-time peeps. -/
lemma Sail.rep [AptAPI.{max v u}] (hq : ∀ i, Sail (q i))
    (k : ℝ) {h : ℝ} (hh : 0 ≤ h) (c : I → R.base A)
    (bound : ∀ i, c i ∈ Set.Icc 0 (shift 0 h))
    (count : ∀ i, rk (c i) = rk (0 : R.base A) + h*chance k)
    (see : ∀ i t, 0 < t → peep 0 (fun t => R.draw (q i t)) k h 0 t ≤ c i) :
    R.rep c (R.flag (fun t => Gauss.puff U (fun i => q i t)) k h) := by
  let L := Mist.mist U (R.base A)
  have p := ((Sail.puff U hq).spear R)
  have le : (0 : R.base A) ≤ shift 0 h := le_shift _ hh
  obtain ⟨x,hx⟩ := (L.rep_iff c).mpr
    ⟨_, Eventually.of_forall fun i => BTMetric.dist_le_of_mem_Icc (bound i) ⟨le_rfl,le⟩⟩
  have hz := Limit.Strong.zero L
  have hz' := hz.shift h
  suffices e : R.flag (fun t => Gauss.puff U (fun i => q i t)) k h = x by
    rw [e]
    exact hz.between hz' hx (Eventually.of_forall fun i => by
      rw [inf_eq_left.mpr le, sup_eq_right.mpr le]
      exact bound i)
  apply eq_of_le_of_rk_ge
  · apply (p.isLUB_snip k h).2
    rintro _ ⟨t,ht,rfl⟩
    have light : Light U (fun i => q i t) := by
      refine ⟨|t-0|, Eventually.of_forall fun i => ?_⟩
      rw [← (hq i).zero, (hq i).speed ht.le le_rfl]
    have peek := ((((R.coat A).strong light).shift (0-k*t)).inf hz').sup hz
    rw [← gap_nonpos]
    exact le_of_tendsto (peek.rep.tendsto_gap hx)
      (Eventually.of_forall fun i => gap_nonpos.mpr (see i t ht))
  · unfold Room.flag
    rw [p.rk_snip (bell_no_atom k) hh]
    exact le_of_tendsto_of_tendsto (L.tendsto_rk hx)
      ((L.tendsto_rk hz.rep).add tendsto_const_nhds)
      (Eventually.of_forall fun i => (count i).le)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss
