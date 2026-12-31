module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Chevrons

/-!
# Obtaining ample room by spraying

Horizontal comparison core, TP.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal

open Studio DC Function


open Fabric Scale Filter
open scoped Studio.RowGrowth

variable {I : Batch}
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {p : Panel K} {e : HS I K}
  {R : Type} [Ring R] {F : Fabric R (HD I K)}
  {x y : ℕ} {S : Finset (Place ℚ)}

variable [PaletteAPI K] {aux : Place ℚ → Place ℚ}

/-- Panel applicability to X and both necessary fog films. -/
structure Backs (p : Panel K) (b : Dust F) : Prop where
  base : p.Use b.X
  fade {d} (hd : Den d) : p.Use (b.fog d.intReal)
  deep {d} (hd : Den d) : p.Use (b.fog (d.intReal * topCut))

theorem Backs.room {b : Dust F} (ok : Backs p b)
    (he : e.Familiar p.P) (xy : x ≠ y)
    (aside : ∀ v ∈ S, v ≠ aux v)
    {r s : HB I} (nr : 0 ≤ r) (ns : 0 ≤ s) :
    ∀ᶠ H in atTop, ∀ᶠ A in atTop, ∀ᶠ B in atTop,
      Room b {seam x y e} S aux x y A B (bank S x y H) (badge S x r) (-badge S x s) := by
  have hn := he
  obtain ⟨c,r',h,ht,_⟩ := hn
  filter_upwards [eventually_ge_atTop 0] with H nh
  obtain ⟨L,pico⟩ := (eventually_pico (h+c.back*H)).exists
  let M := H+r+s
  have nm := add_nonneg (add_nonneg nh nr) ns
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (L+M)] with A ha large
  filter_upwards [eventually_ge_atTop 1,
    eventually_pico (2*c.front*h + (-c).back*A)] with B hb bigger

  have na := zero_le_one.trans ha
  have sw {G : Fabric R (HD I K)} (U : p.Use G) (v : Place ℚ) :
      G.Guard (insert (pun x v A) {seam x y e}) (pun y v B) := by
    have := ht.dab.turn.spray {v} (Ne.symm xy) na bigger U
    rw [seam_turn, Set.pair_comm] at this
    simpa only [HP.stamp,Finset.sum_singleton] using this
  have tot : bank S x y H + badge S x r - (-badge S x s) =
      badge S y H + (badge S x M : HD I K) := by
    dsimp only [M,bank]
    rw [badge_add,badge_add]
    abel
  constructor
  · exact fun v _ => sw ok.base v
  · intro d hd
    rw [tot]
    exact monic_add (monic_badge (ok.fade hd) xy he y nh)
      (monic_badge (ok.fade hd) xy he x nm)
  · intro d hd
    rw [tot]
    apply guarded_fee nm large nh
    rw [Set.pair_comm]
    exact ht.dab.spray S xy nh pico (ok.fade hd)
  · intro d hd v _ w _ ne
    exact (waive_pun (ok.fade hd) na na ne).cut
      (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  · intro d hd v hv u l
    exact l.waive (ok.fade hd) (aside v hv) ha hb (sw (ok.fade hd) v) _

end OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal
