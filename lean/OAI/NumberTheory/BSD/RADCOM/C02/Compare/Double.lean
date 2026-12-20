module
public import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Weather
import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Hit
import OAI.NumberTheory.RankCircuits.Aero.Wire
import OAI.NumberTheory.HeckeWeil.T.Width.Basic

/-!
# Stamp price and copying on three sites

We use the existing sharp estimates in RC/Aero. In Dawn, apartment
width converges to Gaussian width. This gives the exact isolated
price of three stamps, and if the center stamp is held, permits
buying the other two at that same price.
-/

noncomputable section

open OAI.NumberTheory.RankCircuits Filter Topology
open scoped Classical

namespace OAI.NumberTheory.BSD.RADCOM.CT
open Fan Rostrum Dusk

open scoped RealInnerProductSpace in
lemma widths_eq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : Finset E} (hs : s.Nonempty) :
    gwidth s = OAI.NumberTheory.HeckeWeil.T.width s := by
  rw [BorelSpace.measurable_eq (α := E)]
  simp only [OAI.NumberTheory.HeckeWeil.T.width, dite_eq_left hs, gwidth]
  congr 2
  ext g
  have := hs.to_subtype
  apply le_antisymm
  · exact ciSup_le fun x => by
      rw [real_inner_comm]
      exact Finset.le_sup' _ x.property
  · exact Finset.sup'_le _ _ fun x hx => by
      rw [real_inner_comm]
      exact Finite.le_ciSup (fun y : s => ⟪(y:E), g⟫) ⟨x,hx⟩

attribute [local instance high] Aero.Inner.decSite
lemma width_rate (D : Deck) (p : Nat.Primes) {s : Finset Base} (hs : s.Nonempty) :
    Tendsto (fun i => i.q.width (s.image D.a.site)) (dawn D.S p)
      (𝓝 (OAI.NumberTheory.HeckeWeil.T.width s)) := by
  rw [← widths_eq hs]
  refine tendsto_dawn _ _ (.of_forall fun n u hu => ?_)
  exact (self p).limit_width ⟨u,hu.toGood⟩ D.a hs

section Raw
open Aero

variable {S K : Type} [Field K] {v : AbsoluteValue K ℝ} {W : Finset S → ℝ}
variable (q : OAI.NumberTheory.ExtendedRiemannHypothesis.Price W v) (α : Type) [Finite α] [Nonempty α] (x y z : S)

lemma cost_triple :
    Aero.cost (Aero.stamp (sectorMarket q) x (@id α) + Aero.stamp _ y id + Aero.stamp _ z id) =
      ↑(W {x,y,z} * Real.log (Nat.card α)) := by
  simpa [Fin.sum_univ_succ, Fin.univ_succ, add_assoc, sector_width] using
    Aero.cost_stamps (P := sectorMarket q) (α := α) ![x,y,z]

lemma copy_triple [IsAlgClosed K] :
    Aero.stamp (sectorMarket q) y (@id α) + Aero.stamp _ z id ≤
      Aero.stamp (sectorMarket q) x (@id α) + coin (W {x,y,z} * Real.log (Nat.card α)) := by
  let f a := Aero.stamp (sectorMarket q) a (@id α)
  have nn (a) (_ : a ∈ ({x,y,z} : Finset S)) : 0 ≤ f a := (stock_stamp ..).pos
  have hy : f y ≤ ∑ i ∈ ({x,y,z} : Finset S), f i := Finset.single_le_sum nn (by simp)
  have hz : f z ≤ ∑ i ∈ ({x,y,z} : Finset S), f i := Finset.single_le_sum nn (by simp)
  apply (add_le_add hy hz).trans
  apply ((stock_sum fun _ _ => stock_stamp ..).clone).trans
  apply (stamps_copy q (Finset.singleton_nonempty x) (by simp) (@id α)).trans
  rw [Finset.sum_singleton, Set.range_id, Nat.card_congr (Equiv.Set.univ α)]
  exact add_le_add le_rfl (coin_mono (mul_le_mul_of_nonneg_right
    (sub_le_self _ (q.width_nonneg _ (by simp))) (Real.log_nonneg (by exact_mod_cast Nat.card_pos))))

end Raw

variable (D : Deck) (p : Nat.Primes) (α : Type)

lemma width_triple (x y z : Base) :
    Tendsto (fun i => i.q.width {D.a.site x, D.a.site y, D.a.site z} *
      Real.log (Nat.card α)) (dawn D.S p) (𝓝 (OAI.NumberTheory.HeckeWeil.T.width {x,y,z} * Real.log (Nat.card α))) := by
  apply Tendsto.mul_const
  simpa only [Finset.image_insert, Finset.image_singleton] using
    width_rate D p (s := {x,y,z}) (by simp)

lemma bias_eq (d e : Base) :
    Play.bias α d e = OAI.NumberTheory.HeckeWeil.T.width {0,d,e} * Real.log (Nat.card α) := rfl

lemma resize (o d e : Base) {s k : ℝ} (hs : 0 < s) (hk : 0 < k) :
    OAI.NumberTheory.HeckeWeil.T.width {s • o, s • (o + k • d), s • (o + k • e)} * Real.log (Nat.card α) =
      s*k * Play.bias α d e := by
  rw [bias_eq, ← mul_assoc, mul_assoc s k]
  rw [← abs_of_pos hk, ← abs_of_pos hs]
  rw [← OAI.NumberTheory.HeckeWeil.T.Width.smul, ← OAI.NumberTheory.HeckeWeil.T.Width.isometry (isometry_add_left o)
    (Finset.image _ _), ← OAI.NumberTheory.HeckeWeil.T.Width.smul]
  simp only [abs_of_pos hs, abs_of_pos hk, Finset.image_insert, Finset.image_singleton, smul_zero, add_zero]

variable [Finite α] [Nonempty α]

lemma dcost_triple (g : Day D.S p) (x y z : Base) :
    tab g (badge D p x (@id α) + badge D p y id + badge D p z id) =
      ↑(OAI.NumberTheory.HeckeWeil.T.width {x,y,z} * Real.log (Nat.card α)) := by
  simp only [← stash_stamp, ← map_add, tab_stash, stamp, ← pack_add]
  apply tendsto_nhds_unique (cost_spec ..)
  apply (EReal.tendsto_coe.mpr ((width_triple D p α x y z).mono_left g.dawn)).congr
  intro i
  exact (cost_triple i.price α _ _ _).symm

lemma dcopy_triple (x y z : Base) :
    badge D p y (@id α) + badge D p z id ≤
      badge D p x (@id α) + cash (OAI.NumberTheory.HeckeWeil.T.width {x,y,z} * Real.log (Nat.card α)) := by
  simp only [← stash_stamp, ← stash_cash, ← map_add, stash_le, stamp, ← pack_add]
  apply pack_le_coin (width_triple D p α x y z)
  exact .of_forall fun i => copy_triple i.price α _ _ _

public theorem doubleAPI : DoubleAPI where
  price g α _ _ o d e s k hs hk := by
    rw [double, add_comm, ← add_assoc, ← add_assoc, tab_cash, dcost_triple,
      resize _ _ _ _ hs hk, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero]
  copy D p α _ _ o d e k hk := by
    nth_rw 2 [← one_smul ℝ o]
    rw [double, cash_move, neg_neg, ← resize α o d e zero_lt_one hk]
    exact dcopy_triple ..

end OAI.NumberTheory.BSD.RADCOM.CT
