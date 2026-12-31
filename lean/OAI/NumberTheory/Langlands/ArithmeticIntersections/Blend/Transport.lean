module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend.Tape
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.ETransportAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend.GearCases
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend.Double
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend.WarpBasic

/-!
# Transporting emitter tapes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend
open Arith

class WindowAPI : Prop where
  mono {R : Arith} (v : R.Place) (A B : R.Bundle) (f : Mor A.obj B.obj)
      {a b c d : ℝ} : v.Sharp f → a ≤ b → b ≤ c → c ≤ d →
    v.kerDeg b c f ≤ v.kerDeg a d f

variable {ι : Type} {R : ι → Arith} {P : ∀ i, PrimePlaces (R i)} {L : ℝ}
  {t : ∀ i, ETape (P i) L}

lemma upper_price {S : Arith} {Q : PrimePlaces S} {s : ETape Q L}
    (h : s.Laws) {c d} (hc : s.Cheap c) (hcd : c ≤ d) : s.Cheap d := by
  intro B w
  have hlog : 0 ≤ Real.log (2 / B.band.len) :=
    Real.log_nonneg ((one_le_div B.band.len_pos).mpr
      ((B.band.len_le.trans h.short).trans (by norm_num)))
  exact (hc B w).trans (mul_le_mul_of_nonneg_left
    (by gcongr; exact B.pos.le) (mul_pos h.mult_pos B.moment_pos).le)

lemma finite_price [Finite ι] (ht : ∀ i, (t i).Laws) : ∃ c, ∀ i, (t i).Cheap c := by
  choose f hf using fun i => (ht i).price
  obtain ⟨d,hd⟩ := (Set.finite_range f).bddAbove
  exact ⟨d, fun i => upper_price (ht i) (hf i) (hd (Set.mem_range_self i))⟩

variable [WindowAPI]

lemma finite_sharp [Finite ι] [Nonempty ι] (ht : ∀ i, (t i).Laws) : SharpUniform t := by
  intro p B u w hw ε hε
  have hs := fun i => (ht i).sharp p B hw
  choose b c hbc hi using fun i => (hs i).approx ε hε
  obtain ⟨a,ha⟩ := (Set.finite_range b).bddBelow
  obtain ⟨d,hd⟩ := (Set.finite_range c).bddAbove
  have hlo (i) : a ≤ b i := ha (Set.mem_range_self i)
  have hhi (i) : c i ≤ d := hd (Set.mem_range_self i)
  obtain ⟨j⟩ := ‹Nonempty ι›
  refine ⟨a,d,(hlo j).trans ((hbc j).trans (hhi j)), fun i => (hi i).trans_le ?_⟩
  gcongr
  exact WindowAPI.mono _ ((t i).S B w) ((t i).S B u)
    _ (hs i) (hlo i) (hbc i) (hhi i)

lemma double_laws {S : Arith} {Q : PrimePlaces S} (t : Bool → ETape Q L)
    (ht : ∀ i, (t i).Laws) : ((t false).bip (t true)).Laws :=
  (Double.route t).laws_of_sat (Double.exact_warp Q).laws ht (Double.sat Q)
    (add_pos (ht false).mult_pos (ht true).mult_pos) (finite_sharp ht) (finite_price ht)

theorem transportAPI : ETape.TransportAPI where
  map ht hm h := (Gear.map_rigid h hm).laws (Gear.mapRoute h _) one_pos ht
  amplify ht hn hp := (Gear.amp_rigid _ _ hn hp).laws (Gear.ampRoute _ _) hp ht
  bip {_ _ _ _ t s} ht hs := double_laws (fun i => cond i s t) (Bool.rec ht hs)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend
