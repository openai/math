module

import OAI.NumberTheory.Langlands.AFBasic

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodBridge.GoodSub
public import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionRanked
import OAI.NumberTheory.Langlands.MorMetric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Deg

/-!
# Passing arrows on raw torsion sequences by shielding

If each raw object has an epic projection to a good object with
vanishing loss of degree, every arrow passes as well — project its
graph and use that this is a graph in the limit by length.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith} {p : Passage U R S}

structure Shield (m : GoodModel p) (A : ∀ i, (R i).C) (X : S.C) where
  wall : ∀ i, (R i).C
  road : GoodBridge m wall X
  tor : road.Tor
  pad : ∀ i, Mor (A i) (wall i)
  raw : ∀ᶠ i in U.f, IsTorsion (A i)
  onto : ∀ᶠ i in U.f, (pad i).Epic
  tendsto : Tendsto (fun i => (R i).deg (A i)) U.f (𝓝 (S.deg X))

namespace Shield

variable {m : GoodModel p} {A B C D : ∀ i, (R i).C} {X Y Z W : S.C}
variable (a : Shield m A X) (b : Shield m B Y) (c : Shield m C Z) (d : Shield m D W)
variable (f : ∀ i, Mor (A i) (B i))

def ink (i) : Sb (bip (a.wall i) (b.wall i)) :=
  (bip.lift (a.pad i) (f i ≫ₐ b.pad i)).range

def mask : Sb (bip X Y) :=
  (a.road.bip b.road).sub (a.ink b f)

lemma fst : bip.fst.push (a.mask b f) = ⊤ := by
  rw [← a.road.mor_fst b.road,mask, ← (a.tor.bip b.tor).sub_push a.tor, ← a.tor.sub_top]
  apply a.tor.sub_congr
  filter_upwards [a.onto] with i hi
  rw [ink, ← Mor.range_seq,bip.lift_fst,hi.range]

lemma size : S.deg (a.mask b f).obj ≤ S.deg X := by
  apply le_of_tendsto_of_tendsto
    ((a.road.bip b.road).tendsto_deg_sub ((a.tor.bip b.tor).good (a.ink b f))) a.tendsto
  filter_upwards [a.raw] with i hi
  rw [ink, ← Mor.push_top,(R i).deg_push,(R i).deg_top]
  apply sub_le_self
  rw [← rk_sb, ← rk_sb_bot (X := A i)]
  exact rk_mono bot_le

lemma graph : (a.mask b f).IsGraph := by
  have := (a.tor.bip b.tor).torsion
  refine (Sb.isGraph_iff _).mpr ⟨a.fst b f, Eq.symm (eq_of_le_of_rk_ge bot_le ?_)⟩
  have e := S.deg_push bip.fst (a.mask b f)
  rw [a.fst,S.deg_top] at e
  rw [rk_sb_bot,rk_sb]
  linarith [a.size b f]

def map : Mor X Y := (a.graph b f).mor

lemma map_graph : (a.map b f).graph = a.mask b f :=
  (a.graph b f).graph_mor

lemma map_eq {z : ∀ i, Mor (a.wall i) (b.wall i)}
    (h : ∀ᶠ i in U.f, a.pad i ≫ₐ z i = f i ≫ₐ b.pad i) :
    a.map b f = a.road.mor b.road z := by
  apply Mor.graph_injective
  rw [map_graph,mask, ← a.tor.sub_graph b.tor]
  apply (a.tor.bip b.tor).sub_congr
  filter_upwards [h,a.onto] with i hi e
  have r : bip.lift (a.pad i) (f i ≫ₐ b.pad i) =
      a.pad i ≫ₐ bip.lift (aid _) (z i) := by
    rw [bip.seq_lift, Mor.seq_aid, hi]
  rw [ink,r,Mor.range_seq,e.range,Mor.push_top,bip.range_graph]

private lemma sub_le {a : GoodBridge m A X} (h : a.Tor)
    (u v : ∀ i, Sb (A i)) (hu : ∀ᶠ i in U.f, u i ≤ v i) :
    a.sub u ≤ a.sub v := by
  rw [← inf_eq_left, ← h.sub_inf]
  exact h.sub_congr (hu.mono fun _ => inf_eq_left.mpr)

lemma square (g : ∀ i, Mor (C i) (D i))
    (u : ∀ i, Mor (A i) (C i)) (v : ∀ i, Mor (B i) (D i))
    (z : ∀ i, Mor (a.wall i) (c.wall i)) (w : ∀ i, Mor (b.wall i) (d.wall i))
    (hz : ∀ᶠ i in U.f, a.pad i ≫ₐ z i = u i ≫ₐ c.pad i)
    (hw : ∀ᶠ i in U.f, b.pad i ≫ₐ w i = v i ≫ₐ d.pad i)
    (sq : ∀ᶠ i in U.f, u i ≫ₐ g i = f i ≫ₐ v i) :
    a.road.mor c.road z ≫ₐ c.map d g = a.map b f ≫ₐ b.road.mor d.road w := by
  suffices (bip.map (a.road.mor c.road z) (b.road.mor d.road w)).push (a.map b f).graph ≤
      (c.map d g).graph by
    apply Mor.ext
    intro x
    have h := @this _ ⟨bip.pair x ((a.map b f) x), by simp, rfl⟩
    simpa [bip.map_apply] using h
  rw [map_graph,map_graph,mask,mask, ← GoodBridge.mor_bip_map,
    ← (a.tor.bip b.tor).sub_push (c.tor.bip d.tor)]
  apply sub_le (c.tor.bip d.tor)
  filter_upwards [hz,hw,sq] with i hz hw sq
  have lm : bip.lift (a.pad i) (f i ≫ₐ b.pad i) ≫ₐ bip.map (z i) (w i) =
      bip.lift (a.pad i ≫ₐ z i) ((f i ≫ₐ b.pad i) ≫ₐ w i) :=
    Mor.ext fun x => by simp [bip.map_apply,bip.lift_apply]
  have h : bip.lift (a.pad i) (f i ≫ₐ b.pad i) ≫ₐ bip.map (z i) (w i) =
      u i ≫ₐ bip.lift (c.pad i) (g i ≫ₐ d.pad i) := by
    rw [lm,bip.seq_lift,hz,Mor.seq_assoc,hw, ← Mor.seq_assoc,
      ← sq,Mor.seq_assoc]
  rw [ink, ← Mor.range_seq,h,Mor.range_seq]
  exact (Mor.push_mono _ le_top).trans_eq (Mor.push_top _)

lemma map_aid : a.map a (fun _ => aid _) = aid _ := by
  rw [a.map_eq a _ (z := fun _ => aid _),GoodBridge.mor_aid]
  exact Eventually.of_forall fun i => by rw [Mor.seq_aid,Mor.aid_seq]

end Shield
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
