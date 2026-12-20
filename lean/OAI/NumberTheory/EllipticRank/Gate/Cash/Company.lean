module
public import OAI.NumberTheory.EllipticRank.Gate.Cash.Play
public import OAI.NumberTheory.EllipticRank.Gate.Contract
public import OAI.NumberTheory.EllipticRank.Gate.Stock

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits Spectrum Gems _root_.OAI.NumberTheory.EllipticRank.Inv

namespace Script
variable {t : Script} {r s : Shard}

namespace Play
variable (q : Play t r)
open Mark Key

/-- Primitive supply. Gate gets full input register, presented
diagonally (expedition will issue graph instead). -/
abbrev supplier : Supplier t.toTheater r (t.cat r)
  | .mark (.gate _) => t.twin r
  | .mark (.mask u) => q.m.supply u
  | .win j => q.win j
  | .nil _ => Pile.nil ..

/-- Cast with award as posted score on demands. -/
abbrev cast : Cast t r where
  packet
    | .key k => (q.supplier k).packet
    | .aux a => (t.side r).packet a
  score j := (q.m.bill j).receipt.award

lemma match_bill (j) : q.supplier.bill (q.cast.award j) = q.m.bill j := rfl

lemma honors {d} (h : q.cast.Accept d) : q.supplier.honors d := by
  cases h with
  | award j =>
    constructor
    · exact q.m.scope j
    · exact le_rfl
  | pad a ha =>
    refine ⟨⟨ha,?_,fun _ => ha, nofun, nofun⟩,
      q.supplier.pad_award _ _⟩
    change (Fintype.card Empty : ℝ) ≤ _
    simp

lemma win_near (j) : (q.supplier.invoice (q.cast.award j)).Near (q.win j) := q.near j

variable (C : t.Rolling)
include C

lemma mask_loss (u) : (q.m.set u).loss ≤ (t.N:ℝ)⁻¹ :=
  (q.m.set u).bound (q.m.best u) C (q.m.home u)

lemma mask_cost (u) : (q.m.set u).x.ht ≤ (t.item u).h + (t.N:ℝ)⁻¹ :=
  sub_le_iff_le_add'.mp ((q.m.set u).pays.2.2.1.trans (q.mask_loss C u))

lemma quality : q.cast.Quality where
  tone k := (q.supplier k).tone
  side _ := rfl
  fresh_rate := q.m.rate
  fresh_cost := q.m.cost
  gate_rate _ := t.twin_e r
  gate_cost _ := (t.twin_cost r)
  mask u := (q.m.set u).tuned
  mask_rate u :=
    sub_le_iff_le_add'.mp ((q.m.set u).pays.2.2.2.trans (q.mask_loss C u))
  mask_cost := q.mask_cost C

lemma supply_rate (k) : (q.supplier k).e ≤ (t.I.M:ℝ)^4 := by
  apply (C.cap _).trans
  apply le_trans (b := (t.I.M:ℝ)) _ (by gpay t)
  cases k with
  | mark m =>
    exact (t.vol_pair r).trans (by gpay t)
  | win j => exact (t.demand j).src_le
  | nil a => exact a.property

lemma supply_cost : ∀ k, (q.supplier k).ht ≤ (t.I.M:ℝ)^4
  | .mark (.mask none) => q.m.cost.le.trans (by positivity)
  | .mark (.mask (some u)) => (q.mask_cost C u).trans
      ((add_le_add_left (t.item u).h_le _).trans (by gpay t))
  | .mark (.gate _) => (t.twin_cost r).le.trans (by positivity)
  | .win j => (q.m.scope j).winner_cost C _ (q.near j)
  | .nil _ => (Pile.nil_ht ..).le.trans (by positivity)

lemma meets : q.cast.Meets where
  rate_nn s := div_nonneg (q.cast.packet s).desk.2.e_nonneg (t.E_pos r).le
  cost_nn s := div_nonneg (q.cast.packet s).desk.2.ht_nonneg (t.Z_pos r).le
  rate_le
    | .key k => q.supply_rate C k
    | .aux a => (t.side r).rate_le a
  cost_le
    | .key k => q.supply_cost C k
    | .aux a => (t.side r).cost_le a
  nil _ := ⟨Pile.nil_e ..,Pile.nil_ht ..⟩
  score_le j := ((q.m.scope j).price_bound C).trans (by gpay t)
