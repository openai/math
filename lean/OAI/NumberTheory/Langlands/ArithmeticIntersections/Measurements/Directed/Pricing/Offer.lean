module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.World
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Label
import OAI.NumberTheory.Langlands.FiniteArrowSums

/-!
# Offers

An offer is a single test effort (or local piece thereof). It consists
of source and target baths and an operation indexed by a label. Admissibility
here asks just bath and energy rate validity, and a uniform budget on operations.
For the entire test the label will include shared slack and possibly task
indices. Winning is judged by balance and the call on the sum of the operations.

Twin offers are interchangeable via changes of baths by isometries.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Real
open scoped Ac Topology

structure Tray (I V H : Type) where
  src : Rack I V H
  tgt : Rack I V H
  /-- Claimed rate. -/
  rate : ℝ
  /-- Time contribution to the price. -/
  bill : ℝ

variable {I : Type} {L K : Label I}

structure Offer (C : Ac.{0}) [Tensor C] (H : Type) (L : Label I) extends Tray I C H where
  run : ∀ i, L i → Mor (src.obj i) (tgt.obj i)

variable {C : Ac.{0}} [Tensor C] {H V : Type}

/-! ## Trays -/

namespace Tray

abbrev pair (x y : Tray I V H) : Tray I V H :=
  ⟨x.src.pair y.src, x.tgt.pair y.tgt, x.rate+y.rate, x.bill+y.bill⟩

abbrev one : Tray I V H :=
  ⟨.one, .one, 0, 0⟩

abbrev delta (x : Tray I V H) : I → ℝ :=
  x.tgt.energy - x.src.energy

/-- Exact balance of energies. -/
def Balance (x : Tray I V H) : Prop :=
  x.src.energy = x.tgt.energy

lemma balance_iff {x : Tray I V H} : x.Balance ↔ x.delta = 0 :=
  eq_comm.trans sub_eq_zero.symm

lemma delta_pair (x y : Tray I V H) : (x.pair y).delta = x.delta + y.delta :=
  add_sub_add_comm x.tgt.energy y.tgt.energy x.src.energy y.src.energy

lemma Balance.pair {x y : Tray I V H} (a : x.Balance) (b : y.Balance) : (x.pair y).Balance :=
  congrArg₂ (fun a b : I → ℝ => a+b) a b

structure Valid (t : Timer I) (k : Kit C) (x : Tray I C H) : Prop where
  src : x.src.Valid t k
  tgt : x.tgt.Valid t k
  rate : Rate t x.delta x.rate

variable {t : Timer I} {k : Kit C} {x y : Tray I C H}

lemma valid_one : Valid t k (one : Tray I C H) :=
  ⟨Rack.valid_one t k, Rack.valid_one t k,
    by unfold delta; rw [show one.tgt.energy - (one : Tray I C H).src.energy = 0 from
      sub_self _]; exact rate_zero t⟩

lemma Valid.rate_zero (h : x.Valid t k) (b : x.Balance) : x.rate = 0 :=
  h.rate.unique (by rw [balance_iff.mp b]; exact Directed.rate_zero t)

lemma Valid.pair (h : x.Valid t k) (g : y.Valid t k) : (x.pair y).Valid t k :=
  ⟨h.src.pair g.src, h.tgt.pair g.tgt,
    by rw [delta_pair]; exact h.rate.add g.rate⟩

end Tray

namespace Offer

variable {t : Timer I} {k : Kit C} {x y z : Offer C H L}

structure Legal (t : Timer I) (k : Kit C) (x : Offer C H L) : Prop extends x.Valid t k where
  budget : ∃ a, ∀ᶠ i in t.fl, ∀ l, k.Pays (t.n i • a) (x.run i l)

abbrev total (x : Offer C H L) : Arr x.src.obj x.tgt.obj :=
  fun i => ∑ᶠ l, x.run i l

lemma legal_free (v : x.Valid t k)
    (free : ∀ᶠ i in t.fl, ∀ l, k.Free (x.run i l)) : x.Legal t k :=
  ⟨v,0,free.mono fun _ h l => (h l).pays _⟩

lemma Legal.temp (h : x.Legal t k) : Temp t k x.total :=
  let ⟨_,u⟩ := h.budget
  ⟨_,u.mono fun _ g => k.pays_finsum g⟩

lemma Legal.safe (h : x.Legal t k) (b : x.Balance) : Safe t k x.src x.tgt x.total :=
  ⟨h.src,h.tgt,b,h.temp⟩

/-! ## Operations -/

abbrev pair (x y : Offer C H L) : Offer C H L :=
  ⟨x.toTray.pair y.toTray, fun i l => x.run i l ⊗ₐ y.run i l⟩

lemma Legal.pair (h : x.Legal t k) (g : y.Legal t k) : (x.pair y).Legal t k := by
  obtain ⟨a,u⟩ := h.budget
  obtain ⟨b,v⟩ := g.budget
  refine ⟨h.toValid.pair g.toValid,a+b,?_⟩
  filter_upwards [u,v] with i u v l
  rw [nsmul_add]
  exact (u l).tensor (v l)

abbrev one : Offer C H L :=
  ⟨.one,fun _ _ => aid _⟩

lemma legal_one : (one : Offer C H L).Legal t k :=
  legal_free Tray.valid_one (.of_forall fun _ _ => k.free_id _)

abbrev pull (x : Offer C H L) (f : K.Arr L) : Offer C H K :=
  ⟨x.toTray, fun i l => x.run i (f i l)⟩

lemma Legal.pull (h : x.Legal t k) (f : K.Arr L) : (x.pull f).Legal t k :=
  let ⟨_,u⟩ := h.budget
  ⟨h.toValid,_,u.mono fun _ g _ => g _⟩

abbrev sum (x : Offer C H (L ×ₗ K)) : Offer C H L :=
  ⟨x.toTray, fun i l => ∑ᶠ a, x.run i (l,a)⟩

lemma Legal.sum {x : Offer C H (L ×ₗ K)} (h : x.Legal t k) : x.sum.Legal t k :=
  let ⟨_,u⟩ := h.budget
  ⟨h.toValid,_,u.mono fun _ g _ => k.pays_finsum fun _ => g _⟩

/-! ## Winning -/

variable [QLinear C] [Zero H] {w : World I C H} {u v : ℝ}

structure Win (w : World I C H) (x : Offer C H L) (z : ℝ) : Prop where
  balance : x.Balance
  pos : 0 < w.b.call x.src x.tgt x.total (z-x.bill)

lemma Win.mono (h : x.Win w u) (g : x.Legal w.t w.k) (le : v ≤ u) : x.Win w v :=
  ⟨h.balance,h.pos.trans_le (w.law.anti (g.safe h.balance) (by gcongr))⟩

lemma Win.higher (h : x.Win w u) (g : x.Legal w.t w.k) : ∃ v > u, x.Win w v := by
  have hc : Continuous fun z => w.b.call x.src x.tgt x.total (z-x.bill) :=
    (w.law.continuous (g.safe h.balance)).comp (continuous_id.sub continuous_const)
  have e := hc.continuousAt.eventually (lt_mem_nhds h.pos)
  have hu : ∀ᶠ v in 𝓝[>] u, u < v := self_mem_nhdsWithin
  obtain ⟨v,hv,g⟩ := (hu.and (e.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨v,hv,⟨h.balance,g⟩⟩

/-! ## Twins -/

def Twin (w : World I C H) (x y : Offer C H L) : Prop :=
  x.bill = y.bill ∧ ∃ e : Link w x.src y.src, ∃ f : Link w x.tgt y.tgt,
    ∀ᶠ i in w.t.fl, ∀ l, x.run i l ≫ₐ f.map i = e.map i ≫ₐ y.run i l

lemma Twin.win (h : x.Twin w y) (a : x.Legal w.t w.k) (b : y.Legal w.t w.k)
    (won : x.Win w u) : y.Win w u := by
  obtain ⟨eb,e,f,h⟩ := h
  have bal : y.Balance := e.balance.symm.trans (won.balance.trans f.balance)
  have eq := e.call_eq f (a.safe won.balance) (b.safe bal) (by
    filter_upwards [h] with i hi
    rw [total,total,Mor.finsum_seq,Mor.seq_finsum]
    exact finsum_congr hi)
  refine ⟨bal,?_⟩
  rw [← eb, ← eq]
  exact won.pos

lemma Legal.twin (h : x.Legal w.t w.k) : x.Twin w x :=
  ⟨rfl,.refl h.src,.refl h.tgt,.of_forall fun _ _ =>
    (Mor.seq_aid _).trans (Mor.aid_seq _).symm⟩

lemma Twin.trans (h : x.Twin w y) (g : y.Twin w z) : x.Twin w z := by
  obtain ⟨a,e,f,h⟩ := h
  obtain ⟨b,e',f',g⟩ := g
  refine ⟨a.trans b,e.trans e',f.trans f',?_⟩
  filter_upwards [h,g] with i h g l
  change x.run i l ≫ₐ f.map i ≫ₐ f'.map i = (e.map i ≫ₐ e'.map i) ≫ₐ z.run i l
  rw [← Mor.seq_assoc, h, Mor.seq_assoc, g, Mor.seq_assoc]

lemma Twin.symm (h : x.Twin w y) : y.Twin w x := by
  obtain ⟨a,e,f,h⟩ := h
  refine ⟨a.symm,e.symm,f.symm,?_⟩
  filter_upwards [h] with i h l
  apply ((e.iso i).hom_seq_eq_iff).mp
  change e.map i ≫ₐ _ = _
  rw [← Mor.seq_assoc, ← h, Mor.seq_assoc]
  exact (congrArg _ (f.iso i).hom_inv).trans (Mor.seq_aid _)

lemma Twin.pair {z' : Offer C H L} (h : x.Twin w y) (g : z.Twin w z') :
    (x.pair z).Twin w (y.pair z') := by
  obtain ⟨a,e,f,h⟩ := h
  obtain ⟨b,e',f',g⟩ := g
  refine ⟨congrArg₂ (· + ·) a b,e.tensor e',f.tensor f',?_⟩
  filter_upwards [h,g] with i h g l
  exact (tMap_seq ..).symm.trans ((congrArg₂ tMap (h l) (g l)).trans (tMap_seq ..))

lemma Twin.pull (h : x.Twin w y) (r : K.Arr L) : (x.pull r).Twin w (y.pull r) :=
  let ⟨a,e,f,h⟩ := h
  ⟨a,e,f,h.mono fun _ h _ => h _⟩

lemma Twin.sum {x y : Offer C H (L ×ₗ K)} (h : x.Twin w y) : x.sum.Twin w y.sum := by
  obtain ⟨a,e,f,h⟩ := h
  refine ⟨a,e,f,?_⟩
  filter_upwards [h] with i hi l
  rw [Mor.finsum_seq, Mor.seq_finsum]
  exact finsum_congr fun _ => hi _

lemma twin_assoc (hx : x.Legal w.t w.k) (hy : y.Legal w.t w.k) (hz : z.Legal w.t w.k) :
    ((x.pair y).pair z).Twin w (x.pair (y.pair z)) :=
  ⟨add_assoc ..,.assoc hx.src hy.src hz.src,.assoc hx.tgt hy.tgt hz.tgt,
   .of_forall fun _ _ => tAssoc_nat ..⟩

lemma twin_comm (hx : x.Legal w.t w.k) (hy : y.Legal w.t w.k) :
    (x.pair y).Twin w (y.pair x) :=
  ⟨add_comm ..,.braid hx.src hy.src,.braid hx.tgt hy.tgt,.of_forall fun _ _ => tBraid_nat ..⟩

lemma twin_one (hx : x.Legal w.t w.k) : (x.pair .one).Twin w x :=
  ⟨add_zero _,.runit hx.src,.runit hx.tgt,.of_forall fun _ _ => tRUnit_nat _⟩

end Offer

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
