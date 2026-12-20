module
public import OAI.NumberTheory.EllipticRank.Apex.Radar.API
public import OAI.NumberTheory.EllipticRank.Apex.Radar.Response
public import OAI.NumberTheory.EllipticRank.Apex.Radar.Charge
public import OAI.NumberTheory.EllipticRank.Apex.Bank.API

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Wind Set Filter
open scoped RealInnerProductSpace

variable {ι : Type} [Fintype ι] {A : Problem ι}
variable {S : Scene} {a : Chart S ι} {B : Beacon A a} {g : B.Good} {C : B.Coast}

variable {K α : Type} [Field K]

open Mist
namespace Beacon
open scoped Pointwise

variable [NumberField K] [Finite α] [Nonempty α] {P : Cabin C α} {d : ℝ}
variable {H : Config.Costs S K} {v : FinEmb K two} {R : Arena H v}

abbrev charge (H : Config.Costs S K) (v : FinEmb K two) :=
  H.cost (α := α) (.fin ⟨two,v⟩)
local notation "cost" => charge H v

variable [Fintype A.Wire]

open Cabin Sheet

variable (R)
variable (r : g.Ready C d)

include r
local notation "D" => g.desk r.pos

/-- Out pays Ask (`free` repeatedly). -/
lemma sent (small : d ≤ 1/4) {c : Config S K α} (ok : c.Valid) (h : P.Shield d c) :
    R.cost c (0 + Ask B.J D P.pin) ≤ cost (c + P.Out K) := by
  have ox := ok.add (P.good_Out K)
  have seq (s : Multiset B.F.Entry) :
      let ts := s.map (ask B.J D P.pin)
      Valid (c + P.Out K) ts ∧ R.cost (c + P.Out K) ts ≤ cost (c + P.Out K) := by
    induction s using Multiset.induction_on with
    | empty => exact ⟨⟨ox,by simp⟩,(R.base ox).le⟩
    | cons j s ih =>
      dsimp only
      rw [Multiset.map_cons,← Multiset.singleton_add,add_comm _ (s.map _)]
      refine ⟨valid_add ih.1 (ask_held _ _ h.add.pin j),
        (free r small h.add ih.1 j ?_).trans ih.2⟩
      exact (Config.holds_sum (Finset.mem_univ j) Config.holds_record).add_left
  refine le_trans ?_ (seq Finset.univ.val).2
  have t := R.mono (ask_valid B.J D h.pin (ts := 0) ⟨ok,by simp⟩)
    (d := P.Out K) (us := 0) (by simpa [Ask] using (seq Finset.univ.val).1)
  simpa only [Ask, zero_add, add_zero] using t

/-- Full pays In except for fees and error. -/
lemma kept [WAPI] :
    ∃ t, (∀ i, 0 ≤ t i) ∧
      ∀ {α : Type} [Finite α] [Nonempty α] (P : Cabin C α) (c : Config S K α), c.Valid →
        P.Shield d c → P.Back t c →
        cost (c + P.In K) ≤ R.cost c (0 + Full D P.pin) + ∑ i, (fee g d i + d) := by
  choose t pos pay using fun i => pays (C := C) g R r.pos i r.pos
  refine ⟨t,pos,?_⟩
  intro α _ _ P c ok h b
  let ts := 0 + Full D P.pin
  have valid (x : Config S K α) (gx : x.Good) : Valid (c+x) ts :=
    full_valid D h.add.pin ⟨ok.add gx,by simp⟩
  rw [charge, ← R.base (ok.add (P.good_In K))]
  refine (drop_tests R ⟨ok.add (P.good_In K),by simp⟩
    (valid _ (P.good_In K))).trans ?_
  suffices seq : ∀ (s : Finset A.Wire),
      R.cost (c + ∑ i ∈ s, P.bill i) ts ≤ R.cost c ts + ∑ i ∈ s, (fee g d i + d) from
    seq Finset.univ
  intro s
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons, add_comm (P.bill i), ← add_assoc,
      add_comm (fee g d i + d), ← add_assoc]
    refine (pay i (valid _ (by simp [bill])) h.add (b.add i) ?_ ?_).trans
      (add_le_add_left ih _)
    · simp [ts,Full]
    · rw [add_assoc]
      exact valid _ (by simp [bill])

omit r
variable {R}

open Topology

/-- Bridge Ask to Full by bank, close fee accounting by moment limit. -/
theorem radar [WAPI] (bank : Bank R) (g : B.Good) (C : B.Coast) : Radar H v C := by
  let loss (d) := ∑ i, (B.depth i * (frame a).moment (g.area d i) + d)
  have lim : Tendsto (fun d => B.J.credit - loss d) (𝓝[>] 0) (𝓝 (B.J.credit - B.toll)) :=
    by
      have id : Tendsto (fun d => d) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      unfold toll loss
      apply tendsto_const_nhds.sub
      apply tendsto_finsetSum
      intro i _
      simpa using ((g.moment_limit i).const_mul (B.depth i)).add id
  intro p hp
  have sm : ∀ᶠ d in 𝓝[>] (0:ℝ), d ≤ 1/4 := mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (by norm_num))
  obtain ⟨d,r,small,win⟩ := ((g.ready C).and
    (sm.and (lim.eventually (lt_mem_nhds hp)))).exists
  change p < B.J.credit - loss d at win
  obtain ⟨t,pos,income⟩ := kept R r
  refine ⟨d,t,r.pos,pos,?_⟩
  intro α _ _ P c ok h b
  have loss_eq : loss d = (g.desk r.pos).cap + ∑ i, (fee g d i + d) := by
    rw [Desk.cap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [Good.desk,fee]
    ring
  rw [loss_eq] at win
  change cost (c + P.In K) + p ≤ cost (c + P.Out K)
  linarith only [win, income P c ok h b, sent R r small ok h,
    bank.earn g.bank (g.fits r.pos) (ts := 0) ⟨ok,by simp⟩ h.pin P.unit]

end Beacon
end OAI.NumberTheory.EllipticRank.Apex
