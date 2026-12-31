module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.MarketBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Voucher
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Handles
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Discard

/-!
# The stock: a certified ledger

The ledger licensing the raw market prices. By the neutral voucher
construction, the test reproduces at any other specialization and
placement at the same slack and with the very same voucher. Use the
slack-pay argument to get a price bound across checked placements.
-/



noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open scoped Ac
open Tensor (Format)

variable {I H : Type} [Zero H] {t : Timer I} {g : Gap H}

@[expose] public def stock (t : Timer I) (g : Gap H) : Ledger I H where
  cert k b p := UniformCaps t k g ∧ ∃ law wire,
    let w := World.mk t k g b law wire
    TableLaw w ∧ AuditJobs w ∧ p = market w

variable {C : Ac.{0}} [Tensor C]

public lemma stock_cert [QLinear C] (w : World I C H) [TableLaw w]
    (caps : UniformCaps w.t w.k w.g) (audit : AuditJobs w) :
    (stock w.t w.g).cert w.k w.b (market w) :=
  ⟨caps,w.law,w.wire,(inferInstance : TableLaw w),audit,rfl⟩

variable {P Q : Ports C} {L S : Type} [Finite L]
variable {f : L → Mor P.obj Q.obj} {F : Format S L}
variable {D : Tensor.OnStamp (Tensor.stamp C)} {k : Kit C} {k' : Kit D.cat}

/-- Desk including the blind root player. -/
abbrev shop (t : Timer I) (F : Format S L) : Desk (Option S) (words t L) :=
  ((Desk.canonical t F).place some).pair (.leaf none ⊤)

abbrev street (t : Timer I) (F : Format S L) {M N} (s : Seating M N S H) :=
  (Desk.canonical t F).place s.place

omit [Zero H] in
lemma street_fits (t : Timer I) (F : Format S L) {M N} (s : Seating M N S H) :
    (street t F s).Fits (F.map s.place) := (Desk.fits_canonical ..).place _

def PaysAt (t : Timer I) (g : Gap H) (P Q : Ports C) (F : Format S L)
    (s : Seating P.pos Q.pos S H) (δ ε : ℝ) :=
  ∃ W, (s.portsIn P).On W ∧ (s.portsOut Q).On W ∧ (street t F s).On (· ∈ W) ∧
    (0,0) ∈ W ∧ δ * tariff g W < ε

open Filter Topology in
omit [Tensor C] in
lemma pays_eventually (t : Timer I) (g : Gap H) (P Q : Ports C) (F : Format S L)
    (s : Seating P.pos Q.pos S H) {ε : ℝ} (h : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), PaysAt t g P Q F s δ ε := by
  classical
  let a : P.pos → H × ℝ := fun i => (0,s.times.1 i)
  let b : Q.pos → H × ℝ := fun i => (0,s.times.2.1 i)
  let c := (street t F s).site
  let W : Finset (H × ℝ) := insert (0,0)
    (Finset.univ.image a ∪ Finset.univ.image b ∪ Finset.univ.image c)
  have ha : ∀ i, a i ∈ W := by simp [W]
  have hb : ∀ i, b i ∈ W := by simp [W]
  have hc : ∀ i, c i ∈ W := by simp [W]
  have hs : ContinuousWithinAt (· * tariff g W) (Set.Ioi 0) 0 :=
    (continuous_id.mul continuous_const).continuousWithinAt
  exact (hs.eventually (gt_mem_nhds ((zero_mul _).trans_lt h))).mono fun _ hδ =>
    ⟨W,ha,hb,hc,Finset.mem_insert_self ..,hδ⟩

omit [Zero H] [Finite L] in
lemma allowed_street (φ : Shift k k') (hp : P.Good k.good) (hq : Q.Good k.good)
    (F : Format S L) {s : Seating P.pos Q.pos S H}
    (hf : Seating.Runs (C := D.cat) P Q (φ.map ∘ f) s) :
    Allowed k'.good (s.portsIn P) (s.portsOut Q) (F.map s.place) 0 (φ.map ∘ f) := by
  have u (X : C) : k.good X → k'.good X := by
    unfold Kit.good
    rw [φ.fits X]
    exact id
  exact ⟨fun i => u _ (hp i),fun i => u _ (hq i),.const 0,hf⟩

open Filter

lemma Neutral.valid [QLinear C] (hp : P.Good k.good) (hq : Q.Good k.good)
    {δ ε} {check} {v} (n : Neutral t k P Q f (shop t F) δ v)
    (pay : ∀ s ∈ check, PaysAt t g P Q F s δ ε) :
    (stock t g).Valid t k P Q F f check ε v where
  bare := n.bare
  safe := n.root_safe
  grade := n.grade
  safe_shift := n.safe
  guarantee := by
    rintro D _ k' φ b _ ⟨caps,law,wire,table,audit,rfl⟩ s hs hf z hz
    let σ : Session t k' H := ⟨g,b,law,wire⟩
    have : TableLaw σ.w := table
    have list : ListedMarket σ.w := listedMarket caps.capped
    obtain ⟨W,a,q,d,o,e⟩ := pay s hs
    refine le_antisymm (le_of_not_gt fun h => ?_) ?_
    · have h1 := list.pay audit (allowed_street φ hp hq F hf) (street_fits t F s)
        a q d o (n.replay φ σ s _ h)
      have h2 : z + ε - δ * tariff g W ≤ z := WithBot.coe_le_coe.mp (h1.trans hz)
      exact (sub_le_iff_le_add.mp h2).not_gt ((add_lt_add_iff_left _).mpr e)
    · have r := n.safe φ
      exact law.nonneg ⟨r.src,r.tgt,r.balance,r.temp⟩ _

open Topology in
public theorem stock_certified (t : Timer I) (g : Gap H) : (stock t g).Certified t where
  capture := by
    rintro C _ _ k P Q S L _ F f hp hq D _ k' φ b _ ⟨caps,law,wire,table,_,rfl⟩
      s hf z hz check hc ε he
    have ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ r ∈ check, PaysAt t g P Q F r δ ε :=
      (eventually_all_finite hc).mpr fun _ _ => pays_eventually _ _ _ _ _ _ he
    have pos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
    obtain ⟨δ,pay,hd⟩ := (ev.and pos).exists
    let σ : Session t k' H := ⟨g,b,law,wire⟩
    have : TableLaw σ.w := table
    have list : ListedMarket σ.w := listedMarket caps.capped
    have h : (game φ σ P Q f s (shop t F)).Click δ z :=
      list.click (allowed_street φ hp hq F hf) (street_fits t F s) hz hd
    obtain ⟨_,n,u⟩ := Neutral.extract φ σ s h
    exact ⟨_,n.valid hp hq pay,u⟩
  bounded := by
    intro C _ _ k P Q L _ F f hp hq hf
    by_cases c : UniformCaps t k g
    · obtain ⟨x,bound⟩ := c P Q hp hq hf (Desk.canonical t F)
      use x
      rintro b _ ⟨_,law,wire,_,_,rfl⟩
      have h := bound b law wire
      exact h.lists.cap_iff.mp h
    · exact ⟨0,fun h => (c h.1).elim⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
