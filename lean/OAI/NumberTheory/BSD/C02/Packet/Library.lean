module

public import OAI.NumberTheory.BSD.C02.Chime.Quote
public import OAI.NumberTheory.BSD.C02.Packet.Input
public import OAI.NumberTheory.RankCircuits.DeskTheory.Clock
public import OAI.NumberTheory.BSD.C02.Rot.Site
public import OAI.NumberTheory.BSD.C02.Charge.Label
public import OAI.NumberTheory.BSD.C02.Fiscal.Final

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Packet

open Filter Topology
open RankCircuits hiding Config
open Mill Mill.Config
open scoped NumberField Classical

/-! ## Clock filter

We specialize a fixed ultrafilter compatible with clock limits in the seed's
desk theory. No relation needed between it and the temperature parameter
inside pressure costs.
-/

open DeskTheory.Proof

abbrev Tick := {x : Clock // 0 ≤ x}

def endUF : Ultrafilter Tick :=
  (Ultrafilter.of Clock.horizon).map fun x => ⟨x ⊔ 0, le_sup_right⟩

abbrev endF : Filter Tick := endUF

theorem tendsto_clock : Tendsto (fun t : Tick => t.val) endF Clock.horizon := by
  intro s hs
  change ∀ᶠ x in Ultrafilter.of Clock.horizon, x ⊔ 0 ∈ s
  apply Ultrafilter.of_le
  filter_upwards [hs, Clock.eventually_ge 0] with x hx hx0
  rwa [sup_of_le_left hx0]

/-! ## Slips -/

abbrev Plan (K : NF) (α : Type) := Config (.cash K) scene K α

structure Slip (K : NF) where
  /-- The visible alphabet. -/
  X : Slot
  /-- Physical alphabet at each tick. -/
  Ω : Tick → Slot
  port (t) : Ω t → X
  cfg (t) : Plan K (Ω t)
  surj (t) : Function.Surjective (port t)
  valid (t) : (cfg t).Valid
  holds (t) : (cfg t).Holds 0 (port t)
  /-- Height. -/
  h : ℝ
  h_nonneg : 0 ≤ h
  /-- Entropy. -/
  e : ℝ
  e_nonneg : 0 ≤ e

variable {K : NF}

namespace Slip

variable {I : Type} [Fintype I]

abbrev stackSlot (β : I → Slot) := Slot.of (∀ i, β i)

/-- Independent stacking; visible and physical alphabets are the respective products. -/
abbrev stack (a : I → Slip K) : Slip K where
  X := stackSlot fun i => (a i).X
  Ω t := stackSlot fun i => (a i).Ω t
  port t x i := (a i).port t (x i)
  cfg t := ∑ i, pull (fun x => x i) ((a i).cfg t)
  surj t y := ⟨fun i => ((a i).surj t (y i)).choose, funext fun i => ((a i).surj t (y i)).choose_spec⟩
  valid t := by
    constructor
    · intro x y eq
      funext i
      apply ((a i).valid t).sep
      apply (same_pull (a := x) (b := y) (fun z => z i)).mp
      intro r hr
      apply eq
      rw [records_sum, Multiset.mem_sum]
      exact ⟨i, Finset.mem_univ _, hr⟩
    · simp [fun i => ((a i).valid t).good]
  holds t := by
    intro x y eq
    funext i
    have hh := holds_sum (w := fun j => pull (fun x : ∀ k, (a k).Ω t => x j) ((a j).cfg t))
      (Finset.mem_univ i) (((a i).holds t).pull (fun x : ∀ k, (a k).Ω t => x i))
    exact @hh x y eq
  h := ∑ i, (a i).h
  h_nonneg := Finset.sum_nonneg fun i _ => (a i).h_nonneg
  e := ∑ i, (a i).e
  e_nonneg := Finset.sum_nonneg fun i _ => (a i).e_nonneg

lemma stack_cfg (a : I → Slip K) (t) :
    (stack a).cfg t = ∑ i, pull (fun x => x i) ((a i).cfg t) := rfl

lemma stack_port (a : I → Slip K) (t) (x) (i) :
    (stack a).port t x i = (a i).port t (x i) := rfl

lemma stack_h (a : I → Slip K) :
    (stack a).h = ∑ i, (a i).h := rfl

lemma stack_e (a : I → Slip K) :
    (stack a).e = ∑ i, (a i).e := rfl

end Slip

/-! ## Test setups -/

/-- A test on the visible symbol and fresh labels. The base on fresh labels
is separative. All test observations are records or matrix observations of
strictly positive size. -/
structure Test (K : NF) (X : Type) where
  Y : Slot
  base : Plan K Y
  extra : Plan K (X × Y)
  valid : base.Valid
  finalBase : base.Final
  finalExtra : extra.Final

namespace Test

variable {X : Type} (T : Test K X)

def total : Plan K (X × T.Y) :=
  pull Prod.snd T.base + T.extra

lemma final : T.total.Final :=
  ((final_pull _).mpr T.finalBase).add T.finalExtra

/-- Total charge of the test, normalized by field degree. -/
def charge : ℝ :=
  (∑ σ, Config.charge σ T.total) / K.deg

variable {α : Type}

/-- Add scaled test to a base configuration. -/
def install (x : Plan K α) (f : α → X) (s : ℝ) : Plan K (α × T.Y) :=
  pull Prod.fst x + pull (Prod.map f id) (scale s T.total)

lemma install_eq (x : Plan K α) (f : α → X) (s : ℝ) :
    T.install x f s =
      x.prod (scale s T.base) + pull (Prod.map f id) (scale s T.extra) := by
  simp only [install, total, map_add, ← pull_scale, pull_pull, Mill.Config.prod, add_assoc]
  rfl

lemma valid_install {x : Plan K α} (hx : x.Valid) (f : α → X) {s : ℝ} (hs : 0 ≤ s) :
    (T.install x f s).Valid := by
  rw [install_eq]
  exact (hx.prod (T.valid.scale hs)).add ((good_pull _).mpr (T.finalExtra.good.scale hs))

end Test

namespace Slip

variable (a : Slip K) (T : Test K a.X)

def trial (s : ℝ) (t : Tick) : Plan K (a.Ω t × T.Y) :=
  T.install (a.cfg t) (a.port t) s

lemma trial_eq (s : ℝ) (t : Tick) :
    a.trial T s t =
      (a.cfg t).prod (scale s T.base) +
        pull (Prod.map (a.port t) id) (scale s T.extra) := T.install_eq ..

lemma valid_trial {s : ℝ} (hs : 0 ≤ s) (t : Tick) :
    (a.trial T s t).Valid :=
  T.valid_install (a.valid _) _ hs

end Slip

/-! ## Packets -/

/-- A batch gives a tuple of values with common lane set `L`. -/
structure Batch (L : Slot) (r : Request K) extends Slip K where
  y : L → X → 𝓞 r.F
  inj : Function.Injective (fun x i => y i x)
  mem (i x) : y i x ∈ r.box

/-- Parameter to specify satisfaction (up to arbitrarily small incremental cost)
of particular tests. -/
abbrev Freedoms (K : NF) :=
  (a : Slip K) → (v : K.Pl) → Cart v.1 a.X → Prop

namespace Batch

variable {L : Slot} {r : Request K}

/-- Entropy per entry. -/
def rate (x : Batch L r) : ℝ := x.e / Fintype.card L

/-- Height per entry. -/
def weight (x : Batch L r) : ℝ := x.h / Fintype.card L

theorem rate_nonneg (x : Batch L r) : 0 ≤ x.rate :=
  div_nonneg x.e_nonneg (by positivity)

theorem weight_nonneg (x : Batch L r) : 0 ≤ x.weight :=
  div_nonneg x.h_nonneg (by positivity)

theorem card_mul_rate (x : Batch L r) :
    Fintype.card L * x.rate = x.e :=
  mul_div_cancel₀ _ (by positivity)

theorem card_mul_weight (x : Batch L r) :
    Fintype.card L * x.weight = x.h :=
  mul_div_cancel₀ _ (by positivity)

/-- Confinement and branch conditions for each entry. -/
structure Tagged (x : Batch L r) (free : Freedoms K) (s : Sector) : Prop where
  digit (i : L) (v : K.Pl) (f : 𝓞 r.F → Ainf v.1) (k : ℕ)
    {u : Plane → ℝ} (hu : Costed u)
    (h : ∀ q ∈ s.region, u q ≤ 0) :
    free x.toSlip v (C02.digit 0 (f ∘ x.y i) k u)
  branch (i : L) (v : K.Pl)
    {u : Plane → ℝ} (hu : Costed u)
    (h : ∀ q ∈ s.region, q.fst ∉ Set.Ioo r.band.a r.band.b → u q ≤ 0) :
    free x.toSlip v (C02.branch 0 (r.color v) 0 (x.y i) r.order u)

end Batch

/-- A production job: field, basis, band, order, box size, sector partition,
precision parameter. -/
structure Job (K : NF) where
  req : Request K
  I : Type
  [finite : Fintype I]
  sector : I → Sector
  partition : Partition sector
  g : ℝ
  precision : 1 ≤ g

attribute [instance] Job.finite

/-- Packets meeting the target aggregate bounds. -/
structure Job.Meets (j : Job K) (c : Constants) (free : Freedoms K)
    (Cap : Slip K → Prop) {L : Slot} (x : j.I → Batch L j.req) : Prop where
  tagged (i) : (x i).Tagged free (j.sector i)
  cap (i) : Cap (x i).toSlip
  yield : j.req.yield (Fintype.card j.I) j.g ≤ ∑ i, (x i).rate
  weight : ∑ i, (x i).weight ≤ j.req.fee c j.g

/-! ## Terminal inequalities -/

namespace Slip

variable (a : Slip K)

/-- Terminal cost increment before taking the clock limit. -/
def inc (q : Quote K) (T : Test K a.X) (s : ℝ) (t : Tick) : ℝ :=
  q.cost (a.trial T s t) - q.cost (a.cfg t)

/-- Terminal cost increment in the limit. -/
def price (q : Quote K) (T : Test K a.X) (s : ℝ) : ℝ :=
  limUnder endF (a.inc q T s)

/-- Price convergence and the exact forward-copy formula. -/
structure Priced (q : Quote K) : Prop where
  limit (T : Test K a.X) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (a.inc q T s) endF (𝓝 (a.price q T s))
  copy {s : ℝ} (hs : 0 ≤ s) :
    Tendsto
      (fun t => q.cost (a.cfg t + record (scene.core s) (a.port t)) - q.cost (a.cfg t))
      endF (𝓝 (s * a.e))

/-- Terminal price certificate, including relative domination for any positive
weight part of any finite-place quote. -/
structure Certificate (cold : Quote K) (fin : K.Pl → Quote K) : Prop where
  coldPriced : a.Priced cold
  finPriced (v : K.Pl) : a.Priced (fin v)
  partPriced {q : Quote K} (v : K.Pl) (hp : Quote.Part cold (fin v) q) :
    a.Priced q
  scale (T : Test K a.X) {s : ℝ} (hs : 0 ≤ s) :
    a.price cold T s = s * a.price cold T 1
  fin_le (v : K.Pl) (T : Test K a.X) {s : ℝ} (hs : 0 ≤ s) :
    a.price (fin v) T s ≤ a.price cold T s
  part_le {q : Quote K} (v : K.Pl) (hp : Quote.Part cold (fin v) q)
    (T : Test K a.X) {s : ℝ} (hs : 0 ≤ s) :
    a.price q T s ≤ a.price cold T s
  pf (S : Finset K.Pl) (T : Test K a.X) {s : ℝ} (hs : 0 ≤ s) :
    ∑ v ∈ S, K.wt v * (a.price cold T s - a.price (fin v) T s)
      ≤ a.h + T.charge

end Slip

/-! ## A library of packets -/

/-- Simultaneous production for any finite family of jobs. All packets in
the family have a common lane set. Any slips produced (even on separate
occasions using this library) can be stacked independently; in every such
use we have the full terminal price certificate. -/
structure Library (c : Constants) (cold : Quote K) (fin : K.Pl → Quote K)
    (free : Freedoms K) where
  Cap : Slip K → Prop
  stack {I : Type} [Fintype I] {a : I → Slip K} :
    (∀ i, Cap (a i)) → Cap (Slip.stack a)
  cert {a : Slip K} : Cap a → a.Certificate cold fin
  produce {I : Type} [Finite I] (j : I → Job K) :
    ∃ L : Slot, ∀ i, ∃ x : (j i).I → Batch L (j i).req, (j i).Meets c free Cap x

end OAI.NumberTheory.BSD.C02.Packet
