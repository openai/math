module
public import OAI.NumberTheory.BSD.RADCOM.C02.Deliver.Expand
public import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Form

/-!
# Trial positioning and thermal landing

At a fixed tape level n, price via both trim and temperature limits.
We use the **combined** filter in all price computations. For a
family of Flights, after sending finite trim prices to physical units
and adding any thermal coins, price tends to the
`cost` of its physical Dusk ledger (with the same coins).

The coins need not converge separately. This is important for
varying hit meters.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.RankCircuits Bose Filter Topology
open scoped Classical
namespace OAI.NumberTheory.BSD.RADCOM.CT.Deliver
open Dusk
open Fan Stamp
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {F : NF} {M : Tape.WeightPlan} {A : Finset Nat.Primes}
         {c : Camp F M A}

abbrev K (v : Tape.Local F A) := Cp v.val.1

/-- One tape level, room pair and physical coordinate system
for comparison. -/
structure Trial (M : Tape.WeightPlan) where
  i : ℕ
  n : ℕ
  u : ℝ
  ι : Tilt

namespace Trial
variable (R : Trial M)

def scale : ℝ := stride R.i
def ratio : Bool → ℝ := factor R.scale

def nominal : ℝ := roomUnit M R.i R.n

abbrev room : Bool → ℕ := hop R.i
def meterUnit (l : Bool) : ℝ := roomUnit M (R.room l) R.n

lemma scale_pos : 0 < R.scale := stride_pos _
lemma ratio_pos (l) : 0 < R.ratio l := factor_pos R.scale_pos _
lemma nominal_pos : 0 < R.nominal := roomUnit_pos ..
lemma meterUnit_pos (l) : 0 < R.meterUnit l := roomUnit_pos ..

lemma meterUnit_eq (l) : R.meterUnit l = R.ratio l * R.nominal := roomUnit_hop ..

/-- Nominal placement. -/
def post (x : Plane) : Base := harbor R.u + R.ι (R.nominal • x)

/-- Placement in the specified room. -/
def site (c : Camp F M A) (l : Bool) (x : Plane) : c.deck.S.Site :=
  c.deck.a.site (R.ratio l • R.post x)

lemma site_eq (l x) :
    R.site c l x =
      c.deck.a.site (R.ratio l • harbor R.u + R.ι (R.meterUnit l • x)) := by
  simp only [site, post, meterUnit_eq, mul_smul, smul_add, map_smul]

lemma site_zero (l) :
    R.site c l 0 = c.deck.a.site (R.ratio l • harbor R.u) := by
  rw [site_eq, smul_zero, map_zero, add_zero]

variable {α : Type}

/-- Flight family on symbols α, placed. -/
def drop (c : Camp F M A) (l : Bool) (v : Tape.Local F A)
    (x : ℕ+ → Flight Plane (α → K v)) : Ledger c.deck.S v.val.1 α :=
  Flight.ledger c.deck.S (fun t => (x t).push (R.site c l) (R.meterUnit l))

lemma drop_mint (l v) (x : ℕ+ → Flight Plane (α → K v)) :
    R.drop c l v x = mint c.deck.S (fun t => ((x t).push (R.site c l) (R.meterUnit l)).device) :=
  rfl

lemma drop_drops (l v) (x : ℕ+ → Flight Plane (α → K v)) :
    R.drop c l v x =
      Flight.drops c.deck (R.meterUnit l) R.ι (R.ratio l • harbor R.u) x := by
  have e := funext (R.site_eq (c := c) l)
  unfold drop
  rw [e]
  rfl

/-- Scalar flight ledger, using Unit. -/
abbrev solo (c : Camp F M A) (l : Bool) (v : Tape.Local F A)
    (x : ℕ+ → Flight Plane (K v)) : Ledger c.deck.S v.val.1 Unit :=
  R.drop c l v (fun t => (x t).map (fun a _ => a))

end Trial

/-- Thermal packet and trim cutoff. -/
abbrev Session (c : Camp F M A) (v : Tape.Local F A) :=
  c.board.Packet (.fin v.val) × ℕ

variable {v : Tape.Local F A}

namespace Session
variable (p : Session c v)

abbrev t := p.1.1
abbrev k := p.2
abbrev coord (n : ℕ) : Coord := ⟨⟨n,p.t⟩,p.k⟩

abbrev price (i n : ℕ) := c.price i v n p.1

abbrev pair (i n : ℕ) : (world F M A i v).setup.Pair :=
  c.pair i v n p.1 p.k

/-- Combined trim-thermal ultrafilter. -/
def both (d : c.Sample v) : Ultrafilter (Session c v) :=
  d.f.bind fun q => uk.map (Prod.mk q)

lemma eventually_both (d : c.Sample v) (P : Session c v → Prop) :
    (∀ᶠ p in (both d).toFilter, P p) ↔
      ∀ᶠ q in d.f.toFilter, ∀ᶠ k in uk, P (q,k) :=
  Iff.rfl

end Session

/-- Gluing limits, outer then inner. -/
lemma limit_two {α β : Type*} {L : Filter α} {B : α → Filter β}
    {X : Type*} [TopologicalSpace X] {x : X} {g : α → X} {f : β → X}
    (hg : Tendsto g L (𝓝 x))
    (hf : ∀ᶠ a in L, Tendsto f (B a) (𝓝 (g a))) :
    Tendsto f (L.bind B) (𝓝 x) := by
  intro V hV
  exact hf.mp ((hg.eventually (eventually_eventually_nhds.mpr hV)).mono fun _ ha h => h ha)

open Session ScoreSector

namespace Trial
variable (R : Trial M) (G : Gala c) (l : Bool)

abbrev trim (p : Session c v) (x : Flight Plane (K v)) :=
  x.quote (p.price (R.room l) R.n) p.k

lemma lands (q : c.board.Packet (.fin v.val)) :
    Flight.Lands (c.price (R.room l) v R.n q) (R.site c l) (R.meterUnit l) q.2.airPrice := by
  rw [funext (R.site_eq (c := c) l)]
  exact (c.landing _ _ _ _).lands (fun x => _ + R.ι x)
    ((isometry_add_left _).comp R.ι.isometry)

/-- EReal price in the thermal market at a tick. -/
def air (x : ℕ+ → Flight Plane (K v)) (i : Tick c.deck.S v.val.1) : EReal :=
  ((x ⟨i.t,i.pos⟩).push (R.site c l) (R.meterUnit l)).device.price ((self v.val.1).price i)

lemma air_lim (x : ℕ+ → Flight Plane (K v)) (b : ℕ+ → ℝ) (d : c.Sample v) :
    Tendsto (fun q => R.air (c := c) l x q.2.state + ↑(b q.1)) d.f.toFilter
      (𝓝 (cost (G.day v d) (R.solo c l v x + coin b))) := by
  change Tendsto (fun i => R.air (c := c) l x i + ↑(b ⟨i.t,i.pos⟩)) d.rep.u.toFilter _
  rw [← G.good v.val d]
  rw [tendsto_map'_iff]
  rw [solo, drop_mint, mint_eq, coin_eq, ← pack_add]
  refine (cost_spec ..).congr (fun i => ?_)
  rw [Aero.cost_coin, Aero.cost_mint', Function.comp_apply]
  have hs : (fun f : Unit → K v => ∑ a, f a) = (fun f => f ()) := by
    funext f; simp
  rw [hs]
  rfl

lemma lands_coin (x : ℕ+ → Flight Plane (K v)) (b : ℕ+ → ℝ) (d : c.Sample v) :
    Tendsto
      (fun p => embedBot (R.trim l p (x p.t)) * ↑(R.meterUnit l) + ↑(b p.t))
      (both d).toFilter (𝓝 (cost (G.day v d) (R.solo c l v x + coin b))) := by
  refine limit_two (B := fun q => uk.toFilter.map (Prod.mk q))
    (R.air_lim G l x b d) (.of_forall fun q => ?_)
  rw [tendsto_map'_iff]
  exact eadd_real ((R.lands l q (x q.1)).mono_left uk_le) tendsto_const_nhds

lemma real_price_eq (a : WithBot ℝ) (h : a ≠ ⊥) (b : ℝ) :
    embedBot a * ↑(R.meterUnit l) + b = ↑(a.unbotD 0 * R.meterUnit l + b) := by
  cases a
  · contradiction
  rw [EReal.coe_add, EReal.coe_mul]
  rfl

/-- Used for the standalone base normalization.
No prior finiteness assumption on the trim quote. -/
lemma lands_zero (x : ℕ+ → Flight Plane (K v)) (b : ℕ+ → ℝ) (d : c.Sample v)
    (h : cost (G.day v d) (R.solo c l v x + coin b) = 0) :
    Tendsto
      (fun p => (R.trim l p (x p.t)).unbotD 0 * R.meterUnit l + b p.t)
      (both d).toFilter (𝓝 0) := by
  have hh := h ▸ R.lands_coin G l x b d
  apply EReal.tendsto_coe.mp
  rw [EReal.coe_zero]
  refine hh.congr' ?_
  filter_upwards [hh.eventually (lt_mem_nhds (show (⊥ : EReal) < 0 by simp))] with p hp
  refine R.real_price_eq l _ (fun he => hp.ne ?_) _
  rw [he, show embedBot ⊥ = ⊥ from rfl,
    EReal.bot_mul_of_pos (EReal.coe_pos.mpr (R.meterUnit_pos l)), EReal.bot_add]

end Trial
end OAI.NumberTheory.BSD.RADCOM.CT.Deliver
