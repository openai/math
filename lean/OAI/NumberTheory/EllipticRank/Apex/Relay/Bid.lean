module
public import OAI.NumberTheory.EllipticRank.Apex.Relay.Station
public import OAI.NumberTheory.EllipticRank.ANG.Studio
public import OAI.NumberTheory.EllipticRank.LEX.Gain
public import OAI.NumberTheory.EllipticRank.LEX.Bid

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Wind Set Filter
open LEX.Env
open Flow (Test)

variable {ι : Type} [Fintype ι] {A : Problem ι}
variable {E : ANG.Studio ι} {B : Beacon A E.a} {C : B.Coast}

namespace Beacon
variable [Fintype A.Wire] {v : FinEmb E.K two}

abbrev mode (v : FinEmb E.K two) : E.lex.Mode := some ⟨two,v⟩

namespace Cabin

variable (P : Cabin C E.Ω)

/-- Base: read input and exterior bits at zero. -/
def shore : Exact E.Ω := ∑ q, tap (P.send q)

/-- Out (raw-minus-exterior taps). -/
def near : Exact E.Ω := ∑ j, tap (P.air j) (beat / E.D)

/-- In (deeper input taps). -/
def far : Exact E.Ω := ∑ i, tap (P.wire i) (B.depth i / E.D)

def Legal : Prop := ∀ q, ANG.Typed (C.color q) (P.send q)

private def report (c : E.lex.Chart) (u : ℝ) :
    Exact E.Ω →+ Config E.S E.K c.ctx.Ω where
  toFun := c.manifestAt u
  map_zero' := by simp [Chart.manifestAt]
  map_add' := by simp [Chart.manifestAt]

section
variable (c : E.lex.Chart) (u : ℝ)
local notation "m" => -(E.D * u)

private lemma report_tap {α : Type} (f : E.Ω → α) (d) :
    report c u (tap f (d / E.D)) = Config.record (E.S.core (d+m)) (f ∘ c.emb) := by
  simp [report,Chart.manifestAt,tap]
  rw [mul_div_cancel₀ _ E.D_pos.ne']

private lemma report_near :
    report c u P.near = Config.shift (m) ((P.comp c.emb).Out E.K) := by
  simp [near,Out,report_tap,air_comp]

private lemma report_far :
    report c u P.far = Config.shift (m) ((P.comp c.emb).In E.K) := by
  simp [far,In,report_tap,comp]

private lemma report_held (q) :
    (report c u P.shore).Holds (E.S.core (m)) ((P.comp c.emb).send q) := by
  rw [shore,map_sum,send_comp]
  apply Config.holds_sum (Finset.mem_univ q)
  have h := report_tap c u (P.send q) 0
  rw [zero_div,zero_add] at h
  rw [h]; exact Config.holds_record

/-- Comparison up to charts. -/
private lemma raw_relay (r : Radar E.C v C)
    (col : ∀ q, ANG.Hue E.a (ANG.gallery c) (C.color q) ((P.comp c.emb).send q))
    (X : Exact E.Ω) :
    c.q (mode v) u (widen (X + (P.shore + P.far))) + (B.J.credit - B.toll) / E.Z ≤
    c.q (mode v) u (widen (X + (P.shore + P.near))) := by
  rw [c.up,c.up]
  change c.reel.up (fl v) (report c u _) / E.Z + _ ≤ c.reel.up (fl v) (report c u _) / E.Z
  rw [← add_div, div_le_div_iff_of_pos_right E.Z_pos,
    Reel.up, Reel.up, sub_add_eq_add_sub, sub_le_sub_iff_right,
    ← add_assoc X, ← add_assoc X,
    map_add _ (X + _),map_add _ (X + _),report_far,report_near]
  exact station_price r E.kit _ _ col _ (x := report c u (X + P.shore))
    (good_manifest _ _ _) (fun q => by rw [map_add]; exact (P.report_held c u q).add_left)
end

/-- Warm bid transfer, retaining shore data. -/
lemma relay (r : Radar E.C v C) {P : Cabin C E.Ω} (ok : P.Legal)
    {τ : E.lex.Trace} {x : ℝ} (b : τ.Bid (mode v) (widen (P.shore + P.near)) x) :
    τ.Bid (mode v) (widen (P.shore + P.far)) (x - (B.J.credit - B.toll) / E.Z) := by
  intro y lt
  filter_upwards [b _ (sub_lt_iff_lt_add.mp lt),
    eventually_all.mpr (fun q => (ok q).hue)] with c bid hue
  filter_upwards [bid] with κ k
  rw [τ.bill_eq,← map_add] at k ⊢
  linarith only [k, P.raw_relay c (τ.origin κ) r
    (fun q => by rw [send_comp]; exact hue q) (τ.prolog c κ)]

end Cabin
end Beacon
end OAI.NumberTheory.EllipticRank.Apex
