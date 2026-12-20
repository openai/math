module
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Vat.Sample
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Brew

/-!
# Rendering at Dusk

Raw configs with show tokens packed into Dusk ledgers. Finite price
at every day; exact agreement on lifted samples with their local
Frost prices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Rostrum.Winery

open OAI.NumberTheory.RankCircuits XCfg Dusk
open Filter Topology

variable {K α β : Type} [Field K] {D : Deck}
variable (v : FinPlace K)

def emit : XCfg D.S K α →+ Ledger D.S v.1 α where
  toFun x := pack (fun i => rawX (Aero.Inner.fin v.2) i.pf x)
  map_zero' := by simp
  map_add' _ _ := by simp; exact pack_add ..

lemma emit_def (x : XCfg D.S K α) :
    emit v x = pack (fun i => rawX (Aero.Inner.fin v.2) i.pf x) := rfl

lemma emit_legacy (x : XCfg D.S K α) :
    ∃ extra, emit v x = raw v.2 x.base + extra := by
  rw [emit_def]
  simp only [rawX_def]
  exact ⟨pack (fun i => extras (Aero.Inner.fin v.2) i.pf x), pack_add ..⟩

private lemma fast_pair {p : Nat.Primes} {u : Ultrafilter (Tick D.S p)} (hu : Fast u)
    (a b : Fan.Base) :
    Tendsto (fun i => (i.price.dist (D.a.site a) (D.a.site b) - dist a b) * Real.log i.t)
      u.toFilter (𝓝 0) := by
  let : DecidableEq D.S.Site := fun _ _ => Classical.propDecidable _
  obtain ⟨d,t,g⟩ := hu.width {D.a.site a, D.a.site b} (by simp)
  obtain rfl : d = dist a b := tendsto_nhds_unique t (hu.step (.apt D.a a b))
  exact g

private lemma frost_dawn {P : Tick D.S v.1 → Prop}
    (h : ∀ r : Frost D (Aero.Inner.fin v.2), ∀ᶠ i in r.f, P i) :
    ∀ᶠ i in dawn D.S v.1, P i.pf := by
  rw [eventually_dawn]
  exact .of_forall fun n u hu => h ⟨⟨u,hu.toGood⟩,fast_pair hu⟩

private lemma emit_le {x y : XCfg D.S K α}
    (h : ∀ r : Frost D (Aero.Inner.fin v.2),
      r.Trade 0 (fun i => rawX (Aero.Inner.fin v.2) i x) (fun i => rawX (Aero.Inner.fin v.2) i y)) :
    emit v x ≤ emit v y :=
  pack_le.mpr fun _ hε => frost_dawn v (fun r => (h r).event hε)

variable [Finite α] [Nonempty α]

lemma emit_pull [Finite β] [Nonempty β] (f : β → α) (x : XCfg D.S K α) :
    emit v (pull f x) = pre f (emit v x) := by
  simp only [emit_def, rawX_pull, pre_pack]
  rfl

lemma emit_record (p : D.S.Site) (f : α → β) :
    emit v (record p f) = stamp D.S v.1 p f := by
  simp only [emit_def, rawX_record]
  rfl

variable {x : XCfg D.S K α}

lemma emit_pos (hx : x.Good) :
    0 ≤ emit v x := by
  rw [← map_zero (emit v)]
  exact emit_le v (fun r => by simpa using r.rawX_nonneg hx)

lemma emit_holds {p} {f : α → β} (h : x.Holds p f) :
    emit v x + stamp D.S v.1 p f = emit v x := by
  rw [← emit_record, ← map_add, emit_def, emit_def]
  simp only [map_add, rawX_record, fun i => (rawX_hand (Aero.Inner.fin v.2) i h).eq]

lemma emit_zero (q : Script K) {f} (hf : x.Holds 0 f) :
    emit v (x + play q f 0 0) = emit v x :=
  le_antisymm (emit_le v fun r => r.rawX_play_free q hf)
    (emit_le v fun r => r.rawX_more (by simp))

lemma emit_range (hx : x.Valid) :
    ∃ m : ℝ, ∀ d, cost d (emit v x) ∈ Set.Icc (↑(-1:ℝ)) (m:EReal) := by
  obtain ⟨m,h⟩ := Frost.cost_upper (Aero.Inner.fin v.2) hx.good
  let P (i : Tick D.S v.1) :=
    Aero.cost (rawX (Aero.Inner.fin v.2) i x) ∈ Set.Icc (↑(-1:ℝ)) (m:EReal)
  have e := frost_dawn v (P:=P) fun r =>
    (r.cost_lower hx (show (-1:ℝ) < 0 by norm_num)).and (by simpa using! h r 0)
  refine ⟨m, fun d => isClosed_Icc.mem_of_tendsto ?_ (e.filter_mono d.dawn)⟩
  exact cost_spec d _

lemma emit_price (hx : x.Valid) (d) :
    cost d (emit v x) = pay d (emit v x) := by
  obtain ⟨m,h⟩ := emit_range v hx
  exact (EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) (h d).2)
    (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (h d).1)).symm

lemma emit_bounded (hx : x.Valid) : Mean.Bounded (fun d => pay d (emit v x)) := by
  obtain ⟨m,h⟩ := emit_range v hx
  refine (Mean.Bounded.const (-1)).sandwich (.const m) ?_ ?_
  · intro d; exact EReal.coe_le_coe_iff.mp ((h d).1.trans (emit_price v hx d).le)
  · intro d; exact EReal.coe_le_coe_iff.mp ((emit_price v hx d).ge.trans (h d).2)

lemma at_sample [NumberField K] {B : TPM.Board D K} {u : Ultrafilter ℕ+} {l : Lift B u}
    (hl : l.Good) (s) (hx : x.Valid) :
    pay (l v s) (emit v x) = (hotRep s).price x := by
  rw [← EReal.coe_eq_coe_iff, ← emit_price v hx, emit_def]
  apply tendsto_nhds_unique (cost_spec _ _)
  have t : Tendsto (fun i => Aero.cost (rawX (Aero.Inner.fin v.2) i x))
      ((l v s).f.map State.pf) (𝓝 ((hotRep s).price x : EReal)) := ((hotRep s).tendsto hx).mono_left (hl v s).le
  exact tendsto_map'_iff.mp t

lemma emit_open (q : Script K) (s : ℝ) :
    q.q.dusk D v s = pack (fun i => (castNA (Aero.Inner.fin v.2) i.pf).openShow q 0 s) := by
  simp only [Show.dusk, Charge.Card.dusk, stamp, ← pack_sum, ← pack_add]
  apply pack_congr (.of_forall fun i => ?_)
  simp only [Casting.openShow, castNA, put, spot, zero_smul, add_zero]
  rfl

omit [Nonempty α] in
private lemma cost_open {L : Type} [Field L] (d : Aero.Inner K L) (i : d.State D.S)
    (x : XCfg D.S K α) (q : Script K) (f : α → q.A) (s : ℝ) :
    Aero.cost (rawX d i (x + play q f 0 s)) =
    Aero.cost (Aero.pre Prod.fst (rawX d i x) +
      Aero.pre (Prod.map f id) ((castNA d i).openShow q 0 s)) := by
  rw [map_add, rawX_play, Casting.token, pre_hide, ← hide_context, cost_hide]

omit [Nonempty α] in
lemma emit_submit (d) (x : XCfg D.S K α)
    (q : Script K) (f : α → q.A) (s : ℝ) :
    cost d (emit v (x + play q f 0 s)) =
    cost d (pre Prod.fst (emit v x) + pre (Prod.map f id) (q.q.dusk D v s)) := by
  rw [emit_def, emit_def, emit_open, pre_pack, pre_pack, ← pack_add]
  exact tendsto_nhds_unique_of_eventuallyEq (cost_spec ..) (cost_spec ..)
    (.of_forall fun i => cost_open (Aero.Inner.fin v.2) i.pf x q f s)

end OAI.NumberTheory.BSD.RADCOM.Rostrum.Winery
