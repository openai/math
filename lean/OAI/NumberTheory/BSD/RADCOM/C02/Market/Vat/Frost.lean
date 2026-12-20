module
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Vat.Casting

/-!
# Show tokens: NA rendering bounds

Work at individual representatives (limits through admissible
ultrafilters on inner states). Need just `Frost` -- an ordinary rep
with extra mild speed on the base apartment -- for finiteness and
comparison bounds; later also `Frost.Solid` -- exact base distances
-- for convexity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Rostrum.Winery

open OAI.NumberTheory.RankCircuits Aero XCfg
open Filter Topology

variable {K L α β : Type} [Field K] [Field L]
variable (D : Deck) (d : Aero.Inner K L)

/-- Admissible rep for NA rendering bounds. -/
structure Frost extends PF.Rep D.S d.v true d.k where
  fast (p q : Fan.Base) :
    Tendsto (fun i =>
      (i.price.dist (D.a.site p) (D.a.site q) - dist p q) * Real.log i.t)
      u.toFilter (𝓝 0)

variable {D}

def castNA (i : d.State D.S) : Casting K D (d.market i) where
  fire q c s j := (q.q.hit j).card.ledger d.σ _ ⟨i.t,i.pos⟩
    ((q.q.hit j).sym ∘ Prod.snd)
    (put D c s (q.q.hit j).col) (put D c s (q.q.hit j).row) s s

variable {d}

namespace Frost
variable (r : Frost D d)

/-- Taking limits with exact base distances. -/
def Solid : Prop :=
  ∀ᶠ i in r.f, ∀ p q, i.price.dist (D.a.site p) (D.a.site q) = dist p q

lemma metric {p q : D.S.Site} {a} (h : Scene.Step p q a) :
    Tendsto (fun i => (d.market i).q.dist p q) r.f (𝓝 a) := by
  simp only [Inner.dist_market]
  exact r.good.step h

lemma width_one (p : D.S.Site) :
    Tendsto (fun i => (d.market i).q.width {p}) r.f (𝓝 0) := by
  simpa [QPrice.dist] using r.metric (.refl p)

lemma temp :
    Tendsto (fun i => (⟨i.t,i.pos⟩ : ℕ+)) r.f atTop :=
  tendsto_atTop.2 fun n => tendsto_atTop.1 r.good.temp n

/-- Limit comparison with coin. -/
def Trade (a : ℝ) (x y : ∀ i : d.State D.S, Ledger (d.market i) α) : Prop :=
  ∃ e, Tendsto e r.f (𝓝 a) ∧ ∀ᶠ i in r.f, x i ≤ y i + coin (e i)

namespace Trade

variable {r} {x y z w : ∀ i : d.State D.S, Ledger (d.market i) α}
variable {a b : ℝ}

lemma of_le (h : ∀ i, x i ≤ y i) : r.Trade 0 x y :=
  ⟨_, tendsto_const_nhds, .of_forall fun i => by simpa using h i⟩

lemma mono (t : r.Trade a x y) (h : ∀ i, z i ≤ x i) (g : ∀ i, y i ≤ w i) :
    r.Trade a z w := by
  obtain ⟨e,he,p⟩ := t
  exact ⟨e,he,p.mono fun i hi => (h i).trans (hi.trans (add_le_add (g i) le_rfl))⟩

lemma add (t : r.Trade a x y) (s : r.Trade b z w) :
    r.Trade (a+b) (fun i => x i + z i) (fun i => y i + w i) := by
  obtain ⟨e,he,p⟩ := t
  obtain ⟨f,hf,q⟩ := s
  refine ⟨_, he.add hf, ?_⟩
  filter_upwards [p,q] with i hi hj
  rw [map_add, add_add_add_comm]
  exact add_le_add hi hj

lemma context (t : r.Trade a x y) (w : ∀ i : d.State D.S, Ledger (d.market i) α) :
    r.Trade a (fun i => w i + x i) (fun i => w i + y i) := by
  simpa using add (of_le fun i => le_refl (w i)) t

lemma chain (t : r.Trade a x y) (s : r.Trade b y z) : r.Trade (a+b) x z := by
  obtain ⟨e,he,p⟩ := t
  obtain ⟨f,hf,q⟩ := s
  refine ⟨_, he.add hf, ?_⟩
  filter_upwards [p,q] with i hi hj
  rw [map_add, add_comm (coin _), ← add_assoc]
  exact hi.trans (add_le_add hj le_rfl)

lemma event (t : r.Trade a x y) (h : a < b) : ∀ᶠ i in r.f, x i ≤ y i + coin b := by
  obtain ⟨e,he,p⟩ := t
  filter_upwards [p,he.eventually_le_const h] with i hi hj
  exact hi.trans (add_le_add le_rfl (coin_mono hj))

lemma cost [Finite α] (t : r.Trade a x y) {b c : EReal}
    (h : Tendsto (fun i => cost (x i)) r.f (𝓝 b))
    (g : Tendsto (fun i => cost (y i)) r.f (𝓝 c)) :
    b ≤ c + a := by
  obtain ⟨e,he,p⟩ := t
  exact le_of_tendsto_of_tendsto h (Dusk.eadd_real g he)
    (p.mono fun i hi => by simpa using cost_mono hi)

end Trade

lemma fires (q : Script K) (c) {s} (hs : 0 ≤ s) (j : q.q.I) :
    r.Trade 0 (fun _ => dummy.fire q c s j) (fun i => (castNA d i).fire q c s j) ∧
    r.Trade (s * (q.q.hit j).card.Δ)
      (fun i => (castNA d i).fire q c s j) (fun _ => dummy.fire q c s j) := by
  let h := q.q.hit j
  obtain ⟨M, compare⟩ := h.good.inner d
  let p := spot c s h.col
  let p' := spot c s h.row
  have hd : dist p p' = s * h.card.H := by rw [spot_dist _ hs, h.width]
  let gap (i : d.State D.S) := i.price.dist (D.a.site p) (D.a.site p') - s * h.card.H
  have drift : Tendsto (fun i =>
      |gap i| * Real.log (Fintype.card (h.card.col ⟨i.t,i.pos⟩))) r.f (𝓝 0) := by
    have fast := r.fast p p'
    rw [hd] at fast
    exact ((Asymptotics.isBigO_refl gap r.f).norm_left.mul
      (h.good.col_poly.comp_tendsto r.temp)).trans_tendsto fast
  let read (a : q.A × q.ξ) := h.sym a.2
  have cp (i : d.State D.S) :=
    compare i read ⟨i.t,i.pos⟩ (D.a.site p) (D.a.site p') s s |gap i| hs hs le_rfl
  constructor
  · have e : Tendsto (fun i => d.k * M / i.t) r.f (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp r.good.temp)
    rw [← zero_add (0:ℝ)]
    exact ⟨_, drift.add e, .of_forall fun i => (cp i).1⟩
  · rw [← zero_add (s * _)]
    exact ⟨_, drift.add tendsto_const_nhds, .of_forall fun i => (cp i).2⟩

lemma through_token (q : Script K)
    {C C' : ∀ i : d.State D.S, Casting K D (d.market i)}
    {c s} {a : q.q.I → ℝ}
    (h : ∀ j, r.Trade (a j) (fun i => (C i).fire q c s j) (fun i => (C' i).fire q c s j))
    (f : α → q.A) :
    r.Trade (∑ j, a j) (fun i => (C i).token q f c s) (fun i => (C' i).token q f c s) := by
  choose e he p using h
  exact ⟨_, tendsto_finsetSum _ fun j _ => he j, (eventually_all.2 p).mono
    fun i hi => Casting.token_le hi f⟩

variable (q : Script K)

lemma token_nonneg (f : α → q.A) (c) {s} (hs : 0 ≤ s) :
    r.Trade 0 (fun _ => 0) (fun i => (castNA d i).token q f c s) := by
  rw [show (0:ℝ) = ∑ _j : q.q.I, (0:ℝ) by simp]
  exact (r.through_token q (fun j => (r.fires q c hs j).1) f).mono
    (fun _ => dummy_nonneg ..) (fun _ => le_rfl)

lemma migration (c) {s} (hs : 0 ≤ s) :
    Tendsto (fun i => migrate (d.market i) q c s) r.f (𝓝 (s * toll q (dist 0) 0)) := by
  have h (p : Fan.Base) : Scene.Step (D.S.core c) (put D c s p) (s * dist 0 p) := by
    rw [← put_zero D c s, ← spot_dist c hs]
    exact .apt ..
  rw [← toll_smul]
  exact (((tendsto_finsetSum _ fun j _ => r.metric (h (q.q.hit j).row)).add
    (tendsto_finsetSum _ fun j _ => r.metric (h (q.q.note j).p))).mul
    tendsto_const_nhds).add ((r.width_one (D.S.core c)).mul tendsto_const_nhds)

/-- Constant in the upper bound. -/
def tab : ℝ := (∑ j, (q.q.hit j).card.Δ) + toll q (dist 0) 0

lemma token_upper [Finite α] [Nonempty α] (f : α → q.A) (c) {s} (hs : 0 ≤ s) :
    r.Trade (s * tab q)
      (fun i => (castNA d i).token q f c s)
      (fun i => stamp (d.market i) (D.S.core c) f) := by
  rw [tab, mul_add, Finset.mul_sum]
  exact (r.through_token q (fun j => (r.fires q c hs j).2) f).chain
    ⟨_, r.migration q c hs, .of_forall fun i => dummy_le ..⟩

end Frost

end OAI.NumberTheory.BSD.RADCOM.Rostrum.Winery
