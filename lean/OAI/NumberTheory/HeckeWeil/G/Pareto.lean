module
public import OAI.NumberTheory.HeckeWeil.G.Query
public import OAI.NumberTheory.HeckeWeil.G.Whiten

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

open OAI.NumberTheory.HeckeWeil.AR Web

namespace Scene

variable {P : Type} {ν : P → ℝ} {F : Frame} {A B : F}
variable {S T V : Scene ν F}

open Filter Topology
open OAI.NumberTheory.Transcendence.Schanuel.CAT UL

namespace Pareto

variable {ι : Type 1} {U : Ultrafilter ι} [Free U] [ResetAPI]

/-- Bids pass to ultralimits. -/
lemma bid_limit {T : ι → Scene ν F} {q : ∀ i, Query (T i) A}
    {Q : Query (Ultra.scene U T) A}
    {x : ∀ i, (T i).st.X ((T i).r A)} {y : (Ultra.scene U T).st.X ((Ultra.scene U T).r A)}
    (hg : Lim (fun i => (q i).g) Q.g.val)
    (hz : ∀ v, Lim (fun i => (q i).z v) (Q.z v))
    (hx : Lim x y.val)
    {c : Spec ν} (hb : ∀ i, Bid c (q i) (x i)) : Bid c Q y :=
  Ultra.stage_le_lim hx
    (show Tendsto (fun i => ask c (q i) (x i)) U (𝓝 (ask c Q y)) from
      ((hx.pair hg).add (tendsto_finsetSum _ fun v _ =>
        (Ultra.lim_charge v hx (hz v)).const_mul _)).sub (hx.size.pow 2)).wt
    (.of_forall hb)

variable [RescaleAPI.{1}]
  [RecognitionAPI.{1}] [CutAPI.{1}] [ScoreAPI.{1}] [StrikeAPI] [DisplAPI.{1}]

lemma upper (U : Ultrafilter ι) [Free U] {T : ι → Scene ν F} (n : ℕ)
    (a : ∀ i, Arrow S (T i)) (ha : ∀ i, (a i).Pres n) :
    ∃ V, ∃ b : Arrow S V, b.Pres n ∧
      ∀ (p : Test S) (r : ℝ), (∀ᶠ i in U, r ≤ (a i).profile p) → r ≤ b.profile p := by
  choose W w hw using fun i => exists_white (T i)
  let d := fun i => (a i).trans (w i)
  obtain ⟨b, hb⟩ := Ultra.exists_arrow_of_normal (U := U) ⊤ (fun i _ => d i)
    (by
      intro i _ A x hx
      exact (hw i).normal ((a i).gen.center hx))
  refine ⟨_, b, fun _ h => hb.sync (.of_forall fun i _ =>
    (ha i h).trans ((hw i).sync _)), ?_⟩
  rintro ⟨A, c, q⟩ r hr
  let z := fun i => opt c ((a i).send q)
  let x := fun i => (w i).gen.pt (z i)
  have xs i : size (x i) = size (z i) := (w i).gen.size_eq (center_opt ..)
  have xn : Near U x 0 :=
    ⟨priceCap c q, .of_forall fun i =>
      (xs i).trans_le ((opt_cap ..).trans_eq ((a i).priceCap_send ..))⟩
  obtain ⟨y, ly, -⟩ := Ultra.exists_normal_of_normal
    (R := fun i => (W i).st) (A := (Ultra.scene U W).r A) xn
    (.of_forall fun i => (hw i).normal (center_opt ..))
  have hy : Bid c (b.send q) y := by
    refine bid_limit (q := fun i => (d i).send q) ?_ ?_ ly
      (fun i => (opt_bid ..).send (w i) (center_opt ..))
    · have h := hb.gen q.cg
      rw [Ultra.aGen_top] at h
      exact h
    · intro v
      have h := hb.loc v (q.cz v)
      rw [Ultra.aLoc_top] at h
      exact h
  refine le_trans (ge_of_tendsto ly.size ?_) hy.size_le
  exact hr.mono fun i hi => (xs i).ge.trans' hi

/-- Attainable profiles preserving the first n flips. -/
def achievable (S : Scene ν F) (n : ℕ) : Set (Test S → ℝ) :=
  {p | ∃ T, ∃ a : Arrow S T, a.Pres n ∧ a.profile = p}

lemma maximal (S : Scene ν F) (n : ℕ) :
    ∃ p, Maximal (· ∈ achievable S n) p := by
  refine Exists.imp (fun _ h => h.2) (zorn_le_nonempty₀ (achievable S n) ?_
    (Arrow.refl S).profile ⟨_, _, Arrow.pres_refl, rfl⟩)
  intro C hc hchain p hp
  have : Nonempty C := ⟨⟨p, hp⟩⟩
  have : IsDirectedOrder C := by
    constructor
    intro x y
    obtain ⟨z, hz, h, k⟩ := hchain.directedOn _ x.property _ y.property
    exact ⟨⟨z, hz⟩, h, k⟩
  let U : Ultrafilter (C × ℕ) := Ultrafilter.of (atTop ×ˢ atTop)
  have fst : Tendsto Prod.fst (U : Filter (C × ℕ)) atTop :=
    tendsto_fst.mono_left (Ultrafilter.of_le _)
  have : Free U := ⟨⟨_, tendsto_snd.mono_left (Ultrafilter.of_le _)⟩⟩
  choose T a ha ea using fun i : C × ℕ => hc i.1.property
  obtain ⟨V, b, hb, h⟩ := upper U n a ha
  refine ⟨_, ⟨_, b, hb, rfl⟩, fun z hz q => h q (z q) ?_⟩
  filter_upwards [fst.eventually (eventually_ge_atTop ⟨z, hz⟩)] with i hi
  rw [ea]
  exact hi q

lemma lock (S : Scene ν F) (n : ℕ) :
    ∃ T, ∃ a : Arrow S T, a.Pres n ∧ a.Lock n := by
  obtain ⟨_, ⟨T, a, ha, rfl⟩, h⟩ := maximal S n
  refine ⟨_, a, ha, ?_⟩
  intro V b hb c A q
  have k : a.profile ≤ (a.trans b).profile :=
    fun p => b.improves p.c (a.send p.q)
  exact h ⟨V, a.trans b, ha.trans hb, rfl⟩ k ⟨A, c, q⟩

end OAI.NumberTheory.HeckeWeil.G.Scene.Pareto
