module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Election.Elect

/-!
# The concentration induction
-/

@[expose] public noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology

namespace BSD.H.Bundles

open SharedCat

namespace Election

variable {P : Setup} {X Y B : P.R}

/-- Conditioning scenario: draw a subdivision of each trial for a
fixed axis and tilt. The bins give new trials and ballots. We track
the span for the discrepancy estimate. -/
structure Scenario (b : P.Mark B) (p : P.Profile B) where
  d (v : Ballot P) : v.t.Draw b (P.now p v)
  span : ℝ
  tends : Tendsto (fun v ↦ (d v).hi - (d v).lo) P.u (𝓝 span)

namespace Scenario

variable {b : P.Mark B} {p : P.Profile B} (S : Scenario b p)

/-- Prefixes are cuts assembled from the bin prefixes. -/
def Prefix (a : P.LC B) : Prop :=
  ∃ A, P.cut A = a ∧ ∀ v, ∃ n ≤ (S.d v).bins.n, (S.d v).bins.p n = A v

def Bounded : Prop :=
  ∃ l h, ∀ v j, l ≤ (S.d v).r j ∧ (S.d v).r j ≤ h

/-- Bounded scenario, prescribing a prefix that's a winner
at any desired strike. -/
theorem exists_prefix (b : P.Mark B) (p : P.Profile B) (s : ℝ) :
    ∃ S : Scenario b p, S.Bounded ∧ ∃ a, (P.post b p).Wins s a ∧ S.Prefix a := by
  obtain ⟨l,h,le,bounds⟩ := P.support b p
  choose d hd using fun v ↦ Trial.Draw.exists_draw le (bounds v) s
  let S : Scenario b p :=
    ⟨d,h-l,tendsto_const_nhds.congr (fun v ↦ by rw [(hd v).1, (hd v).2.1])⟩
  refine ⟨S, ⟨l,h,fun v j ↦ ?_⟩, _, P.winner b p s, _, rfl, (fun v ↦ (hd v).2.2)⟩
  exact ⟨(hd v).1 ▸ (d v).lower j, (hd v).2.1 ▸ (d v).upper j⟩

/-- Neutral scenario with sharp span (just the total tilt weight). -/
theorem neutral (p : P.Profile B) :
    ∃ S : Scenario (P.base B) p, S.span = p.weight := by
  have le (v : Ballot P) : -v.t.err ≤ v.t.err + p.weight := by
    linarith only [v.t.err_pos, p.weight_nonneg]
  choose d hd using fun v ↦ Trial.Draw.exists_draw (le v) (P.support_neutral p v) 0
  refine ⟨⟨d,p.weight,?_⟩, rfl⟩
  have h := (P.error.add_const p.weight).sub P.error.neg
  rw [zero_add, neg_zero, sub_zero] at h
  exact h.congr (fun v ↦ by rw [(hd v).1, (hd v).2.1])

abbrev Ix (v : Ballot P) := (S.d v).Ix

abbrev mix : Mixture P.u S.Ix where
  m := P.m B
  w v := (S.d v).μ
  nn v := (S.d v).nneg
  total v := (S.d v).sum

abbrev ballot (v : Ballot P) (j : S.Ix v) := v.after ((S.d v).step j)

abbrev Stable (k : Key P) := S.mix.Concentrated S.ballot k

theorem error : S.mix.Small (fun v j ↦ (S.ballot v j).t.err) :=
  S.mix.small_simple (fun v ↦ v.t.err_pos.le) P.error

theorem gap_zero (i : Req P X) (st : S.Stable i.key) {a} (ha : S.Prefix a) :
    P.gap a i.cut = 0 := by
  obtain ⟨A,rfl,h⟩ := ha
  rw [← abs_nonpos_iff]
  have hit : S.mix.Hits (fun v j ↦ (S.ballot v j).secondary i) i.ρ := st.sec
  apply le_of_tendsto_of_tendsto' (P.gap_lim A (fun v ↦ v.get i)).abs
    (hit.moving i.tendsto_secondary).2
  intro v
  obtain ⟨n,le,e⟩ := h v
  rw [← e]
  exact (S.d v).gap_bound (v.get i) _ le

theorem peak_limit (i : Req P X) :
    ∃ a, S.Prefix a ∧ Tendsto (fun v ↦ (S.d v).peak (v.get i)) P.u (𝓝 (P.gap a i.cut)) :=
  let A : P.Family B := fun v ↦ (S.d v).bins.p ((S.d v).maxId (v.get i))
  ⟨P.cut A, ⟨A,rfl,(fun v ↦ ⟨_,((S.d v).peak_max (v.get i)).1,rfl⟩)⟩,
    P.gap_lim A (fun v ↦ v.get i)⟩

/-- Key estimate in the induction.

If the weighted discrepancy (bias) against the conditioning tilt is
not swallowed by the span-times-peak covariance bound, concentration
of all earlier scores entails concentration here — primary by
conditional degree, secondary by rank conservation. And then actually
all the prefix discrepancies are zero by the secondary concentration,
so the bias too is zero. -/
theorem concentrate (i : Req P X) (early : ∀ k < i.key, S.Stable k)
    (h : ∀ a, S.Prefix a → S.span * P.gap a i.cut ≤ P.bias (P.later p) i.cut) :
    S.Stable i.key ∧ P.bias (P.later p) i.cut = 0 := by
  obtain ⟨a,ha,peak⟩ := S.peak_limit i
  have t : Tendsto (fun v : Ballot P ↦
      P.m B * v.primary i + v.t.bias (P.now p v) (v.get i) -
        ((S.d v).hi - (S.d v).lo) * (S.d v).peak (v.get i)) P.u
      (𝓝 (P.m B * i.ξ + P.bias (P.later p) i.cut - S.span * P.gap a i.cut)) :=
    ((i.tendsto_primary.const_mul _).add (P.bias_lim p (fun v ↦ v.get i))).sub
      (S.tends.mul peak)
  obtain ⟨e,pri⟩ := Mixture.concentrate
    (S.mix.overshoot_primary S.ballot S.error i early) t
    (le_sub_iff_add_le.mpr (add_le_add le_rfl (h a ha)))
    (i.active.mono (fun v hv ↦ v.primary_bound i hv (S.d v)))
  obtain ⟨_,sec⟩ := Mixture.concentrate
    (S.mix.overshoot_secondary S.ballot S.error i early pri)
    (i.tendsto_secondary.const_mul (P.m B)) le_rfl
    (.of_forall fun v ↦ (v.secondary_eq i (S.d v)).ge)
  have st : S.Stable i.key := ⟨pri,sec⟩
  rw [S.gap_zero i st ha, mul_zero, sub_zero] at e
  change P.m B * i.ξ = _ at e
  exact ⟨st, by linarith only [e]⟩

end Scenario

namespace Setup

variable (P)

/-- No discrepancy with generators in an initial segment. -/
def Orth (I : Set (Key P)) (a : P.LC B) : Prop :=
  ∀ k ∈ I, P.gap a k.req.cut = 0

theorem orth_top (I) (B : P.R) : P.Orth I (⊤ : P.LC B) :=
  fun _ _ ↦ P.gap_top ..

theorem orth_bot (I) (B : P.R) : P.Orth I (⊥ : P.LC B) :=
  fun _ _ ↦ P.gap_bot ..

theorem orth_closed (I) (B : P.R) : IsClosed {a : P.LC B | P.Orth I a} := by
  simp only [Orth, _root_.Set.ofPred_forall]
  exact isClosed_iInter (fun _ ↦ isClosed_iInter (fun _ ↦
    isClosed_eq (P.gap_cont ..) continuous_const))

/-- Maximum discrepancy on Orth, when a sublattice. -/
theorem exists_max {I} (b : P.LC X)
    (hs : ∀ c d : P.LC B, P.Orth I c → P.Orth I d →
      P.Orth I (c ⊓ d) ∧ P.Orth I (c ⊔ d)) :
    ∃ a : P.LC B, P.Orth I a ∧ ∀ c : P.LC B, P.Orth I c → P.gap c b ≤ P.gap a b := by
  classical
  let f : P.LC B → WithBot ℝ := fun a ↦ if P.Orth I a then ↑(P.gap a b) else ⊥
  let D : Degree (P.LC B) := {
    toFun := f
    bot := by simp [f, P.orth_bot, P.gap_bot]
    top := by simp [f, P.orth_top]
    bounded := by
      refine ⟨size (⊤ : P.LC (B ⊗ X)), fun c ↦ ?_⟩
      unfold f
      split
      · exact WithBot.coe_le_coe.mpr
          ((sub_le_self _ (mul_nonneg (size_nonneg _) (size_nonneg _))).trans
            (size_mono le_top))
      · exact bot_le
    supermodular := by
      intro c d
      by_cases hc : P.Orth I c
      · by_cases hd : P.Orth I d
        · obtain ⟨h,h'⟩ := hs c d hc hd
          simp only [f, _root_.ite_eq_left hc, _root_.ite_eq_left hd, _root_.ite_eq_left h, _root_.ite_eq_left h', ← WithBot.coe_add]
          exact WithBot.coe_le_coe.mpr (P.gap_super ..)
        · simp [f,hd]
      · simp [f,hc]
    closed := by
      intro r
      convert (P.orth_closed I B).inter
        (isClosed_le (continuous_const (y := r)) (P.gap_cont B b)) using 1
      ext a
      by_cases h : P.Orth I a <;> simp [f,h]
  }
  obtain ⟨a,h⟩ : ∃ a, D.Wins 0 a := ⟨_,D.wins_level 0⟩
  have ha : P.Orth I a := by
    by_contra hn
    exact h.rat (_root_.ite_eq_right hn)
  refine ⟨a, ha, fun c hc ↦ ?_⟩
  have hc' : D c = ↑(P.gap c b) := _root_.ite_eq_left hc
  have hr := Degree.rat_of_le hc'.ge
  have le := Degree.le_call hr 0
  rw [← h.2, zero_mul, zero_mul, sub_zero, sub_zero, ← WithBot.coe_le_coe,
    hr.coe, h.rat.coe, hc'] at le
  exact WithBot.coe_le_coe.mp (le.trans (show f a = _ from _root_.ite_eq_left ha).le)

theorem orth_mono {I I'} {a : P.LC B} (h : P.Orth I a) (sub : I' ⊆ I) :
    P.Orth I' a :=
  fun k hk ↦ h k (sub hk)

/-- Conditioning references orthogonal to a segment. -/
def Quiet (I : Set (Key P)) (p : P.Profile B) : Prop :=
  ∀ r ∈ P.later p, P.Orth I r.1

theorem quiet_mono {I I'} {p : P.Profile B} (h : P.Quiet I p) (sub : I' ⊆ I) :
    P.Quiet I' p :=
  fun r hr ↦ P.orth_mono (h r hr) sub

/-- Inductive assertions through `k`, recorded for this request. -/
structure Calm (k : Key P) : Prop where
  nonpos {B : P.R} (a : P.LC B) (ha : P.Orth (Set.Iio k) a) :
    P.gap a k.req.cut ≤ 0
  close {B : P.R} (c d : P.LC B) (hc : P.Orth (Set.Iic k) c) (hd : P.Orth (Set.Iic k) d) :
    P.gap (c ⊓ d) k.req.cut = 0 ∧ P.gap (c ⊔ d) k.req.cut = 0
  stable {B : P.R} {b : P.Mark B} {p} (S : Scenario b p) : P.Quiet (Set.Iic k) p → S.Stable k

section

variable {I : Set (Key P)} (down : ∀ k ∈ I, Set.Iic k ⊆ I)
  (calm : ∀ k ∈ I, P.Calm k)
include down calm

theorem orth_lattice (c d : P.LC B) (hc : P.Orth I c) (hd : P.Orth I d) :
    P.Orth I (c ⊓ d) ∧ P.Orth I (c ⊔ d) := by
  have h (k) (hk : k ∈ I) := (calm k hk).close c d
    (P.orth_mono hc (down k hk)) (P.orth_mono hd (down k hk))
  exact ⟨fun k hk ↦ (h k hk).1, fun k hk ↦ (h k hk).2⟩

variable {b : P.Mark B} {p} (S : Scenario b p) (q : P.Quiet I p)
include q

theorem stable_segment (k) (hk : k ∈ I) : S.Stable k :=
  (calm k hk).stable S (P.quiet_mono q (down k hk))

theorem orth_prefix {a} (ha : S.Prefix a) : P.Orth I a :=
  fun k hk ↦ S.gap_zero k.req (P.stable_segment down calm S q k hk) ha

end

theorem calm (k : Key P) : P.Calm k := by
  induction k using WellFoundedLT.induction with
  | ind k ih =>
    have down : ∀ j ∈ Set.Iio k, Set.Iic j ⊆ Set.Iio k :=
      fun _ hj _ hx ↦ lt_of_le_of_lt hx hj
    have np {B} (a : P.LC B) (ha : P.Orth (Set.Iio k) a) : P.gap a k.req.cut ≤ 0 := by
      obtain ⟨z,hz,max⟩ := P.exists_max k.req.cut (P.orth_lattice (B := B) down ih)
      obtain ⟨Z,rfl⟩ := P.onto z
      let p : P.Profile B := [(Z,1)]
      have q : P.Quiet (Set.Iio k) p := by
        intro r hr
        have e : r = (P.cut Z,1) := List.mem_singleton.mp hr
        rw [e]
        exact hz
      have bias : P.bias (P.later p) k.req.cut = P.gap (P.cut Z) k.req.cut :=
        P.unit_bias _ _
      obtain ⟨S,h⟩ := Scenario.neutral p
      have span : S.span = 1 := h.trans (by simp [p])
      -- Prefixes are orthogonal by induction; therefore their
      -- discrepancy is bounded above by that of the tilt reference.
      obtain ⟨-,zero⟩ := S.concentrate k.req (P.stable_segment down ih S q)
        (fun c hc ↦ by
          rw [span, one_mul, bias]
          exact max c (P.orth_prefix down ih S q hc))
      exact (max a ha).trans (bias.ge.trans zero.le)
    refine ⟨np, ?_, ?_⟩
    · intro B c d hc hd
      obtain ⟨hl,hu⟩ := P.orth_lattice down ih c d
        (P.orth_mono hc Set.Iio_subset_Iic_self) (P.orth_mono hd Set.Iio_subset_Iic_self)
      have h := P.gap_super c d k.req.cut
      rw [hc k le_rfl, hd k le_rfl] at h
      constructor <;> linarith only [np _ hl, np _ hu, h]
    · intro B b p S q
      have q' := P.quiet_mono q Set.Iio_subset_Iic_self
      have nn : 0 ≤ S.span :=
        ge_of_tendsto' S.tends (fun v ↦ sub_nonneg.mpr (S.d v).le)
      refine (S.concentrate k.req (P.stable_segment down ih S q') (fun a ha ↦ ?_)).1
      rw [P.bias_zero _ _ (fun r hr ↦ q r hr k le_rfl)]
      exact mul_nonpos_of_nonneg_of_nonpos nn (np a (P.orth_prefix down ih S q' ha))

/-- Orthogonal to all requests. -/
abbrev Free (a : P.LC B) := P.Orth Set.univ a

theorem free_lattice {c d : P.LC B} (hc : P.Free c) (hd : P.Free d) :
    P.Free (c ⊓ d) ∧ P.Free (c ⊔ d) :=
  P.orth_lattice (fun _ _ ↦ Set.subset_univ _) (fun k _ ↦ P.calm k) c d hc hd

theorem stable {b : P.Mark B} {p} (S : Scenario b p) (q : P.Quiet Set.univ p)
    (k : Key P) : S.Stable k :=
  (P.calm k).stable S (P.quiet_mono q (Set.subset_univ _))

theorem free_winner (b : P.Mark B) {p} (q : P.Quiet Set.univ p) (s : ℝ) :
    ∃ a, P.Free a ∧ (P.post b p).Wins s a := by
  obtain ⟨S,-,a,w,h⟩ := Scenario.exists_prefix b p s
  exact ⟨a, (fun k _ ↦ S.gap_zero k.req (P.stable S q k) h), w⟩

theorem free_level (b : P.Mark B) {p} (q : P.Quiet Set.univ p) (s : ℝ) :
    P.Free ((P.post b p).level s) := by
  choose a ha w using P.free_winner b q
  exact (P.orth_closed _ _).mem_of_tendsto ((P.post b p).lim_left w s) (.of_forall ha)

theorem old_graph (f : X ⟶ Y) :
    P.old (graphCut P.F (P.F.map f)) = graphCut P.J (P.J.map f) := by
  rw [old, graphCut, Subobject.fmap_image, P.lift.map_add, P.lift.map_comp]
  rfl

theorem free_old (a : P.Cut X) : P.Free (P.old a) :=
  fun _ _ ↦ P.gap_old ..

theorem free_left (Y : P.R) {a : P.LC X} (ha : P.Free a) :
    P.Free (P.cyl.left Y a) := by
  intro k hk
  rw [P.gap_left, ha k hk, zero_mul]

theorem free_sum {a : P.LC X} {b : P.LC Y} (ha : P.Free a) (hb : P.Free b) :
    P.Free (sumCut P.J a b) := by
  intro k hk
  rw [P.gap_sum, ha k hk, hb k hk, add_zero]

theorem free_pull (f : X ⟶ Y) {b : P.LC Y} (hb : P.Free b) :
    P.Free (b.pull (P.J.map f)) := by
  have h : P.Free (sumCut P.J (b.pull (P.J.map f)) (⊤ : P.LC Y)) := by
    rw [graph_pull, ← P.old_graph]
    exact (P.free_lattice (P.free_sum (P.orth_bot _ _) (P.orth_top _ _))
      (P.free_lattice (P.free_old _) (P.free_sum (P.orth_top _ _) hb)).1).2
  intro k hk
  have := h k hk
  rwa [P.gap_sum, P.gap_top, add_zero] at this

theorem free_of_uses (a : Aim P X) (h : ∀ k, a.Uses k → P.Free k.req.cut) :
    P.Free a.cut := by
  cases a with
  | old => rw [Aim.cut_old]; exact P.free_old _
  | direct i => exact h i.key rfl
  | left _ i => rw [Aim.cut_left]; exact P.free_left _ (h i.key rfl)
  | pull _ i => rw [Aim.cut_pull]; exact P.free_pull _ (h i.key rfl)

/-- Second well-founded induction: all generators have zero
discrepancy against all generators. -/
theorem free (k : Key P) : P.Free k.req.cut := by
  induction k using WellFoundedLT.induction with
  | ind k ih =>
    rw [k.req.cut_eq]
    apply P.free_level
    intro r hr
    rw [k.req.later] at hr
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
    exact P.free_of_uses a.1 (fun j hj ↦ ih j (k.req.earlier ha hj))

end Setup
end Election
end BSD.H.Bundles

end OAI.NumberTheory.BirchSwinnertonDyer
