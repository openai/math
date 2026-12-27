module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.SlopeDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Max
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Cut

/-!
# HN on an interval of cuts

For cuts between prescribed bounds in `X` we maximize Euler characteristic
at width `b`. The bounds themselves need not be rational. This is useful in
recognizing rationality, e.g. from large-width asymptotics.

`HasRational.winsGE` and `.winsGT` give the canonical optimizers at slope
`s` (i.e., width `-s`). `Wins` takes a *width*. This is suited to arguments
that reason mostly about the maximal value.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H
open Filter SharedCat
open scoped Topology

variable {A : Arith} {X : A.C}
variable {L U P Q : Cut X} {b c s t : ℝ}

/-- Interval contains a rational cut. -/
def HasRational (L U : Cut X) : Prop :=
  ∃ P : Cut X, Rational P ∧ L ≤ P ∧ P ≤ U

/-- Winning in the interval at width `b`. -/
structure Wins (L U : Cut X) (b : ℝ) (P : Cut X) : Prop where
  rational : Rational P
  lower : L ≤ P
  upper : P ≤ U
  value : cutChi P b = betweenH L U b

lemma cutChi_super (hP : Rational P) (hQ : Rational Q) (b : ℝ) :
    cutChi P b + cutChi Q b ≤ cutChi (P ⊓ Q) b + cutChi (P ⊔ Q) b := by
  unfold cutChi
  linarith only [Rational.supermodular hP hQ, congrArg (b * ·) (LengthLattice.isSize.modular P Q)]

lemma Wins.hasRational (h : Wins L U b P) : HasRational L U :=
  ⟨P,h.rational,h.lower,h.upper⟩

lemma Rational.has_left (hl : Rational L) (h : L ≤ U) : HasRational L U :=
  ⟨L,hl,le_rfl,h⟩

lemma Rational.has_right (hu : Rational U) (h : L ≤ U) : HasRational L U :=
  ⟨U,hu,h,le_rfl⟩

lemma hasRational_bot (U : Cut X) : HasRational ⊥ U :=
  (rational_bot X).has_left bot_le

lemma hasRational_top (L : Cut X) : HasRational L ⊤ :=
  (rational_top X).has_right le_top

namespace HasRational
variable (h : HasRational L U)
include h

lemma le : L ≤ U :=
  let ⟨_,_,hl,hu⟩ := h
  hl.trans hu

private def max : MaxProblem (Cut X) where
  dom := {P | Rational P ∧ L ≤ P ∧ P ≤ U}
  deg := cutDeg
  nonempty := h
  bounded := by
    obtain ⟨b,hb⟩ := cutDeg_bounded X
    exact ⟨b,fun P hP ↦ hb P hP.1⟩
  closed t := by
    convert (isClosed_cutDeg X t).inter (isClosed_Icc (a := L) (b := U)) using 1
    ext P
    simp only [_root_.Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Icc, and_assoc]
    tauto
  inf_mem := fun _ _ hP hQ ↦ ⟨hP.1.inf hQ.1, le_inf hP.2.1 hQ.2.1, inf_le_left.trans hP.2.2⟩
  sup_mem := fun _ _ hP hQ ↦ ⟨hP.1.sup hQ.1, hP.2.1.trans le_sup_left, sup_le hP.2.2 hQ.2.2⟩
  supermodular := fun _ _ hP hQ ↦ (hP.1.supermodular hQ.1).trans_eq (add_comm ..)

private lemma transform (s : ℝ) : h.max.transform s = betweenH L U (-s) := by
  apply congrArg sSup
  ext x
  constructor
  · rintro ⟨P,⟨hP,l,u⟩,rfl⟩
    exact ⟨P,hP,l,u,rfl⟩
  · rintro ⟨P,hP,l,u,rfl⟩
    exact ⟨P,⟨hP,l,u⟩,rfl⟩

private lemma wins_iff (s : ℝ) (P : Cut X) : h.max.Wins s P ↔ Wins L U (-s) P := by
  unfold MaxProblem.Wins
  rw [h.transform]
  exact ⟨fun ⟨⟨hP,l,u⟩,v⟩ ↦ ⟨hP,l,u,v⟩, fun ⟨hP,l,u,v⟩ ↦ ⟨⟨hP,l,u⟩,v⟩⟩

private lemma winners (s : ℝ) :
    (h.max.price s).winners =
    {P | Rational P ∧ L ≤ P ∧ P ≤ U ∧ cutChi P (-s) = betweenH L U (-s)} := by
  ext P
  change h.max.Wins s P ↔ _
  rw [h.wins_iff]
  constructor <;> rintro ⟨a,b,c,d⟩ <;> exact ⟨a,b,c,d⟩

private lemma level (s : ℝ) : h.max.level s = betweenGE L U s :=
  congrArg sSup (h.winners s)

private lemma strict (s : ℝ) : h.max.strict s = betweenGT L U s :=
  congrArg sInf (h.winners s)

lemma winsGE (s : ℝ) : Wins L U (-s) (betweenGE L U s) := by
  rw [← h.wins_iff, ← h.level]
  exact h.max.wins_level _

lemma winsGT (s : ℝ) : Wins L U (-s) (betweenGT L U s) := by
  rw [← h.wins_iff, ← h.strict]
  exact h.max.wins_strict _

lemma winsGE_neg (b : ℝ) : Wins L U b (betweenGE L U (-b)) := by
  simpa only [neg_neg] using h.winsGE (-b)

lemma winsGT_neg (b : ℝ) : Wins L U b (betweenGT L U (-b)) := by
  simpa only [neg_neg] using h.winsGT (-b)

lemma exists_wins (b : ℝ) : ∃ P, Wins L U b P :=
  ⟨_,h.winsGE_neg b⟩

end HasRational

lemma Rational.le_betweenH (hP : Rational P) (hl : L ≤ P) (hu : P ≤ U) (b : ℝ) :
    cutChi P b ≤ betweenH L U b := by
  have h : HasRational L U := ⟨P,hP,hl,hu⟩
  have le : cutChi P (- -b) ≤ h.max.transform (-b) :=
    h.max.le_transform ⟨hP,hl,hu⟩ _
  simpa only [h.transform, neg_neg] using le

lemma Rational.wins_of_ge (hP : Rational P) (hl : L ≤ P) (hu : P ≤ U)
    (h : betweenH L U b ≤ cutChi P b) : Wins L U b P :=
  ⟨hP,hl,hu,(hP.le_betweenH hl hu b).antisymm h⟩

lemma HasRational.betweenH_le (h : HasRational L U) {r : ℝ}
    (hr : ∀ P : Cut X, Rational P → L ≤ P → P ≤ U → cutChi P b ≤ r) :
    betweenH L U b ≤ r := by
  obtain ⟨P,hP⟩ := h.exists_wins b
  exact hP.value.ge.trans (hr P hP.rational hP.lower hP.upper)

namespace Wins

lemma le_GE (h : Wins L U (-s) P) : P ≤ betweenGE L U s :=
  le_sSup (show _ from ⟨h.rational,h.lower,h.upper,h.value⟩)

lemma GT_le (h : Wins L U (-s) P) : betweenGT L U s ≤ P :=
  sInf_le (show _ from ⟨h.rational,h.lower,h.upper,h.value⟩)

lemma le_GE_neg (h : Wins L U b P) : P ≤ betweenGE L U (-b) :=
  le_GE (by simpa)

lemma GT_neg_le (h : Wins L U b P) : betweenGT L U (-b) ≤ P :=
  GT_le (by simpa)

lemma subgradient (h : Wins L U b P) (c : ℝ) :
    (c-b)*size P ≤ betweenH L U c - betweenH L U b := by
  rw [← h.value]
  have := h.rational.le_betweenH h.lower h.upper c
  unfold cutChi at *
  linarith only [this]

variable {L' U' : Cut X}

/-- Exchange across ordered intervals and prices. -/
lemma exchange (hp : Wins L U b P) (hq : Wins L' U' c Q)
    (hl : L ≤ L') (hu : U ≤ U') (hbc : b ≤ c) :
    Wins L U b (P ⊓ Q) ∧ Wins L' U' c (P ⊔ Q) ∧ (b < c → P ≤ Q) := by
  have ri := hp.rational.inf hq.rational
  have rs := hp.rational.sup hq.rational
  have il := le_inf hp.lower (hl.trans hq.lower)
  have iu : P ⊓ Q ≤ U := inf_le_left.trans hp.upper
  have sl : L' ≤ P ⊔ Q := hq.lower.trans le_sup_right
  have su := sup_le (hp.upper.trans hu) hq.upper
  have cost : betweenH L U b + betweenH L' U' c + (c-b)*(size P - size (P ⊓ Q))
      ≤ cutChi (P ⊓ Q) b + cutChi (P ⊔ Q) c := by
    rw [← hp.value, ← hq.value]
    unfold cutChi
    linarith only [Rational.supermodular hp.rational hq.rational,
      congrArg (c * ·) (LengthLattice.isSize.modular P Q)]
  have gap := mul_nonneg (sub_nonneg.mpr hbc)
    (sub_nonneg.mpr (LengthLattice.isSize.strictMono.monotone
      (inf_le_left : P ⊓ Q ≤ P)))
  refine ⟨ri.wins_of_ge il iu ?_, rs.wins_of_ge sl su ?_, ?_⟩
  · linarith only [cost,gap,rs.le_betweenH sl su c]
  · linarith only [cost,gap,ri.le_betweenH il iu b]
  · intro hlt
    by_contra h
    have hsize := LengthLattice.isSize.strictMono
      (lt_of_le_of_ne inf_le_left (mt inf_eq_left.mp h))
    linarith only [cost,rs.le_betweenH sl su c,ri.le_betweenH il iu b,
      mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hsize)]

lemma le (hp : Wins L U b P) (hq : Wins L U c Q) (hbc : b < c) : P ≤ Q :=
  (hp.exchange hq le_rfl le_rfl hbc.le).2.2 hbc

end Wins

namespace HasRational
variable (h : HasRational L U)
include h

lemma GT_le_GE (s : ℝ) : betweenGT L U s ≤ betweenGE L U s := (h.winsGT s).le_GE

lemma GE_le_GT (hst : s < t) : betweenGE L U t ≤ betweenGT L U s :=
  (h.winsGE _).le (h.winsGT _) (neg_lt_neg hst)

lemma antitone_GE : Antitone (betweenGE L U) := by
  simpa only [← funext h.level] using h.max.antitone_level

lemma antitone_GT : Antitone (betweenGT L U) := by
  simpa only [← funext h.strict] using h.max.antitone_strict

lemma GE_mono {L' U' : Cut X} (h' : HasRational L' U') (hl : L ≤ L') (hu : U ≤ U')
    (s : ℝ) : betweenGE L U s ≤ betweenGE L' U' s :=
  le_sup_left.trans ((h.winsGE s).exchange (h'.winsGE s) hl hu le_rfl).2.1.le_GE

lemma GT_mono {L' U' : Cut X} (h' : HasRational L' U') (hl : L ≤ L') (hu : U ≤ U')
    (s : ℝ) : betweenGT L U s ≤ betweenGT L' U' s :=
  ((h.winsGT s).exchange (h'.winsGT s) hl hu le_rfl).1.GT_le.trans inf_le_right

variable {f : ℝ → Cut X}

lemma tendsto_GE (hf : ∀ s, Wins L U (-s) (f s)) (s : ℝ) :
    Tendsto f (𝓝[<] s) (𝓝 (betweenGE L U s)) := by
  rw [← h.level]
  exact h.max.tendsto_level (fun t ↦ (h.wins_iff ..).mpr (hf t)) s

lemma tendsto_GT (hf : ∀ s, Wins L U (-s) (f s)) (s : ℝ) :
    Tendsto f (𝓝[>] s) (𝓝 (betweenGT L U s)) := by
  rw [← h.strict]
  exact h.max.tendsto_strict (fun t ↦ (h.wins_iff ..).mpr (hf t)) s

lemma tendsto_atTop (hl : Rational L) (hf : ∀ s, Wins L U (-s) (f s)) :
    Tendsto f atTop (𝓝 L) :=
  h.max.wins_atTop ⟨hl,le_rfl,h.le⟩ (fun _ hx ↦ hx.2.1) (fun t ↦ (h.wins_iff ..).mpr (hf t))

lemma tendsto_atBot (hu : Rational U) (hf : ∀ s, Wins L U (-s) (f s)) :
    Tendsto f atBot (𝓝 U) :=
  h.max.wins_atBot ⟨hu,h.le,le_rfl⟩ (fun _ hx ↦ hx.2.2) (fun t ↦ (h.wins_iff ..).mpr (hf t))

lemma lim_upper (hu : Rational U) :
    Tendsto (fun b ↦ betweenH L U b - b * size U) atTop (𝓝 (cutDeg U)) := by
  have lim := h.max.transform_atBot ⟨hu,h.le,le_rfl⟩ (fun _ hx ↦ hx.2.2)
  simpa only [Function.comp_def, h.transform, neg_neg, neg_mul, ← sub_eq_add_neg] using!
    lim.comp tendsto_neg_atTop_atBot

lemma lim_lower (hl : Rational L) :
    Tendsto (fun b ↦ betweenH L U b - b * size L) atBot (𝓝 (cutDeg L)) := by
  have lim := h.max.transform_atTop ⟨hl,le_rfl,h.le⟩ (fun _ hx ↦ hx.2.1)
  simpa only [Function.comp_def, h.transform, neg_neg, neg_mul, ← sub_eq_add_neg] using!
    lim.comp tendsto_neg_atBot_atTop

lemma lim_upper_not_rat (hu : ¬ Rational U) :
    Tendsto (fun b ↦ betweenH L U b - b * size U) atTop atBot := by
  have lim := h.max.transform_atBot_notMem (x := U) (fun hx ↦ hu hx.1) (fun _ hx ↦ hx.2.2)
  simpa only [Function.comp_def, h.transform, neg_neg, neg_mul, ← sub_eq_add_neg] using
    lim.comp tendsto_neg_atTop_atBot

lemma lim_lower_not_rat (hl : ¬ Rational L) :
    Tendsto (fun b ↦ betweenH L U b - b * size L) atBot atBot := by
  have lim := h.max.transform_atTop_notMem (x := L) (fun hx ↦ hl hx.1) (fun _ hx ↦ hx.2.1)
  simpa only [Function.comp_def, h.transform, neg_neg, neg_mul, ← sub_eq_add_neg] using
    lim.comp tendsto_neg_atBot_atTop

lemma rational_upper (r : ℝ) (hr : ∃ᶠ b in atTop, r + b * size U ≤ betweenH L U b) :
    Rational U ∧ r ≤ cutDeg U := by
  have hu : Rational U := by
    by_contra hn
    exact hr ((h.lim_upper_not_rat hn).eventually (eventually_lt_atBot r) |>.mono fun _ hb ↦
      (sub_lt_iff_lt_add.mp hb).not_ge)
  exact ⟨hu, isClosed_Ici.mem_of_frequently_of_tendsto
    (hr.mono fun _ hb ↦ le_sub_iff_add_le.mpr hb) (h.lim_upper hu)⟩

lemma rational_lower (r : ℝ) (hr : ∃ᶠ b in atBot, r + b * size L ≤ betweenH L U b) :
    Rational L ∧ r ≤ cutDeg L := by
  have hl : Rational L := by
    by_contra hn
    exact hr ((h.lim_lower_not_rat hn).eventually (eventually_lt_atBot r) |>.mono fun _ hb ↦
      (sub_lt_iff_lt_add.mp hb).not_ge)
  exact ⟨hl, isClosed_Ici.mem_of_frequently_of_tendsto
    (hr.mono fun _ hb ↦ le_sub_iff_add_le.mpr hb) (h.lim_lower hl)⟩

lemma incr_lower (hbc : b ≤ c) :
    (c-b)*size L ≤ betweenH L U c - betweenH L U b := by
  obtain ⟨P,hP⟩ := h.exists_wins b
  exact (mul_le_mul_of_nonneg_left (LengthLattice.isSize.strictMono.monotone hP.lower)
    (sub_nonneg.mpr hbc)).trans (hP.subgradient c)

lemma incr_upper (hbc : b ≤ c) :
    betweenH L U c - betweenH L U b ≤ (c-b)*size U := by
  obtain ⟨P,hP⟩ := h.exists_wins c
  linarith only [hP.subgradient b, mul_le_mul_of_nonneg_left
    (LengthLattice.isSize.strictMono.monotone hP.upper) (sub_nonneg.mpr hbc)]

lemma monotone : Monotone (betweenH L U) := by
  intro b c hbc
  have nn : 0 ≤ size L := (LengthLattice.isSize.bot.ge).trans
    (LengthLattice.isSize.strictMono.monotone bot_le)
  exact sub_nonneg.mp ((mul_nonneg (sub_nonneg.mpr hbc) nn).trans (h.incr_lower hbc))

lemma lip (b c : ℝ) :
    |betweenH L U b - betweenH L U c| ≤ |b-c| * size U := by
  rcases le_total b c with hbc|hcb
  · rw [abs_sub_comm, abs_sub_comm b, abs_of_nonneg (sub_nonneg.mpr (h.monotone hbc)),
      abs_of_nonneg (sub_nonneg.mpr hbc)]
    exact h.incr_upper hbc
  · rw [abs_of_nonneg (sub_nonneg.mpr (h.monotone hcb)), abs_of_nonneg (sub_nonneg.mpr hcb)]
    exact h.incr_upper hcb

end HasRational
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H
