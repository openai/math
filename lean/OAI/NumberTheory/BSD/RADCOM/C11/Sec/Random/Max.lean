module

public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Clamp
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Scalar.Trial
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Attainment

/-! Calls of charged trial scores decrease to actual calls. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Grid
open C11EC Sheet SectCode OAI.NumberTheory.HeckeWeil.AR Filter Topology

variable {C : Sheet} [C.Length] [C.Complete]

/-- Decreasing superlevels with nonempty levels. -/
private lemma hypocompact (d : ℕ → Deg C.Cut ℝ) {U} (hd : ∀ n, (d n).FullOn U)
    (t b : ℝ) (h : ∀ n, b ≤ (d n).H t)
    (ha : Antitone fun n ↦ {X | (d n).Reg X ∧ b ≤ (d n).score t X}) :
    ∃ X, ∀ n, (d n).Reg X ∧ b ≤ (d n).score t X := by
  let P n := (d n).hi t
  let Y i j := (Finset.Icc i j).sup P
  have opt i : (d i).Opt t (P i) := (hd i).hi_opt t
  have hit {i j} (le : i ≤ j) : (d i).Reg (Y i j) ∧ b ≤ (d i).score t (Y i j) := by
    induction le using Nat.decreasingInduction with
    | self =>
      simpa [Y] using And.intro (opt j).1 ((h j).trans_eq (opt j).2.symm)
    | of_succ i le ih =>
      have eq : Y i j = P i ⊔ Y (i+1) j := by
        unfold Y
        rw [ show Finset.Icc i j = insert i (Finset.Icc (i+1) j) by ext; simp; omega,
          Finset.sup_insert]
      obtain ⟨hr,hb⟩ := ha (Nat.le_succ i) ih
      rw [eq]
      refine ⟨(hd i).sup (opt i).1 hr, hb.trans ?_⟩
      linarith only [(hd i).closedLaw.score_supermod (opt i).1 hr t,
        (hd i).score_le_H t ((hd i).inf (opt i).1 hr), (opt i).2]
  have lim i : ∃ X, Tendsto (Y i) atTop (𝓝 X) := by
    refine IicComplete.monotone (fun _ _ h ↦ Finset.sup_mono (Finset.Icc_subset_Icc le_rfl h))
      ⟨U, ?_⟩
    rintro _ ⟨j,rfl⟩
    exact Finset.sup_le fun k _ ↦ (hd k).le (opt k).1
  choose Z hz using lim
  have mono : Antitone Z := fun _ _ h ↦
    le_of_tendsto_of_tendsto' (hz _) (hz _) fun _ ↦
      Finset.sup_mono (Finset.Icc_subset_Icc h le_rfl)
  obtain ⟨X, hx⟩ := IicComplete.antitone mono
  refine ⟨X, fun i ↦ (hd i).closedLaw.usc_score hx tendsto_const_nhds tendsto_const_nhds ?_⟩
  exact (eventually_ge_atTop i).mono fun n hn ↦ ha hn
    ((hd n).closedLaw.usc_score (hz n) tendsto_const_nhds tendsto_const_nhds
      ((eventually_ge_atTop n).mono fun _ hj ↦ hit hj))

namespace Trial

variable [C.Linear KB] {V : C.Ob}
  {I Λ : Type} [Fintype I] (g : Grid V I Λ)
  {A : Atlas I Λ} {x : I → ℤ}

def degree (T : Trial A x) : Deg C.Cut ℝ where
  Reg Y := Y ≤ V.full
  deg := T.score g

variable [C.Reg] [Fintype Λ] [CodeFacts]

lemma degree_full (T : Trial A x) : (T.degree g).FullOn V.full where
  bot := bot_le
  deg_bot := T.bot g
  inf h _ := inf_le_left.trans h
  sup := sup_le
  supermod _ _ := g.pay_super A x _ _ _ _
  closed :=
    (isClosed_le continuous_fst continuous_const).inter
      (isClosed_le continuous_snd ((g.pay_continuous A x _ _).comp continuous_fst))
  bdd := by
    have hz : (0 : ℝ) ≤ T.H.deg := by exact_mod_cast T.nonneg
    exact ⟨len (g.sec A x T.H).obj.full, fun _ _ ↦
      (sub_le_self _ (mul_nonneg hz (Cut.len_nonneg _))).trans (len_mono (via_le_full ..))⟩
  host := ⟨V.full, fun _ ↦ id⟩
  top := le_rfl
  le := id

variable {J : Type} [Fintype J] (F : J → C.Cut) {a : J → ℝ}

local notation "d" => Deg.addCuts (g.delta A x) F a
local notation "d₀" T:max => Deg.addCuts (degree g T) F a

omit [C.Complete] [C.Reg] [Fintype Λ] [CodeFacts] in
lemma score_lower (T : Trial A x) (t) {Y} (hy : (d).Reg Y) :
    (d).score t Y ≤ (d₀ T).score t Y :=
  sub_le_sub (add_le_add ((deg_lower (show (g.delta A x).Reg Y from hy)).pay T.H T.J) le_rfl) le_rfl

variable {g}

lemma Seq.eventually_call [Clamp] (ha : ∀ j, 0 ≤ a j)
    {T} (h : Seq g A x T) (t) {b} (hb : (d).H t < b) :
    ∀ᶠ n in atTop, (d₀ (T n)).H t < b := by
  have hd n := Clamp.addCuts ((T n).degree_full g) F ha
  have anti {n m} (hnm : n ≤ m) (Y) :
      (d₀ (T m)).score t Y ≤ (d₀ (T n)).score t Y :=
    sub_le_sub (add_le_add (h.anti hnm Y) le_rfl) le_rfl
  by_contra! bad
  have all n : b ≤ (d₀ (T n)).H t := by
    obtain ⟨m,hb,le⟩ := (bad.and_eventually (eventually_ge_atTop n)).exists
    exact hb.trans ((hd m).H_le_iff.mpr fun _ hy ↦
      (anti le _).trans ((hd n).score_le_H _ hy))
  obtain ⟨Y,hY⟩ := hypocompact _ hd t b all (fun _ _ hnm _ hy ↦ ⟨hy.1,hy.2.trans (anti hnm _)⟩)
  have hy : Y ≤ V.full := (hY 0).1
  have l : g.Lower A x Y (b + t * len Y - ∑ j, a j * len (Y ⊓ F j)) :=
    h.lower.mpr fun n ↦ sub_le_iff_le_add.mpr (le_sub_iff_add_le.mp (hY n).2)
  exact hb.not_ge (le_trans
    (le_sub_iff_add_le.mpr (sub_le_iff_le_add.mp l.le))
    ((Clamp.addCuts (g.delta_fullOn A x) F ha).score_le_H t (l.reg hy)))

end Trial
end OAI.NumberTheory.BSD.RADCOM.C11.Grid
