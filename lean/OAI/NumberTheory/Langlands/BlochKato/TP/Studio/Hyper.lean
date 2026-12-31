module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.LensBase
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HBar

/-!
# Hyper schedule and base insertion
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Analysis.Langlands

open Filter Scale

/-- Width used for the kth pair of the hyper gamut, on row n. -/
def depthCharge (k n : ℕ) : ℕ := ⌈Real.exp (Real.log n ^ k)⌉₊

lemma qp_depthCharge (k : ℕ) : QP' (fun n => depthCharge k n) := by
  have h : QP ((N.log ^ k).exp + 1) := by
    have hk : PL (N.log ^ k) := moderate_self.pow k
    growth [huge_N,hk]
  apply QP.of_abs_le h
  change |uf.cls (fun n => (depthCharge k n : ℝ))| ≤ _
  unfold N
  ultra
  filter_upwards with i
  rw [abs_of_nonneg (by positivity)]
  exact (Nat.ceil_lt_add_one (Real.exp_pos _).le).le

lemma depthCharge_cofinal {c : ℕ → ℝ} (hc : QP' c) :
    ∃ k, ∀ᶠ n in uf.f, c n ≤ depthCharge k n := by
  have huge : Huge N.log := by growth [huge_N]
  obtain ⟨k,hk⟩ := huge.moderate_iff.mp hc
  have h : ∀ᶠ n in uf.f, |Real.log (max |c n| 1)| ≤ Real.log n ^ k := hk
  refine ⟨k,?_⟩
  filter_upwards [h] with n hn
  calc
    c n ≤ max |c n| 1 := (le_abs_self _).trans (le_max_left ..)
    _ ≤ Real.exp (Real.log n ^ k) :=
      (Real.log_le_iff_le_exp (by positivity)).mp ((le_abs_self _).trans hn)
    _ ≤ _ := Nat.le_ceil _

/-- Row-varying base word for insertion of a prefix. -/
def stageWord (n k : ℕ) : ℕ × ℕ := ((baseWord k).1, depthCharge (baseWord k).2 n)

/-- Row-dependent offset of insertion; migration uses `Lens.pad` there. -/
def insertDepth (n : ℕ) : ℕ := (baseWord_universal n (stageWord n) 0).choose

variable (I : ℕ → Type) (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

/-- Row schedule: its prefix occurs in the base schedule. -/
def rowScore (n : ℕ) : Score (Paint K) := (baseGamut K).score (stageWord n)

lemma row_block (n) (k) (hk : k < n) :
    (baseScore K).l (insertDepth n+k) = (rowScore K n).l k ∧
    (baseScore K).r (insertDepth n+k) = (rowScore K n).r k := by
  have h : baseWord (insertDepth n+k) = stageWord n k :=
    (baseWord_universal ..).choose_spec.2 k hk
  simp [baseScore,Score.Gamut.score,rowScore,h]

def hyperGamut : Score.Gamut (HP I K) where
  a k := HP.mk (fun n _ => (baseGamut K).a (depthCharge k n)) (by
    apply PoleFit.of_nonneg
    · filter_upwards with n i; exact (baseGamut_inf K _).symm.le.trans inf_le_left
    · simpa using RowQP.uniform (I := I) (qp_depthCharge k))
  b k := HP.mk (fun n _ => (baseGamut K).b (depthCharge k n)) (by
    apply PoleFit.of_nonneg
    · filter_upwards with n i; exact (baseGamut_inf K _).symm.le.trans inf_le_right
    · simpa using RowQP.uniform (I := I) (qp_depthCharge k))

/-- The schedule at hyper level. -/
def hyperScore : Score (HD I K) := (hyperGamut I K).score baseWord

open scoped Studio.Slices

lemma draw_hyperScore_l (k) :
    Draw ((hyperScore I K).l k) (fun n _ => (rowScore K n).l k) := by
  simp only [hyperScore, rowScore, Score.Gamut.score, hyperGamut, stageWord]
  ultra
  filter_upwards with n i; rfl

lemma draw_hyperScore_r (k) :
    Draw ((hyperScore I K).r k) (fun n _ => (rowScore K n).r k) := by
  simp only [hyperScore, rowScore, Score.Gamut.score, hyperGamut, stageWord]
  ultra
  filter_upwards with n i; rfl

lemma draw_bill {m} (j : Lens.Dot m) :
    Draw ((hyperScore I K).bill j) (fun n _ => (rowScore K n).bill j) := by
  induction j <;> simp only [Score.bill]
  · ultra; simp
  · exact Draw.add (by assumption) (draw_hyperScore_l ..)
  · exact Draw.add (by assumption) (draw_hyperScore_r ..)
  · exact Draw.add (by assumption) (.add (draw_hyperScore_l ..) (draw_hyperScore_r ..))

variable {K}

lemma Packets.hyperScore_loud (P : Packets K) (b : ℕ → ℝ) :
    (hyperScore I K).Loud (P.hbed I b) := by
  apply Score.Gamut.Full.loud _ baseWord_universal
  constructor
  · intro k
    simp only [hyperGamut]
    ultra; simp [baseGamut_inf]
  · intro x
    obtain ⟨c,hc,h⟩ := x.qp
    obtain ⟨k,hk⟩ := depthCharge_cofinal hc
    use k
    rw [P.hbed_pole,P.hbed_pole]
    simp only [hyperGamut]
    constructor <;> ultra [h.and hk] with n hn i
    all_goals simpa using (le_abs_self _).trans ((hn.1 i).trans hn.2)

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
