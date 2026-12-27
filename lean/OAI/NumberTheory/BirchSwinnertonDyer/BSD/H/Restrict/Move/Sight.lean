module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Round.Ready.Scale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Survey
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Microscope

@[expose] public noncomputable section

/-!
# Focus, one round at a time

The initial cuts and profile estimates with which to compare them.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Move

open Real SharedCat P2 Primary Finset Cascade

variable {ι : Type} [Fintype ι] [LinearOrder ι] {r : Round ι}
variable {X : Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X] [CompleteSpace X]
variable {Y : Type} [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y] [CompleteSpace Y]
variable {I : Ink ι} {g : Layout I X} {w : Showcase I}

/-- Profile of starting cuts. -/
def start (G : Score X → Score Y) (C : Stage r → ℝ → Y) (s : Stage r)
    (f : Score X) : Profile where
  m z := size (C s z) / s.advance
  gap t z := dirDist (C s z) ((s.zoom G f).level t) / s.advance

def basicSlope (ι : Type) : Axis ι → ℝ :=
  WithBot.recBotCoe (bandRate (1/2) * (1/2))⁻¹ (fun _ => 1)

/-- A family of starting cuts, nested pointwise in each stage.
One run (basic test, fixed slopes) always available. -/
structure Focus (r : Round ι) (g : Layout I X) (w : Showcase I)
    (G : Score X → Score Y) (h : Y → WithTop ℝ) (C : Stage r → ℝ → Y)
    (path : Stage r → Blob I → Finset (Axis ι) → Profile) : Prop
    extends r.Ready where
  nested s : Antitone (C s)
  cost s z : h (C s z) ≤ ↑(exp (-2*s.T^2))
  search : r.Search G C
  loss_bound (s : Stage r) (z : ℝ) : |z| ≤ log r.L → ∀ {f : Score X} {a},
    -(r.N:ℝ) ≤ a → Score.const a ≤ f → f ≤ Score.const r.N →
    ∫ x, (max (a-x) 0)^2 ∂((s.zoom G f).restrict (C s z)).law ≤ r.ε * s.advance
  first s a : path s a univ = start G C s (g.simplex a)
  move s a : Visit r w a → Profile.Run r.ε (log r.L) (slope r a) (path s a)
  basic : ∃ a, Visit r w a ∧ slope r a = basicSlope ι

namespace Court

variable {V : Type} {e : Effects X V} {η : ℝ}
variable (hp : Court r g w e η)
variable {G : Score X → Score Y} {h : Y → WithTop ℝ}

omit [CompleteSpace X] in
include hp in
lemma visitor : ∃ a, Visit r w a ∧ slope r a = basicSlope ι := by
  choose p hl using hp.good.tests
  let B := FreqBox.ofLen 0 (1/2) r.W (by norm_num) (by norm_num) hp.W_pos
  have len : B.len = 1/2 := FreqBox.ofLen_len ..
  have vol : B.μ = r.W * (1/2) := by rw [FreqBox.μ,len]; rfl
  have hh : B.μ ≤ r.W := by rw [vol]; linarith only [hp.W_pos]
  let a := Blob.mk B univ p 1
  have h : OpenBand r w a := by
    refine ⟨⟨hh,fun _ => zero_le_one⟩, ⟨hp.good.all,hl⟩, ?_, hp.floor_W,
      hp.floor_small.trans ((show (1000:ℝ)⁻¹ ≤ 1/2 by norm_num).trans len.ge)⟩
    change |(0:ℝ)| ≤ _
    exact le_trans (by norm_num) hp.range_big
  refine ⟨a,⟨h,(I.frac_univ.symm ▸ zero_lt_one : 0 < I.frac univ),
    fun _ => hp.floor_small.trans (by norm_num [a]),fun _ => hp.one_le_L⟩,?_⟩
  unfold slope yieldBand
  simp only [a,len,I.frac_univ,vol,mul_one,mul_div_cancel_left₀ _ hp.W_pos.ne']
  rfl

theorem focus (ht : ∀ s : Stage r, Trusted s e G)
    (he : ∀ s, hp.Endgame s G)
    (hs : r.Search G (fun s => hp.cut s G))
    (hl : ∀ (s : Stage r) (f : Score X), (s.zoom G f).L2)
    (A : ∀ s : Stage r, Ledger s e G 1)
    (hA : ∀ s x, (A s).finite x → h x ≤ (((A s).cost x * s.Δ : ℝ) : WithTop ℝ)) :
    Focus r g w G h (fun s => hp.cut s G) (fun s => hp.path s G) := by
  refine ⟨hp.toReady, fun s => (hp.bank s _).join_anti s G hp.toReady,
    ?_,hs,?_,?_,fun s _ v => hp.route s (he s) (ht s) v,hp.visitor⟩
  · intro s z
    have b := hp.bank_good s univ
    obtain ⟨fin,c⟩ := (A s).cheap_join b (by
      simpa only [one_mul] using fun F hF => hp.midnight s (F:=F) hF) z
    refine (hA s _ fin).trans (WithTop.coe_le_coe.mpr
      ((mul_le_mul_of_nonneg_right c (hp.Δ_pos s).le).trans ?_))
    apply hp.midnight_est s (by positivity)
    rw [← Bank.reserve, ← hp.target_start]
    exact b.card
  · intro s z hz f a an af bf
    rw [← hp.target_start]
    exact (hp.bank_good s univ).loss hp.toReady (ht s).tails hz an af bf (hl s f)
  · intro s a
    rw [path,_root_.ite_eq_left (mem_univ _),Move.start, ← hp.target_start]
    rfl

end Court

namespace Focus

variable {G : Score X → Score Y} {h : Y → WithTop ℝ} {C : Stage r → ℝ → Y}
    {path : Stage r → Blob I → Finset (Axis ι) → Profile}
    (hf : Focus r g w G h C path) (s : Stage r)

/-- Weight restoring primary scale W. -/
def lens (hf : Focus r g w G h C path) (s : Stage r) (z : ℝ) : Lens Y where
  w := r.W / (decay z * s.advance)
  w_pos := div_pos hf.W_pos (mul_pos (decay_pos _) (hf.advance_pos s))
  C := C s z
  Δ := s.Δ
  Δ_pos := hf.Δ_pos s

lemma rank_factored (z) :
    (hf.lens s z).rank = r.W / decay z * (size (C s z) / s.advance) := by
  simp only [Lens.rank,lens,div_eq_mul_inv,mul_inv_rev]; ring

lemma budget (f : Score X) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) (z : ℝ) :
    (start G C s f).budget r.W t z =
      decay z * ((hf.lens s z).w *
        ((((hf.lens s z).sample (G f)) ⊔ Score.const 0) ⊓ Score.const 1).call t) := by
  have b : ((((hf.lens s z).sample (G f)) ⊔ Score.const 0) ⊓ Score.const 1).Bounded :=
    ⟨0,1,le_inf le_sup_right (Score.const_mono zero_le_one), inf_le_right⟩
  rw [Score.call_interval b.l1 inf_le_right, ← mul_assoc,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_uIoo
  rw [Set.uIoo_of_lt ht']
  intro a ha
  dsimp only [start]
  have ha0 := ht.trans_lt ha.1
  have ha1 := ha.2.le
  rw [Score.level_inf,Score.level_sup]
  simp [ha1, not_le.mpr ha0]
  change _ = decay z * (r.W / (decay z * s.advance)) *
    size (((s.zoom G f).restrict (C s z)).level a)
  rw [← sub_div, dirDist, sub_sub_cancel, inf_comm, Score.level_restrict,size_Iic,
    mul_comm (decay z) s.advance, ← div_div, mul_div_cancel₀ _ (decay_pos z).ne']
  rw [← mul_div_assoc, mul_div_right_comm]; rfl

include hf in
lemma lower (z) (hz : |z| ≤ log r.L) :
    (1-r.searchErr)*decay z ≤ size (C s z)/s.advance := by
  rw [← le_div_iff₀ (decay_pos _), div_div, mul_comm s.advance]
  exact hf.search.rank_lb s hz

include hf in
lemma weighted_bound (z) {x y : ℝ} (h : x ≤ y * s.advance) :
    (hf.lens s z).w * x ≤ (r.W / decay z) * y := by
  simp only [lens, ← div_div]
  apply (mul_le_mul_of_nonneg_left h (div_nonneg (div_nonneg hf.W_pos.le (decay_nn _))
    (hf.advance_pos s).le)).trans
  rw [mul_comm y, ← mul_assoc, div_mul_cancel₀ _ (hf.advance_pos s).ne']

lemma loss {f : Score X} {a : ℝ} (ha : -(r.N:ℝ) ≤ a)
    (lo : Score.const a ≤ f) (hi : f ≤ Score.const r.N) {z} (hz : |z| ≤ log r.L) :
    (hf.lens s z).loss (G f) a ∈ Set.Icc 0 ((r.W / decay z)*r.ε) :=
  ⟨mul_nonneg (hf.lens s z).w_pos.le (MeasureTheory.integral_nonneg (fun _ => sq_nonneg _)),
   hf.weighted_bound s z (hf.loss_bound s z hz ha lo hi)⟩

lemma cross_eq (f g : Score Y) (a t b z : ℝ) :
    b * (hf.lens s z).rank - (hf.lens s z).cross f g a t b =
      r.W * s.deficit (C s) f g a t b z := by
  rw [Lens.rank, Lens.cross, mul_left_comm, ← mul_sub]
  rw [Stage.deficit, ← mul_div_assoc,mul_div_right_comm]
  rfl

open scoped BigOperators

lemma cross {f g : Score X} {a t b : ℝ} (ha : a ≤ t) (hb : t ≤ b)
    (f' : Score.const a ≤ f ∧ f ≤ Score.const b) (g' : Score.const a ≤ g ∧ g ≤ Score.const b) :
    ∃ fee : Stage r → ℝ, (∀ s, 0 ≤ fee s) ∧ 𝔼 s, fee s ≤ r.searchErr ∧
      ∀ s z, |z| ≤ log r.L →
        (hf.lens s z).cross (G f) (G g) a t b ≤ (f ⊔ g).trace +
          (b * ((hf.lens s z).rank - r.W) + r.W * ((1+|a|+|b|)*fee s)) := by
  obtain ⟨p,n,m,c⟩ := hf.search.cross_lb ha hb f' g'
  refine ⟨p,n,m,fun s z hz => ?_⟩
  have h := mul_le_mul_of_nonneg_left (c s hz) hf.W_pos.le
  rw [← hf.cross_eq, mul_sub,mul_sub,mul_div_cancel₀ _ hf.W_pos.ne'] at h
  linear_combination h

end Focus
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Move
