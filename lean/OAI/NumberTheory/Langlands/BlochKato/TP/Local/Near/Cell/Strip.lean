module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near.Cell.Interval

/-!
# Strip induction for periodic short bands
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near.Cell

open Real

variable {ℓ a b : ℝ}

def freq (ℓ : ℝ) (k : ℤ) (t : ℝ) : ℝ :=
  exp (k*ℓ - t)

def Hit (i : Cell ℓ) (a b : ℝ) (k : ℤ) : Prop :=
  ∀ t ∈ i.band, freq ℓ k t ∈ Set.Ioc a b

def Miss (i : Cell ℓ) (a b : ℝ) : Prop :=
  ∀ t ∈ i.band, ∀ k, freq ℓ k t ∉ Set.Ioc a b

lemma Hit.mono {i j : Cell ℓ} {k : ℤ} (h : i.Hit a b k) (e : j ≤ i) :
    j.Hit a b k :=
  fun t ht => h t ⟨e.1.trans ht.1, ht.2.trans_le e.2⟩

/-- Subdivide a cell into pieces each entirely meeting the band
at one frequency index, or missing it. The total width of the hits
is at most twice the logarithmic width of the band. -/
lemma strip_aux (ha : 0 < a) (ab : a ≤ b) (P : Cell ℓ → ℝ → Prop)
    (join : ∀ ⦃i j k c d⦄, Join i j k → P i c → P j d → P k (c+d))
    (miss : ∀ i, i.Miss a b → P i 0)
    (hit : ∀ i k, i.Hit a b k → P i i.width)
    (i : Cell ℓ) : ∃ c ≤ 2*(log b - log a), P i c := by
  have pos : 0 < ℓ := i.low.trans_lt (i.pos.trans_le i.high)
  have nn := sub_nonneg.mpr (log_le_log ha ab)
  have mem (t) (k : ℤ) : freq ℓ k t ∈ Set.Ioc a b ↔
      ↑k*ℓ - log b ≤ t ∧ t < ↑k*ℓ - log a := by
    rw [freq, Set.mem_Ioc, ← log_lt_iff_lt_exp ha, ← le_log_iff_exp_le (ha.trans_le ab)]
    constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
  have left (k : ℤ) (j : Cell ℓ)
      (kl : ↑k*ℓ - log a - ℓ ≤ j.lo) (r : j.hi ≤ ↑k*ℓ - log b) : P j 0 := by
    apply miss
    rintro t ⟨l,h⟩ m w
    obtain ⟨u,v⟩ := (mem ..).mp w
    rcases lt_or_ge m k with e|e
    · have : (m:ℝ) + 1 ≤ k := by exact_mod_cast e
      linarith [mul_le_mul_of_nonneg_right this pos.le]
    · have : (k:ℝ) ≤ m := by exact_mod_cast e
      linarith [mul_le_mul_of_nonneg_right this pos.le]
  have right (k : ℤ) (j : Cell ℓ)
      (l : ↑k*ℓ - log b ≤ j.lo) (r : j.hi ≤ ↑k*ℓ - log a) :
      ∃ c ≤ log b - log a, P j c :=
    ⟨_, by unfold width; linarith, hit j k fun t h =>
      (mem ..).mpr ⟨l.trans h.1,h.2.trans_le r⟩⟩
  have main (k : ℤ) (j : Cell ℓ)
      (l : ↑k*ℓ - log a - ℓ ≤ j.lo) (r : j.hi ≤ ↑k*ℓ - log a) :
      ∃ c ≤ log b - log a, P j c := by
    rcases le_or_gt j.hi (↑k*ℓ - log b) with h|h
    · exact ⟨_,nn,left k j l h⟩
    rcases lt_or_ge j.lo (↑k*ℓ - log b) with v|v
    · let u : Cell ℓ := ⟨_,_,j.low,v,h.le.trans j.high⟩
      let w : Cell ℓ := ⟨_,_,j.low.trans v.le,h,j.high⟩
      obtain ⟨c,hc,hw⟩ := right k w le_rfl r
      exact ⟨_,(zero_add _).trans_le hc,
        join (show Join u w j from ⟨rfl,rfl,rfl⟩) (left k u l le_rfl) hw⟩
    · exact right k j v r
  let k := ⌊(log a + i.lo) / ℓ⌋ + 1
  have kl : ↑k*ℓ - log a - ℓ ≤ i.lo := by
    unfold k; push_cast
    linarith [(le_div_iff₀ pos).mp (Int.floor_le ((log a + i.lo)/ℓ))]
  have kr : i.lo < ↑k*ℓ - log a := by
    unfold k; push_cast
    linarith [(div_lt_iff₀ pos).mp (Int.lt_floor_add_one ((log a + i.lo)/ℓ))]
  rcases le_or_gt i.hi (↑k*ℓ - log a) with h|h
  · obtain ⟨c,hc,r⟩ := main k i kl h
    exact ⟨_,by linarith,r⟩
  · let u : Cell ℓ := ⟨_,_,i.low,kr,h.le.trans i.high⟩
    let w : Cell ℓ := ⟨_,_,i.low.trans kr.le,h,i.high⟩
    obtain ⟨c,hc,h₁⟩ := main k u kl le_rfl
    obtain ⟨d,hd,h₂⟩ := main (k+1) w (by dsimp [w]; push_cast; linarith)
      (by dsimp [w]; push_cast; linarith [i.high,i.low])
    exact ⟨_,by linarith,join (show Join u w i from ⟨rfl,rfl,rfl⟩) h₁ h₂⟩

lemma strip (ha : 0 < a) (ab : a ≤ b) (P : Cell ℓ → Prop)
    (join : ∀ ⦃i j k⦄, Join i j k → P i → P j → P k)
    (miss : ∀ i, i.Miss a b → P i)
    (hit : ∀ i k, i.Hit a b k → P i)
    (i : Cell ℓ) : P i :=
  (strip_aux ha ab (fun i _ => P i) (fun _ _ _ _ _ h => join h) miss hit i).choose_spec.2

lemma Adds.strip {f : Cell ℓ → ℝ} (add : Adds f)
    (ha : 0 < a) (ab : a ≤ b) {C : ℝ} (nn : 0 ≤ C)
    (miss : ∀ i, i.Miss a b → f i ≤ 0)
    (hit : ∀ i k, i.Hit a b k → f i ≤ i.width * C)
    (i) : f i ≤ 2*(log b - log a)*C := by
  obtain ⟨c,h,r⟩ := strip_aux ha ab (fun i w => f i ≤ w*C)
    (fun _ _ _ _ _ e h k => by rw [add e, add_mul]; exact add_le_add h k)
    (by simpa) hit i
  exact r.trans (mul_le_mul_of_nonneg_right h nn)

/-- A finite witness for `Cell.subdiv`. -/
lemma finite_subdiv {δ : ℝ} (pos : 0 < δ) (i : Cell ℓ) :
    ∃ s : Finset (Cell ℓ), (∀ j ∈ s, j.width < δ) ∧
      ∀ P : Cell ℓ → Prop, (∀ ⦃u v w⦄, Join u v w → P u → P v → P w) →
        (∀ j ∈ s, P j) → P i := by
  classical
  induction i using Cell.subdiv pos with
  | step i j k h l r =>
    obtain ⟨s,h₁,l⟩ := l
    obtain ⟨t,h₂,r⟩ := r
    refine ⟨s ∪ t, ?_, fun P f g =>
      f h (l P f fun j hj => g j (Finset.mem_union_left _ hj))
        (r P f fun j hj => g j (Finset.mem_union_right _ hj))⟩
    intro i hi
    exact (Finset.mem_union.mp hi).elim (h₁ i) (h₂ i)
  | small i w =>
    exact ⟨{i}, by simpa, fun _ _ g => g i (Finset.mem_singleton_self i)⟩

lemma fixed_hit (hℓ : 0 < ℓ) {ρ : ℝ} (hρ : 1 < ρ) :
    ∃ s : Finset (Cell ℓ), ∀ c, 0 < c → ∃ j ∈ s, ∃ k, Hit j c (ρ*c) k := by
  obtain ⟨s,h⟩ := fixed_cells hℓ (log_pos hρ)
  refine ⟨s, fun c hc => ?_⟩
  obtain ⟨j,hj,k,u,v⟩ := h (log c)
  refine ⟨j,hj,k,?_⟩
  rintro t ⟨l,r⟩
  have hρ' : 0 < ρ := by linarith
  rw [freq, Set.mem_Ioc, ← log_lt_iff_lt_exp hc, ← le_log_iff_exp_le (mul_pos hρ' hc),
    log_mul hρ'.ne' hc.ne']
  constructor <;> linarith

lemma Adds.linear_strip {f : Cell ℓ → ℝ} (add : Adds f) (hℓ : 0 < ℓ)
    (ab : a ≤ b) {C : ℝ} (nn : 0 ≤ C)
    (bound : ∀ i, f i ≤ i.width * (b * C))
    (miss : ∀ i, i.Miss a b → f i ≤ 0) :
    f (full hℓ) ≤ (b-a) * ((2*ℓ+4)*C) := by
  rcases le_or_gt (2*a) b with h|h
  · calc
      _ ≤ _ := bound _
      _ ≤ ℓ * ((2*(b-a))*C) := by
        simp only [width, full, sub_zero]
        gcongr
        linarith
      _ = (b-a) * ((2*ℓ)*C) := by ring
      _ ≤ _ := by gcongr; linarith
  have ap : 0 < a := by linarith
  have bp := ap.trans_le ab
  have small : (log b - log a) * a ≤ b-a := by
    rw [← le_div_iff₀ ap, sub_div, div_self ap.ne', ← log_div bp.ne' ap.ne']
    exact log_le_sub_one_of_pos (by positivity)
  calc
    _ ≤ _ := add.strip ap ab (mul_nonneg bp.le nn) miss (fun i _ _ => bound i) _
    _ ≤ 2*(log b - log a)*(2*a*C) := by
      have := sub_nonneg.mpr (log_le_log ap ab)
      gcongr
    _ = ((log b - log a)*a) * (4*C) := by ring
    _ ≤ _ := by gcongr; linarith

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near.Cell
