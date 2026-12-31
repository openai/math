module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near.Cell.Interval
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Light

/-!
# Band and delay arithmetic

Time sectors indexed by `Gap p` (half-open). Use the closed interval for
the possible-delay condition `Could`. The winding convention is
"D = t_x − t_y + i log p" for the delay x−y.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

abbrev Gap (p : ℕ) := Near.Cell (Real.log p)

namespace Near.Cell

open Real (exp)

variable {ℓ : ℝ} (I : Cell ℓ)

/-- Upper speed. -/
def fast : ℝ := exp (-I.lo)
def slow : ℝ := exp (-I.hi)

lemma fast_pos : 0 < I.fast := Real.exp_pos _
lemma slow_pos : 0 < I.slow := Real.exp_pos _
lemma slow_lt_fast : I.slow < I.fast := Real.exp_lt_exp.mpr (neg_lt_neg I.pos)
lemma fast_le_one : I.fast ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr I.low)

lemma fast_mono : Monotone (fast (ℓ := ℓ)) :=
  fun _ _ h => Real.exp_le_exp.mpr (neg_le_neg h.1)
lemma slow_anti : Antitone (slow (ℓ := ℓ)) :=
  fun _ _ h => Real.exp_le_exp.mpr (neg_le_neg h.2)

lemma speed_bounds {x : ℝ} (hx : x ∈ Set.Icc I.lo I.hi) :
    I.slow ≤ exp (-x) ∧ exp (-x) ≤ I.fast :=
  ⟨Real.exp_le_exp.mpr (neg_le_neg hx.2), Real.exp_le_exp.mpr (neg_le_neg hx.1)⟩

variable {p : ℕ} [Fact p.Prime]

def zone (I : Gap p) : Sector p := Sector.band I.lo I.hi

@[simp] lemma mem_zone {I : Gap p} {x : Ray p} :
    x ∈ I.zone ↔ I.lo ≤ x.t ∧ x.t < I.hi :=
  Sector.mem_band

lemma zone_mono : Monotone (zone (p := p)) := by
  intro I J h x hx
  exact mem_zone.mpr ⟨h.1.trans (mem_zone.mp hx).1, (mem_zone.mp hx).2.trans_le h.2⟩

lemma speed_mem {I : Gap p} {x : Ray p} (hx : x ∈ I.zone) :
    I.slow < x.h ∧ x.h ≤ I.fast :=
  ⟨Real.exp_lt_exp.mpr (neg_lt_neg (mem_zone.mp hx).2),
    Real.exp_le_exp.mpr (neg_le_neg (mem_zone.mp hx).1)⟩

lemma inv_le_slow (I : Gap p) : (p : ℝ)⁻¹ ≤ I.slow := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  simpa only [slow, Real.exp_neg, Real.exp_log hp] using
    Real.exp_le_exp.mpr (neg_le_neg I.high)

@[simp] lemma zone_full (h : 0 < Real.log p) : (full h).zone = ⊤ := by
  ext x
  simp [full, x.nonneg, x.lt]

lemma Join.zone_disjoint {I J K : Gap p} (h : Join I J K) :
    Disjoint I.zone J.zone := by
  intro L hl hr x hx
  exact ((mem_zone.mp (hl hx)).2.not_ge (h.mid.le.trans (mem_zone.mp (hr hx)).1)).elim

lemma Join.zone_eq {I J K : Gap p} (h : Join I J K) :
    K.zone = I.zone ⊔ J.zone := by
  refine le_antisymm ?_ (sup_le (zone_mono h.left_le) (zone_mono h.right_le))
  intro x hx
  rw [mem_zone, h.lo, h.hi] at hx
  rcases lt_or_ge x.t I.hi with hx'|hx'
  · exact Or.inl (mem_zone.mpr ⟨hx.1,hx'⟩)
  · exact Or.inr (mem_zone.mpr ⟨h.mid.ge.trans hx',hx.2⟩)

lemma Join.zone_ind {I J K : Gap p} (h : Join I J K) :
    K.zone.ind = I.zone.ind + J.zone.ind := by
  rw [h.zone_eq,Sector.ind_sup h.zone_disjoint]

end Near.Cell

namespace Slab

variable {p : ℕ} [Fact p.Prime] {F : GField} {s : Finset ℝ} (i : Slab p F s)

def gap : Gap p := ⟨i.lo, i.hi, i.lo_nonneg, i.lo_lt_hi, i.hi_le⟩

lemma tile_le_zone : i.tile ≤ i.gap.zone := by
  rw [tile_eq]
  exact inf_le_right

lemma gap_le {J : Gap p} (hl : J.lo ∈ s) (hh : J.hi ∈ s)
    (hmeet : i.gap.lo < J.hi) (hmeet' : J.lo < i.gap.hi) :
    i.gap ≤ J :=
  ⟨not_lt.mp fun h => hmeet'.not_ge (i.hi_le_of_mem _ hl h),
    i.hi_le_of_mem _ hh hmeet⟩

end Slab

open Near

variable {ℓ : ℝ}

/-- A possible winding through two closed time cells. -/
def Could (l h : ℝ) (I J : Cell ℓ) (i : ℤ) : Prop :=
  ∃ x ∈ Set.Icc I.lo I.hi, ∃ y ∈ Set.Icc J.lo J.hi, x - y + i*ℓ ∈ Set.Icc l h

def Aligned (l h : ℝ) (I J : Cell ℓ) (i : ℤ) : Prop :=
  ∀ j, Could l h I J j → j = i

variable {l h : ℝ} {I J : Cell ℓ} {i j : ℤ}

lemma Could.lo (hc : Could l h I J i) : l ≤ I.hi - J.lo + i*ℓ := by
  obtain ⟨x,hx,y,hy,hxy⟩ := hc
  linarith [hx.2,hy.1,hxy.1]

lemma Could.hi (hc : Could l h I J i) : I.lo - J.hi + i*ℓ ≤ h := by
  obtain ⟨x,hx,y,hy,hxy⟩ := hc
  linarith [hx.1,hy.2,hxy.2]

lemma could_iff (hl : l ≤ h) :
    Could l h I J i ↔ l ≤ I.hi - J.lo + i*ℓ ∧ I.lo - J.hi + i*ℓ ≤ h := by
  refine ⟨fun h => ⟨h.lo,h.hi⟩, ?_⟩
  rintro ⟨h₁,h₂⟩
  rcases le_total (I.lo - J.lo + i*ℓ) l with hx|hx
  · refine ⟨l + J.lo - i*ℓ,⟨by linarith,by linarith⟩,J.lo,
      ⟨le_rfl,J.pos.le⟩,by constructor <;> linarith⟩
  · refine ⟨I.lo,⟨le_rfl,I.pos.le⟩,?_⟩
    rcases le_total (I.lo - J.lo + i*ℓ) h with hy|hy
    · exact ⟨J.lo,⟨le_rfl,J.pos.le⟩,hx,hy⟩
    · refine ⟨I.lo + i*ℓ - h,⟨by linarith,by linarith⟩,by constructor <;> linarith⟩

lemma Could.aligned (hc : Could l h I J i) (hw : h-l + I.width + J.width < ℓ) :
    Aligned l h I J i := by
  have hℓ : 0 ≤ ℓ := I.low.trans (I.pos.le.trans I.high)
  unfold Cell.width at hw
  intro j hc'
  rcases lt_trichotomy j i with hj|hj|hj
  · have : (j:ℝ) + 1 ≤ i := by exact_mod_cast hj
    linarith [mul_le_mul_of_nonneg_right this hℓ, hc'.lo, hc.hi]
  · exact hj
  · have : (i:ℝ) + 1 ≤ j := by exact_mod_cast hj
    linarith [mul_le_mul_of_nonneg_right this hℓ, hc.lo, hc'.hi]

lemma exists_aligned (hw : h-l + I.width + J.width < ℓ) :
    ∃ i, Aligned l h I J i := by
  by_cases hc : ∃ i, Could l h I J i
  · obtain ⟨i,hc⟩ := hc
    exact ⟨i,hc.aligned hw⟩
  · exact ⟨0, fun j hj => (hc ⟨j,hj⟩).elim⟩

variable {l' h' : ℝ} {I' J' : Cell ℓ}

lemma Could.mono (hc : Could l h I J i) (hl : l' ≤ l) (hh : h ≤ h')
    (hx : I ≤ I') (hy : J ≤ J') :
    Could l' h' I' J' i := by
  obtain ⟨x,hx',y,hy',hxy⟩ := hc
  exact ⟨x,Set.Icc_subset_Icc hx.1 hx.2 hx',y,Set.Icc_subset_Icc hy.1 hy.2 hy',
    Set.Icc_subset_Icc hl hh hxy⟩

lemma Aligned.mono (ha : Aligned l h I J i) (hl : l ≤ l') (hh : h' ≤ h)
    (hx : I' ≤ I) (hy : J' ≤ J) :
    Aligned l' h' I' J' i :=
  fun j hc => ha j (hc.mono hl hh hx hy)

lemma Could.flip (hc : Could l h I J i) :
    Could (-h) (-l) J I (-i) := by
  obtain ⟨x,hx,y,hy,hxy⟩ := hc
  refine ⟨y,hy,x,hx,?_⟩
  rw [Int.cast_neg]
  constructor
  · linarith [hxy.2]
  · linarith [hxy.1]

lemma Aligned.flip (ha : Aligned l h I J i) :
    Aligned (-h) (-l) J I (-i) := by
  intro j hc
  rw [← ha (-j) (by simpa using hc.flip), neg_neg]

open Real (exp)

lemma could_speed {p : ℕ} [Fact p.Prime] {I J : Gap p} (hl : l ≤ h) :
    Could l h I J i ↔ exp l * I.slow ≤ (p:ℝ)^i * J.fast ∧
      (p:ℝ)^i * J.slow ≤ exp h * I.fast := by
  have hp : (p:ℝ)^i = exp (i * Real.log p) := by
    rw [← Real.log_zpow,
      Real.exp_log (zpow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) i)]
  rw [hp]
  simp only [Cell.slow,Cell.fast,← Real.exp_add,Real.exp_le_exp,could_iff hl]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

end OAI.NumberTheory.Langlands.BlochKato.TP.Local
