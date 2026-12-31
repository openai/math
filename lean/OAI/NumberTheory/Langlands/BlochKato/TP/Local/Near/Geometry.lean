module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near.Cell.Strip
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Gap
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Badge
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.SeamMass
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.Plateau

/-!
# Geometric packing by short sash seams

In the lower length bound comparing two time windows with one leaf slot,
we fit a leaf of controlled mass inside the matching delays.
The sash convention measures heights in x (root) units.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near

open Local Studio

open Real
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {p : ℕ} [Fact p.Prime]
variable {I J : Gap p} {l h b : ℝ} {i : ℤ}

open Cell

lemma freq_eq_pow (k : ℤ) (t : ℝ) :
    freq (log p) k t = p^k * exp (-t) := by
  have hp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [freq, sub_eq_add_neg, exp_add, ← log_zpow, exp_log (zpow_pos hp _)]

lemma freq_ray (k : ℤ) (x : Ray p) :
    freq (log p) k x.t = p^k * x.h := freq_eq_pow ..

structure Fits (I J : Gap p) (i : ℤ) (l h : ℝ) : Prop where
  lo : I.hi-J.hi + i*log p < l
  hi : h < I.lo-J.lo + i*log p

namespace Fits
variable (f : Fits I J i l h)
include f
omit [Fact p.Prime]

lemma safe_of {d : ℝ} (hd : d ∈ Set.Icc l h) : d ∈ I.safe J i :=
  ⟨f.lo.trans_le hd.1, hd.2.trans_lt f.hi⟩

lemma aligned (J' : Gap p) : Aligned l h I J' i := by
  rintro j ⟨tx, hx, ty, hy, hz⟩
  exact (winding_unique hx.1 hx.2
    ⟨J'.low.trans hy.1, hy.2.trans J'.high⟩ (f.safe_of hz)).1

lemma outside {J' : Gap p} (e : J'.hi ≤ J.lo ∨ J.hi ≤ J'.lo) (j) :
    ¬ Could l h I J' j := by
  rintro ⟨tx, hx, ty, hy, hz⟩
  have w := (winding_unique hx.1 hx.2
    ⟨J'.low.trans hy.1, hy.2.trans J'.high⟩ (f.safe_of hz)).2
  rcases e with e|e
  · exact w.1.not_ge (hy.2.trans e)
  · exact w.2.not_ge (e.trans hy.1)

lemma piece {M : Type*} [AddMonoid M] (v : Gap p → M) (hl : 0 < log p)
    (add : ∀ u w k, u.Join w k → v k = v u + v w)
    (gap : ∀ j, (∀ k, ¬ Could l h I j k) → v j = 0) :
    v J = v (full hl) := by
  let x : Gap p := ⟨0,J.hi,le_rfl,J.low.trans_lt J.pos,J.high⟩
  trans v x
  · rcases J.low.eq_or_lt with e|e
    · exact congrArg v (Cell.ext e.symm rfl)
    · let y : Gap p := ⟨0,J.lo,le_rfl,e,J.pos.le.trans J.high⟩
      rw [add y J x ⟨rfl,rfl,rfl⟩, gap y (f.outside (.inl le_rfl)), zero_add]
  · rcases J.high.eq_or_lt with e|e
    · exact congrArg v (Cell.ext rfl e)
    · let y : Gap p := ⟨J.hi,_,J.low.trans J.pos.le,e,le_rfl⟩
      rw [add x y (full hl) ⟨rfl,rfl,rfl⟩, gap y (f.outside (.inr le_rfl)), add_zero]

end Fits

variable (K)

private lemma flipped {m H : ℝ} (nn : 0 ≤ m) (pos : 0 < H)
    (rich : m < (h-l)*H) (short : h-l < log 2) :
    ∃ F : Seam K, F.Sash l h (exp (-l) * H) ∧ F.flip.mass = m := by
  obtain ⟨E,s,mass,u,v⟩ :=
    Seam.plateau_coarse K (a := -h) (b := -l) pos.le nn
      (by rw [show -l - -h = h-l by ring]; exact rich)
  have := pos_of_mul_pos_left (nn.trans_lt rich) pos.le
  have t : E.Sash (-h) (-l) H := {
    nonneg := s.nonneg
    lo_hi := by linarith
    thick := pos.le
    short := by linarith
    le := v
    span := fun z hz => Set.Ioo_subset_Icc_self (u z hz)
  }
  exact ⟨E.flip, by simpa only [neg_neg] using t.flip, by simpa⟩

omit [Fact p.Prime] in
lemma remote (i : ℤ) (slim : I.width < J.width) (m : ℝ) (nn : 0 ≤ m) :
    ∃ (F : Seam K) (l h b : ℝ), 0 < b ∧ F.Sash l h b ∧ Fits I J i l h ∧ F.flip.mass = m := by
  unfold Cell.width at slim
  have pos : 0 < log 2 := log_pos (by norm_num)
  obtain ⟨l,low,mid⟩ := exists_between (a₁ := I.hi-J.hi + i*log p)
    (a₂ := I.lo-J.lo + i*log p) (by linarith)
  obtain ⟨h,lt,up⟩ := exists_between (lt_min mid (show l < l + log 2 by linarith))
  obtain ⟨hi,short⟩ := lt_min_iff.mp up
  have d := sub_pos.mpr lt
  obtain ⟨H,big⟩ := exists_gt (m/(h-l))
  have bh := lt_of_le_of_lt (div_nonneg nn d.le) big
  obtain ⟨F,s,mass⟩ := flipped K nn bh ((div_lt_iff₀' d).mp big) (by linarith)
  exact ⟨F,_,_,_,by positivity,s,⟨low,hi⟩,mass⟩

private lemma shrink {a b H m : ℝ} (pos : 0 < H) (rich : m < (b-a)*H) :
    ∃ l h, a < l ∧ h < b ∧ m < (h-l)*H := by
  have r := (div_lt_iff₀ pos).mpr rich
  obtain ⟨l,ll,mr⟩ := exists_between (show a < b - m/H by linarith)
  obtain ⟨h,k,hb⟩ := exists_between (show l + m/H < b by linarith)
  exact ⟨l,h,ll,hb,(div_lt_iff₀ pos).mp (by linarith)⟩

omit [Fact p.Prime] in
lemma pack (k j : ℤ) {r : ℝ} (t : Thin r I J) :
    ∃ (F : Seam K) (l h b : ℝ), 0 < b ∧ b < r * freq (log p) k I.lo ∧
      F.Sash l h b ∧ Fits I J (j-k) l h ∧
      F.flip.mass = r^4 * freq (log p) j J.lo * J.width := by
  have jp := J.width_pos
  have ip := I.width_pos
  have rp := t.rpos
  have yp : 0 < freq (log p) j J.lo := exp_pos _
  have rich := t.fit (j-k) yp
  obtain ⟨l,h,ll,hh,lh⟩ := shrink (by positivity) rich
  have short : h-l < log 2 := by
    have y := (lt_min_iff.mp t.ylt).2
    have := min_le_right (log p) (log 2)
    unfold width at ip jp y
    linarith
  obtain ⟨F,s,mass⟩ := flipped K (by positivity) (by positivity) lh short
  exact ⟨F,l,h,_,by positivity,t.flip ll.le,s,⟨ll,hh⟩,mass⟩

variable {K} {k j : ℤ} {c : ℝ} {E F : Seam K}

/-- Thickness on all matched delays of a tile pair. -/
def Thick (E : Seam K) (c : ℝ) (k j : ℤ) (I J : Gap p) : Prop :=
  ∀ tx ∈ I.band, ∀ ty ∈ J.band, ∀ z,
    z.1.toAdd = tx - ty + ↑(j-k) * log p →
    c * freq (log p) k tx ≤ E z

omit [Fact p.Prime] [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

lemma Thick.mono (s : Thick E c k j I J) {I' J' : Gap p}
    (x : I' ≤ I) (y : J' ≤ J) :
    Thick E c k j I' J' :=
  fun tx u ty v =>
    s tx ⟨x.1.trans u.1, u.2.trans_le x.2⟩ ty ⟨y.1.trans v.1, v.2.trans_le y.2⟩

lemma Thick.le (s : Thick E 1 k j I J) (nn : 0 ≤ E)
    (f : F.Sash l h b) (low : b ≤ freq (log p) k I.lo)
    (fit : Fits I J (j-k) l h) :
    F ≤ E := by
  intro z
  by_cases hz : F z = 0
  · exact hz.trans_le (nn z)
  have w := safe_inner (le_refl _) I.pos.le (fit.safe_of (f.span z hz))
  have q := s I.lo ⟨le_rfl,I.pos⟩ _ ⟨w.1.le,w.2⟩ z (by ring)
  rw [one_mul] at q
  exact (f.le z).trans (low.trans q)

lemma Thick.scale (s : Thick E c k j I J) (pos : 0 < c) :
    Thick (c⁻¹ • E) 1 k j I J := by
  intro tx hx ty hy z hz
  rw [one_mul]
  exact (le_inv_mul_iff₀ pos).mpr (s tx hx ty hy z hz)

lemma thick_hit {a d A D : ℝ}
    (w : ∀ q ∈ Set.Ioc a d, ∀ q' ∈ Set.Ioc A D, ∀ z,
      z.1.toAdd = log (q'/q) → c*q ≤ E z)
    (x : Hit I a d k) (y : Hit J A D j) :
    Thick E c k j I J := by
  intro tx u ty v z hz
  apply w _ (x tx u) _ (y ty v)
  rw [freq, freq, ← exp_sub, log_exp, hz]
  push_cast
  ring

/-- If a plateau covers a leaf's range with margin, refine phases
to small cells; any pair meeting leaf support is covered throughout,
at a unique winding on the larger sash range. -/
lemma plateau_thick {l₀ h₀ L H : ℝ} (ll : l ≤ l₀) (hh : h₀ ≤ h)
    (short : h-l < log p) (left : L < l₀) (right : h₀ < H)
    (plateau : ∀ z, z.1.toAdd ∈ Set.Icc L H → b ≤ F z) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ I J : Gap p, I.width < δ → J.width < δ → ∀ i,
      Could l₀ h₀ I J i → Aligned l h I J i ∧
      ∀ k, (∀ t ∈ I.band, freq (log p) k t ≤ b) → Thick F 1 k (i+k) I J := by
  obtain ⟨δ,pos,w⟩ := exists_between (a₁ := (0:ℝ)) (a₂ :=
    min ((log p - (h-l))/2) (min ((l₀-L)/2) ((H-h₀)/2))) (by
      rw [lt_min_iff,lt_min_iff]; constructor <;> [linarith; constructor <;> linarith])
  rw [lt_min_iff,lt_min_iff] at w
  obtain ⟨d,a,c⟩ := w
  use δ,pos
  intro I J x y i v
  constructor
  · exact (v.mono ll hh le_rfl le_rfl).aligned (by linarith)
  intro k hb tx u ty t z hz
  rw [one_mul]
  apply (hb _ u).trans
  apply plateau
  rw [hz]
  unfold width at x y
  push_cast
  constructor <;> linarith [v.lo,v.hi,u.1,u.2,t.1,t.2]

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near
