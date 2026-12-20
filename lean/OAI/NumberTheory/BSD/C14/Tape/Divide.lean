module

public import OAI.NumberTheory.BSD.C14.Tape.Defs

/-! Elementary band binary subdivision and a rate comparison API for looms. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 100000
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Filter OrderDual
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen Topology

namespace OAI.NumberTheory.BSD.C14.Loom

namespace Divide

variable {B C D E L R : Box}

/-- Subband (box inclusion, equal thickness). -/
structure Sub (E B : Box) : Prop where
  le : E ≤ B
  height : E.h = B.h

theorem Sub.refl (B : Box) : Sub B B := ⟨le_rfl, rfl⟩

theorem Sub.trans (a : Sub D C) (b : Sub C B) : Sub D B :=
  ⟨a.le.trans b.le, a.height.trans b.height⟩

variable (d : Divide B C D)

include d

theorem left : Sub C B := ⟨d.le_left, d.h_left⟩
theorem right : Sub D B := ⟨d.le_right, d.h_right⟩
theorem apart : C.Apart D := Or.inl d.seam.le

theorem ell_add : C.band.ell + D.band.ell = B.band.ell := by
  rw [Band.ell, Band.ell, Band.ell, d.lo, d.hi, d.seam]
  abel

theorem m_add : C.m + D.m = B.m := by
  rw [Box.m, Box.m, Box.m, d.h_left, d.h_right, ← mul_add, d.ell_add]

theorem lo_lt : B.band.lo < C.band.hi := d.lo ▸ C.band.lt
theorem lt_hi : C.band.hi < B.band.hi := by rw [d.seam, ← d.hi]; exact D.band.lt

omit d in
theorem at_seam {s} (hl : B.band.lo < s) (hr : s < B.band.hi) :
    ∃ L R, Divide B L R ∧ L.band.hi = s := by
  let L : Box :=
    ⟨⟨B.band.lo, s, hl, (sub_le_sub hr.le le_rfl).trans B.band.short⟩, B.h, B.pos⟩
  let R : Box :=
    ⟨⟨s, B.band.hi, hr, (sub_le_sub le_rfl hl.le).trans B.band.short⟩, B.h, B.pos⟩
  exact ⟨L, R, ⟨⟨⟨le_rfl, hr.le⟩, le_rfl⟩, ⟨⟨hl.le, le_rfl⟩, le_rfl⟩,
    rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

theorem sub_left (h : E ≤ B) (hl : E.band.hi ≤ C.band.hi) : E ≤ C :=
  ⟨⟨d.lo.le.trans h.1.1, hl⟩, h.2.trans d.h_left.ge⟩

theorem sub_right (h : E ≤ B) (hr : C.band.hi ≤ E.band.lo) : E ≤ D :=
  ⟨⟨d.seam.ge.trans hr, h.1.2.trans d.hi.ge⟩, h.2.trans d.h_right.ge⟩

theorem restrict (h : E ≤ B) :
    E ≤ C ∨ E ≤ D ∨ ∃ L R, Divide E L R ∧ L ≤ C ∧ R ≤ D := by
  rcases le_or_gt E.band.hi C.band.hi with hl | hl
  · exact .inl (d.sub_left h hl)
  rcases le_or_gt C.band.hi E.band.lo with hr | hr
  · exact .inr (.inl (d.sub_right h hr))
  obtain ⟨L, R, e, s⟩ := at_seam hr hl
  exact .inr (.inr ⟨L, R, e, d.sub_left (e.le_left.trans h) s.le,
    d.sub_right (e.le_right.trans h) (s.ge.trans e.seam.le)⟩)

theorem extend (h : B ≤ E) : ∃ L R, Divide E L R ∧ C ≤ L ∧ D ≤ R := by
  obtain ⟨L, R, e, s⟩ := at_seam (h.1.1.trans_lt d.lo_lt) (d.lt_hi.trans_le h.1.2)
  exact ⟨L, R, e, e.sub_left (d.le_left.trans h) s.ge,
    e.sub_right (d.le_right.trans h) (s.le.trans d.seam.le)⟩

omit d

/-- Propagate downwards to any subband using binary subdivision. -/
theorem sub_induction (P : ∀ E, Sub E B → Prop)
    (top : P B (.refl B))
    (step : ∀ {E L R} (h : Sub E B) (d : Divide E L R), P E h →
      P L (d.left.trans h) ∧ P R (d.right.trans h))
    (E) (h : Sub E B) : P E h := by
  obtain ⟨R, hR, lo, hi, good⟩ :
      ∃ R, ∃ hR : Sub R B, R.band.lo = E.band.lo ∧ R.band.hi = B.band.hi ∧ P R hR := by
    rcases h.le.1.1.eq_or_lt with lo | lo
    · exact ⟨B, .refl _, lo, rfl, top⟩
    obtain ⟨L, R, d, s⟩ := at_seam lo (E.band.lt.trans_le h.le.1.2)
    exact ⟨R, d.right, d.seam.symm.trans s, d.hi, (step (.refl _) d top).2⟩
  rcases (h.le.1.2.trans hi.ge).eq_or_lt with hi | hi
  · have eqR : E = R := Box.ext (Band.ext lo.symm hi) (h.height.trans hR.height.symm)
    subst R; exact good
  obtain ⟨L, Q, d, s⟩ := at_seam (lo.trans_lt E.band.lt) hi
  have eqL : L = E := Box.ext (Band.ext (d.lo.trans lo) s) <|
    d.h_left.trans (hR.height.trans h.height.symm)
  subst L
  exact (step hR d good).1

/-- Induct by binary subdivision to sufficiently thin bands. -/
theorem thin_induction (P : ∀ E, Sub E B → Prop)
    (join : ∀ {E L R} (h : Sub E B) (d : Divide E L R),
      P L (d.left.trans h) → P R (d.right.trans h) → P E h)
    {δ : ℝ} (hδ : 0 < δ)
    (small : ∀ {E} (h : Sub E B), E.band.ell < δ → P E h) :
    P B (.refl B) := by
  suffices go : ∀ n : ℕ, ∀ {E} (h : Sub E B), E.band.ell < n * δ → P E h by
    obtain ⟨n, hn⟩ := exists_nat_gt (B.band.ell / δ)
    exact go n (.refl B) ((div_lt_iff₀ hδ).mp hn)
  intro n
  induction n with
  | zero =>
    intro E h e
    simp only [Nat.cast_zero, zero_mul] at e
    exact False.elim ((not_lt_of_ge E.band.ell_pos.le) e)
  | succ n ih =>
    intro E h e
    rcases n.eq_zero_or_pos with rfl | hn
    · exact small h (by simpa using e)
    obtain ⟨L, R, d, s⟩ := at_seam (left_lt_add_div_two.mpr E.band.lt)
      (add_div_two_lt_right.mpr E.band.lt)
    have e' : E.band.ell < 2 * n * δ :=
      e.trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast (show n+1 ≤ 2*n by omega)) hδ.le)
    unfold Band.ell at e'
    apply join h d
    · apply ih
      rw [Band.ell, d.lo, s]
      linarith only [e']
    · apply ih
      rw [Band.ell, d.hi, ← d.seam, s]
      linarith only [e']

/-- Induct by binary subdivision in absolute (not log) frequency thickness. -/
theorem freq_induction (P : ∀ E, Sub E B → Prop)
    (join : ∀ {E L R} (h : Sub E B) (d : Divide E L R),
      P L (d.left.trans h) → P R (d.right.trans h) → P E h)
    {δ : ℝ} (hδ : 0 < δ)
    (small : ∀ {E} (h : Sub E B), E.band.upper - E.band.lower < δ → P E h) :
    P B (.refl B) := by
  apply thin_induction P join (div_pos hδ B.band.upper_pos)
  intro E h e
  apply small h
  rw [← E.band.avg_mul_ell, mul_comm]
  exact (mul_le_mul_of_nonneg_left (E.band.avg_le_upper.trans (Band.upper_mono h.le.1))
    E.band.ell_pos.le).trans_lt ((lt_div_iff₀ B.band.upper_pos).mp e)

end Divide

/-- A certificate relating subband values to a total rate.

Think values = ranks on subbands; the total rate is frequency integrated
against these. This API allows signed linear combinations; all we need is
a uniform bound on the error approximating the rate restriction by lower
frequency times value, such that fine subdivision detects sign. -/
def Rated (B : Box) (f : ∀ E, Divide.Sub E B → ℝ) (r : ℝ) : Prop :=
  ∃ (R : ∀ E, Divide.Sub E B → ℝ) (M : ℝ), R B (.refl B) = r ∧ 0 ≤ M ∧
    (∀ {E L Q} (h : Divide.Sub E B) (d : Divide E L Q),
      R L (d.left.trans h) + R Q (d.right.trans h) = R E h) ∧
    (∀ E h, |R E h - E.band.lower * f E h| ≤ M * (E.band.upper - E.band.lower) * E.m)

namespace Rated

variable {B : Box} {f g : ∀ E, Divide.Sub E B → ℝ} {r s : ℝ}

theorem zero (B : Box) : Rated B (fun _ _ => 0) 0 :=
  ⟨fun _ _ => 0, 0, by simp⟩

theorem add (hf : Rated B f r) (hg : Rated B g s) :
    Rated B (fun E h => f E h + g E h) (r+s) := by
  obtain ⟨R, M, rfl, hM, hR, ef⟩ := hf
  obtain ⟨S, N, rfl, hN, hS, eg⟩ := hg
  refine ⟨fun E h => R E h + S E h, M+N, rfl, add_nonneg hM hN, ?_, ?_⟩
  · intro E L Q h d
    beta_reduce
    rw [← hR h d, ← hS h d]; abel
  · intro E h
    beta_reduce
    rw [mul_add, add_sub_add_comm, add_mul, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (ef E h) (eg E h))

theorem mul (hf : Rated B f r) (a : ℝ) :
    Rated B (fun E h => a * f E h) (a*r) := by
  obtain ⟨R, M, rfl, hM, hR, ef⟩ := hf
  refine ⟨fun E h => a * R E h, |a| * M, rfl, by positivity, ?_, ?_⟩
  · intro E L Q h d
    beta_reduce
    rw [← mul_add, hR h d]
  · intro E h
    beta_reduce
    rw [mul_left_comm E.band.lower a, ← mul_sub, abs_mul, mul_assoc |a| M, mul_assoc |a|]
    exact mul_le_mul_of_nonneg_left (ef E h) (abs_nonneg a)

theorem neg (hf : Rated B f r) : Rated B (fun E h => -f E h) (-r) := by
  simpa only [neg_one_mul] using hf.mul (-1)

theorem sub (hf : Rated B f r) (hg : Rated B g s) :
    Rated B (fun E h => f E h - g E h) (r-s) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem sum {ι : Type*} (a : Finset ι) {f : ι → (E : Box) → Divide.Sub E B → ℝ}
    {r : ι → ℝ} (h : ∀ i ∈ a, Rated B (f i) (r i)) :
    Rated B (fun E e => ∑ i ∈ a, f i E e) (∑ i ∈ a, r i) := by
  classical
  induction a using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero B
  | @insert i a hn ih =>
    simp_rw [Finset.sum_insert hn]
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))

theorem nonneg (hf : Rated B f r) (h : ∀ E e, 0 ≤ f E e) : 0 ≤ r := by
  obtain ⟨R, M, rfl, hM, hR, ef⟩ := hf
  have pos (δ : ℝ) (hδ : 0 < δ) : -(M * δ * B.m) ≤ R B (.refl B) := by
    apply Divide.freq_induction (fun E e => -(M * δ * E.m) ≤ R E e) _ hδ
    · intro E e he
      calc
        _ ≤ -(M * (E.band.upper - E.band.lower) * E.m) :=
          neg_le_neg (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he.le hM) E.m_pos.le)
        _ ≤ R E e - E.band.lower * f E e := (abs_le.mp (ef E e)).1
        _ ≤ R E e := sub_le_self _ (mul_nonneg E.band.lower_pos.le (h E e))
    · intro E L Q e d l q
      rw [← d.m_add, ← hR e d, mul_add, neg_add]
      exact add_le_add l q
  have t : Tendsto (fun δ => -(M * δ * B.m)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have idt : Tendsto (fun δ => δ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using ((idt.const_mul M).mul_const B.m).neg
  exact le_of_tendsto t (eventually_mem_nhdsWithin.mono pos)

theorem le (hf : Rated B f r) (hg : Rated B g s) (h : ∀ E e, f E e ≤ g E e) : r ≤ s :=
  sub_nonneg.mp ((hg.sub hf).nonneg fun E e => sub_nonneg.mpr (h E e))

theorem eq (hf : Rated B f r) (hg : Rated B g s) (h : ∀ E e, f E e = g E e) : r = s :=
  (hf.le hg fun E e => (h E e).le).antisymm (hg.le hf fun E e => (h E e).ge)

theorem congr (hf : Rated B f r) (h : ∀ E e, f E e = g E e) : Rated B g r := by
  have : f = g := by funext E e; exact h E e
  rwa [← this]

/-- A certificate from rates in their two-sided bounds. -/
theorem of_bounds (R : ∀ E, Divide.Sub E B → ℝ) (top : R B (.refl B) = r)
    (join : ∀ {E L Q} (h : Divide.Sub E B) (d : Divide E L Q),
      R L (d.left.trans h) + R Q (d.right.trans h) = R E h)
    {M : ℝ} (hM : 0 ≤ M) (bound : ∀ E e, f E e ≤ M * E.m)
    (lower : ∀ E e, E.band.lower * f E e ≤ R E e)
    (upper : ∀ E e, R E e ≤ E.band.upper * f E e) :
    Rated B f r := by
  refine ⟨R, M, top, hM, join, ?_⟩
  intro E e
  rw [abs_of_nonneg (sub_nonneg.mpr (lower E e))]
  calc
    _ ≤ (E.band.upper - E.band.lower) * f E e := by
      rw [sub_mul]
      exact sub_le_sub (upper E e) le_rfl
    _ ≤ (E.band.upper - E.band.lower) * (M * E.m) :=
      mul_le_mul_of_nonneg_left (bound E e) (sub_nonneg.mpr E.band.lower_lt_upper.le)
    _ = _ := by ring

theorem mass (B : Box) : Rated B (fun E _ => E.m) B.M := by
  apply of_bounds (fun E _ => E.M) rfl _ (M := 1) (by norm_num) (by simp)
    (fun E _ => by simpa only [mul_comm] using E.m_mul_lower)
    (fun E _ => by simpa only [mul_comm] using E.m_mul_upper)
  intro E L R _ d
  unfold Box.M Band.upper Band.lower
  rw [d.h_left, d.h_right, d.lo, d.hi, d.seam]
  ring

end Rated
end OAI.NumberTheory.BSD.C14.Loom
