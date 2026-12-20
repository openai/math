module
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Couple

open Filter Topology

def height (h : ℚ → ℝ) (t : ℚ) : ℝ := t * h t

def gap (h : ℚ → ℝ) (t : ℚ) : ℝ := t - height h t

structure Profile (h : ℚ → ℝ) : Prop where
  nonneg {t} : 0 < t → 0 ≤ h t
  le_one {t} : 0 < t → h t ≤ 1
  mono {s t} : 0 < s → s ≤ t → h s ≤ h t
  gap_mono {s t} : 0 < s → s ≤ t → gap h s ≤ gap h t

/-- One testing round. -/
structure Round where
  tests : Finset ℚ
  stress : ℚ
  err : ℝ
  pos {t} : t ∈ tests → 0 < t
  stress_pos : 0 < stress
  err_pos : 0 < err

def Round.Flat (r : Round) (h : ℚ → ℝ) : Prop :=
  ∀ ⦃s t d : ℚ⦄, 0 < d → t + 40*d = s → s ∈ r.tests → t ∈ r.tests →
    (height h s - (2 * height h (s-d) - height h (s-2*d))) * height h t ≤
      10 * (s : ℝ)^2 * r.err

variable {h : ℚ → ℝ}

namespace Profile

variable (hh : Profile h)
include hh

theorem height_nonneg {t} (ht : 0 < t) : 0 ≤ height h t :=
  mul_nonneg (by exact_mod_cast ht.le) (hh.nonneg ht)

theorem height_le {t} (ht : 0 < t) : height h t ≤ t :=
  mul_le_of_le_one_right (by exact_mod_cast ht.le) (hh.le_one ht)

theorem gap_nonneg {t} (ht : 0 < t) : 0 ≤ gap h t :=
  sub_nonneg.mpr (hh.height_le ht)

theorem height_mono {s t} (hs : 0 < s) (hst : s ≤ t) : height h s ≤ height h t :=
  mul_le_mul (by exact_mod_cast hst) (hh.mono hs hst) (hh.nonneg hs)
    (by exact_mod_cast hs.le.trans hst)

end Profile

private theorem convex_antitone (f : ℕ → ℝ) (B : ℝ) (hf : ∀ n, f n ≤ B)
    (hc : ∀ n, f (n+1) - f n ≤ f (n+2) - f (n+1)) :
    Antitone f := by
  have h : Monotone (fun n => f (n+1) - f n) := monotone_nat_of_le_succ hc
  apply antitone_nat_of_succ_le
  intro n
  by_contra! hn
  obtain ⟨k,hk⟩ := exists_nat_gt ((B-f n)/(f (n+1)-f n))
  rw [div_lt_iff₀ (sub_pos.mpr hn)] at hk
  suffices ∀ i : ℕ, (i : ℝ) * (f (n+1)-f n) ≤ f (n+i)-f n from
    (this k).not_gt ((sub_le_sub_right (hf (n+k)) _).trans_lt hk)
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    rw [← Nat.add_assoc, Nat.cast_succ, add_mul, one_mul]
    have h' := h (Nat.le_add_right n i)
    dsimp only at h'
    linarith only [ih, h']

private def FlatHeight (h : ℚ → ℝ) : Prop :=
  ∀ ⦃s t d : ℚ⦄, 0 < d → t + 40*d = s → 0 < t → 0 < height h t →
    height h s ≤ 2 * height h (s-d) - height h (s-2*d)

private theorem max_gap (hh : Profile h) (M : ℝ) (hM : ∀ t : ℚ, 0 < t → gap h t ≤ M)
    (hf : FlatHeight h)
    (t : ℚ) (ht : 0 < t) (ht' : 0 < height h t)
    (q : ℚ) (hq : 0 < q) :
    gap h q ≤ gap h t := by
  obtain ⟨d, hd0, hd⟩ := exists_rat_btwn (div_pos ht' (by norm_num : (0:ℝ) < 40))
  have hd' : 0 < d := by exact_mod_cast hd0
  have hdle : 40*d < t := by
    have hh' := hh.height_le ht
    have : 40*(d:ℝ) < t := by linarith only [hd, hh']
    exact_mod_cast this
  have hu : 0 < t - 40*d := sub_pos.mpr hdle
  have hu' : 0 < height h (t - 40*d) := by
    have hm := hh.gap_mono hu (sub_le_self t (by positivity))
    unfold gap at hm
    push_cast at hm
    linarith only [hd, hm]
  -- Along the progression with step d the gap increments are nondecreasing.
  let x (n : ℕ) := t + n*d
  have hx (n) : t ≤ x n := le_add_of_nonneg_right (by positivity)
  have ha : Antitone (fun n => gap h (x n)) := by
    refine convex_antitone _ M (fun n => hM _ (ht.trans_le (hx n))) ?_
    intro n
    have hx' := sub_le_sub_right (hx (n+2)) (40*d)
    have b := hf hd' (sub_add_cancel ..) (hu.trans_le hx')
      (hu'.trans_le (hh.height_mono hu hx'))
    have e₁ : x (n+2) - d = x (n+1) := by dsimp [x]; push_cast; ring
    have e₂ : x (n+2) - 2*d = x n := by dsimp [x]; push_cast; ring
    rw [e₁, e₂] at b
    unfold gap
    replace e₁ := congrArg (fun q : ℚ => (q:ℝ)) e₁
    replace e₂ := congrArg (fun q : ℚ => (q:ℝ)) e₂
    push_cast at e₁ e₂
    linarith only [b, e₁, e₂]
  obtain ⟨n, hn⟩ := exists_nat_gt ((q-t)/d)
  have hqx : q ≤ x n := sub_le_iff_le_add'.mp ((div_lt_iff₀ hd').mp hn).le
  simpa [x] using (hh.gap_mono hq hqx).trans (ha (Nat.zero_le n))

private theorem hinge (hh : Profile h) (M : ℝ) (hM : ∀ t : ℚ, 0 < t → gap h t ≤ M)
    (hf : FlatHeight h) :
    ∃ κ ≥ (0 : ℝ), ∀ t : ℚ, 0 < t → h t = max ((t:ℝ)-κ) 0 / t := by
  obtain ⟨q,hq⟩ := exists_rat_gt (max M 0)
  obtain ⟨hq,hq0⟩ := max_lt_iff.mp hq
  have hq' : 0 < q := by exact_mod_cast hq0
  have hq'' : 0 < height h q := by
    have hmq := hM q hq'
    unfold gap at hmq
    linarith only [hq, hmq]
  refine ⟨gap h q, hh.gap_nonneg hq', ?_⟩
  intro t ht
  have ht' := hh.height_nonneg ht
  rw [eq_div_iff (by exact_mod_cast ht.ne'), mul_comm]
  change height h t = _
  apply le_antisymm
  · rcases ht'.eq_or_lt with hz|hp
    · exact hz.symm.trans_le (le_max_right ..)
    · exact le_max_of_le_left (by
        have hle := max_gap hh M hM hf t ht hp q hq'
        unfold gap at *
        linarith only [hle])
  · exact max_le (by
      have hle := max_gap hh M hM hf q hq' hq'' t ht
      unfold gap at *
      linarith only [hle]) ht'

/-- Testing rounds becoming arbitrarily fine. -/
structure Refine (u : Filter ℕ) (r : ℕ → Round) : Prop where
  tests {t : ℚ} : 0 < t → ∀ᶠ i in u, t ∈ (r i).tests
  stress (t : ℚ) : ∀ᶠ i in u, t ≤ (r i).stress
  err : Tendsto (fun i => (r i).err) u (𝓝 0)

theorem exists_refine {u : Filter ℕ} (hu : u ≤ atTop) : ∃ r, Refine u r := by
  obtain ⟨f,hf⟩ := exists_surjective_nat ℚ
  let r (n : ℕ) : Round := {
    tests := ((Finset.range n).image f).filter (0 < ·)
    stress := n+1
    err := 1/((n:ℝ)+1)
    pos := fun h => (Finset.mem_filter.mp h).2
    stress_pos := by positivity
    err_pos := by positivity
  }
  refine ⟨r, ?_, ?_, tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hu⟩
  · intro t ht
    obtain ⟨n,rfl⟩ := hf t
    filter_upwards [(eventually_gt_atTop n).filter_mono hu] with i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi), ht⟩
  · intro t
    filter_upwards [(tendsto_natCast_atTop_atTop.mono_left hu).eventually (eventually_ge_atTop t)]
      with i hi
    exact hi.trans (le_add_of_nonneg_right zero_le_one)

/-- Limiting profile. -/
theorem tendsto_hinge {u : Ultrafilter ℕ} {r : ℕ → Round} (hr : Refine u r)
    {h : ℕ → ℚ → ℝ} (hp : ∀ i, Profile (h i))
    (hf : ∀ i, (r i).Flat (h i))
    (M : ℝ) (hM : ∀ i, gap (h i) (r i).stress ≤ M) :
    ∃ κ ≥ (0 : ℝ), ∀ t : ℚ, 0 < t →
      Tendsto (fun i => h i t) (u : Filter ℕ) (𝓝 (max ((t:ℝ)-κ) 0 / t)) := by
  have hconv (t : ℚ) : ∃ p ∈ Set.Icc (0:ℝ) 1, 0 < t →
      Tendsto (fun i => h i t) (u : Filter ℕ) (𝓝 p) := by
    by_cases ht : 0 < t
    · obtain ⟨p,hp',hl⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).ultrafilter_le_nhds
        (u.map (fun i => h i t)) (le_principal_iff.mpr (show ∀ᶠ i in (u : Filter ℕ),
          h i t ∈ Set.Icc 0 1 from
            .of_forall fun i => ⟨(hp i).nonneg ht, (hp i).le_one ht⟩))
      exact ⟨p,hp',fun _ => hl⟩
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, fun h => (ht h).elim⟩
  choose p hp0 lim using hconv
  have hl {t : ℚ} (ht : 0 < t) :
      Tendsto (fun i => height (h i) t) (u : Filter ℕ) (𝓝 (height p t)) :=
    tendsto_const_nhds.mul (lim t ht)
  have gl {t : ℚ} (ht : 0 < t) :
      Tendsto (fun i => gap (h i) t) (u : Filter ℕ) (𝓝 (gap p t)) :=
    tendsto_const_nhds.sub (hl ht)
  have pp : Profile p := {
    nonneg := fun _ => (hp0 _).1
    le_one := fun _ => (hp0 _).2
    mono := fun hs hst => le_of_tendsto_of_tendsto (lim _ hs) (lim _ (hs.trans_le hst))
      (.of_forall fun i => (hp i).mono hs hst)
    gap_mono := fun hs hst => le_of_tendsto_of_tendsto (gl hs) (gl (hs.trans_le hst))
      (.of_forall fun i => (hp i).gap_mono hs hst)
  }
  have gap_bd (t : ℚ) (ht : 0 < t) : gap p t ≤ M :=
    le_of_tendsto (gl ht) ((hr.stress t).mono fun i hi =>
      ((hp i).gap_mono ht hi).trans (hM i))
  have hf' : FlatHeight p := by
    intro s t d hd he ht ht'
    have hs : 0 < s := by rw [← he]; positivity
    have h₁ : 0 < s-d := by linarith only [he, ht, hd]
    have h₂ : 0 < s-2*d := by linarith only [he, ht, hd]
    apply sub_nonpos.mp
    apply nonpos_of_mul_nonpos_left _ ht'
    rw [← mul_zero (10 * (s : ℝ)^2)]
    exact le_of_tendsto_of_tendsto
      (((hl hs).sub (((hl h₁).const_mul 2).sub (hl h₂))).mul (hl ht))
      (hr.err.const_mul _)
      (((hr.tests hs).and (hr.tests ht)).mono fun i hi => hf i hd he hi.1 hi.2)
  obtain ⟨κ,hκ,hpκ⟩ := hinge pp M gap_bd hf'
  exact ⟨κ, hκ, fun t ht => by rw [← hpκ t ht]; exact lim t ht⟩

end OAI.NumberTheory.BSD.RADCOM.C05.Couple
