module

public import OAI.CategoryTheory.Langlands.Witness.Neighborhood
import Mathlib.Tactic.Positivity

/-!
# Exponential separation through lists

Consider families of cuts indexed by a compact space (eventually: action of
a compact group on cuts). Suppose the families are closed under tensoring and
jointly separate points. Then, by repeated tensoring, we can amplify separation.
Specifically, for disjoint compact sets, we can make *all* budgeted spans from
one set have exponentially little overlap with *all* budgeted spans from the other,
relative to single-cut mass, while all budgeted spans cost only subexponential
factors over single cuts; and this works simultaneously for finitely many pairs.

This packages both local amplification by tensor powers and global amplification
by combining families, so we don't need to start with a single faithful cut or
track budget changes when splitting tensor powers into blocks.
-/

@[expose] public section

noncomputable section

namespace OAI.CategoryTheory.Langlands.Witness

open NumberTheory.Langlands

open Set Filter
open scoped Topology

universe u

/-- Abstract system of probes of `G`, separating points and closed under tensoring,
indexed by `I`. We don't need tensor coherence for separation estimates.
Here `x i : G → L i` is the family of cuts of probe `i`, continuous and
of fixed positive mass `p i`. -/
structure Family (G : Type*) [TopologicalSpace G]
    {I : Type*} (L : I → Type*) [∀ i, Lattice (L i)] [∀ i, BoundedOrder (L i)] [∀ i, Ranked (L i)]
    where
  rk_bot (i) : rk (⊥ : L i) = 0
  p : I → ℝ
  pos (i) : 0 < p i
  x : (i : I) → G → L i
  rk_x (i a) : rk (x i a) = p i
  mix : I → I → I
  pair (i j) : IndepPair (L i) (L j) (L (mix i j))
  p_mix (i j) : p (mix i j) = p i * p j
  x_mix (i j a) : x (mix i j) a = (pair i j).rect (x i a) (x j a)
  unit : I
  p_unit : p unit = 1
  x_unit (a) : x unit a = ⊤
  top_unit : rk (⊤ : L unit) = 1
  detect {a b : G} : a ≠ b → ∃ i, rk (x i a ⊓ x i b) < p i
  tendsto (i a) : Tendsto (fun b => gap (x i b) (x i a)) (𝓝 a) (𝓝 0)

namespace Family

variable {G I : Type*} [TopologicalSpace G]
  {L : I → Type u} [∀ i, Lattice (L i)] [∀ i, BoundedOrder (L i)] [∀ i, Ranked (L i)]
  (F : Family G L)

include F in
theorem nonneg {i} (y : L i) : 0 ≤ rk y := F.rk_bot i ▸ rk_mono bot_le

/-- All budgeted spans bounded by `B`. -/
def Cost (n : ℕ) (i : I) (B : ℝ) : Prop :=
  ∀ t : Finset G, t.card ≤ 3 ^ n → rk (t.sup (F.x i)) ≤ B

/-- A thin sequence costs subexponential factors on budgeted spans. -/
def Thin (s : ℕ → I) : Prop :=
  ∀ r : ℝ, 1 < r → ∀ᶠ n in atTop, F.Cost n (s n) (r ^ n * F.p (s n))

/-- Exponential separation. -/
def Sep (s : ℕ → I) (A B : Set G) : Prop :=
  ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ᶠ n in atTop,
    SmallOverlap n (F.x (s n)) A B (r ^ n * F.p (s n))

theorem thin_unit : F.Thin (fun _ => F.unit) := by
  refine fun r hr => Eventually.of_forall fun n t _ => (rk_mono le_top).trans ?_
  rw [F.top_unit, F.p_unit, mul_one]
  exact one_le_pow₀ hr.le

def power (i : I) : ℕ → I
  | 0 => F.unit
  | n+1 => F.mix (power i n) i

theorem p_power (i n) : F.p (F.power i n) = F.p i ^ n := by
  induction n with
  | zero => simpa only [power, pow_zero] using F.p_unit
  | succ n ih => rw [power, p_mix, ih, pow_succ]

theorem model_power (i n) : Model (F.x i) n (F.x (F.power i n)) := by
  induction n with
  | zero =>
    rw [power, funext F.x_unit]
    exact .zero _ F.top_unit (F.rk_bot _)
  | succ n ih =>
    rw [power, funext (F.x_mix _ _)]
    exact .succ _ ih (F.rk_bot _) (F.rk_bot _)

theorem thin_power [CompactSpace G] (i) : F.Thin (F.power i) := by
  intro r hr
  have hp := F.pos i
  have hpr : F.p i < r * F.p i := lt_mul_of_one_lt_left hp hr
  filter_upwards [thin_model.{u} (F.x i) (F.rk_bot i) (F.tendsto i) hp.le hpr
    (fun c => (F.rk_x i c).le)] with n hn
  rw [F.p_power, ← mul_pow]
  exact hn (F.rk_bot _) _ (F.model_power i n)

theorem sep_power {a b : G} (h : a ≠ b) :
    ∃ U ∈ 𝓝 a, ∃ V ∈ 𝓝 b, ∃ i, F.Sep (F.power i) U V := by
  obtain ⟨i, hi⟩ := F.detect h
  obtain ⟨r, hr, hr'⟩ := exists_between hi
  obtain ⟨U, hU, V, hV, hh⟩ := local_pair.{u} (F.x i) (F.rk_bot i) (F.tendsto i) a b hr
  have hr0 := (F.nonneg _).trans_lt hr
  have hp := F.pos i
  refine ⟨U, hU, V, hV, i, r / F.p i, div_pos hr0 hp, (div_lt_one hp).mpr hr', ?_⟩
  filter_upwards [hh] with n hn
  rw [F.p_power, ← mul_pow, div_mul_cancel₀ _ hp.ne']
  exact hn _ (F.model_power i n)

theorem span_mix (i j : I) (t : Finset G) :
    t.sup (F.x (F.mix i j)) ≤ (F.pair i j).rect (t.sup (F.x i)) (t.sup (F.x j)) := by
  refine Finset.sup_le fun a ha => ?_
  rw [F.x_mix]
  exact (F.pair i j).rect_mono (Finset.le_sup ha) (Finset.le_sup ha)

variable {F} {s t : ℕ → I} {A B C D : Set G}

theorem Thin.mix (hs : F.Thin s) (ht : F.Thin t) :
    F.Thin (fun n => F.mix (s n) (t n)) := by
  intro r hr
  obtain ⟨p, hp, hpr⟩ := exists_between hr
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  filter_upwards [hs p hp, ht (r / p) ((one_lt_div hp0).mpr hpr)] with n h₁ h₂
  intro l hl
  refine (rk_mono (F.span_mix ..)).trans ?_
  rw [IndepPair.rk_rect, F.p_mix]
  refine (mul_le_mul (h₁ l hl) (h₂ l hl) (F.nonneg _) ((F.nonneg _).trans (h₁ l hl))).trans ?_
  rw [mul_mul_mul_comm, ← mul_pow, mul_div_cancel₀ _ hp0.ne']

theorem Sep.mono (h : F.Sep s A B) (h₁ : C ⊆ A) (h₂ : D ⊆ B) :
    F.Sep s C D := by
  obtain ⟨r, hr, hr', hh⟩ := h
  exact ⟨r, hr, hr', hh.mono fun _ hn _ _ ha hb => hn _ _ (ha.trans h₁) (hb.trans h₂)⟩

theorem Sep.symm (h : F.Sep s A B) : F.Sep s B A := by
  obtain ⟨r, hr, hr', hh⟩ := h
  refine ⟨r, hr, hr', hh.mono fun _ hn _ _ ha hb hc hd => ?_⟩
  rw [inf_comm]
  exact hn _ _ hb ha hd hc

theorem sep_empty : F.Sep s ∅ B := by
  refine ⟨1/2, by norm_num, by norm_num, Eventually.of_forall ?_⟩
  intro n a b ha _ _ _
  simp at ha
  rw [ha, Finset.sup_empty, bot_inf_eq, F.rk_bot]
  have := F.pos (s n)
  positivity

theorem overlap_mix {n : ℕ} {i j : I} {e₁ e₂ b₁ b₂ : ℝ}
    (hc₁ : F.Cost n i b₁) (hc₂ : F.Cost n j b₂)
    (h₁ : SmallOverlap n (F.x i) B A e₁)
    (h₂ : SmallOverlap n (F.x j) B C e₂) :
    SmallOverlap n (F.x (F.mix i j)) B (A ∪ C) (e₁ * b₂ + b₁ * e₂) := by
  classical
  let P := F.pair i j
  intro l k hl hk hcl hck
  obtain ⟨r, q, hr, hq, hcr, hcq, he⟩ := split_union k hk
  have hk' : k.sup (F.x (F.mix i j)) ≤ P.left (r.sup (F.x i)) ⊔ P.right (q.sup (F.x j)) := by
    rw [← he, Finset.sup_union]
    exact sup_le_sup ((F.span_mix ..).trans inf_le_left) ((F.span_mix ..).trans inf_le_right)
  refine (rk_mono (inf_le_inf (F.span_mix ..) hk')).trans ?_
  rw [P.rect_inf_stripe]
  refine (le_add_of_nonneg_right (F.nonneg _)).trans ((rk_sup_add_rk_inf ..).le.trans ?_)
  rw [P.rk_rect, P.rk_rect]
  have h₁' := h₁ _ _ hl hr hcl (hcr.trans hck)
  have h₂' := h₂ _ _ hl hq hcl (hcq.trans hck)
  exact add_le_add
    (mul_le_mul h₁' (hc₂ _ hcl) (F.nonneg _) ((F.nonneg _).trans h₁'))
    (mul_le_mul (hc₁ _ hcl) h₂' (F.nonneg _) ((F.nonneg _).trans (hc₁ _ hcl)))

/-- Separation from a common set can be boosted to separation of
the union from the common set, by tensoring. -/
theorem sep_mix (hs : F.Thin s) (ht : F.Thin t)
    (h₁ : F.Sep s B A) (h₂ : F.Sep t B C) :
    F.Sep (fun n => F.mix (s n) (t n)) B (A ∪ C) := by
  obtain ⟨a, ha, ha', ha''⟩ := h₁
  obtain ⟨b, hb, hb', hb''⟩ := h₂
  obtain ⟨d, hd, hd'⟩ := exists_between (max_lt ha' hb')
  obtain ⟨r, hdr, hr⟩ := exists_between hd'
  obtain ⟨had, hbd⟩ := max_lt_iff.mp hd
  have hd0 := ha.trans had
  refine ⟨r, hd0.trans hdr, hr, ?_⟩
  filter_upwards [hs (d / b) ((one_lt_div hb).mpr hbd),
    ht (d / a) ((one_lt_div ha).mpr had), ha'', hb'',
    eventually_pow hd0.le hdr 2] with n hc₁ hc₂ he₁ he₂ he
  intro l k hl hk hcl hck
  refine (overlap_mix hc₁ hc₂ he₁ he₂ l k hl hk hcl hck).trans ?_
  rw [mul_mul_mul_comm, ← mul_pow, mul_div_cancel₀ _ ha.ne',
    mul_mul_mul_comm ((d/b)^n), ← mul_pow, div_mul_cancel₀ _ hb.ne',
    ← add_mul, ← two_mul, F.p_mix]
  exact mul_le_mul_of_nonneg_right he (mul_nonneg (F.pos _).le (F.pos _).le)

theorem sep_mix_left (hs : F.Thin s) (ht : F.Thin t) (h : F.Sep s A B) :
    F.Sep (fun n => F.mix (s n) (t n)) A B := by
  simpa using sep_mix hs ht h sep_empty.symm

theorem sep_mix_right (hs : F.Thin s) (ht : F.Thin t) (h : F.Sep t A B) :
    F.Sep (fun n => F.mix (s n) (t n)) A B := by
  simpa using sep_mix hs ht sep_empty.symm h

variable (F)

theorem exists_sep [CompactSpace G] (hA : IsCompact A) (hB : IsCompact B)
    (h : Disjoint A B) : ∃ s, F.Thin s ∧ F.Sep s A B := by
  apply hA.induction_on (p := fun D => ∃ s, F.Thin s ∧ F.Sep s D B)
  · exact ⟨_, F.thin_unit, sep_empty⟩
  · rintro U V huv ⟨s, hs, hh⟩
    exact ⟨s, hs, hh.mono huv Subset.rfl⟩
  · rintro U V ⟨s, hs, hs'⟩ ⟨t, ht, ht'⟩
    exact ⟨_, hs.mix ht, (sep_mix hs ht hs'.symm ht'.symm).symm⟩
  intro a ha
  apply hB.induction_on (p := fun D => ∃ U ∈ 𝓝[A] a, ∃ s, F.Thin s ∧ F.Sep s U D)
  · exact ⟨univ, univ_mem, _, F.thin_unit, sep_empty.symm⟩
  · rintro C D hcd ⟨U, hU, s, hs, hh⟩
    exact ⟨U, hU, s, hs, hh.mono Subset.rfl hcd⟩
  · rintro C D ⟨U, hU, s, hs, hs'⟩ ⟨V, hV, t, ht, ht'⟩
    exact ⟨U ∩ V, inter_mem hU hV, _, hs.mix ht, sep_mix hs ht
      (hs'.mono inter_subset_left Subset.rfl) (ht'.mono inter_subset_right Subset.rfl)⟩
  intro b hb
  obtain ⟨U, hU, V, hV, i, hi⟩ := F.sep_power (h.ne_of_mem ha hb)
  exact ⟨V, nhdsWithin_le_nhds hV, U, nhdsWithin_le_nhds hU, _, F.thin_power i, hi⟩

/-- Simultaneous separation theorem. -/
theorem exists_simultaneous [CompactSpace G] {ι : Type*} [Finite ι] (A B : ι → Set G)
    (hA : ∀ i, IsCompact (A i)) (hB : ∀ i, IsCompact (B i)) (h : ∀ i, Disjoint (A i) (B i)) :
    ∃ s, F.Thin s ∧ ∀ i, F.Sep s (A i) (B i) := by
  classical
  cases nonempty_fintype ι
  suffices ∀ l : Finset ι, ∃ s, F.Thin s ∧ ∀ i ∈ l, F.Sep s (A i) (B i) by
    simpa using this Finset.univ
  intro l
  induction l using Finset.induction with
  | empty => exact ⟨_, F.thin_unit, by simp⟩
  | @insert i l _ ih =>
    obtain ⟨s, hs, hs'⟩ := ih
    obtain ⟨t, ht, ht'⟩ := F.exists_sep (hA i) (hB i) (h i)
    refine ⟨_, hs.mix ht, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact sep_mix_right hs ht ht'
    exact sep_mix_left hs ht (hs' j hj)

end Family
end OAI.CategoryTheory.Langlands.Witness
