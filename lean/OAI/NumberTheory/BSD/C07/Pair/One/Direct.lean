module
public import OAI.NumberTheory.BSD.C07.Pair.One.Shave
public import OAI.NumberTheory.BSD.C07.Pair.One.Embed
import OAI.NumberTheory.BSD.C07.Pair.Stable
import OAI.NumberTheory.BSD.C14.Box.Stretch

/-!
# Directness test in horizontal lattice

We shorten the vertical (in the test) to reduce to rectangles without an
anchor. We will be using the lattice ordered as Y ⊗ X, shortening X.
The shortening of the X panel is horizontal in the ordering Y-X.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.C07.Coupling

universe u
variable {L : Type*} [RankLat L] {G : Type*}

/-- Strict rational directness test for X-Y, in units with total length
equal to the product of their widths. -/
def RatTest (X Y : Panel L G) : Prop :=
  ∀ (s : Finset G) (b c : G → ℚ), (∀ i ∈ s, 0 < b i) → (∀ i ∈ s, 0 < c i) →
    (∀ i ∈ s, (b i : ℝ) + c i < harm X.width Y.width) →
    (∑ i ∈ s, (b i : ℝ)) < X.width + Y.width →
    (∑ i ∈ s, (b i : ℝ) * c i) ≤ len (s.sup (fun i => X.pkt i (b i) ⊓ Y.pkt i (c i)))

private lemma approx (x : ℝ) :
    ∃ q : ℕ → ℚ, 0 < x →
      Tendsto (fun n => (q n : ℝ)) atTop (𝓝 x) ∧
        ∀ n, 0 < q n ∧ (q n : ℝ) < x := by
  by_cases h : 0 < x
  · have hq (n : ℕ) : max 0 (x - 1 / (n + 1)) < x :=
      max_lt h (sub_lt_self _ (by positivity))
    choose q h₁ h₂ using fun n => exists_rat_btwn (hq n)
    refine ⟨q, fun _ => ⟨?_, fun n => ⟨?_, h₂ n⟩⟩⟩
    · have hl : Tendsto (fun n : ℕ => x - 1 / (n + 1)) atTop (𝓝 x) := by
        simpa using (tendsto_const_nhds (x := x)).sub tendsto_one_div_add_atTop_nhds_zero_nat
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
        (fun n => (le_max_right ..).trans (h₁ n).le) (fun n => (h₂ n).le)
    · exact_mod_cast (lt_of_le_of_lt (le_max_left ..) (h₁ n))
  · exact ⟨fun _ => 0, fun hx => (h hx).elim⟩

theorem RatTest.real {X Y : Panel L G} (h : RatTest X Y)
    (s : Finset G) (b c : G → ℝ)
    (hb : ∀ i ∈ s, 0 ≤ b i) (hc : ∀ i ∈ s, 0 ≤ c i)
    (hbc : ∀ i ∈ s, b i + c i ≤ harm X.width Y.width)
    (hs : ∑ i ∈ s, b i ≤ X.width + Y.width) :
    ∑ i ∈ s, b i * c i ≤ len (s.sup (fun i => X.pkt i (b i) ⊓ Y.pkt i (c i))) := by
  let t := s.filter (fun i => 0 < b i ∧ 0 < c i)
  have sub : t ⊆ s := Finset.filter_subset ..
  have ht (i) (hi : i ∈ t) := (Finset.mem_filter.mp hi).2
  rw [← Finset.sum_subset sub]
  swap
  · intro i hi hnot
    rcases (hb i hi).eq_or_lt with hz|hb
    · rw [← hz, zero_mul]
    rcases (hc i hi).eq_or_lt with hz|hc
    · rw [← hz, mul_zero]
    exact (hnot (Finset.mem_filter.mpr ⟨hi, hb, hc⟩)).elim
  rcases t.eq_empty_or_nonempty with he|hne
  · rw [he, Finset.sum_empty]; exact len_nonneg _
  choose q hq using approx
  have hl : Tendsto (fun n => ∑ i ∈ t, (q (b i) n : ℝ) * q (c i) n)
      atTop (𝓝 (∑ i ∈ t, b i * c i)) :=
    tendsto_finsetSum t fun i hi => (hq _ (ht i hi).1).1.mul (hq _ (ht i hi).2).1
  refine le_of_tendsto hl (.of_forall fun n => ?_)
  have hr (i) (hi : i ∈ t) := (hq _ (ht i hi).1).2 n
  have hk (i) (hi : i ∈ t) := (hq _ (ht i hi).2).2 n
  have hs' : ∑ i ∈ t, (q (b i) n : ℝ) < X.width + Y.width :=
    (Finset.sum_lt_sum_of_nonempty hne (fun i hi => (hr i hi).2)).trans_le
      ((Finset.sum_le_sum_of_subset_of_nonneg sub (fun i hi _ => hb i hi)).trans hs)
  apply (h t (fun i => q (b i) n) (fun i => q (c i) n)
    (fun i hi => (hr i hi).1) (fun i hi => (hk i hi).1)
    (fun i hi => (add_lt_add (hr i hi).2 (hk i hi).2).trans_le (hbc i (sub hi))) hs').trans
  exact len_mono ((Finset.sup_mono_fun (fun i hi => inf_le_inf
    (X.mono i (hr i hi).2.le) (Y.mono i (hk i hi).2.le))).trans (Finset.sup_mono sub))

/-- Anchored directness, from strict tests for all shortened systems. -/
theorem directAt_of_rat [Infinite G] (X Y : Panel L G)
    (hc : X.Comm Y) (ht : total L = X.width * Y.width)
    (h : ∀ (g : G) (d : ℚ), 0 ≤ d → (d : ℝ) < X.width →
      ∃ (L' : Type u) (_ : RankLat L') (q : Coupling L' G) (f : L → L'),
        Shortens ⟨Y, X⟩ q g d f ∧ RatTest q.h q.v) :
    DirectAt ⟨X, Y⟩ ⊥ ⊤ := by
  intro s b c g hg d hd hd' hb hk hbc hs
  dsimp only at *
  simp only [top_inf_eq, gap_of_ge bot_le, len_top, len_bot, sub_zero, ht,
    mul_div_cancel_left₀ _ (mul_pos X.pos Y.pos).ne']
  let R (i : G) := X.pkt i (b i) ⊓ Y.pkt i (c i)
  let D := X.pkt g d ⊔ s.sup R
  have hlen (t : ℝ) (h₀ : 0 ≤ t) (h₁ : t ≤ X.width) :
      len (X.pkt g t) = t * Y.width := by
    rw [X.len_pkt_of_mem g ⟨h₀,h₁⟩, len_top, ht]
    have := X.pos.ne'
    field_simp
  change len D = _
  apply le_antisymm
  · apply (len_add_sup ..).trans
    refine add_le_add (hlen d hd hd'.le).le ((len_sum s R).trans ?_)
    refine Finset.sum_le_sum fun i hi => ?_
    have ha := sub_pos.mpr hd'
    have hb' := (le_add_of_nonneg_right (hk i hi)).trans ((hbc i hi).trans
      ((harm_le_left ha Y.pos).trans (sub_le_self _ hd)))
    have hk' := (le_add_of_nonneg_left (hb i hi)).trans ((hbc i hi).trans
      (harm_le_right ha Y.pos))
    apply le_of_eq
    apply (len_rect_of_mem ⟨X, Y⟩ hc i ⟨hb i hi,hb'⟩ ⟨hk i hi,hk'⟩).trans
    dsimp only
    rw [ht]
    have := X.pos.ne'
    have := Y.pos.ne'
    field_simp
  have lower (a : ℚ) (ha : 0 ≤ a) (ha' : (a : ℝ) ≤ d) :
      a * Y.width + ∑ i ∈ s, b i * c i ≤ len D := by
    have ha₁ := ha'.trans_lt hd'
    rw [← hlen a (by exact_mod_cast ha) ha₁.le]
    apply le_trans _ (len_mono (show s.sup R ⊔ X.pkt g a ≤ D from sup_le le_sup_right
      ((X.mono g ha').trans le_sup_left)))
    rw [← le_sub_iff_add_le', ← gap_eq_sup]
    obtain ⟨L', _, q, f, hf, hq⟩ := h g a ha ha₁
    have hx : q.h.width = X.width - a := eq_sub_of_add_eq hf.width.symm
    have hy : q.v.width = Y.width := hf.vwidth.symm
    have hx' : X.width - d ≤ q.h.width := hx ▸ sub_le_sub_left ha' _
    have hb' (i) (hi : i ∈ s) : b i + c i ≤ harm q.h.width q.v.width := by
      rw [hy]
      exact (hbc i hi).trans (harm_mono (sub_pos.mpr hd') Y.pos hx' le_rfl)
    apply (hq.real s b c hb hk hb' (hs.trans (add_le_add hx' hy.ge))).trans
    rw [← hf.len_map]
    apply len_mono
    refine Finset.sup_le fun i hi => le_trans ?_ (hf.mono (Finset.le_sup (f := R) hi))
    unfold R
    rw [inf_comm, inf_comm (X.pkt ..), hf.stable_inf_pkt (hc i _), hf.vpkt,
      hf.pkt_of_ne i (by rintro rfl; contradiction)]
  rcases hd.eq_or_lt with hd|hd
  · simpa [← hd] using lower 0 le_rfl (by simp [← hd])
  · obtain ⟨a, h⟩ := approx d
    have hl := ((h hd).1.mul_const Y.width).add_const (∑ i ∈ s, b i * c i)
    exact le_of_tendsto hl (.of_forall fun n => lower _ ((h hd).2 n).1.le ((h hd).2 n).2.le)

/-- Directness in spectator intervals: the condition says meets with
each endpoint individually scale lengths of all cuts in the direct pair. -/
theorem DirectAt.spectator {M : Type*} [RankLat M]
    {p : Coupling L G} (hp : p.DirectAt ⊥ ⊤)
    {c : ℝ} {f : L → M} (hf : ShaFiniteness.Embed c f)
    {lo hi : M} {u v : ℝ} (h : lo ≤ hi)
    (hu : ∀ x, len (lo ⊓ f x) = u * len x)
    (hv : ∀ x, len (hi ⊓ f x) = v * len x) :
    (hf.coupling p).DirectAt lo hi := by
  have ht : BSD.BoxStretch v (fun x => hi ⊓ f x) :=
    BSD.BoxStretch.of_inf_len (fun x y => by rw [hf.inf, inf_inf_inf_comm hi (f x), inf_idem]) hv
  have hfin (s : Finset G) (x : G → L) :
      hi ⊓ f (s.sup x) = s.sup (fun i => hi ⊓ f (x i)) := by
    classical
    induction s using Finset.induction_on with
    | empty => rw [Finset.sup_empty, hf.bot, inf_bot_eq, Finset.sup_empty]
    | insert i s _ ih => rw [Finset.sup_insert, ht.sup, ih, Finset.sup_insert]
  intro s b k g hg d hd hd' hb hk hbk hs
  have hr := hp s b k g hg d hd hd' hb hk hbk hs
  simp only [top_inf_eq, gap_of_ge bot_le, len_bot, sub_zero] at hr
  have hhi := hv ⊤
  have hlo := hu ⊤
  rw [hf.top, inf_top_eq] at hhi hlo
  simp only [← hf.map_rect, ← hfin]
  simp only [ShaFiniteness.Embed.coupling_v, ShaFiniteness.Embed.coupling_h, ShaFiniteness.Embed.panel_pkt, ShaFiniteness.Embed.panel_width]
  rw [← ht.sup, gap_eq, hv, inf_comm _ lo, ← inf_assoc, inf_of_le_left h, hu,
    hr, hhi, hlo, ← sub_mul, ← sub_mul, ← mul_div_assoc, ← mul_assoc]

end OAI.NumberTheory.BSD.C07.Coupling
