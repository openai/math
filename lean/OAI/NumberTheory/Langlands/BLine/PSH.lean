module

public import OAI.NumberTheory.Langlands.BLine.Radius

/-! # Additional consequences and characterizations -/

@[expose] public section

noncomputable section

open Topology Filter Set

namespace OAI.NumberTheory.Langlands.BLine

variable {K : Type*} [NontriviallyNormedField K]

variable [IsUltrametricDist K] [IsAlgClosed K]
variable {x : BLine K} {S U : Set (BLine K)} {f g : K → ℝ} {c : ℝ}
variable {d : Disk K} {b : Box K}

theorem WPSHAt.extend_mono_of_opened (hf : WPSHAt d.g f) (hg : WPSHAt d.g g)
    (h : ∀ z, pt z ∈ d.opened → f z ≤ g z) :
    extend f d.g ≤ extend g d.g := by
  have hlim (f : K → ℝ) (hf : WPSHAt d.g f) :
      Tendsto (fun r => extend f (gauss d.c r)) (𝓝[<] d.r) (𝓝 (extend f d.g)) :=
    (WPSHAt.continuousAt_expand (x := pt d.c) (r := d.r) hf).continuousWithinAt
  apply le_of_tendsto_of_tendsto (hlim f hf) (hlim g hg)
  have ht : Tendsto (gauss d.c) (𝓝[<] d.r) (𝓝 d.g) :=
    (continuous_gauss d.c).continuousAt.continuousWithinAt
  filter_upwards [ht.eventually hf.eventually, ht.eventually hg.eventually,
    self_mem_nhdsWithin] with r hf hg hr
  have hr' : gauss d.c r ∈ d.opened := max_lt (show dist d.c d.c < d.r by simpa using d.pos) hr
  apply hf.boundedAt.extend_mono hg.boundedAt
  filter_upwards [tendsto_pt_cn _ (d.isOpen_opened.mem_nhds hr')] with z hz using h z hz

theorem WPSHAt.extend_le_of_opened (hf : WPSHAt d.g f)
    (hc : ∀ z, pt z ∈ d.opened → f z ≤ c) : extend f d.g ≤ c :=
  (hf.extend_mono_of_opened (wpshAt_const c) hc).trans_eq (extend_const ..)

theorem WPSHAt.extend_mono_of_box (hf : WPSHAt x f) (hg : WPSHAt x g)
    (hx : x ∈ b.set) (h : ∀ z, pt z ∈ b.set → f z ≤ g z) :
    extend f x ≤ extend g x := by
  by_cases hbd : x ∈ b.bd
  · obtain ⟨d, rfl⟩ : ∃ d : Disk K, x = d.g := by
      rcases b.mem_bd.mp hbd with h | ⟨_, _, h⟩
      · exact ⟨_, h⟩
      · exact ⟨_, h.symm⟩
    obtain ⟨e, he, he'⟩ := b.free _ hx univ_mem
    rw [← he] at hf hg ⊢
    exact hf.extend_mono_of_opened hg (fun z hz => h z (interior_subset (he' hz).1))
  · have hi : x ∈ interior b.set := by rw [b.interior_set]; exact ⟨hx, hbd⟩
    apply hf.boundedAt.extend_mono hg.boundedAt
    filter_upwards [tendsto_pt_cn x (mem_interior_iff_mem_nhds.mp hi)] with z hz using h z hz

omit [IsAlgClosed K] in
theorem exists_bound_of_compact (hc : IsCompact S) (hf : ∀ x ∈ S, BoundedAt x f) :
    ∃ C : ℝ, ∀ x ∈ S, ∀ᶠ z in x.cn, |f z| ≤ C := by
  let V (C : ℝ) := {x : BLine K | ∀ᶠ z in x.cn, |f z| ≤ C}
  have hm : Monotone V := fun A _ h x hx =>
    (show ∀ᶠ z in x.cn, |f z| ≤ A from hx).mono (fun _ hz => le_trans hz h)
  obtain ⟨C, hC⟩ := hc.elim_directed_cover V
    (fun _ => isOpen_iff_mem_nhds.mpr fun _ hx => eventually_cn hx)
    (fun x hx => mem_iUnion.mpr (hf x hx)) hm.directed_le
  exact ⟨C, fun _ hx => hC hx⟩

theorem WPSHOn.exists_bound (hf : WPSHOn S f) (hc : IsCompact S) :
    ∃ C : ℝ, ∀ x ∈ S, |extend f x| ≤ C := by
  obtain ⟨C, h⟩ := exists_bound_of_compact hc (fun y hy => (hf y hy).boundedAt)
  exact ⟨C, fun y hy => abs_le.mpr
    ⟨(hf y hy).boundedAt.le_extend ((h y hy).mono fun _ hz => (abs_le.mp hz).1).frequently,
      (hf y hy).boundedAt.extend_le ((h y hy).mono fun _ hz => (abs_le.mp hz).2)⟩⟩

theorem wpshAt_of_uniform (hU : U ∈ 𝓝 x)
    (h : ∀ ε : ℝ, 0 < ε → ∃ g, WPSHOn U g ∧ ∀ z, pt z ∈ U → |f z - g z| ≤ ε) :
    WPSHAt x f := by
  refine ⟨interior U, interior_mem_nhds.mpr hU, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨g, hg, he⟩ := h _ zero_lt_one
    obtain ⟨C, hC⟩ := (hg y (interior_subset hy)).boundedAt
    refine ⟨1 + C, ?_⟩
    filter_upwards [tendsto_pt_cn y (mem_interior_iff_mem_nhds.mp hy), hC] with z hz hz'
    rw [← sub_add_cancel (f z) (g z)]
    exact (abs_add_le ..).trans (add_le_add (he z hz) hz')
  · intro z hz c hc
    obtain ⟨ε, he, he'⟩ := exists_between (half_pos (sub_pos.mpr hc))
    obtain ⟨g, hg, h⟩ := h ε he
    have hz' := interior_subset hz
    have hlt : g z < c - ε := by linarith only [(abs_le.mp (h z hz')).1, he']
    filter_upwards [(hg _ hz').upper_pt _ hlt,
      continuous_pt.continuousAt (mem_interior_iff_mem_nhds.mp hz)] with w hw hw'
    change f w < c
    change g w < c - ε at hw
    linarith only [(abs_le.mp (h w hw')).2, hw]
  · intro b hs k hk hbd z hz
    by_contra! hlt
    obtain ⟨ε, he, he'⟩ := exists_between (half_pos (sub_pos.mpr hlt))
    obtain ⟨g, hg, h⟩ := h ε he
    have hgz : g z ≤ k z + ε := by
      apply hg.boundPSH.compare b (hs.trans interior_subset) _
        (hk.add (harmOn_const ε)) _ z hz
      intro y hy
      filter_upwards [hbd y hy, tendsto_pt_cn y
        (mem_interior_iff_mem_nhds.mp (hs (b.bd_subset hy)))] with w hw hw'
      linarith only [hw, (abs_le.mp (h w hw')).1]
    linarith only [hgz, he', (abs_le.mp (h z (interior_subset (hs hz)))).2]

variable [CompleteSpace K]

theorem WPSHAt.harmAt (hf : WPSHAt x f) (hn : WPSHAt x (fun z => - f z)) :
    HarmAt x f := by
  obtain ⟨b, hx, h⟩ := exists_box (hf.eventually.and hn.eventually)
  have hf : WPSHOn b.set f := fun _ hy => (h hy).1
  have hn : WPSHOn b.set (fun z => -f z) := fun _ hy => (h hy).2
  have he (y) (hy : y ∈ b.set) : extend (fun z => -f z) y = -extend f y := by
    apply eq_neg_of_add_eq_zero_left
    rw [← (hn y hy).extend_add (hf y hy)]
    simp
  have hk := b.harmOn_interp (extend f)
  have hup := hf.box_le hk (fun _ hy => (b.extend_interp_of_mem_bd _ hy).ge)
  have hlo := hn.box_le hk.neg (fun y hy => by
    rw [he y (b.bd_subset hy), (hk y (b.bd_subset hy)).extend_neg, b.extend_interp_of_mem_bd _ hy])
  apply (hk x (interior_subset hx)).congr
  filter_upwards [tendsto_pt_cn x (mem_interior_iff_mem_nhds.mp hx)] with z hz
  have l := hlo _ hz
  rw [he _ hz, (hk _ hz).extend_neg, neg_le_neg_iff] at l
  rw [← (hk _ hz).extend_pt, ← (hf _ hz).extend_pt]
  exact le_antisymm l (hup _ hz)

theorem WPSHOn.harmOn (hf : WPSHOn S f) (hn : WPSHOn S (fun z => -f z)) :
    HarmOn S f :=
  fun x hx => (hf x hx).harmAt (hn x hx)

end OAI.NumberTheory.Langlands.BLine
