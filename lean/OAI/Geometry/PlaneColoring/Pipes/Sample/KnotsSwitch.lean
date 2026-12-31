module

public import OAI.Geometry.PlaneColoring.OneSidedCircleTangents
public import OAI.Geometry.PlaneColoring.PipesToken
public import OAI.Geometry.PlaneColoring.Cover.FourfoldSplitting

/-!
# Sample switches

An observation on interpolating one piece of letter information,
plus the derivation of tangents from samples. A switch must occur if
we start and end with different values for a function of the letter.
-/

public section
noncomputable section
open Set Filter _root_.Topology

namespace OAI.Geometry.PlaneColoring.Pipes.Sample

variable {H : Cover} (s : Sample H) {x : ℂ} {t u v : ℝ}
variable {α : Type*} (f : Palette → α)

theorem between (h : t < u)
    (hn : ∀ v ∈ Ioo t u, f (s.letter x v false) = f (s.letter x v true)) :
    f (s.letter x t true) = f (s.letter x u false) := by
  have tr := s.interp {x} h
  suffices t < u ∧ f (s.letter x t true) = f (s.letter x u false) from this.2
  clear h
  induction tr with
  | single h =>
    have he := h.2 x (by simp) 0
    simp only [Int.cast_zero, add_zero] at he
    exact ⟨h.1,congrArg f he⟩
  | @tail v u _ h ih =>
    obtain ⟨lt,e⟩ := ih (fun w hw => hn w ⟨hw.1,hw.2.trans h.1⟩)
    have he := h.2 x (by simp) 0
    simp only [Int.cast_zero, add_zero] at he
    exact ⟨lt.trans h.1,e.trans ((hn v ⟨lt,h.1⟩).trans (congrArg f he))⟩

theorem inside (hn : ∀ v ∈ Ioo t u, f (s.letter x v false) = f (s.letter x v true))
    (hv : v ∈ Ioo t u) (b : Bool) :
    f (s.letter x t true) = f (s.letter x v b) := by
  rw [s.between f hv.1 (fun w hw => hn w ⟨hw.1,hw.2.trans hv.2⟩)]
  cases b
  · rfl
  · exact hn v hv

theorem locally_constant
    (hn : ∀ᶠ v : ℝ in 𝓝 t, f (s.letter x v false) = f (s.letter x v true)) :
    ∀ᶠ v : ℝ in 𝓝 t, ∀ b, f (s.letter x v b) = f (s.letter x t false) := by
  obtain ⟨l,u,ht,h⟩ := mem_nhds_iff_exists_Ioo_subset.mp hn
  filter_upwards [isOpen_Ioo.mem_nhds ht] with v hv b
  exact (s.inside f (fun _ hw => h hw) hv b).symm.trans (s.inside f (fun _ hw => h hw) ht false)

/-- One-sided version of frequently_letter. -/
theorem frequently_one_sided (x : ℂ) (t : ℝ) (b : Bool) :
    ∃ᶠ v in cond b (𝓝[>] t) (𝓝[<] t), H.Reading x v (s.letter x t b) := by
  have h : Tendsto (fun e : ℝ => t + if b then e else -e) (𝓝[>] 0) (𝓝 t) := by
    cases b
    · simpa using (tendsto_const_nhds (x := t)).add
        ((tendsto_id (α := ℝ) (x := 𝓝 0)).neg.mono_left nhdsWithin_le_nhds)
    · simpa using (tendsto_const_nhds (x := t)).add
        ((tendsto_id (α := ℝ) (x := 𝓝 0)).mono_left nhdsWithin_le_nhds)

  have h' : Tendsto (fun e : ℝ => t + if b then e else -e) (𝓝[>] 0)
      (cond b (𝓝[>] t) (𝓝[<] t)) := by
    cases b <;>
      refine tendsto_nhdsWithin_iff.mpr ⟨h,?_⟩ <;>
      filter_upwards [self_mem_nhdsWithin] with e (he : 0 < e) <;> simp [he]
  exact h'.frequently (s.sync_one x t b)

theorem tangent_true {c} (hc : c ∈ s.letter x t true) : H.Tangent (x+ray t) c (t+3/2) :=
  (circle_beam_gt x t).frequently ((s.frequently_one_sided x t true).mono
    (fun _ hr => H.mem_M.mp (hr.eq.symm ▸ hc)))

theorem tangent_false {c} (hc : c ∈ s.letter x t false) : H.Tangent (x+ray t) c (t-3/2) :=
  (circle_beam_lt x t).frequently ((s.frequently_one_sided x t false).mono
    (fun _ hr => H.mem_M.mp (hr.eq.symm ▸ hc)))

variable [H.Good] [H.HasParity]

theorem disjoint_of_crown {a : Ang} (h : H.Crown (x+dir a)) :
    Disjoint (s.letter x a false) (s.letter x a true) := by
  induction a using QuotientAddGroup.induction_on with | _ t =>
    refine Finset.disjoint_left.mpr (fun c hc hc' => ?_)
    have hf := s.tangent_false hc
    exact (h.pointed hf.mem).short hf.hull (s.tangent_true hc').hull (by
      rw [show t-3/2 = t+3/2-3 by ring,ray_sub_three])

theorem ne_of_crown {a : Ang} (h : H.Crown (x+dir a)) :
    s.letter x a false ≠ s.letter x a true := by
  intro eq
  obtain ⟨_,hc⟩ := (s.letter_mem x a false).nonempty
  exact Finset.disjoint_left.mp (s.disjoint_of_crown h) hc (eq ▸ hc)

theorem letter_of_arc {p : Palette} (b : Bool) (hp : p.card = 2)
    (h : ∀ᶠ u in cond b (𝓝[>] t) (𝓝[<] t), p ⊆ H.M (x+ray u)) :
    s.letter x t b = p := by
  obtain ⟨_,hr,hs⟩ := ((s.frequently_one_sided x t b).and_eventually h).exists
  exact hr.letter.eq_of_pair hp (hr.eq ▸ hs)

theorem letters_of_arc {p : Palette} (hp : p.card = 2)
    (h : ∀ᶠ u in 𝓝 t, p ⊆ H.M (x+ray u)) (b : Bool) :
    s.letter x t b = p := by
  apply s.letter_of_arc b hp (h.filter_mono (by cases b <;> exact nhdsWithin_le_nhds))

end OAI.Geometry.PlaneColoring.Pipes.Sample
