module

public import OAI.NumberTheory.Langlands.FundamentalCurve.CompactFactor.Stability
public import OAI.NumberTheory.Langlands.FiniteOffOne

/-!
# Limiting density law by compact tests
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace FundamentalCurve.CompactFactor

open LocalLaw _root_.MeasureTheory Set Topology Function

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]

open scoped Pointwise

private lemma extend_on {O : Set D} (ho : IsOpen O)
    (μ ν : Measure D) [μ.InnerRegular]
    (hf : ∀ C ⊆ O, IsCompact C → ν C < ⊤)
    (approx : ∀ V ∈ 𝓝 (1 : D), ∃ N : Subgroup D, (N : Set D) ⊆ V ∧
      ∀ s ⊆ O, IsOpen s → Saturated N s → μ s ≤ ν s)
    (s) (hs : MeasurableSet s) (hso : s ⊆ O) :
    μ s ≤ ν s := by
  by_contra! h
  obtain ⟨K,hks,hK,hk⟩ := hs.exists_lt_isCompact h
  obtain ⟨C,hC,hkc,hco⟩ := exists_compact_between hK ho (hks.trans hso)
  have : IsFiniteMeasure (ν.restrict C) :=
    isFiniteMeasure_restrict.mpr (hf C hco hC).ne
  obtain ⟨U,hku,hu,hun⟩ := K.exists_isOpen_lt_of_lt (μ := ν.restrict C) (μ K)
    (((Measure.restrict_le_self (s := C) (μ := ν) K).trans (measure_mono hks)).trans_lt hk)
  rw [Measure.restrict_apply hu.measurableSet] at hun
  obtain ⟨V,W,hv,hw,h1,hkw,sub⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (1 : D))) hK
    ((hu.inter (isOpen_interior (s := C))).preimage continuous_mul)
    (by rintro ⟨x,y⟩ ⟨(rfl : x = _),hy⟩; simpa using And.intro (hku hy) (hkc hy))
  obtain ⟨N,hN,b⟩ := approx V (hv.mem_nhds (h1 rfl))
  let t := (N : Set D) * W
  have kt : K ⊆ t := fun x hx => ⟨1,N.one_mem,x,hkw hx,one_mul x⟩
  have ht : t ⊆ U ∩ C := by
    rintro _ ⟨x,hx,y,hy,rfl⟩
    have := sub (a := (x,y)) ⟨hN hx,hy⟩
    exact ⟨this.1,interior_subset this.2⟩
  have sat : Saturated N t := by
    rintro n hn _ ⟨x,hx,y,hy,rfl⟩
    exact ⟨n*x,N.mul_mem hn hx,y,hy,mul_assoc ..⟩
  exact hun.not_ge <| (measure_mono kt).trans <|
    (b t (fun _ hx => hco (ht hx).2) hw.mul_left sat).trans (measure_mono ht)

theorem Factor.limit {F : Factor D} (hf : FiniteOffOne (lam : Measure D))
    (hop : ∀ t, IsOpen (slice (D := D) t))
    (h : ∀ V ∈ 𝓝 (1 : D), ∃ N : Subgroup D, (N : Set D) ⊆ V ∧ F.LawAt N) :
    F.Law := by
  have low t (ht : 0 ≤ t) s (hs : MeasurableSet s) (sub : s ⊆ slice t) (off : 1 ∉ s) : F.dens t s ≤ lam s := by
    let : SigmaFinite (F.dens t) := SigmaFinite.withDensity (fun x => (F.val t x).toNNReal)
    refine extend_on ((hop t).sdiff (isClosed_singleton (x := 1))) _ _
      (fun _ hc hc' => hf.lt_top hc' (fun he => (hc he).2 rfl))
      ?_ s hs (subset_sdiff_singleton sub off)
    intro V hv
    obtain ⟨N,n,b⟩ := h V hv
    exact ⟨N,n, fun _ sh op sat =>
      b.lower _ ht _ op sat (sh.trans sdiff_subset) (fun he => (sh he).2 rfl)⟩
  refine ⟨low,fun t ht s hs sub off => ?_⟩
  let O := slice (D := D) t ∩ {x | t = 0 → F.q x ≠ 1}
  have ho : IsOpen O := by
    refine (hop t).inter ?_
    by_cases ht : t = 0
    · simpa [ht] using (isOpen_ne_fun (map_continuous F.q) (continuous_const (y := 1)))
    · simp [ht]
  have h1 : 1 ∉ O := fun he => he.2 (he.1.symm.trans time_one) (map_one _)
  let := hf.innerRegular
  refine extend_on ho _ _ ?_ ?_ s hs
    (fun _ hx => ⟨sub hx,fun he => off he _ hx⟩)
  · intro C hc hC
    have hne : 1 ∉ C := fun he => h1 (hc he)
    exact (low _ ht _ hC.measurableSet (hc.trans inter_subset_left) hne).trans_lt (hf.lt_top hC hne)
  · intro V hv
    obtain ⟨N,n,b⟩ := h V hv
    exact ⟨N,n,fun _ sh op sat =>
      b.upper _ ht _ op sat (sh.trans inter_subset_left) (fun he _ hx => (sh hx).2 he)⟩

/-- Take a maximal peak level. All refinements stabilize; pass to the limit. -/
theorem stabilize (hf : FiniteOffOne (lam : Measure D))
    (hop : ∀ t, IsOpen (slice (D := D) t))
    {p} (hp : 0 < p) (hs : (slice (D := D) p).Nonempty)
    {ι : Type*} [Nonempty ι] (N : ι → Subgroup D) (hN : ∀ i, N i ≤ kerTime D)
    (shrinks : ∀ i, ∀ V ∈ 𝓝 (1 : D), ∃ j, N j ≤ N i ∧ (N j : Set D) ⊆ V)
    (laws : ∀ i, ∃ F : Factor D, F.LawAt (N i)) :
    ∃ F : Factor D, F.Law := by
  choose F hF using laws
  have fin : (range fun i => (F i).peak p).Finite := by
    apply (finite_range (SU2.Model.kernel (param p) 1)).subset
    rintro _ ⟨i,rfl⟩
    exact ⟨_,(SU2.poissonPush_one (F i).surj _).symm⟩
  obtain ⟨_,⟨i,rfl⟩,hi⟩ := fin.isCompact.exists_isMaxOn (range_nonempty _) continuousOn_id
  refine ⟨F i,Factor.limit hf hop (fun V hv => ?_)⟩
  obtain ⟨j,hj,hv⟩ := shrinks i V hv
  exact ⟨N j,hv,(hF i).refine (hF j) (hN i) hj hop hp hs (hi (mem_range_self j))⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.CompactFactor
