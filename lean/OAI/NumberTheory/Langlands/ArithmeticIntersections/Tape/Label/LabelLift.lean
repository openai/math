module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.KernelCoarsen
public import OAI.NumberTheory.Langlands.LieQuotient.Quotient
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Source
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Separation
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PostKernel
import OAI.NumberTheory.Langlands.QuotientSeparation

/-!
# Lifting separation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open scoped Ac

open ArithmeticIntersections

open Filter Topology _root_.MeasureTheory TimeGroup

variable {G H : Type}
  [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
  [Group H] [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]
  {R : Arith} {P : PrimePlaces R}
variable [IsTopologicalGroup H] [CompactSpace H] [LengthComplete R.G]
  {r : ℝ} {t : Tape P r} {l : t.Label G}

theorem Valid.source_post (hl : l.Valid) (ht : t.Valid) (φ : G →ₜ* H)
    (hs : Function.Surjective φ) :
    (l.post φ).source = l.source.coarsen φ := by
  refine congrArg (KernelSource.mk t.toTapeSource)
    (show (l.post φ).kernel = fun w f => l.kernel w (f.pull φ) from ?_)
  funext w f
  exact hl.kernel_post ht φ hs w f

theorem IsSeparator.pull {φ : G →ₜ* H} {B : Box r} {K U : Set H} {c : ℝ} {f : Profile H}
    (h : (l.post φ).IsSeparator B K U c f) (hl : l.Valid) (ht : t.Valid)
    (hs : Function.Surjective φ) :
    l.IsSeparator B (φ ⁻¹' K) (φ ⁻¹' U) c (f.pull φ) where
  regular := (hl.regular_post ht φ hs _).mp h.regular
  lsc := h.lsc.comp (map_continuous _)
  le z := h.le (TimeGroup.map φ z)
  upper z := h.upper (TimeGroup.map φ z)
  cost := by rw [← hl.qdeg_post ht φ hs]; exact h.cost

private lemma interior_mono {J : Type} (B : Box r) {S T : Set J} (h : S ⊆ T) :
    B.interiorBar S ≤ B.interiorBar T :=
  Set.indicator_le_indicator_of_subset (fun _ hx => ⟨hx.1, h hx.2⟩) (fun _ => B.pos.le)

/-- Separation ascends the projective limit. -/
theorem separation_lift [T2Space G] (hl : l.Valid) (ht : t.Valid)
    (hq : ∀ q : LieQuotient G, (l.post q.proj).Separation) :
    l.Separation := by
  intro K U hK hU h
  let I := (fun p : G × G => p.1 / p.2) '' (K ×ˢ Uᶜ)
  have hi : Iᶜ ∈ 𝓝 1 := by
    have hc : IsCompact I := (hK.prod hU.isClosed_compl.isCompact).image
      (continuous_fst.div' continuous_snd)
    apply hc.isClosed.isOpen_compl.mem_nhds
    rintro ⟨⟨x,y⟩, ⟨hx,hy⟩, e⟩
    obtain rfl : x = y := div_eq_one.mp e
    exact hy (h hx)
  obtain ⟨q,hqi⟩ := LieQuotient.exists_kernel_subset hi
  let J := q.proj '' K
  let V := (q.proj '' Uᶜ)ᶜ
  have hV : q.proj ⁻¹' V ⊆ U := fun x hx => not_not.mp fun h => hx ⟨x,h,rfl⟩
  have hs : J ⊆ V := by
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
    exact hqi ((q.proj_eq _ _).mp e.symm) ⟨⟨x,y⟩, ⟨hx,hy⟩, rfl⟩
  obtain ⟨δ,hδ,hf⟩ := hq q J V (hK.image (map_continuous _))
    ((hU.isClosed_compl.isCompact.image (map_continuous _)).isClosed.isOpen_compl) hs
  refine ⟨δ,hδ,fun x hx hxd => ?_⟩
  obtain ⟨c,hc,hsep⟩ := hf x hx hxd
  refine ⟨c,hc,fun B hB => ?_⟩
  obtain ⟨f,hf⟩ := hsep B hB
  have g := hf.pull hl ht q.proj_surjective
  exact ⟨_, { g with
    le := (interior_mono B (T := q.proj ⁻¹' J) (fun x hx => ⟨x,hx,rfl⟩)).trans g.le
    upper := g.upper.trans (interior_mono B hV) }⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label
