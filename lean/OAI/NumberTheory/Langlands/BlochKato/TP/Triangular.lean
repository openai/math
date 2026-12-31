module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Geometry
public import OAI.NumberTheory.Langlands.BlochKato.TP.EdgeCatalog
public import OAI.NumberTheory.Langlands.BlochKato.TP.Valid
public import OAI.NumberTheory.Langlands.BlochKato.TP.Catalog.Triangle
import OAI.NumberTheory.Langlands.BlochKato.TP.EdgePulse
import OAI.NumberTheory.Langlands.Profile.Weight

/-!
# Triangularity of edge catalogs
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open scoped NNReal

section
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

theorem Splits.fuse {X Y : Anchor K} {H : Anchor K → Anchor K → Prop}
    (h : Splits X Y H) (hf : PairFusion Anchor.width H) : H X Y := by
  apply hf.of_approx
  intro ε hε
  obtain ⟨m,n,x,y,hx,hy,g⟩ := h ε hε
  exact ⟨m,n,x,y,hx.nonneg,hx.apart,hx.le,hx.deficit,hy.nonneg,hy.apart,hy.le,hy.deficit,g⟩

theorem PairFusion.anchor {H : Pole K → Pole K → Prop} (h : PairFusion Pole.width H) :
    PairFusion Anchor.width (fun x y ↦ H (Pole.anchor x) (Pole.anchor y)) where
  left hy := by
    have f := h.left ((Pole.anchor_nonneg _).mpr hy)
    exact ⟨by rw [map_zero]; exact f.zero,
      fun h0 hl ↦ f.mono (by simpa) (by simpa),
      fun hp hx hy ↦ by rw [map_add]; exact f.add (by rw [← Pole.anchor_inf, hp, map_zero]) hx hy⟩
  right hx := by
    have f := h.right ((Pole.anchor_nonneg _).mpr hx)
    exact ⟨by rw [map_zero]; exact f.zero,
      fun h0 hl ↦ f.mono (by simpa) (by simpa),
      fun hp hx hy ↦ by rw [map_add]; exact f.add (by rw [← Pole.anchor_inf, hp, map_zero]) hx hy⟩
  limit hl := h.limit fun ε he ↦ by
    obtain ⟨a,b,h1,h2,h3,h4,h5,h6,h7⟩ := hl ε he
    exact ⟨_,_,by simpa, by simpa, by simpa, by simpa, by simpa, by simpa, h7⟩

end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable [HaveEdgeGeometry] (R : Rates K)

theorem Rates.pairing : R.catalog.Pairing PairTest where
  test _ _ _ := Iff.rfl
  nn _ h := ⟨h.left, h.right⟩
  trivial _ := PairTest.zero _
  at_zero h := by
    obtain ⟨_,_,h,rfl,rfl⟩ := h
    rcases h.zero_seam with rfl | rfl
    · exact .inl (map_zero _)
    · exact .inr (map_zero _)
  scale _ := PairTest.smul
  add _ _ _ _ := PairTest.add_scale
  decompose hd he hf hh _ _ h := by
    obtain ⟨_,_,h,rfl,rfl⟩ := h
    refine Splits.fuse ?_ hf.anchor
    apply (h.split_add (Gentle.continuous hd) (Gentle.continuous he)).mono
    rintro x y hx hy ⟨s,t,e,h1,h2⟩
    have sc (s : ℝ≥0) (a : Anchor K) : Pole.anchor (s • a) = s • Pole.anchor a :=
      map_smul Pole.anchor (s : ℝ) a
    apply hh _ _ (by simpa) (by simpa) s t e
    · simpa only [sc] using! h1.pairTest
    · simpa only [sc] using! h2.pairTest

theorem Rates.triangular [R.Valid] : R.catalog.Triangular where
  zero := Gentle.zero
  add := Gentle.add
  scale := Gentle.smul
  rate s _ hd h := by
    obtain ⟨h, rfl, rfl, rfl⟩ := h
    exact ⟨h.smul s, (Profile.mass_smul ..).symm, (Profile.moment_smul ..).symm,
      (R.energy_smul hd s).symm⟩
  guard _ _ _ _ _ h := Rates.Guard.smul h _
  pairs := ⟨_, R.pairing⟩

end OAI.NumberTheory.Langlands.BlochKato.TP
