module
public import OAI.NumberTheory.EllipticRank.Rebase.Tablet
public import OAI.NumberTheory.EllipticRank.Rebase.Sky

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

namespace Params
variable (z : Params)

@[internal] def Sight (s t r u p) :=
  ∃ k, z.Pairing s t p k ∧ r ≤ s ∧ u ≤ t ∧ z.Pairing r u p k

@[internal] def Shines (s t p) (A B : z.localMat p) :=
  ∃ k, z.Pairing s t p k ∧ z.OkLocal A ∧ z.OkLocal B ∧
    z.Coherent A ∧ z.Coherent B ∧
    ∀ v σ, A v σ = B v (z.k.asHigh v k σ)

@[legal] theorem legal_sight : Legal z.Sight := by
  legal_intro I s hs t ht r hr u hu p hp
  obtain ⟨_,rfl⟩ := hs.internal
  obtain ⟨_,rfl⟩ := ht.internal
  obtain ⟨_,rfl⟩ := hr.internal
  obtain ⟨_,rfl⟩ := hu.internal
  obtain ⟨_,rfl⟩ := hp.internal
  apply (plot_prop _).mpr
  unfold IsPredicate
  standardize; exact ⟨_,fun _ => Iff.rfl⟩

@[legal] theorem legal_shines : Legal z.Shines := by
  legal_intro I s hs t ht p hp A hA B hB
  obtain ⟨s,rfl⟩ := hs.internal
  obtain ⟨t,rfl⟩ := ht.internal
  obtain ⟨p,rfl⟩ := hp.internal
  obtain ⟨a,ha⟩ := hA
  obtain ⟨b,hb⟩ := hB
  obtain ⟨r,h⟩ : ∃ r : IPred I, ∀ i, (∃ A B, ibox A = a i ∧ ibox B = b i ∧
      z.Shines (s i) (t i) (p i) A B) ↔ i ∈ r := by
    standardize; exact ⟨_, fun _ => Iff.rfl⟩
  apply (plot_prop _).mpr
  refine ⟨r,fun i => ?_⟩
  have x : ibox (A i) = a i := congrFun ha i
  have y : ibox (B i) = b i := congrFun hb i
  rw [← h,← x,← y]
  constructor
  · exact fun v => ⟨_,_,rfl,rfl,v⟩
  rintro ⟨_,_,c,d,v⟩
  rwa [← ibox_inj c,← ibox_inj d]

end Params

namespace Sync
variable {z : Plates true} [Rooted z] {U} (w : Sync z U)
include w

theorem focus {s t r u p} (v : z.Sight s t r u p) :
    (z.focus s t r u p).image (z.glaze U s t p) ≤ z.glaze U r u p := by
  obtain ⟨_,h,a,b,j⟩ := v
  rw [Plates.glaze, ← Hom.image_comp, (z.focus_comm h a b j).1, Hom.image_comp]
  exact Hom.image_mono _ (w.resY h.low h.has a z.valid_canon)

theorem beam {s t p A B} (v : z.Shines s t p A B) :
    (z.beam s t p A B).image (z.glaze U s t p) ≤ z.glaze U s t p := by
  obtain ⟨_,h,a,b,c,d,e⟩ := v
  rw [Plates.glaze, ← Hom.image_comp, (z.beam_comm h a b c d e).1, Hom.image_comp]
  exact Hom.image_mono _ (w.fly h.low h.has z.valid_canon z.valid_canon
    (z.flies_coherent a c le_rfl le_rfl s))

end Sync

end OAI.NumberTheory.RankCircuits.Square
