module

public import OAI.NumberTheory.Langlands.WireSys.Effective
public import OAI.NumberTheory.Langlands.WireSys.CocycleEmb
public import OAI.NumberTheory.Langlands.CocycleMap
public import OAI.MeasureTheory.Langlands.LocallyCompactPolish
import OAI.MeasureTheory.Langlands.BalancedCocycle

/-!
# Balance and equivalence of bundles

We show splittings of balanced cocycles have Haar law.
Gauge changes and changes by subgroup preserve the splitting problem.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open MeasureTheory.Langlands
open scoped Ac
open _root_.MeasureTheory

variable {C : Ac} [Tensor C] {S T : WireSys C} {X Y Z : C}
  {G H : Type*} [Group G] [Group H] [MeasurableSpace G] [MeasurableSpace H]

attribute [local instance 90] polishSpace_of_lc

section Balance
variable [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]


theorem eq_haarProb_of_right (μ : Measure G)
    [μ.IsMulRightInvariant] [IsProbabilityMeasure μ] : μ = haarProb G := by
  have : IsProbabilityMeasure μ.inv :=
    (Measure.isProbabilityMeasure_map_iff measurable_inv.aemeasurable).mpr inferInstance
  rw [← μ.inv_inv, eq_haarProb μ.inv, Measure.inv_eq_self]

variable [SecondCountableTopology G]

theorem haarProb_prod_map {A : Type*} [MeasurableSpace A]
    (ν : Measure A) [IsProbabilityMeasure ν] {f : A → G} (hf : Measurable f) :
    ((haarProb G).prod ν).map (fun p ↦ p.1 * f p.2) = haarProb G := by
  have hm : Measurable (fun p : G × A ↦ p.1 * f p.2) := measurable_fst.mul (hf.comp measurable_snd)
  ext D hD
  rw [Measure.map_apply hm hD, Measure.prod_apply_symm (hm hD)]
  calc
    _ = ∫⁻ _ : A, haarProb G D ∂ν := by
      congr 1
      funext y
      exact measure_preimage_mul_right (haarProb G) (f y) D
    _ = _ := by simp

namespace WireSys
variable {p : S.Label (X ⊗ₒ X) G}

theorem Balanced.emb (h : S.Balanced X p) (f : S.Emb T) :
    T.Balanced X (f.label p) :=
  ⟨h.toIsCocycle.emb f, (f.law_label p).trans h.law⟩

theorem Balanced.map [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    [SecondCountableTopology H] [BorelSpace H] (h : S.Balanced X p)
    (f : G →ₜ* H) (hf : Function.Surjective f) :
    S.Balanced X (p.map f f.continuous.measurable) :=
  ⟨h.toIsCocycle.map _ _, by rw [Meter.law_map, h.law, (haarProb_preserving f hf).map_eq]⟩

variable [T2Space G] [S.Complete]

@[simp] theorem Emb.label_balanced (f : S.Emb T) :
    T.Balanced X (f.label p) ↔ S.Balanced X p :=
  ⟨fun h ↦ ⟨f.label_isCocycle.mp h.toIsCocycle, (f.law_label p).symm.trans h.law⟩,
    fun h ↦ h.emb f⟩

variable [S.Independent] {u : S.Label X G}

theorem Splits.balanced (hu : S.Splits X p u) (hX : 0 < S.mass X)
    (h : u.law = haarProb G) : S.Balanced X p := by
  refine ⟨hu.isCocycle hX, ?_⟩
  rw [show p = u.cross u from hu, Meter.law_cross, h]
  exact haarProb_prod_map _ measurable_inv

theorem Balanced.law_splits (h : S.Balanced X p) (hu : S.Splits X p u) :
    u.law = haarProb G := by
  have := u.law_prob h.pos
  exact haar_of_haar_mul_inv _ (by rw [← u.law_cross u, ← show p = u.cross u from hu, h.law])

end WireSys
end Balance

namespace WireSys.BundleEquiv

variable [MeasurableMul₂ G] [MeasurableInv G] [MeasurableMul₂ H] [MeasurableInv H]
  {p : S.Label (X ⊗ₒ X) G} {q : S.Label (Y ⊗ₒ Y) H}

theorem refl (p : S.Label (X ⊗ₒ X) G) : S.BundleEquiv X p X p :=
  fun _ ↦ Iff.rfl

theorem symm (h : S.BundleEquiv X p Y q) : S.BundleEquiv Y q X p :=
  fun f ↦ (h f).symm

theorem trans {K : Type*} [Group K] [MeasurableSpace K] [MeasurableMul₂ K] [MeasurableInv K]
    {r : S.Label (Z ⊗ₒ Z) K}
    (h : S.BundleEquiv X p Y q) (h' : S.BundleEquiv Y q Z r) : S.BundleEquiv X p Z r :=
  fun f ↦ (h f).trans (h' f)

theorem emb (h : S.BundleEquiv X p Y q) (f : S.Emb T) :
    T.BundleEquiv X (f.label p) Y (f.label q) := by
  intro E _ _ g
  rw [← Emb.comp_label, ← Emb.comp_label]
  exact h _

theorem canSplit [S.Independent] [S.Attained] (h : S.BundleEquiv X p Y q) :
    S.CanSplit X p ↔ S.CanSplit Y q := by
  simpa only [Emb.id_label] using h (Emb.id S)

variable [StandardBorelSpace G]

theorem gauge [S.Complete] [S.Independent] {a : S.Label X G}
    (hX : 0 < S.mass X) (h : p.Gaugeable a a) :
    S.BundleEquiv X p X (p.gauge a a) := by
  intro E _ _ f
  rw [f.label_gauge h]
  exact (canSplit_gauge ((f.mass_eq X) ▸ hX) (f.label_gaugeable.mpr h)).symm

variable [StandardBorelSpace H]

theorem map {F : Type*} [FunLike F G H] [MonoidHomClass F G H]
    (hX : 0 < S.mass X) (g : F) (hg : MeasurableEmbedding g) :
    S.BundleEquiv X p X (p.map g hg.measurable) := by
  intro E _ _ f
  rw [Emb.label, Emb.label, Meter.push_map]
  exact (canSplit_map_iff ((f.mass_eq X) ▸ hX) g hg).symm

theorem hasLabel [T.Complete] [T.Independent]
    (h : S.BundleEquiv X p Y q) (hX : 0 < S.mass X) (hY : 0 < S.mass Y)
    (f : S.Emb T) {u : T.Label X G} {v : T.Label Y H}
    (hu : T.Splits X (f.label p) u) (hv : T.Splits Y (f.label q) v)
    (U : T.Sub) [U.sys.Attained] (hf : f.range ≤ U) :
    U.HasLabel u ↔ U.HasLabel v := by
  let g := U.lift f (fun x ↦ hf ⟨x, rfl⟩)
  have hgp : U.incl.label (g.label p) = f.label p := Meter.ext fun _ _ ↦ rfl
  have hgq : U.incl.label (g.label q) = f.label q := Meter.ext fun _ _ ↦ rfl
  rw [← hgp] at hu
  rw [← hgq] at hv
  rw [f.mass_eq] at hX hY
  rw [← Sub.canSplit_iff_of_splits hu hX, ← Sub.canSplit_iff_of_splits hv hY]
  exact h g

end WireSys.BundleEquiv
end OAI.NumberTheory.Langlands
