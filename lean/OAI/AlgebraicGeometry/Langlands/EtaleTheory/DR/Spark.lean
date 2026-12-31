module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Model.Floats
public import OAI.NumberTheory.Langlands.AG.Cartier
import OAI.NumberTheory.Langlands.AG.IntegralChart
import OAI.NumberTheory.Langlands.StalkSmooth

/-! Smooth source with dense complement to center. -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR
open CategoryTheory NumberTheory.Langlands.AG Space QC

variable {K : Type} [Field K] {X Y : Spc} {u : X ⟶ spec K} {I : QIdeal X}

structure Spark (u : X ⟶ spec K) (I : QIdeal X) : Prop where
  smooth : Smooth u
  dense : Dense I.good

lemma Spark.pull (h : Spark u I) {f : Y ⟶ X} (g : Smooth f) :
    Spark (f ≫ u) (I.pull f) :=
  ⟨g.comp h.smooth, by
    rw [QIdeal.good_pull]
    exact h.dense.preimage (g.flat.isOpenMap g.locallyFinitePresentation)⟩

lemma Spark.regular [CartierAPI] {s : QIdeal.Stamp X} (h : Spark u s.ideal) :
    s.Regular :=
  have := h.smooth.representable.scheme
  s.regular_of_dense (h.smooth.reduced (reduced_spec (aff K))) h.dense

lemma Spark.top (h : Smooth u) : Spark u ⊤ := ⟨h, by simp⟩

lemma Spark.of_local (r : Representable u)
    (h : ∀ x, ∃ (Z : Spc) (f : Z ⟶ X),
      OpenImm f ∧ x ∈ Set.range (ptMap f) ∧ Spark (f ≫ u) (I.pull f)) :
    Spark u I := by
  constructor
  · refine .of_local r fun x => ?_
    obtain ⟨Z,f,a,b,c⟩ := h x
    exact ⟨Z,f,a,b,c.smooth⟩
  · intro x
    obtain ⟨Z,f,_,⟨y,rfl⟩,c⟩ := h x
    have k := c.dense y
    rw [QIdeal.good_pull] at k
    have m : Set.MapsTo (ptMap f) (ptMap f ⁻¹' I.good) I.good := fun _ hx => hx
    exact m.closure (continuous_ptMap _) k

namespace Model

open NumberTheory.Langlands

variable (K : Type) [Field K]

lemma spark_slot {d} (k : Fin d) :
    Spark (base K d) ((stamp K d).ideal.pull (slot K k)) := by
  refine ⟨AffSpace.smooth_π ..,?_⟩
  have : IsDomain (AffSpace.Poly (aff K) (Fin d)) :=
    inferInstanceAs (IsDomain (MvPolynomial (Fin d) K))
  have : IrreducibleSpace (Y K d).Pt :=
    (ptHomeo (asIso (AffSpace.ofSpec (aff K) (Fin d)))).surjective.irreducibleSpace
      (ptHomeo _).continuous
  let x : (Y K d).obj (aff K) := (𝟙 _,fun _ => 1)
  apply (QIdeal.isOpen_good _).dense
  have e : ((stamp K d).ideal.pull (slot K k)).val x = ⊤ :=
    (Ideal.eq_top_iff_one _).mpr ⟨_, (thread_coord k ((slot K k).app x)).trans (ratios_self k x)⟩
  exact ⟨_,(QIdeal.val_eq_top ..).mp e (show PrimeSpectrum K from ⊥)⟩

lemma spark [AG.Grass.API] (d) : Spark (π K d ≫ base K d) (stamp K d).ideal := by
  refine .of_local ((proper K d).finiteType.locallyFiniteType.representable.comp
    (AffSpace.smooth_π ..).representable) fun x => ?_
  obtain ⟨k,h⟩ := ProjSpace.cover_chart _ (ptMap (touch K d) x)
  exact ⟨_,_,open_slot k,(pul (K:=K) k).range_ptMap.symm ▸ h,spark_slot K k⟩

end Model
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR
