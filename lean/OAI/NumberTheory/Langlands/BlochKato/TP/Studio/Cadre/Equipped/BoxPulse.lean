module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.BoxSplit
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fixture

/-! # Splitting pulse rectangles -/

@[expose] public section

noncomputable section
open Set Filter
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.BlochKato.TP


namespace Studio.Cadre

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {D : Cadre K} {R : Rates K}

namespace Equipped
variable (h : D.Equipped R)
include h

lemma box_length (U : Coef) (d) :
    D.E.length (D.X U d) = ENNReal.ofReal (Real.log (Nat.card U) * boxVol D.b d) := by
  refine ((h.rect U).length d).trans (congrArg _ ?_)
  rw [RR.Weight.vol,RR.Weight.coeff,boxVol]
  simp only [RR.Weight.factors, Finset.notMem_empty, ↓reduceIte]
  rfl

variable {i : ℕ} {a p : Pole K} {v d w : ℕ →₀ Pole K}
variable (U : Coef)

lemma box_le (l : d ≤ v) : D.X U d ≤ D.X U v :=
  (h.rect U).mono l

omit h [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
private lemma vol_exp (D : Cadre K) (v : ℕ →₀ Pole K) (i : ℕ) :
    ((D.rect U).weight v).vol =
      max (boxWidth D.b v i) 0 * ((D.rect U).weight v).coeff {i} :=
  RR.Weight.vol_one _ _

lemma box_thin (z : boxWidth D.b d i = 0) : Subsingleton (D.X U d) := by
  refine ((h.rect U).stone d).subsingleton_of_length_eq_zero ?_
  rw [(h.rect U).length d, vol_exp _ _ _ i,z]
  simp

variable (s : BoxSplit D.b i a p v d w)
include s

lemma box_cross {x : D.M U} (hx : x ∈ D.X U d) (hy : x ∈ D.X U w) : x = 0 := by
  have hz : x ∈ D.X U (d ⊓ w) := ((h.rect U).inf d w).ge ⟨hx,hy⟩
  exact congrArg Subtype.val ((h.box_thin U s.width_corner).allEq ⟨_,hz⟩ 0)

omit h [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
private lemma coeff_exp :
    ((D.rect U).weight v).coeff {i} = ((D.rect U).weight d).coeff {i} := by
  refine (D.rect U).t.atBox_congr (B := v) (C := d) ?_
  intro j hj
  have : j ≠ i := mt Finset.mem_singleton.mpr hj
  rw [s.v_eq, Finsupp.add_apply, Finsupp.single_eq_of_ne this, add_zero]

lemma box_split_length :
    D.E.length (D.X U v) = D.E.length (D.X U d) + D.E.length (D.X U w) := by
  have z t : 0 ≤ ((D.rect U).weight t).vol := RR.Weight.coeff_nn ..
  change D.E.length ((D.rect U).W v) =
    D.E.length ((D.rect U).W d) + D.E.length ((D.rect U).W w)
  rw [(h.rect U).length v,(h.rect U).length d,(h.rect U).length w,
    ← ENNReal.ofReal_add (z _) (z _),
    vol_exp U D v i, vol_exp U D d i, vol_exp U D w i, ← coeff_exp U s, ← coeff_exp U s.symm,
    max_eq_left (s.high_top i),max_eq_left (s.high i),max_eq_left (s.symm.high i),
    s.width_top,s.symm.width,add_mul]


lemma box_slice :
    ∃ f : D.X U v →ₗ[D.E.R] D.X U d, ∀ x, x.val - (f x).val ∈ D.X U w := by
  let g := (Submodule.inclusion (h.box_le U s.le)).coprod
    (Submodule.inclusion (h.box_le U s.symm.le))
  have gi : Function.Injective g := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    rintro ⟨x,y⟩ e
    have k : x.val + y.val = 0 := congrArg Subtype.val e
    have e1 := h.box_cross U s x.property
      ((eq_neg_of_add_eq_zero_left k).symm ▸ (D.X _ w).neg_mem y.property)
    rw [e1,zero_add] at k
    exact Prod.ext (Subtype.ext e1) (Subtype.ext k)
  have l : D.E.length g.range = D.E.length (D.X U v) := by
    rw [D.E.length_range_of_injective _ gi, D.E.length_prod, h.box_split_length U s]

  have z (t) : D.E.Stone (D.X U t) := (h.rect U).stone t
  have r : g.range = ⊤ :=
    (z v).eq_of_length_le (((z d).prod (z w)).linear_range g)
      (by rw [l]; exact (h.rect U).finite v) le_top (by rw [l, D.E.length_top])
  let e := LinearEquiv.ofBijective g ⟨gi,LinearMap.range_eq_top.mp r⟩
  refine ⟨(LinearMap.fst ..).comp e.symm.toLinearMap, fun x => ?_⟩
  have k : (e.symm x).1.val + (e.symm x).2.val = x.val :=
    congrArg Subtype.val (e.apply_symm_apply x)
  rw [← k]
  change _ - (e.symm x).1.val ∈ _
  rw [add_sub_cancel_left]
  exact (e.symm x).2.property

end Equipped
end Studio.Cadre
end OAI.NumberTheory.Langlands.BlochKato.TP
