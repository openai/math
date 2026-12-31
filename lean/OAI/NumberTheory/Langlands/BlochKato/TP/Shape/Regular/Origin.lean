module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Rate
public import OAI.NumberTheory.Langlands.BlochKato.TP.Rays

/-!
# Through-origin criterion

Cone membership is determined by positive slices, provided that the
element satisfies some homogeneous budget. This is the through-zero
transfer specific to origin-compatible profiles.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Shape.Regular

variable {R U : Type} [CommRing R] [AddCommGroup U] [Lattice U] [Module ℝ U]
variable {S : Type} [AddCommGroup S] [Lattice S] [Module ℝ S]
variable [IsOrderedAddMonoid U] [PosSMulMono ℝ U] [IsOrderedAddMonoid S] [PosSMulMono ℝ S]
variable {B : Budget R U} {X : Shape B S} (h : X.Regular)
variable {I : Band} {C D : ℝ → U} {v : ℝ → S} {x : R}

include h

theorem family_of_origin (hc : I.Lip C) (hd : C 0 ≤ D 0) (hv : v 0 ≤ 0)
    (hx : x ∈ B.family I C)
    (hpos : ∀ J ≤ I, J.Pos → B.slice J x ∈ X.family J D v) :
    x ∈ X.family I D v := by
  obtain ⟨d,hc⟩ := hc
  refine h.of_short hx.1 hc.nonneg (le_refl 0) ?_
  intro ε hε J hJ hε' p t hp ht
  rw [smul_zero, sub_zero]
  by_cases hj : J.Pos
  · exact h.mono le_rfl (le_add_of_nonneg_right (smul_nonneg hε.le hc.nonneg)) le_rfl
      (h.family_le_level hp ht (hpos J hJ hj))
  have h0 : 0 ∈ J.range := ⟨le_of_not_gt hj, J.hi_pos.le⟩
  rw [h.nonpos ((ht 0 h0).trans (posPart_of_nonpos hv).le)]
  exact hx.2 J hJ _ (fun r hr =>
    ((hc.mono hJ).small hε' hr h0).trans
      (add_le_add (hd.trans (hp 0 h0)) le_rfl))

theorem cone_of_origin {a b : U} {s : S} (hx : x ∈ B.ray I a)
    (hpos : ∀ J ≤ I, J.Pos → B.slice J x ∈ X.cone J b s) :
    x ∈ X.cone I b s :=
  h.family_of_origin (I.lip_smul a) (by simp) (by simp) hx hpos

theorem cone_le_of_pos {T : Type} [AddCommGroup T] [Lattice T] [Module ℝ T]
    [IsOrderedAddMonoid T] [PosSMulMono ℝ T]
    {Y : Shape B T} (k : Y.Regular) {a b : U} {s : S} {t : T}
    (hpos : ∀ J ≤ I, J.Pos → X.cone J a s ≤ Y.cone J b t) :
    X.cone I a s ≤ Y.cone I b t :=
  fun _ hx => k.cone_of_origin (h.family_le _ _ _ hx)
    (fun J hJ hj => hpos J hJ hj (h.slice_mem_family J hx))

end Shape.Regular
end OAI.NumberTheory.Langlands.BlochKato.TP
