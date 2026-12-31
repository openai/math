module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Signed
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.SeamProfile
public import OAI.NumberTheory.Langlands.BlochKato.TP.EdgeCatalog

/-!
## Two formulations of a seam test
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

namespace Seam.Grip

variable {p q : Seam K} {x y : Pole K}

theorem mono (h : p.Grip x y) (l : p ≤ q) : q.Grip x y := by
  obtain ⟨a,b,ha,hb,e,f,k⟩ := h
  exact ⟨a,b,ha,hb,e,f, fun z w u v => (k z w u v).trans (l _)⟩

theorem left (h : p.Grip x y) : 0 ≤ x := by
  obtain ⟨a,b,ha,_,rfl,_⟩ := h; exact (Pole.anchor_nonneg _).mpr ha

theorem right (h : p.Grip x y) : 0 ≤ y := by
  obtain ⟨a,b,_,hb,_,rfl,_⟩ := h; exact (Pole.anchor_nonneg _).mpr hb

theorem flip (h : p.Grip x y) : p.flip.Grip y x := by
  obtain ⟨a,b,ha,hb,e,f,k⟩ := h
  refine ⟨b,a,hb,ha,f,e,fun z w u v => ?_⟩
  rw [Seam.flip_apply,mul_inv_rev,inv_inv]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (k w z v u) (Real.exp_pos _).le)
  rw [mul_add,← mul_assoc,← Real.exp_add]
  have : -(z * w⁻¹).1.toAdd + -(w * z⁻¹).1.toAdd = 0 := by simp
  rw [this,Real.exp_zero,one_mul,add_comm]

end Seam.Grip

variable (K) in
/-- On any rectangle, the strict-share kernel (used by `Rates.catalog`)
coincides with the full sum-price kernel. -/
structure TestAPI : Prop where
  rect {E : Point} {X : Rectangular K E} (h : X.Rect) {i j} (ne : i ≠ j)
      (p : Seam K) (hp : 0 ≤ p) (hb : ∃ T, p.InBox T) (d) :
    X.J i j (Reads (p.profile hp hb)) d = X.J i j p.Grip d

variable {P : Packets K} {c : Catalog (Profile K) (Pole K)} {E : Point}

theorem TestAPI.signed (H : TestAPI K) {S : Signed P E} (h : S.OK c)
    {d} (hd : P.Null d) {i j} (ne : i ≠ j) (p : Seam K)
    (hp : 0 ≤ p) (hb : ∃ T, p.InBox T) :
    S.J i j (Reads (p.profile hp hb)) d = S.J i j p.Grip d := by
  have m := H.rect (h.slice hd).toRect ne p hp hb 0
  rw [Signed.slice_J,Signed.slice_J,map_zero,add_zero] at m
  exact m

theorem reads_zero_or {x y : Pole K} (r : Reads 0 x y) : x = 0 ∨ y = 0 := by
  obtain ⟨_,_,_,_,⟨_,_,t,rfl,rfl⟩,_,rfl,rfl⟩ := r
  rcases t.zero_seam with e|e
  · left; rw [e,map_zero,smul_zero]
  · right; rw [e,map_zero,smul_zero]

theorem Rectangular.J_zero (X : Rectangular K E) (i j d) :
    X.J i j (Reads 0) d = X.W d := by
  refine le_antisymm inf_le_left (X.le_J.mpr ⟨le_rfl, ?_⟩)
  intro x y r
  rcases reads_zero_or r with e | e <;> simp [e]

theorem Signed.J_zero (S : Signed P E) (i j d) :
    S.J i j (Reads 0) d = S.W d := by
  refine le_antisymm inf_le_left (S.le_J.mpr ⟨le_rfl, ?_⟩)
  intro x y r
  rcases reads_zero_or r with e | e <;> simp [e]

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
