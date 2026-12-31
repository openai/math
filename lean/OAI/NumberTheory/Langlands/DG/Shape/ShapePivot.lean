module

public import OAI.NumberTheory.Langlands.DG.Shape.ShapeSplits

/-! Re-associate a compatibility diagram for splits. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.DG.Shape

variable {I J K L M N I' J' K' L' M' N' : Shape}

/-- Split by an isomorphism. -/
abbrev CutK (I J K : Shape) := IsoK K (I ⋄ₖ J)

theorem IsoK.clear (e : IsoK J K) {a b : I.Hom J}
    (h : a ≫ₖ e.hom = b ≫ₖ e.hom) : a = b := by
  have q : a ≫ₖ e.hom ≫ₖ e.inv = b ≫ₖ e.hom ≫ₖ e.inv := by rw [← seq_assoc, h]; rfl
  rwa [e.hom_inv] at q

theorem Slide.cancel {i : I.Hom I'} {j : J.Hom J'} {k : K.Hom K'}
    {a : I.Hom J} {a' : I'.Hom J'} {b : J.Hom K}
    (e : IsoK J' K') (q : Slide j k b e.hom)
    (r : Slide i k (a ≫ₖ b) (a' ≫ₖ e.hom)) :
    Slide i j a a' := by
  apply e.clear
  rw [seq_assoc, seq_assoc, q.eq, r.eq]
  rfl

/-- Output map compatible with two inputs through splits. -/
def fused (σ : Spl I J K) (τ : CutK I' J' K') (i : I.Hom I') (j : J.Hom J') :
    K.Hom K' :=
  σ ≫ₖ i ⊗ₖ j ≫ₖ τ.inv

theorem splines_fused (σ : Spl I J K) (τ : CutK I' J' K') (i : I.Hom I') (j : J.Hom J') :
    Splines σ τ.hom i j (fused σ τ i j) := by
  rw [Splines, Slide, fused, seq_assoc, seq_assoc, τ.inv_hom, seq_id]

variable {i : I.Hom I'} {j : J.Hom J'} {k : K.Hom K'}

theorem eq_fused (τ : CutK I' J' K') {σ : Spl I J K}
    (h : Splines σ τ.hom i j k) : k = fused σ τ i j :=
  τ.clear (h.eq.trans (splines_fused ..).eq.symm)

theorem Splines.swap {σ : Spl I J K} {τ : Spl J I K} {σ' : Spl I' J' K'} {τ' : Spl J' I' K'}
    (h : Splines σ σ' i j k) (p : Cocomm σ τ) (q : Cocomm σ' τ') :
    Splines τ τ' j i k := by
  unfold Cocomm at *
  rw [← p, ← q]
  exact h.slide.seq (.b ..)

theorem fused_swap {σ : Spl I J K} {τ : Spl J I K} (p : Cocomm σ τ)
    (s : CutK I' J' K') (t : CutK J' I' K') (q : Cocomm s.hom t.hom)
    (i : I.Hom I') (j : J.Hom J') :
    fused σ s i j = fused τ t j i :=
  eq_fused t ((splines_fused ..).swap p q)

variable {l : L.Hom L'} {m : M.Hom M'} {n : N.Hom N'}
  {σ : Spl I J L} {τ : Spl L K N} {υ : Spl J K M} {ϕ : Spl I M N}

theorem Splines.pivot {s : Spl I' J' L'} {t : Spl L' K' N'} (u : CutK J' K' M')
    {v : Spl I' M' N'}
    (p : Coassoc σ τ υ ϕ) (q : Coassoc s t u.hom v)
    (a : Splines σ s i j l) (b : Splines τ t l k n) (c : Splines υ u.hom j k m) :
    Splines ϕ v i m n := by
  have h := b.slide.seq ((a.slide.tensor (.h_id k)).seq (.a ..))
  unfold Coassoc at *
  rw [p, q] at h
  exact Slide.cancel ((IsoK.refl I').tensorK u) ((Slide.h_id i).tensor c.slide) h

theorem fused_assoc (p : Coassoc σ τ υ ϕ)
    (s : CutK I' J' L') (t : CutK L' K' N') (u : CutK J' K' M') (v : CutK I' M' N')
    (q : Coassoc s.hom t.hom u.hom v.hom)
    (i : I.Hom I') (j : J.Hom J') (k : K.Hom K') :
    fused τ t (fused σ s i j) k = fused ϕ v i (fused υ u j k) :=
  eq_fused v (.pivot u p q (splines_fused ..) (splines_fused ..) (splines_fused ..))

end OAI.NumberTheory.Langlands.DG.Shape
