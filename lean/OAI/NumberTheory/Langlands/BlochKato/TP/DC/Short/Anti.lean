module

public import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Cone

/-!
# Anticommutativity of boundaries
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.DC

open Function

variable {R : Type} [Ring R]

/--
For a commuting $3 \times 3$ grid
```
A B C
D E F
G N I
```
with short exact rows and columns in the category of complexes, the two successive boundary
maps in homology add up to zero.
-/
theorem Short.δ_anti {A B C D E F G N I : DC R}
    {ab : A ⟶d B} {bc : B ⟶d C}
    {de : D ⟶d E} {ef : E ⟶d F}
    {gn : G ⟶d N} {ni : N ⟶d I}
    {ad : A ⟶d D} {dg : D ⟶d G}
    {be : B ⟶d E} {en : E ⟶d N}
    {cf : C ⟶d F} {fi : F ⟶d I}
    (top : Short ab bc) (mid : Short de ef) (bot : Short gn ni)
    (left : Short ad dg) (center : Short be en) (right : Short cf fi)
    (ae : ∀ x, be.f (ab.f x) = de.f (ad.f x))
    (bf : ∀ x, cf.f (bc.f x) = ef.f (be.f x))
    (dn : ∀ x, en.f (de.f x) = gn.f (dg.f x))
    (ei : ∀ x, fi.f (ef.f x) = ni.f (en.f x))
    (i j k : ℤ) (h : i+1 = j) (h' : j+1 = k) (x : I.H i) :
    top.δ j k h' (right.δ i j h x) = -left.δ j k h' (bot.δ i j h x) := by
  obtain ⟨c, f, hc, hf, hcf, rfl⟩ := right.exists_pair i j h x
  obtain ⟨e, he, rfl⟩ := mid.surj hf
  obtain ⟨b, hb, rfl⟩ := top.surj hc
  -- d e = horizontal(d) + vertical(b)
  obtain ⟨d, hd, hde⟩ := mid.lift (i := j) (y := E.d e - be.f b)
    (by rw [map_sub, homog_d _ h he, be.homog hb])
    (by rw [map_sub, ← ef.d_f, ← hcf, bf, sub_self])
  obtain ⟨a, ha, hab⟩ := top.lift (homog_d _ h' hb)
    (by rw [← bc.d_f]; exact right.cycle hc (by rw [hcf, dd]))
  have hgn : gn.f (dg.f d) = N.d (en.f e) := by
    rw [← dn, hde, map_sub, center.zero hb, sub_zero, en.d_f]
  have ha' : A.p k (-a) = -a := by rw [map_neg, ha]
  have had : ad.f (-a) = D.d d := mid.inj (ad.homog ha') (homog_d _ h' hd) (by
    rw [← de.d_f, hde, map_sub, dd, zero_sub, be.d_f, ← ae, map_neg, hab, map_neg])
  rw [right.δ_cls i j h hc hf hcf, top.δ_cls j k h' ha hb hab,
    ei, bot.δ_cls i j h (dg.homog hd) (en.homog he) hgn,
    left.δ_cls j k h' ha' hd had, cls_neg, neg_neg]

end OAI.NumberTheory.Langlands.BlochKato.TP.DC
