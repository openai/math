module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ScalePlace
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ScaleMap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.PlaceAPI

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormTransport

/-!
# Places across arithmetic scaling
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith} {c d : {x : ℝ // 0 < x}}
variable {v : R.Place} {w : (R.scale c).Place} {a b a' b' : ℝ}

theorem scaleMap_form {P : R.G} (L : Form P) :
    (R.scaleMap c).form L = L.scale c := by
  induction L using Form.induction with
  | _ A =>
    rw [AddMap.form_bundle]
    exact congrArg (fun i => show Form (A.scale c).gen from ({A.scale c with iso := i}).form) (scaleMap_iso R c A)

theorem scaleMap_cmp (A : R.Bundle) :
    (R.scaleMap c).cmp A (A.scale c) (.refl _) = .refl _ := by
  apply IsoA.ext
  erw [AddMap.cmp, Bundle.mapIso_hom, Bundle.map, scaleMap_iso]
  exact A.map_aid

namespace Place

/-- Matching places across scaling with degree factor c, time factor d. -/
structure Scales (v : R.Place) (w : (R.scale c).Place)
    (d : {x : ℝ // 0 < x}) : Prop where
  path (a : ℝ) : w.path (d * a) = (v.path a).scale c
  weight : w.weight * d = c * v.weight

theorem scales_scale (v : R.Place) (c : {x : ℝ // 0 < x}) :
    v.Scales (v.scale c) c where
  path a := by
    change (v.path ((c * a)/c)).scale c = _
    rw [mul_div_cancel_left₀ _ c.property.ne']
  weight := mul_comm ..

theorem scales_scaleRaw (v : R.Place) (c : {x : ℝ // 0 < x}) :
    v.Scales (v.scaleRaw c) 1 where
  path a := by rw [show ((1 : {x : ℝ // 0 < x}) : ℝ) = 1 from rfl, one_mul]; rfl
  weight := mul_one _

namespace Scales

variable (h : v.Scales w d)

theorem reshape (h : v.Scales w d) :
    (R.scaleMap c).Reshape (fun a a' => d * a = a') v w where
  zero := mul_zero _
  add := by rintro a b _ _ rfl rfl; rw [mul_add]
  le := by rintro a b _ _ rfl rfl; exact (mul_le_mul_iff_right₀ d.property).symm
  path := by
    rintro a _ rfl
    rw [scaleMap_form, h.path]
    exact Form.reframe_refl _

abbrev windowIso (h : v.Scales w d) (ha : d * a = a') (hb : d * b = b') :
    IsoA (C := (R.scale c).C) (v.window a b) (w.window a' b') :=
  h.reshape.windowIso ha hb

abbrev shiftIso (h : v.Scales w d) (ha : d * a = a') (X : R.C) :
    IsoA (C := (R.scale c).C) (v.shift a X) (w.shift a' X) :=
  h.reshape.shiftIso ha X

abbrev reduceIso (h : v.Scales w d) (ha : d * a = a') (hb : d * b = b') (X : R.C) :
    IsoA (C := (R.scale c).C) (v.reduce a b X) (w.reduce a' b' X) :=
  h.reshape.reduceIso ha hb X

include h

theorem len (X : R.C) : w.len X = d * v.len X := by
  change (c * R.deg X)/_ = d * (_ / _)
  rw [← mul_div_assoc, div_eq_div_iff w.weight_pos.ne' v.weight_pos.ne',
    mul_right_comm, ← h.weight]
  ring

theorem killed_iff (ha : d * a = a') (X : R.C) : w.Killed a' X ↔ v.Killed a X :=
  and_congr (h.reshape.le h.reshape.zero ha).symm
    ((h.reshape.carries_trans h.reshape.zero ha (IsoA.refl _)).eq_zero_iff
      (fun _ _ _ _ k => k))

theorem isLocal_iff (X : R.C) : w.IsLocal X ↔ v.IsLocal X := by
  constructor
  · rintro ⟨a', k⟩
    exact ⟨_, (h.killed_iff (mul_div_cancel₀ _ d.property.ne') X).mp k⟩
  · rintro ⟨a, k⟩
    exact ⟨_, (h.killed_iff rfl X).mpr k⟩

theorem coprime_iff {d'} {v' : R.Place} {w' : (R.scale c).Place} (h' : v'.Scales w' d') :
    w.Coprime w' ↔ v.Coprime v' := by
  constructor
  · intro k a b p q
    exact (k _ _ _ _).of_iso
      ((h.windowIso (a := a) (b := b) rfl rfl).tensor
        (h'.windowIso (a := p) (b := q) rfl rfl))
  · intro k a b p q
    let i := h.windowIso (mul_div_cancel₀ a d.property.ne') (mul_div_cancel₀ b d.property.ne')
    let j := h'.windowIso (mul_div_cancel₀ p d'.property.ne') (mul_div_cancel₀ q d'.property.ne')
    exact IsZeroA.of_iso (k (a/d) (b/d) (p/d') (q/d')) (i.tensor j).symm

theorem mapIso_shift (ha : d * a = a') (A : R.Bundle) :
    ((A.shift v a).scale c).mapIso ((A.scale c).shift w a') (h.shiftIso ha A.obj) =
      .refl _ := by
  have k := h.reshape.cmp_shift ha A (A.scale c) (.refl _)
  erw [scaleMap_cmp, AddMap.cmp] at k
  apply IsoA.ext
  have p := congrArg IsoA.hom k
  rw [Bundle.mapIso_hom, Bundle.map, scaleMap_iso] at p
  exact p

theorem map_shift_hom (ha : d * a = a') (A : R.Bundle) :
    ((A.shift v a).scale c).map ((A.scale c).shift w a') (h.shiftIso ha A.obj).hom =
      aid _ :=
  congrArg IsoA.hom (h.mapIso_shift ha A)

theorem map_shift_inv (ha : d * a = a') (A : R.Bundle) :
    ((A.scale c).shift w a').map ((A.shift v a).scale c) (h.shiftIso ha A.obj).inv =
      aid _ :=
  congrArg IsoA.inv (h.mapIso_shift ha A)

variable (ha : d * a = a') (hb : d * b = b') (X : R.C)

theorem trans_square :
    (h.shiftIso ha X).hom ≫ₐ w.trans a' b' X =
      v.trans a b X ≫ₐ (h.shiftIso hb X).hom :=
  (h.reshape.carries_trans ha hb (.refl _)).comm.symm

theorem proj_square :
    (h.shiftIso hb X).hom ≫ₐ w.proj a' b' X =
      v.proj a b X ≫ₐ (h.reduceIso ha hb X).hom :=
  (h.reshape.carries_proj ha hb (.refl _)).comm.symm

theorem slide_square {s t s' t' : ℝ} (hs : d * s = s') (ht : d * t = t') :
    (h.reduceIso ha hb X).hom ≫ₐ w.slide a' b' s' t' X =
      v.slide a b s t X ≫ₐ (h.reduceIso hs ht X).hom :=
  (h.reshape.carries_slide (fun _ _ _ _ k => k) ha hb hs ht (.refl _)).comm.symm

variable {X}

theorem shift_nat {Y : R.C} (f : Mor X Y) :
    (h.shiftIso ha X).hom ≫ₐ (w.shift a').map f =
      (v.shift a).map f ≫ₐ (h.shiftIso ha Y).hom :=
  (h.reshape.shiftAI ha).natural f |>.symm

theorem reduce_nat {Y : R.C} (f : Mor X Y) :
    (h.reduceIso ha hb X).hom ≫ₐ (w.reduce a' b').map f =
      (v.reduce a b).map f ≫ₐ (h.reduceIso ha hb Y).hom :=
  (h.reshape.reduceAI ha hb).natural f |>.symm

end Scales
end Place
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
