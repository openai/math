module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Derived

/-! Formulas for including affine infinitesimal boxes. -/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period

open CategoryTheory Inf

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    {s t : R} {d e : ℕ} (hs : t ∣ s) (hd : e ≤ d)

abbrev Raw (s : R) (d : ℕ) := (coeff s d).extend
abbrev loadBox (s : R) (d : ℕ) := (coeff s d).inj (A:=A)
abbrev unload : (Raw s d).Hom (Raw t e) := (drop hs hd).extend

variable (x : R →+* A) (y : R →+* B) (f : A →+* B)
  (h : ∀ r, f (x r) = y r) (w : sp f ≫ sp x = sp y)

lemma load_res (i a) :
    ((Raw s d).res (sp f) w).f i ((loadBox s d x).f i a) =
      (loadBox s d y).f i ((step x y f h dvd_rfl le_rfl).f i a) := by
  obtain rfl : f.comp x = y := RingHom.ext h
  let D := coeff s d
  apply (D.ev_bijective _ i).1

  erw [← D.ev_r x f, D.ev_inj, D.ev_inj]
  rfl

lemma load_drop (i a) :
    ((unload hs hd).app (sp x)).f i ((loadBox s d x).f i a) =
      (loadBox t e x).f i ((step x x (.id _) (fun _ => rfl) hs hd).f i a) := by
  apply ((coeff t e).ev_bijective _ i).1
  rw [loadBox,loadBox,AffCoeff.ev_inj]
  erw [← AddMonoidHom.comp_apply,← Cx.Hom.comp_f,(drop hs hd).ev x,
    Cx.Hom.comp_f,AddMonoidHom.comp_apply,(coeff s d).ev_inj x]
  rfl

lemma load_pass (i a) :
    ((unload hs hd).app (sp y)).f i (((Raw s d).res (sp f) w).f i ((loadBox s d x).f i a)) =
      (loadBox t e y).f i ((step x y f h hs hd).f i a) := by
  rw [load_res x y f h, load_drop]
  congr 1
  rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_f, step_comp _ _ _ _ _ _ _ _ _ _ _ h]
  rfl

lemma load_mul {i j k} (h : i+j=k) (a b) :
    ((Inf.prod s d).extend.app (sp x)).cup h ((loadBox s d x).f i a) ((loadBox s d x).f j b) =
      (loadBox s d x).f k ((mulbox s d x).cup h a b) := by
  apply ((coeff s d).ev_bijective _ _).1
  erw [(Inf.prod s d).ev x h, (coeff s d).ev_inj x,
    (coeff s d).ev_inj x,(coeff s d).ev_inj x]
  rfl

lemma atAff_res (i a) :
    ((Inf.Z s d).res (sp f) w).f i ((atAff s d x).f i a) =
      (atAff s d y).f i ((step x y f h dvd_rfl le_rfl).f i a) := by
  change _ = (((Raw ..).unit zariski).app _).f _ ((loadBox s d y).f _ _)
  rw [← load_res x y f h w,← Coeff.Hom.res]
  rfl

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period
