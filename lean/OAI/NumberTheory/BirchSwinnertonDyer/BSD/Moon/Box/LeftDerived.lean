module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Left
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Cart

/-!
# Étale left: derived adjunction

The adjunction descends directly: pull respects termwise injectives
because its left adjoint preserves raw Monic.

The derived adjunction API adapts the dual API in `DerivedPush.lean`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Moon

open Plate

namespace Box

variable {X Y Z : Land} {A C : Box X} {B B' B'' : Box Y} {f : Y ⟶ X} {i : ℤ}

theorem Inj.pull (h : A.Inj) (hf : Et f) : (pull f A).Inj where
  extend {B B' u} d m t := by
    obtain ⟨s,e⟩ := h.extend ((leftMap hf).deg₀ d) (m.leftMap hf)
      ((rawCocartLeft hf B).desc t)
    exact ⟨(rp f s).comp (toLeft hf B'), by
      rw [raw.comp_assoc, ← leftMap_to, ← raw.comp_assoc, ← raw.rp_comp, e, RawCocart.fac]⟩

namespace RawCocart

variable {e : B.raw (pull f A)}

private theorem cocartInj (k : RawCocart f e) (h : C.Inj) (g : (pull f C).Inj) :
    Function.Bijective (cocartMap (C:=C) f (dcl e)) := by
  apply ((h.bij_toD A).of_comp_iff _).mp
  have w : cocartMap (C:=C) f (dcl e) ∘ toD = toD ∘ k.forward.H := by
    funext t
    obtain ⟨u,c,rfl⟩ := DG.exists_cl _ t
    rw [Function.comp_apply, Function.comp_apply, toD_cl, DG.Hom.H_cl, toD_cl,
      cocartMap_apply, pb_dcl _ c, ← dcl_comp ((rp f).cycle c) k.closed.cyc]
    rfl
  rw [w]
  exact (g.bij_toD B).comp (k.forward.qi_of_bijective (k.bij C))

theorem cocartOfInj (k : RawCocart f e) (h : ∀ C : Box X, C.Inj → (pull f C).Inj) :
    Cocart f (dcl e) := by
  refine ⟨k.closed.deg_dcl, fun C ↦ ?_⟩
  change Function.Bijective (cocartMap _ _)
  apply ((bij_post B (pb f (dcl C.embed))).of_comp_iff' _).mp
  have w : Box.post (pb f (dcl C.embed)) ∘ cocartMap f (dcl e) =
      cocartMap f (dcl e) ∘ Box.post (dcl C.embed) := by
    ext; simp
  rw [w]
  exact (k.cocartInj C.inj_resolve (h _ C.inj_resolve)).comp (bij_post ..)

theorem cocart (k : RawCocart f e) (hf : Et f) : Cocart f (dcl e) :=
  k.cocartOfInj (fun _ h ↦ h.pull hf)

theorem dcl_desc (k : RawCocart f e) (l : Cocart f (dcl e))
    {u : B.raw (pull f C)} (cu : (B.raw (pull f C)).Cycle u) :
    dcl (k.desc u) = l.desc (dcl u) := by
  rw [l.eq_desc_iff, pb_dcl _ (k.desc.cycle cu),
    ← dcl_comp ((rp f).cycle (k.desc.cycle cu)) k.closed.cyc, fac]

end RawCocart

section

variable (hf : Et f)

def lunit (B : Box Y) : B ⟶ pull f (left hf B) := dcl (toLeft hf B)

theorem cocartLeft (B : Box Y) : Cocart f (lunit hf B) :=
  (rawCocartLeft hf B).cocart hf

@[simp] theorem dcl_toLeft (B : Box Y) : dcl (toLeft hf B) = lunit hf B := rfl

@[simp] theorem deg_lunit (B : Box Y) : Deg 0 (lunit hf B) := (cocartLeft hf B).deg

/-- Derived left adjunction (upstairs to downstairs). -/
def ladj : (B ⟶ pull f A) ≃+ (left hf B ⟶ A) :=
  (cocartLeft hf B).equiv

variable {u : B ⟶ pull f A} {hf}

theorem cocartLeft_desc (hf : Et f) (u : B ⟶ pull f A) :
    (cocartLeft hf B).desc u = ladj hf u := rfl

@[simp] theorem ladj_symm_apply (v : left hf B ⟶ A) :
    (ladj hf).symm v = lunit hf B ≫ pb f v := rfl

@[simp] theorem ladj_lunit_pb (v : left hf B ⟶ A) :
    ladj hf (lunit hf B ≫ pb f v) = v :=
  (cocartLeft hf B).desc_pb _

theorem ladj_eq_iff {v : left hf B ⟶ A} :
    ladj hf u = v ↔ u = lunit hf B ≫ pb f v :=
  (cocartLeft hf B).desc_eq_iff

theorem eq_ladj_iff {v : left hf B ⟶ A} :
    v = ladj hf u ↔ lunit hf B ≫ pb f v = u :=
  (cocartLeft hf B).eq_desc_iff

variable (hf)

@[reassoc (attr := simp)] theorem ladj_fac (u : B ⟶ pull f A) :
    lunit hf B ≫ pb f (ladj hf u) = u :=
  (cocartLeft hf B).desc_fac _

@[simp] theorem ladj_lunit (B : Box Y) :
    ladj hf (lunit hf B) = 𝟙 _ :=
  (cocartLeft hf B).desc_self

theorem Deg.ladj (du : Deg i u) : Deg i (ladj hf u) :=
  (cocartLeft hf B).deg_desc₀ du

@[simp] theorem deg_ladj : Deg i (ladj hf u) ↔ Deg i u := by
  refine ⟨fun d ↦ ?_, fun du ↦ du.ladj hf⟩
  simpa using (deg_lunit hf B).compL (d.pb f)

@[simp] theorem part_ladj (k) (u : B ⟶ pull f A) :
    part k (ladj hf u) = ladj hf (part k u) :=
  (cocartLeft hf B).part_desc₀ ..

@[simp] theorem odd_ladj (u : B ⟶ pull f A) :
    odd (ladj hf u) = ladj hf (odd u) :=
  (cocartLeft hf B).odd_desc₀ ..

@[simp] theorem par_ladj (k) (u : B ⟶ pull f A) :
    par k (ladj hf u) = ladj hf (par k u) :=
  (cocartLeft hf B).par_desc₀ ..

theorem Cocart.isIso_ladj (h : Cocart f u i) : IsIso (ladj hf u) :=
  (cocartLeft hf B).isIso_desc h

theorem cocart_iff_ladj (du : Deg i u) : Cocart f u i ↔ IsIso (ladj hf u) :=
  (cocartLeft hf B).iff_isIso_desc du

@[reassoc] theorem ladj_naturality_right (u : B ⟶ pull f A) (a : A ⟶ C) :
    ladj hf (u ≫ pb f a) = ladj hf u ≫ a :=
  (cocartLeft hf B).desc_natural ..

@[reassoc] theorem ladj_dcl {u : B.raw (pull f A)} (cu : (B.raw (pull f A)).Cycle u) :
    ladj hf (dcl u) = dcl ((rawCocartLeft hf B).desc u) :=
  ((rawCocartLeft hf B).dcl_desc (cocartLeft hf B) cu).symm

/-! ## Functoriality -/

def lm : (B ⟶ B') →+ (left hf B ⟶ left hf B') :=
  (ladj hf).toAddMonoidHom.comp (post (lunit hf B'))

@[simp] theorem ladj_comp_lunit (b : B ⟶ B') :
    ladj hf (b ≫ lunit hf B') = lm hf b := rfl

@[reassoc (attr := simp)] theorem lunit_nat (b : B ⟶ B') :
    lunit hf B ≫ pb f (lm hf b) = b ≫ lunit hf B' :=
  ladj_fac ..

theorem lm_eq_iff {hf : Et f} {b : B ⟶ B'} {v : left hf B ⟶ left hf B'} :
    lm hf b = v ↔ b ≫ lunit hf B' = lunit hf B ≫ pb f v :=
  ladj_eq_iff

@[reassoc] theorem ladj_naturality_left (b : B' ⟶ B) (u : B ⟶ pull f A) :
    ladj hf (b ≫ u) = lm hf b ≫ ladj hf u := by
  rw [ladj_eq_iff]
  simp

theorem ladj_square {u' : B' ⟶ pull f C} {a : A ⟶ C} {b : B ⟶ B'} :
    ladj hf u ≫ a = lm hf b ≫ ladj hf u' ↔ u ≫ pb f a = b ≫ u' := by
  rw [← ladj_naturality_right, ← ladj_naturality_left, (ladj hf).injective.eq_iff]

@[simp] theorem lm_id (B : Box Y) : lm hf (𝟙 B) = 𝟙 _ := by
  rw [lm_eq_iff]; simp

@[reassoc, simp] theorem lm_comp (b : B ⟶ B') (b' : B' ⟶ B'') :
    lm hf (b ≫ b') = lm hf b ≫ lm hf b' := by
  rw [lm_eq_iff]; simp

@[simp] theorem lm_eqToHom (e : B = B') :
    lm hf (eqToHom e) = eqToHom (congrArg (left hf) e) := by
  subst e; exact lm_id ..

instance (b : B ⟶ B') [IsIso b] : IsIso (lm hf b) :=
  ⟨lm hf (inv b), by rw [← lm_comp]; simp, by rw [← lm_comp]; simp⟩

@[simp] theorem lm_inv (b : B ⟶ B') [IsIso b] :
    lm hf (inv b) = inv (lm hf b) := by
  rw [← cancel_epi (lm hf b), ← lm_comp]; simp

theorem Deg.lm {b : B ⟶ B'} (db : Deg i b) : Deg i (lm hf b) :=
  (db.compR (deg_lunit hf B')).ladj hf

@[simp] theorem part_lm (k) (b : B ⟶ B') :
    part k (lm hf b) = lm hf (part k b) := by
  rw [← ladj_comp_lunit, part_ladj, (deg_lunit hf B').comp_part₀, ladj_comp_lunit]

@[simp] theorem par_lm (k) (b : B ⟶ B') :
    par k (lm hf b) = lm hf (par k b) := by
  rw [← ladj_comp_lunit, par_ladj, par_comp, (deg_lunit hf B').par]
  simp

@[simp] theorem odd_lm (b : B ⟶ B') :
    odd (lm hf b) = lm hf (odd b) :=
  par_lm hf 1 _

@[reassoc] theorem lm_dcl {u : B.raw B'} (cu : (B.raw B').Cycle u) :
    lm hf (dcl u) = dcl (leftMap hf u) := by
  rw [← ladj_comp_lunit, ← dcl_toLeft, ← dcl_comp (closed_toLeft hf B').cyc cu]
  exact ladj_dcl hf (mulPair.cycle (closed_toLeft hf B').cyc cu)

/-! ## Counit -/

def lev (A : Box X) : left hf (pull f A) ⟶ A := ladj hf (𝟙 _)

@[simp] theorem ladj_id (A : Box X) :
    ladj hf (𝟙 (pull f A)) = lev hf A := rfl

@[simp] theorem deg_lev (A : Box X) : Deg 0 (lev hf A) :=
  (deg_id _).ladj hf

@[reassoc] theorem ladj_ev (u : B ⟶ pull f A) :
    ladj hf u = lm hf u ≫ lev hf A := by
  simpa using ladj_naturality_left hf u (𝟙 _)

@[reassoc] theorem ladj_pb (a : A ⟶ C) :
    ladj hf (pb f a) = lev hf A ≫ a := by
  simpa using ladj_naturality_right hf (𝟙 _) a

@[reassoc] theorem lev_nat (a : A ⟶ C) :
    lm hf (pb f a) ≫ lev hf C = lev hf A ≫ a := by
  rw [← ladj_pb, ladj_ev]

@[reassoc (attr := simp)] theorem lunit_pb_lev (A : Box X) :
    lunit hf (pull f A) ≫ pb f (lev hf A) = 𝟙 _ :=
  ladj_fac ..

@[reassoc (attr := simp)] theorem lm_lunit_lev (B : Box Y) :
    lm hf (lunit hf B) ≫ lev hf _ = 𝟙 _ := by
  rw [← ladj_ev, ladj_lunit]

@[simp] theorem dcl_fromLeft (A : Box X) : dcl (fromLeft hf A) = lev hf A := by
  rw [← ladj_id, ← dcl_rid, ladj_dcl hf (closed_rid _).cyc]
  rfl

instance [IsIso f] (B : Box Y) : IsIso (lunit hf B) :=
  (cocartLeft hf B).isIso

instance [IsIso f] (A : Box X) : IsIso (lev hf A) :=
  (cocart_id f A).isIso_ladj hf

end

/-! ## Composite -/

section

variable {g : Z ⟶ Y} (hg : Et g) (hf : Et f)

def lcomp (E : Box Z) :
    left (hg.comp hf) E ⟶ left hf (left hg E) :=
  ladj (hg.comp hf) (lunit hg E ≫ pb g (lunit hf _))

instance (E : Box Z) : IsIso (lcomp hg hf E) :=
  ((cocartLeft hf _).comp (cocartLeft hg E)).isIso_ladj (hg.comp hf)

@[simp] theorem deg_lcomp (E : Box Z) : Deg 0 (lcomp hg hf E) :=
  ((cocartLeft hf _).comp (cocartLeft hg E)).deg.ladj (hg.comp hf)

@[reassoc] theorem lunit_lcomp (E : Box Z) :
    lunit (hg.comp hf) E ≫ pb (g ≫ f) (lcomp hg hf E) =
      lunit hg E ≫ pb g (lunit hf _) :=
  ladj_fac ..

@[reassoc] theorem ladj_comp {E : Box Z} (u : E ⟶ pull (g ≫ f) A) :
    ladj (hg.comp hf) u = lcomp hg hf E ≫ ladj hf (ladj hg u) := by
  rw [ladj_eq_iff, pb_comp, lunit_lcomp_assoc, comp_pb, ← pb_comp,
    ladj_fac, ladj_fac]

@[reassoc] theorem lcomp_nat {E E' : Box Z} (u : E ⟶ E') :
    lm (hg.comp hf) u ≫ lcomp hg hf E' =
      lcomp hg hf E ≫ lm hf (lm hg u) := by
  apply (cocartLeft (hg.comp hf) E).ext
  simp [lunit_lcomp]
  rw [lunit_lcomp_assoc, comp_pb, ← pb_comp, lunit_nat]
  simp

end

/-! ## Change of étale arrow by equality -/

variable (hf : Et f) {f' f'' : Y ⟶ X} (hf' : Et f') (hf'' : Et f'')

@[instance_reducible]
def leq (h : f=f') (B : Box Y) : left hf B ⟶ left hf' B :=
  eqToHom (by subst h; rfl)

@[simp] theorem leq_refl (B : Box Y) : leq hf hf rfl B = 𝟙 _ := rfl

instance (h : f=f') (B : Box Y) : IsIso (leq hf hf' h B) := by
  subst h; rw [leq_refl]; infer_instance

@[simp] theorem deg_leq (h : f=f') (B : Box Y) : Deg 0 (leq hf hf' h B) :=
  deg_eqToHom _

@[simp] theorem inv_leq (h : f=f') (B : Box Y) :
    inv (leq hf hf' h B) = leq hf' hf h.symm B := by
  subst h; simp

@[reassoc (attr := simp)] theorem leq_trans (h : f=f') (j : f'=f'') (B : Box Y) :
    leq hf hf' h B ≫ leq hf' hf'' j B = leq hf hf'' (h.trans j) B := by
  subst h; subst j; simp

@[reassoc] theorem leq_nat (h : f=f') (b : B ⟶ B') :
    lm hf b ≫ leq hf hf' h B' = leq hf hf' h B ≫ lm hf' b := by
  subst h; simp

@[reassoc] theorem lunit_leq (h : f=f') (B : Box Y) :
    lunit hf B ≫ pb f (leq hf hf' h B) = lunit hf' B ≫ reindex h.symm _ := by
  subst h; simp

@[reassoc] theorem leq_ladj (h : f=f') (u' : B ⟶ pull f' A) :
    leq hf hf' h B ≫ ladj hf' u' = ladj hf (u' ≫ reindex h.symm A) := by
  subst h; simp

end Box
end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
