module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.BiextPt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FrameGrid.Side

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {ι : Type} [Fintype ι]

namespace FrameGrid

variable {A B A' B' A'' B'' : Type} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup A''] [AddCommGroup B'']

/-- A (covariant) map of grids, allowing change of coefficients. -/
structure Hom (P : FrameGrid R A B) (Q : FrameGrid S A' B')
    (φ : Rˣ →* Sˣ) (u : A →+ A') (v : B →+ B') where
  app : P.E → Q.E
  fst_app (x) : Q.fst (app x) = u (P.fst x)
  snd_app (x) : Q.snd (app x) = v (P.snd x)
  app_smul (r : Rˣ) (x : P.E) : app (r • x) = φ r • app x
  app_h {x y} : P.snd x = P.snd y → app (P.h.add x y) = Q.h.add (app x) (app y)
  app_v {x y} : P.fst x = P.fst y → app (P.v.add x y) = Q.v.add (app x) (app y)

namespace Hom

attribute [simp] fst_app snd_app app_smul

variable {P : FrameGrid R A B} {Q : FrameGrid S A' B'} {N : FrameGrid T A'' B''}
variable {φ : Rˣ →* Sˣ} {ψ : Sˣ →* Tˣ} {u : A →+ A'} {v : B →+ B'}
variable (F : P.Hom Q φ u v)

def refl (P : FrameGrid R A B) : P.Hom P (.id _) (.id _) (.id _) where
  app x := x
  fst_app _ := rfl
  snd_app _ := rfl
  app_smul _ _ := rfl
  app_h _ := rfl
  app_v _ := rfl

def flip : P.flip.Hom Q.flip φ v u where
  app := F.app
  fst_app := F.snd_app
  snd_app := F.fst_app
  app_smul := F.app_smul
  app_h := F.app_v
  app_v := F.app_h

def trans {w : A' →+ A''} {z : B' →+ B''} (D : Q.Hom N ψ w z) :
    P.Hom N (ψ.comp φ) (w.comp u) (z.comp v) where
  app x := D.app (F.app x)
  fst_app _ := by simp
  snd_app _ := by simp
  app_smul _ _ := by simp
  app_h h := by rw [F.app_h h,D.app_h (by simp [h])]
  app_v h := by rw [F.app_v h,D.app_v (by simp [h])]

open Side

def slice (b) : P.h.Slice b →+ Q.h.Slice (v b) :=
  AddMonoidHom.mk'
    (fun x => ⟨F.app x.val, by simp⟩)
    (fun _ _ => Slice.ext (F.app_h (by simp)))

lemma val_slice (b x) : (F.slice b x).val = F.app x.val := rfl

@[simp] lemma app_h_zero (b) : F.app (P.h.zero b) = Q.h.zero (v b) :=
  congrArg Slice.val (map_zero (F.slice b))

@[simp] lemma app_h_neg (x) : F.app (P.h.neg x) = Q.h.neg (F.app x) :=
  by exact congrArg Slice.val (map_neg (F.slice (P.snd x)) ⟨x,rfl⟩)

@[simp] lemma app_h_mul (n x) : F.app (P.h.mul n x) = Q.h.mul n (F.app x) := by
  simpa only [val_slice,val_zsmul] using
    congrArg Slice.val (map_zsmul (F.slice (P.snd x)) n ⟨x,rfl⟩)

lemma app_h_sum {x : ι → P.E} {b} (h : ∀ i, P.snd (x i) = b) :
    F.app (P.h.sum b x) = Q.h.sum (v b) (fun i => F.app (x i)) := by
  simpa only [val_slice,val_sum] using
    congrArg Slice.val (map_sum (F.slice b) (fun i => ⟨x i,h i⟩) Finset.univ)

@[simp] lemma app_v_zero (b) : F.app (P.v.zero b) = Q.v.zero (u b) :=
  F.flip.app_h_zero b

@[simp] lemma app_v_neg (x) : F.app (P.v.neg x) = Q.v.neg (F.app x) :=
  F.flip.app_h_neg x

@[simp] lemma app_v_mul (n x) : F.app (P.v.mul n x) = Q.v.mul n (F.app x) :=
  F.flip.app_h_mul n x

lemma app_v_sum {x : ι → P.E} {b} (h : ∀ i, P.fst (x i) = b) :
    F.app (P.v.sum b x) = Q.v.sum (u b) (fun i => F.app (x i)) :=
  F.flip.app_h_sum h

variable {x y : P.E}

lemma ratio (h : P.fst x = P.fst y) (k : P.snd x = P.snd y) :
    φ (P.ratio x y) = Q.ratio (F.app x) (F.app y) :=
  Q.eq_ratio _ (by rw [← F.app_smul,P.ratio_smul h k])

lemma inj (hφ : Function.Injective φ) (h : P.fst x = P.fst y) (k : P.snd x = P.snd y)
    (e : F.app x = F.app y) : x = y := by
  have he : P.ratio x y = 1 := hφ (by rw [F.ratio h k,e,Q.ratio_self,map_one])
  exact (P.ratio_smul h k).symm.trans (by rw [he,one_smul])

lemma injective (hφ : Function.Injective φ) (hu : Function.Injective u) (hv : Function.Injective v) :
    Function.Injective F.app := by
  intro x y e
  exact F.inj hφ (hu (by rw [← F.fst_app,← F.fst_app,e]))
    (hv (by rw [← F.snd_app,← F.snd_app,e])) e

end Hom
end FrameGrid

namespace Biext

variable {G H G' H' G'' H'' : GS R}
variable {f : R →+* S} {g : R →+* T}

def mapHom (P : Biext G H) (i : S →+* T) (hi : i.comp f = g) :
    (P.obj f).Hom (P.obj g) (Units.map i.toMonoidHom) (G.map i hi) (H.map i hi) :=
  ⟨P.map i hi,P.fst_map i hi,P.snd_map i hi,P.map_smul i hi,P.map_h i hi,P.map_v i hi⟩

/-- A (covariant) morphism of biextensions, inducing the identity on Gₘ. -/
structure Morphism (P : Biext G H) (Q : Biext G' H') (u : G ⟶ G') (v : H ⟶ H') where
  app {S : Type} [CommRing S] (f : R →+* S) : (P.obj f).E → (Q.obj f).E
  fst_app {S : Type} [CommRing S] (f : R →+* S) (x) :
    (Q.obj f).fst (app f x) = u.app f ((P.obj f).fst x)
  snd_app {S : Type} [CommRing S] (f : R →+* S) (x) :
    (Q.obj f).snd (app f x) = v.app f ((P.obj f).snd x)
  app_smul {S : Type} [CommRing S] (f : R →+* S) (r : Sˣ) (x : (P.obj f).E) :
    app f (r • x) = r • app f x
  app_h {S : Type} [CommRing S] (f : R →+* S) {x y} :
    (P.obj f).snd x = (P.obj f).snd y →
    app f ((P.obj f).h.add x y) = (Q.obj f).h.add (app f x) (app f y)
  app_v {S : Type} [CommRing S] (f : R →+* S) {x y} :
    (P.obj f).fst x = (P.obj f).fst y →
    app f ((P.obj f).v.add x y) = (Q.obj f).v.add (app f x) (app f y)
  naturality {S T : Type} [CommRing S] [CommRing T]
      {f : R →+* S} {g : R →+* T}
      (i : S →+* T) (hi : i.comp f = g) (x) :
    app g (P.map i hi x) = Q.map i hi (app f x)

namespace Morphism

attribute [simp] fst_app snd_app app_smul

variable {P : Biext G H} {Q : Biext G' H'} {N : Biext G'' H''}
variable {u : G ⟶ G'} {v : H ⟶ H'} {w : G' ⟶ G''} {z : H' ⟶ H''}

lemma ext {F D : P.Morphism Q u v}
    (h : ∀ {S : Type} [CommRing S] (f : R →+* S) (x), F.app f x = D.app f x) : F = D := by
  cases F; cases D; congr; funext; apply h

def refl (P : Biext G H) : P.Morphism P (𝟙 G) (𝟙 H) where
  app _ x := x
  fst_app _ _ := rfl
  snd_app _ _ := rfl
  app_smul _ _ _ := rfl
  app_h _ _ _ _ := rfl
  app_v _ _ _ _ := rfl
  naturality _ _ _ := rfl

variable (F : P.Morphism Q u v)

def flip : P.flip.Morphism Q.flip v u where
  app := F.app
  fst_app := F.snd_app
  snd_app := F.fst_app
  app_smul := F.app_smul
  app_h := F.app_v
  app_v := F.app_h
  naturality := F.naturality

def bc (a : R →+* S) : (P.bc a).Morphism (Q.bc a) (u.bc a) (v.bc a) where
  app b := F.app (b.comp a)
  fst_app _ := F.fst_app _
  snd_app _ := F.snd_app _
  app_smul _ := F.app_smul _
  app_h _ := F.app_h _
  app_v _ := F.app_v _
  naturality i hi := F.naturality i (right_whisker a hi)

def trans (D : Q.Morphism N w z) : P.Morphism N (u ≫ w) (v ≫ z) where
  app f x := D.app f (F.app f x)
  fst_app _ _ := by rw [D.fst_app,F.fst_app]; rfl
  snd_app _ _ := by rw [D.snd_app,F.snd_app]; rfl
  app_smul _ _ _ := by simp
  app_h _ _ _ h := by rw [F.app_h _ h,D.app_h _ (by simp [h])]
  app_v _ _ _ h := by rw [F.app_v _ h,D.app_v _ (by simp [h])]
  naturality _ _ _ := by rw [F.naturality,D.naturality]

variable (f : R →+* S)

def grid : (P.obj f).Hom (Q.obj f) (.id _) (u.app f) (v.app f) :=
  ⟨F.app f,F.fst_app f,F.snd_app f,F.app_smul f,F.app_h f,F.app_v f⟩

@[simp] lemma app_h_zero (b) :
    F.app f ((P.obj f).h.zero b) = (Q.obj f).h.zero (v.app f b) :=
  (F.grid f).app_h_zero b

@[simp] lemma app_h_neg (x) :
    F.app f ((P.obj f).h.neg x) = (Q.obj f).h.neg (F.app f x) :=
  (F.grid f).app_h_neg x

@[simp] lemma app_h_mul (n x) :
    F.app f ((P.obj f).h.mul n x) = (Q.obj f).h.mul n (F.app f x) :=
  (F.grid f).app_h_mul n x

lemma app_h_sum {x : ι → (P.obj f).E} {b} (h : ∀ i, (P.obj f).snd (x i) = b) :
    F.app f ((P.obj f).h.sum b x) = (Q.obj f).h.sum (v.app f b) (fun i => F.app f (x i)) :=
  (F.grid f).app_h_sum h

@[simp] lemma app_v_zero (b) :
    F.app f ((P.obj f).v.zero b) = (Q.obj f).v.zero (u.app f b) :=
  (F.grid f).app_v_zero b

@[simp] lemma app_v_neg (x) :
    F.app f ((P.obj f).v.neg x) = (Q.obj f).v.neg (F.app f x) :=
  (F.grid f).app_v_neg x

@[simp] lemma app_v_mul (n x) :
    F.app f ((P.obj f).v.mul n x) = (Q.obj f).v.mul n (F.app f x) :=
  (F.grid f).app_v_mul n x

lemma app_v_sum {x : ι → (P.obj f).E} {b} (h : ∀ i, (P.obj f).fst (x i) = b) :
    F.app f ((P.obj f).v.sum b x) = (Q.obj f).v.sum (u.app f b) (fun i => F.app f (x i)) :=
  (F.grid f).app_v_sum h

variable {x y : (P.obj f).E}

lemma ratio (h : (P.obj f).fst x = (P.obj f).fst y)
    (k : (P.obj f).snd x = (P.obj f).snd y) :
    (P.obj f).ratio x y = (Q.obj f).ratio (F.app f x) (F.app f y) :=
  (F.grid f).ratio h k

lemma inj (h : (P.obj f).fst x = (P.obj f).fst y)
    (k : (P.obj f).snd x = (P.obj f).snd y)
    (e : F.app f x = F.app f y) : x = y :=
  (F.grid f).inj Function.injective_id h k e

lemma injective (hu : Function.Injective (u.app f)) (hv : Function.Injective (v.app f)) :
    Function.Injective (F.app f) :=
  (F.grid f).injective Function.injective_id hu hv

end Morphism
end Biext
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
