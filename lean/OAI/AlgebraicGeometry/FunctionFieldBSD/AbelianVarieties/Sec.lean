module

public import OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods.GroupSections
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Product


@[expose] public noncomputable section

open _root_.AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods.Sec

open AGp

variable {S T X Y : Scheme.{0}} {A B C D : AGp S}
    {s : X ⟶ S} {s' : Y ⟶ S}
    {R : Type} [CommRing R] {q : S.pt R}

lemma pull_map (f : Y ⟶ X) (hf : f ≫ s = s') (m : A ⟶ B) (x : Sec A s) :
    pull f hf (map m x) = map m (pull f hf x) := by
  ext1; simp

lemma toPt_pull {q : S.pt R} (x : X.pt R) (hx : x.hom ≫ s = q.hom) (a : Sec A s) :
    toPt (pull x.hom hx a) = atPt x (Scheme.pt.ext hx) a := rfl

lemma toPt_map (m : A ⟶ B) (a : Sec A q.hom) :
    toPt (map m a) = m.pt q (toPt a) :=
  AGp.evalOver_asOver m (overEquiv a).toMul

lemma map_ofPt (m : A ⟶ B) (a : A.pt q) :
    map m (ofPt a) = ofPt (m.pt q a) :=
  toPt.injective ((toPt_map ..).trans (by simp [ofPt]))

/-- Additivity in the homomorphism. -/
def mapAt (x : Sec A s) : (A ⟶ B) →+ Sec B s :=
  .mk' (fun m => map m x) (fun _ _ => map_addHom ..)

lemma map_zeroHom (x : Sec A s) : map (0 : A ⟶ B) x = 0 :=
  _root_.map_zero (mapAt (B := B) x)

lemma map_negHom (m : A ⟶ B) (x : Sec A s) : map (-m) x = - map m x :=
  _root_.map_neg (mapAt x) m

lemma map_subHom (m n : A ⟶ B) (x : Sec A s) :
    map (m - n) x = map m x - map n x :=
  _root_.map_sub (mapAt x) m n

lemma map_zsmulHom (n : ℤ) (m : A ⟶ B) (x : Sec A s) :
    map (n • m) x = n • map m x :=
  map_zsmul (mapAt x) n m

attribute [scoped simp] pull_map toPt_map map_ofPt map_zeroHom map_negHom map_subHom map_zsmulHom

/-- Section of the product. -/
def tup (x : Sec A s) (y : Sec B s) : Sec (A.prod B) s :=
  map (inl A B) x + map (inr A B) y

@[simp]
lemma map_fst_tup (x : Sec A s) (y : Sec B s) : map (fst A B) (tup x y) = x := by
  simp only [tup, map_add, ← map_comp, inl_fst, inr_fst, map_id, map_zeroHom, add_zero]

@[simp]
lemma map_snd_tup (x : Sec A s) (y : Sec B s) : map (snd A B) (tup x y) = y := by
  simp only [tup, map_add, ← map_comp, inl_snd, inr_snd, map_id, map_zeroHom, zero_add]

@[simp]
lemma tup_fst_snd (x : Sec (A.prod B) s) :
    tup (map (fst A B) x) (map (snd A B) x) = x := by
  rw [tup, ← map_comp, ← map_comp, ← map_addHom, prod_total, map_id]

lemma prod_ext {x y : Sec (A.prod B) s} (h : map (fst A B) x = map (fst A B) y)
    (k : map (snd A B) x = map (snd A B) y) :
    x = y := by rw [← tup_fst_snd x, h, k, tup_fst_snd]

@[simp]
lemma pull_tup (f : Y ⟶ X) (hf : f ≫ s = s') (x : Sec A s) (y : Sec B s) :
    pull f hf (tup x y) = tup (pull f hf x) (pull f hf y) := by
  simp [tup, pull_map]

@[simp]
lemma atPt_tup (z : X.pt R) (hz : s.pt z = q) (x : Sec A s) (y : Sec B s) :
    atPt z hz (tup x y) = pairPt (atPt z hz x) (atPt z hz y) := by
  rw [← pairPt_fst_snd (atPt z hz (tup x y)), ← atPt_map, ← atPt_map]
  simp only [map_fst_tup, map_snd_tup]

@[simp]
lemma toPt_tup (x : Sec A q.hom) (y : Sec B q.hom) :
    toPt (tup x y) = pairPt (toPt x) (toPt y) := by
  rw [← pairPt_fst_snd (toPt (tup x y)), ← toPt_map, ← toPt_map]
  simp only [map_fst_tup, map_snd_tup]

lemma map_pair (f : A ⟶ B) (g : A ⟶ C) (x : Sec A s) :
    map (AGp.pair f g) x = tup (map f x) (map g x) :=
  prod_ext (by rw [← map_comp, pair_fst, map_fst_tup])
    (by rw [← map_comp, pair_snd, map_snd_tup])

@[simp]
lemma map_prodMap_tup (f : A ⟶ C) (g : B ⟶ D) (x : Sec A s) (y : Sec B s) :
    map (prodMap f g) (tup x y) = tup (map f x) (map g y) :=
  prod_ext (by rw [← map_comp, prodMap_fst, map_comp, map_fst_tup, map_fst_tup])
    (by rw [← map_comp, prodMap_snd, map_comp, map_snd_tup, map_snd_tup])

lemma hom_tup_fst (x : Sec A s) (y : Sec B s) :
    (tup x y).hom ≫ Limits.pullback.fst A.alg.π B.alg.π = x.hom := by
  have := congrArg hom (map_fst_tup x y)
  rw [map_hom, AGp.fst_alg] at this
  exact this

lemma hom_tup_snd (x : Sec A s) (y : Sec B s) :
    (tup x y).hom ≫ Limits.pullback.snd A.alg.π B.alg.π = y.hom := by
  have := congrArg hom (map_snd_tup x y)
  rw [map_hom, AGp.snd_alg] at this
  exact this

lemma hom_tup (x : Sec A s) (y : Sec B s) :
    (tup x y).hom =
      Limits.pullback.lift x.hom y.hom (x.over.trans y.over.symm) :=
  Limits.pullback.hom_ext ((hom_tup_fst ..).trans (Limits.pullback.lift_fst ..).symm)
    ((hom_tup_snd ..).trans (Limits.pullback.lift_snd ..).symm)

section

variable {A' B' : AGp T} {u : S ⟶ T} {t : X ⟶ T}

lemma cart_natural (a : Cart u A A') (b : Cart u B B') (h : s ≫ u = t)
    (f : A ⟶ B) (f' : A' ⟶ B') (w : a.Comm b f f') (x : Sec A s) :
    cart b h (map f x) = map f' (cart a h x) := by
  ext1
  simp only [cart_hom, map_hom, Category.assoc]
  rw [w]

@[simp]
lemma cart_prod_tup (a : Cart u A A') (b : Cart u B B') (h : s ≫ u = t)
    (x : Sec A s) (y : Sec B s) :
    cart (a.prod b) h (tup x y) = tup (cart a h x) (cart b h y) :=
  prod_ext (by rw [← cart_natural _ _ _ _ _ (a.comm_fst b), map_fst_tup, map_fst_tup])
    (by rw [← cart_natural _ _ _ _ _ (a.comm_snd b), map_snd_tup, map_snd_tup])

end
end OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods.Sec
