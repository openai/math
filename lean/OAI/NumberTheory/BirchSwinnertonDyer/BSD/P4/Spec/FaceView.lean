module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Faces
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Reading
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Mask

/-! # Cubical functoriality and comparisons after masking -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
open BSDSpec.Ports
open scoped ENNReal

namespace BSD.P4.Spec


open P3 BSDSpec.Laurent
open HomologicalComplex

variable {P : Plaza} {L : Alphabet P} {B : Board L ℂ} {D : Dock B}
variable {C : Type 1} [LargeCategory C] [Abelian C] {H : D.Obj ⥤ C}

namespace Cubes

variable {Y Z W : Test ⥤ D.Obj} (c : Cube Y H) (d : Cube Z H) (e : Cube W H)
variable {s : Finset ℕ}

lemma ext_face {T : C} {u v : T ⟶ c.F.obj s}
    (h : ∀ (x : Test) (h : s ⊆ x.face), u ≫ c.proj x h = v ≫ c.proj x h) :
    u = v :=
  (c.exact_face s (fun x h => v ≫ c.proj x h.ge)
    (fun f hx hy => by rw [Category.assoc,c.cone _ _ hy.ge])).unique
    (fun x _ => h x _) (fun _ _ => rfl)

lemma empty : IsZero (c.F.obj ∅) := by
  have ne (x : Test) : x.face ≠ ∅ := fun h => by simpa [h] using x.root_mem
  rw [IsZero.iff_id_eq_zero]
  exact (c.exact_face ∅ (fun _ _ => 0) (fun _ _ _ => zero_comp))
    |>.unique (fun x h => (ne x h).elim) (fun x h => (ne x h).elim)

lemma ext_term {T : C} {n : ℤ} {u v : T ⟶ c.chain.X n}
    (h : ∀ s, u ≫ c.π n s = v ≫ c.π n s) : u = v :=
  (c.product_term n (fun s _ => v ≫ c.π n s)).unique
    (fun s _ => h s) (fun _ _ => rfl)

variable (f : Y ⟶ Z) (g : Z ⟶ W)

private lemma face_exists (s : Finset ℕ) :
    ∃ a : c.F.obj s ⟶ d.F.obj s, ∀ x h,
      a ≫ d.proj x h = c.proj x h ≫ H.map (f.app x) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨0,fun _ _ => (empty c).eq_of_src ..⟩
  · refine d.larger_faces s hs _ ?_
    intro x y m hx hy
    rw [Category.assoc,← Functor.map_comp,← f.naturality,Functor.map_comp,
      ← Category.assoc,c.cone _ _ hy]

lemma map_exists : Nonempty (c.Map d f) := by
  choose a ha using face_exists c d f
  have natural {s t} (l : s ⊆ t) :
      c.F.map (homOfLE l) ≫ a t = a s ≫ d.F.map (homOfLE l) := by
    apply ext_face d
    intro x h
    rw [Category.assoc,ha,← Category.assoc,c.restrict,Category.assoc,d.restrict,ha]
  have (n : ℤ) : ∃ m : c.chain.X n ⟶ d.chain.X n,
      ∀ s, m ≫ d.π n s = c.π n s ≫ a s := by
    obtain ⟨m,h,_⟩ := d.product_term n (fun s _ => c.π n s ≫ a s)
    refine ⟨m,fun s => ?_⟩
    by_cases e : (s.card : ℤ) = n
    · exact h _ e
    · rw [c.zero _ _ e,d.zero _ _ e,comp_zero,zero_comp]
  choose m hm using this
  refine ⟨⟨⟨m,?_⟩,?_⟩⟩
  · rintro n _ rfl
    apply ext_term d
    intro s
    rw [Category.assoc,d.alternating,Category.assoc,hm,← Category.assoc,c.alternating]
    rw [Preadditive.comp_sum,Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Preadditive.comp_zsmul,Preadditive.zsmul_comp,← Category.assoc,hm,
      Category.assoc,Category.assoc,natural]
  · intro n s x h
    change m n ≫ _ = _
    rw [← Category.assoc,hm,Category.assoc,ha]

def cubeMap := (map_exists c d f).some

def arr := (cubeMap c d f).map

lemma arr_read (n s x h) : (arr c d f).f n ≫ d.π n s ≫ d.proj x h =
    c.π n s ≫ c.proj x h ≫ H.map (f.app x) :=
  (cubeMap c d f).reading ..

lemma eq_arr (u : c.chain ⟶ d.chain)
    (h : ∀ n s x h, u.f n ≫ d.π n s ≫ d.proj x h =
        c.π n s ≫ c.proj x h ≫ H.map (f.app x)) :
    u = arr c d f := by
  ext n
  exact ext_term d (fun s => ext_face d fun x hx => by rw [Category.assoc,h,
    Category.assoc,arr_read])

lemma arr_id : arr c c (𝟙 _) = 𝟙 _ :=
  (eq_arr _ _ _ _ (by simp)).symm

lemma arr_comp :
    arr c d f ≫ arr d e g = arr c e (f ≫ g) := by
  apply eq_arr
  intro n s x h
  rw [comp_f,Category.assoc,arr_read,← Category.assoc (d.π _ _),
    ← Category.assoc,arr_read,NatTrans.comp_app,Functor.map_comp]
  simp only [Category.assoc]

def shift (c' : Cube Y H) : c.chain ≅ c'.chain where
  hom := arr c c' (𝟙 _)
  inv := arr c' c (𝟙 _)
  hom_inv_id := by rw [arr_comp,Category.id_comp, arr_id]
  inv_hom_id := by rw [arr_comp,Category.id_comp, arr_id]

lemma arr_shift (c' : Cube Y H) (d' : Cube Z H) :
    arr c d f ≫ (shift d d').hom = (shift c c').hom ≫ arr c' d' f := by
  dsimp only [shift]
  rw [arr_comp,arr_comp,Category.comp_id,Category.id_comp]

end Cubes

abbrev cohom (H : D.Obj ⥤ C) [H.Additive] (n : ℤ) : Paired.Pair D.Obj ℤ ⥤ C :=
  Paired.Pair.mapFunctor _ H ⋙ Paired.Pair.complexFunctor .. ⋙ homologyFunctor _ _ n

variable [H.Additive]

abbrev readP (D : Dock B) (Q : Paired.Pair D.Obj ℤ) (H : D.Obj ⥤ C) [H.Additive] :
    (promote D Q).Reading H :=
  reading _ H

private lemma chart_eq {Q R : Paired.Pair C ℤ} (f : Q ⟶ R)
    (i m : ℤ) (hm : m = i) :
    eqToHom (congrArg (fun j => Q.R j ⊞ Q.R (i+1)) hm.symm) ≫
      biprod.map (f.f m) (f.f (i+1)) ≫
      eqToHom (congrArg (fun j => R.R j ⊞ R.R (i+1)) hm) =
      biprod.map (f.f i) (f.f (i+1)) := by
  subst m; simp

def readMap {Q R : Paired.Pair D.Obj ℤ} (f : Q ⟶ R) :
    (readP D Q H).Map (readP D R H) f.f where
  map := (Paired.Pair.complexFunctor ..).map ((Paired.Pair.mapFunctor _ H).map f)
  term i := by
    rw [Paired.Pair.complexFunctor_map_f]
    exact chart_eq ((Paired.Pair.mapFunctor _ H).map f) i _ (add_sub_cancel_right ..)


/-- Result of the formal face comparison for a single input. -/
structure Gaze (Y : Test ⥤ D.Obj) (Q : Paired.Pair D.Obj ℤ)
    (H : D.Obj ⥤ C) [H.Additive] where
  cube : Cube Y H
  iso (n) : cube.chain.homology n ≅ (cohom H n).obj Q

namespace Gaze

variable {Y Z : Test ⥤ D.Obj} {Q R : Paired.Pair D.Obj ℤ}
variable (v : Gaze Y Q H) (w : Gaze Z R H)

/-- Naturality for a given arrow on stars and corresponding arrow on pairs. -/
def Mirrors (f : Y ⟶ Z) (g : Q ⟶ R) : Prop :=
  ∀ n, homologyMap (Cubes.arr v.cube w.cube f) n ≫ (w.iso n).hom =
    (v.iso n).hom ≫ (cohom H n).map g

lemma mask_compare {e : Y ⟶ Y} {b : Q ⟶ Q} (hb : b ≫ b = b) (h : v.Mirrors v e b)
    (c : Cube Y H) (p : c.Map c e) (r : (promote D (Q.mask b hb)).Reading H) (n : ℤ) :
    Nonempty (image (homologyMap p.map n) ≅ r.chain.homology n) := by
  obtain ⟨k⟩ := reading_iso (readP D (Q.mask b hb) H) r
  let u := homologyMapIso (Cubes.shift c v.cube) n ≪≫ v.iso n
  let j : Arrow.mk (homologyMap p.map n) ≅ Arrow.mk ((cohom H n).map b) :=
    Arrow.isoMk u u (by
      change u.hom ≫ (cohom H n).map b = homologyMap p.map n ≫ u.hom
      simp only [u,Iso.trans_hom,homologyMapIso_hom]
      rw [Cubes.eq_arr _ _ _ _ p.reading,Category.assoc,← h n,← Category.assoc,
        ← homologyMap_comp,← Cubes.arr_shift,homologyMap_comp,Category.assoc])
  exact ⟨im.mapIso j ≪≫
    (Q.maskImageIso b hb H (Paired.std _) (Paired.std _) n).symm ≪≫ homologyMapIso k n⟩

end Gaze

lemma models {Y : Test ⥤ D.Obj} {Q : Paired.Pair D.Obj ℤ}
    {e : Y ⟶ Y} (he : e ≫ e = e) {b : Q ⟶ Q} (hb : b ≫ b = b)
    (hj : (promote D (Q.mask b hb)).Jumps)
    (h : ∀ (C : Type 1) [LargeCategory C] [Abelian C] [HasLimits C]
      (H : D.Obj ⥤ C) [H.Additive], ∃ v : Gaze Y Q H, v.Mirrors v e b) :
    Models Y e (promote D (Q.mask b hb)) where
  projector := he
  jumps := hj
  compare C _ _ _ H _ :=
    let ⟨v,hv⟩ := h C H
    ⟨⟨v.cube,Cubes.map_exists ..⟩,⟨reading ..⟩,v.mask_compare hb hv⟩

lemma masks {Q : Paired.Pair D.Obj ℤ} {b : Q ⟶ Q} (hb : b ≫ b = b)
    (ha : (promote D Q).Acts (promote D Q) b.f) :
    Masks (promote D Q) b.f (promote D (Q.mask b hb)) := by
  refine ⟨ha,Q.idem_f b hb,rfl,?_⟩
  simp only [promote,promoteB,Paired.Pair.mask_R,eqToHom_refl,Category.id_comp,Category.comp_id]
  intro i
  have h t := Q.mask_sub_get b hb t i
  refine ⟨?_,?_,?_,?_⟩
  · simpa using! h .a
  · simpa using! h .b
  · simpa using! h .c
  · simpa using! h .p

end BSD.P4.Spec

end OAI.NumberTheory.BirchSwinnertonDyer
