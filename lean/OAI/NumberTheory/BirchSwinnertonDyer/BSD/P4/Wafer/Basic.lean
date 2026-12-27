module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Roll
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Pack
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.Coords
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Fast
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.RankSigma
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.RankGeom

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
namespace BSD.P4.Wafer
open Depth SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {C : Type*} [Category* C] [Preadditive C] {T : TameSys C} [T.Law]

/-! # Triangular and diagonal matrices on integer depths -/

structure Dia (T : TameSys C) where
  x : ℤ → C
  good : T.GoodObj (fun i : ℤ => ell i) x

class Sums (T : TameSys C) : Prop where
  exists_pack : ∃ P, T.Packs P

namespace Dia

variable {X Y Z : Dia T}

def subgroup (X Y : Dia T) : AddSubgroup (∀ i, X.x i ⟶ Y.x i) where
  carrier := {f | T.GoodMap (fun i : ℤ => i) f}
  zero_mem' := TameSys.Law.zero
  add_mem' := TameSys.Law.add
  neg_mem' := TameSys.Law.neg

instance : Category (Dia T) where
  Hom X Y := {f : ∀ i, X.x i ⟶ Y.x i // T.GoodMap (fun i : ℤ => i) f}
  id X := ⟨_, X.good.id.mono (Moderate.refl _).ell⟩
  comp f g := ⟨_, f.2.comp g.2⟩
  id_comp _ := Subtype.ext (funext fun _ => Category.id_comp _)
  comp_id _ := Subtype.ext (funext fun _ => Category.comp_id _)
  assoc _ _ _ := Subtype.ext (funext fun _ => Category.assoc ..)

@[ext] lemma ext {f g : X ⟶ Y} (h : ∀ i, f.val i = g.val i) : f = g :=
  Subtype.ext (funext h)

instance : Preadditive (Dia T) where
  homGroup X Y := inferInstanceAs (AddCommGroup ↥(subgroup X Y))
  add_comp _ _ _ _ _ _ := ext fun _ => Preadditive.add_comp ..
  comp_add _ _ _ _ _ _ := ext fun _ => Preadditive.comp_add ..

@[instance_reducible] def eval (i : ℤ) : Dia T ⥤ C where
  obj X := X.x i
  map f := f.val i

instance (i : ℤ) : (eval (T := T) i).Additive := ⟨by intros; rfl⟩

@[simp] lemma val_comp (f : X ⟶ Y) (g : Y ⟶ Z) (i) :
    (f ≫ g).val i = f.val i ≫ g.val i := rfl
@[simp] lemma val_id (X : Dia T) (i) : (𝟙 X : X ⟶ X).val i = 𝟙 _ := rfl
@[simp] lemma val_zero (i) : (0 : X ⟶ Y).val i = 0 := rfl
@[simp] lemma val_add (f g : X ⟶ Y) (i) : (f + g).val i = f.val i + g.val i := rfl
@[simp] lemma val_sum {J : Type*} (s : Finset J) (f : J → (X ⟶ Y)) (i) :
    (∑ j ∈ s, f j).val i = ∑ j ∈ s, (f j).val i := (eval i).map_sum f s

instance [Sums T] : HasFiniteBiproducts (Dia T) where
  out n := ⟨fun A => by
    obtain ⟨P,hP⟩ := Sums.exists_pack (T := T)
    let u (i : ℤ) := ell i
    let B i j := (A j).x i
    have h : T.GoodObj (fun s : Σ _ : ℤ, Fin n => u s.1) (fun s => B s.1 s.2) :=
      finite_cover (I := Σ _ : ℤ, Fin n)
        (fun e => T.GoodObj (fun i => u (e i).1) (fun i => B (e i).1 (e i).2))
        (fun h => h.reindex) .empty (fun p h h' => .glue p h h')
        (fun j i => ⟨i,j⟩) (fun j => (A j).good) (fun s => ⟨s.2,s.1,rfl⟩)
    apply hasBiproduct_of_total (f := A) {
      pt := ⟨_, hP.sum (.const _ _) (X := B) h⟩
      ι j := ⟨_, ((hP.ι (.const _ _) (X := B) h).reindex fun i => ⟨i,j⟩).mono (Moderate.refl _).ell⟩
      π j := ⟨_, ((hP.π (.const _ _) (X := B) h).reindex fun i => ⟨i,j⟩).mono (Moderate.refl _).ell⟩
      ι_π j k := by
        split
        · subst k; exact ext fun i => P.ι_π_self (B i) j
        · exact ext fun i => P.ι_π_ne (B i) ‹_›
    }
    refine ext fun i => ?_
    rw [val_sum]
    exact P.total (B i)⟩

abbrev seq (X : Dia T) : DSeq C :=
  ⟨Wide.Band.intShape,X.x⟩

lemma rseq (X : Dia T) : RSeq T X.seq where
  format := .const ..
  obj := by simpa only [abs_zero, zero_add] using X.good.reindex (fun p : Σ _ : Unit, ℤ => p.2)

end Dia

variable [RankCat C] [T.RankComplete]

structure Triangular {X Y : Dia T} (F : Mat X.seq Y.seq) : Prop where
  nd : F.Nondec
  cost : IsRMap T .G F

abbrev system (T : TameSys C) : MatSystem C (Dia T) where
  seq := Dia.seq
  good := Triangular

abbrev Tri (T : TameSys C) := (system T).Cat

instance : (system T).Law where
  isTop := inferInstance
  id X := ⟨.id _, _, .id X.rseq⟩
  zero X Y := ⟨.zero, .basic, .zero X.rseq Y.rseq⟩
  add := by
    rintro X Y F G ⟨f,_,p⟩ ⟨g,_,q⟩
    exact ⟨f.add g,_,p.add_sup q⟩
  neg := by
    rintro X Y F ⟨f,_,p⟩
    exact ⟨f.neg,_,p.neg⟩
  comp := by
    rintro X Y Z F G ⟨f,_,p⟩ ⟨g,_,q⟩
    exact ⟨f.comp g,_,p.comp q⟩
  pair f g := f.nd.drop.literal.pair g.nd.drop.literal
  triple f g h := f.nd.drop.literal.triple g.nd.drop.literal h.nd.drop.literal

@[instance_reducible] def fast : Tri T ⥤ Fast (Roll T) where
  obj X := ⟨Roll.of X.seq X.out.rseq⟩
  map f :=
    ⟨⟨f.mat,f.good.nd.drop.literal,⟨0,f.good.nd.drop.pushes⟩,f.good.cost⟩,f.good.nd.drop.pushes⟩

instance : (fast (T := T)).Additive := ⟨by intros; rfl⟩

instance : (fast (T := T)).Faithful where
  map_injective h := by
    have := congrArg (fun f => f.f.mat) h
    exact MatSystem.hom_ext this

omit [T.RankComplete] in
/-- Cost on a fixed diagonal, for matrices supported there.
Allowed displacement backwards or forwards. -/
lemma sparse {X Y : Dia T} (F : Mat X.seq Y.seq)
    (x y : ℤ → ℤ)
    (cover : ∀ i j : ℤ, F j i ≠ 0 → ∃ k, i = x k ∧ j = y k)
    (c : ℕ) (hx : ∀ i, i-c ≤ x i ∧ x i ≤ i+c) (hy : ∀ i, i-c ≤ y i ∧ y i ≤ i+c)
    (h : T.GoodMap (fun i : ℤ => i) (fun i => F (y i) (x i))) : IsRMap T .G F := by
  have bx (i : ℤ) : (x i : ℝ) ≤ i+c := by exact_mod_cast (hx i).2
  have by' (i : ℤ) : (i : ℝ)-c ≤ y i := by exact_mod_cast (hy i).1
  refine ⟨.basic, RWt.of_entries X.rseq Y.rseq (fun k => ⟨(),x k,y k⟩) ?_ ?_ ?_⟩
  · intro _ j i hij
    obtain ⟨k,rfl,rfl⟩ := cover i j hij
    exact ⟨k,rfl⟩
  · refine h.mono (((Poly.refl _).add (.const _ (c:ℝ))).of_le' fun i => ?_)
    change |(i:ℝ)| ≤ |(0:ℝ)| + ell (x i) + ell (y i) +
      max (-(x i:ℝ)) 0 + max (y i:ℝ) 0 + c
    rw [abs_zero, abs_le]
    constructor
    · linarith [ell_nonneg (x i), ell_nonneg (y i), bx i,
        le_max_left (-(x i:ℝ)) 0, le_max_right (y i:ℝ) 0]
    · linarith [ell_nonneg (x i), ell_nonneg (y i), by' i,
        le_max_right (-(x i:ℝ)) 0, le_max_left (y i:ℝ) 0]
  · refine Charged.of_literal (.const _ (2*(c:ℝ))) fun i _ => ?_
    change -Label.basic.phi (x i) (y i) ≤ _
    rw [Label.phi_basic, neg_neg]
    exact max_le (by linarith [bx i, by' i]) (by positivity)

variable {X Y Z : Tri T}

omit [T.Law] [T.RankComplete] in
lemma tri_zero (f : X ⟶ Y) {i j : ℤ} (h : j < i) : f j i = 0 :=
  by_contra fun hn => h.not_ge (f.good.nd hn)

omit [T.RankComplete] in
lemma slices (f : X ⟶ Y) {x y : ℤ → ℤ}
    (hx : Poly (fun i : ℤ => i) (fun i => x i))
    (hy : Poly (fun i : ℤ => i) (fun i => y i)) :
    T.GoodMap (fun i : ℤ => i) (fun i => f (y i) (x i)) := by
  obtain ⟨_,h⟩ := f.good.cost
  exact (h.entries.reindex (fun i => ⟨(),x i,y i⟩)).mono
    (((((Poly.const _ _).add hx.moderate.ell).add hy.moderate.ell).add
      (hx.neg.max (.const _ _))).add (hy.max (.const _ _)))

@[instance_reducible] def diag : Tri T ⥤ Dia T where
  obj X := X.out
  map f := ⟨_, slices f (x := id) (y := id) (.refl _) (.refl _)⟩
  map_id X := Dia.ext (fun i => Mat.id_self (X := X.seq) i)
  map_comp f g := Dia.ext fun i => by
    rw [Dia.val_comp]
    change (f.mat.comp g.mat) i i = _
    rw [Mat.comp_apply, tsum_eq_single i]
    · rfl
    · intro k h
      rcases lt_or_gt_of_ne (α := ℤ) h with l|l
      · rw [tri_zero f l, zero_comp]
      · rw [tri_zero g l, comp_zero]

instance : (diag (T := T)).Additive := ⟨by intros; rfl⟩

@[instance_reducible] def embed : Dia T ⥤ Tri T where
  obj A := ⟨A⟩
  map {A B} f := ⟨Mat.diag f.val,.diag _,by
    refine sparse _ id id ?_ 0 (by simp) (by simp) ?_
    · intro i j h
      have : j = i := by_contra fun e => h (Mat.diag_ne _ e)
      exact ⟨i,rfl,this⟩
    · simpa only [id_eq, Mat.diag_self] using f.property⟩
  map_id _ := rfl
  map_comp f g := MatSystem.hom_ext (by
    have := congrArg DSeq.Hom.mat
      (DSeq.diag_comp (S := Wide.Band.intShape) f.val g.val).symm
    exact this)

instance : (embed (T := T)).Additive where
  map_add {A B} f g := MatSystem.hom_ext (by
    change Mat.diag _ = Mat.diag _ + Mat.diag _
    ext i j
    by_cases h : i = j
    · subst i; simp
    · simp [h])

instance : (diag (T := T)).Full where
  map_surjective f :=
    ⟨embed.map f, Dia.ext (Mat.diag_self (S := Wide.Band.intShape) f.val)⟩

instance [Sums T] : HasFiniteBiproducts (Tri T) where
  out n := ⟨fun A =>
    let a i := (A i).out
    hasBiproduct_of_total (embed.mapBicone (biproduct.bicone a)) (by
      change ∑ j, embed.map (biproduct.π a j) ≫ embed.map (biproduct.ι a j) = 𝟙 _
      simp only [← Functor.map_comp, ← Functor.map_sum, biproduct.total, embed.map_id])⟩

/-- Unit diagonal. Use the depth geometric series, which even lands in
the triangular category (not just Laurent). -/
lemma unit_diag_iso (f : X ⟶ X) (h : diag.map f = 𝟙 _) : IsIso f := by
  let r := 𝟙 X - f
  have e : diag.map r = 0 := by rw [show r = _ from rfl, Functor.map_sub, diag.map_id, h, sub_self]
  have hr (j i) (hne : r j i ≠ 0) : X.d i < X.d j :=
    lt_of_le_of_ne (r.good.nd hne) fun hij => by
      change i = j at hij
      subst j
      exact hne (congrArg (fun m => m.val i) e)
  have raised := r.mat.raises_of_strict hr
  rw [show f = 𝟙 X - r from (sub_sub_cancel _ _).symm]
  exact MatSystem.isIso_sub_of_geom r raised
    ⟨raised.nondec_geom,r.good.cost.geom_strict hr⟩

instance : (diag (T := T)).ReflectsIsomorphisms where
  reflects {X Y} f _ := by
    let g : Y ⟶ X := embed.map (inv (diag.map f))
    have : IsIso g := embed.map_isIso _
    have : IsIso (f ≫ g) := unit_diag_iso _ (by
      have : diag.map g = inv (diag.map f) :=
        Dia.ext (Mat.diag_self (S := Wide.Band.intShape) (inv (diag.map f)).val)
      rw [Functor.map_comp, this, IsIso.hom_inv_id])
    exact IsIso.of_isIso_comp_right f g

end BSD.P4.Wafer

end OAI.NumberTheory.BirchSwinnertonDyer
