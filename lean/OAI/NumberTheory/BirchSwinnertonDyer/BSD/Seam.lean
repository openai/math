module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.FaceLimit.Exact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Subdivision.SubdivLimit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Face

/-!
# Exact squares

Anticommuting sign convention. Includes formal-face transport.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category
namespace BSD.P4

attribute [local instance] Abelian.hasFiniteBiproducts
variable {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
  {W X Y Z : C}

def Seam (f : W ⟶ X) (g : W ⟶ Y) (i : X ⟶ Z) (j : Y ⟶ Z) : Prop :=
  IsSES (biprod.lift f g) (biprod.desc i j)

namespace Seam

variable {f : W ⟶ X} {g : W ⟶ Y} {i : X ⟶ Z} {j : Y ⟶ Z}
variable (h : Seam f g i j)

lemma ses : Seam f g i j → IsSES (biprod.lift f g) (biprod.desc i j) := id

include h

@[reassoc]
lemma wi : f ≫ i = -(g ≫ j) := by
  rw [← add_eq_zero_iff_eq_neg, ← biprod.lift_desc]
  exact h.ses.zero


lemma hom_ext {A : C} (s t : Z ⟶ A) (hi : i ≫ s = i ≫ t) (hj : j ≫ s = j ≫ t) :
    s = t := by
  have := h.ses.epi
  rw [← cancel_epi (biprod.desc i j)]
  ext <;> simp [hi, hj]

section
variable {A : C} (a : X ⟶ A) (b : Y ⟶ A) (hab : f ≫ a + g ≫ b = 0)

def desc : Z ⟶ A :=
  h.ses.desc (biprod.desc a b) (by rwa [biprod.lift_desc])

@[reassoc]
lemma i_desc : i ≫ h.desc a b hab = a := by
  rw [← biprod.inl_desc_assoc i j, desc, h.ses.g_desc, biprod.inl_desc]

@[reassoc]
lemma j_desc : j ≫ h.desc a b hab = b := by
  rw [← biprod.inr_desc_assoc i j, desc, h.ses.g_desc, biprod.inr_desc]
end

omit h

/-! Change of coordinates in the middle sum. -/

section
variable {B : C}

lemma iff_via_iso (e : B ≅ X ⊞ Y) {u : W ⟶ B} {v : B ⟶ Z}
    (hi : u ≫ e.hom = biprod.lift f g)
    (hj : e.hom ≫ biprod.desc i j = v) :
    Seam f g i j ↔ IsSES u v := by
  constructor
  · intro h
    exact h.ses.of_iso (.refl _) e.symm (.refl _) (by simp [← hi]) (by simp [← hj])
  · intro h
    exact h.of_iso (.refl _) e (.refl _) (by simp [hi]) (by simp [hj])

lemma iff_via
    (p : B ⟶ X) (q : B ⟶ Y) (l : X ⟶ B) (r : Y ⟶ B)
    (lp : l ≫ p = 𝟙 _) (lq : l ≫ q = 0)
    (rp : r ≫ p = 0) (rq : r ≫ q = 𝟙 _)
    (t : p ≫ l + q ≫ r = 𝟙 _)
    {u : W ⟶ B} {v : B ⟶ Z}
    (up : u ≫ p = f) (uq : u ≫ q = g)
    (lv : l ≫ v = i) (rv : r ≫ v = j) :
    Seam f g i j ↔ IsSES u v := by
  let e : B ≅ X ⊞ Y :=
    { hom := biprod.lift p q
      inv := biprod.desc l r
      hom_inv_id := by rwa [biprod.lift_desc]
      inv_hom_id := by ext <;> simp [lp,lq,rp,rq] }
  refine iff_via_iso e ?_ ?_
  · ext <;> simp [e,up,uq]
  · simp [e,biprod.lift_desc, ← lv, ← rv, ← assoc, ← Preadditive.add_comp, t]
end

lemma mapped_iff (F : C ⥤ D) [F.Additive] :
    Seam (F.map f) (F.map g) (F.map i) (F.map j) ↔
    IsSES (F.map (biprod.lift f g)) (F.map (biprod.desc i j)) := by
  apply iff_via (F.map biprod.fst) (F.map biprod.snd)
    (F.map biprod.inl) (F.map biprod.inr)
  all_goals rw [← F.map_comp]
  all_goals try rw [← F.map_comp, ← F.map_add, biprod.total]
  all_goals simp

include h in
lemma map (F : C ⥤ D) [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    Seam (F.map f) (F.map g) (F.map i) (F.map j) :=
  have := F.additive_of_preserves_binary_products
  (mapped_iff F).mpr (h.ses.map _)

variable {J : Type*} [Category* J]
  {U V W' Z' : J ⥤ C} {f : U ⟶ V} {g : U ⟶ W'} {i : V ⟶ Z'} {j : W' ⟶ Z'}

lemma app (h : Seam f g i j) (k : J) :
    Seam (f.app k) (g.app k) (i.app k) (j.app k) :=
  h.map ((evaluation _ _).obj k)

lemma of_app (h : ∀ k, Seam (f.app k) (g.app k) (i.app k) (j.app k)) :
    Seam f g i j :=
  IsSES.of_app fun k => (mapped_iff ((evaluation _ _).obj k)).mp (h k)

end Seam

open P3.Stars

namespace Seam

variable {ι G : Type} [Group G] {p : Aster ι G → Prop} {b : Base ι G}
  [HasLimitsOfSize.{0,0} C] [AB5StarOfSize.{0,0} C]
  {W X Y Z : Subtype p ⥤ C}
  {f : W ⟶ X} {g : W ⟶ Y} {i : X ⟶ Z} {j : Y ⟶ Z}

/-- Exact squares on stars pass to the formal simplex. -/
lemma formal (h : Seam f g i j)
    (L : FaceLimit W) (M : FaceLimit X) (N : FaceLimit Y) (O : FaceLimit Z)
    (hw : Regular W b) (hx : Subdivision X) (hy : Subdivision Y) (hz : Subdivision Z) :
    Seam (L.map M f) (L.map N g) (M.map O i) (N.map O j) := by
  have hb := (hx.prod hy).transport (biprod.isoProd _ _).symm
  let K := FaceLimit.chosen hw.domain hb
  refine (iff_via (K.map M biprod.fst) (K.map N biprod.snd)
    (M.map K biprod.inl) (N.map K biprod.inr) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).mpr
    (L.isSES K O hw hb hz h.ses)
  all_goals simp [← FaceLimit.map_comp, ← FaceLimit.map_add]

end Seam


end BSD.P4

namespace BSD.P3.Stars.FaceLimit

variable {C : Type*} [Category* C] [HasZeroMorphisms C]
variable {ι G : Type} [Group G] {p q : Aster ι G → Prop} (k : p ≤ q)
    (low : ∀ {a b}, a ≤ b → q a → p b → p a)
    {X : Subtype q ⥤ C} (F : FaceLimit X)
    (zero : ∀ a, ¬p a.val → IsZero (X.obj a))

open Classical

private def deadFill {Z : C} (P : Aster ι G → Prop)
    (x : ∀ a : Subtype p, P a → (Z ⟶ X.obj ⟨_,k _ a.property⟩))
    (a : Subtype q) (h : P a) : Z ⟶ X.obj a :=
  if ha : p a then x ⟨a,ha⟩ h else 0

include low zero in
private lemma deadFill_w {Z : C} (P : Aster ι G → Prop)
    (x : ∀ a : Subtype p, P a → (Z ⟶ X.obj ⟨_,k _ a.property⟩))
    (hx : ∀ (a b : Subtype p) (ab : a ≤ b) ha hb,
      x a ha ≫ X.map (homOfLE ab) = x b hb)
    (a b : Subtype q) (ab : a ≤ b) (ha hb) :
    deadFill k P x a ha ≫ X.map (homOfLE ab) = deadFill k P x b hb := by
  by_cases h : p b
  · rw [deadFill, _root_.dite_eq_left (low ab a.property h), deadFill, _root_.dite_eq_left h]
    exact hx ⟨_,low ab a.property h⟩ ⟨_,h⟩ ab ha hb
  · exact (zero b h).eq_of_tgt ..


/-- Restrict along a lower set outside which values are zero, without
changing the face diagram. -/
def dropDead : FaceLimit ((restrict k).obj X) where
  diagram := F.diagram
  proj a ha := F.proj ⟨_,k _ a.property⟩ ha
  map_proj i a ha := F.map_proj i ⟨_,k _ a.property⟩ ha
  proj_map ab ha := F.proj_map (homOfLE (leOfHom ab)) ha
  hom_ext h := F.hom_ext fun a ha => by
    by_cases pa : p a
    · exact h ⟨_,pa⟩ ha
    · exact (zero a pa).eq_of_tgt ..
  liftExists {s} _ x hx := by
    obtain ⟨l,e⟩ := F.liftExists (s := s) (deadFill k (fun a => a.face = s) x) (fun ab ha hb =>
      deadFill_w k low zero (fun a => a.face = s) x (fun _ _ i => hx (homOfLE i)) _ _ (leOfHom ab) ha hb)
    refine ⟨l, fun a ha => ?_⟩
    refine (e ⟨_,k _ a.property⟩ ha).trans ?_
    rw [deadFill, _root_.dite_eq_left a.property]
  postExists {s} hs _ x hx := by
    obtain ⟨l,e⟩ := F.postExists hs (deadFill k (fun a => s ⊆ a.face) x) (fun ab ha =>
      deadFill_w k low zero (fun a => s ⊆ a.face) x (fun _ _ i ha _ => hx (homOfLE i) ha) _ _ (leOfHom ab) ha _)
    refine ⟨l, fun a ha => ?_⟩
    refine (e ⟨_,k _ a.property⟩ ha).trans ?_
    rw [deadFill, _root_.dite_eq_left a.property]

end BSD.P3.Stars.FaceLimit

end OAI.NumberTheory.BirchSwinnertonDyer
