module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.Hom.BandStrict
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Map
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull

/-!
# Reading a prefix on a Laurent band

Generic calculation of the Color predicate, with the columns already expressed
as band maps. When the source column is a strict isomorphism the matching
condition reduces to one equation on the window. Then pass through matrices
to obtain the readout rule.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Chroma

open _root_.CategoryTheory CategoryTheory Limits Subobject P4.Wide

section Category

variable {D : Type*} [Category* D] [Abelian D]
  {T M X Y : D}

/-- Source exact, target up to a given tail. -/
def Leans (a : M ⟶ X) (b : M ⟶ Y) (L : Subobject Y) (x : T ⟶ X) (y : T ⟶ Y) : Prop :=
  ∃ z, x = z ≫ a ∧ imageSubobject (y - (z ≫ b)) ≤ L

lemma leans_iff {a : M ⟶ X} [Mono a] (b : M ⟶ Y) (L : Subobject Y)
    {x : T ⟶ X} (y : T ⟶ Y)
    {z} (hz : x = z ≫ a) :
    Leans a b L x y ↔ imageSubobject (y - (z ≫ b)) ≤ L := by
  subst x
  simp only [Leans, cancel_mono, exists_eq_left']

lemma transport {a : M ⟶ X} {b : M ⟶ Y} {L : Subobject Y} {x : T ⟶ X} {y : T ⟶ Y}
    {M' X' Y' : D} {a' : M' ⟶ X'} {b' : M' ⟶ Y'} {L' : Subobject Y'}
    {x' : T ⟶ X'} {y' : T ⟶ Y'}
    (s : M' ⟶ M) (f : X ⟶ X') (g : Y ⟶ Y') [IsIso s] [IsIso f] [IsIso g]
    (ha : a' = s ≫ a ≫ f) (hb : b' = s ≫ b ≫ g) (hl : push g L = L')
    (hx : x' = x ≫ f) (hy : y' = y ≫ g) :
    Leans a' b' L' x' y' ↔ Leans a b L x y := by
  subst a' b' L' x' y'
  unfold Leans
  simp only [← Category.assoc, cancel_mono, ← Preadditive.sub_comp, image_comp,
    push_le_push_iff]
  constructor
  · rintro ⟨z,h⟩; exact ⟨_, h⟩
  · rintro ⟨z,h⟩
    exact ⟨z ≫ inv s, by rwa [Category.assoc z, IsIso.inv_hom_id, Category.comp_id]⟩

end Category

section Window

universe v u
variable {D : Type u} [Category.{v} D] [Abelian D]
  [HasLimitsOfSize.{0,0} D] [HasColimitsOfSize.{0,0} D] [AB5OfSize.{0,0} D]
  {M X Y : Band D} {T : D} {k : ℝ}

lemma window_iff
    {a : M ⟶ X} {b : M ⟶ Y} (ha : a.StrictIso) (hb : b.Fits 1)
    {x : T ⟶ X.J 0} (y : T ⟶ Y.J 0)
    {w} (hw : x ≫ X.jetπ 0 k = w ≫ a.app (ha.fits.refl 0) (ha.fits.refl k)) :
    Leans a.mapL b.mapL (Y.depth k) (x ≫ X.jetι 0) (y ≫ Y.jetι 0) ↔
      y ≫ Y.jetπ 0 k = w ≫ b.app (hb.refl 0) (hb.refl k) := by
  have := ha.isIso
  let z := x ≫ Band.Hom.mapJ (m := inv a) (ha.inv_fits.refl 0)
  have hx : x ≫ X.jetι 0 = (z ≫ M.jetι 0) ≫ a.mapL := by
    unfold z
    rw [Category.assoc x, ← Band.Hom.jetι_mapL (inv a) (ha.inv_fits.refl 0)]
    simp [← Band.Hom.mapL_comp]
  have wz : w = z ≫ M.jetπ 0 k := by
    unfold z
    rw [Category.assoc, Band.Hom.mapJ_π _ _ (ha.inv_fits.refl k), ← Category.assoc, hw,
      Category.assoc, Band.Hom.app_inv_cancel, Category.comp_id]
  have : IsIso a.mapL :=
    ⟨(inv a).mapL, by simp [← Band.Hom.mapL_comp], by simp [← Band.Hom.mapL_comp]⟩
  rw [leans_iff _ _ _ hx, Category.assoc z, b.jetι_mapL (hb.refl 0),
    ← Category.assoc, ← Preadditive.sub_comp, image_comp, push_le_iff_le_pull,
    Band.pull_depth, image_le_kernel_iff, Preadditive.sub_comp, sub_eq_zero,
    wz, Category.assoc, b.mapJ_π _ (hb.refl k), Category.assoc z]

end Window

section Frame

variable {D : Type*} [Category* D] [Preadditive D]

open Classical in
structure Frame (I : Type) [Fintype I] (B X : D) where
  row : I → (X ⟶ B)
  col : I → (B ⟶ X)
  diag (j t) : col j ≫ row t = if j = t then 𝟙 _ else 0
  sum : ∑ i, row i ≫ col i = 𝟙 _

namespace Frame

variable {I : Type} [Fintype I] {B X T : D} (R : Frame I B X)

def map {C : Type*} [Category* C] [Preadditive C]
    (F : D ⥤ C) [F.Additive] : Frame I (F.obj B) (F.obj X) where
  row i := F.map (R.row i)
  col i := F.map (R.col i)
  diag j t := by rw [← F.map_comp, R.diag]; split <;> simp
  sum := by rw [← F.map_id, ← R.sum, F.map_sum]; simp

lemma cancel [Subsingleton I] (i : I) : R.row i ≫ R.col i = 𝟙 _ := by
  rw [← R.sum]
  symm
  exact Finset.sum_eq_single i (fun t _ h => (h (Subsingleton.elim ..)).elim) (by simp)

instance [Subsingleton I] (i : I) : IsIso (R.col i) :=
  ⟨_, by rw [R.diag, _root_.ite_eq_left rfl], R.cancel i⟩

lemma detect (u v : T ⟶ X) : u = v ↔ ∀ t, u ≫ R.row t = v ≫ R.row t := by
  refine ⟨fun h t => h =≫ _, fun h => ?_⟩
  rw [← Category.comp_id u, ← Category.comp_id v, ← R.sum]
  simp only [Preadditive.comp_sum, ← Category.assoc, h]

open Classical in
lemma via (u : T ⟶ X) (v : T ⟶ B) (j : I) :
    u = v ≫ R.col j ↔
      ∀ t, u ≫ R.row t = if t = j then v else 0 := by
  rw [R.detect]
  refine forall_congr' fun t => ?_
  rw [Category.assoc, R.diag, eq_comm (a := j)]
  split <;> simp

end Frame
end Frame

open Classical in
/-- Window test in Betti coordinates.
In the application `d` is the scalar-band projector and `e` identifies the scalar band with the
reduced arithmetic band. The columns `a` and `b` on the window are the
respective coordinate columns after this identification. -/
lemma test
    {D : Type*} [Category* D] [Abelian D]
    [HasLimitsOfSize.{0,0} D] [HasColimitsOfSize.{0,0} D] [AB5OfSize.{0,0} D]
    {M X Y : Band D} {B T : D} {k : ℝ}
    {I J : Type} [Fintype I] [Fintype J] [Subsingleton I]
    {a : M ⟶ X} {b : M ⟶ Y} {d : M ⟶ M}
    (ha : a.StrictIso) (hb : b.Fits 1) (hd : d.Fits 1)
    (e : M.B 0 k ≅ B)
    (R : Frame I B (X.B 0 k)) (S : Frame J B (Y.B 0 k))
    (i : I) (j : J)
    (colX : e.hom ≫ R.col i = a.app (ha.fits.refl 0) (ha.fits.refl k))
    (colY : e.hom ≫ S.col j = b.app (hb.refl 0) (hb.refl k))
    (x : T ⟶ X.J 0) (y : T ⟶ Y.J 0) :
    Leans a.mapL (d.mapL ≫ b.mapL) (Y.depth k) (x ≫ X.jetι 0) (y ≫ Y.jetι 0) ↔
      ∀ t, y ≫ Y.jetπ 0 k ≫ S.row t =
        if t = j then
          x ≫ X.jetπ 0 k ≫ R.row i ≫ e.inv ≫ d.app (hd.refl 0) (hd.refl k) ≫ e.hom
        else 0 := by
  let w := x ≫ X.jetπ 0 k ≫ R.row i ≫ e.inv
  have hw : x ≫ X.jetπ 0 k = w ≫ a.app (ha.fits.refl 0) (ha.fits.refl k) := by
    simp [w, ← colX, R.cancel]
  rw [← Band.Hom.mapL_comp, window_iff ha (hd.trans hb) y hw,
    ← Band.Hom.app_app (hd.refl 0) (hd.refl k) (hb.refl 0) (hb.refl k),
    ← colY]
  simpa only [w, Category.assoc] using
    S.via (y ≫ Y.jetπ 0 k)
      (w ≫ d.app (hd.refl 0) (hd.refl k) ≫ e.hom) j

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Chroma
