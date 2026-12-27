module

public import OAI.NumberTheory.BirchSwinnertonDyer.Unary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Motion.Seal
public import Mathlib.Basic.Real.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Motion.Letters
import Mathlib.Algebra.Order.Group.Lattice

/-!
# Spectator homogeneity via biproducts

`Audience.scene` gives the exact structure used for spectator placements. When a page
splits along one axis, the two transition maps exhibit its value as a biproduct.

Contents:

- The spectator scene
- Boxes of positive width only
-/

/-!
## The spectator scene

For the placement comparison the mobility condition is much simpler:
a family of arrows, satisfying binary sum conditions. It will be applied
to varying the positive spectator rectangle in a single fixed axes window.
Thus the relevant width-ratio isomorphisms are available as natural
transformations in the scene.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

open _root_.CategoryTheory CategoryTheory Limits Preadditive

namespace BSD.P4.Motion

open scoped ZeroObject

section Basic

variable {M C D : Type*} [Category* M] [Category* C] [Category* D]
variable [Preadditive M] [Preadditive C] [Preadditive D]
variable {F : M ⥤ C} [F.Additive] {G H : C ⥤ D} [G.Additive] [H.Additive]

open SharedCat

omit [Preadditive M] [Preadditive C] [Preadditive D] [F.Additive] [G.Additive] [H.Additive] in
lemma test_mono {X Y : M} (τ : F ⋙ G ⟶ F ⋙ H) {i : X ⟶ Y}
    (h : Infl F i) (y : IsIso (τ.app Y)) : IsSplitMono (τ.app X) := by
  have := h.split
  have : IsSplitMono ((F ⋙ G).map i) := inferInstanceAs (IsSplitMono (G.map _))
  refine ⟨⟨⟨(F ⋙ H).map i ≫ inv (τ.app Y) ≫ retraction ((F ⋙ G).map i), ?_⟩⟩⟩
  rw [← τ.naturality_assoc, IsIso.hom_inv_id_assoc, IsSplitMono.id]

omit [Preadditive M] [Preadditive C] [Preadditive D] [F.Additive] [G.Additive] [H.Additive] in
lemma test_epi {X Y : M} (τ : F ⋙ G ⟶ F ⋙ H) {p : X ⟶ Y}
    (h : Defl F p) (x : IsIso (τ.app X)) : IsSplitEpi (τ.app Y) := by
  have := h.split
  have : IsSplitEpi ((F ⋙ H).map p) := inferInstanceAs (IsSplitEpi (H.map _))
  refine ⟨⟨⟨section_ ((F ⋙ H).map p) ≫ inv (τ.app X) ≫ (F ⋙ G).map p, ?_⟩⟩⟩
  rw [Category.assoc, Category.assoc, τ.naturality, IsIso.inv_hom_id_assoc, IsSplitEpi.id]

lemma Confl.post {X Y Z : M} {i : X ⟶ Y} {p : Y ⟶ Z} (h : Confl F i p)
    (G : C ⥤ D) [G.Additive] : Confl (F ⋙ G) i p :=
  let S := ShortComplex.mk i p h.zero
  let t : (S.map (F ⋙ G)).Splitting := (h.splits (S := S)).some.map G
  Confl.of_splitting _ t

def test (τ : F ⋙ G ⟶ F ⋙ H) : ObjectProperty M :=
  fun X => IsIso (τ.app X)

lemma test_thick (τ : F ⋙ G ⟶ F ⋙ H) : Thick F (test τ) where
  ker {X Y Z i p} h y z := by
    unfold test at *
    have := (h.post H).infl.split
    have := test_mono τ h.infl y
    obtain ⟨a, ha⟩ := (h.post G).lift ((F ⋙ H).map i ≫ inv (τ.app Y)) (by
      rw [← cancel_mono (τ.app Z), zero_comp, Category.assoc, τ.naturality,
        Category.assoc, IsIso.inv_hom_id_assoc, ← Functor.map_comp, h.zero, Functor.map_zero])
    have : IsSplitEpi (τ.app X) := by
      refine ⟨⟨⟨a, ?_⟩⟩⟩
      rw [← cancel_mono ((F ⋙ H).map i), Category.assoc, ← τ.naturality,
        ← Category.assoc, ha, Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.id_comp]
    exact isIso_of_mono_of_isSplitEpi _

  coker {X Y Z i p} h x y := by
    unfold test at *
    have := (h.post G).defl.split
    have := test_epi τ h.defl y
    obtain ⟨a, ha⟩ := (h.post H).desc (inv (τ.app Y) ≫ (F ⋙ G).map p) (by
      rw [← cancel_epi (τ.app X), comp_zero, ← τ.naturality_assoc, IsIso.hom_inv_id_assoc,
        ← Functor.map_comp, h.zero, Functor.map_zero])
    have : IsSplitMono (τ.app Z) := by
      refine ⟨⟨⟨a, ?_⟩⟩⟩
      rw [← cancel_epi ((F ⋙ G).map p), τ.naturality_assoc, ha,
        IsIso.hom_inv_id_assoc, Category.comp_id]
    exact isIso_of_mono_of_isSplitEpi _
  image hp hi x y := by
    have := test_epi τ hp x
    have := test_mono τ hi y
    exact isIso_of_mono_of_isSplitEpi _

lemma test_biprod [HasBinaryBiproducts M] (τ : F ⋙ G ⟶ F ⋙ H)
    {X Y : M} (x : test τ X) (y : test τ Y) : test τ (X ⊞ Y) := by
  unfold test at *
  refine ⟨(F ⋙ H).map biprod.fst ≫ inv (τ.app X) ≫ (F ⋙ G).map biprod.inl +
      (F ⋙ H).map biprod.snd ≫ inv (τ.app Y) ≫ (F ⋙ G).map biprod.inr, ?_, ?_⟩
  · rw [comp_add, ← τ.naturality_assoc, ← τ.naturality_assoc, IsIso.hom_inv_id_assoc,
      IsIso.hom_inv_id_assoc, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_add,
      biprod.total, CategoryTheory.Functor.map_id]
  · simp only [add_comp, Category.assoc, τ.naturality, IsIso.inv_hom_id_assoc]
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_add,
      biprod.total, CategoryTheory.Functor.map_id]

end Basic

namespace Audience

open scoped Entries
open SharedCat

variable (J : Type) [Preorder J] (C : Type*) [Category* C] [Preadditive C]

@[instance_reducible]
def T : Bimod (J → C) where
  Hom X Y := ∀ a b : J, (a ⟶ b) → (X a ⟶ Y b)
  pre f g a b h := f a ≫ g a b h
  post g f a b h := g a b h ≫ f b
  id_pre _ := funext fun _ => funext fun _ => funext fun _ => Category.id_comp _
  post_id _ := funext fun _ => funext fun _ => funext fun _ => Category.comp_id _
  comp_pre _ _ _ := funext fun _ => funext fun _ => funext fun _ => Category.assoc ..
  pre_post _ _ _ := funext fun _ => funext fun _ => funext fun _ => Category.assoc ..
  post_post _ _ _ := funext fun _ => funext fun _ => funext fun _ => Category.assoc ..
  add_pre _ _ _ := funext fun _ => funext fun _ => funext fun _ => add_comp ..
  add_post _ _ _ := funext fun _ => funext fun _ => funext fun _ => add_comp ..
  pre_add _ _ _ := funext fun _ => funext fun _ => funext fun _ => comp_add ..
  post_add _ _ _ := funext fun _ => funext fun _ => funext fun _ => comp_add ..

abbrev Ambient := (T J C).Mobile

variable {J C}

variable [HasFiniteBiproducts C]

local instance : HasBinaryBiproducts C := .of_hasBinaryProducts

variable (Split : J → J → J → Prop)

@[instance_reducible] def two (a b : J) : (J → C) ⥤ C where
  obj X := X a ⊞ X b
  map f := biprod.map (f a) (f b)
  map_id _ := by apply biprod.hom_ext <;> simp
  map_comp _ _ := by apply biprod.hom_ext <;> simp

instance (a b : J) : (two (C := C) a b).Additive where
  map_add := by
    intro X Y f g
    change biprod.map (f a + g a) (f b + g b) = biprod.map _ _ + biprod.map _ _
    ext <;> simp [add_comp, comp_add]

def reads {top a b : J} (ha : a ≤ top) (hb : b ≤ top) :
    (T J C).forget ⋙ two a b ⟶ (T J C).forget ⋙ Pi.eval _ top where
  app X := biprod.desc (X.act _ _ (homOfLE ha)) (X.act _ _ (homOfLE hb))
  naturality X Y f := by
    have eq (i j : J) (u : i ⟶ j) :
        f.val i ≫ Y.act i j u = X.act i j u ≫ f.val j :=
      (congr_fun (congr_fun (congr_fun f.2 i) j) u).symm
    change biprod.map (f.val a) (f.val b) ≫ biprod.desc _ _ = biprod.desc _ _ ≫ f.val top
    apply biprod.hom_ext' <;> simp [eq]

def binary : ObjectProperty (Ambient J C) :=
  fun X => ∀ {top a b}, Split top a b → ∀ (ha : a ≤ top) (hb : b ≤ top), test (reads ha hb) X

lemma thick : Thick (T J C).forget (binary Split) where
  ker h y z _ _ _ e p q := (test_thick _).ker h (y e p q) (z e p q)
  coker h x y _ _ _ e p q := (test_thick _).coker h (x e p q) (y e p q)
  image hp hi x y _ _ _ e p q := (test_thick _).image hp hi (x e p q) (y e p q)

private lemma sums : SumClosed (binary (C := C) Split) where
  iso u x := (thick _).image (defl _ u.hom) (infl _ u.inv) x x
  biprod x y _ _ _ e p q := test_biprod _ (x e p q) (y e p q)
  zero _ p q := by
    unfold test
    refine ⟨0, ?_, ?_⟩ <;> exact (Functor.map_isZero _ (isZero_zero _)).eq_of_src _ _

variable (C)

abbrev Crowd := (binary (C := C) Split).FullSubcategory
abbrev view : Crowd C Split ⥤ (J → C) :=
  { obj := fun X => X.obj.obj
    map := fun f => f.hom.val
    map_id := by intros; rfl
    map_comp := by intros; rfl }

instance : HasFiniteBiproducts (Crowd C Split) := by
  have := (sums (C := C) Split).closedFinite
  exact .of_hasFiniteProducts

lemma scene [IsIdempotentComplete C] : Scene (view C Split) :=
  (T J C).scene.thick (thick Split)

variable {C} {Split}

abbrev seat (C : Type*) [Category* C] [Preadditive C] [HasFiniteBiproducts C]
    (Split : J → J → J → Prop) := view C Split ⋙ reflect J C

open P2

attribute [local instance] Abelian.hasFiniteBiproducts

variable {X Y : Samples J C} (x : Seal (seat C Split) X) (y : Seal (seat C Split) Y)

abbrev Acts (X : Samples J C) := ∀ ⦃a b : J⦄, a ≤ b → (X a ⟶ X b)

def Shows (ax : Acts X) :=
  ∀ {a b} (e : a ≤ b), (reps C).map (x.over.obj.act _ _ (homOfLE e)) ≫ x.iso.hom b =
    x.iso.hom a ≫ ax e

lemma ok {f : X ⟶ Y} {ax : Acts X} {ay : Acts Y} (hx : Shows x ax) (hy : Shows y ay)
    (h : ∀ {a b} (e : a ≤ b), ax e ≫ f b = f a ≫ ay e) :
    x.OK y f := by
  obtain ⟨g, hg⟩ := (reflect J C).map_surjective (x.iso.hom ≫ f ≫ y.iso.inv)
  have e : (reflect J C).map g ≫ y.iso.hom = x.iso.hom ≫ f := by
    rw [hg, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine ⟨⟨⟨g, ?_⟩⟩, e⟩
  have ge (i) : (reps C).map (g i) ≫ y.iso.hom i = x.iso.hom i ≫ f i :=
    congr_fun e i
  funext a b p
  change x.over.obj.act a b p ≫ g b = g a ≫ y.over.obj.act a b p
  apply (reps C).map_injective
  have : IsIso (y.iso.hom b) := inferInstanceAs (IsIso ((Pi.eval _ b).map y.iso.hom))
  rw [(reps C).map_comp, (reps C).map_comp]
  apply (cancel_mono (y.iso.hom b)).mp
  erw [Category.assoc, Category.assoc, ge, ← Category.assoc, hx p.le,
    hy p.le, Category.assoc, h, ← Category.assoc ((reps C).map (g a)), ge, Category.assoc]
attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryProducts

lemma give (split : J → J → J → Prop) (ax : Acts X) (rep : Rep X)
    (binary : ∀ {top a b}, split top a b →
      ∀ (ha : a ≤ top) (hb : b ≤ top), IsIso (biprod.desc (ax ha) (ax hb))) :
    ∃ x : Seal (seat C split) X, Shows x ax := by
  choose A h using rep
  let e i := (h i).some
  let act {a b : J} (h : a ≤ b) :=
    (reps C).preimage ((e a).hom ≫ ax h ≫ (e b).inv)
  have comm {a b} (h : a ≤ b) :
      (reps C).map (act h) ≫ (e b).hom = (e a).hom ≫ ax h := by simp [act]
  refine ⟨⟨⟨⟨A, fun _ _ p => act p.le⟩, ?_⟩, Pi.isoMk e⟩, fun h => comm h⟩
  intro top a b hab ha hb
  change IsIso (biprod.desc (act ha) (act hb))
  have := binary hab ha hb
  suffices IsIso ((reps C).map (biprod.desc (act ha) (act hb))) from
    isIso_of_reflects_iso _ (reps C)

  rw [show (reps C).map (biprod.desc (act ha) (act hb)) =
    ((reps C).mapBiprod _ _).hom ≫ (biprod.mapIso (e a) (e b)).hom ≫
    biprod.desc (ax ha) (ax hb) ≫ (e top).inv from ?_]
  · infer_instance
  rw [← cancel_epi ((reps C).mapBiprod _ _).inv,
    biprod.mapBiprod_inv_map_desc, Iso.inv_hom_id_assoc]
  apply biprod.hom_ext' <;> simp [act]

end Audience

end BSD.P4.Motion

end

/-!
## Boxes of positive width only

In any additive category, with arrows for pole comparisons and a binary splitting rule.
Even compatibility of comparisons is not required.
-/

@[expose] public section

open _root_.CategoryTheory CategoryTheory Limits
open BSD.P2
namespace BSD.P4.Motion

abbrev Pos (P : Type) [AddCommGroup P] [Lattice P] [Mass P ℝ] :=
  {p : P // (0 : ℝ) < mass p}

abbrev Page (I P : Type) [AddCommGroup P] [Lattice P] [Mass P ℝ] :=
  I → Pos P

variable {I P : Type} [AddCommGroup P] [Lattice P] [Mass P ℝ]

namespace Pos

abbrev wt (x : Pos P) : ℝ := mass x.val

def Split (z x y : Pos P) : Prop := x.val ⊔ y.val = z.val ∧ mass (x.val ⊓ y.val) = (0 : ℝ)

lemma Split.left {z x y : Pos P} (h : Split z x y) : x ≤ z :=
  le_sup_left.trans h.1.le

lemma Split.right {z x y : Pos P} (h : Split z x y) : y ≤ z :=
  le_sup_right.trans h.1.le

variable [P2.Rect.Flexible P]

lemma exists_wt (P : Type) [AddCommGroup P] [Lattice P] [Mass P ℝ]
    [P2.Rect.Flexible P] {r : ℝ} (hr : 0 < r) : ∃ x : Pos P, wt x = r := by
  obtain ⟨q, _, mq, _⟩ := Rect.Flexible.fresh (0 : P) le_rfl r hr.le
  exact ⟨⟨q, mq.symm ▸ hr⟩, mq⟩

variable [IsOrderedAddMonoid P]

omit [Rect.Flexible P] in
private lemma split_sub {z x y : Pos P} {q : P} (e : y.val = z.val - q)
    (d : (z.val - x.val) ⊓ q = 0) (m : wt x = mass q) : Split z x y := by
  have h : x.val ⊔ y.val = z.val := by
    simpa [e, d] using (sub_inf (z.val - x.val) q z.val).symm
  refine ⟨h, ?_⟩
  have a := congrArg (fun p => (mass p : ℝ)) (inf_add_sup x.val y.val)
  rw [h, map_add, map_add, e, map_sub] at a
  unfold wt at m
  rw [e]
  linarith

lemma common {x y : Pos P} (e : wt x = wt y) : ∃ z u, Split z x u ∧ Split z y u := by
  obtain ⟨a, ha, ma, _⟩ := Rect.Flexible.fresh (0 : P) le_rfl (1 : ℝ) zero_le_one
  let r := (x.val ⊔ y.val) + a
  have bx : x.val ≤ r := le_sup_left.trans (le_add_of_nonneg_right ha)
  have by' : y.val ≤ r := le_sup_right.trans (le_add_of_nonneg_right ha)
  have g : wt x < mass r := by
    simp only [r, map_add, ma]
    exact lt_add_of_le_of_pos (mass.monotone' le_sup_left) zero_lt_one
  have nn := sub_nonneg.mpr bx
  obtain ⟨q, hq, mq, dq⟩ := Rect.Flexible.fresh ((r - x.val) ⊔ (r - y.val))
    (nn.trans le_sup_left) (wt x) x.2.le
  have u : (0 : ℝ) < mass (r - q) := by rw [map_sub, mq]; exact sub_pos.mpr g
  exact ⟨⟨r, x.2.trans g⟩, ⟨r - q, u⟩,
    split_sub rfl (le_antisymm ((inf_le_inf le_sup_left le_rfl).trans dq.le)
      (le_inf nn hq)) mq.symm,
    split_sub rfl (le_antisymm ((inf_le_inf le_sup_right le_rfl).trans dq.le)
      (le_inf (sub_nonneg.mpr by') hq)) (mq.trans e).symm⟩

lemma halves (z : Pos P) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hz : wt z = r + s) :
    ∃ x y, wt x = r ∧ wt y = s ∧ Split z x y := by
  obtain ⟨p, hp, mp, _⟩ := Rect.Flexible.fresh (0 : P) le_rfl s hs.le
  obtain ⟨q, hq, mq, d⟩ := Rect.Flexible.fresh p hp r hr.le
  unfold wt at hz
  have h : (mass (z.val - p) : ℝ) = r := by rw [map_sub, mp, hz, add_sub_cancel_right]
  have k : (mass (z.val - q) : ℝ) = s := by rw [map_sub, mq, hz, add_sub_cancel_left]
  exact ⟨⟨_, hr.trans_eq h.symm⟩, ⟨_, hs.trans_eq k.symm⟩, h, k,
    split_sub rfl (by simpa using d) (h.trans mq.symm)⟩

end Pos

open Pos

variable {C : Type*} [Category* C] [Preadditive C]
-- Keep uniform structure assumptions throughout this part of the API.

private theorem cancel_aux [HasFiniteBiproducts C] [HasBinaryBiproducts C]
    {X Y U : C} (e : X ⊞ U ≅ Y ⊞ U)
    (h : biprod.inr ≫ e.hom = biprod.inr) :
    (biprod.inl ≫ e.inv ≫ biprod.fst) ≫ (biprod.inl ≫ e.hom ≫ biprod.fst) = 𝟙 Y := by
  have q : biprod.fst ≫ biprod.inl ≫ e.hom ≫ biprod.fst = e.hom ≫ biprod.fst := by
    apply biprod.hom_ext'
    · simp
    · rw [← Category.assoc biprod.inr e.hom, h]; simp
  rw [Category.assoc, Category.assoc, q, Iso.inv_hom_id_assoc, biprod.inl_fst]

variable [HasFiniteBiproducts C] [HasBinaryBiproducts C]

private lemma cancel {X Y U : C} (e : X ⊞ U ≅ Y ⊞ U)
    (h : biprod.inr ≫ e.hom = biprod.inr) : Nonempty (X ≅ Y) := by
  have k : biprod.inr ≫ e.inv = biprod.inr := by
    rw [← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact ⟨⟨_, _, cancel_aux e.symm k, cancel_aux e h⟩⟩

structure Strip (F : Pos P → C) where
  go : ∀ {x y}, x ≤ y → (F x ⟶ F y)
  sum : ∀ {z x y} (h : Split z x y), IsIso (biprod.desc (go h.left) (go h.right))

namespace Strip

variable [P2.Rect.Flexible P] [IsOrderedAddMonoid P]
  {F : Pos P → C} (s : Strip F)

include s

theorem iso {x y} (e : wt x = wt y) : Nonempty (F x ≅ F y) := by
  obtain ⟨z, u, h, k⟩ := common e
  have := s.sum h
  have := s.sum k
  refine cancel (asIso (biprod.desc (s.go h.left) (s.go h.right)) ≪≫
    (asIso (biprod.desc (s.go k.left) (s.go k.right))).symm) ?_
  rw [← cancel_mono (biprod.desc (s.go k.left) (s.go k.right))]
  simp

theorem add {x y z} (e : wt z = wt x + wt y) : Nonempty (F z ≅ F x ⊞ F y) := by
  obtain ⟨_, _, a, b, h⟩ := halves z x.2 y.2 e
  have := s.sum h
  exact ⟨(asIso (biprod.desc (s.go h.left) (s.go h.right))).symm ≪≫
    biprod.mapIso (s.iso a).some (s.iso b).some⟩

theorem copies {x y} (n : ℕ) (e : wt x = n * wt y) :
    Nonempty (F x ≅ ⨁ fun _ : Fin n => F y) := by
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (by
    rintro rfl
    simp at e
    exact x.2.ne' e)
  induction n, hn using Nat.le_induction generalizing x with
  | base =>
      exact ⟨(s.iso (by simpa using e)).some ≪≫ (biproductUniqueIso (fun _ : Fin 1 => F y)).symm⟩
  | succ n hn ih =>
      obtain ⟨z, ez⟩ := exists_wt P (mul_pos (Nat.cast_pos.mpr hn) (show 0 < wt y from y.2))
      have t : wt x = wt z + wt y := by rw [e, ez, Nat.cast_succ, add_mul, one_mul]
      exact ⟨(s.add t).some ≪≫
        biprod.mapIso (ih ez).some (biproductUniqueIso (fun _ : Fin 1 => F y)).symm ≪≫
        (powerSum _ (Fin n) (Fin 1)).symm ≪≫ biproduct.reindex finSumFinEquiv (fun _ => F y)⟩

theorem anywhere (Good : C → Prop)
    (copy : ∀ {X}, Good X → ∀ n, Good (⨁ fun _ : Fin n => X))
    (piece : ∀ {X Y}, Retract X Y → Good Y → Good X)
    (x : Pos P) {y} (hy : Good (F y)) : Good (F x) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (wt x / wt y)
  have h := (div_lt_iff₀ y.2).mp hn
  change wt x < n * wt y at h
  obtain ⟨z, ez⟩ := exists_wt P ((show 0 < wt x from x.2).trans h)
  obtain ⟨u, eu⟩ := exists_wt P (sub_pos.mpr h)
  let e := (s.add (show wt z = wt x + wt u by rw [ez, eu, add_sub_cancel])).some.symm ≪≫
    (s.copies _ ez).some
  exact piece ⟨biprod.inl ≫ e.hom, e.inv ≫ biprod.fst, by simp⟩ (copy hy n)

end Strip

def Page.Split (z x y : Page I P) : Prop :=
  ∃ i, (z i).Split (x i) (y i) ∧ ∀ j, j ≠ i → x j = z j ∧ y j = z j

structure Binder (F : Page I P → C) where
  go : ∀ {x y}, x ≤ y → (F x ⟶ F y)
  sum : ∀ {z x y}, Page.Split z x y → ∀ (hx : x ≤ z) (hy : y ≤ z),
    IsIso (biprod.desc (go hx) (go hy))

namespace Binder

variable [Rect.Flexible P] [IsOrderedAddMonoid P]
  {F : Page I P → C} (s : Binder F)

open Function

def atAxis [DecidableEq I] (z : Page I P) (i : I) : Strip (F ∘ update z i) where
  go h := s.go fun j => by
    by_cases e : j = i
    · simpa [e]
    · simp [e]
  sum h := s.sum ⟨i, by simpa, by intros; simp_all⟩ _ _

include s

theorem anywhere [Fintype I] (Good : C → Prop)
    (copy : ∀ {X}, Good X → ∀ n, Good (⨁ fun _ : Fin n => X))
    (piece : ∀ {X Y}, Retract X Y → Good Y → Good X)
    (x : Page I P) {y} (hy : Good (F y)) : Good (F x) := by
  classical
  suffices ∀ (S : Finset I) z, (∀ i ∉ S, z i = y i) → Good (F z) from this .univ x (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty =>
      intro z h
      have : z = y := funext fun i => h i (by simp)
      simpa [this]

  | @insert i S hi ih =>
      intro z h
      have g := ih (update z i (y i)) fun j hj => by
        by_cases e : j = i
        · simp [e]
        · simpa [e] using h j (by simp [e, hj])
      simpa using (s.atAxis z i).anywhere Good copy piece (z i) (y := y i) g

end Binder

namespace Audience

noncomputable section

open scoped Entries

variable (C)

abbrev row (x : Page I P) : Crowd (J := Page I P) C Page.Split ⥤ C :=
  view C Page.Split ⋙ Pi.eval _ x

attribute [local instance] HasBinaryBiproducts.of_hasBinaryProducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryProducts

lemma desc {D : Type*} [Category* D] {F G H : D ⥤ C}
    (f : F ⟶ H) (g : G ⟶ H)
    (h : ∀ X, IsIso (biprod.desc (f.app X) (g.app X))) :
    IsIso (biprod.desc f g) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun X => ?_
  let E := (evaluation D C).obj X
  change IsIso (E.map _)
  rw [← (E.mapBiprod F G).hom_inv_id_assoc (E.map _),
    biprod.mapBiprod_inv_map_desc]
  have : IsIso (biprod.desc (E.map f) (E.map g)) := h X
  infer_instance

def binder : Binder (row C : Page I P → _) where
  go h := {
    app X := X.obj.act _ _ (homOfLE h)
    naturality _ _ f := (congr_fun (congr_fun (congr_fun f.hom.2 _) _) (homOfLE h)).symm
  }
  sum h hx hy := desc C _ _ fun X => X.2 h hx hy

end

end Audience

end BSD.P4.Motion

end
end OAI.NumberTheory.BirchSwinnertonDyer
