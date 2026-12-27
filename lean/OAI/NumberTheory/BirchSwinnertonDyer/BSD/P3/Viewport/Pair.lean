module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Viewport.Block
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Transport.Rep.Biproduct
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.FlatTower
import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject

/-!
# Paired blocks

Screen on a pair of flat towers; pure blocks include levelwise-monic
spans from another flat tower. In particular, graphs of tower morphisms.

Legs land in boolean-indexed sums for compatibility with PP systems
on finite powers. By convention false = left = source, true = right = target.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category Opposite

namespace BSD.P3.Viewport

open SharedCat Adic

variable {C : Type*} [Category* C] [Abelian C]

attribute [local instance] Abelian.hasFiniteBiproducts

variable {X : C}

def leg (V : Bool → C) (l : X ⟶ V false) (r : X ⟶ V true) : X ⟶ ⨁ V :=
  biproduct.lift (fun b => match b with | false => l | true => r)

def photo (V : Bool → C) (f : V false ⟶ V true) : Subobject (⨁ V) :=
  imageSubobject (leg V (𝟙 _) f)

section Leg

variable (V : Bool → C) (l : X ⟶ V false) (r : X ⟶ V true)

@[reassoc (attr := simp)]
lemma leg_fst : leg V l r ≫ biproduct.π _ false = l :=
  biproduct.lift_π _ _

@[reassoc (attr := simp)]
lemma leg_snd : leg V l r ≫ biproduct.π _ true = r :=
  biproduct.lift_π _ _

instance [Mono l] : Mono (leg V l r) := mono_of_mono_fac (leg_fst V l r)

lemma leg_eq_photo (f : V false ⟶ V true) :
    imageSubobject (leg V l r) = photo V f ↔ Epi l ∧ l ≫ f = r := by
  unfold photo
  constructor
  · intro h
    constructor
    · rw [← leg_fst V l r, ← Subobject.image_eq_top_iff, Subobject.image_comp, h,
        ← Subobject.image_comp, leg_fst, Subobject.image_eq_top_iff]
      infer_instance
    · have hh := congrArg (Subobject.push (biproduct.π V false ≫ f - biproduct.π V true)) h
      simp only [← Subobject.image_comp, Preadditive.comp_sub, leg_fst_assoc, leg_snd, id_comp, sub_self] at hh
      simpa [Subobject.image_eq_bot_iff, sub_eq_zero] using hh
  · rintro ⟨hl, he⟩
    rw [show leg V l r = l ≫ leg V (𝟙 _) f from ?_, Subobject.image_comp,
      Subobject.image_eq_top_iff.mpr hl, Subobject.push_top]
    apply biproduct.hom_ext
    rintro (_ | _) <;> simp [he]

end Leg

section Towers

variable {p : ℕ} (V : Bool → ℕᵒᵖ ⥤ C)

abbrev frame (n : ℕ) (b : Bool) := (V b).obj (op n)

variable (hv : ∀ b, FlatTower p (V b))

def mount : Screen (fun n => ⨁ frame V n) where
  stitch i j := biproduct.map (fun b => (hv b).ins i j)
  trim i j := biproduct.map (fun b => (V b).map (homOfLE (Nat.le_add_left j i)).op)
  vanish i j := by
    apply biproduct.hom_ext
    intro b
    simp

private instance mono_stitch (i j : ℕ) : Mono ((mount V hv).stitch i j) := by
  unfold mount
  dsimp
  infer_instance

variable {A : ℕᵒᵖ ⥤ C} (ha : FlatTower p A) (l : A ⟶ V false) (r : A ⟶ V true)

open FM in
include ha in
lemma leg_pure (hm : ∀ n, Mono (leg (frame V n) (l.app (op n)) (r.app (op n)))) :
    PureBlocks (mount V hv)
      (fun n => imageSubobject (leg (frame V n) (l.app (op n)) (r.app (op n)))) := by
  let u n := leg (frame V n) (l.app (op n)) (r.app (op n))
  have ht (i j : ℕ) :
      u (i+j) ≫ (mount V hv).trim i j = A.map (homOfLE (Nat.le_add_left j i)).op ≫ u j := by
    apply biproduct.hom_ext
    rintro (_ | _) <;> simp [u, mount]

  constructor
  · rintro i j _ rfl
    have hs : u i ≫ (mount V hv).stitch i j = ha.ins i j ≫ u (i+j) := by
      apply biproduct.hom_ext
      rintro (_ | _) <;> simp [u, mount]
      · exact (ha.ins_naturality (hv _) l i j).symm
      · exact (ha.ins_naturality (hv _) r i j).symm
    change (imageSubobject (u _)).pull _ = imageSubobject (u i)
    rw [FM.ext_iff]
    intro x
    rw [FM.mem_pull, FM.mem_imageSubobject, FM.mem_imageSubobject]
    constructor
    · rintro ⟨y, hy⟩
      have hy' : ap (A.map (homOfLE (Nat.le_add_left j i)).op) y = 0 := by
        have : Mono (u j) := hm j
        apply injective_ap (u j)
        rw [← ap_comp, ← ht, ap_comp, hy, ← ap_comp, Screen.vanish, ap_zero, map_zero]
      obtain ⟨z, rfl⟩ := (exact_iff _).mp (ha.shortExact i j).exact y hy'
      refine ⟨z, injective_ap ((mount V hv).stitch i j) ?_⟩
      rw [← ap_comp, hs, ap_comp]
      exact hy
    · rintro ⟨z, rfl⟩
      rw [← ap_comp, hs, ap_comp]
      exact ⟨_, rfl⟩
  · rintro i j _ rfl
    change (imageSubobject (u _)).push _ = imageSubobject (u j)
    rw [← Subobject.image_comp, ht, Subobject.image_comp,
      Subobject.image_eq_top_iff.mpr (ha.epi _), Subobject.push_top]

lemma photo_pure (f : V false ⟶ V true) :
    PureBlocks (mount V hv) (fun n => photo (frame V n) (f.app (op n))) :=
  leg_pure V hv (hv false) (𝟙 _) f (fun _ => by rw [NatTrans.id_app]; infer_instance)

end Towers
end BSD.P3.Viewport

namespace BSD.P3.Viewport

open SharedCat Transport

attribute [local instance] Abelian.hasFiniteBiproducts

variable {I : Type*} {C : I → Type*} {D : Type*}
variable [∀ i, Category* (C i)] [∀ i, Abelian (C i)] [Category* D] [Abelian D]
variable {R : Transport C D}
variable {V : (i : I) → Bool → C i} {W : Bool → D}
variable (v : ∀ b, R.Rep (fun i => V i b) (W b))

lemma rep_leg {X : (i : I) → C i} {Y : D} {x : R.Rep X Y}
    {l : ∀ i, X i ⟶ V i false} {r : ∀ i, X i ⟶ V i true}
    {a : Y ⟶ W false} {b : Y ⟶ W true}
    (ha : x.Hom (v false) l a) (hb : x.Hom (v true) r b) :
    x.Hom (Rep.biproduct v) (fun i => leg (V i) (l i) (r i)) (leg W a b) := by
  apply Rep.of_π
  rintro (_ | _)
  · simpa using ha
  · simpa using hb

lemma rep_photo {f : ∀ i, V i false ⟶ V i true} {g : W false ⟶ W true}
    (h : (v false).Hom (v true) f g) :
    (Rep.biproduct v).Sub (fun i => photo (V i) (f i)) (photo W g) :=
  (rep_leg v (v false).id h).image

end BSD.P3.Viewport

end OAI.NumberTheory.BirchSwinnertonDyer
