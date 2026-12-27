module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Reps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Scene
import Mathlib.Basic.Finite.Sigma


/-!
## Portable operations

While lifting a diagram to a scene, it is convenient to formulate
portability directly on arrows in the target category (ground) rather
than any specific representatives chosen in the lifted category.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

open _root_.CategoryTheory CategoryTheory Limits Preadditive

namespace BSD.P4.Motion

open SharedCat

variable {M C : Type*} [Category* M] [Category* C]

structure Seal (F : M ⥤ C) (X : C) where
  over : M
  iso : F.obj over ≅ X

namespace Seal

variable {F : M ⥤ C} {X Y Z : C}

def trunk (F : M ⥤ C) (A : M) : Seal F (F.obj A) :=
  ⟨A, Iso.refl _⟩

def via (x : Seal F X) (e : X ≅ Y) : Seal F Y :=
  ⟨x.over, x.iso ≪≫ e⟩

def OK (x : Seal F X) (y : Seal F Y) (f : X ⟶ Y) : Prop :=
  ∃ g : x.over ⟶ y.over, F.map g ≫ y.iso.hom = x.iso.hom ≫ f

variable {x : Seal F X} {y : Seal F Y} {z : Seal F Z}
variable {f : X ⟶ Y} {g : Y ⟶ Z}

def OK.map (h : x.OK y f) := h.choose

@[reassoc] lemma OK.comm (h : x.OK y f) :
    F.map h.map ≫ y.iso.hom = x.iso.hom ≫ f :=
  h.choose_spec

lemma id (x : Seal F X) : x.OK x (𝟙 _) :=
  ⟨𝟙 _, by simp⟩

lemma OK.comp (h : x.OK y f) (k : y.OK z g) : x.OK z (f ≫ g) :=
  ⟨h.map ≫ k.map, by rw [F.map_comp, Category.assoc, k.comm, h.comm_assoc]⟩

lemma OK.of_eq (h : x.OK y f) {f' : X ⟶ Y} (e : f = f') : x.OK y f' := e ▸ h

lemma cast (e : X = Y) (x : Seal F X) : x.OK (e ▸ x) (eqToHom e) := by
  subst e; exact id _

lemma via_hom (x : Seal F X) (e : X ≅ Y) :
    x.OK (x.via e) e.hom :=
  ⟨𝟙 _, by simp [via]⟩

lemma via_inv (x : Seal F X) (e : X ≅ Y) :
    (x.via e).OK x e.inv :=
  ⟨𝟙 _, by simp [via]⟩

lemma OK.map_eq (h : x.OK y f) :
    F.map h.map = x.iso.hom ≫ f ≫ y.iso.inv := by simp [← h.comm_assoc]

lemma OK.infl (h : x.OK y f) (hs : IsSplitMono f) : Infl F h.map := by
  rw [Infl, h.map_eq]; infer_instance

lemma OK.defl (h : x.OK y f) (hs : IsSplitEpi f) : Defl F h.map := by
  rw [Defl, h.map_eq]; infer_instance

variable [Preadditive M] [Preadditive C]

section

variable [F.Additive]

lemma zero (x : Seal F X) (y : Seal F Y) : x.OK y 0 :=
  ⟨0, by simp⟩

lemma OK.add (h : x.OK y f) {f' : X ⟶ Y} (k : x.OK y f') : x.OK y (f + f') :=
  ⟨h.map + k.map, by rw [Functor.map_add, add_comp, h.comm, k.comm, comp_add]⟩

lemma OK.neg (h : x.OK y f) : x.OK y (-f) :=
  ⟨-h.map, by rw [Functor.map_neg, neg_comp, h.comm, comp_neg]⟩

lemma OK.sub (h : x.OK y f) {f' : X ⟶ Y} (k : x.OK y f') : x.OK y (f - f') :=
  (sub_eq_add_neg f f').symm ▸ h.add k.neg

lemma OK.sum {I : Type*} [Fintype I] {f : I → (X ⟶ Y)} (h : ∀ i, x.OK y (f i)) :
    x.OK y (∑ i, f i) :=
  ⟨∑ i, (h i).map, by simp [sum_comp, comp_sum, OK.comm]⟩

section

variable [HasFiniteBiproducts C] [HasFiniteBiproducts M]
variable {I : Type} [Finite I] {W : I → C} (w : ∀ i, Seal F (W i))

@[instance_reducible]
def bouquet : Seal F (⨁ W) where
  over := ⨁ fun i => (w i).over
  iso := F.mapBiproduct _ ≪≫ biproduct.mapIso fun i => (w i).iso

lemma bouquet_proj (i : I) : (bouquet w).OK (w i) (biproduct.π W i) := by
  refine ⟨biproduct.π _ _, ?_⟩
  simp only [bouquet, Iso.trans_hom, Functor.mapBiproduct_hom]
  simp [Function.comp_def]

lemma bouquet_inj (i : I) : (w i).OK (bouquet w) (biproduct.ι W i) := by
  refine ⟨biproduct.ι (fun j => (w j).over) i, ?_⟩
  rw [← Iso.eq_comp_inv]
  simp only [bouquet, Iso.trans_inv, Functor.mapBiproduct_inv]
  simp [Function.comp_def]

lemma bouquet_lift {k : X ⟶ ⨁ W}
    (h : ∀ i, x.OK (w i) (k ≫ biproduct.π W i)) :
    x.OK (bouquet w) k := by
  let := Fintype.ofFinite I
  exact (OK.sum fun i => (h i).comp (bouquet_inj w i)).of_eq
    (by simp [← comp_sum, biproduct.total])

lemma bouquet_desc {k : (⨁ W) ⟶ Y}
    (h : ∀ i, (w i).OK y (biproduct.ι W i ≫ k)) :
    (bouquet w).OK y k := by
  let := Fintype.ofFinite I
  exact (OK.sum fun i => (bouquet_proj w i).comp (h i)).of_eq
    (by simp only [← Category.assoc, ← sum_comp, biproduct.total, Category.id_comp])

end
end

variable (sc : Scene F)
include sc

lemma OK.cancel_post (h : y.OK z g) (hg : IsSplitMono g) (k : x.OK z (f ≫ g)) :
    x.OK y f := by
  obtain ⟨a, ha⟩ := sc.lift (h.infl hg) k.map (x.iso.hom ≫ f ≫ y.iso.inv)
    (by simp [h.map_eq, k.map_eq])
  refine ⟨a, ?_⟩
  rw [← cancel_mono g, Category.assoc, ← h.comm, ← Category.assoc, ← F.map_comp,
    ha, k.comm, Category.assoc]

lemma OK.cancel_pre (h : x.OK y f) (hf : IsSplitEpi f) (k : x.OK z (f ≫ g)) :
    y.OK z g := by
  obtain ⟨a, ha⟩ := sc.desc (h.defl hf) k.map (y.iso.hom ≫ g ≫ z.iso.inv)
    (by simp [h.map_eq, k.map_eq])
  refine ⟨a, ?_⟩

  have := (h.defl hf).split
  rw [← cancel_epi (F.map h.map), h.comm_assoc, ← Category.assoc, ← F.map_comp, ha, k.comm]

lemma OK.inv {e : X ≅ Y} (h : x.OK y e.hom) : y.OK x e.inv :=
  h.cancel_pre sc inferInstance ((id _).of_eq (Iso.hom_inv_id _).symm)

/-- A regular kernel lifts. -/
lemma OK.ker {w : f ≫ g = 0} (h : y.OK z g) (c : ContractsMiddle (.mk f g w)) (m : Mono f) :
    ∃ x, OK x y f := by
  have := sc.add
  have hi : HasPartialInverse (F.map h.map) := by
    rw [h.map_eq]
    exact .epi_comp _ (c.g.comp_mono _)
  obtain ⟨I, p, i, e, hp, hi⟩ := sc.factor hi
  have := hi.split
  obtain ⟨K, k, hk⟩ := sc.ker hp
  have := hk.infl.split
  obtain ⟨a, ha⟩ := c.lift (F.map k ≫ y.iso.hom) (by
    change (F.map k ≫ y.iso.hom) ≫ g = 0
    rw [Category.assoc, ← h.comm, ← e, F.map_comp, Category.assoc,
      ← Category.assoc, ← F.map_comp, hk.zero, Functor.map_zero, zero_comp])
  change a ≫ f = _ at ha
  obtain ⟨b, hb⟩ := hk.lift (f ≫ y.iso.inv) (by
    rw [← cancel_mono (F.map i), zero_comp, Category.assoc, ← F.map_comp, e, h.map_eq,
      Category.assoc, y.iso.inv_hom_id_assoc, ← Category.assoc, w, zero_comp])

  refine ⟨⟨K, ⟨a, b, ?_, ?_⟩⟩, k, ha.symm⟩
  · rw [← cancel_mono (F.map k), Category.assoc, hb, ← Category.assoc, ha]
    simp
  · rw [← cancel_mono f, Category.assoc, ha, ← Category.assoc, hb]
    simp

lemma OK.coker {w : f ≫ g = 0} (h : x.OK y f) (c : ContractsMiddle (.mk f g w)) (m : Epi g) :
    ∃ z, y.OK z g := by
  have := sc.add
  have hi : HasPartialInverse (F.map h.map) := by
    rw [h.map_eq]
    exact .epi_comp _ (c.f.comp_mono _)
  obtain ⟨I, p, i, e, hp, hi⟩ := sc.factor hi
  have := hp.split
  obtain ⟨K, k, hk⟩ := sc.coker hi
  have := hk.defl.split
  obtain ⟨a, ha⟩ := hk.desc (y.iso.hom ≫ g) (by
    rw [← cancel_epi (F.map p), comp_zero, ← Category.assoc, ← F.map_comp, e,
      h.comm_assoc, w, comp_zero])
  obtain ⟨b, hb⟩ := c.desc (y.iso.inv ≫ F.map k) (by
    change f ≫ y.iso.inv ≫ _ = 0
    rw [← cancel_epi x.iso.hom, comp_zero, ← h.comm_assoc, y.iso.hom_inv_id_assoc,
      ← F.map_comp, ← e, Category.assoc, hk.zero, comp_zero, Functor.map_zero])
  change g ≫ b = _ at hb
  refine ⟨⟨K, ⟨a, b, ?_, ?_⟩⟩, k, ha⟩
  · rw [← cancel_epi (F.map k), ← Category.assoc, ha, Category.assoc, hb]; simp
  · rw [← cancel_epi g, ← Category.assoc, hb, Category.assoc, ha]; simp

end Seal

variable {F : M ⥤ C}
variable {D : Type*} [Category* D]

namespace Seal

variable {X Y : C} (G : C ⥤ D)

@[instance_reducible] def push (x : Seal F X) : Seal (F ⋙ G) (G.obj X) :=
  ⟨x.over, G.mapIso x.iso⟩

lemma OK.push {x : Seal F X} {y : Seal F Y} {f : X ⟶ Y} (h : x.OK y f) :
    (x.push G).OK (y.push G) (G.map f) :=
  ⟨h.map, by simpa [Seal.push] using! congrArg G.map h.comm⟩

variable {G} [G.Full] [G.Faithful]

@[instance_reducible] def down (x : Seal (F ⋙ G) (G.obj X)) : Seal F X :=
  ⟨x.over, G.preimageIso (X := F.obj x.over) x.iso⟩

lemma OK.down {x : Seal (F ⋙ G) (G.obj X)} {y : Seal (F ⋙ G) (G.obj Y)} {f : X ⟶ Y}
    (h : x.OK y (G.map f)) : (down x).OK (down y) f :=
  ⟨h.map, G.map_injective <| by simpa [Seal.down] using! h.comm⟩

end Seal

variable (G : C ⥤ D) [G.Full] [G.Faithful]

lemma infl_comp_iff {X Y : M} (f : X ⟶ Y) : Infl (F ⋙ G) f ↔ Infl F f := by
  change IsSplitMono (G.map (F.map f)) ↔ IsSplitMono (F.map f)
  constructor
  · rintro ⟨⟨⟨r, hr⟩⟩⟩
    exact ⟨⟨⟨G.preimage r, G.map_injective (by simpa)⟩⟩⟩
  · intro; infer_instance

lemma defl_comp_iff {X Y : M} (f : X ⟶ Y) : Defl (F ⋙ G) f ↔ Defl F f := by
  change IsSplitEpi (G.map (F.map f)) ↔ IsSplitEpi (F.map f)
  constructor
  · rintro ⟨⟨⟨r, hr⟩⟩⟩
    exact ⟨⟨⟨G.preimage r, G.map_injective (by simpa)⟩⟩⟩
  · intro; infer_instance

variable [Preadditive M] [Preadditive C] [Preadditive D] [G.Additive]

lemma Confl.push {X Y Z : M} {i : X ⟶ Y} {p : Y ⟶ Z} (h : Confl F i p) :
    Confl (F ⋙ G) i p := by
  obtain ⟨a, b, e⟩ := h.contracts
  exact ⟨h.zero, (infl_comp_iff G i).mpr h.infl, (defl_comp_iff G p).mpr h.defl,
    G.map a, G.map b, by simpa using! congrArg G.map e⟩

lemma Scene.post (sc : Scene F) : Scene (F ⋙ G) where
  faithful := by have := sc.faithful; infer_instance
  add := by have := sc.add; infer_instance
  lift h f k hk := sc.lift ((infl_comp_iff G _).mp h) f (G.preimage k)
    (G.map_injective <| by simpa using! hk)
  desc h f k hk := sc.desc ((defl_comp_iff G _).mp h) f (G.preimage k)
    (G.map_injective <| by simpa using! hk)
  ker h := by
    obtain ⟨_, _, hk⟩ := sc.ker ((defl_comp_iff G _).mp h)
    exact ⟨_, _, hk.push G⟩
  coker h := by
    obtain ⟨_, _, hk⟩ := sc.coker ((infl_comp_iff G _).mp h)
    exact ⟨_, _, hk.push G⟩
  factor {X Y f} h := by
    obtain ⟨g, hg⟩ := h
    obtain ⟨I, p, i, e, hp, hi⟩ := sc.factor (f := f)
      ⟨G.preimage g, G.map_injective <| by simpa using! hg⟩
    exact ⟨I, p, i, e, (defl_comp_iff G _).mpr hp, (infl_comp_iff G _).mpr hi⟩

end BSD.P4.Motion

end

/-!
## Operations on samples

Work above a family of abelian realizations of additive data, lifting
to a scene. Lifting is closed under taking kernels, cokernels or finite
limits whenever they belong to the essential images of the given additive
categories, pointwise in the samples.
-/

@[expose] public noncomputable section

open _root_.CategoryTheory CategoryTheory Limits Preadditive

namespace BSD.P4.Motion

open P2 SharedCat
open scoped Entries

attribute [local instance] Abelian.hasFiniteBiproducts

variable (J : Type) (C : Type*) [Category* C] [Preadditive C]

abbrev Samples := J → Obj C

def reflect : (J → C) ⥤ Samples J C where
  obj X i := (reps C).obj (X i)
  map f i := (reps C).map (f i)
  map_id _ := funext fun _ => (reps C).map_id _
  map_comp _ _ := funext fun _ => (reps C).map_comp _ _

instance : (reflect J C).Full where
  map_surjective f := ⟨fun i => (reps C).preimage (f i),
    funext fun i => (reps C).map_preimage (f i)⟩

instance : (reflect J C).Faithful where
  map_injective h := funext fun i => (reps C).map_injective (congr_fun h i)

instance : (reflect J C).Additive where
  map_add := by intros; exact funext fun _ => (reps C).map_add

variable {J C} {M : Type*} [Category* M] [Preadditive M]

def Rep (X : Samples J C) : Prop := ∀ i, (reps C).essImage (X i)

structure Mirror (F : M ⥤ Samples J C) : Prop extends Scene F where
  reflects : ∀ A, Rep (F.obj A)

lemma Scene.reflect {F : M ⥤ (J → C)} (h : Scene F) :
    Mirror (F ⋙ reflect J C) :=
  ⟨h.post _, fun A i => ⟨_, ⟨Iso.refl ((reps C).obj (F.obj A i))⟩⟩⟩

variable {F : M ⥤ Samples J C} {X Y Z : Samples J C}

lemma Seal.rep (s : Mirror F) (x : Seal F X) : Rep X := by
  intro i
  obtain ⟨A, ⟨e⟩⟩ := s.reflects x.over i
  exact ⟨A, ⟨e ≪≫ (Pi.eval (fun _ : J => Obj C) i).mapIso x.iso⟩⟩

lemma absExact_of_exact_reps {X Y Z : Obj C}
    (x : (reps C).essImage X) (y : (reps C).essImage Y) (z : (reps C).essImage Z)
    {f : X ⟶ Y} {g : Y ⟶ Z} (h : ExactPair f g) : AbsExact f g := by
  obtain ⟨_, ⟨a⟩⟩ := x; obtain ⟨_, ⟨b⟩⟩ := y; obtain ⟨_, ⟨c⟩⟩ := z
  obtain ⟨f', hf⟩ := (reps C).map_surjective (a.hom ≫ f ≫ b.inv)
  obtain ⟨g', hg⟩ := (reps C).map_surjective (b.hom ≫ g ≫ c.inv)
  have t := (absExact_of_reps (f := f') (g := g')
    (h.of_iso a.symm b.symm c.symm (by simp [hf]) (by simp [hg]))).map (reps C)

  obtain ⟨_, r, s, e⟩ := t

  refine ⟨h.zero, b.inv ≫ r ≫ a.hom, c.inv ≫ s ≫ b.hom, ?_⟩
  simpa [hf, hg, comp_add, add_comp] using b.inv ≫= (e =≫ b.hom)

variable {f : X ⟶ Y} {g : Y ⟶ Z}

lemma contracts_samples (x : Rep X) (y : Rep Y) (z : Rep Z)
    (h : ∀ i, ExactPair (f i) (g i)) :
    ContractsMiddle (.mk f g (funext fun i => (h i).zero)) := by
  apply Entries.contracts
  intro i
  obtain ⟨a, b, e⟩ := (absExact_of_exact_reps (x i) (y i) (z i) (h i)).weak
  exact ⟨a, b, e.symm⟩

lemma Rep.mono (x : Rep X) (y : Rep Y) (h : ∀ i, Mono (f i)) : IsSplitMono f :=
  Entries.split_mono _ fun i => Obj.splitMono (x i) (y i) (f i)

lemma Rep.epi (y : Rep Y) (h : ∀ i, Epi (f i)) : IsSplitEpi f :=
  Entries.split_epi _ fun i => Obj.splitEpi (y i) (f i)

namespace Seal.OK

variable (s : Mirror F) {x : Seal F X} {y : Seal F Y} {z : Seal F Z}
include s

lemma mono (h : y.OK z g) (m : ∀ i, Mono (g i)) (k : x.OK z (f ≫ g)) : x.OK y f :=
  h.cancel_post s.toScene ((y.rep s).mono (z.rep s) m) k

lemma epi (h : x.OK y f) (m : ∀ i, Epi (f i)) (k : x.OK z (f ≫ g)) : y.OK z g :=
  h.cancel_pre s.toScene ((y.rep s).epi m) k

lemma exists_kernel (h : y.OK z g) (r : Rep X) (m : ∀ i, Mono (f i))
    (e : ∀ i, ExactPair (f i) (g i)) :
    ∃ x, OK x y f := by
  have := r.mono (y.rep s) m
  exact h.ker s.toScene (contracts_samples r (y.rep s) (z.rep s) e) inferInstance

lemma exists_cokernel (h : x.OK y f) (r : Rep Z) (m : ∀ i, Epi (g i))
    (e : ∀ i, ExactPair (f i) (g i)) :
    ∃ z, OK y z g := by
  have := r.epi m
  exact h.coker s.toScene (contracts_samples (x.rep s) (y.rep s) r e) inferInstance

end Seal.OK

section

variable {I : Type} [Finite I]

@[instance_reducible] def bouquets (W : I → Samples J C) : Samples J C :=
  fun i => ⨁ fun k => W k i

def bouquetsIso (W : I → Samples J C) : (⨁ W) ≅ bouquets W :=
  Pi.isoMk fun i => (Pi.eval (fun _ : J => Obj C) i).mapBiproduct _

def proj (W : I → Samples J C) (k : I) : bouquets W ⟶ W k :=
  fun _ => biproduct.π _ k

def inj (W : I → Samples J C) (k : I) : W k ⟶ bouquets W :=
  fun i => biproduct.ι (fun k => W k i) k

lemma bouquetsIso_hom_proj (W : I → Samples J C) (k : I) :
    (bouquetsIso W).hom ≫ proj W k = biproduct.π W k := by
  funext i
  exact biproduct.lift_π (fun k => biproduct.π W k i) k

lemma inj_bouquetsIso_inv (W : I → Samples J C) (k : I) :
    inj W k ≫ (bouquetsIso W).inv = biproduct.ι W k := by
  funext i
  exact biproduct.ι_desc (fun k => biproduct.ι W k i) k

namespace Seal

variable [HasFiniteBiproducts M] [F.Additive]
    {W : I → Samples J C} (w : ∀ i, Seal F (W i))

def pack : Seal F (bouquets W) :=
  (bouquet w).via (bouquetsIso W)

lemma pack_proj (k : I) : (pack w).OK (w k) (proj W k) :=
  ((via_inv _ _).comp (bouquet_proj w k)).of_eq
    (by rw [← bouquetsIso_hom_proj, Iso.inv_hom_id_assoc])

lemma pack_inj (k : I) : (w k).OK (pack w) (inj W k) :=
  ((bouquet_inj w k).comp (via_hom _ _)).of_eq
    (by rw [← inj_bouquetsIso_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id])

lemma to_pack {x : Seal F X} {a : X ⟶ bouquets W}
    (h : ∀ k, x.OK (w k) (a ≫ proj W k)) : x.OK (pack w) a := by
  have h₁ : x.OK (bouquet w) (a ≫ (bouquetsIso W).inv) := by
    apply bouquet_lift
    intro k
    rw [← bouquetsIso_hom_proj, Category.assoc, Iso.inv_hom_id_assoc]
    exact h _
  exact (h₁.comp (via_hom _ _)).of_eq (by simp)

lemma from_pack {x : Seal F X} {a : bouquets W ⟶ X}
    (h : ∀ k, (w k).OK x (inj W k ≫ a)) : (pack w).OK x a := by
  have h₁ : (bouquet w).OK x ((bouquetsIso W).hom ≫ a) := by
    apply bouquet_desc
    intro k
    rw [← inj_bouquetsIso_inv, Category.assoc, Iso.inv_hom_id_assoc]
    exact h _
  exact ((via_inv _ _).comp h₁).of_eq (by simp)

end Seal

def JointMono {W : I → Samples J C} (a : ∀ k, X ⟶ W k) : Prop :=
  ∀ (i : J) {B} (u v : B ⟶ X i), (∀ k, u ≫ a k i = v ≫ a k i) → u = v

lemma JointMono.cancel [HasFiniteBiproducts M]
    (s : Mirror F) {W : I → Samples J C} (w : ∀ k, Seal F (W k))
    {x : Seal F X} {y : Seal F Y} {a : ∀ k, Y ⟶ W k}
    (h : JointMono a) (ha : ∀ k, y.OK (w k) (a k))
    (hf : ∀ k, x.OK (w k) (f ≫ a k)) : x.OK y f := by
  have := s.add
  let b : Y ⟶ bouquets W := fun i => biproduct.lift (fun k => a k i)
  have be (k : I) : b ≫ proj W k = a k :=
    funext fun i => biproduct.lift_π (fun k => a k i) k
  have hb : y.OK (Seal.pack w) b := Seal.to_pack w (by simpa only [be])
  refine hb.mono s ?_ (Seal.to_pack w (by simpa only [Category.assoc, be]))
  intro i
  refine ⟨fun u v huv => h i _ _ fun k => ?_⟩
  rw [← be k]
  change u ≫ b i ≫ _ = v ≫ b i ≫ _
  rw [← Category.assoc, ← Category.assoc, huv]

lemma exists_seal_cokernel [HasFiniteBiproducts M]
    (s : Mirror F) {W : I → Samples J C} (w : ∀ k, Seal F (W k))
    {x : Seal F X} {a : ∀ k, W k ⟶ X}
    (ha : ∀ k, (w k).OK x (a k)) (r : Rep Y) (m : ∀ i, Epi (f i))
    (h : ∀ i, ExactPair (biproduct.desc fun k => a k i) (f i)) :
    ∃ y, x.OK y f := by
  have := s.add
  let b : bouquets W ⟶ X := fun i => biproduct.desc fun k => a k i
  have hb : (Seal.pack w).OK x b := by
    apply Seal.from_pack
    intro k
    exact (ha k).of_eq (funext fun i => (biproduct.ι_desc (fun k => a k i) k).symm)
  exact hb.exists_cokernel s r m h

end

section Diagram

variable {I : Type} [SmallCategory I]

/-- Pointwise limiting. -/
def Recovers (W : I ⥤ Samples J C) (a : ∀ k, X ⟶ W.obj k) : Prop :=
  (∀ ⦃k l⦄ (e : k ⟶ l), a k ≫ W.map e = a l) ∧
    JointMono a ∧
    ∀ (i : J) {B} (b : ∀ k, B ⟶ W.obj k i),
      (∀ ⦃k l⦄ (e : k ⟶ l), b k ≫ W.map e i = b l) →
      ∃ t : B ⟶ X i, ∀ k, t ≫ a k i = b k

lemma Recovers.seal [Finite I] [∀ k l : I, Finite (k ⟶ l)] [HasFiniteBiproducts M]
    (s : Mirror F) {W : I ⥤ Samples J C} {a : ∀ k, X ⟶ W.obj k} (h : Recovers W a)
    (w : ∀ k, Seal F (W.obj k))
    (m : ∀ ⦃k l⦄ (e : k ⟶ l), (w k).OK (w l) (W.map e))
    (r : Rep X) : ∃ x, ∀ k, Seal.OK x (w k) (a k) := by
  have := s.add
  let V : (Σ k l : I, k ⟶ l) → Samples J C := fun e => W.obj e.2.1
  let v : ∀ e, Seal F (V e) := fun _ => w _
  let b (e : Σ k l : I, k ⟶ l) : bouquets W.obj ⟶ V e :=
    proj W.obj e.1 ≫ W.map e.2.2 - proj W.obj e.2.1
  let g : bouquets W.obj ⟶ bouquets V := fun i => biproduct.lift fun e => b e i
  let f : X ⟶ bouquets W.obj := fun i => biproduct.lift fun k => a k i
  have fπ (i k) : f i ≫ proj W.obj k i = a k i :=
    biproduct.lift_π (fun k => a k i) k
  have gπ (i e) : g i ≫ proj V e i =
      proj W.obj e.1 i ≫ W.map e.2.2 i - proj W.obj e.2.1 i :=
    biproduct.lift_π (fun e => b e i) e
  have hg : (Seal.pack w).OK (Seal.pack v) g := by
    apply Seal.to_pack
    intro e
    exact (((Seal.pack_proj w _).comp (m e.2.2)).sub (Seal.pack_proj w _)).of_eq
      (funext fun i => (gπ i e).symm)
  have hm (i) : Mono (f i) := by
    refine ⟨fun u v e => h.2.1 i _ _ fun k => ?_⟩
    rw [← fπ, ← Category.assoc, ← Category.assoc, e]
  have ex (i) : ExactPair (f i) (g i) := by
    have z : f i ≫ g i = 0 := by
      apply biproduct.hom_ext
      rintro ⟨k, l, e⟩
      change (f i ≫ g i) ≫ proj V _ i = _
      rw [zero_comp, Category.assoc, gπ, comp_sub, ← Category.assoc, fπ, fπ]
      exact sub_eq_zero.mpr (congr_fun (h.1 e) i)
    refine .of_isKernel z (KernelFork.IsLimit.ofι' _ _ fun u hu => ?_)
    have lifts := h.2.2 i (fun k => u ≫ proj W.obj k i) (fun k l e => by
      have t := hu =≫ proj V ⟨k, l, e⟩ i
      rwa [zero_comp, Category.assoc, gπ, comp_sub, ← Category.assoc, sub_eq_zero] at t)
    refine ⟨lifts.choose, biproduct.hom_ext _ _ fun k => ?_⟩
    change (_ ≫ _) ≫ proj W.obj k i = _
    rw [Category.assoc, fπ, lifts.choose_spec]
    rfl
  obtain ⟨x, hx⟩ := hg.exists_kernel s r hm ex
  exact ⟨x, fun k => (hx.comp (Seal.pack_proj w k)).of_eq (funext fun i => fπ i k)⟩

def projectedCone (W : I ⥤ Samples J C) (a : ∀ k, X ⟶ W.obj k)
    (w : ∀ ⦃k l⦄ (e : k ⟶ l), a k ≫ W.map e = a l) (i : J) :
    Cone (W ⋙ Pi.eval (fun _ => Obj C) i) where
  pt := X i
  π :=
    { app := fun k => a k i
      naturality := fun _ _ e => (Category.id_comp _).trans (congr_fun (w e).symm i) }

lemma recovers (W : I ⥤ Samples J C) (a : ∀ k, X ⟶ W.obj k)
    (w : ∀ ⦃k l⦄ (e : k ⟶ l), a k ≫ W.map e = a l)
    (t : ∀ i, IsLimit (projectedCone W a w i)) : Recovers W a := by
  refine ⟨w, fun i _ _ _ h => (t i).hom_ext h, ?_⟩
  intro i B b h
  exact ⟨_, (t i).fac ⟨B, ⟨b, fun _ _ e => (Category.id_comp _).trans (h e).symm⟩⟩⟩

end Diagram

end BSD.P4.Motion

end
end OAI.NumberTheory.BirchSwinnertonDyer
