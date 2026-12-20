module

public import OAI.NumberTheory.BSD.C06.Lex.Basic
public import OAI.NumberTheory.BSD.AG.VB.Pi
public import OAI.NumberTheory.BSD.AG.VB.Prod
import OAI.NumberTheory.BSD.Cat.ExactIso

/-!
# Biproducts and section functors

`F.prodIso A B` and `F.piIso B`, and tagged versions `F.prodObjIso U V` etc.
Explicit formulas; `F.map_prod_ses`, `F.map_pi_ses`, etc.
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage
namespace OAI.NumberTheory.BSD.LexMod
open AG

variable {S : LexChart} {C : Stage}
variable (F : LexMod S C) {G : LexMod S C}

section prod

variable (U V : S.Obj)

theorem prodObj_expand (x : F.on (U.vb.prod V.vb)) :
    F.map U _ (VB.inl ..) (F.map (.ofVB (U.vb.prod V.vb)) U (VB.fst ..) x)
    + F.map V _ (VB.inr ..) (F.map (.ofVB (U.vb.prod V.vb)) V (VB.snd ..) x)
    = x := by
  rw [← map_comp_apply, ← map_comp_apply, ← Obj.Hom.add_apply, ← map_add,
    VB.inl_fst_add_inr_snd, map_id, Obj.id_apply]

theorem prodObj_ext {x y : F.on (U.vb.prod V.vb)}
    (h : F.map (.ofVB _) U (VB.fst ..) x = F.map (.ofVB _) U (VB.fst ..) y)
    (g : F.map (.ofVB _) V (VB.snd ..) x = F.map (.ofVB _) V (VB.snd ..) y) :
    x = y := by
  rw [← F.prodObj_expand U V x, h, g, prodObj_expand]

theorem prodObj_pair (x : F.obj U) (y : F.obj V) :
    let z : F.on (U.vb.prod V.vb) :=
        F.map U (.ofVB _) (VB.inl ..) x + F.map V (.ofVB _) (VB.inr ..) y
    (F.map (.ofVB _) U (VB.fst ..) z, F.map (.ofVB _) V (VB.snd ..) z) = (x, y) := by
  dsimp only
  rw [_root_.map_add, _root_.map_add]
  rw [← map_comp_apply, VB.fst_inl, map_id, Obj.id_apply]
  rw [← map_comp_apply, VB.fst_inr, map_zero, Obj.Hom.zero_apply, add_zero]
  rw [← map_comp_apply, VB.snd_inl, map_zero, Obj.Hom.zero_apply, zero_add]
  rw [← map_comp_apply, VB.snd_inr, map_id, Obj.id_apply]

def prodObjIso :
    F.on (U.vb.prod V.vb) ≅ₒ F.obj U ×ₒ F.obj V :=
  ⟨(F.map (.ofVB _) U (VB.fst ..)).prod (F.map _ V (VB.snd ..)),
    (fun _ _ h => F.prodObj_ext U V (congrArg Prod.fst h) (congrArg Prod.snd h)),
    fun p => ⟨_, F.prodObj_pair U V p.1 p.2⟩⟩

theorem prodObjIso_apply (x : F.on (U.vb.prod V.vb)) :
    F.prodObjIso U V x = (F.map (.ofVB _) U (VB.fst ..) x, F.map (.ofVB _) V (VB.snd ..) x) := rfl

theorem prodObjIso_symm_apply (p : F.obj U ×ₒ F.obj V) :
    (F.prodObjIso U V).symm p =
      F.map U (.ofVB _) (VB.inl ..) p.1 + F.map V (.ofVB _) (VB.inr ..) p.2 := by
  apply (F.prodObjIso U V).injective
  rw [Obj.Iso.apply_symm_apply]
  exact (F.prodObj_pair U V _ _).symm

theorem prodObjIso_comp_map_prod (W : S.Obj)
    (f : W.vb ⟶ᵥ U.vb) (g : W.vb ⟶ᵥ V.vb) :
    (F.prodObjIso U V).hom.comp (F.map W _ (f.prod g)) = (F.map W U f).prod (F.map W V g) := by
  apply Obj.Hom.ext; intro x
  rw [Obj.Hom.comp_apply, Obj.Iso.hom_apply, prodObjIso_apply,
    ← map_comp_apply, ← map_comp_apply, VB.fst_prod, VB.snd_prod]
  rfl

theorem map_coprod (W : S.Obj) (f : U.vb ⟶ᵥ W.vb) (g : V.vb ⟶ᵥ W.vb) :
    F.map (.ofVB _) W (f.coprod g) =
      ((F.map U W f).desc (F.map V W g)).comp (F.prodObjIso U V).hom := by
  rw [VB.Hom.coprod, map_add, map_comp F _ U, map_comp F _ V]; rfl

theorem prodObjIso_comp_hom_prodMap (U' V' : S.Obj)
    (f : U.vb ⟶ᵥ U'.vb) (g : V.vb ⟶ᵥ V'.vb) :
    (F.prodObjIso U' V').hom.comp (F.hom (VB.prodMap f g)) =
      ((F.map U U' f).prodMap (F.map V V' g)).comp (F.prodObjIso U V).hom := by
  rw [VB.prodMap, hom, prodObjIso_comp_map_prod, map_comp F _ U, map_comp F _ V]; rfl

theorem Hom.prodObjIso_comp_on {F} (t : Hom F G) :
    (G.prodObjIso U V).hom.comp (t.on _) =
      ((t.app U).prodMap (t.app V)).comp (F.prodObjIso U V).hom :=
  Obj.Hom.ext fun x => Prod.ext
    (t.naturality_apply (.ofVB (U.vb.prod V.vb)) U (VB.fst ..) x).symm
    (t.naturality_apply (.ofVB (U.vb.prod V.vb)) V (VB.snd ..) x).symm

variable {A B D A' B' : VB S.X}

def prodIso (A B : VB S.X) : F.on (A.prod B) ≅ₒ F.on A ×ₒ F.on B :=
  F.prodObjIso (.ofVB A) (.ofVB B)

theorem prodIso_apply (x : F.on (A.prod B)) :
    F.prodIso A B x = (F.hom (VB.fst A B) x, F.hom (VB.snd A B) x) := rfl

theorem prodIso_symm_apply (p : F.on A ×ₒ F.on B) :
    (F.prodIso A B).symm p = F.hom (VB.inl A B) p.1 + F.hom (VB.inr A B) p.2 :=
  F.prodObjIso_symm_apply _ _ _

theorem prodIso_comp_hom_prod (f : D ⟶ᵥ A) (g : D ⟶ᵥ B) :
    (F.prodIso A B).hom.comp (F.hom (f.prod g)) = (F.hom f).prod (F.hom g) :=
  F.prodObjIso_comp_map_prod _ _ _ _ _

theorem hom_coprod (f : A ⟶ᵥ D) (g : B ⟶ᵥ D) :
    F.hom (f.coprod g) = ((F.hom f).desc (F.hom g)).comp (F.prodIso A B).hom :=
  F.map_coprod (.ofVB A) (.ofVB B) (.ofVB D) f g

theorem prodIso_comp_hom_prodMap (f : A ⟶ᵥ A') (g : B ⟶ᵥ B') :
    (F.prodIso A' B').hom.comp (F.hom (VB.prodMap f g)) =
      ((F.hom f).prodMap (F.hom g)).comp (F.prodIso A B).hom :=
  F.prodObjIso_comp_hom_prodMap (.ofVB A) (.ofVB B) (.ofVB A') (.ofVB B') f g

theorem Hom.prodIso_comp_on {F} (t : Hom F G) (A B : VB S.X) :
    (G.prodIso A B).hom.comp (t.on _) =
      ((t.on A).prodMap (t.on B)).comp (F.prodIso A B).hom :=
  t.prodObjIso_comp_on (.ofVB A) (.ofVB B)

theorem prod_expand (x : F.on (A.prod B)) :
    F.hom (VB.inl A B) (F.hom (VB.fst A B) x) + F.hom (VB.inr A B) (F.hom (VB.snd A B) x) = x :=
  F.prodObj_expand (.ofVB A) (.ofVB B) x

theorem on_prod_ext {x y : F.on (A.prod B)}
    (h : F.hom (VB.fst A B) x = F.hom (VB.fst A B) y)
    (g : F.hom (VB.snd A B) x = F.hom (VB.snd A B) y) :
    x = y :=
  F.prodObj_ext (.ofVB A) (.ofVB B) h g

end prod

section pi

variable {ι : Type} [Fintype ι] [DecidableEq ι] (U : ι → S.Obj)
local notation "B" => (fun i => LexChart.Obj.vb (U i))
local notation "P" => (LexChart.Obj.ofVB (S := S) (VB.pi B))

theorem piObj_expand (x : F.on (VB.pi B)) :
    ∑ i, F.map (U i) P (VB.single B i) (F.map P (U i) (VB.proj B i) x) = x := by
  simp_rw [← map_comp_apply]
  rw [← Obj.Hom.sum_apply, ← map_sum, VB.sum_single_comp_proj, map_id, Obj.id_apply]

theorem piObj_ext {x y : F.on (VB.pi B)}
    (h : ∀ i, F.map P (U i) (VB.proj B i) x = F.map P (U i) (VB.proj B i) y) :
    x = y := by
  rw [← F.piObj_expand U x]
  simp_rw [h]
  exact F.piObj_expand U y

theorem piObj_build (x : ∀ i, F.obj (U i)) (i : ι) :
    F.map P (U i) (VB.proj B i) (∑ j, F.map (U j) P (VB.single B j) (x j)) = x i := by
  rw [_root_.map_sum, Fintype.sum_eq_single i]
  · rw [← map_comp_apply, VB.proj_single, map_id, Obj.id_apply]
  · intro j hj
    rw [← map_comp_apply, VB.proj_single_of_ne _ hj.symm, map_zero, Obj.Hom.zero_apply]

def piObjIso :
    F.on (VB.pi B) ≅ₒ C.pi (fun i => F.obj (U i)) :=
  ⟨Obj.Hom.pi (fun i => F.map P (U i) (VB.proj B i)),
    (fun _ _ h => F.piObj_ext U (congrFun h)), fun x => ⟨_, funext (F.piObj_build U x)⟩⟩

theorem piObjIso_apply (x : F.on (VB.pi B)) (i : ι) :
    F.piObjIso U x i = F.map P (U i) (VB.proj B i) x := rfl

theorem piObjIso_symm_apply (x : C.pi (fun i => F.obj (U i))) :
    (F.piObjIso U).symm x = ∑ i, F.map (U i) P (VB.single B i) (x i) := by
  apply (F.piObjIso U).injective
  rw [Obj.Iso.apply_symm_apply]
  exact (funext (F.piObj_build U x)).symm

theorem piObjIso_comp_map_pi (V : S.Obj) (f : ∀ i, V.vb ⟶ᵥ (U i).vb) :
    (F.piObjIso U).hom.comp (F.map V P (VB.Hom.pi f)) =
      Obj.Hom.pi (fun i => F.map V (U i) (f i)) := by
  apply Obj.Hom.ext; intro x; funext i
  rw [Obj.Hom.comp_apply, Obj.Iso.hom_apply, piObjIso_apply,
    ← map_comp_apply, VB.proj_pi]
  rfl

theorem map_copi (V : S.Obj) (f : ∀ i, (U i).vb ⟶ᵥ V.vb) :
    F.map P V (VB.Hom.copi f) =
      (Obj.Hom.descPi (fun i => F.map (U i) V (f i))).comp (F.piObjIso U).hom := by
  apply Obj.Hom.ext; intro x
  rw [VB.Hom.copi_eq, map_sum, Obj.Hom.sum_apply, Obj.Hom.comp_apply, Obj.Hom.descPi_apply]
  exact Finset.sum_congr rfl (fun i _ => F.map_comp_apply _ (U i) _ _ _ x)

theorem piObjIso_comp_hom_piMap (V : ι → S.Obj) (f : ∀ i, (U i).vb ⟶ᵥ (V i).vb) :
    (F.piObjIso V).hom.comp (F.hom (VB.piMap f)) =
      (Obj.Hom.piMap (fun i => F.map (U i) (V i) (f i))).comp (F.piObjIso U).hom := by
  rw [VB.piMap, hom, piObjIso_comp_map_pi]
  exact Obj.Hom.ext fun x => funext fun i => F.map_comp_apply _ (U i) _ _ _ x

theorem Hom.piObjIso_comp_on {F} (t : Hom F G) :
    (G.piObjIso U).hom.comp (t.on _) =
      (Obj.Hom.piMap (fun i => t.app (U i))).comp (F.piObjIso U).hom :=
  Obj.Hom.ext fun x => funext fun i =>
    (t.naturality_apply P (U i) (VB.proj B i) x).symm

def piIso (A : ι → VB S.X) : F.on (VB.pi A) ≅ₒ C.pi (fun i => F.on (A i)) :=
  F.piObjIso (fun i => .ofVB (A i))

variable {A A' : ι → VB S.X} {D : VB S.X}

theorem piIso_apply (x : F.on (VB.pi A)) (i : ι) :
    F.piIso A x i = F.hom (VB.proj A i) x := rfl

theorem piIso_symm_apply (x : C.pi (fun i => F.on (A i))) :
    (F.piIso A).symm x = ∑ i, F.hom (VB.single A i) (x i) :=
  F.piObjIso_symm_apply (fun i => .ofVB (A i)) x

theorem piIso_comp_hom_pi (f : ∀ i, D ⟶ᵥ A i) :
    (F.piIso A).hom.comp (F.hom (VB.Hom.pi f)) =
      Obj.Hom.pi (fun i => F.hom (f i)) :=
  F.piObjIso_comp_map_pi (fun i => .ofVB (A i)) (.ofVB D) f

theorem hom_copi (f : ∀ i, A i ⟶ᵥ D) :
    F.hom (VB.Hom.copi f) =
      (Obj.Hom.descPi (fun i => F.hom (f i))).comp (F.piIso A).hom :=
  F.map_copi (fun i => .ofVB (A i)) (.ofVB D) f

theorem piIso_comp_hom_piMap (f : ∀ i, A i ⟶ᵥ A' i) :
    (F.piIso A').hom.comp (F.hom (VB.piMap f)) =
      (Obj.Hom.piMap (fun i => F.hom (f i))).comp (F.piIso A).hom :=
  F.piObjIso_comp_hom_piMap (fun i => .ofVB (A i)) (fun i => .ofVB (A' i)) f

theorem Hom.piIso_comp_on {F} (t : Hom F G) (A : ι → VB S.X) :
    (G.piIso A).hom.comp (t.on _) =
      (Obj.Hom.piMap (fun i => t.on (A i))).comp (F.piIso A).hom :=
  t.piObjIso_comp_on (fun i => .ofVB (A i))

theorem pi_expand (x : F.on (VB.pi A)) :
    ∑ i, F.hom (VB.single A i) (F.hom (VB.proj A i) x) = x :=
  F.piObj_expand (fun i => .ofVB (A i)) x

theorem on_pi_ext {x y : F.on (VB.pi A)}
    (h : ∀ i, F.hom (VB.proj A i) x = F.hom (VB.proj A i) y) :
    x = y :=
  F.piObj_ext (fun i => .ofVB (A i)) h

end pi

/-! ## Exact sequences -/

theorem map_prod_ses
    (U V W Z : S.Obj) {f : U.vb ⟶ᵥ V.vb} {g : U.vb ⟶ᵥ W.vb}
    {a : V.vb ⟶ᵥ Z.vb} {b : W.vb ⟶ᵥ Z.vb}
    (h : VB.SES (f.prod g) (a.coprod b)) :
    ((F.map U V f).prod (F.map U W g)).LExact
      ((F.map V Z a).desc (F.map W Z b)) :=
  (F.map_ses U (.ofVB _) Z h).transport
    (.refl _) (F.prodObjIso V W) (.refl _)
    (F.prodObjIso_comp_map_prod V W U f g) (F.map_coprod V W Z a b)

theorem hom_prod_ses
    {A B D E : VB S.X}
    {f : A ⟶ᵥ B} {g : A ⟶ᵥ D} {a : B ⟶ᵥ E} {b : D ⟶ᵥ E}
    (h : VB.SES (f.prod g) (a.coprod b)) :
    ((F.hom f).prod (F.hom g)).LExact ((F.hom a).desc (F.hom b)) :=
  F.map_prod_ses (.ofVB A) (.ofVB B) (.ofVB D) (.ofVB E) h

theorem Acyclic.map_prod_ses {F : LexMod S C}
    (U V W Z : S.Obj) {f : U.vb ⟶ᵥ V.vb} {g : U.vb ⟶ᵥ W.vb}
    {a : V.vb ⟶ᵥ Z.vb} {b : W.vb ⟶ᵥ Z.vb}
    (h : VB.SES (f.prod g) (a.coprod b)) (hu : F.Acyclic U.vb) :
    ((F.map U V f).prod (F.map U W g)).Short
      ((F.map V Z a).desc (F.map W Z b)) :=
  (hu.map_ses U (.ofVB _) Z h).transport
    (.refl _) (F.prodObjIso V W) (.refl _)
    (F.prodObjIso_comp_map_prod V W U f g) (F.map_coprod V W Z a b)

theorem Acyclic.hom_prod_ses {F : LexMod S C}
    {A B D E : VB S.X}
    {f : A ⟶ᵥ B} {g : A ⟶ᵥ D} {a : B ⟶ᵥ E} {b : D ⟶ᵥ E}
    (h : VB.SES (f.prod g) (a.coprod b)) (ha : F.Acyclic A) :
    ((F.hom f).prod (F.hom g)).Short ((F.hom a).desc (F.hom b)) :=
  ha.map_prod_ses (.ofVB A) (.ofVB B) (.ofVB D) (.ofVB E) h

theorem map_pi_ses
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : S.Obj) (V : ι → S.Obj) (W : S.Obj)
    {f : ∀ i, U.vb ⟶ᵥ (V i).vb} {g : ∀ i, (V i).vb ⟶ᵥ W.vb}
    (h : VB.SES (VB.Hom.pi f) (VB.Hom.copi g)) :
    (Obj.Hom.pi fun i => F.map U (V i) (f i)).LExact
      (Obj.Hom.descPi fun i => F.map (V i) W (g i)) :=
  (F.map_ses U (.ofVB _) W h).transport
    (.refl _) (F.piObjIso V) (.refl _)
    (F.piObjIso_comp_map_pi V U f) (F.map_copi V W g)

theorem hom_pi_ses
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {A D : VB S.X} {B : ι → VB S.X}
    {f : ∀ i, A ⟶ᵥ B i} {g : ∀ i, B i ⟶ᵥ D}
    (h : VB.SES (VB.Hom.pi f) (VB.Hom.copi g)) :
    (Obj.Hom.pi fun i => F.hom (f i)).LExact (Obj.Hom.descPi fun i => F.hom (g i)) :=
  F.map_pi_ses (.ofVB A) (fun i => .ofVB (B i)) (.ofVB D) h

theorem Acyclic.map_pi_ses {F : LexMod S C}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : S.Obj) (V : ι → S.Obj) (W : S.Obj)
    {f : ∀ i, U.vb ⟶ᵥ (V i).vb} {g : ∀ i, (V i).vb ⟶ᵥ W.vb}
    (h : VB.SES (VB.Hom.pi f) (VB.Hom.copi g)) (hu : F.Acyclic U.vb) :
    (Obj.Hom.pi fun i => F.map U (V i) (f i)).Short
      (Obj.Hom.descPi fun i => F.map (V i) W (g i)) :=
  (hu.map_ses U (.ofVB _) W h).transport
    (.refl _) (F.piObjIso V) (.refl _)
    (F.piObjIso_comp_map_pi V U f) (F.map_copi V W g)

theorem Acyclic.hom_pi_ses {F : LexMod S C}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {A D : VB S.X} {B : ι → VB S.X}
    {f : ∀ i, A ⟶ᵥ B i} {g : ∀ i, B i ⟶ᵥ D}
    (h : VB.SES (VB.Hom.pi f) (VB.Hom.copi g)) (ha : F.Acyclic A) :
    (Obj.Hom.pi fun i => F.hom (f i)).Short (Obj.Hom.descPi fun i => F.hom (g i)) :=
  ha.map_pi_ses (.ofVB A) (fun i => .ofVB (B i)) (.ofVB D) h

end OAI.NumberTheory.BSD.LexMod
