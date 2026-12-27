module

public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.mappingFiber.LES
public import OAI.NumberTheory.BirchSwinnertonDyer.FiberSES
public import OAI.NumberTheory.BirchSwinnertonDyer.ClassesHom
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.IsSES.ExactPairMore

/-!
# Adjoining to the source of a map before taking the fiber
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits _root_.CochainComplex CochainComplex mappingFiber _root_.HomologicalComplex HomologicalComplex
open scoped ZeroObject

variable {D : Type*} [Category* D] [Abelian D]
  {X Y Z W Y' : CochainComplex D ℤ}

namespace Room

variable (f : X ⟶ Z) (g : Y ⟶ Z)

abbrev door := biprod.desc f g
abbrev Hall := mappingFiber (door f g)

def enter : mappingFiber f ⟶ Hall f g :=
  map _ _ biprod.inl (𝟙 Z) (by simp [door])

def leave : Hall f g ⟶ Y :=
  π _ ≫ biprod.snd

section Split

variable {A B C : D}

private lemma split (a : A ⟶ B) (b : B ⟶ C) (r : B ⟶ A) (s : C ⟶ B)
    (z : a ≫ b = 0) (x : a ≫ r = 𝟙 A) (y : s ≫ b = 𝟙 C)
    (t : r ≫ a + b ≫ s = 𝟙 B) : IsSES a b :=
  (ShortComplex.Splitting.mk (S := .mk a b z) r s x y t).shortExact.ses

lemma inl_snd : IsSES (biprod.inl : A ⟶ A ⊞ B) biprod.snd :=
  split _ _ biprod.fst biprod.inr biprod.inl_snd biprod.inl_fst biprod.inr_snd biprod.total

lemma inr_fst : IsSES (biprod.inr : B ⟶ A ⊞ B) biprod.fst :=
  split _ _ biprod.snd biprod.inl biprod.inr_fst biprod.inr_snd biprod.inl_fst
    (by rw [add_comm,biprod.total])

private lemma id_zero : IsSES (𝟙 A) (0 : A ⟶ 0) := by
  refine split _ _ (𝟙 _) 0 ?_ ?_ ?_ ?_ <;> simp

private lemma zero_id : IsSES (0 : 0 ⟶ A) (𝟙 A) := by
  refine split _ _ 0 (𝟙 _) ?_ ?_ ?_ ?_ <;> simp

end Split

lemma extension : IsSES (enter f g) (leave f g) := by
  refine (ses f).nine_mid (ses (door f g)) zero_id id_zero inl_snd ?_ ?_ ?_ ?_ ?_
  · rw [enter,leave,map_π_assoc,biprod.inl_snd,comp_zero]
  · rw [enter,← loopMap_ι,loopMap,map_id]
  · rw [enter,map_π]
  · rw [leave,(ses _).zero_assoc,zero_comp,zero_comp]
  · rw [Category.comp_id,leave]

lemma boundary (i : ℤ) :
    homologyMap g i ≫ δ f i = (extension f g).δ i := by
  rw [δ,δ',homologyMap_loopH_assoc]
  let m := map g (door f g) biprod.inr (𝟙 Z) (by simp [door])
  rw [← (ses g).δ'_natural (extension f g) (ι f) m (𝟙 Y) ?_ ?_,homologyMap_id,
    Category.id_comp,IsSES.δ]
  · unfold m
    rw [enter,← loopMap_ι,← loopMap_ι]
  · unfold m
    rw [leave,map_π_assoc,biprod.inr_snd]

/-! ## Forget Y, project Z -/

variable {f g} (h : X ⟶ W) (q : Z ⟶ W) (hf : f ≫ q = h) (hg : g ≫ q = 0)

lemma door_forget (hf : f ≫ q = h) (hg : g ≫ q = 0) :
    biprod.fst ≫ h = door f g ≫ q := by
  refine biprod.hom_ext' _ _ ?_ ?_
  · simp [door,hf]
  · simp [door,hg]

def forgetTo : Hall f g ⟶ mappingFiber h :=
  map _ _ _ _ (door_forget h q hf hg)

variable (k : Y' ⟶ Z) (e : Y ⟶ Y') (ke : e ≫ k = g)

def back : mappingFiber e ⟶ Hall f g :=
  map _ _ biprod.inr k (by simp [door,ke])

lemma back_leave : back (f := f) k e ke ≫ leave f g = π e := by
  rw [back,leave,map_π_assoc,biprod.inr_snd,Category.comp_id]

lemma project (s : IsSES k q) :
    IsSES (back k e ke) (forgetTo h q hf hg) :=
  isSES_map inr_fst s

include ke in
lemma mono_forget (s : IsSES k q) (i j : ℤ) (d : i + 1 = j)
    (hi : Epi (homologyMap e i)) (hj : Mono (homologyMap e j)) :
    Mono (homologyMap (forgetTo h q hf hg) j) :=
  ((project h q hf hg k e ke s).exact₂ j).mono_iff.mpr
    (((exactAt_iff e i j d).mpr ⟨hi,hj⟩).isZero_homology.eq_of_src _ _)

include ke in
lemma epi_forget (s : IsSES k q) (i : ℤ) (hi : Epi (homologyMap e i)) :
    Epi (homologyMap (forgetTo h q hf hg) i) := by
  have m := (exact₁ e i).mono_iff.mpr ((exact₃ e i).epi_iff.mp hi)
  rw [← back_leave (f := f) k e ke,homologyMap_comp] at m
  have t := project h q hf hg k e ke s
  exact (t.exact₃ i).epi_iff.mpr ((t.exact₁ i).mono_iff.mp
    (mono_of_mono _ (homologyMap (leave f g) _)))

/-! ## Coordinates -/

variable (f g)

def first : Hall f g ⟶ X := π _ ≫ biprod.fst

abbrev air := snd (door f g) 1 0 rfl

lemma parts (i) :
    fst (door f g) i ≫ (door f g).f i =
      (first f g).f i ≫ f.f i + (leave f g).f i ≫ g.f i := by
  change (π (door f g)).f i ≫ _ = _
  rw [← comp_f, ← comp_f, ← comp_f]
  change _ = ((first f g ≫ f) + (leave f g ≫ g)).f i
  rw [first,leave,Category.assoc,Category.assoc,
    ← Preadditive.comp_add]
  have e : door f g = biprod.fst ≫ f + biprod.snd ≫ g := by
    apply biprod.hom_ext' <;> simp [door]
  exact congrArg (fun m => (π (door f g) ≫ m).f i) e

lemma d_air (z : IsZero (Z.X (-1))) :
    (Hall f g).d 0 1 ≫ air f g =
      (first f g).f 0 ≫ f.f 0 + (leave f g).f 0 ≫ g.f 0 := by
  rw [air,d_snd _ 0 1 (-1) rfl rfl,z.eq_of_src (Z.d _ _) 0,comp_zero,sub_zero,parts]

variable {U : D} {f g}
    (b : U ⟶ (Hall f g).X 1) (hb : b ≫ (Hall f g).d 1 (1+1) = 0)

include hb in
lemma equation :
    (b ≫ (first f g).f 1) ≫ f.f 1 + (b ≫ (leave f g).f 1) ≫ g.f 1 =
      (b ≫ air f g) ≫ Z.d 0 1 := by
  have z := congrArg (· ≫ snd (door f g) _ _ rfl) hb
  rwa [Category.assoc,d_snd _ 1 _ 0 rfl rfl,Preadditive.comp_sub,parts,
    Preadditive.comp_add,← Category.assoc,← Category.assoc b _ (g.f _),
    ← Category.assoc b _ (Z.d ..),zero_comp,sub_eq_zero] at z

lemma shift (x : U ⟶ X.X 0) :
    ∃ b' hb', (Hall f g).clsHom 1 b' hb' = (Hall f g).clsHom 1 b hb ∧
      b' ≫ air f g = b ≫ air f g - x ≫ f.f 0 := by
  let j : X ⟶ X ⊞ Y := biprod.inl
  let t := x ≫ j.f 0 ≫ inl (door f g) 0
  refine ⟨b - t ≫ (Hall f g).d 0 1,by
    rw [Preadditive.sub_comp,hb,Category.assoc,d_comp_d,comp_zero,sub_self],?_,?_⟩
  · rw [clsHom_sub _ _ _ hb (t ≫ (Hall f g).d 0 1) (by rw [Category.assoc,d_comp_d,comp_zero]),
      clsHom_comp_d,sub_zero]
  · unfold t
    rw [Preadditive.sub_comp,Category.assoc,Category.assoc,Category.assoc,inl_d_assoc _ 0 1 rfl,
      Preadditive.add_comp,Category.assoc,Category.assoc (door f g |>.f 0),
      air,mappingFiber.inl_snd,inr_snd,comp_zero,Category.comp_id,zero_add,← comp_f,
      show j ≫ door f g = f from biprod.inl_desc ..]

lemma invisible (mono : Mono (homologyMap (forgetTo h q hf hg) 1))
    (z : b ≫ (first f g).f 1 = 0) (a : (b ≫ air f g) ≫ q.f 0 = 0) :
    (Hall f g).clsHom 1 b hb = 0 := by
  have r : b ≫ (forgetTo h q hf hg).f 1 = 0 := by
    refine hom_ext h 0 (by decide) ?_ ?_
    · rw [forgetTo,Category.assoc,map_f_fst,zero_comp]
      exact z
    · rw [forgetTo,Category.assoc,map_f_snd,zero_comp,← Category.assoc]
      exact a
  rw [← cancel_mono (homologyMap (forgetTo h q hf hg) 1),clsHom_homologyMap,zero_comp]
  exact (clsHom_congr _ _ r).trans (clsHom_zero ..)

include hf hg ke in
lemma mono_d (z : IsZero (Z.X (-1))) (y : IsZero (Y.X (-1)))
    (m : Mono (h.f 0)) (i : Mono (k.f 0)) (e0 : Mono (homologyMap e 0)) :
    Mono ((Hall f g).d 0 1) := by
  refine Preadditive.mono_of_cancel_zero _ (fun {V} b db => ?_)
  have r := congrArg (· ≫ air f g) db
  let x₁ := b ≫ (first f g).f 0
  let x₂ := b ≫ (leave f g).f 0
  rw [Category.assoc,d_air f g z,Preadditive.comp_add,← Category.assoc,
    ← Category.assoc b _ (g.f _),zero_comp] at r
  change x₁ ≫ f.f 0 + x₂ ≫ g.f 0 = 0 at r
  have u : x₁ = 0 := by
    have l := congrArg (· ≫ q.f 0) r
    rw [Preadditive.add_comp,Category.assoc,Category.assoc x₂,← comp_f f q,← comp_f g q,
      hf,hg,zero_f,comp_zero,add_zero] at l
    exact (cancel_mono (h.f 0)).mp (by simpa using l)
  have ex : x₂ ≫ e.f 0 = 0 := by
    rw [← cancel_mono (k.f 0),Category.assoc,← comp_f,ke,zero_comp]
    rwa [u,zero_comp,zero_add] at r
  have cy : x₂ ≫ Y.d 0 (0+1) = 0 := cycleHom_map _ 0 (leave _ _) _ db
  have c : Y.clsHom 0 x₂ cy = 0 := by
    rw [← cancel_mono (homologyMap e 0),clsHom_homologyMap,zero_comp]
    exact (clsHom_congr _ _ ex).trans (clsHom_zero ..)
  have v : x₂ = 0 := by
    obtain ⟨_,p,_,_,eq⟩ := (Y.clsHom_eq_zero_iff 0 (-1) rfl x₂ cy).mp c
    rw [← cancel_epi p,eq,y.eq_of_src (Y.d _ _) 0,comp_zero,comp_zero]
  refine hom_ext _ (-1) (by decide) ?_ (z.eq_of_tgt _ _)
  have total : (π (door f g)).f 0 =
      (first f g).f 0 ≫ (biprod.inl : X ⟶ X ⊞ Y).f 0 +
        (leave f g).f 0 ≫ (biprod.inr : Y ⟶ X ⊞ Y).f 0 := by
    rw [← comp_f,← comp_f]
    refine congrArg (fun j => j.f 0) (show π _ = first f g ≫ _ + leave f g ≫ _ from ?_)
    rw [first,leave,Category.assoc,Category.assoc,← Preadditive.comp_add,biprod.total,
      Category.comp_id]
  unfold x₁ at u
  unfold x₂ at v
  rw [zero_comp,← π_f,total,Preadditive.comp_add,← Category.assoc,u,← Category.assoc,v,
    zero_comp,zero_comp,zero_add]

section Low
variable (L : CochainComplex D ℤ) (m : Mono (L.d 0 1))

include m

lemma h0 : IsZero (L.homology 0) := by
  refine IsZero.of_epi (L.homologyπ 0) ?_
  rw [IsZero.iff_id_eq_zero,← cancel_mono (L.iCycles 0),← cancel_mono (L.d 0 1)]
  simp

lemma cycles : IsSES (L.toCycles 0 1) (L.homologyπ 1) where
  toExactPair := .of_isCokernel (L.toCycles_comp_homologyπ ..) (L.homologyIsCokernel 0 1 (by simp))
  mono :=
    have : Mono (L.toCycles 0 1 ≫ L.iCycles 1) := by rw [toCycles_i]; exact m
    mono_of_mono _ (L.iCycles 1)
  epi := inferInstance

lemma bord (x : U ⟶ L.X 1) (hx : x ≫ L.d 1 (1+1) = 0) (zero : L.clsHom 1 x hx = 0) :
    ∃ y, y ≫ L.d 0 1 = x := by
  unfold clsHom at zero
  refine ⟨(cycles L m).lift _ zero,?_⟩
  rw [← toCycles_i,(cycles L m).lift_f_assoc,liftCycles_i]

end Low

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Room
