module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Shape.CoOps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Const
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Quotient

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing

/-!
Sheaf of cochains. The stalk is cochains modulo vanishing near the point.
Here for general shapes.
-/

open Filter Topology
namespace Shape

variable {X Y Z : Type} {n : ℕ}
variable {S : Shape X} {T : Shape Y} {U : Shape Z} {f : X → Y} {g : Y → Z}
variable {M N L : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
variable {R R' : Type} [CommRing R] [CommRing R']
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {x : X}

section
variable (S M)

/-- Constant sheaf of cochains. -/
abbrev constantCo : Sheaf X := .const X (S.co M) ⟨_, S.co_GE M⟩

/-- Opaque quotient model to keep defeq checks shallow. -/
structure GermModel (x : X) where
  obj : DG
  q : (S.co M).Hom obj
  onto : Function.Surjective q
  ker (a) : q a = 0 ↔ cZeroNear x a
  mod (R : Type) [CommRing R] [Module R M] : Module R obj
  lin (R : Type) [CommRing R] [Module R M] :
    letI := mod R
    q.Linear R

opaque gm (x : X) : GermModel S M x := by
  let s := cZeroNear.subgroup S M x
  exact
    { obj := s.Quot
      q := s.mkQ
      onto := s.surjective_mkQ
      ker := fun _ => s.mkQ_eq_zero
      mod := fun _ _ _ => inferInstance
      lin := fun _ _ _ => s.mkQ_linear _ }

@[instance_reducible] def gc (x : X) : DG :=
  (S.gm M x).obj.rez ((S.gm M x).mod ℤ).smul (int_smul_eq_zsmul _)

def gq (x : X) : ((S.constantCo M).stalk x).Hom (S.gc M x) where
  toAddMonoidHom := (S.gm M x).q.toAddMonoidHom
  map_deg _ _ h := (S.gm M x).q.deg h
  d_map a := (S.gm M x).q.d_apply₀ a

/-- Sheaf of cochains. -/
@[instance_reducible] def sheaf : Sheaf X :=
  .ofSurjective (S.constantCo M) (S.gc M) (S.gq M)
    (fun x => (S.gm M x).onto)
    (by
      intro x a h e
      change ∀ᶠ y in 𝓝 x, a y = a x at h
      filter_upwards [h,(((S.gm M x).ker _).mp e).eventually]
        with y hy k
      rw [hy]
      exact ((S.gm M y).ker _).mpr k)

def toSheaf : (S.constantCo M).Hom (S.sheaf M) :=
  ⟨S.gq M, by intro x a h; exact ⟨a,h,Eventually.of_forall fun _ => rfl⟩⟩

theorem toSheaf_surjective : (S.toSheaf M).Surjective :=
  fun y => (S.gm M y).onto

instance [Module R M] : Module R ((S.sheaf M).stalk x) := (S.gm M x).mod R

instance [Module R M] : (S.sheaf M).Linear R :=
  .of_surjective (S.toSheaf M) (S.toSheaf_surjective M) (fun y => (S.gm M y).lin R)

theorem sheaf_GE : (S.sheaf M).GE 0 :=
  fun y => (S.co_GE M).of_surjective (S.toSheaf M y) (S.toSheaf_surjective M y)

/-- Germ. -/
def germ (x : X) : (S.co M).Hom ((S.sheaf M).stalk x) :=
  (S.toSheaf M) x

/-- Cochain gives section. -/
def toΓ : (S.co M).Hom (S.sheaf M).Γ :=
  (S.toSheaf M).Γ.comp (Sheaf.constSection _ _ _)

@[simp] theorem toΓ_apply (a x) : S.toΓ M a x = S.germ M x a := rfl

theorem germ_surjective (x : X) : Function.Surjective (S.germ M x) :=
  S.toSheaf_surjective M x

variable (R) [Module R M]

theorem germ_linear (x : X) : (S.germ M x).Linear R :=
  (S.gm M x).lin R

theorem toΓ_linear : (S.toΓ M).Linear R :=
  fun r a => DFunLike.ext _ _ fun x => S.germ_linear M R x r a

end

theorem germ_eq_zero {a} : S.germ M x a = 0 ↔ cZeroNear x a :=
  (S.gm M x).ker a

theorem germ_eq {a b} : S.germ M x a = S.germ M x b ↔ cZeroNear x (a-b) :=
  by rw [← germ_eq_zero,map_sub,sub_eq_zero]

@[simp] theorem germ_smul [Module R M] (r : R) (a) :
    S.germ M x (r • a) = r • S.germ M x a :=
  S.germ_linear M R x r a

theorem toΓ_injective (S : Shape X) (M : Type) [AddCommGroup M] :
    Function.Injective (S.toΓ M) :=
  fun _ _ h => sub_eq_zero.mp <| forall_cZeroNear.mp fun y =>
    germ_eq.mp (DFunLike.congr_fun h y)

theorem good_germ (x : X) (a) : (S.sheaf M).Good x (fun y => S.germ M y a) :=
  (S.toΓ M a).good x

theorem sheaf_good {s} : (S.sheaf M).Good x s ↔
    ∃ a, ∀ᶠ y in 𝓝 x, S.germ M y a = s y := by
  refine ⟨fun h => ?_, fun ⟨a,e⟩ => (good_germ x a).congr e⟩
  obtain ⟨a,ha⟩ := S.germ_surjective M x (s x)
  exact ⟨a,(good_germ x a).eq h ha⟩

theorem move_germ {x' : X} (e : x = x') (a) :
    (S.sheaf M).move e (S.germ M x a) = S.germ M x' a := by cases e; rfl

/-! Operations. -/

abbrev CMap.base (hf : S.CMap T f) : Plate.CMap X Y := ⟨f,hf.continuous⟩

opaque pullPack (hf : S.CMap T f) (M : Type) [AddCommGroup M] :
    {u : (T.sheaf M).Map hf.base (S.sheaf M) //
      ∀ x a, u x (T.germ M (f x) a) = S.germ M x (cPull hf M a)} := by
  let v : (T.constantCo M).Map hf.base (S.constantCo M) := Sheaf.constMap _ _ _ (cPull hf M)
  refine ⟨(T.toSheaf M).desc ((S.toSheaf M).comp v) (T.toSheaf_surjective M)
    (fun _ _ h => germ_eq_zero.mpr ((germ_eq_zero.mp h).pull hf)),
    fun _ _ => Sheaf.Map.desc_apply ..⟩

opaque coeffPack (S : Shape X) (r : M →+ N) :
    {u : (S.sheaf M).Hom (S.sheaf N) //
      ∀ x a, u x (S.germ M x a) = S.germ N x (cCoeff S r a)} := by
  let v : (S.constantCo M).Hom (S.constantCo N) := Sheaf.constMap _ _ _ (cCoeff S r)
  refine ⟨(S.toSheaf M).desc ((S.toSheaf N).comp v) (S.toSheaf_surjective M)
    (fun _ _ h => germ_eq_zero.mpr ((germ_eq_zero.mp h).coeff r)),
    fun _ _ => Sheaf.Map.desc_apply ..⟩

opaque cupPack (S : Shape X) (p : M →+ N →+ L) :
    {u : (S.sheaf M).Pair (S.sheaf N) (S.sheaf L) //
      ∀ x a b, u x (S.germ M x a) (S.germ N x b) = S.germ L x (cCupWith S p a b)} := by
  let v : (S.constantCo M).Pair (S.constantCo N) (S.constantCo L) :=
    Sheaf.constPair X _ _ _ (cCupWith S p)
  refine ⟨(v.post (S.toSheaf L)).desc (S.toSheaf M) (S.toSheaf N)
    (S.toSheaf_surjective M) (S.toSheaf_surjective N)
    (fun _ _ b h => germ_eq_zero.mpr ((germ_eq_zero.mp h).cupWith_left p b))
    (fun _ a _ h => germ_eq_zero.mpr ((germ_eq_zero.mp h).cupWith_right p a)),
    fun _ _ _ => Sheaf.Pair.desc_apply ..⟩

def sPull (hf : S.CMap T f) (M : Type) [AddCommGroup M] :
    (T.sheaf M).Map hf.base (S.sheaf M) :=
  (pullPack hf M).1

def sCoeff (S : Shape X) (u : M →+ N) :
    (S.sheaf M).Hom (S.sheaf N) :=
  (coeffPack S u).1

def sCupWith (S : Shape X) (p : M →+ N →+ L) :
    (S.sheaf M).Pair (S.sheaf N) (S.sheaf L) :=
  (cupPack S p).1

def cCnstDG (S : Shape X) (M : Type) [AddCommGroup M] :
    (DG.single M).Hom (S.co M) :=
  DG.ofSingle _ 0 (cCnst S M) (deg_cCnst S) (cycle_cCnst S)

def sCnst (S : Shape X) (M : Type) [AddCommGroup M] :
    (Sheaf.constant X M).Hom (S.sheaf M) :=
  Sheaf.ofConst _ _ ((S.toΓ M).comp (cCnstDG S M))

theorem sCnst_apply (x : X) (m : M) :
    sCnst S M x m = S.germ M x (cCnst S M m) := rfl

theorem sPull_germ (hf : S.CMap T f) (x : X) (a) :
    sPull hf M x (T.germ M (f x) a) = S.germ M x (cPull hf M a) :=
  (pullPack hf M).2 x a

theorem sCoeff_germ (u : M →+ N) (x : X) (a) :
    sCoeff S u x (S.germ M x a) = S.germ N x (cCoeff S u a) :=
  (coeffPack S u).2 x a

theorem sCupWith_germ (p : M →+ N →+ L) (x : X) (a b) :
    sCupWith S p x (S.germ M x a) (S.germ N x b) = S.germ L x (cCupWith S p a b) :=
  (cupPack S p).2 x a b

theorem sPull_toΓ (hf : S.CMap T f) (a) :
    (sPull hf M).Γ (T.toΓ M a) = S.toΓ M (cPull hf M a) :=
  DFunLike.ext _ _ fun _ => sPull_germ ..

theorem sCoeff_toΓ (u : M →+ N) (a) :
    (sCoeff S u).Γ (S.toΓ M a) = S.toΓ N (cCoeff S u a) :=
  DFunLike.ext _ _ fun _ => sCoeff_germ ..

theorem sCupWith_toΓ (p : M →+ N →+ L) (a b) :
    (sCupWith S p).Γ (S.toΓ M a) (S.toΓ N b) = S.toΓ L (cCupWith S p a b) :=
  DFunLike.ext _ _ fun _ => sCupWith_germ ..

theorem sCnst_Γ (m : M) :
    (sCnst S M).Γ (Sheaf.constantSection X M m) = S.toΓ M (cCnst S M m) := rfl

theorem CMap.refl : S.CMap S (fun x => x) := .id

theorem CMap.thenC (hf : S.CMap T f) (hg : T.CMap U g) : S.CMap U (fun x => g (f x)) :=
  hg.comp hf

theorem sPull_id (S : Shape X) (M : Type) [AddCommGroup M] :
    sPull .refl M = (S.sheaf M).id := by
  ext x a
  obtain ⟨b,rfl⟩ := S.germ_surjective M x a
  erw [sPull_germ,cPull_id]; rfl

theorem sPull_sPull (hf : S.CMap T f) (hg : T.CMap U g) (x : X)
    (a : (U.sheaf M).stalk (g (f x))) :
    sPull hf M x (sPull hg M (f x) a) = sPull (hf.thenC hg) M x a := by
  obtain ⟨b,rfl⟩ := U.germ_surjective M _ a
  rw [sPull_germ,sPull_germ,cPull_cPull,← sPull_germ]
  rfl

theorem sPull_comp (hg : T.CMap U g) (hf : S.CMap T f) (M : Type) [AddCommGroup M] :
    sPull (hf.thenC hg) M = (sPull hf M).comp (sPull hg M) := by
  ext x a; exact (sPull_sPull ..).symm

theorem sPull_eq_near {f' : X → Y} (hf : S.CMap T f) (hf' : S.CMap T f')
    (h : f =ᶠ[𝓝 x] f') (a) :
    sPull hf' M x ((T.sheaf M).move h.eq_of_nhds a) = sPull hf M x a := by
  obtain ⟨b,rfl⟩ := T.germ_surjective M _ a
  rw [move_germ,sPull_germ,sPull_germ,germ_eq]
  exact cZeroNear_cPull_sub hf' hf h.symm b

theorem sPull_congr {f' : X → Y} (hf : S.CMap T f) (hf' : S.CMap T f')
    (h : f =ᶠ[𝓝 x] f') (s : ∀ y, (T.sheaf M).stalk y) :
    sPull hf M x (s (f x)) = sPull hf' M x (s (f' x)) := by
  rw [← sPull_eq_near hf hf' h, Sheaf.move_apply]

theorem sPull_linear (hf : S.CMap T f) (M R : Type) [AddCommGroup M] [CommRing R] [Module R M] :
    (sPull hf M).Linear R := by
  intro x r a
  obtain ⟨_,rfl⟩ := T.germ_surjective M (f x) a
  rw [← germ_smul,sPull_germ,sPull_germ,(cPull_linear hf M R).map_smul,germ_smul]
  rfl

theorem sCoeff_semilinear [Module R M] [Module R' N] (S : Shape X) (u : M →+ N) (σ : R →+* R')
    (h : ∀ (r : R) x, u (r • x) = σ r • u x) :
    (sCoeff S u).Semilinear σ := by
  intro x r a
  obtain ⟨_,rfl⟩ := S.germ_surjective M x a
  rw [← germ_smul,sCoeff_germ,sCoeff_germ,(cCoeff_semilinear S u σ h).map_smul,germ_smul]

theorem sCupWith_bilinear (S : Shape X) (p : M →+ N →+ L) (R : Type) [CommRing R]
    [Module R M] [Module R N] [Module R L]
    (hl : ∀ (r : R) a b, p (r • a) b = r • p a b)
    (hr : ∀ (r : R) a b, p a (r • b) = r • p a b) :
    (sCupWith S p).Bilinear R := by
  intro x
  have h := cCupWith_bilinear S p R hl hr
  constructor <;>
    intro r a b <;>
    obtain ⟨_,rfl⟩ := S.germ_surjective M x a <;>
    obtain ⟨_,rfl⟩ := S.germ_surjective N x b <;>
    rw [← germ_smul,sCupWith_germ,sCupWith_germ]
  · rw [h.smul_left,germ_smul]
  · rw [h.smul_right,germ_smul]

theorem sCnst_linear (S : Shape X) (M R : Type) [AddCommGroup M] [CommRing R] [Module R M] :
    (sCnst S M).Linear R := by
  intro x r m
  show S.germ M x (cCnst S M (r • (m : M))) = r • S.germ M x (cCnst S M m)
  rw [cCnst_smul,germ_smul]

theorem sCoeff_id (S : Shape X) (M : Type) [AddCommGroup M] :
    sCoeff S (.id M) = (S.sheaf M).id := by
  ext x a
  obtain ⟨b,rfl⟩ := S.germ_surjective M x a
  rw [sCoeff_germ,cCoeff_id]; rfl

theorem sCoeff_sCoeff (u : N →+ L) (v : M →+ N) (x : X) (a) :
    sCoeff S u x (sCoeff S v x a) = sCoeff S (u.comp v) x a := by
  obtain ⟨b,rfl⟩ := S.germ_surjective M x a
  rw [sCoeff_germ,sCoeff_germ,cCoeff_cCoeff,sCoeff_germ]

theorem sCoeff_scale [Module R M] (r : R) (x : X) (a : (S.sheaf M).stalk x) :
    sCoeff S (AddMonoidHom.smul r) x a = r • a := by
  obtain ⟨b,rfl⟩ := S.germ_surjective M x a
  rw [sCoeff_germ,cCoeff_scale,germ_smul]

theorem sPull_sCoeff (hf : S.CMap T f) (u : M →+ N) (x : X) (a) :
    sPull hf N x (sCoeff T u (f x) a) = sCoeff S u x (sPull hf M x a) := by
  obtain ⟨b,rfl⟩ := T.germ_surjective M (f x) a
  rw [sCoeff_germ,sPull_germ,cPull_cCoeff,sPull_germ,sCoeff_germ]

theorem sPull_sCupWith (hf : S.CMap T f) (p : M →+ N →+ L) (x : X) (a b) :
    sPull hf L x (sCupWith T p (f x) a b) =
      sCupWith S p x (sPull hf M x a) (sPull hf N x b) := by
  obtain ⟨_,rfl⟩ := T.germ_surjective M (f x) a
  obtain ⟨_,rfl⟩ := T.germ_surjective N (f x) b
  rw [sCupWith_germ,sPull_germ,cPull_cCupWith,sPull_germ,sPull_germ,sCupWith_germ]

theorem sPull_sCnst (hf : S.CMap T f) (x : X) (m : M) :
    sPull hf M x (sCnst T M (f x) m) = sCnst S M x m := by
  rw [sCnst_apply,sPull_germ,cPull_cCnst,sCnst_apply]

theorem sCoeff_sCnst (S : Shape X) (u : M →+ N) (x : X) (m : M) :
    sCoeff S u x (sCnst S M x m) = sCnst S N x (u m) := by
  rw [sCnst_apply,sCoeff_germ,cCoeff_cCnst,sCnst_apply]

theorem sCupWith_sCnst_left (p : M →+ N →+ L) (x : X) (m : M) (b) :
    sCupWith S p x (sCnst S M x m) b = sCoeff S (p m) x b := by
  obtain ⟨_,rfl⟩ := S.germ_surjective N x b
  rw [sCnst_apply,sCupWith_germ,cCupWith_cCnst_left,sCoeff_germ]

theorem sCupWith_sCnst_right (p : M →+ N →+ L) (x : X) (a) (t : N) :
    sCupWith S p x a (sCnst S N x t) = sCoeff S (p.flip t) x a := by
  obtain ⟨_,rfl⟩ := S.germ_surjective M x a
  rw [sCnst_apply,sCupWith_germ,cCupWith_cCnst_right,sCoeff_germ]

theorem sCupWith_sCnst (S : Shape X) (p : M →+ N →+ L) (x : X) (m : M) (t : N) :
    sCupWith S p x (sCnst S M x m) (sCnst S N x t) = sCnst S L x (p m t) := by
  rw [sCupWith_sCnst_left,sCoeff_sCnst]

variable {M' N' L' : Type} [AddCommGroup M'] [AddCommGroup N'] [AddCommGroup L']

theorem sCoeff_sCupWith (p : M →+ N →+ L) (p' : M' →+ N' →+ L')
    (u : M →+ M') (v : N →+ N') (w : L →+ L')
    (h : ∀ a b, w (p a b) = p' (u a) (v b)) (x : X) (a b) :
    sCoeff S w x (sCupWith S p x a b) =
      sCupWith S p' x (sCoeff S u x a) (sCoeff S v x b) := by
  obtain ⟨_,rfl⟩ := S.germ_surjective M x a
  obtain ⟨_,rfl⟩ := S.germ_surjective N x b
  rw [sCupWith_germ,sCoeff_germ,cCoeff_cCupWith p p' u v w h,
      sCoeff_germ,sCoeff_germ,sCupWith_germ]

theorem sCupWith_assoc (p : M →+ N →+ M') (r : M' →+ L →+ L')
    (s : N →+ L →+ N') (t : M →+ N' →+ L')
    (h : ∀ a b c, r (p a b) c = t a (s b c)) (x : X) (a b c) :
    sCupWith S r x (sCupWith S p x a b) c = sCupWith S t x a (sCupWith S s x b c) := by
  obtain ⟨_,rfl⟩ := S.germ_surjective M x a
  obtain ⟨_,rfl⟩ := S.germ_surjective N x b
  obtain ⟨_,rfl⟩ := S.germ_surjective L x c
  rw [sCupWith_germ,sCupWith_germ,sCupWith_germ,sCupWith_germ,
      cCupWith_assoc p r s t h]

/-! Local maps. -/

theorem sPull_injective (hf : S.CMap T f) (M : Type) [AddCommGroup M]
    (h : CubeLiftAt hf x) :
    Function.Injective (sPull hf M x) := by
  rw [injective_iff_map_eq_zero]
  intro a
  obtain ⟨_,rfl⟩ := T.germ_surjective M (f x) a
  rw [sPull_germ,germ_eq_zero,germ_eq_zero,cZeroNear_cPull hf h]
  exact id

theorem sPull_surjective (hf : S.CMap T f) (M : Type) [AddCommGroup M]
    (h : Function.Injective f) :
    (sPull hf M).Surjective := by
  intro x a
  obtain ⟨b,rfl⟩ := S.germ_surjective M x a
  obtain ⟨c,rfl⟩ := cPull_surjective hf M h b
  exact ⟨_,sPull_germ hf x c⟩

theorem sPull_bijective (hf : S.CMap T f) (M : Type) [AddCommGroup M]
    (h : IsOpenEmbedding f) (hr : S.Reflects T f) :
    (sPull hf M).Bijective := fun x =>
  ⟨sPull_injective hf M (hr.cubeLiftAt hf (fun _ => h.isOpenMap.image_mem_nhds)),
    sPull_surjective hf M h.injective x⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Shape
