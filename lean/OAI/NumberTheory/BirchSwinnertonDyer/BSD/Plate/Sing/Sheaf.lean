module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Shape.SheafComparison
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Cochain
public import Mathlib.Topology.Homotopy.LocallyContractible
public import Mathlib.Topology.IsLocalHomeomorph
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Homotopy

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing

/-! Sheaf of continuous cube cochains. Specialized API. -/

open Topology Filter TopologicalSpace

variable {X Y Z : Type} {n : ℕ}
variable {M N L : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
variable {R R' : Type} [CommRing R] [CommRing R']
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

variable (X M) in
/-- Sheaf of cochains. -/
abbrev CoSheaf : Sheaf X := (space X).sheaf M

namespace CoSheaf
variable {x : X}

theorem ge (X M : Type) [TopologicalSpace X] [AddCommGroup M] :
    (CoSheaf X M).GE 0 :=
  Shape.sheaf_GE (space X) M

variable (X M) in
abbrev germ (x : X) : (Co X M).Hom ((CoSheaf X M).stalk x) :=
  (space X).germ M x

variable (X M) in
abbrev toΓ : (Co X M).Hom (CoSheaf X M).Γ :=
  (space X).toΓ M

abbrev toΓOn (v : Set X) (M : Type) [AddCommGroup M] :
    (Co X M).Hom ((CoSheaf X M).ΓOn v) :=
  (space X).toΓOn M v

section
variable (X M)

theorem toΓ_apply (a x) : toΓ X M a x = germ X M x a :=
  Shape.toΓ_apply (space X) M a x

theorem germ_surjective (x : X) : Function.Surjective (germ X M x) :=
  Shape.germ_surjective (space X) M x

variable (R) [Module R M]

theorem germ_linear (x : X) : (germ X M x).Linear R :=
  Shape.germ_linear (space X) M R x

theorem toΓ_linear : (toΓ X M).Linear R :=
  Shape.toΓ_linear (space X) M R

end

theorem germ_eq_zero {a} : germ X M x a = 0 ↔ Sing.zeroNear x a :=
  Shape.germ_eq_zero

theorem germ_eq {a b} : germ X M x a = germ X M x b ↔ Sing.zeroNear x (a-b) :=
  Shape.germ_eq

theorem germ_smul [Module R M] (r : R) (a) :
    germ X M x (r • a) = r • germ X M x a :=
  Shape.germ_smul r a

theorem toΓ_injective (X : Type) [TopologicalSpace X] (M : Type) [AddCommGroup M] :
    Function.Injective (toΓ X M) :=
  Shape.toΓ_injective (space X) M

theorem good_germ (x : X) (a) : (CoSheaf X M).Good x (fun y => germ X M y a) :=
  Shape.good_germ x a

theorem good {s} : (CoSheaf X M).Good x s ↔
    ∃ a, ∀ᶠ y in 𝓝 x, germ X M y a = s y :=
  Shape.sheaf_good

theorem move_germ {x' : X} (e : x = x') (a) :
    (CoSheaf X M).move e (germ X M x a) = germ X M x' a :=
  Shape.move_germ e a

/-! Operations. -/

abbrev pull (f : CMap X Y) (M : Type) [AddCommGroup M] :
    (CoSheaf Y M).Map f (CoSheaf X M) :=
  Shape.sPull (space_cMap f.continuous) M

abbrev coeff (X : Type) [TopologicalSpace X] (u : M →+ N) :
    (CoSheaf X M).Hom (CoSheaf X N) :=
  Shape.sCoeff (space X) u

abbrev cupWith (X : Type) [TopologicalSpace X] (p : M →+ N →+ L) :
    (CoSheaf X M).Pair (CoSheaf X N) (CoSheaf X L) :=
  Shape.sCupWith (space X) p

abbrev cnst (X : Type) [TopologicalSpace X] (M : Type) [AddCommGroup M] :
    (Sheaf.constant X M).Hom (CoSheaf X M) :=
  Shape.sCnst (space X) M

theorem cnst_apply (x : X) (m : M) :
    cnst X M x m = germ X M x (Sing.cnst X M m) :=
  Shape.sCnst_apply x m

theorem pull_germ (f : CMap X Y) (x : X) (a) :
    pull f M x (germ Y M (f x) a) = germ X M x (Sing.pull f.continuous M a) :=
  Shape.sPull_germ (space_cMap f.continuous) x a

theorem coeff_germ (u : M →+ N) (x : X) (a) :
    coeff X u x (germ X M x a) = germ X N x (Sing.coeff X u a) :=
  Shape.sCoeff_germ u x a

theorem cupWith_germ (p : M →+ N →+ L) (x : X) (a b) :
    cupWith X p x (germ X M x a) (germ X N x b) = germ X L x (Sing.cupWith X p a b) :=
  Shape.sCupWith_germ p x a b

theorem pull_toΓ (f : CMap X Y) (a) :
    (pull f M).Γ (toΓ Y M a) = toΓ X M (Sing.pull f.continuous M a) :=
  Shape.sPull_toΓ (space_cMap f.continuous) a

theorem coeff_toΓ (u : M →+ N) (a) :
    (coeff X u).Γ (toΓ X M a) = toΓ X N (Sing.coeff X u a) :=
  Shape.sCoeff_toΓ u a

theorem cupWith_toΓ (p : M →+ N →+ L) (a b) :
    (cupWith X p).Γ (toΓ X M a) (toΓ X N b) = toΓ X L (Sing.cupWith X p a b) :=
  Shape.sCupWith_toΓ p a b

theorem cnst_Γ (m : M) :
    (cnst X M).Γ (Sheaf.constantSection X M m) = toΓ X M (Sing.cnst X M m) :=
  Shape.sCnst_Γ m

theorem pull_id (X : Type) [TopologicalSpace X] (M : Type) [AddCommGroup M] :
    pull (.id X) M = (CoSheaf X M).id :=
  Shape.sPull_id (space X) M

theorem pull_pull (f : CMap X Y) (g : CMap Y Z) (x : X)
    (a : (CoSheaf Z M).stalk (g (f x))) :
    pull f M x (pull g M (f x) a) = pull (g.comp f) M x a :=
  Shape.sPull_sPull (space_cMap f.continuous) (space_cMap g.continuous) x a

theorem pull_comp (g : CMap Y Z) (f : CMap X Y) (M : Type) [AddCommGroup M] :
    pull (g.comp f) M = (pull f M).comp (pull g M) :=
  Shape.sPull_comp (space_cMap g.continuous) (space_cMap f.continuous) M

theorem pull_eq_near (f : CMap X Y) (f' : CMap X Y)
    (h : f =ᶠ[𝓝 x] f') (a) :
    pull f' M x ((CoSheaf Y M).move h.eq_of_nhds a) = pull f M x a :=
  Shape.sPull_eq_near (space_cMap f.continuous) (space_cMap f'.continuous) h a

theorem pull_congr (f : CMap X Y) (f' : CMap X Y)
    (h : f =ᶠ[𝓝 x] f') (s : ∀ y, (CoSheaf Y M).stalk y) :
    pull f M x (s (f x)) = pull f' M x (s (f' x)) :=
  Shape.sPull_congr (space_cMap f.continuous) (space_cMap f'.continuous) h s

theorem pull_linear (f : CMap X Y) (M R : Type) [AddCommGroup M] [CommRing R] [Module R M] :
    (pull f M).Linear R :=
  Shape.sPull_linear (space_cMap f.continuous) M R

theorem coeff_semilinear [Module R M] [Module R' N] (X : Type) [TopologicalSpace X]
    (u : M →+ N) (σ : R →+* R')
    (h : ∀ (r : R) x, u (r • x) = σ r • u x) :
    (coeff X u).Semilinear σ :=
  Shape.sCoeff_semilinear (space X) u σ h

theorem cupWith_bilinear (X : Type) [TopologicalSpace X] (p : M →+ N →+ L) (R : Type) [CommRing R]
    [Module R M] [Module R N] [Module R L]
    (hl : ∀ (r : R) a b, p (r • a) b = r • p a b)
    (hr : ∀ (r : R) a b, p a (r • b) = r • p a b) :
    (cupWith X p).Bilinear R :=
  Shape.sCupWith_bilinear (space X) p R hl hr

theorem cnst_linear (X : Type) [TopologicalSpace X] (M R : Type) [AddCommGroup M] [CommRing R]
    [Module R M] :
    (cnst X M).Linear R :=
  Shape.sCnst_linear (space X) M R

theorem coeff_id (X : Type) [TopologicalSpace X] (M : Type) [AddCommGroup M] :
    coeff X (.id M) = (CoSheaf X M).id :=
  Shape.sCoeff_id (space X) M

theorem coeff_coeff (u : N →+ L) (v : M →+ N) (x : X) (a) :
    coeff X u x (coeff X v x a) = coeff X (u.comp v) x a :=
  Shape.sCoeff_sCoeff u v x a

theorem coeff_scale [Module R M] (r : R) (x : X) (a : (CoSheaf X M).stalk x) :
    coeff X (AddMonoidHom.smul r) x a = r • a :=
  Shape.sCoeff_scale r x a

theorem pull_coeff (f : CMap X Y) (u : M →+ N) (x : X) (a) :
    pull f N x (coeff Y u (f x) a) = coeff X u x (pull f M x a) :=
  Shape.sPull_sCoeff (space_cMap f.continuous) u x a

theorem pull_cupWith (f : CMap X Y) (p : M →+ N →+ L) (x : X) (a b) :
    pull f L x (cupWith Y p (f x) a b) =
      cupWith X p x (pull f M x a) (pull f N x b) :=
  Shape.sPull_sCupWith (space_cMap f.continuous) p x a b

theorem pull_cnst (f : CMap X Y) (x : X) (m : M) :
    pull f M x (cnst Y M (f x) m) = cnst X M x m :=
  Shape.sPull_sCnst (space_cMap f.continuous) x m

theorem coeff_cnst (X : Type) [TopologicalSpace X] (u : M →+ N) (x : X) (m : M) :
    coeff X u x (cnst X M x m) = cnst X N x (u m) :=
  Shape.sCoeff_sCnst (space X) u x m

theorem cupWith_cnst_left (p : M →+ N →+ L) (x : X) (m : M) (b) :
    cupWith X p x (cnst X M x m) b = coeff X (p m) x b :=
  Shape.sCupWith_sCnst_left p x m b

theorem cupWith_cnst_right (p : M →+ N →+ L) (x : X) (a) (t : N) :
    cupWith X p x a (cnst X N x t) = coeff X (p.flip t) x a :=
  Shape.sCupWith_sCnst_right p x a t

theorem cupWith_cnst (X : Type) [TopologicalSpace X] (p : M →+ N →+ L) (x : X) (m : M) (t : N) :
    cupWith X p x (cnst X M x m) (cnst X N x t) = cnst X L x (p m t) :=
  Shape.sCupWith_sCnst (space X) p x m t

variable {M' N' L' : Type} [AddCommGroup M'] [AddCommGroup N'] [AddCommGroup L']

theorem coeff_cupWith (p : M →+ N →+ L) (p' : M' →+ N' →+ L')
    (u : M →+ M') (v : N →+ N') (w : L →+ L')
    (h : ∀ a b, w (p a b) = p' (u a) (v b)) (x : X) (a b) :
    coeff X w x (cupWith X p x a b) =
      cupWith X p' x (coeff X u x a) (coeff X v x b) :=
  Shape.sCoeff_sCupWith p p' u v w h x a b

theorem cupWith_assoc (p : M →+ N →+ M') (r : M' →+ L →+ L')
    (s : N →+ L →+ N') (t : M →+ N' →+ L')
    (h : ∀ a b c, r (p a b) c = t a (s b c)) (x : X) (a b c) :
    cupWith X r x (cupWith X p x a b) c = cupWith X t x a (cupWith X s x b c) :=
  Shape.sCupWith_assoc p r s t h x a b c

theorem pull_surjective (f : CMap X Y) (M : Type) [AddCommGroup M]
    (h : Function.Injective f) :
    (pull f M).Surjective :=
  Shape.sPull_surjective (space_cMap f.continuous) M h

theorem pull_bijective_at (f : CMap X Y) (M : Type) [AddCommGroup M]
    (hf : IsEmbedding f) (hx : Set.range f ∈ 𝓝 (f x)) :
    Function.Bijective (pull f M x) := by
  refine ⟨Shape.sPull_injective (space_cMap f.continuous) M ?_,
    pull_surjective f M hf.injective x⟩
  apply (Shape.space_reflects hf.isInducing).cubeLiftAt
  intro v hv
  rw [← hf.isInducing.map_nhds_of_mem x hx]
  exact image_mem_map hv

theorem pull_bijective_open (f : CMap X Y) (M : Type) [AddCommGroup M]
    (hf : IsOpenEmbedding f) :
    (pull f M).Bijective :=
  Shape.sPull_bijective (space_cMap f.continuous) M hf (Shape.space_reflects hf.isInducing)

theorem pull_bijective_on (f : CMap X Y) (M : Type) [AddCommGroup M] {v : Set X}
    (hf : IsLocalHomeomorphOn f v) (hx : x ∈ v) :
    Function.Bijective (pull f M x) := by
  obtain ⟨w,hw,e⟩ := (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict v).mp hf x hx
  let y : w := ⟨x,mem_of_mem_nhds hw⟩
  have h := pull_bijective_open (f.comp (.subtype w)) M e y
  rw [pull_comp] at h
  exact (Function.Bijective.of_comp_iff'
    (pull_bijective_at (.subtype w) M (x := y) .subtypeVal (by simpa using hw)) _).mp h

theorem pull_bijective (f : CMap X Y) (M : Type) [AddCommGroup M]
    (hf : IsLocalHomeomorph f) :
    (pull f M).Bijective :=
  fun _ => pull_bijective_on f M
    (isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mp hf) (Set.mem_univ _)

private theorem cnstDG_qi (X : Type) [TopologicalSpace X] [ContractibleSpace X]
    (M : Type) [AddCommGroup M] :
    ((space X).cCnstDG M).QI :=
  let ⟨y,⟨p⟩⟩ := id_nullhomotopic X
  Shape.cCnstDG_qi .id y (fun _ => continuous_const) _
    (shapePath p.continuous) (by simp) (by simp) M

/-- Stalkwise quasi-isomorphism. -/
theorem cnst_qi [StronglyLocallyContractibleSpace X]
    (M : Type) [AddCommGroup M] (x : X) :
    (cnst X M x).QI := by
  apply Shape.sCnst_qi_of_basis
  intro v hv
  obtain ⟨w,⟨hw,ct⟩,sub⟩ := (StronglyLocallyContractibleSpace.contractible_basis x).mem_iff.mp hv
  refine ⟨w,inferInstance,space w,Subtype.val,space_cMap continuous_subtype_val, ?_, ?_,
    .subtypeVal, Shape.space_reflects .subtypeVal, cnstDG_qi w M⟩
  · simpa using sub
  · simpa using hw

theorem pull_qi [StronglyLocallyContractibleSpace X] [StronglyLocallyContractibleSpace Y]
    (f : CMap X Y) (M : Type) [AddCommGroup M] (x : X) :
    (pull f M x).QI :=
  Shape.sPull_qi (space_cMap f.continuous) (cnst_qi M x) (cnst_qi M (f x))

theorem coeff_injective (X : Type) [TopologicalSpace X] (u : M →+ N) (hu : Function.Injective u) :
    (coeff X u).Injective :=
  Shape.sCoeff_injective (space X) u hu

theorem coeff_surjective (X : Type) [TopologicalSpace X] (u : M →+ N) (hu : Function.Surjective u) :
    (coeff X u).Surjective :=
  Shape.sCoeff_surjective (space X) u hu

theorem coeff_exact (u : M →+ N) (v : N →+ L) (h : Function.Exact u v) (x : X) :
    Function.Exact (coeff X u x) (coeff X v x) :=
  Shape.sCoeff_exact (space X) u v h x

variable (X R) in
abbrev cup : (CoSheaf X R).Pair (CoSheaf X R) (CoSheaf X R) :=
  cupWith X .mul

variable (X R) in
theorem cup_bilinear : (cup X R).Bilinear R :=
  cupWith_bilinear X (.mul : R →+ R →+ R) R (fun r x y => mul_assoc r x y)
    (fun r x y => mul_left_comm x r y)

/-! Sections over subsets. -/

abbrev subtype (v : Set X) (M : Type) [AddCommGroup M] :
    ((CoSheaf X M).restrict v).Hom (CoSheaf v M) :=
  (pull (.subtype v) M).adjoint

theorem subtype_bijective {v : Set X} (hv : IsOpen v) (M : Type) [AddCommGroup M] :
    (subtype v M).Bijective := fun x =>
  pull_bijective_open _ M hv.isOpenEmbedding_subtypeVal x

theorem subtype_toΓOn (v : Set X) (a) :
    (subtype v M).Γ (toΓOn v M a) = toΓ v M (Sing.res v M a) :=
  pull_toΓ (.subtype v) a

theorem subtype_linear (v : Set X) (M R : Type) [AddCommGroup M] [CommRing R] [Module R M] :
    (subtype v M).Linear R :=
  fun _ => pull_linear (.subtype v) M R _

theorem toΓOn_linear (v : Set X) (M R : Type) [AddCommGroup M] [CommRing R] [Module R M] :
    (toΓOn v M).Linear R :=
  (Sheaf.res_linear v).comp (toΓ_linear X M R)

theorem pull_toΓOn (f : CMap X Y) {v : Set X} {w : Set Y} (h : Set.MapsTo f v w)
    (a) :
    (pull f M).ΓOn h (toΓOn w M a) = toΓOn v M (Sing.pull f.continuous M a) :=
  DFunLike.ext _ _ fun (y : v) => pull_germ f y a

theorem coeff_toΓOn (v : Set X) (u : M →+ N) (a) :
    (coeff X u).on v (toΓOn v M a) = toΓOn v N (Sing.coeff X u a) :=
  DFunLike.ext _ _ fun (x : v) => coeff_germ u x.val a

theorem cupWith_toΓOn (v : Set X) (p : M →+ N →+ L) (a b) :
    (cupWith X p).on v (toΓOn v M a) (toΓOn v N b) =
      toΓOn v L (Sing.cupWith X p a b) :=
  DFunLike.ext _ _ fun (x : v) => cupWith_germ p x.val a b

variable [MetrizableSpace X]

variable (X M) in
theorem toΓ_bijective : Function.Bijective (toΓ X M) :=
  Shape.toΓ_bijective (space X) M

theorem toΓOn_surjective (v : Set X) (M : Type) [AddCommGroup M] :
    Function.Surjective (toΓOn v M) :=
  Shape.toΓOn_surjective (space X) M v

theorem res_surjective (v : Set X) (M : Type) [AddCommGroup M] :
    Function.Surjective ((CoSheaf X M).res v) :=
  Shape.sheaf_res_surjective (space X) M v

/-- Map from ambient sections to subspace cochains. -/
def toSub (v : Set X) (M : Type) [AddCommGroup M] :
    ((CoSheaf X M).ΓOn v).Hom (Co v M) :=
  ((toΓ v M).inverse₀ (toΓ_bijective v M)).comp (subtype v M).Γ

theorem toΓ_toSub (v : Set X) (a) :
    toΓ v M (toSub v M a) = (subtype v M).Γ a := by simp [toSub]

theorem toSub_toΓOn (v : Set X) (a) :
    toSub v M (toΓOn v M a) = Sing.res v M a := by
  apply toΓ_injective v M
  rw [toΓ_toSub,subtype_toΓOn]

theorem toSub_surjective (v : Set X) (M : Type) [AddCommGroup M] :
    Function.Surjective (toSub v M) := by
  intro a
  obtain ⟨b,rfl⟩ := Sing.res_surjective v M a
  exact ⟨_,toSub_toΓOn v b⟩

theorem toSub_bijective {v : Set X} (hv : IsOpen v) (M : Type) [AddCommGroup M] :
    Function.Bijective (toSub v M) :=
  ((toΓ v M).bijective_inverse (toΓ_bijective v M)).comp (subtype_bijective hv M).Γ

theorem toSub_linear (v : Set X) (M R : Type) [AddCommGroup M] [CommRing R] [Module R M] :
    (toSub v M).Linear R :=
  ((toΓ_linear v M R).inverse (toΓ_bijective v M)).compose (subtype_linear v M R).Γ

theorem toSub_pull [MetrizableSpace Y]
    (f : CMap X Y) {v : Set X} {w : Set Y} (h : Set.MapsTo f v w) (a) :
    toSub v M ((pull f M).ΓOn h a) =
      Sing.pull (f.restrict h).continuous M (toSub w M a) := by
  obtain ⟨b,rfl⟩ := toΓOn_surjective w M a
  rw [pull_toΓOn,toSub_toΓOn,toSub_toΓOn,Sing.pull_pull,Sing.pull_pull]

theorem toSub_coeff (v : Set X) (u : M →+ N) (a) :
    toSub v N ((coeff X u).on v a) = Sing.coeff v u (toSub v M a) := by
  obtain ⟨_,rfl⟩ := toΓOn_surjective v M a
  rw [coeff_toΓOn,toSub_toΓOn,toSub_toΓOn,Sing.pull_coeff]

theorem toSub_cupWith (v : Set X) (p : M →+ N →+ L) (a b) :
    toSub v L ((cupWith X p).on v a b) = Sing.cupWith v p (toSub v M a) (toSub v N b) := by
  obtain ⟨_,rfl⟩ := toΓOn_surjective v M a
  obtain ⟨_,rfl⟩ := toΓOn_surjective v N b
  rw [cupWith_toΓOn,toSub_toΓOn,toSub_toΓOn,toSub_toΓOn,Sing.pull_cupWith]

end CoSheaf

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing
