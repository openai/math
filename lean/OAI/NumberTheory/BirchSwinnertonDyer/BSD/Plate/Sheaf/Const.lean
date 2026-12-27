module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Map.Here
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Pull
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Ops
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# The constant sheaf

`const X M b` on a bounded-below DG, and `constant X M` for an abelian group M
in degree zero.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Filter Topology
namespace Sheaf

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {R S : Type} [CommRing R] [CommRing S] {i j : ℤ}
  {A : Sheaf X} {x : X}
  {B : Sheaf Y} {C : Sheaf Z} {D : Sheaf X}
  {f : CMap Y X} {g : CMap Z Y}

variable (X) in
/-- The constant sheaf on a bounded-below DG. -/
@[instance_reducible] def const (M : DG) (b : M.BddBelow) : Sheaf X where
  stalk _ := M
  Good x s := ∀ᶠ z in 𝓝 x, s z = s x
  good_congr h e := (h.and e).mono fun _ k => k.2.symm.trans (k.1.trans e.self_of_nhds)
  good_eventually h := h.eventually_nhds.mono fun _ k => k.mono fun _ a => a.trans k.self_of_nhds.symm
  good_zero _ := .of_forall fun _ => rfl
  good_add h k := (h.and k).mono fun _ p => congrArg₂ (· + ·) p.1 p.2
  good_neg h := h.mono fun _ => congrArg Neg.neg
  good_part h _ := h.mono fun _ => congrArg _
  good_d h := h.mono fun _ => congrArg _
  separated h e := h.mono fun _ p => p.trans e
  realize a := ⟨fun _ => a,.of_forall fun _ => rfl,rfl⟩
  bdd := b.imp fun _ h _ => h

section
variable {M N P : DG} {b : M.BddBelow}

instance [Module R M] : Module R ((const X M b).stalk x) := (inferInstance : Module R M)

instance [m : Module R M] [M.Linear R] {n : ∀ x, Module R ((const X M b).stalk x)}
    [e : Same (fun _ : X => m) n] :
    @Linear _ _ (const X M b) R _ n := by
  obtain rfl := e.eq
  exact ⟨fun _ => (inferInstance : M.Linear R),fun h r => h.mono fun _ => congrArg (r • ·)⟩

theorem const_good (s : X → M) :
    (const X M b).Good x s ↔ ∀ᶠ z in 𝓝 x, s z = s x := Iff.rfl

theorem Sections.isLocallyConstant (s : (const X M b).Γ) :
    IsLocallyConstant (Y := M) (fun x => (s x : M)) :=
  (IsLocallyConstant.iff_eventually_eq _).mpr s.good

@[simp] theorem const_move {x' : X} (e : x = x') (a) :
    (const X M b).move e a = a := by subst x'; rfl

variable (X M b) in
/-- The constant section. -/
def constSection : M.Hom (const X M b).Γ :=
  Γ.lift (fun _ => M.id) (fun _ _ => .of_forall fun _ => rfl)

@[simp] theorem constSection_apply (a z) : constSection X M b a z = a := rfl

theorem constSection_linear [Module R M] [M.Linear R] : (constSection X M b).Linear R :=
  fun _ _ => rfl

theorem constSection_injective [Nonempty X] : Function.Injective (constSection X M b) :=
  fun _ _ e => DFunLike.congr_fun e (Classical.ofNonempty)

theorem constSection_surjective [PreconnectedSpace X] : Function.Surjective (constSection X M b) := by
  intro s
  cases isEmpty_or_nonempty X with
  | inl h => exact ⟨0,Subsingleton.elim ..⟩
  | inr h =>
    obtain ⟨z⟩ := h
    exact ⟨s z, Γ.ext (s.isLocallyConstant.apply_eq_of_preconnectedSpace z)⟩

theorem constSection_bijective [ConnectedSpace X] : Function.Bijective (constSection X M b) :=
  ⟨constSection_injective,constSection_surjective⟩

variable (b)

/-- Adjunction out of the constant sheaf. -/
def ofConst (f : CMap Y X) (v : M.Hom B.Γ i) : (const X M b).Map f B i where
  at_ y := (B.eval y).composeLeft v
  good' {y s} hs := ((v (s (f y))).good y).congr (((f.tendsto y).eventually hs).mono
    fun z h => congrArg (fun a : M => v a z) h.symm)

theorem ofConst_stalk (v : M.Hom B.Γ i) (y) :
    ofConst b f v y = (B.eval y).composeLeft v := rfl

@[simp] theorem ofConst_apply (v : M.Hom B.Γ i) (y a) : (ofConst b f v).getHere y a = v a y := rfl

theorem ofConst_semilinear [Module R M] [∀ y, Module S (B.stalk y)] [B.Linear S]
    {σ : R →+* S} {v : M.Hom B.Γ i} (h : v.Semilinear σ) :
    (ofConst b f v).Semilinear σ :=
  fun y r a => DFunLike.congr_fun (h r a) y

@[simp] theorem ofConst_Γ_constSection (v : M.Hom B.Γ i) (a) :
    (ofConst b f v).Γ (constSection X M b a) = v a := rfl

theorem ofConst_adjunction (u : (const X M b).Map f B i) :
    ofConst b f (u.Γ.composeRight (constSection X M b)) = u := rfl

variable (c : N.BddBelow) (d : P.BddBelow)

def constMap (f : CMap Y X) (v : M.Hom N i) :
    (const X M b).Map f (const Y N c) i :=
  ofConst b f ((constSection Y N c).composeLeft v)

theorem constMap_stalk (v : M.Hom N i) (y) : constMap b c f v y = v := rfl

@[simp] theorem constMap_apply (v : M.Hom N i) (y a) :
    (constMap b c f v).getHere y a = v a := rfl

@[simp] theorem constMap_Γ_constSection (v : M.Hom N i) (a) :
    (constMap b c f v).Γ (constSection X M b a) = constSection Y N c (v a) := rfl

theorem constMap_semilinear [Module R M] [Module S N] {σ : R →+* S} {v : M.Hom N i}
    (h : v.Semilinear σ) : (constMap b c f v).Semilinear σ := fun _ => h

variable (X) in
def constPair (p : M.Pair N P) : (const X M b).Pair (const X N c) (const X P d) where
  at_ _ := p
  good' hs ht := (((const_good _).mp hs).and ht).mono fun _ h => congrArg₂ (fun a b => p a b) h.1 h.2

theorem constPair_stalk (p : M.Pair N P) (z) : constPair X b c d p z = p := rfl

@[simp] theorem constPair_apply (p : M.Pair N P) (z a e) :
    constPair X b c d p z a e = p a e := rfl

theorem constPair_bilinear [Module R M] [Module R N] [Module R P] {p : M.Pair N P}
    (h : p.Bilinear R) : (constPair X b c d p).Bilinear R := fun _ => h

theorem pull_const_good {y} (s : Y → M) :
    ((const X M b).pull f).Good y s ↔ (const Y M b).Good y s :=
  ((constMap b b f M.id).adjoint.good_iff (fun _ => Function.injective_id)).symm

variable {U : Set X}
variable {b}

/-- Section over a subset, with its subspace topology. -/
theorem Sections.isLocallyConstantOn (s : (const X M b).ΓOn U) :
    IsLocallyConstant (Y := M) (fun z => s z) :=
  (IsLocallyConstant.iff_eventually_eq _).mpr fun z => (pull_const_good b _).mp (s.good z)

variable (M b) in
def constOn (U : Set X) : M.Hom ((const X M b).ΓOn U) :=
  ((const X M b).res U).comp (constSection X M b)

@[simp] theorem constOn_apply (a z) : constOn M b U a z = a := rfl

theorem constOn_linear [Module R M] [M.Linear R] : (constOn M b U).Linear R :=
  fun _ _ => rfl

theorem constOn_bijective (h : IsConnected U) : Function.Bijective (constOn M b U) := by
  let := isConnected_iff_connectedSpace.mp h
  obtain ⟨z⟩ := (inferInstance : Nonempty U)
  exact ⟨fun _ _ e => DFunLike.congr_fun e z,fun s =>
    ⟨s z,Γ.ext (s.isLocallyConstantOn.apply_eq_of_preconnectedSpace z)⟩⟩

end

variable {M N : Type} [AddCommGroup M] [AddCommGroup N]

variable (X M) in
/-- An abelian group as constant sheaf in degree zero. -/
abbrev constant : Sheaf X :=
  const X (DG.single M) ⟨0,(DG.single_single _ _).ge⟩

theorem constant_single : (constant X M).Single 0 :=
  fun _ => DG.single_single M 0

@[simp] theorem constant_deg (a) : ((constant X M).stalk x).Deg 0 a := constant_single x a

@[simp] theorem constant_d (a) : ((constant X M).stalk x).d a = 0 := rfl

variable (X M) in
abbrev constantSection : (DG.single M).Hom (constant X M).Γ := constSection X _ _

variable (M) in
abbrev constantOn (U : Set X) : (DG.single M).Hom ((constant X M).ΓOn U) := constOn _ _ U

def constantMap (f : CMap Y X) (v : M →+ N) :
    (constant X M).Map f (constant Y N) :=
  constMap _ _ f (DG.singleMap 0 v)

theorem constantMap_stalk (v : M →+ N) (y) :
    constantMap f v y = DG.singleMap 0 v := rfl

@[simp] theorem constantMap_apply (v : M →+ N) (y a) :
    (constantMap f v).getHere y a = v a := rfl

variable (M) in
def constantMove (f : CMap Y X) :
    (constant X M).Map f (constant Y M) :=
  constMap _ _ f (DG.id _)

theorem constantMove_stalk (y) :
    constantMove M f y = (DG.single M).id := rfl

@[simp] theorem constantMove_apply (y a) : (constantMove M f).getHere y a = a := rfl

theorem constantMove_linear [Module R M] : (constantMove M f).Linear R := fun _ _ _ => rfl

def ofLocallyConstant (s : X → M) (h : IsLocallyConstant s) : (constant X M).Γ :=
  Γ.mk s h.eventually_eq (DG.joint_of_deg 0 fun _ => constant_deg _)

def ofLocallyConstantOn {U : Set X} (s : U → M) (h : IsLocallyConstant s) :
    (constant X M).ΓOn U :=
  Γ.mk s (fun z => (pull_const_good _ _).mpr (h.eventually_eq z))
    (DG.joint_of_deg 0 fun _ => DG.single_deg _)

@[simp] theorem ofLocallyConstant_apply (s : X → M) (h z) :
    ofLocallyConstant s h z = s z := rfl

@[simp] theorem ofLocallyConstantOn_apply {U : Set X} (s : U → M) (h z) :
    ofLocallyConstantOn s h z = s z := rfl

section
variable (A R) [∀ x, Module R (A.stalk x)] [A.Linear R]

def smulPair : (constant X R).Pair A A where
  at_ x := (A.stalk x).smulPair R
  good' {x s t} hs ht :=
    (ht.smul (s x : R)).congr (((const_good _).mp hs).mono fun z h =>
      congrArg (fun r : R => r • t z) h.symm)

@[simp] theorem smulPair_apply (z r a) : A.smulPair R z r a = (r:R) • a := rfl

theorem smulPair_bilinear : (A.smulPair R).Bilinear R :=
  fun z => (A.stalk z).smulPair_bilinear R

@[simp] theorem smulPair_Γ (r s) :
    (A.smulPair R).Γ (constantSection X R r) s = (r:R) • s := rfl

def point (s) (ds : A.Γ.Deg i s) (cs : A.Γ.Cycle s) :
    (constant X R).Hom A i :=
  ofConst _ (.id X) (A.Γ.point R s ds cs)

@[simp] theorem point_apply (s) (ds : A.Γ.Deg i s) (cs z r) :
    (A.point R s ds cs).here z r = (r:R) • s z := by
  exact DFunLike.congr_fun (A.Γ.point_apply R s ds cs r) z

theorem point_linear (s) (ds : A.Γ.Deg i s) (cs) : (A.point R s ds cs).Linear R :=
  ofConst_semilinear _ (A.Γ.point_linear R s ds cs)

end

variable (X R) in
def mulPair : (constant X R).Pair (constant X R) (constant X R) :=
  (constant X R).smulPair R

@[simp] theorem mulPair_apply (z a b) : mulPair X R z a b = (a:R) * (b:R) := rfl

theorem mulPair_bilinear : (mulPair X R).Bilinear R :=
  (constant X R).smulPair_bilinear R

variable (X R) in
/-- The constant unit section. -/
def unit : (constant X R).Γ := constantSection X R (1:R)

@[simp] theorem unit_apply (z) : unit X R z = (1:R) := rfl

@[simp] theorem unit_deg : (constant X R).Γ.Deg 0 (unit X R) :=
  constant_single.Γ _

@[simp] theorem unit_cycle : (constant X R).Γ.Cycle (unit X R) := rfl

@[simp] theorem constantMove_Γ_unit : (constantMove R f).Γ (unit X R) = unit Y R := rfl

@[simp] theorem point_Γ_unit [∀ x, Module R (A.stalk x)] [A.Linear R] (s) (ds : A.Γ.Deg i s) (cs) :
    (A.point R s ds cs).Γ (unit X R) = s := by
  ext
  rw [Map.Γ_apply,point_apply,unit_apply]
  exact one_smul _ _

theorem constant_ext [∀ y, Module R (B.stalk y)]
    {u v : (constant X R).Map f B i} (hu : u.Linear R) (hv : v.Linear R)
    (e : u.Γ (unit X R) = v.Γ (unit X R)) : u = v := by
  ext y r
  rw [show r = (r:R) • unit X R (f y) from (mul_one (r:R)).symm,hu.map_smul,hv.map_smul]
  exact congrArg ((r:R) • ·) (DFunLike.congr_fun e y)

end Sheaf
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
