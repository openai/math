module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Index
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Tight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TowerLimit
public import Mathlib.Algebra.Category.ModuleCat.Basic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Tuning

open Common Patch Function
open Nat (Primes)

variable (R : Type) [CommRing R] [TopologicalSpace R]

structure Box where
  carrier : Type
  [add : AddCommGroup carrier]
  [mod : Module R carrier]
  [fg : Module.Finite R carrier]
  [top : TopologicalSpace carrier]
  [isModuleTopology : IsModuleTopology R carrier]

instance : CoeSort (Box R) Type := ⟨Box.carrier⟩
attribute [instance] Box.add Box.mod Box.fg Box.top Box.isModuleTopology

abbrev box (A : Type) [AddCommGroup A] [Module R A] [Module.Finite R A]
    [TopologicalSpace A] [IsModuleTopology R A] : Box R := ⟨A⟩

variable [Tight R]

abbrev Box.auto (A : Type) [AddCommGroup A] [Module R A] [Module.Finite R A] : Box R :=
  letI := moduleTopology R A
  box R A

open IsLocalRing

abbrev resBox := Box.auto R (ResidueField R)

theorem finite_resBox : Finite (resBox R) := by
  have := Tight.finite_level R 1
  rw [pow_one] at this
  exact this

/-- Linear functor on coefficients. -/
structure Form where
  obj : Box R → ModuleCat R
  map {A B : Box R} : (A →ₗ[R] B) →ₗ[R] (obj A →ₗ[R] obj B)
  map_id (A) (x : obj A) : map LinearMap.id x = x
  map_comp {A B C : Box R} (f : A →ₗ[R] B) (g : B →ₗ[R] C) (x : obj A) :
    map (g.comp f) x = map g (map f x)

variable {R}
instance : CoeFun (Form R) (fun _ => Box R → ModuleCat R) := ⟨Form.obj⟩

structure Tie (F G : Form R) where
  app (A : Box R) : F A →ₗ[R] G A
  sq {A B : Box R} (f : A →ₗ[R] B) (x : F A) :
    app B (F.map f x) = G.map f (app A x)

variable {F G H : Form R}
instance : CoeFun (Tie F G) (fun _ => ∀ A, F A →ₗ[R] G A) := ⟨Tie.app⟩

def Tie.comp (t : Tie G H) (s : Tie F G) : Tie F H where
  app A := (t A).comp (s A)
  sq f x := by rw [LinearMap.comp_apply, s.sq,t.sq]; rfl

def Tie.symm (t : Tie F G) (h : ∀ A, Bijective (t A)) : Tie G F where
  app A := (LinearEquiv.ofBijective _ (h A)).symm.toLinearMap
  sq {A B} f x := by
    let e (A) := LinearEquiv.ofBijective _ (h A)
    apply (h B).injective
    rw [t.sq]
    exact ((e B).apply_symm_apply _).trans
      (congrArg _ ((e A).apply_symm_apply _).symm)

variable {A B C : Box R}

omit [Tight R] in
theorem Tie.apply_symm_apply (t : Tie F G) (h : ∀ A, Bijective (t A)) (x : G A) :
    t A (t.symm h A x) = x :=
  (LinearEquiv.ofBijective _ (h A)).apply_symm_apply _

abbrev Box.level (A : Box R) (n : ℕ) := box R (A ⧸ Tight.layer R A n)

abbrev Box.π (A : Box R) (n) : A →ₗ[R] A.level n := Submodule.mkQ _

abbrev Box.transition (A : Box R) (n) : A.level (n+1) →ₗ[R] A.level n :=
  Submodule.factor (Tight.layer_antitone R A (Nat.le_succ n))

theorem Box.limit (A : Box R) :
    IsTowerLimit (fun n => A.transition n) (fun n => A.π n) :=
  have := Tight.compact_module R A
  have := fun n => Tight.t2_module R (A.level n)
  .of_compact (fun _ _ => rfl)
    (fun h => (Tight.layer_embedding R A).injective (funext h))
    (fun _ => Submodule.mkQ_surjective _)
    (fun _ => Submodule.continuous_mkQ _)

variable {M N P : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

structure Short (f : M →ₗ[R] N) (g : N →ₗ[R] P) : Prop where
  inj : Injective f
  ex : Exact f g
  surj : Surjective g

structure Clear (F : Form R) : Prop where
  short {A B C : Box R} {f : A →ₗ[R] B} {g : B →ₗ[R] C} :
    Short f g → Short (F.map f) (F.map g)
  limit (A : Box R) : IsTowerLimit (fun n => F.map (A.transition n)) (fun n => F.map (A.π n))

theorem Clear.onto (h : Clear F) (f : A →ₗ[R] B) (hf : Surjective f) :
    Surjective (F.map f) := by
  let g : Box.auto R (LinearMap.ker f) →ₗ[R] A := (LinearMap.ker f).subtype
  have e : Short g f := ⟨Subtype.val_injective,
    fun x => ⟨fun h => ⟨⟨x,h⟩,rfl⟩, by rintro ⟨y,rfl⟩; exact y.2⟩,hf⟩
  exact (h.short e).surj

omit [Tight R] in
theorem Form.kill (F : Form R) {r : R} (h : ∀ a : A, r • a = 0) (x : F A) :
    r • x = 0 := by
  have e : r • (LinearMap.id : A →ₗ[R] A) = 0 := LinearMap.ext h
  rw [← F.map_id A x, ← LinearMap.smul_apply, ← map_smul, e, map_zero,
    LinearMap.zero_apply]

omit [Tight R] in
theorem Form.subsingleton (F : Form R) [Subsingleton A] : Subsingleton (F A) :=
  subsingleton_of_forall_eq 0 fun x =>
    (one_smul R x).symm.trans (F.kill (fun _ => Subsingleton.elim ..) _)

private theorem peel [Finite B] [Nontrivial B] :
    ∃ (A : Box R) (f : A →ₗ[R] B) (g : B →ₗ[R] resBox R),
      Short f g ∧ Finite A ∧ Nat.card A < Nat.card B := by
  obtain ⟨s,hs⟩ : ∃ s : Submodule R B, IsCoatom s := IsCoatomic.exists_coatom _
  obtain ⟨m,hm,⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp
    (isSimpleModule_iff_isCoatom.mpr hs)
  obtain rfl := eq_maximalIdeal hm
  let e : (B ⧸ s) ≃ₗ[R] resBox R := e
  refine ⟨Box.auto R s, s.subtype, e.toLinearMap.comp s.mkQ, ⟨Subtype.val_injective,
    fun x => ?_,e.surjective.comp s.mkQ_surjective⟩, inferInstance, ?_⟩
  · rw [LinearMap.comp_apply,LinearEquiv.coe_coe, EmbeddingLike.map_eq_zero_iff,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨fun h => ⟨⟨x,h⟩,rfl⟩, by rintro ⟨y,rfl⟩; exact y.2⟩
  · change Nat.card (s : Set B) < _
    rw [Nat.card_coe_set_eq (s : Set B), ← Set.ncard_univ]
    exact Set.ncard_lt_ncard hs.lt_top

namespace Tie

variable (t : Tie F G) (h : Clear F) (k : Clear G)
include h k

private theorem step {f : A →ₗ[R] B} {g : B →ₗ[R] C} (e : Short f g)
    (a : Bijective (t A)) (c : Bijective (t C)) : Bijective (t B) := by
  have p := h.short e
  have q := k.short e
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y,rfl⟩ := (p.ex x).mp (c.injective (by rw [t.sq,hx,map_zero,map_zero]))
    rw [t.sq] at hx
    have : y = 0 := a.injective (q.inj (by rw [hx,map_zero,map_zero]))
    rw [this,map_zero]
  · intro y
    obtain ⟨z,hz⟩ := c.surjective (G.map g y)
    obtain ⟨x,rfl⟩ := p.surj z
    obtain ⟨w,hw⟩ := (q.ex (y - t B x)).mp (by rw [map_sub, ← t.sq,hz,sub_self])
    obtain ⟨v,rfl⟩ := a.surjective w
    exact ⟨F.map f v + x, by rw [map_add,t.sq,hw,sub_add_cancel]⟩

variable (start : Bijective (t (resBox R)))
include start

private theorem iso_finite (B : Box R) [Finite B] : Bijective (t B) := by
  induction n : Nat.card B using Nat.strong_induction_on generalizing B with | h n ih =>
  cases subsingleton_or_nontrivial B
  · have := F.subsingleton (A:=B)
    have := G.subsingleton (A:=B)
    exact ⟨fun _ _ _ => Subsingleton.elim .., fun _ => ⟨0,Subsingleton.elim ..⟩⟩
  obtain ⟨A,f,g,e,hA,lt⟩ := peel (B:=B)
  exact step t h k e (ih _ (n ▸ lt) A rfl) start

/-- Residual basis principle. -/
theorem iso (A : Box R) : Bijective (t A) := by
  have : ∀ n, Finite (A.level n) := Tight.finite_layer R A
  have l := fun n => t.iso_finite h k start (A.level n)
  constructor
  · exact fun _ _ e => (h.limit A).ext fun n =>
      (l n).injective (by rw [t.sq,t.sq,e])
  · intro y
    choose x hx using fun n => (l n).surjective (G.map (A.π n) y)
    obtain ⟨a,ha⟩ := (h.limit A).exists_lift x fun n =>
      (l n).injective (by rw [t.sq,hx,hx,(k.limit A).comm])
    exact ⟨a,(k.limit A).ext fun n => by rw [← t.sq,ha,hx]⟩

end Tie

variable (R) in
abbrev Rows (J : Type) : Form R where
  obj A := ModuleCat.of R (J → A)
  map := {
    toFun f := LinearMap.piMap fun _ => f
    map_add' _ _ := LinearMap.ext fun _ => rfl
    map_smul' _ _ := LinearMap.ext fun _ => rfl }
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

theorem clearRows {J : Type} : Clear (Rows R J) where
  short e := ⟨Injective.piMap fun _ => e.inj, exact_piMap _ _ (fun _ => e.ex),
    Surjective.piMap fun _ => e.surj⟩
  limit A := @IsTowerLimit.pi J (fun _ n => A.level n) (fun _ => A)
    (fun _ n => A.transition n) (fun _ n => A.π n) <| fun _ => A.limit

abbrev Form.pair (F G : Form R) : Form R where
  obj A := ModuleCat.of R (F A × G A)
  map := {
    toFun f := (F.map f).prodMap (G.map f)
    map_add' _ _ := by rw [map_add,map_add]; exact LinearMap.ext fun _ => rfl
    map_smul' _ _ := by rw [map_smul,map_smul]; exact LinearMap.ext fun _ => rfl }
  map_id _ _ := Prod.ext (F.map_id ..) (G.map_id ..)
  map_comp _ _ _ := Prod.ext (F.map_comp ..) (G.map_comp ..)

theorem Clear.pair (h : Clear F) (k : Clear G) : Clear (F.pair G) where
  short e := by
    have p := h.short e
    have q := k.short e
    refine ⟨p.inj.prodMap q.inj, fun x => ?_,p.surj.prodMap q.surj⟩
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := (p.ex x.1).mp (congrArg Prod.fst hx)
      obtain ⟨z, hz⟩ := (q.ex x.2).mp (congrArg Prod.snd hx)
      exact ⟨(y,z), Prod.ext hy hz⟩
    · rintro ⟨y,rfl⟩
      exact Prod.ext (p.ex.apply_apply_eq_zero y.1) (q.ex.apply_apply_eq_zero y.2)
  limit A := (h.limit A).prod (k.limit A)

namespace Tie

def pair (s : Tie H F) (t : Tie H G) : Tie H (F.pair G) where
  app A := (s A).prod (t A)
  sq _ _ := Prod.ext (s.sq ..) (t.sq ..)

def fst (F G : Form R) : Tie (F.pair G) F where
  app _ := LinearMap.fst ..
  sq _ _ := rfl

def snd (F G : Form R) : Tie (F.pair G) G where
  app _ := LinearMap.snd ..
  sq _ _ := rfl

def inr (F G : Form R) : Tie G (F.pair G) where
  app _ := LinearMap.inr ..
  sq _ _ := Prod.ext (map_zero (F.map _)).symm rfl

def diff (s : Tie F H) (t : Tie G H) : Tie (F.pair G) H where
  app A := (s A).comp (LinearMap.fst ..) - (t A).comp (LinearMap.snd ..)
  sq {A B} f x := by
    change s B (F.map f x.1) - t B (G.map f x.2) = H.map f (s A x.1 - t A x.2)
    rw [map_sub,s.sq,t.sq]

end Tie

open LinearMap (toSpanSingleton)

private def scalar {A : Box R} : A →ₗ[R] (box R R →ₗ[R] A) where
  toFun := toSpanSingleton R A
  map_add' _ _ := LinearMap.ext fun _ => smul_add ..
  map_smul' r a := LinearMap.ext fun s => smul_comm s r a

variable {J : Type} [Fintype J]

/-- Lift a residual family of vectors. -/
theorem Clear.lift (h : Clear F) [DecidableEq J] (y : J → F (resBox R)) :
    ∃ b : Tie (Rows R J) F, ∀ j, b (resBox R) (Pi.single j 1) = y j := by
  let g : box R R →ₗ[R] resBox R := scalar 1
  have hg : Surjective g := by
    intro x
    obtain ⟨a,rfl⟩ := residue_surjective x
    exact ⟨a,show a • (1 : ResidueField R) = _ by rw [Algebra.smul_def,mul_one]; rfl⟩
  choose z hz using fun j => h.onto g hg (y j)
  let b (A : Box R) : (J → A) →ₗ[R] F A := {
    toFun x := ∑ j, F.map (scalar (x j)) (z j)
    map_add' _ _ := by simp [Finset.sum_add_distrib]
    map_smul' _ _ := by simp [Finset.smul_sum] }
  refine ⟨⟨b,?_⟩, ?_⟩
  · intro A B f x
    change ∑ j, F.map (scalar (f (x j))) (z j) = F.map f (∑ j, F.map (scalar (x j)) (z j))
    have e (a : A) : scalar (f a) = f.comp (scalar a) :=
      LinearMap.ext fun _ => (map_smul ..).symm
    simp_rw [map_sum,e,F.map_comp]
  · intro j
    change ∑ i, F.map (scalar ((Pi.single j 1 : J → resBox R) i)) (z i) = _
    rw [Fintype.sum_eq_single j, Pi.single_eq_same]
    · exact hz j
    · intro i hi
      rw [Pi.single_eq_of_ne hi,map_zero,map_zero,LinearMap.zero_apply]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Tuning
