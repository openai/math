module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.FieldRead.Spl.SplitDual
public import Mathlib.Algebra.DualNumber

/-!
Field coordinate change theorem. Following the manuscript's dual number idea
but simplifying further. Given any equivalence F of algebra categories,
pull the scalar action on the split square-zero extension F(A[ε]) back
to get an action of F(A) on A[ε]. Reading this at ε gives a natural unital
ring map F(A) → A. This must be iso by symmetry and the fact (characteristic
zero) that a natural endomorphism fixes the integers so is trivial.
The latter also yields rigidity for retaggings.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ambient

open CategoryTheory
open Sites

open Function Limits

namespace FieldRead

variable {k l : Type} [Field k] [Field l]

open DualNumber TrivSqZeroExt

variable {A B : CommAlgCat.{0} k}

abbrev dual (A : CommAlgCat.{0} k) : Spl A where
  T := CommAlgCat.of k (DualNumber A)
  i := CommAlgCat.ofHom (inlAlgHom _ _ _)
  r := CommAlgCat.ofHom (fstHom _ _ _)
  w := rfl

lemma nil : (dual A).Nil := by
  change ∀ x y : DualNumber A, fst x = 0 → fst y = 0 → x * y = 0
  intro x y hx hy
  ext <;> simp [hx,hy]

set_option backward.isDefEq.respectTransparency.types false in
def dMap (f : A ⟶ B) : (dual A).T ⟶ (dual B).T :=
  CommAlgCat.ofHom
    { toFun := fun x => ⟨f (fst x),f (snd x)⟩
      map_one' := by ext <;> simp
      map_zero' := by ext <;> simp
      map_add' := by intros; ext <;> simp
      map_mul' := by intros; ext <;> simp
      commutes' := by intro; ext <;> simp [algebraMap_eq_inl'] }

lemma d_eps (f : A ⟶ B) : dMap f ε = ε := by
  change (⟨f 0,f 1⟩ : DualNumber B) = _
  simp; rfl

lemma i_d (f : A ⟶ B) : (dual A).i ≫ dMap f = f ≫ (dual B).i := by
  apply ConcreteCategory.ext
  apply AlgHom.ext
  intro x
  change (⟨f x,f 0⟩ : DualNumber B) = _
  rw [map_zero]
  rfl

variable (F : CommAlgCat.{0} k ⥤ CommAlgCat.{0} l) [F.IsEquivalence]

def read (x : F.obj A) : A := snd ((dual A).lower nil F x ε)

lemma read_nat (f : A ⟶ B) (x : F.obj A) :
    read F (F.map f x) = f (read F x) := by
  have h := congrArg (· ε) ((dual A).lower_nat nil F (dual B) nil f _ (i_d _) rfl x)
  rw [CommAlgCat.comp_apply, CommAlgCat.comp_apply,d_eps] at h
  exact congrArg snd h.symm

lemma read_add (x y : F.obj A) : read F (x+y) = read F x + read F y := by
  unfold read
  rw [Spl.lower_add,snd_sub,snd_add]
  exact sub_zero _

lemma eps_image (x : F.obj A) :
    (dual A).lower nil F x ε = (dual A).i (read F x) * ε := by
  change _ = (inl (read F x) : DualNumber A) * ε
  apply TrivSqZeroExt.ext
  · rw [fst_mul,fst_eps,mul_zero]
    exact congrArg (· ε) ((dual A).lower_r nil F x)
  · rw [DualNumber.snd_mul]; simp [read]

lemma read_mul (x y : F.obj A) : read F (x*y) = read F x * read F y := by
  unfold read
  rw [Spl.lower_mul, CommAlgCat.comp_apply, eps_image,map_mul]
  have e := congrArg (· (read F x)) ((dual A).i_lower nil F y)
  rw [CommAlgCat.comp_apply] at e
  rw [e,DualNumber.snd_mul]
  change _ + (0 : A) * _ = _
  rw [zero_mul, add_zero]
  rw [DualNumber.snd_mul,snd_eps,fst_eps,mul_one,mul_zero,add_zero]

def readHom (A : CommAlgCat.{0} k) : F.obj A →+* A where
  toFun := read F
  map_add' := read_add F
  map_mul' := read_mul F
  map_one' := by unfold read; rw [Spl.lower_one]; rfl
  map_zero' := (read_add F 0 0).symm.trans (by simp) |> add_eq_left.mp

lemma back_exists : ∃ b : ∀ A : CommAlgCat.{0} k, F.obj A →+* A,
    ∀ {A B} (f : A ⟶ B) (x : F.obj A), b B (F.map f x) = f (b A x) :=
  ⟨readHom F, read_nat F⟩

/-- Natural unital ring maps backwards along an equivalence of algebra categories. -/
def backward := (back_exists F).choose

lemma natural (f : A ⟶ B) (x : F.obj A) :
    backward F B (F.map f x) = f (backward F A x) :=
  (back_exists F).choose_spec f x

variable [CharZero k]

open Polynomial in
lemma rigid (c : ∀ A : CommAlgCat.{0} k, A →+* A)
    (nat : ∀ {A B : CommAlgCat.{0} k} (f : A ⟶ B) (x : A), c B (f x) = f (c A x))
    (x : A) : c A x = x := by
  let p : k[X] := c (CommAlgCat.of k k[X]) X
  have eq (B : CommAlgCat.{0} k) (b : B) : aeval b p = c B b := by
    have h := nat (CommAlgCat.ofHom (aeval (R := k) b)) X
    change c B (aeval b X) = aeval b p at h
    rw [aeval_X] at h
    exact h.symm
  have h : p = X := by
    apply eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := k))).mono
    rintro _ ⟨n,rfl⟩
    simp only [Set.mem_ofPred,eval_X]
    exact (eq (CommAlgCat.of k k) ↑n).trans (map_natCast _ _)
  rw [← eq,h,aeval_X]

lemma backward_pair (G : CommAlgCat.{0} l ⥤ CommAlgCat.{0} k) [G.IsEquivalence]
    (e : 𝟭 _ ≅ F ⋙ G) (x : A) :
    backward F A (backward G (F.obj A) (e.hom.app A x)) = x := by
  refine rigid (fun A => (backward F A).comp
    ((backward G (F.obj A)).comp (e.hom.app A).hom.toRingHom)) ?_ x
  intro A B f x
  change backward F B (backward G (F.obj B) (e.hom.app B (f x))) =
    f (backward F A (backward G (F.obj A) (e.hom.app A x)))
  rw [← natural, ← natural]
  exact congrArg (fun g : A ⟶ G.obj (F.obj B) =>
    backward F B (backward G _ (g x))) (e.hom.naturality f)

lemma backward_surj (A) : Surjective (backward F A) :=
  fun x => ⟨_, backward_pair F F.asEquivalence.inverse F.asEquivalence.unitIso x⟩

variable [CharZero l]

lemma bijective (A) : Bijective (backward F A) := by
  let E := F.asEquivalence
  let g := fun x => backward E.inverse (F.obj A) (E.unitIso.hom.app A x)
  have hg : Surjective g := (backward_surj E.inverse _).comp
    (show Surjective (E.unitIso.hom.app A) from fun x => ⟨E.unitIso.inv.app A x,
      congrArg (· x) (E.unitIso.app A).inv_hom_id⟩)
  refine ⟨?_, backward_surj F A⟩
  have h : LeftInverse (backward F A) g := backward_pair F E.inverse E.unitIso
  intro x y
  obtain ⟨x,rfl⟩ := hg x
  obtain ⟨y,rfl⟩ := hg y
  rw [h,h]
  exact congrArg g

omit [CharZero k] [CharZero l] in
lemma base_bijective : Bijective (algebraMap l (F.obj (CommAlgCat.of k k))) := by
  let A := CommAlgCat.of k k
  let L := CommAlgCat.of l l
  let g : F.obj A ⟶ L := F.map (CommAlgCat.ofHom (Algebra.ofId _ _)) ≫ (F.objObjPreimageIso L).hom
  let u : L ⟶ F.obj A := CommAlgCat.ofHom (Algebra.ofId _ _)
  have h : g ≫ u = 𝟙 _ := by
    have : F.preimage (g ≫ u) = 𝟙 _ := by
      ext
    rw [← F.map_preimage (g ≫ u), this, F.map_id]
  exact bijective_iff_has_inverse.mpr
    ⟨fun x => g x, fun x => g.hom.commutes x, fun x => congrArg (· x) h⟩

def geo : l ≃+* k :=
  .ofBijective ((backward F (CommAlgCat.of k k)).comp (algebraMap l _))
    ((bijective F _).comp (base_bijective F))

lemma geo_map (x : l) :
    backward F A (algebraMap l (F.obj A) x) = algebraMap k A (geo F x) := by
  let f : CommAlgCat.of k k ⟶ A := CommAlgCat.ofHom (Algebra.ofId _ _)
  rw [← (F.map f).hom.commutes]
  exact natural F f _

open Opposite

def rebase (A) : F.obj A ≅ ((Retag.ofEquiv (geo F).symm).obj (op A)).unop :=
  letI : Algebra l A := (Retag.ofEquiv (geo F).symm).alg (op A)
  CommAlgCat.isoMk (AlgEquiv.ofBijective
    { backward F A with commutes' := fun x => geo_map F x } (bijective F A))

variable (G : Aff k ⥤ Aff l)

/-- Any equivalence of affine categories comes from a field relabeling. -/
lemma retag [G.IsEquivalence] : ∃ e : Retag k l, Nonempty (e.functor ≅ G) := by
  let F := G.unop
  have : F.IsEquivalence :=
    { full := ⟨fun f => ⟨(G.preimage f.op).unop, congrArg Quiver.Hom.unop (G.map_preimage _)⟩⟩
      faithful := ⟨fun h => Quiver.Hom.op_inj (G.map_injective (congrArg Quiver.Hom.op h))⟩
      essSurj := ⟨fun A => ⟨_, ⟨(G.objObjPreimageIso (op A)).unop.symm⟩⟩⟩ }
  refine ⟨Retag.ofEquiv (geo F).symm,
    ⟨NatIso.ofComponents (fun A => (rebase F A.unop).op) ?_⟩⟩
  intro A B f
  apply Quiver.Hom.unop_inj
  ext x
  exact (natural F f.unop x).symm

variable {e e' : Retag k l}

omit [CharZero l] in
lemma retag_rigid (η : e.functor ⟶ e'.functor) (A : CommAlgCat.{0} k) (x : A) :
    (η.app (op A)).unop x = x := by
  refine rigid (fun A => (η.app (op A)).unop.hom.toRingHom) ?_ x
  intro A B f x
  exact congrArg (· x) (congrArg Quiver.Hom.unop (η.naturality f.op).symm)

set_option backward.isDefEq.respectTransparency.types false in
omit [CharZero l] in
lemma retag_unique (η : e.functor ⟶ e'.functor) : e = e' := by
  let A := CommAlgCat.of k k
  apply Retag.ext
  ext x
  obtain ⟨y,h⟩ := e'.equiv.surjective (e.equiv x)
  have p : y = x := calc
    _ = (η.app (op A)).unop y := (retag_rigid η A y).symm
    _ = x := (by
      change (η.app (op A)).unop (algebraMap k A y) = algebraMap k A x
      rw [← e'.algebraMap_eq (op A),h,← e.algebraMap_eq (op A)]
      exact (η.app (op A)).unop.hom.commutes _)
  rw [← h,p]

end FieldRead
end OAI.NumberTheory.Langlands.FundamentalCurve.Ambient
