module
public import OAI.NumberTheory.BSD.RADCOM.EC.H.BC

/-!
# Sections over products with an affine factor

Let `X` be affine and `V` good acyclic on `Y`. On the product, the
external tensor with any line on `X` is acyclic and its sections are
the tensor product of the sections. This reduces via a dual family
for the line to the untwisted case, which is just base change for `V`.
-/


@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory Space Function

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
variable {X Y Z : Space A}
variable {m p q : Type} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
  [Fintype q] [DecidableEq q]
variable {ι κ : Type}


namespace Paired

variable {M U V U' V' : Type*}
  [AddCommGroup M] [Module A M]
  [AddCommGroup U] [Module A U] [AddCommGroup U'] [Module A U']
  [AddCommGroup V] [Module A V] [AddCommGroup V'] [Module A V']
variable {u : M → U → U'} {v : M → V → V'}

omit [Module A U'] [Module A V'] in
lemma of_right (hu : Paired A u) (f : V →ₗ[A] U) (g : V' →+ U')
    (hf : Bijective f) (hg : Bijective g)
    (comm : ∀ x y, g (v x y) = u x (f y)) :
    Paired A v := by
  let a := LinearEquiv.ofBijective f hf
  let b := AddEquiv.ofBijective g hg
  refine hu.right a.symm.toLinearMap b.symm.toAddMonoidHom
    (fun x y => b.injective ?_) a.symm.bijective b.symm.bijective
  exact (b.apply_symm_apply _).trans ((comm x _).trans (congrArg (u x) (a.apply_symm_apply _))).symm

lemma sum_retract [Fintype ι] (hu : Paired A u)
    (i : ι → V →ₗ[A] U) (j : ι → V' →ₗ[A] U')
    (p : ι → U →ₗ[A] V) (q : ι → U' →ₗ[A] V')
    (pi : ∀ y, ∑ k, p k (i k y) = y)
    (qj : ∀ y, ∑ k, q k (j k y) = y)
    (ci : ∀ x y k, j k (v x y) = u x (i k y))
    (cp : ∀ x (y : ι → U), ∑ k, q k (u x (y k)) = v x (∑ k, p k (y k))) :
    Paired A v :=
  (Paired.pi (fun _ : ι => hu)).retract
    (LinearMap.pi i) (LinearMap.pi j).toAddMonoidHom
    (∑ k, (p k).comp (LinearMap.proj k))
    (∑ k, (q k).comp (LinearMap.proj k)).toAddMonoidHom
    (fun y => by rw [LinearMap.sum_apply]; exact pi _)
    (fun y => by rw [LinearMap.toAddMonoidHom_coe, LinearMap.sum_apply]; exact qj _)
    (fun x y => funext (ci x y))
    (fun x y => by
      rw [LinearMap.toAddMonoidHom_coe, LinearMap.sum_apply, LinearMap.sum_apply]
      exact cp x y)

end Paired

namespace BoxAffine

def plain (f : Z ⟶ X) (g : Z ⟶ Y) (V : Bundle Y m) (s : V.sects)
    (r : (0 : Line X).sects) : (V.pull g).sects :=
  (⟨f.comap r.val, Line.mem_zero.mp (by
    simpa only [Line.pull_zero] using Line.comap_mem _ f r.property)⟩ : Z.Reg) • V.Γpull g s

def pair (f : Z ⟶ X) (g : Z ⟶ Y) (V : Bundle Y m) (L : Line X)
    (s : V.sects) (r : L.sects) : ((V.pull g).twist (L.pull f)).sects :=
  ⟨_, Bundle.smul_mem (Line.comap_mem _ f r.property) (V.Γpull g s).property⟩

variable {V : Bundle Y m}

private lemma untwist {U T : Type*} [AddCommGroup U] [Module A U]
    [AddCommGroup T] [Module B T] [Algebra A B]
    (l : B →ₗ[B] T) (hl : Bijective l) (f : U →ₛₗ[algebraMap A B] T) (hf : Bijective f) :
    ∃ v : U →ₗ[A] B, Bijective v ∧ ∀ x, f x = l (v x) := by
  let e := LinearEquiv.ofBijective l hl
  exact ⟨{ toFun := fun x => e.symm (f x)
           map_add' := fun _ _ => by rw [map_add,map_add]
           map_smul' := fun c x => by
            change _ = c • _
            rw [map_smulₛₗ, map_smul, algebraMap_smul] },
    e.symm.bijective.comp hf,fun x => (e.apply_symm_apply _).symm⟩

/-- Relative coordinate extraction at a universal point. -/
private lemma value [Algebra A B]
    (r : pt B ⟶ X.base (algebraMap A B)) (hr : IsRelIso r) :
    ∃ v : (0 : Line X).sects →ₗ[A] B, Bijective v ∧
      ∀ x, r.relComap x.val = algebraMap B (pt B).Fn (v x) := by
  let l := Algebra.linearMap B (pt B).Reg
  let a (x : (0 : Line X).sects) : X.Reg := ⟨x.val, Line.mem_zero.mp x.property⟩
  have bij : Bijective a :=
    ⟨fun _ _ h => Subtype.ext (congrArg (fun x : X.Reg => x.val) h), fun x =>
      ⟨⟨x.val,Line.mem_zero.mpr x.property⟩,rfl⟩⟩
  let f : (0 : Line X).sects →ₛₗ[algebraMap A B] (pt B).Reg :=
    { toFun := fun x => r.relReg (a x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨v,bv,hv⟩ := untwist l (pt_reg_bijective B) f (hr.relReg_bijective.comp bij)
  exact ⟨v,bv,fun x => congrArg (fun x : (pt B).Reg => x.val) (hv x)⟩

private def pullSect {φ : A →+* B} {T : Space B} (W : Bundle Z m)
    (j : T ⟶ Z.base φ) {W' : Bundle T m} (e : (W.base φ).pull j = W') :
    W.sects →+ W'.sects where
  toFun s := ⟨s.val.map j.relComap, by
    rw [← e]
    exact ((W.base φ).Γpull j (W.Γbase φ s)).property⟩
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma pullSect_bij {φ : A →+* B} {T : Space B} (W : Bundle Z m)
    (j : T ⟶ Z.base φ) (h : IsRelIso j) {W' : Bundle T m} (e : (W.base φ).pull j = W') :
    Bijective (pullSect W j e) := by
  subst W'
  exact h.Γ_bijective W

private lemma rel_f {φ : A →+* B} {T : Space B}
    (j : T ⟶ Z.base φ) (f : Z ⟶ X) (s : X.Fn) :
    j.relComap (f.comap s) = (j ≫ f.base φ).relComap s := rfl

private lemma plain_rel [Z.Admissible] [Y.Admissible]
    (acyc : V.Acyclic) (good : V.GoodBaseChange) (f : Z ⟶ X) (g : Z ⟶ Y)
    {φ : A →+* B} (r : pt B ⟶ X.base φ) (hr : IsRelIso r)
    (j : Y.base φ ⟶ Z.base φ) (hj : IsRelIso j)
    (fst : j ≫ f.base φ = toPt _ ≫ r)
    (snd : j ≫ g.base φ = 𝟙 _) :
    (V.pull g).Acyclic ∧ Paired A (plain f g V) := by
  let := φ.toAlgebra
  have e : ((V.pull g).base φ).pull j = V.base φ := by
    change (V.base φ).pull (j ≫ g.base φ) = _
    rw [snd]; rfl
  constructor
  · exact hj.concentrated (by rw [e]; exact acyc.base good φ)
  obtain ⟨v,bv,hv⟩ := value r hr
  refine ((Paired.iff_isBC (V.Γbase φ)).mpr (good.bc_sects φ)).flip.of_right
    v (pullSect _ j e) bv (pullSect_bij _ j hj e) ?_
  intro s x
  apply Subtype.ext
  apply Matrix.ext
  intro a b
  change j.relComap (f.comap x.val * g.comap (s.val a b)) =
    v x • Y.extend φ (s.val a b)
  rw [map_mul, rel_f, rel_f, fst, snd, Algebra.smul_def]
  change (toPt (Y.base φ)).comap (r.relComap x.val) * _ = _
  rw [hv]
  rfl

variable (e : Z ≅ X.prod Y)

private lemma plain_prod [Z.Admissible] [Y.Admissible]
    (aff : X.IsAffine) (acyc : V.Acyclic) (good : V.GoodBaseChange) :
    (V.pull (e.hom ≫ snd _ _)).Acyclic ∧
    Paired A (plain (e.hom ≫ fst _ _) (e.hom ≫ snd _ _) V) := by
  obtain ⟨B,_,φ,r,hr⟩ := aff.exists_relIso
  let u : Y.base φ ⟶ (X.prod Y).base φ := (toPt _ ≫ r).pair (𝟙 _)
  refine plain_rel acyc good _ _ r hr (u ≫ e.inv.base φ)
    ((hr.pair Y).post e.symm : _) ?_ ?_
  · change u ≫ (e.inv ≫ e.hom ≫ fst _ _).base φ = _
    rw [Iso.inv_hom_id_assoc]; rfl
  · change u ≫ (e.inv ≫ e.hom ≫ snd _ _).base φ = _
    rw [Iso.inv_hom_id_assoc]; rfl

/- Pass from plain to twisted by retract. -/
open Bundle

variable {W : Bundle Z m} {L : Line Z} {a b : Z.Fn}

private lemma out_mem (W : Bundle Z m) (hb : b ∈ (-L).sects) :
    b • (1 : Matrix m m Z.Fn) ∈ (W.twist L).hom W := by
  rw [twist_left]
  exact Bundle.smul_mem hb W.one_mem

private def into (W : Bundle Z m) (ha : a ∈ L.sects) : W.sects →ₗ[A] (W.twist L).sects where
  toFun x := ⟨_, Bundle.smul_mem ha x.property⟩
  map_add' _ _ := Subtype.ext (smul_add ..)
  map_smul' c x := Subtype.ext (smul_comm a c x.val)

private def out (W : Bundle Z m) (hb : b ∈ (-L).sects) : (W.twist L).sects →ₗ[A] W.sects where
  toFun x := ⟨b • x.val, by
    have h := Bundle.smul_mem hb x.property
    rwa [twist_twist, add_neg_cancel,twist_zero] at h⟩
  map_add' _ _ := Subtype.ext (smul_add ..)
  map_smul' c x := Subtype.ext (smul_comm b c x.val)

private lemma dual_retract [Fintype ι] (W : Bundle Z m) {a b : ι → Z.Fn}
    (ha : ∀ i, a i ∈ L.sects) (hb : ∀ i, b i ∈ (-L).sects)
    (h : ∑ i, a i * b i = 1) :
    SumRetract (W.twist L) W ∧ ∀ x, ∑ i, into W (ha i) (out W (hb i) x) = x := by
  refine ⟨⟨ι,inferInstance,_,_,fun i => out_mem W (hb i),
    fun i => Bundle.smul_mem (ha i) W.one_mem, ?_⟩, ?_⟩
  · simp_rw [Matrix.smul_mul, Matrix.one_mul, smul_smul]
    rw [← Finset.sum_smul, h, one_smul]
  · intro x
    apply Subtype.ext
    rw [Submodule.coe_sum]
    change ∑ i, a i • b i • x.val = x.val
    simp_rw [smul_smul]
    rw [← Finset.sum_smul, h, one_smul]

private lemma twist (f : Z ⟶ X) (g : Z ⟶ Y)
    (h : (V.pull g).Acyclic ∧ Paired A (plain f g V))
    (aff : X.IsAffine) (L : Line X) :
    ((V.pull g).twist (L.pull f)).Acyclic ∧ Paired A (pair f g V L) := by
  obtain ⟨n,a,b,ha,hb,eq⟩ := aff.dual_line L
  have a' i := Line.comap_mem _ f (ha i)
  have b' i : f.comap (b i) ∈ (-(L.pull f)).sects := by
    rw [← Line.pull_neg]
    exact Line.comap_mem _ f (hb i)
  obtain ⟨r,k⟩ := dual_retract (V.pull g) a' b' (by simpa using congrArg f.comap eq)
  have ba i : b i ∈ (0-L).sects := by rw [zero_sub]; exact hb i
  have ab i : a i ∈ (L-0).sects := by rw [sub_zero]; exact ha i
  refine ⟨r.concentrated h.1, h.2.sum_retract
    (fun i => Line.Γmap (ba i)) (fun i => out _ (b' i))
    (fun i => Line.Γmap (ab i)) (fun i => into _ (a' i))
    ?_ k ?_ ?_⟩
  · intro x
    apply Subtype.ext
    simp only [Submodule.coe_sum, Line.Γmap_val, ← mul_assoc, ← Finset.sum_mul, eq, one_mul]
  · intro s x i
    apply Subtype.ext
    change f.comap (b i) • f.comap x.val • _ =
      f.comap (b i * x.val) • (V.Γpull g s).val
    rw [smul_smul, map_mul]
  · intro s x
    apply Subtype.ext
    rw [Submodule.coe_sum]
    change ∑ i, f.comap (a i) • f.comap (x i).val • (V.Γpull g s).val =
      f.comap (∑ i, Line.Γmap (ab i) (x i)).val • (V.Γpull g s).val
    simp only [Submodule.coe_sum,Line.Γmap_val,map_sum,map_mul,smul_smul,Finset.sum_smul]

/-- A section as a map out of a line to the twist. -/
lemma via (L : Line Z) {s : Matrix m Unit Z.Fn} (hs : s ∈ W.sects) :
    s ∈ L.bundle.hom (W.twist L) := by
  rw [← Line.free_twist]
  exact twist_mem L hs

/-- Pair in bundle coordinates. -/
def pairBundle (f : Z ⟶ X) (g : Z ⟶ Y) (V : Bundle Y m) (L : Line X)
    (s : V.sects) (r : L.bundle.sects) : ((V.pull g).twist (L.pull f)).sects :=
  let x : (L.pull f).bundle.sects := L.bundle.Γpull f r
  Γmap (via (L.pull f) (V.Γpull g s).property) x

lemma pairBundle_sect (f : Z ⟶ X) (g : Z ⟶ Y) (L : Line X)
    (s : V.sects) (r : L.sects) :
    pairBundle f g V L s (L.sectsEquiv r) = pair f g V L s r := by
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  change ((V.Γpull g s).val * (L.sectsEquiv r).val.map f.comap) i j =
    f.comap r.val * (V.Γpull g s).val i j
  simp [Matrix.mul_apply, mul_comm]

include e in
lemma affine_prod [Y.Admissible]
    (aff : X.IsAffine) (acyc : V.Acyclic) (good : V.GoodBaseChange)
    (L : Line X) {f : Z ⟶ X} {g : Z ⟶ Y}
    (hf : e.hom ≫ fst _ _ = f) (hg : e.hom ≫ snd _ _ = g) :
    ((V.pull g).twist (L.pull f)).Acyclic ∧ Paired A (pairBundle f g V L) := by
  subst f g
  have := aff.admissible
  have := Admissible.of_iso e.symm
  obtain ⟨a,p⟩ := twist _ _ (plain_prod e aff acyc good) aff L
  exact ⟨a,p.right L.sectsEquiv.toLinearMap (.id _)
    (fun _ _ => (pairBundle_sect ..).symm) L.sectsEquiv.bijective bijective_id⟩

end BoxAffine
end OAI.NumberTheory.BSD.RADCOM.AG
