module
public import OAI.NumberTheory.BSD.RADCOM.EC.H.BoxAffine
import OAI.LinearAlgebra.TensorProduct.Induction
import OAI.NumberTheory.BSD.RADCOM.EC.H.Comparison

/-!
# Künneth with a good acyclic factor

If `L` is a line and `V` a good acyclic bundle, the natural pairing identifies
cohomology of their external tensor with the tensor product of cohomology
of `L` and sections of `V`. Use Čech comparison on an atlas for `L`, which
pulls back to an acyclic cover for the external tensor. In particular, if
`L` is good then so is the product. This gives the product polarization.

By resolution we deduce Künneth vanishing and concentration without
acyclicity. Finally extend to finite products.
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


namespace BoxK
open Bundle

/-- External tensor. -/
def obj (L : Line X) (V : Bundle Y m) : Bundle (X.prod Y) m :=
  (V.pull (snd X Y)).twist (L.pull (fst X Y))

variable (L : Line X) {V : Bundle Y m} {W : Bundle Y p}

lemma act {f : Matrix p m Y.Fn} (h : f ∈ V.hom W) :
    f.map (snd X Y).comap ∈ (obj L V).hom (obj L W) :=
  twist_mem _ (comap_mem _ h)

lemma sect (s : V.sects) :
    s.val.map (snd X Y).comap ∈ (L.bundle.pull (fst X Y)).hom (obj L V) :=
  (BoxAffine.via (L.pull (fst X Y)) (V.Γpull (snd X Y) s).property : _)

/-- Pairing of sections with cohomology classes. -/
def cross (n : ℕ) (s : V.sects) : L.H n →ₗ[A] (obj L V).H n :=
  (Hmap (sect L s) n).comp (L.bundle.Hpull (fst X Y) n)

def Works (V : Bundle Y m) (n : ℕ) : Prop :=
  Paired A (fun s : V.sects => fun x => cross L n s x)

lemma cross_map {f : Matrix p m Y.Fn} (h : f ∈ V.hom W)
    (n : ℕ) (s : V.sects) (x : L.H n) :
    Hmap (act L h) n (cross L n s x) = cross L n (Γmap h s) x := by
  unfold cross
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← Hmap_mul]
  exact DFunLike.congr_fun (Hmap_congr _ _ (Matrix.map_mul ..).symm) _

lemma cross_base [X.Admissible] [Y.Admissible]
    (φ : A →+* B) (n : ℕ) (s : V.sects) (x : L.H n) :
    (obj L V).Hbase φ n (cross L n s x) =
      cross (L.base φ) n (V.Γbase φ s) (L.Hbase φ n x) := by
  unfold cross
  rw [LinearMap.comp_apply, Hbase_Hmap, Hbase_Hpull]
  rfl

section Comparison
open Cech

private def cx (T : ι → X.Sub) (s : V.sects) :
    (Cech.complex L.bundle T).Hom (Cech.complex (obj L V) (Cech.pull T (fst X Y))) :=
  (cxPull L.bundle T (fst X Y)).seq (cxMap _ (sect L s))

private lemma local_affine [Y.Admissible]
    (ha : V.Acyclic) (hg : V.GoodBaseChange) (U : X.Sub) (aff : U.space.IsAffine) :
    ((obj L V).pull (U.pull (fst X Y)).ι).Acyclic ∧
      Paired A (BoxAffine.pairBundle (U.pullHom (fst X Y))
        ((U.pull (fst X Y)).ι ≫ snd X Y) V (L.pull U.ι)) :=
  (BoxAffine.affine_prod (U.prodLeftIso Y).symm aff ha hg (L.pull U.ι) rfl rfl : _)

private lemma paired_cx [Y.Admissible] (ha : V.Acyclic) (hg : V.GoodBaseChange)
    {T : ι → X.Sub} (a : Atlas T) (n : ℕ) :
    Paired A (fun s : V.sects => fun x => (cx L T s).f n x) := by
  have := a.finite
  exact (Paired.pi fun w : Word ι (n+1) =>
    (local_affine L ha hg _ (affine_meet a w)).2 : _)

private lemma paired_cech [Y.Admissible] (ha : V.Acyclic) (hg : V.GoodBaseChange)
    {T : ι → X.Sub} (a : Atlas T) (n : ℕ) :
    Paired A (fun s : V.sects => fun x =>
      cMap _ (sect L s) n (cPull L.bundle T (fst X Y) n x)) := by
  have := hg.projective_sects
  simp_rw [cPull_eq, cMap_eq, ← trans_seq]
  exact (Cx.paired_h (cx L T) (paired_cx L ha hg a) n).of_right
    (equiv _ _ _).toLinearMap (equiv _ _ _).toLinearMap.toAddMonoidHom
    (equiv _ _ _).bijective (equiv _ _ _).bijective
    (fun s x => equiv_trans (cx L T s) x)

lemma works_good [X.Admissible] [Y.Admissible]
    (ha : V.Acyclic) (hg : V.GoodBaseChange) (n : ℕ) : Works L V n := by
  have a := atlas_fam X
  have b := basic_pull a.toBasicCover (fst X Y)
  refine (paired_cech L ha hg a n).right (toH _ _ _) (toH _ _ _).toAddMonoidHom
    (fun s x => ?_) (toH_bijective _ a n)
    (toH_bijective_of_acyclic b (fun w => (local_affine L ha hg _ (affine_meet a w)).1) n)
  rw [LinearMap.toAddMonoidHom_coe,toH_map b, toH_pull a.toBasicCover]
  rfl

end Comparison

open TensorProduct

variable {L} {n : ℕ}

def pairedLinear {M U P : Type*}
    [AddCommGroup M] [Module A M] [AddCommGroup U] [Module A U]
    [AddCommGroup P] [Module A P] (f : M → U →ₗ[A] P)
    (h : Paired A (fun x y => f x y)) :
    (M ⊗[A] U) ≃ₗ[A] P :=
  { Paired.equiv h with
    map_smul' := by
      intro a z
      change Paired.equiv h (a • z) = a • Paired.equiv h z
      induction z using TensorProduct.inductionWithZero with
      | zero => simp only [smul_zero,map_zero]
      | add _ _ ih ih' => rw [smul_add,map_add,map_add,ih,ih',smul_add]
      | tmul x y =>
        rw [← tmul_smul, Paired.equiv_tmul, Paired.equiv_tmul]
        exact (f x).map_smul a y }

def Works.equiv (h : Works L V n) :
    (V.sects ⊗[A] L.H n) ≃ₗ[A] (obj L V).H n :=
  pairedLinear (cross L n) h

lemma Works.equiv_tmul (h : Works L V n) (s : V.sects) (x : L.H n) :
    h.equiv (s ⊗ₜ x) = cross L n s x :=
  Paired.equiv_tmul h s x

lemma Works.left_zero (h : Works L V n) (hz : Subsingleton (L.H n)) :
    Subsingleton ((obj L V).H n) :=
  h.equiv.surjective.subsingleton

lemma Works.right_zero [Y.Admissible] (h : Works L V n) (hz : Subsingleton (V.H 0)) :
    Subsingleton ((obj L V).H n) :=
  have := V.toH0_bijective.1.subsingleton
  h.equiv.surjective.subsingleton

variable [X.Admissible] [Y.Admissible]

lemma concentrated_good {i : ℕ}
    (h : L.Concentrated i) (ha : V.Acyclic) (hg : V.GoodBaseChange) :
    (obj L V).Concentrated i :=
  fun n hn => (works_good L ha hg n).left_zero (h n hn)

private lemma bc_tensor {M U P M' U' P' : Type*}
    [AddCommGroup M] [Module A M] [AddCommGroup U] [Module A U]
    [AddCommGroup P] [Module A P]
    [AddCommGroup M'] [Module B M'] [AddCommGroup U'] [Module B U']
    [AddCommGroup P'] [Module B P'] {φ : A →+* B}
    {f : M →ₛₗ[φ] M'} {g : U →ₛₗ[φ] U'} {k : P →ₛₗ[φ] P'}
    (hf : IsBC f) (hg : IsBC g)
    (e : (M ⊗[A] U) ≃ₗ[A] P) (e' : (M' ⊗[B] U') ≃ₗ[B] P')
    (h : ∀ x y, k (e (x ⊗ₜ y)) = e' (f x ⊗ₜ g y)) :
    IsBC k := by
  refine (hf.tensorSL_bc hg).square e.toLinearMap e'.toLinearMap ?_ e.bijective e'.bijective
  intro z
  induction z using TensorProduct.inductionWithZero with
  | zero => simp
  | add _ _ h₁ h₂ => simp only [map_add,h₁,h₂]
  | tmul => rw [IsBC.tensorSL_tmul]; exact (h ..).symm

lemma good (h : L.GoodBaseChange) (ha : V.Acyclic) (hg : V.GoodBaseChange) :
    (obj L V).GoodBaseChange where
  finite d :=
    have : Module.Finite A (L.H d) := h.finite d
    have := hg.finite_sects
    Module.Finite.equiv (works_good L ha hg d).equiv
  projective d :=
    have : Module.Projective A (L.H d) := h.projective d
    have := hg.projective_sects
    Module.Projective.of_equiv (works_good L ha hg d).equiv
  bc φ d := by
    have w := works_good L ha hg d
    have w' := works_good (L.base φ) (ha.base hg φ) (hg.base φ) d
    have b : IsBC (L.Hbase φ d) := h.bc φ d
    refine bc_tensor (hg.bc_sects φ) b w.equiv w'.equiv ?_
    intro x y
    rw [w.equiv_tmul, cross_base]
    exact (w'.equiv_tmul _ _).symm

end BoxK

/-! Now allow an arbitrary second factor, using an embedding resolution. -/

namespace BoxK

open Bundle

variable [X.Admissible] [Y.Projective]
variable {L : Line X} {V : Bundle Y m} {P : Bundle Y p} {Q : Bundle Y q}

lemma stepLES (L : Line X) (s : Step V P Q) :
    LES (Hmap (act L s.hi)) (Hmap (act L s.hj)) (delta (act L s.hi) (act L s.hj)) :=
  Bundle.les _ _ (s.split.map _)

/-- Vanishing through degree n if the left factor vanishes in this range. -/
lemma low (V : Bundle Y m) (n : ℕ) (h : ∀ i ≤ n, Subsingleton (L.H i)) :
    Subsingleton ((obj L V).H n) := by
  induction n generalizing m with
  | zero =>
    obtain ⟨_,_,_,_,⟨s⟩⟩ := V.exists_step
    have := (works_good L s.acyclic s.good 0).left_zero (h _ le_rfl)
    exact (stepLES L s).inj_zero.subsingleton
  | succ n ih =>
    obtain ⟨_,_,_,Q,⟨s⟩⟩ := V.exists_step
    exact Ex.subsing ((stepLES L s).exact_a n)
      (ih Q (fun i hi => h i (Nat.le_succ_of_le hi)))
      ((works_good L s.acyclic s.good _).left_zero (h _ le_rfl))

lemma step_inj (s : Step V P Q) {n : ℕ} (h : ∀ i < n, Subsingleton (L.H i)) :
    Injective (Hmap (act L s.hi) n) := by
  cases n with
  | zero => exact (stepLES L s).inj_zero
  | succ n => exact Ex.inj ((stepLES L s).exact_a n) (low Q n (fun i hi => h i (by omega)))

/-- Full comparison in the first possible nonzero degree for the left factor. -/
lemma critical (V : Bundle Y m) (n : ℕ) [Module.Flat A (L.H n)]
    (h : ∀ i < n, Subsingleton (L.H i)) : Works L V n := by
  obtain ⟨_,_,_,Q,⟨s⟩⟩ := V.exists_step
  obtain ⟨_,_,_,_,⟨t⟩⟩ := Q.exists_step
  have hs := Paired.flip (works_good L s.acyclic s.good n)
  have ht := Paired.flip (works_good L t.acyclic t.good n)
  exact Paired.flip (hs.kernel ht (Γmap s.hi) ((Γmap t.hi).comp (Γmap s.hj))
    (Hmap (act L s.hi) n).toAddMonoidHom
    ((Hmap (act L t.hi) n).comp (Hmap (act L s.hj) n)).toAddMonoidHom
    (Γmap_injective s.hi s.split.mono)
    (step_inj s h)
    ((Γmap_exact s.hi s.hj s.split).comp_injective (Γmap t.hi) (Γmap_injective t.hi t.split.mono) (map_zero _))
    (((stepLES L s).exact_b n).comp_injective (Hmap (act L t.hi) n) (step_inj t h) (map_zero _))
    (fun x y => cross_map L s.hi n y x)
    (fun x y => by
      rw [LinearMap.toAddMonoidHom_coe,LinearMap.comp_apply,cross_map L s.hj, cross_map L t.hi]
      rfl))

private lemma step_surj (s : Step V P Q) (z : Subsingleton (V.H 1)) :
    Surjective (Γmap s.hj) := by
  intro x
  obtain ⟨y,hy⟩ := Ex.surj (s.les.exact_c 0) z (Q.toH0 x)
  obtain ⟨y,rfl⟩ := P.toH0_bijective.2 y
  rw [Hmap_toH0] at hy
  exact ⟨y,Q.toH0_bijective.1 hy⟩

omit [X.Admissible] in
private lemma surj_critical (s : Step V P Q) (z : Subsingleton (V.H 1))
    (n : ℕ) (w : Works L Q n) :
    Surjective (Hmap (act L s.hj) n) := by
  intro x
  obtain ⟨y,rfl⟩ := w.equiv.surjective x
  induction y using TensorProduct.inductionWithZero with
  | zero => exact ⟨0,by rw [map_zero,map_zero]⟩
  | add _ _ h k =>
    obtain ⟨x,hx⟩ := h
    obtain ⟨y,hy⟩ := k
    exact ⟨x+y,by rw [map_add,map_add,hx,hy]⟩
  | tmul x y =>
    obtain ⟨x,rfl⟩ := step_surj s z x
    rw [w.equiv_tmul]
    exact ⟨_,cross_map L s.hj n x y⟩

/-- Künneth vanishing in a degree. -/
lemma shift_zero {n : ℕ} (h : L.Concentrated n) [Module.Flat A (L.H n)]
    (d : ℕ) (z : Subsingleton (V.H d)) :
    Subsingleton ((obj L V).H (n+d)) := by
  induction d generalizing m with
  | zero => exact (critical V n (fun i hi => h i hi.ne)).right_zero z
  | succ d ih =>
    obtain ⟨_,_,_,Q,⟨s⟩⟩ := V.exists_step
    have l := stepLES L s
    have hd := Ex.surj (l.exact_a (n+d))
      (concentrated_good h s.acyclic s.good _ (by omega))
    cases d with
    | zero =>
      have all (x : (obj L V).H (n+1)) : x = 0 := by
        obtain ⟨y,rfl⟩ := hd x
        exact (l.exact_c n y).mpr
          (surj_critical s z n (critical Q n (fun i hi => h i hi.ne)) y)
      exact ⟨fun x y => (all x).trans (all y).symm⟩
    | succ d =>
      have := ih ((Ex.subsing_bij (s.bij d)).mpr z)
      exact hd.subsingleton

lemma concentrated {i j : ℕ} (h : L.Concentrated i) [Module.Flat A (L.H i)]
    (k : V.Concentrated j) : (obj L V).Concentrated (i+j) := by
  intro n hn
  rcases lt_or_ge n i with hni | hni
  · exact low V n (fun d hd => h d (by omega))
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hni
    exact shift_zero h d (k d (by omega))

end BoxK

namespace Line

variable {L : Line X} {M : Line Y}

lemma Polar.external (h : L.Polar) (k : M.Polar) :
    (L.pull (fst X Y) + M.pull (snd X Y)).Polar := by
  have := h.ample.admissible
  have := k.ample.admissible
  obtain ⟨i,hi⟩ := h.positive
  obtain ⟨j,hj⟩ := k.positive
  refine ⟨h.ample.external k.ample, max i j, fun n hn => ?_⟩
  rw [smul_add, ← pull_nsmul, ← pull_nsmul]
  obtain ⟨ha,hg⟩ := hi n (le_trans (le_max_left _ _) hn)
  obtain ⟨ka,kg⟩ := hj n (le_trans (le_max_right _ _) hn)
  exact ⟨(BoxK.concentrated_good (L := n • L) ha ka kg : _),
    (BoxK.good (L := n • L) hg ka kg : _)⟩

variable [X.Projective] [Y.Projective]

lemma Concentrated.external {i j : ℕ} (h : L.Concentrated i) (k : M.Concentrated j)
    [Module.Flat A (L.H i)] :
    (L.pull (fst X Y) + M.pull (snd X Y)).Concentrated (i+j) :=
  (BoxK.concentrated (L := L) h k : _)

lemma Vanishes.external_left (h : L.Vanishes) (M : Line Y) :
    (L.pull (fst X Y) + M.pull (snd X Y)).Vanishes :=
  fun n => (BoxK.low (L := L) M.bundle n (fun i _ => h i) : _)

lemma Vanishes.external_right (h : M.Vanishes) (L : Line X) :
    (L.pull (fst X Y) + M.pull (snd X Y)).Vanishes := by
  let e : X.prod Y ≅ Y.prod X :=
    { hom := (snd _ _).pair (fst _ _)
      inv := (snd _ _).pair (fst _ _)
      hom_inv_id := rfl
      inv_hom_id := rfl }
  rw [add_comm]
  exact ((h.external_left L).pull e : _)

end Line

namespace Line
section

private lemma pull_sum_aux {X Y : Space A} (f : Y ⟶ X) {ι : Type} [Fintype ι]
    (L : ι → Line X) :
    (∑ i, L i).pull f = ∑ i, (L i).pull f :=
  map_sum ({ toFun := fun L => L.pull f
             map_zero' := pull_zero _
             map_add' := fun _ _ => pull_add .. } : Line X →+ Line Y) _ _

private lemma index [Fintype ι] [Fintype κ] {X : ι → Space A}
    (L : ∀ i, Line (X i)) (e : κ ≃ ι) :
    ∑ i, (L i).pull (Space.proj X i) =
      (∑ j, (L (e j)).pull (Space.proj (fun i => X (e i)) j)).pull (piIndexIso e X).hom := by
  rw [pull_sum_aux, ← e.sum_comp (fun i => (L i).pull (Space.proj X i))]
  rfl

private lemma option [Fintype ι] {X : Option ι → Space A}
    (L : ∀ i, Line (X i)) :
    ∑ i, (L i).pull (Space.proj X i) =
      ((L none).pull (fst _ _) +
        (∑ j, (L (some j)).pull (Space.proj (fun i => X (some i)) j)).pull (snd _ _)).pull
        (piOptionIso X).hom := by
  rw [Fintype.sum_option, pull_add, pull_sum_aux, pull_sum_aux]
  rfl

lemma polar_pi [Fintype ι] {X : ι → Space A} (L : ∀ i, Line (X i)) (h : ∀ i, (L i).Polar) :
    (∑ i, (L i).pull (Space.proj X i)).Polar := by
  revert ι
  refine @Fintype.induction_empty_option _ ?_ ?_ ?_
  · intro α β _ e ih X L h
    let := Fintype.ofEquiv _ e.symm
    rw [index L e]
    exact (ih (fun i => L (e i)) (fun i => h _)).pull _
  · intro X L h
    simpa using (polar_zero_pt A).pull (piEmptyIso X)
  · intro α _ ih X L h
    rw [option]
    exact ((h none).external (ih (fun i => L (some i)) (fun i => h _))).pull _

private lemma pi_projective [Fintype ι] {X : ι → Space A} (h : ∀ i, (X i).Projective) :
    (Space.pi X).Projective := by
  choose L hl using fun i => (h i).exists_polar
  exact (polar_pi L hl).projective

lemma concentrated_pi {F : Type} [Field F] [Fintype ι] {X : ι → Space F}
    [∀ i, (X i).Projective]
    (L : ∀ i, Line (X i)) (n : ι → ℕ) (h : ∀ i, (L i).Concentrated (n i)) :
    (∑ i, (L i).pull (Space.proj X i)).Concentrated (∑ i, n i) := by
  revert ι
  refine @Fintype.induction_empty_option _ ?_ ?_ ?_
  · intro α β _ e ih X hp L n h
    let := Fintype.ofEquiv _ e.symm
    have : ∀ i, (X (e i)).Projective := fun _ => hp _
    rw [index L e, ← e.sum_comp n]
    exact (ih (fun i => L (e i)) (fun i => n (e i)) (fun i => h _)).pull _
  · intro X hp L n h
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    have aff : (Space.pi X).IsAffine := (IsAffine.pt F).of_iso (piEmptyIso X).symm
    exact acyclic_of_affine _ aff
  · intro α _ ih X hp L n h
    have htail : ∀ i, (X (some i)).Projective := fun _ => hp _
    have := pi_projective htail
    rw [option, Fintype.sum_option]
    exact ((h none).external (ih (fun i => L (some i)) (fun i => n (some i))
      (fun i => h _))).pull _

lemma vanishes_pi [Fintype ι] {X : ι → Space A} [∀ i, (X i).Projective]
    (L : ∀ i, Line (X i)) (j : ι) (h : (L j).Vanishes) :
    (∑ i, (L i).pull (Space.proj X i)).Vanishes := by
  revert ι
  refine @Fintype.induction_empty_option _ ?_ ?_ ?_
  · intro α β _ e ih X hp L j h
    let := Fintype.ofEquiv _ e.symm
    have : ∀ i, (X (e i)).Projective := fun _ => hp _
    obtain ⟨i,rfl⟩ := e.surjective j
    rw [index L e]
    exact (ih (fun i => L (e i)) i h).pull _
  · intro X hp L i
    exact isEmptyElim i
  · intro α _ ih X hp L j h
    have htail : ∀ i, (X (some i)).Projective := fun _ => hp _
    have := pi_projective htail
    rw [option]
    apply Vanishes.pull
    cases j with
    | none => exact h.external_left _
    | some i => exact (ih (fun i => L (some i)) i h).external_right _

end
end Line
end OAI.NumberTheory.BSD.RADCOM.AG
