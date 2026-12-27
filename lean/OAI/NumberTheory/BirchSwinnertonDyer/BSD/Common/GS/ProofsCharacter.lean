module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Table
public import Mathlib.LinearAlgebra.Eigenspace.Pi
public import Mathlib.RingTheory.Coalgebra.GroupLike
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Coalgebra.Convolution

/-!
Structure of commutative affine groups over an algebraically closed field I:
regular representation, existence of character.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open TensorProduct CategoryTheory
namespace BSD.Common.GS
namespace AffCoalgebra

variable {K : Type} [Field K]

section Eigen

open Module.End

variable [IsAlgClosed K] {ι V : Type} [AddCommGroup V] [Module K V]
    (f : ι → Module.End K V)
    (comm : ∀ i j, Commute (f i) (f j))

include comm

omit [IsAlgClosed K] in
lemma restrict_commute {W : Submodule K V} (hw : ∀ i, Set.MapsTo (f i) W W)
    (i j) : Commute ((f i).restrict (hw i)) ((f j).restrict (hw j)) :=
  LinearMap.ext fun x => Subtype.ext (DFunLike.congr_fun (comm i j).eq x.val)

lemma joint_eigen [FiniteDimensional K V] [Nontrivial V] :
    ∃ (x : V) (a : ι → K), x ≠ 0 ∧ ∀ i, f i x = a i • x := by
  generalize hn : Module.finrank K V = n
  induction n using Nat.strongRecOn generalizing V with | ind n ih =>
  choose a ha using fun i => exists_eigenvalue (f i)
  by_cases h : ∀ i, (f i).eigenspace (a i) = ⊤
  · obtain ⟨x, hx⟩ := exists_ne (0 : V)
    exact ⟨x, a, hx, fun i => mem_eigenspace_iff.mp (by rw [h]; trivial)⟩
  obtain ⟨i, hi⟩ := not_forall.mp h
  let W := (f i).eigenspace (a i)
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr (ha i)
  have hw : ∀ j, Set.MapsTo (f j) W W :=
    fun j => mapsTo_genEigenspace_of_comm (comm i j) _ _
  obtain ⟨x,b,hx,hbx⟩ := ih _ ((Submodule.finrank_lt hi).trans_eq hn)
    _ (restrict_commute f comm hw) rfl
  exact ⟨x.val, b, fun e => hx (Subtype.ext e), fun i => congrArg Subtype.val (hbx i)⟩

lemma joint_eigen_mem (W : Submodule K V) (hw : ∀ i, Set.MapsTo (f i) W W)
    [FiniteDimensional K W] (hne : W ≠ ⊥) :
    ∃ (x : V) (a : ι → K), x ∈ W ∧ x ≠ 0 ∧ ∀ i, f i x = a i • x := by
  have := Submodule.nontrivial_iff_ne_bot.mpr hne
  obtain ⟨x,b,hx,hbx⟩ := joint_eigen _ (restrict_commute f comm hw)
  exact ⟨x.val, b, x.property, fun e => hx (Subtype.ext e), fun i => congrArg Subtype.val (hbx i)⟩

variable [FiniteDimensional K V]

variable (p m : ℕ) [Fact p.Prime] [CharP K p]

omit comm [IsAlgClosed K] in
lemma pow_gen (g : Module.End K V) (d : Module.finrank K V ≤ p ^ m) (x : V) (a : K)
    (h : x ∈ g.maxGenEigenspace a) :
    (g ^ (p ^ m)) x = a ^ (p ^ m) • x := by
  nontriviality V
  have := CharP.of_ringHom_of_ne_zero (algebraMap K (Module.End K V)) p
    (Fact.out (p := p.Prime)).ne_zero
  rw [maxGenEigenspace_eq_genEigenspace_finrank] at h
  have h' := (g.genEigenspace a).monotone (Nat.cast_le.mpr d) h
  rw [mem_genEigenspace_nat, LinearMap.mem_ker, ← Algebra.algebraMap_eq_smul_one,
    sub_pow_char_pow_of_commute p m (Algebra.commutes a g).symm,
    ← map_pow, LinearMap.sub_apply, sub_eq_zero] at h'
  exact h'

lemma joint_le (P : Submodule K V)
    (d : Module.finrank K V ≤ p ^ m)
    (h : ∀ (y x : V) (a : ι → K), y ≠ 0 → (∀ i, f i y = a i • y) →
      (∀ i, (f i ^ (p ^ m)) x = a i ^ (p ^ m) • x) → x ∈ P) :
    ⊤ ≤ P := by
  rw [← iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
    f (fun {i j} _ => comm i j) (fun i => iSup_maxGenEigenspace_eq_top _)]
  refine iSup_le fun a => ?_
  let W := ⨅ i, (f i).maxGenEigenspace (a i)
  change W ≤ P
  rcases eq_or_ne W ⊥ with e | e
  · exact e.le.trans bot_le
  have hw : ∀ i, Set.MapsTo (f i) W W := fun i _ hx =>
    (Submodule.mem_iInf _).mpr fun j => mapsTo_maxGenEigenspace_of_comm (comm j i) _
      ((Submodule.mem_iInf _).mp hx j)
  obtain ⟨y,b,hy,hne,hb⟩ := joint_eigen_mem f comm W hw e
  have : b = a := by
    funext i
    by_contra hi
    apply hne
    rw [← Submodule.mem_bot (R := K), ← ((f i).disjoint_genEigenspace hi 1 ⊤).eq_bot]
    exact ⟨mem_eigenspace_iff.mpr (hb i), (Submodule.mem_iInf _).mp hy i⟩
  subst b
  intro x hx
  exact h y x a hne hb (fun i => pow_gen p m _ d x _ ((Submodule.mem_iInf _).mp hx i))

omit [FiniteDimensional K V] in
lemma joint_mem_le (P W : Submodule K V) (hw : ∀ i, Set.MapsTo (f i) W W)
    [FiniteDimensional K W] (d : Module.finrank K W ≤ p ^ m)
    (h : ∀ (y x : V) (a : ι → K), y ≠ 0 → (∀ i, f i y = a i • y) →
      (∀ i, (f i ^ (p ^ m)) x = a i ^ (p ^ m) • x) → x ∈ P) :
    W ≤ P := by
  suffices ⊤ ≤ P.comap W.subtype from fun x hx => this (x := ⟨x,hx⟩) True.intro
  apply joint_le _ (restrict_commute f comm hw) p m _ d
  intro y x a hne hy hx
  apply h y.val x.val a (fun e => hne (Subtype.ext e)) (fun i => congrArg Subtype.val (hy i))
  intro i
  have hs : Function.Semiconj Subtype.val ((f i).restrict (hw i)) (f i) := fun _ => rfl
  rw [coe_pow, ← hs.iterate_right, ← coe_pow, hx]
  rfl

end Eigen

section Tensor

variable {V W : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

def cut (l : V →ₗ[K] K) : V ⊗[K] W →ₗ[K] W :=
  (TensorProduct.lid K W).toLinearMap ∘ₗ l.rTensor W

@[simp] lemma cut_tmul (l : V →ₗ[K] K) (x : V) (y : W) :
    cut l (x ⊗ₜ[K] y) = l x • y := rfl

lemma cut_ext {s t : V ⊗[K] W} (h : ∀ l, cut l s = cut l t) : s = t := by
  let b := Module.Free.chooseBasis K V
  let c := Module.Free.chooseBasis K W
  have hab (i j) (z : V ⊗[K] W) : (b.tensorProduct c).repr z (i,j) =
      c.coord j (cut (b.coord i) z) := by
    induction z with
    | add _ _ h₁ h₂ => simp [h₁, h₂]
    | tmul => simp [mul_comm]
  exact (b.tensorProduct c).repr.injective (Finsupp.ext fun (i,j) => by rw [hab, hab, h])

lemma finite_cut (t : V ⊗[K] W) :
    ∃ P : Submodule K W, P.FG ∧ ∀ l, cut l t ∈ P := by
  induction t with
  | add _ _ ih₁ ih₂ =>
    obtain ⟨P,hP,h₁⟩ := ih₁
    obtain ⟨Q,hQ,h₂⟩ := ih₂
    exact ⟨_, hP.sup hQ, fun l => by rw [map_add]; exact Submodule.add_mem_sup (h₁ l) (h₂ l)⟩
  | tmul x y =>
    exact ⟨_, Submodule.fg_span_singleton y, fun l =>
      Submodule.smul_mem _ (l x) (Submodule.subset_span rfl)⟩

end Tensor

variable (G : GS K) [G.Aff]

local notation "D" => G.Func →ₗ[K] K

/-- The convolution algebra acts on regular functions. -/
def T (l : D) : Module.End K G.Func :=
  cut l ∘ₗ (delta G).toLinearMap

lemma cut_delta (l : D) (x) : cut l (delta G x) = T G l x := rfl

lemma T_one (l : D) : T G l 1 = l 1 • 1 := by rw [←cut_delta, map_one]; rfl

-- Define via cut pairing; identify with convolution below via a
-- private import.
def conv (l u : D) : D := u ∘ₗ T G l

section
attribute [local instance] coord coord_comm
open WithConv

private lemma conv_mul (l u : D) : toConv (conv G l u) = toConv l * toConv u := by
  ext x
  change u (cut l (delta G x)) = LinearMap.mul' K K (TensorProduct.map l u (delta G x))
  induction delta G x with
  | add _ _ h₁ h₂ => simp [h₁,h₂]
  | tmul => simp

lemma conv_comm (l u : D) : conv G l u = conv G u l := toConv_injective <| by
  rw [conv_mul, conv_mul, mul_comm]

lemma conv_assoc (l u v : D) : conv G (conv G l u) v = conv G l (conv G u v) := toConv_injective <| by
  simp only [conv_mul, mul_assoc]

lemma conv_eps (l : D) : conv G l (eps G).toLinearMap = l := toConv_injective <| by
  rw [conv_mul, show toConv (eps G).toLinearMap = 1 from rfl, mul_one]

end

lemma eps_T (l : D) (x) : eps G (T G l x) = l x := DFunLike.congr_fun (conv_eps G l) x

lemma T_eps : T G (eps G).toLinearMap = 1 := by
  ext x
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
  intro l
  rw [map_sub, sub_eq_zero]
  exact DFunLike.congr_fun ((conv_comm G _ l).trans (conv_eps G l)) x

lemma T_conv (l u : D) : T G (conv G l u) = T G u * T G l := by
  ext x
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
  intro v
  rw [map_sub, sub_eq_zero]
  exact DFunLike.congr_fun (conv_assoc G l u v) x

lemma commute_T (l u : D) : Commute (T G l) (T G u) := by
  show _ * _ = _ * _
  rw [← T_conv, conv_comm, T_conv]

/-- Every regular function belongs to a finite-dimensional stable subspace. -/
lemma stable (x : G.Func) :
    ∃ W : Submodule K G.Func, FiniteDimensional K W ∧ x ∈ W ∧ ∀ l, Set.MapsTo (T G l) W W := by
  let W := Submodule.span K (Set.range (fun l => T G l x))
  have hw (l) : T G l x ∈ W := Submodule.subset_span ⟨l,rfl⟩
  obtain ⟨P,hP,h⟩ := finite_cut (delta G x)
  have le : W ≤ P := Submodule.span_le.mpr <| Set.range_subset_iff.mpr h
  have := Module.Finite.iff_fg.mpr hP
  refine ⟨W, FiniteDimensional.of_injective _ (Submodule.inclusion_injective le), ?_, fun l => ?_⟩
  · simpa [T_eps] using hw (eps G).toLinearMap
  · show W ≤ W.comap (T G l)
    exact Submodule.span_le.mpr <| Set.range_subset_iff.mpr fun u => by
      have := hw (conv G u l)
      rw [T_conv] at this
      exact this

def δ (x : G.pts K) : D := (G.evalPts x).toLinearMap

lemma δ_add (x y : G.pts K) : δ G (x+y) = conv G (δ G x) (δ G y) := by
  ext f
  change G.evalPts (x+y) f = δ G y (cut (δ G x) (delta G f))
  rw [← delta_add, AlgHom.comp_apply]
  induction delta G f with
  | add _ _ h₁ h₂ => simp [h₁, h₂]
  | tmul => simp [δ]

lemma T_δ_nsmul (x : G.pts K) (n : ℕ) : T G (δ G (n • x)) = T G (δ G x) ^ n := by
  induction n with
  | zero => rw [zero_smul, pow_zero]; exact T_eps G
  | succ n ih => rw [succ_nsmul, δ_add, T_conv, ih, pow_succ']

structure Like (u : G.Func) : Prop where
  one : eps G u = 1
  tmul : delta G u = u ⊗ₜ[K] u

variable {R : Type} [CommRing R] {i : K →+* R}

omit [G.Aff] in
lemma eval_zero (f : G.Func) : G.eval (0 : G.pt i) f = i (eps G f) := by
  simpa using! eval_map_apply i (show i.comp (.id K) = _ from rfl) (0 : G.pt _) f

namespace Like

variable {G} {u : G.Func}

lemma zero (hu : Like G u) : G.eval (0 : G.pt i) u = 1 := by rw [eval_zero, hu.one, map_one]

lemma add (hu : Like G u) (x y : G.pt i) :
    G.eval (x+y) u = G.eval x u * G.eval y u := by
  let := i.toAlgebra
  change G.evalPts (S := R) (x+y) u = _
  rw [← delta_add, AlgHom.comp_apply, hu.tmul]; rfl

lemma isUnit (hu : Like G u) : IsUnit u := by
  have h := hu.add G.gpt (-G.gpt)
  rw [add_neg_cancel, hu.zero, eval_gpt] at h
  exact .of_mul_eq_one _ h.symm

def hom (hu : Like G u) : G ⟶ Gm K where
  app _ := {
    toFun x := .ofMul (hu.isUnit.map (G.eval x)).unit
    map_add' x y := Units.ext (hu.add x y)
    map_zero' := Units.ext hu.zero
  }
  naturality i w x := Units.ext (eval_map_apply i w x u)

lemma hom_ne_zero (hu : Like G u) (hne : u ≠ 1) : hu.hom ≠ 0 := by
  intro h
  exact hne (func_ext fun {R} _ {i} x => by
    rw [map_one]; exact congrArg (fun f => (f.app i x).toMul.val) h)

end Like

lemma like_of_eigen (y : G.Func) (a : (D) → K) (hy : y ≠ 0)
    (h : ∀ l, T G l y = a l • y) :
    ∃ u, Like G u ∧ ∀ l, a l = l u := by
  have he (l : D) : l y = a l * eps G y := by rw [← eps_T, h, map_smul, smul_eq_mul]
  have hne : eps G y ≠ 0 := fun e => hy ((Module.forall_dual_apply_eq_zero_iff K y).mp
    fun l => (he l).trans (by rw [e,mul_zero]))
  let u := (eps G y)⁻¹ • y
  have ha (l : D) : a l = l u := by
    rw [show u = _ from rfl, map_smul, he, smul_eq_mul, mul_comm (a l), inv_mul_cancel_left₀ hne]
  refine ⟨u, ⟨?_, ?_⟩, ha⟩
  · rw [show u = _ from rfl, map_smul, smul_eq_mul, inv_mul_cancel₀ hne]
  · apply cut_ext
    intro l
    rw [cut_delta, cut_tmul, ← ha]
    unfold u
    rw [map_smul, h, smul_comm]

/-! Now obtain our first structural result: every nontrivial commutative affine group
has an additive or multiplicative character over an alg closed field.
Use eigenvectors modulo constants. -/

private def aug : Module.End K G.Func :=
  1 - LinearMap.smulRight (eps G).toLinearMap 1

omit [G.Aff] in
private lemma aug_apply (f) : aug G f = f - eps G f • 1 := rfl

omit [G.Aff] in
private lemma aug_one : aug G 1 = 0 := by simp [aug_apply]

private def U (l : D) := aug G * T G l

private lemma U_aug (l : D) (f) : U G l (aug G f) = aug G (T G l f) := by
  rw [U, Module.End.mul_apply]
  rw [aug_apply G f, map_sub, map_smul, T_one, map_sub, map_smul, map_smul, aug_one,
    smul_zero, smul_zero, sub_zero]

private lemma commute_U (l u : D) : Commute (U G l) (U G u) := by
  refine LinearMap.ext fun x => ?_
  change U G l (aug G (T G u x)) = U G u (aug G (T G l x))
  rw [U_aug, U_aug, ← Module.End.mul_apply (T G l), (commute_T G l u).eq]
  rfl

variable [IsAlgClosed K]

private lemma eigen_U (h : 𝟙 G ≠ 0) :
    ∃ (f : G.Func) (a : (D) → K), f ≠ 0 ∧ eps G f = 0 ∧ ∀ l, U G l f = a l • f := by
  obtain ⟨g,hg⟩ : ∃ g, aug G g ≠ 0 := by
    by_contra! hn
    apply h
    ext R _ i x
    apply eval_injective
    refine RingHom.ext fun f => ?_
    have he := hn f
    rw [aug_apply, sub_eq_zero, ← Algebra.algebraMap_eq_smul_one] at he
    rw [he, eval_algebraMap, eval_algebraMap]
  obtain ⟨W,hfin,hW,hw⟩ := stable G g
  let P := W.map (aug G)
  have hp (l) : Set.MapsTo (U G l) P P := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨_, hw l hz, (U_aug G l z).symm⟩
  have hne : P ≠ ⊥ := by
    have mem : aug G g ∈ P := ⟨_,hW,rfl⟩
    intro he
    rw [he, Submodule.mem_bot] at mem
    exact hg mem
  obtain ⟨f,a,hf,hne',ha⟩ := joint_eigen_mem _ (commute_U G) P hp hne
  refine ⟨f,a,hne',?_,ha⟩
  obtain ⟨z,_,rfl⟩ := hf
  simp [aug_apply]

lemma exists_quasi_primitive (h : 𝟙 G ≠ 0) :
    ∃ (f : G.Func) (c : K), f ≠ 0 ∧ eps G f = 0 ∧
      delta G f = (1+c • f) ⊗ₜ[K] f + f ⊗ₜ[K] 1 := by
  obtain ⟨f,a,hne,he,ha⟩ := eigen_U G h
  have ht (l : D) : T G l f = a l • f + l f • 1 := by
    have := ha l
    rw [U, Module.End.mul_apply, aug_apply, eps_T] at this
    exact sub_eq_iff_eq_add.mp this
  obtain ⟨u,hu⟩ := Module.Projective.exists_dual_eq_one K hne
  let c := a u - u 1
  have hac (l : D) : a l = l (1+c • f) := by
    have heq : u (T G l f) = l (T G u f) := DFunLike.congr_fun (conv_comm G l u) f
    rw [ht, ht, hu, one_smul] at heq
    simp only [map_add, map_smul, hu, smul_eq_mul, mul_one] at heq ⊢
    unfold c
    linear_combination heq
  exact ⟨f,c,hne,he,cut_ext fun l => by rw [cut_delta, map_add, cut_tmul, cut_tmul, ht, hac]⟩

omit [IsAlgClosed K] in
lemma primitive_hom (f : G.Func) (hne : f ≠ 0) (he : eps G f = 0)
    (hd : delta G f = 1 ⊗ₜ[K] f + f ⊗ₜ[K] 1) : ∃ u : G ⟶ Ga K, u ≠ 0 := by
  have hadd {R : Type} [CommRing R] {i : K →+* R} (x y : G.pt i) :
      G.eval (x+y) f = G.eval x f + G.eval y f := by
    let := i.toAlgebra
    change G.evalPts (S := R) (x+y) f = G.evalPts x f + G.evalPts y f
    rw [← delta_add, AlgHom.comp_apply, hd]; simp [add_comm]
  let u : G ⟶ Ga K := {
    app := fun _ => {
      toFun := fun x => G.eval x f
      map_zero' := by rw [eval_zero, he, map_zero]
      map_add' := hadd
    }
    naturality := fun i w x => eval_map_apply i w x f
  }
  exact ⟨u, fun h => hne (func_ext fun {R} _ {i} x => by
    rw [map_zero]; exact congrArg (fun v => v.app i x) h)⟩

end AffCoalgebra

open AffCoalgebra in
lemma exists_character_aux {K : Type} [Field K] [IsAlgClosed K]
    (G : GS K) [G.Aff] (h : 𝟙 G ≠ 0) :
    (∃ u : G ⟶ Ga K, u ≠ 0) ∨ ∃ u : G ⟶ Gm K, u ≠ 0 := by
  obtain ⟨f,c,hne,he,hd⟩ := exists_quasi_primitive G h
  rcases eq_or_ne c 0 with rfl|hc
  · rw [zero_smul, add_zero] at hd
    exact .inl (primitive_hom G f hne he hd)
  · have hl : Like G (1 + c • f) := by
      refine ⟨by simp [he], ?_⟩
      rw [map_add, map_one, map_smul, hd, smul_add, tmul_add (1+c • f),
        add_tmul _ _ 1, smul_tmul', tmul_smul]
      exact (add_left_comm _ _ _).trans (add_comm _ _)
    exact .inr ⟨hl.hom, hl.hom_ne_zero (by simpa [hc] using hne)⟩

end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer
