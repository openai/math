module

public import OAI.NumberTheory.Transcendence.PeriodRelations.GoodReduction.Contraction


@[expose] public section
noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry Module Function
open scoped TensorProduct

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly.Hopf

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodRelations OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass OAI.NumberTheory.Transcendence.PeriodRelations.GoodReduction

universe u

variable {k E : Type} [Field k] [Field E] {H : Coh.{u} k E}
variable {A B : AGp (Sp k)}

structure Theory (H : Coh.{u} k E) : Prop extends H.Law (fun _ => True) where
  h0 {A : AGp (Sp k)} (a : A.Good) : Bijective (fun r : E => r • H.one A.alg)
  neg {A : AGp (Sp k)} (a : A.Good) {i : ℤ} (hi : i < 0) : Subsingleton (H.g A.alg i)
  van_trivial {i : ℤ} (hi : 0 < i) : Subsingleton (H.g (AGp.trivialGp (Sp k)).alg i)
  kunneth {A : AGp (Sp k)} (a : A.Good) : Bijective (H.cross (A.fst A).alg (A.snd A).alg)


namespace Theory

variable (T : Theory H) (a : A.Good)

def act (f : A ⟶ B) : H.Total B.alg →ₐ[E] H.Total A.alg :=
  T.toLaw.pullTotalHom trivial trivial f.alg

lemma act_grade (f : A ⟶ B) {i : ℤ} {x} (hx : x ∈ grade H B.alg i) :
    T.act f x ∈ grade H A.alg i :=
  gr_pull f.alg hx

lemma act_id (x : H.Total A.alg) : T.act (𝟙 _) x = x := by
  change H.pullTotal _ _ = _
  rw [AGp.id_alg, T.toLaw.pullTotal_id trivial]
  rfl

lemma act_act {C : AGp (Sp k)} (f : A ⟶ B) (g : B ⟶ C) (x : H.Total C.alg) :
    T.act f (T.act g x) = T.act (f ≫ g) x := by
  symm
  change H.pullTotal _ _ = _
  rw [AGp.comp_alg, T.toLaw.pullTotal_comp trivial trivial trivial]
  rfl

lemma act_zero {i : ℤ} (hi : 0 < i) {x} (hx : x ∈ grade H B.alg i) :
    T.act (0 : A ⟶ B) x = 0 := by
  rw [show (0 : A ⟶ B) = (0 : A ⟶ AGp.trivialGp (Sp k)) ≫ 0 by simp, ← T.act_act]
  obtain ⟨y, hy⟩ := T.act_grade (0 : AGp.trivialGp (Sp k) ⟶ B) hx
  have := T.van_trivial hi
  rw [← hy, Subsingleton.elim y 0, map_zero, map_zero]

section

include T a

lemma deg0 {x} (hx : x ∈ grade H A.alg 0) : ∃ r : E, x = r • (1 : H.Total A.alg) := by
  obtain ⟨x,rfl⟩ := hx
  obtain ⟨r,rfl⟩ := (T.h0 a).2 x
  exact ⟨r,by simp⟩

lemma van_neg {i : ℤ} (hi : i < 0) {x} (hx : x ∈ grade H A.alg i) : x = 0 := by
  obtain ⟨x,rfl⟩ := hx
  have := T.neg a hi
  rw [Subsingleton.elim x 0, map_zero]

end

local notation "R" => H.Total A.alg
local notation "R₂" => H.Total (AGp.alg (A.prod A))
local notation "gr" => grade H A.alg
local notation "gr₂" => grade H (AGp.alg (A.prod A))
local notation "F" => T.act (A.fst A)
local notation "G" => T.act (A.snd A)
local notation "L" => T.act (A.inl A)
local notation "J" => T.act (A.inr A)
local notation "Δ" => T.act (AGp.copair (𝟙 A) (𝟙 A))

variable {m n i j p : ℤ}

lemma l_delta (x : R) : L (Δ x) = x := by rw [act_act, AGp.inl_copair, act_id]
lemma j_delta (x : R) : J (Δ x) = x := by rw [act_act, AGp.inr_copair, act_id]

lemma f_mem {x} (hx : x ∈ gr i) : F x ∈ gr₂ i := T.act_grade _ hx
lemma g_mem {x} (hx : x ∈ gr i) : G x ∈ gr₂ i := T.act_grade _ hx

include T a in
def kunn : R ⊗[E] R ≃ₗ[E] R₂ :=
  .ofBijective _ (T.kunneth a)

lemma kunn_tmul (x y : R) : T.kunn a (x ⊗ₜ y) = F x * G y := rfl

include a in
@[elab_as_elim] lemma cross_ind {P : R₂ → Prop} {z} (hz : z ∈ gr₂ m)
    (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (fst : ∀ x ∈ gr m, 0 < m → P (F x))
    (snd : ∀ y ∈ gr m, P (G y))
    (cross : ∀ i j : ℤ, 0 < i → 0 < j → i+j=m →
      ∀ x ∈ gr i, ∀ y ∈ gr j, P (F x * G y)) : P z := by
  have pure (i j : ℤ) (e : i+j=m) (x : R) (hx : x ∈ gr i) (y : R) (hy : y ∈ gr j) :
      P (F x * G y) := by
    rcases lt_trichotomy i 0 with hi|rfl|hi
    · rwa [T.van_neg a hi hx, map_zero, zero_mul]
    · obtain ⟨s,rfl⟩ := T.deg0 a hx
      rw [zero_add] at e; subst j
      rw [map_smul, map_one, smul_mul_assoc, one_mul, ← map_smul]
      exact snd _ ((gr m).smul_mem s hy)
    rcases lt_trichotomy j 0 with hj|rfl|hj
    · rwa [T.van_neg a hj hy, map_zero, mul_zero]
    · obtain ⟨s,rfl⟩ := T.deg0 a hy
      rw [add_zero] at e; subst i
      rw [map_smul, map_one, mul_smul_comm, mul_one, ← map_smul]
      exact fst _ ((gr m).smul_mem s hx) hi
    exact cross i j hi hj e x hx y hy
  rw [← gr_incl_proj hz]
  clear hz
  obtain ⟨z,rfl⟩ := (T.kunn a).surjective z
  induction z using TensorProduct.inductionOn with
  | add _ _ hx hy => simpa only [map_add] using add _ _ hx hy
  | tmul x y =>
    rw [kunn_tmul]
    induction x using Coh.Total.induction with
    | zero => simpa
    | add _ _ h g => simpa only [map_add, add_mul] using add _ _ h g
    | incl i x =>
      induction y using Coh.Total.induction with
      | zero => simpa
      | add _ _ h g => simpa only [map_add, mul_add] using add _ _ h g
      | incl j y =>
        have hx : H.incl A.alg i x ∈ gr i := ⟨_,rfl⟩
        have hy : H.incl A.alg j y ∈ gr j := ⟨_,rfl⟩
        have hz := gr_mul (T.f_mem hx) (T.g_mem hy)
        by_cases e : i+j=m
        · subst m
          rw [gr_incl_proj hz]
          exact pure i j rfl _ hx _ hy
        rwa [gr_proj_ne hz e, map_zero]

lemma l_f (x : R) : L (F x) = x := by rw [act_act, AGp.inl_fst, act_id]
lemma j_g (x : R) : J (G x) = x := by rw [act_act, AGp.inr_snd, act_id]
lemma l_g (hi : 0 < i) {x} (hx : x ∈ gr i) : L (G x) = 0 := by
  rw [act_act, AGp.inl_snd]
  exact T.act_zero hi hx
lemma j_f (hi : 0 < i) {x} (hx : x ∈ gr i) : J (F x) = 0 := by
  rw [act_act, AGp.inr_fst]
  exact T.act_zero hi hx

def slice (p : ℤ) : Dual E (H.g A.alg p) →ₗ[E] R₂ →ₗ[E] R :=
  (((LinearMap.rTensorHom R ∘ₗ LinearMap.lcomp E E (H.proj A.alg p)).compr₂
    (TensorProduct.lid E R).toLinearMap).compl₂ (T.kunn a).symm.toLinearMap)

def contract (p : ℤ) : Dual E (H.g A.alg p) →ₗ[E] R →ₗ[E] R :=
  (T.slice a p).compl₂ (Δ).toLinearMap

variable (v : Dual E (H.g A.alg p))

local notation "D" => T.slice a p v
local notation "π" => H.proj A.alg p

lemma slice_cross (x y : R) : D (F x * G y) = v (π x) • y := by
  rw [← kunn_tmul]
  let t := LinearMap.rTensor R (v ∘ₗ π)
  change TensorProduct.lid E R (t ((T.kunn a).symm (T.kunn a _))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

lemma slice_f (x : R) : D (F x) = v (π x) • 1 := by
  simpa only [map_one,mul_one] using T.slice_cross a v x 1

lemma slice_g (hp : 0 < p) (x : R) : D (G x) = 0 := by
  simpa [gr_proj_ne (X := A.alg) (H := H) gr_one hp.ne] using T.slice_cross a v 1 x

lemma slice_right (z : R₂) (x : R) : D (z * G x) = D z * x := by
  obtain ⟨z,rfl⟩ := (T.kunn a).surjective z
  induction z using TensorProduct.inductionOn with
  | add _ _ h g => simp only [map_add, add_mul, h, g]
  | tmul => rw [kunn_tmul, slice_cross, mul_assoc, ← map_mul, slice_cross, smul_mul_assoc]

lemma contract_grade (hp : 0 < p) {x} (hx : x ∈ gr i) :
    T.contract a p v x ∈ gr (i-p) := by
  suffices ∀ z ∈ gr₂ i, D z ∈ gr (i-p) from this (Δ x) (T.act_grade _ hx)
  intro z hz
  refine T.cross_ind a hz (by simp) ?_ ?_ ?_ ?_
  · intro _ _ h g; rw [map_add]; exact add_mem h g
  · intro y hy _
    rw [slice_f]
    by_cases h : i = p
    · rw [h, sub_self]; exact Submodule.smul_mem _ _ gr_one
    simp [gr_proj_ne hy h]
  · intro y _; rw [T.slice_g a v hp]; exact zero_mem _
  · intro r s _ _ e x hx y hy
    rw [slice_cross]
    by_cases h : r = p
    · rw [show i-p=s by omega]; exact Submodule.smul_mem _ _ hy
    simp [gr_proj_ne hx h]

lemma contract_eval (hp : 0 < p) {x} (hx : x ∈ gr p) :
    T.contract a p v x = v (π x) • 1 := by
  have h (z) (hz : z ∈ gr₂ p) : D z = v (π (L z)) • 1 := by
    refine T.cross_ind a hz (by simp) ?_ ?_ ?_ ?_
    · intro _ _ h g; rw [map_add, h, g, ← add_smul, map_add, map_add, map_add]
    · intro y _ _; rw [slice_f, l_f]
    · intro y hy; simp [T.slice_g a v hp, T.l_g hp hy]
    · intro r s _ hs e x hx y hy
      simp [slice_cross, T.l_g hs hy, gr_proj_ne hx (show r ≠ p by omega)]
  change D (Δ x) = _
  rw [h _ (T.act_grade _ hx), l_delta]

structure Prim : Prop where
  pos : 0 < p
  van {i j : ℤ} (hi : 0 < i) (hj : 0 < j) {x y} (hx : x ∈ gr i) (hy : y ∈ gr j) :
    v (π (x*y)) = 0

variable (hv : Prim v)
include hv

lemma slice_left (hi : 0 < i) {x} (hx : x ∈ gr i) {z} (hz : z ∈ gr₂ j) :
    D (F x * z) = v (π x) • J z := by
  refine T.cross_ind a hz (by simp) ?_ ?_ ?_ ?_
  · intro _ _ h g; rw [mul_add, map_add, h, g, map_add, smul_add]
  · intro y hy hj
    rw [← map_mul, slice_f, hv.van hi hj hx hy, T.j_f hj hy, zero_smul, smul_zero]
  · intro y _; rw [slice_cross, j_g]
  · intro r s hr _ _ y hy _ _
    rw [← mul_assoc, ← map_mul, slice_cross, hv.van hi hr hx hy,
      map_mul, T.j_f hr hy, zero_mul, smul_zero, zero_smul]

lemma slice_mul {z w} (hz : z ∈ gr₂ i) (hw : w ∈ gr₂ j) :
    D (z*w) = D z * J w + ((i*j).negOnePow : ℤ) • (D w * J z) := by
  refine T.cross_ind a hz (by simp) ?_ ?_ ?_ ?_
  · intro _ _ h g
    rw [add_mul, map_add, h, g, map_add, map_add, add_mul, mul_add, smul_add, add_add_add_comm]
  · intro x hx hi
    rw [T.slice_left a v hv hi hx hw, slice_f, T.j_f hi hx,
      mul_zero, smul_zero, add_zero, smul_mul_assoc, one_mul]
  · intro x hx
    rw [gr_comm (T.g_mem hx) hw, map_zsmul, slice_right, j_g,
      T.slice_g a v hv.pos, zero_mul, zero_add]
  · intro r s hr _ _ x hx y hy
    rw [mul_assoc, T.slice_left a v hv hr hx (gr_mul (T.g_mem hy) hw), map_mul, j_g,
      slice_cross, map_mul, T.j_f hr hx, zero_mul, mul_zero, smul_zero, add_zero, smul_mul_assoc]

/-- Contraction by a primitive functional satisfies the graded Leibniz rule. -/
lemma contract_mul {x y} (hx : x ∈ gr i) (hy : y ∈ gr j) :
    T.contract a p v (x*y) =
      T.contract a p v x * y + ((i*j).negOnePow : ℤ) • (T.contract a p v y * x) := by
  have hz : Δ x ∈ gr₂ i := T.act_grade _ hx
  have hw : Δ y ∈ gr₂ j := T.act_grade _ hy
  change D (Δ _) = _
  rw [map_mul, T.slice_mul a v hv hz hw, j_delta, j_delta]
  rfl


lemma contract_mul' {x} (hx : x ∈ gr i) (y) :
    T.contract a p v (x*y) =
      T.contract a p v x * y + ((i*p).negOnePow : ℤ) • (x * T.contract a p v y) := by
  induction y using Coh.Total.induction with
  | zero => simp
  | add _ _ h g => rw [mul_add, map_add, h, g, add_add_add_comm, map_add, mul_add, mul_add,
      smul_add]
  | incl j y =>
    have hy : H.incl _ _ y ∈ gr j := ⟨_,rfl⟩
    rw [T.contract_mul a v hv hx hy,
      gr_comm hx (T.contract_grade a v hv.pos hy),
      smul_smul, ← Units.val_mul, ← Int.negOnePow_add,
      show i*p + i*(j-p) = i*j by ring]

end Theory

end OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly.Hopf
