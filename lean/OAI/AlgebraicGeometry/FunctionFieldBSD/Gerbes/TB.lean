module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Matrix
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Line

/-!
# Twisted bundles

Low level model with chosen discontinuous coordinates. `B : X.TB i` is
just the transport matrix for 0 → 1 on raw vectors indexed by i.
The twisted-bundle condition is `B.Charge g` (cocycle relative to the gerbe g).
Sections and morphisms are raw vectors and matrices satisfying
`B.Reg` and `B.Hom` (horizontality). They compose just by matrix multiplication.
-/

@[expose] public section
noncomputable section
open CategoryTheory OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.Scheme

structure TB (X : Scheme.{0}) (i : Type) [Fintype i] [DecidableEq i] where
  mat : Matrix i i X.R1
  equiv : mat.IsEquiv

namespace TB

open Matrix Function
variable {X Y Z : Scheme.{0}}
variable {i j k : Type} [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]
  [Fintype k] [DecidableEq k]

lemma ext {A B : X.TB i} (h : A.mat = B.mat) : A = B := by
  cases A; cases B; congr

variable (A : X.TB i) (B : X.TB j) (C : X.TB k)

instance : One (X.TB i) := ⟨⟨1,isEquiv_one⟩⟩

@[simp] lemma mat_one : (1 : X.TB i).mat = 1 := rfl

def pull (f : Y ⟶ X) : Y.TB i := ⟨A.mat.map f.r1, A.equiv.map _⟩

@[simp] lemma mat_pull (f : Y ⟶ X) : (A.pull f).mat = A.mat.map f.r1 := rfl

@[simp] lemma pull_one (f : Y ⟶ X) : (1 : X.TB i).pull f = 1 :=
  ext (rmap_one _)

@[simp] lemma pull_id : A.pull (𝟙 X) = A :=
  ext (by rw [mat_pull,r1_id,rmap_id])

lemma pull_comp (f : Z ⟶ Y) (g : Y ⟶ X) :
    A.pull (f ≫ g) = (A.pull g).pull f :=
  ext (by rw [mat_pull,mat_pull,mat_pull,Hom.r1_comp,rmap_comp])

def Charge (g : X.Gerb) : Prop :=
  A.mat.map X.e02 = g.mat • (A.mat.map X.e12 * A.mat.map X.e01)

abbrev Neutral := A.Charge 1

lemma neutral_iff :
    A.Neutral ↔ A.mat.map X.e02 = A.mat.map X.e12 * A.mat.map X.e01 := by
  rw [Neutral,Charge,map_one,one_smul]

@[simp] lemma neutral_one : (1 : X.TB i).Neutral := by
  rw [neutral_iff,mat_one,rmap_one,rmap_one,rmap_one,one_mul]

def Reg (s : i → X.R0) : Prop :=
  X.v1 ∘ s = A.mat *ᵥ (X.v0 ∘ s)

def Hom (F : Matrix j i X.R0) : Prop :=
  F.map X.v1 * A.mat = B.mat * F.map X.v0

structure Iso (F : Matrix j i X.R0) : Prop where
  hom : A.Hom B F
  equiv : F.IsEquiv

def Isomorphic : Prop := ∃ F, A.Iso B F

/-- A frame, as a matrix of sections (columns). -/
abbrev Frame (F : Matrix i i X.R0) : Prop := (1 : X.TB i).Iso A F

@[simp] lemma reg_zero : A.Reg 0 := by rw [Reg,vmap_zero,vmap_zero,mulVec_zero]

@[simp] lemma hom_zero : A.Hom B 0 := by rw [Hom,rmap_zero,rmap_zero,Matrix.zero_mul,Matrix.mul_zero]

@[simp] lemma hom_id : A.Hom A 1 := by rw [Hom,rmap_one,rmap_one,Matrix.one_mul,Matrix.mul_one]

@[simp] lemma iso_id : A.Iso A 1 := ⟨A.hom_id,isEquiv_one⟩

variable {A B C}

@[simp] lemma hom_one_matrix {A' : X.TB i} : A.Hom A' 1 ↔ A = A' :=
  ⟨fun h ↦ ext (by rwa [Hom,rmap_one,rmap_one,Matrix.one_mul,Matrix.mul_one] at h),
   by rintro rfl; exact A.hom_id⟩

variable {s t : i → X.R0} {F F' : Matrix j i X.R0} {G : Matrix k j X.R0}
variable {g : X.Gerb}

lemma Charge.eq (h : A.Charge g) :
    A.mat.map X.e02 = g.mat • (A.mat.map X.e12 * A.mat.map X.e01) := h

lemma Reg.eq (h : A.Reg s) : X.v1 ∘ s = A.mat *ᵥ (X.v0 ∘ s) := h

lemma Hom.eq (h : A.Hom B F) : F.map X.v1 * A.mat = B.mat * F.map X.v0 := h

lemma Charge.pull (h : A.Charge g) (f : Y ⟶ X) :
    (A.pull f).Charge (f.gerbMap g) := by
  rw [Charge,mat_pull,Hom.mat_gerbMap,← rmap_sq f.r2_e02,← rmap_sq f.r2_e12,
      ← rmap_sq f.r2_e01,h.eq,rmap_smul, Matrix.map_mul]

lemma Neutral.pull (h : A.Neutral) (f : Y ⟶ X) : (A.pull f).Neutral :=
  by simpa only [map_one] using Charge.pull h f

lemma Reg.pull (h : A.Reg s) (f : Y ⟶ X) : (A.pull f).Reg (f.r0 ∘ s) := by
  rw [Reg,mat_pull,← vmap_sq f.r1_v1,← vmap_sq f.r1_v0,h.eq,rmap_mulVec]

lemma Hom.pull (h : A.Hom B F) (f : Y ⟶ X) :
    (A.pull f).Hom (B.pull f) (F.map f.r0) := by
  rw [Hom,mat_pull,mat_pull,← rmap_sq f.r1_v1,← rmap_sq f.r1_v0,← Matrix.map_mul,h.eq,Matrix.map_mul]

lemma Iso.pull (h : A.Iso B F) (f : Y ⟶ X) :
    (A.pull f).Iso (B.pull f) (F.map f.r0) :=
  ⟨h.hom.pull f,h.equiv.map _⟩

lemma Frame.pull {D} (h : A.Frame D) (f : Y ⟶ X) :
    (A.pull f).Frame (D.map f.r0) := by
  simpa only [pull_one] using Iso.pull h f

lemma Isomorphic.pull (h : A.Isomorphic B) (f : Y ⟶ X) :
    (A.pull f).Isomorphic (B.pull f) :=
  let ⟨_,h⟩ := h; ⟨_,h.pull f⟩

lemma Hom.mulVec (h : A.Hom B F) (hs : A.Reg s) :
    B.Reg (F *ᵥ s) := by
  rw [Reg,rmap_mulVec,rmap_mulVec,hs.eq,mulVec_mulVec,mulVec_mulVec,h.eq]

lemma Hom.mul (hG : B.Hom C G) (hF : A.Hom B F) :
    A.Hom C (G * F) := by
  rw [Hom,Matrix.map_mul,Matrix.map_mul,Matrix.mul_assoc,hF.eq,
    ← Matrix.mul_assoc,hG.eq,Matrix.mul_assoc]

lemma Hom.reg_mulVec_iff' (h : A.Hom B F) (inj : Injective (F.map X.v1).mulVec) :
    B.Reg (F *ᵥ s) ↔ A.Reg s := by
  rw [Reg,rmap_mulVec,rmap_mulVec,mulVec_mulVec,← h.eq,← mulVec_mulVec,inj.eq_iff]
  rfl

lemma Hom.hom_mul_left_iff' (h : B.Hom C G) (inj : Injective (G.map X.v1).mulVec) :
    A.Hom C (G * F) ↔ A.Hom B F := by
  refine ⟨fun e ↦ ?_, h.mul⟩
  apply mul_left_cancel_of_injective inj
  rw [← Matrix.mul_assoc,← Matrix.map_mul,e.eq,Matrix.map_mul,
    ← Matrix.mul_assoc,← h.eq, Matrix.mul_assoc]

lemma Hom.hom_mul_right_iff (h : A.Hom B F) (surj : Function.Surjective F.mulVec) :
    A.Hom C (G * F) ↔ B.Hom C G := by
  refine ⟨fun e ↦ ?_, fun k ↦ k.mul h⟩
  apply mul_right_cancel_of_surjective (mulVec_surj_map surj X.v0)
  rw [Matrix.mul_assoc,← h.eq,← Matrix.mul_assoc,← Matrix.map_mul,e.eq,
    Matrix.map_mul,Matrix.mul_assoc]

lemma Iso.mul (hG : B.Iso C G) (hF : A.Iso B F) :
    A.Iso C (G * F) := ⟨hG.hom.mul hF.hom, hG.equiv.mul hF.equiv⟩

lemma Iso.reg_mulVec_iff (h : A.Iso B F) : B.Reg (F *ᵥ s) ↔ A.Reg s :=
  h.hom.reg_mulVec_iff' (h.equiv.map _).injective

lemma Iso.hom_mul_left_iff (h : B.Iso C G) : A.Hom C (G * F) ↔ A.Hom B F :=
  h.hom.hom_mul_left_iff' (h.equiv.map _).injective

lemma Iso.hom_mul_right_iff (h : A.Iso B F) : A.Hom C (G * F) ↔ B.Hom C G :=
  h.hom.hom_mul_right_iff h.equiv.surjective

lemma Iso.exists_inv (h : A.Iso B F) :
    ∃ G, B.Iso A G ∧ G * F = 1 ∧ F * G = 1 :=
  let ⟨G,a,b⟩ := h.equiv.exists_inv
  ⟨G,⟨h.hom_mul_left_iff.mp (by rw [b]; exact B.hom_id), .of_inverse F b a⟩,a,b⟩

lemma Iso.inv {A' : X.TB i} {H} (h : A.Iso A' H) : A'.Iso A H⁻¹ :=
  ⟨h.hom_mul_right_iff.mp (by rw [h.equiv.inv_mul]; exact A.hom_id),h.equiv.inv⟩

lemma Iso.isomorphic (h : A.Iso B F) : A.Isomorphic B := ⟨F,h⟩

@[refl, simp] lemma Isomorphic.refl (A : X.TB i) : A.Isomorphic A :=
  A.iso_id.isomorphic

lemma Isomorphic.of_eq {A' : X.TB i} (h : A = A') : A.Isomorphic A' :=
  h ▸ .refl A

@[symm] lemma Isomorphic.symm (h : A.Isomorphic B) : B.Isomorphic A :=
  let ⟨_,h⟩ := h; let ⟨_,k,_⟩ := h.exists_inv; k.isomorphic

lemma Isomorphic.trans (h : A.Isomorphic B) (k : B.Isomorphic C) : A.Isomorphic C :=
  let ⟨_,h⟩ := h; let ⟨_,k⟩ := k; (k.mul h).isomorphic

instance : Trans (Isomorphic (i := i) (X := X))
    (Isomorphic (i := j) (j := k) (X := X)) Isomorphic :=
  ⟨Isomorphic.trans⟩

lemma Charge.unique [Nonempty i] {g' : X.Gerb} (h : A.Charge g) (k : A.Charge g') :
    g = g' := by
  have e : g.mat • (1 : Matrix i i X.R2) = g'.mat • (1 : Matrix i i X.R2) := by
    apply ((A.equiv.map X.e12).mul (A.equiv.map X.e01)).mul_right_cancel
    rw [Matrix.smul_mul,Matrix.smul_mul,Matrix.one_mul,← h.eq,← k.eq]
  apply Gerb.ext
  let a := Classical.arbitrary i
  simpa using congrArg (fun M : Matrix i i X.R2 ↦ M a a) e

lemma Hom.map_eq {R : Type*} [CommRing R] (h : A.Hom B F) (f : X.R1 →+* R) :
    (F.map X.v1).map f * A.mat.map f = B.mat.map f * (F.map X.v0).map f := by
  rw [← Matrix.map_mul,h.eq,Matrix.map_mul]

lemma Hom.paste_eq (h : A.Hom B F) (c : X.R2) :
    (F.map X.v1).map X.e02 * (c • (A.mat.map X.e12 * A.mat.map X.e01)) =
    (c • (B.mat.map X.e12 * B.mat.map X.e01)) * (F.map X.v0).map X.e02 := by
  rw [Matrix.mul_smul,Matrix.smul_mul,rmap_sq X.e02_v1,← Matrix.mul_assoc,
    h.map_eq,Matrix.mul_assoc,rmap_sq X.e12_v0,h.map_eq,← Matrix.mul_assoc,rmap_sq X.e02_v0]

lemma Hom.charge_of_injective' (h : A.Hom B F)
    (inj : Injective ((F.map X.v1).map X.e12).mulVec) (hB : B.Charge g) : A.Charge g := by
  apply mul_left_cancel_of_injective inj
  rw [← rmap_sq X.e02_v1,h.map_eq,h.paste_eq,hB.eq]

lemma Hom.charge_of_surjective (h : A.Hom B F)
    (surj : Function.Surjective F.mulVec) (hA : A.Charge g) : B.Charge g := by
  apply mul_right_cancel_of_surjective (mulVec_surj_map (mulVec_surj_map surj X.v0) X.e02)
  rw [← h.map_eq,← h.paste_eq,hA.eq]

lemma Isomorphic.charge (h : A.Isomorphic B) (hA : A.Charge g) : B.Charge g :=
  let ⟨_,h⟩ := h
  h.hom.charge_of_surjective h.equiv.surjective hA

lemma Isomorphic.charge_iff (h : A.Isomorphic B) : A.Charge g ↔ B.Charge g :=
  ⟨h.charge,h.symm.charge⟩

lemma Isomorphic.neutral (h : A.Isomorphic B) (hA : A.Neutral) : B.Neutral :=
  h.charge hA

lemma Frame.neutral {D} (h : A.Frame D) : A.Neutral :=
  h.isomorphic.neutral neutral_one

lemma Reg.add (h : A.Reg s) (k : A.Reg t) : A.Reg (s + t) := by
  rw [Reg,vmap_add,vmap_add,mulVec_add,h.eq,k.eq]

lemma Reg.sub (h : A.Reg s) (k : A.Reg t) : A.Reg (s - t) := by
  rw [Reg,vmap_sub,vmap_sub,mulVec_sub,h.eq,k.eq]

lemma Reg.neg (h : A.Reg s) : A.Reg (-s) := by
  rw [Reg,vmap_neg,vmap_neg,mulVec_neg,h.eq]

lemma Reg.sum {ι : Type*} {u : Finset ι} {f : ι → i → X.R0}
    (h : ∀ a ∈ u, A.Reg (f a)) : A.Reg (∑ a ∈ u, f a) := by
  exact Finset.sum_induction _ A.Reg (fun _ _ ↦ Reg.add) A.reg_zero h

lemma Hom.add (h : A.Hom B F) (k : A.Hom B F') : A.Hom B (F + F') := by
  rw [Hom,rmap_add,rmap_add,Matrix.add_mul, Matrix.mul_add,h.eq,k.eq]

lemma Hom.sub (h : A.Hom B F) (k : A.Hom B F') : A.Hom B (F - F') := by
  rw [Hom,rmap_sub,rmap_sub,Matrix.sub_mul, Matrix.mul_sub,h.eq,k.eq]

lemma Hom.neg (h : A.Hom B F) : A.Hom B (-F) := by
  rw [Hom,rmap_neg,rmap_neg,Matrix.neg_mul, Matrix.mul_neg,h.eq]

lemma Hom.sum {ι : Type*} {u : Finset ι} {f : ι → Matrix j i X.R0}
    (h : ∀ a ∈ u, A.Hom B (f a)) : A.Hom B (∑ a ∈ u, f a) := by
  exact Finset.sum_induction _ (A.Hom B) (fun _ _ ↦ Hom.add) (A.hom_zero B) h

lemma Reg.smul_reg (h : A.Reg s) {c} (hc : X.v1 c = X.v0 c) : A.Reg (c • s) := by
  rw [Reg,vmap_smul,vmap_smul,mulVec_smul,h.eq,hc]

lemma Hom.smul_reg (h : A.Hom B F) {c} (hc : X.v1 c = X.v0 c) : A.Hom B (c • F) := by
  rw [Hom,rmap_smul,rmap_smul,Matrix.mul_smul,Matrix.smul_mul,h.eq,hc]

section
variable {R : Type} [CommRing R] (f : X ⟶ Sp R)

lemma Reg.smul (h : A.Reg s) (c : R) : letI := f.algR0; A.Reg (c • s) :=
  h.smul_reg (f.v_spR0 c)

lemma Hom.smul (h : A.Hom B F) (c : R) : letI := f.algR0; A.Hom B (c • F) :=
  h.smul_reg (f.v_spR0 c)

def sec (A : X.TB i) (f : X ⟶ Sp R) : letI := f.algR0; Submodule R (i → X.R0) := by
  letI := f.algR0
  exact {
    carrier := {s | A.Reg s}
    zero_mem' := A.reg_zero
    add_mem' := Reg.add
    smul_mem' := fun c _ h ↦ Reg.smul f h c
  }

@[simp] lemma mem_sec : s ∈ A.sec f ↔ A.Reg s := .rfl

def homSpace (A : X.TB i) (B : X.TB j) (f : X ⟶ Sp R) :
    letI := f.algR0; Submodule R (Matrix j i X.R0) := by
  letI := f.algR0
  exact {
    carrier := {F | A.Hom B F}
    zero_mem' := A.hom_zero B
    add_mem' := Hom.add
    smul_mem' := fun c _ h ↦ Hom.smul f h c
  }

@[simp] lemma mem_homSpace : F ∈ A.homSpace B f ↔ A.Hom B F := .rfl

def Hom.sec (h : A.Hom B F) : A.sec f →ₗ[R] B.sec f := by
  letI := f.algR0
  exact (F.mulVecLin.restrictScalars R).restrict (fun _ ↦ h.mulVec)

@[simp] lemma Hom.sec_apply (h : A.Hom B F) (x : A.sec f) :
    (h.sec f x).val = F *ᵥ x.val := rfl

def Iso.sec (h : A.Iso B F) : A.sec f ≃ₗ[R] B.sec f :=
  LinearEquiv.ofBijective (h.hom.sec f) (by
    refine ⟨fun x y e ↦ Subtype.ext (h.equiv.injective (congrArg Subtype.val e)), ?_⟩
    rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := h.equiv.surjective y
    exact ⟨⟨x,h.reg_mulVec_iff.mp hy⟩,rfl⟩)

@[simp] lemma Iso.sec_apply (h : A.Iso B F) (x : A.sec f) :
    (h.sec f x).val = F *ᵥ x.val := rfl

lemma Isomorphic.sec (h : A.Isomorphic B) : Nonempty (A.sec f ≃ₗ[R] B.sec f) :=
  let ⟨_,h⟩ := h; ⟨h.sec f⟩

end

lemma reg_one : (1 : X.TB i).Reg s ↔ ∀ a, X.v1 (s a) = X.v0 (s a) := by
  rw [Reg,mat_one,one_mulVec]
  exact funext_iff

lemma reg_one_iff : (1 : X.TB i).Reg s ↔ ∃ u, X.gammaR0 ∘ u = s := by
  rw [reg_one]
  constructor
  · intro h
    choose u hu using fun a ↦ X.v_eq_iff.mp (h a)
    exact ⟨u,funext hu⟩
  · rintro ⟨u,rfl⟩ a; exact X.v_gammaR0 _

lemma hom_from_one :
    (1 : X.TB i).Hom B F ↔ F.map X.v1 = B.mat * F.map X.v0 := by
  rw [Hom,mat_one,Matrix.mul_one]

lemma hom_from_one_col :
    (1 : X.TB i).Hom B F ↔ ∀ a, B.Reg (F.col a) := by
  rw [hom_from_one, ← Matrix.ext_iff]
  simp only [Reg,funext_iff]
  exact forall_comm

lemma hom_one_one :
    (1 : X.TB i).Hom (1 : X.TB j) F ↔ ∃ H : Matrix j i Γ(X,⊤), H.map X.gammaR0 = F := by
  rw [hom_from_one_col]
  constructor
  · intro h
    choose v hv using fun a ↦ reg_one_iff.mp (h a)
    exact ⟨.of fun b a ↦ v a b, Matrix.ext fun b a ↦ congrFun (hv a) b⟩
  · rintro ⟨H,rfl⟩ a
    exact reg_one_iff.mpr ⟨H.col a,rfl⟩

lemma iso_one_one : (1 : X.TB i).Iso (1 : X.TB j) F ↔
    ∃ H : Matrix j i Γ(X,⊤), H.IsEquiv ∧ H.map X.gammaR0 = F := by
  constructor
  · intro h
    obtain ⟨H,rfl⟩ := hom_one_one.mp h.hom
    obtain ⟨G,hG,e,d⟩ := h.exists_inv
    obtain ⟨H',rfl⟩ := hom_one_one.mp hG.hom
    exact ⟨H,.of_inverse H'
      (Matrix.map_injective X.gammaR0_injective (by beta_reduce; rw [Matrix.map_mul,rmap_one,e]))
      (Matrix.map_injective X.gammaR0_injective (by beta_reduce; rw [Matrix.map_mul,rmap_one,d])),rfl⟩
  · rintro ⟨H,h,rfl⟩
    exact ⟨hom_one_one.mpr ⟨_,rfl⟩,h.map _⟩

lemma Frame.reg_iff {D} (h : A.Frame D) : A.Reg s ↔ ∃ u, D *ᵥ (X.gammaR0 ∘ u) = s := by
  obtain ⟨s,rfl⟩ := h.equiv.surjective s
  simp only [h.reg_mulVec_iff,reg_one_iff,h.equiv.injective.eq_iff]

lemma Iso.unique_target {B' : X.TB j} (h : A.Iso B F) (k : A.Hom B' F) : B = B' :=
  ext ((h.equiv.map X.v0).mul_right_cancel (h.hom.eq.symm.trans k.eq))

lemma exists_gauge (A : X.TB i) (hF : F.IsEquiv) :
    ∃ B, A.Iso B F := by
  obtain ⟨H,a,b⟩ := (hF.map X.v0).exists_inv
  refine ⟨⟨_,((hF.map X.v1).mul A.equiv).mul (.of_inverse _ b a)⟩,?_,hF⟩
  unfold Hom
  exact (show F.map X.v1 * A.mat = F.map X.v1 * A.mat * H * F.map X.v0 by
    rw [Matrix.mul_assoc,a,Matrix.mul_one])

/-- Change coordinates so F is an iso. -/
def gauge (A : X.TB i) (hF : F.IsEquiv) : X.TB j :=
  (A.exists_gauge hF).choose

lemma iso_gauge (A : X.TB i) (hF : F.IsEquiv) : A.Iso (A.gauge hF) F :=
  (A.exists_gauge hF).choose_spec

lemma gauge_eq_iff (hF : F.IsEquiv) : A.gauge hF = B ↔ A.Hom B F :=
  ⟨by rintro rfl; exact (A.iso_gauge hF).hom, (A.iso_gauge hF).unique_target⟩

lemma gauge_mul (hG : G.IsEquiv) (hF : F.IsEquiv) :
    A.gauge (hG.mul hF) = (A.gauge hF).gauge hG :=
  (gauge_eq_iff _).mpr ((iso_gauge _ _).hom.mul (A.iso_gauge _).hom)

@[simp] lemma gauge_one (A : X.TB i) : A.gauge isEquiv_one = A :=
  (gauge_eq_iff _).mpr A.hom_id

@[simp] lemma pull_gauge (A : X.TB i) (hF : F.IsEquiv) (f : Y ⟶ X) :
    (A.gauge hF).pull f = (A.pull f).gauge (hF.map f.r0) :=
  ((A.iso_gauge hF).pull f).unique_target (iso_gauge _ _).hom

lemma Charge.gauge (h : A.Charge g) (hF : F.IsEquiv) : (A.gauge hF).Charge g :=
  (A.iso_gauge hF).isomorphic.charge h

lemma Neutral.gauge (h : A.Neutral) (hF : F.IsEquiv) : (A.gauge hF).Neutral :=
  Charge.gauge h hF

lemma mat_gauge (A : X.TB i) {H : Matrix i i X.R0} (h : H.IsEquiv) :
    (A.gauge h).mat = H.map X.v1 * A.mat * (H.map X.v0)⁻¹ := by
  rw [(A.iso_gauge h).hom.eq,Matrix.mul_assoc,(h.map _).mul_inv,Matrix.mul_one]

end TB
end AlgebraicGeometry.Scheme
