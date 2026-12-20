module

public import OAI.NumberTheory.BSD.RADCOM.EC.C11.Twist

/-!
Scalar evaluations at torsion. Codes are images of sections. See
`CodeFacts` for dimension, detection and interpolation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11EC

open CategoryTheory AG AG.Space

variable {I J K : Type} {X Y : Space KB} {R : LR KB}

def evalT : M.Fn →ₐ[KB] (Γ → KB) :=
  AlgHom.pi fun x => Fn.eval (torpt x)

def evalTs : (mp I).Fn →ₐ[KB] ((I → Γ) → KB) :=
  AlgHom.pi fun a => Fn.eval (torspt a)

lemma evalT_apply (s : M.Fn) (x : Γ) :
    evalT s x = s (torpt x) := rfl

lemma evalTs_apply (s : (mp I).Fn) (x : I → Γ) :
    evalTs s x = s (torspt x) := rfl

lemma evalT_stepM (s : M.Fn) (b : Γ) (n : ℤ) :
    evalT ((stepM b n).comap s) = fun x => evalT s (b+n • x) := by
  funext x; simp [evalT_apply, stepM_torpt]

lemma evalT_path (s : (mp I).Fn) (a : I → Γ) (w : I → ℤ) :
    evalT ((path a w).comap s) = evalTs s ∘ pathT a w := by
  funext x; simp [evalT_apply, path_torpt, evalTs_apply]

lemma evalTs_row [Fintype I] (s : M.Fn) (b : Γ) (v : I → ℤ) :
    evalTs ((row b v).comap s) = evalT s ∘ rowT b v := by
  funext x; simp [evalTs_apply, row_torspt, evalT_apply]

lemma evalTs_aff [Fintype J] (s : (mp I).Fn) (a : I → Γ) (A : Matrix I J ℤ) :
    evalTs ((aff a A).comap s) = evalTs s ∘ affT a A := by
  funext x; simp [evalTs_apply, aff_torspt]

lemma evalTs_rename (s : (mp I).Fn) (f : I → J) :
    evalTs ((rename f).comap s) = fun x => evalTs s (x ∘ f) := rfl

/-- Constant evaluation of an actual section when the pulled line is normalized. -/
lemma comap_const {L : Line X} (x : pt KB ⟶ X) (h : L.pull x = 0)
    {s : X.Fn} (hs : s ∈ L.sects) :
    (Y.toPt ≫ x).comap s = algebraMap KB Y.Fn (s (value x)) := by
  have hx := L.comap_mem x hs
  rw [h, Line.mem_zero] at hx
  apply Fn.ext
  intro R _
  exact hx ⟨.one (R := testKB) (T := R) (Algebra.ofId KB R), fun _ => ()⟩

lemma IsTwist.comap_tor {L : Line M} {d : ℤ} (h : IsTwist L d)
    {s : M.Fn} (hs : s ∈ L.sects) (x : Γ) :
    (tor x).comap s = algebraMap KB X.Fn (evalT s x) := by
  rw [evalT_apply, ← value_tor]
  exact comap_const (tor x) (h.pull_tor x) hs

lemma IsMat.comap_tors [Fintype I] {L : Line (mp I)} {T : Matrix I I ℤ}
    (h : IsMat L T) {s : (mp I).Fn} (hs : s ∈ L.sects) (x : I → Γ) :
    (tors x).comap s = algebraMap KB X.Fn (evalTs s x) := by
  rw [evalTs_apply, ← value_tors]
  exact comap_const (tors x) (h.pull_tors x) hs

def code (L : Line M) : Submodule KB (Γ → KB) :=
  (L.sects.restrictScalars KB).map evalT.toLinearMap

section

variable {L L' : Line M} {u v : Γ → KB}

lemma mem_code : u ∈ code L ↔ ∃ s ∈ L.sects, evalT s = u := Iff.rfl

lemma evalT_mem {s : M.Fn} (h : s ∈ L.sects) : evalT s ∈ code L := ⟨s,h,rfl⟩

lemma code_one : (1 : Γ → KB) ∈ code 0 :=
  ⟨_,Line.one_mem,map_one evalT⟩

lemma code_const (c : KB) : (fun _ : Γ => c) ∈ code 0 := by
  have h := (code 0).smul_mem c (code_one)
  rwa [show c • (1 : Γ → KB) = fun _ => c by ext; simp] at h

lemma code_mul (h : u ∈ code L) (h' : v ∈ code L') :
    u*v ∈ code (L+L') := by
  obtain ⟨s,hs,rfl⟩ := mem_code.mp h
  obtain ⟨t,ht,rfl⟩ := mem_code.mp h'
  exact ⟨_,Line.mul_mem hs ht,map_mul evalT _ _⟩

lemma code_pow (h : u ∈ code L) (n : ℕ) :
    u^n ∈ code (n • L) := by
  obtain ⟨s,hs,rfl⟩ := mem_code.mp h
  exact ⟨_,Line.pow_mem hs _,map_pow evalT _ _⟩

lemma code_prod {ι : Type*} (S : Finset ι) (L : ι → Line M) {u : ι → Γ → KB}
    (h : ∀ i ∈ S, u i ∈ code (L i)) :
    ∏ i ∈ S, u i ∈ code (∑ i ∈ S, L i) := by
  classical
  induction S using Finset.induction with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact code_one
  | @insert i S hn ih =>
    simp only [Finset.forall_mem_insert] at h
    rw [Finset.prod_insert hn, Finset.sum_insert hn]
    exact code_mul h.1 (ih h.2)

def evalTLin (L : Line M) : L.sects →ₗ[KB] code L where
  toFun s := ⟨evalT s.val, evalT_mem s.property⟩
  map_add' s t := Subtype.ext (map_add evalT s.val t.val)
  map_smul' c s := Subtype.ext (map_smul evalT c s.val)

lemma evalTLin_surjective (L : Line M) : Function.Surjective (evalTLin L) := by
  rintro ⟨u,s,h,rfl⟩
  exact ⟨⟨s,h⟩, rfl⟩

end


def codeP (L : Line (mp I)) : Submodule KB ((I → Γ) → KB) :=
  (L.sects.restrictScalars KB).map evalTs.toLinearMap

section

variable {L L' : Line (mp I)} {u v : (I → Γ) → KB}

lemma mem_codeP : u ∈ codeP L ↔ ∃ s ∈ L.sects, evalTs s = u := Iff.rfl

lemma evalTs_mem {s : (mp I).Fn} (h : s ∈ L.sects) : evalTs s ∈ codeP L := ⟨s,h,rfl⟩

lemma codeP_one : (1 : (I → Γ) → KB) ∈ codeP 0 :=
  ⟨_,Line.one_mem,map_one evalTs⟩

lemma codeP_const (c : KB) : (fun _ : (I → Γ) => c) ∈ codeP 0 := by
  have h := (codeP 0).smul_mem c (codeP_one (I := I))
  rwa [show c • (1 : (I → Γ) → KB) = fun _ => c by ext; simp] at h

lemma codeP_mul (h : u ∈ codeP L) (h' : v ∈ codeP L') :
    u*v ∈ codeP (L+L') := by
  obtain ⟨s,hs,rfl⟩ := mem_codeP.mp h
  obtain ⟨t,ht,rfl⟩ := mem_codeP.mp h'
  exact ⟨_,Line.mul_mem hs ht,map_mul evalTs _ _⟩

lemma codeP_pow (h : u ∈ codeP L) (n : ℕ) :
    u^n ∈ codeP (n • L) := by
  obtain ⟨s,hs,rfl⟩ := mem_codeP.mp h
  exact ⟨_,Line.pow_mem hs _,map_pow evalTs _ _⟩

lemma codeP_prod {ι : Type*} (S : Finset ι) (L : ι → Line (mp I)) {u : ι → (I → Γ) → KB}
    (h : ∀ i ∈ S, u i ∈ codeP (L i)) :
    ∏ i ∈ S, u i ∈ codeP (∑ i ∈ S, L i) := by
  classical
  induction S using Finset.induction with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact codeP_one
  | @insert i S hn ih =>
    simp only [Finset.forall_mem_insert] at h
    rw [Finset.prod_insert hn, Finset.sum_insert hn]
    exact codeP_mul h.1 (ih h.2)

def evalTsLin (L : Line (mp I)) : L.sects →ₗ[KB] codeP L where
  toFun s := ⟨evalTs s.val, evalTs_mem s.property⟩
  map_add' s t := Subtype.ext (map_add evalTs s.val t.val)
  map_smul' c s := Subtype.ext (map_smul evalTs c s.val)

lemma evalTsLin_surjective (L : Line (mp I)) : Function.Surjective (evalTsLin L) := by
  rintro ⟨u,s,h,rfl⟩
  exact ⟨⟨s,h⟩, rfl⟩

end

lemma code_stepM {L : Line M} {u} (h : u ∈ code L) (b : Γ) (n : ℤ) :
    (fun x => u (b+n • x)) ∈ code (L.pull (stepM b n)) := by
  obtain ⟨s,hs,rfl⟩ := mem_code.mp h
  exact ⟨_,L.comap_mem (stepM b n) hs,evalT_stepM ..⟩

lemma codeP_path {L : Line (mp I)} {u} (h : u ∈ codeP L) (a : I → Γ) (w : I → ℤ) :
    u ∘ pathT a w ∈ code (L.pull (path a w)) := by
  obtain ⟨s,hs,rfl⟩ := mem_codeP.mp h
  exact ⟨_,L.comap_mem (path a w) hs,evalT_path ..⟩

lemma code_row [Fintype I] {L : Line M} {u} (h : u ∈ code L) (b : Γ) (v : I → ℤ) :
    u ∘ rowT b v ∈ codeP (L.pull (row b v)) := by
  obtain ⟨s,hs,rfl⟩ := mem_code.mp h
  exact ⟨_,L.comap_mem (row b v) hs,evalTs_row ..⟩

lemma codeP_aff [Fintype J] {L : Line (mp I)} {u} (h : u ∈ codeP L)
    (a : I → Γ) (A : Matrix I J ℤ) :
    u ∘ affT a A ∈ codeP (L.pull (aff a A)) := by
  obtain ⟨s,hs,rfl⟩ := mem_codeP.mp h
  exact ⟨_,L.comap_mem (aff a A) hs,evalTs_aff ..⟩

lemma codeP_rename {L : Line (mp I)} {u} (h : u ∈ codeP L) (f : I → J) :
    (fun x => u (x ∘ f)) ∈ codeP (L.pull (rename f)) := by
  obtain ⟨s,hs,rfl⟩ := mem_codeP.mp h
  exact ⟨_,L.comap_mem (rename f) hs,rfl⟩

lemma code_axis {L : Line M} {u} (h : u ∈ code L) (i : I) :
    (fun x => u (x i)) ∈ codeP (L.pull (axis i)) := by
  obtain ⟨s,hs,rfl⟩ := mem_code.mp h
  exact ⟨_,L.comap_mem (axis i) hs,rfl⟩

/-! Torsion point divisor sections. -/

def pointL (b : Γ) : Line M := theta.pull (stepM (-b) 1)
def pointS (b : Γ) : M.Fn := (stepM (-b) 1).comap (Curve.aux.sz KB)

lemma pointS_mem (b : Γ) : pointS b ∈ (pointL b).sects :=
  theta.comap_mem _ (Curve.aux.sz_mem KB)

lemma isTwist_pointL (b : Γ) : IsTwist (pointL b) 1 := by
  simpa [pointL] using IsTwist.step (-b) 1

lemma evalT_pointS_zero (b x : Γ) : evalT (pointS b) x = 0 ↔ x = b := by
  rw [pointS, evalT_stepM]
  simp only [one_smul, evalT_apply, Curve.sz_apply]
  rw [Curve.Proj.z_eq_zero, ← torpt_zero, torpt_injective.eq_iff]
  rw [add_comm, ← sub_eq_add_neg, sub_eq_zero]

lemma evalT_pointS_one {b x : Γ} (h : x ≠ b) : evalT (pointS b) x = 1 := by
  have hu := isUnit_iff_ne_zero.mpr ((evalT_pointS_zero b x).not.mpr h)
  rw [pointS, evalT_stepM] at hu ⊢
  exact Curve.Proj.z_eq_one _ hu

def divL (D : Finset Γ) : Line M := ∑ b ∈ D, pointL b
def divS (D : Finset Γ) : M.Fn := ∏ b ∈ D, pointS b

lemma divS_mem (D : Finset Γ) : divS D ∈ (divL D).sects :=
  Line.prod_mem D pointL fun _ _ => pointS_mem _

lemma isTwist_divL (D : Finset Γ) : IsTwist (divL D) D.card := by
  simpa [divL] using IsTwist.sum (s := D) (fun b _ => isTwist_pointL b)

lemma evalT_divS_zero (D : Finset Γ) (x : Γ) : evalT (divS D) x = 0 ↔ x ∈ D := by
  simp [divS, Finset.prod_eq_zero_iff, evalT_pointS_zero]

lemma evalT_divS_one {D : Finset Γ} {x : Γ} (h : x ∉ D) :
    evalT (divS D) x = 1 := by
  simp only [divS, map_prod, Finset.prod_apply]
  exact Finset.prod_eq_one fun _ hb => evalT_pointS_one (ne_of_mem_of_not_mem hb h).symm

lemma evalT_divS (D : Finset Γ) (x : Γ) [Decidable (x ∈ D)] :
    evalT (divS D) x = if x ∈ D then 0 else 1 := by
  split
  · exact (evalT_divS_zero ..).mpr ‹_›
  · exact evalT_divS_one ‹_›

lemma coprime_fn {s t : X.Fn} (h : ∀ {R} (x : X R), IsCoprime (s x) (t x)) :
    IsCoprime s t := by
  choose a b H using @h
  exact ⟨@a,@b,Fn.ext _ _ (fun x => H x)⟩

lemma kum_coprime : IsCoprime (kum 0) (kum 1) :=
  coprime_fn fun x => x.good.prim.pow_right

end OAI.NumberTheory.BSD.RADCOM.C11EC
