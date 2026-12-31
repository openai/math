module

public import OAI.NumberTheory.Langlands.ArenaTwist

/-!
# Quadratic relations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Arena

open PTensor

variable (A : Arena) {B C D : Arena} {σ τ υ : ℂ →+* ℂ}

/-- Labels for degree-two relations with multipliers. -/
abbrev Q := A.gr.piece 2 ⊗π[ℂ] A

/-- Grading by multiplier degree. -/
abbrev gradQ : CGrade A.Q := A.gr.twist _

/-- Multiply out the relations. -/
def mu : A.Q →L[ℂ] A := PTensor.lift (A.mul.comp (Submodule.subtypeL _))

@[simp] lemma mu_tmul (x y) : A.mu (x ⊗πₜ[ℂ] y) = x.val * y := lift_tmul ..

lemma homog_mu {i q} (hq : A.gradQ.Homog i q) : A.gr.Homog (2 + i) (A.mu q) := by
  refine hq.twist_induction ((A.gr.isClosed _).preimage A.mu.continuous) ?_ ?_
  · intro x y hy; rw [mu_tmul]; exact A.homog_mul x.prop hy
  · intro x y hx hy; rw [map_add]; exact hx.add hy

namespace SHom

variable {A}

def grade (f : SHom σ A B) (i : ℤ) : A.gr.piece i →SL[σ] B.gr.piece i :=
  (f.L.comp (Submodule.subtypeL _)).codRestrict _ fun x => f.homog x.prop

@[simp] lemma grade_val (f : SHom σ A B) (i x) : (f.grade i x).val = f x.val := rfl

variable [RingHomIsometric σ] (f : SHom σ A B)

/-- Functoriality on labels. -/
def mapQ : A.Q →SL[σ] B.Q := map (f.grade 2) f.L

@[simp] lemma mapQ_tmul (x y) : f.mapQ (x ⊗πₜ[ℂ] y) = f.grade 2 x ⊗πₜ[ℂ] f y := map_tmul ..

lemma mapQ_pres : A.gradQ.Pres B.gradQ f.mapQ :=
  f.pres.twist _

lemma mu_mapQ (q) : B.mu (f.mapQ q) = f (A.mu q) := by
  induction q using PTensor.induction_on with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | tmul => simp
  | add _ _ hx hy => simp [hx,hy]

@[simp] lemma mapQ_id : (id A).mapQ = .id _ _ := map_id ..

lemma mapQ_comp [RingHomIsometric τ] [RingHomIsometric υ] [RingHomCompTriple σ τ υ]
    (g : SHom τ B C) : (g.comp f).mapQ = g.mapQ.comp f.mapQ :=
  map_comp (g.grade 2) g.L (f.grade 2) f.L

lemma mapQ_mapQ {g : A.Hom C} {h : B.Hom D} {k : C.Hom D} {f : A.Hom B}
    (hfg : ∀ x, h (f x) = k (g x)) (q) :
    h.mapQ (f.mapQ q) = k.mapQ (g.mapQ q) := by
  have : h.comp f = k.comp g := ext' hfg
  simpa only [mapQ_comp,ContinuousLinearMap.comp_apply] using congrArg (·.mapQ q) this

end SHom

def actL : A →L[ℂ] A.Q →L[ℂ] A.Q :=
  (mapL (.id _ _)).comp A.mul

def actR : A.Q →L[ℂ] A →L[ℂ] A.Q :=
  ((mapL (.id _ _)).comp A.mul.flip).flip

@[simp] lemma actL_tmul (x y z) : A.actL x (y ⊗πₜ[ℂ] z) = y ⊗πₜ[ℂ] (x*z) := by simp [actL]

@[simp] lemma actR_tmul (x y z) : A.actR (x ⊗πₜ[ℂ] y) z = x ⊗πₜ[ℂ] (y*z) := by simp [actR]

lemma mu_actL (x q) : A.mu (A.actL x q) = x * A.mu q := by
  induction q using PTensor.induction_on with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | tmul y z => simp [← mul_assoc,A.central y.prop]
  | add _ _ hx hy => simp [hx,hy,mul_add]

lemma mu_actR (q x) : A.mu (A.actR q x) = A.mu q * x := by
  induction q using PTensor.induction_on with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | tmul => simp [mul_assoc]
  | add _ _ hx hy => simp [hx,hy,add_mul]

namespace SHom

variable {A}

section

variable [RingHomIsometric σ] (f : SHom σ A B)

lemma mapQ_actL (x q) : f.mapQ (A.actL x q) = B.actL (f x) (f.mapQ q) := by
  induction q using PTensor.induction_on with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | tmul => simp
  | add _ _ hx hy => simp [hx,hy]

lemma mapQ_actR (q x) : f.mapQ (A.actR q x) = B.actR (f.mapQ q) (f x) := by
  induction q using PTensor.induction_on with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | tmul => simp
  | add _ _ hx hy => simp [hx,hy]

end

variable (p : A.Hom B)

/-- Kernel test `(p ⊗ 1) q`. -/
def test : A.Q →L[ℂ] B ⊗π[ℂ] A :=
  map (p.L.comp (Submodule.subtypeL _)) (.id _ _)

@[simp] lemma test_tmul (x y) : p.test (x ⊗πₜ[ℂ] y) = p x.val ⊗πₜ[ℂ] y := map_tmul ..

lemma test_pres : A.gradQ.Pres (A.gr.twist B) p.test :=
  CGrade.pres_id.twist _

lemma test_mu {q} (h : p.test q = 0) : p (A.mu q) = 0 := by
  let f := PTensor.lift (B.mul.bilinearComp (.id _ _) p.L)
  have : p.L.comp A.mu = f.comp p.test := by ext; simp [f]
  change p.L.comp A.mu q = _
  rw [this,ContinuousLinearMap.comp_apply,h,map_zero]

lemma test_mapQ [RingHomIsometric σ] {r : C.Hom D}
    {f : SHom σ A C} (g : SHom σ B D) (e : ∀ x, r (f x) = g (p x))
    {q} (h : p.test q = 0) : r.test (f.mapQ q) = 0 := by
  have : r.test.comp f.mapQ = (map g.L f.L).comp p.test := by ext; simp [e]
  change r.test.comp f.mapQ q = _
  rw [this,ContinuousLinearMap.comp_apply,h,map_zero]

lemma test_actL {q} (h : p.test q = 0) (x) : p.test (A.actL x q) = 0 := by
  have : p.test.comp (A.actL x) = (map (.id _ _) (A.mul x)).comp p.test := by ext; simp
  change p.test.comp (A.actL x) q = _
  rw [this,ContinuousLinearMap.comp_apply,h,map_zero]

lemma test_actR {q} (h : p.test q = 0) (x) : p.test (A.actR q x) = 0 := by
  have : p.test.comp (A.actR.flip x) = (map (.id _ _) (A.mul.flip x)).comp p.test := by ext; simp
  change p.test.comp (A.actR.flip x) q = _
  rw [this,ContinuousLinearMap.comp_apply,h,map_zero]

end SHom

variable {A}

/-- Bounded presentation by quadratic relations. Split exact sequence on total spaces;
we can project the splittings by degree if desired. -/
structure Presentation (p : A.Hom B) where
  sectionL : B →L[ℂ] A
  split (x) : p (sectionL x) = x
  solve : A →L[ℂ] A.Q
  test (x) : p.test (solve x) = 0
  defect (x) : A.mu (solve x) = x - sectionL (p x)

namespace Presentation

variable {p : A.Hom B} (P : Presentation p)

/-- Equivariance of the splittings under a pair of endomorphisms. -/
structure Comm (f : A.Hom A) (g : B.Hom B) : Prop where
  on_p (x) : p (f x) = g (p x)
  on_section (x) : P.sectionL (g x) = f (P.sectionL x)
  on_solve (x) : P.solve (f x) = f.mapQ (P.solve x)

lemma comm_id : P.Comm (SHom.id _) (SHom.id _) where
  on_p _ := rfl
  on_section _ := rfl
  on_solve _ := by simp

variable {P} {f f' : A.Hom A} {g g' : B.Hom B}

lemma Comm.comp (h : P.Comm f g) (h' : P.Comm f' g') :
    P.Comm (f.comp f') (g.comp g') where
  on_p _ := by simp [h.on_p,h'.on_p]
  on_section _ := by simp [h.on_section,h'.on_section]
  on_solve _ := by simp [h.on_solve,h'.on_solve,SHom.mapQ_comp]

variable (P)

/-- Degreewise homogeneity of splittings. -/
structure Graded : Prop where
  pres : B.gr.Pres A.gr P.sectionL
  homog {i x} (hx : A.gr.Homog i x) : A.gradQ.Homog (i - 2) (P.solve x)

lemma proj_mu (i q) : A.mu (A.gradQ.proj (i - 2) q) = A.gr.proj i (A.mu q) := by
  induction q using A.gradQ.induction with
  | homog j q _ _ hq =>
    rw [hq.proj,(A.homog_mu hq).proj]
    simp only [show i - 2 = j ↔ i = 2 + j by omega]
    split <;> simp
  | add _ _ hx hy => simp [hx,hy]

/-- Project to total degree. -/
def project : Presentation p where
  sectionL := B.gr.assemble fun i => (A.gr.proj i).comp P.sectionL
  split x := by
    induction x using B.gr.induction with
    | homog i x _ _ hx => rw [hx.assemble,ContinuousLinearMap.comp_apply, ← p.proj, P.split,
        hx.proj_self]
    | add _ _ hx hy => rw [map_add,map_add,hx,hy]
  solve := A.gr.assemble fun i => (A.gradQ.proj (i - 2)).comp P.solve
  test x := by
    induction x using A.gr.induction with
    | homog i x _ _ hx => rw [hx.assemble,ContinuousLinearMap.comp_apply,
        ← p.test_pres.proj,P.test,map_zero]
    | add _ _ hx hy => rw [map_add,map_add,hx,hy,zero_add]
  defect x := by
    induction x using A.gr.induction with
    | homog i x _ _ hx => rw [hx.assemble,(p.homog hx).assemble,
        ContinuousLinearMap.comp_apply,proj_mu,P.defect,map_sub,hx.proj_self]; rfl
    | add _ _ hx hy => rw [map_add,map_add,hx,hy,map_add,map_add,add_sub_add_comm]

lemma section_project {i x} (hx : B.gr.Homog i x) :
    P.project.sectionL x = A.gr.proj i (P.sectionL x) :=
  hx.assemble (fun j => (A.gr.proj j).comp P.sectionL)

lemma solve_project {i x} (hx : A.gr.Homog i x) :
    P.project.solve x = A.gradQ.proj (i - 2) (P.solve x) :=
  hx.assemble (fun j => (A.gradQ.proj (j - 2)).comp P.solve)

lemma graded_project : P.project.Graded where
  pres _ _ hx := by rw [section_project _ hx]; exact A.gr.homog_proj _ _
  homog hx := by rw [solve_project _ hx]; exact A.gradQ.homog_proj _ _

variable {P}

lemma Comm.project (h : P.Comm f g) : P.project.Comm f g where
  on_p := h.on_p
  on_section x := by
    induction x using B.gr.induction with
    | homog i x _ _ hx => rw [section_project _ hx, section_project _ (g.homog hx),
        h.on_section,f.proj]
    | add _ _ hx hy => simp [hx,hy]
  on_solve x := by
    induction x using A.gr.induction with
    | homog i x _ _ hx => rw [solve_project _ hx, solve_project _ (f.homog hx),
        h.on_solve,f.mapQ_pres.proj]
    | add _ _ hx hy => simp [hx,hy]

end Presentation
end OAI.NumberTheory.Langlands.Arena
