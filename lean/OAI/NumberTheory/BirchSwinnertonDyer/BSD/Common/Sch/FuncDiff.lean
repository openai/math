module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.TangentChart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Functions

/-!
# Differential of global functions

See also `Sch.AffChart.dcoord` for the local version.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Common.Sch

@[expose] public section
noncomputable section

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
variable {a : R →+* A} {b : R →+* B}
variable {X Y : Sch R} {x : X.pt a}

@[simp] lemma fst_eval (v : X.Tangent x) (f : X.Func) :
    (X.eval v.val f).fst = X.eval x f := by
  have := eval_map_apply (SplitSq.proj A A) (g:=a) rfl v.val f
  rw [v.reduce] at this
  exact this.symm

/-- Differential of a global function at a point. -/
def deval (X : Sch R) (x : X.pt a) (f : X.Func) : X.Tangent x →ₗ[A] A where
  toFun v := (X.eval v.val f).snd
  map_add' v w := by
    obtain ⟨z,rfl,rfl⟩ := Split.exists_pair v w
    rw [← Split.post_add_coeff]
    simp only [Split.post_val, eval_map_apply]
    rfl
  map_smul' r v := by
    rw [Split.smul_eq_post, Split.post_val, eval_map_apply]
    rfl

lemma deval_apply (f : X.Func) (v : X.Tangent x) :
    X.deval x f v = (X.eval v.val f).snd := rfl

lemma deval_map {y : X.pt b} (i : A →+* B) (hi : i.comp a = b) (h : X.map i hi x = y)
    (f : X.Func) (v : X.Tangent x) :
    X.deval y f (X.tangentMap i hi h v) = i (X.deval x f v) := by
  change (X.eval (Split.map i hi h i.toSemilinearMap v).val f).snd = _
  rw [Split.map_val, eval_map_apply]
  rfl

lemma deval_pullFun (u : X ⟶ Y) (f : Y.Func) (v : X.Tangent x) :
    X.deval x (u.pullFun f) v = Y.deval (u.app a x) f (u.tangent x v) := by
  rw [deval_apply, eval_pullFun]
  rfl

lemma deval_funcBc (i : R →+* A) {j : A →+* B} (y : (X.bc i).pt j) (f : X.Func) :
    (X.bc i).deval y (X.funcBc i f) = X.deval (a := j.comp i) y f := by
  ext v
  rw [deval_apply, eval_funcBc]
  rfl

lemma AffChart.coord_eval (c : X.AffChart) (hx : c.contains x) (f : X.Func) :
    c.coord (X.eval c.pt f) x = X.eval x f := by
  rw [c.coord_of_contains hx]
  exact (eval_map_apply _ _ c.pt f).symm.trans (by rw [c.map_lift hx])

lemma AffChart.dcoord_eval (c : X.AffChart) (hx : c.contains x) (f : X.Func) :
    c.dcoord hx (X.eval c.pt f) = X.deval x f := by
  ext v
  rw [dcoord_apply, coord_eval c (c.contains_split hx v), deval_apply]

variable (x)

@[simp] lemma deval_zero : X.deval x 0 = 0 := by ext; simp [deval_apply]

@[simp] lemma deval_one : X.deval x 1 = 0 := by ext; simp [deval_apply]

@[simp] lemma deval_add (f g : X.Func) : X.deval x (f+g) = X.deval x f + X.deval x g := by
  ext; simp [deval_apply]

@[simp] lemma deval_neg (f : X.Func) : X.deval x (-f) = -X.deval x f := by
  ext; simp [deval_apply]

@[simp] lemma deval_algebraMap (r : R) : X.deval x (algebraMap R X.Func r) = 0 := by
  ext; rw [deval_apply, eval_algebraMap]; rfl

lemma deval_mul (f g : X.Func) :
    X.deval x (f*g) = X.eval x f • X.deval x g + X.eval x g • X.deval x f := by
  ext; simp [deval_apply, mul_comm]

lemma deval_smul (r : R) (f : X.Func) : X.deval x (r • f) = a r • X.deval x f := by
  rw [Algebra.smul_def, deval_mul, deval_algebraMap, eval_algebraMap, smul_zero, add_zero]

variable {x} [X.Aff]

lemma tangent_ext {v w : X.Tangent x}
    (h : ∀ f, X.deval x f v = X.deval x f w) : v = w := by
  refine Split.ext (X.eval_injective (RingHom.ext fun f => TrivSqZeroExt.ext ?_ (h f)))
  simp

/-- Tangent vectors from derivations at a point. Written with unbundled laws
to avoid imposing a module structure. -/
lemma exists_tangent (δ : X.Func → A)
    (sum : ∀ f g, δ (f+g) = δ f + δ g)
    (prod : ∀ f g, δ (f*g) = X.eval x f * δ g + X.eval x g * δ f)
    (const : ∀ r : R, δ (algebraMap R X.Func r) = 0) :
    ∃ v : X.Tangent x, ∀ f, X.deval x f v = δ f := by
  let e : X.Func →+* TrivSqZeroExt A A :=
    { toFun f := (X.eval x f, δ f)
      map_add' := by intros; ext <;> simp [sum]
      map_zero' := by ext; simp; simpa using const 0
      map_mul' := by intros; ext <;> simp [prod, mul_comm]
      map_one' := by ext; simp; simpa using const 1 }
  have : e.comp (algebraMap R _) = (SplitSq.incl A A).comp a := by
    ext <;> simp [e, SplitSq.incl_apply, const]
  obtain ⟨y,hy⟩ := eval_surj this
  have hr : X.map (g := a) (SplitSq.proj A A) rfl y = x := by
    apply X.eval_injective
    rw [eval_map, hy]
    rfl
  refine ⟨⟨y,hr⟩, fun f => ?_⟩
  change (X.eval y f).snd = _
  rw [hy]
  rfl

private lemma exists_vector (x : X.pt a) (D : Derivation R X.Func X.Func) :
    ∃ v : X.Tangent x, ∀ f, X.deval x f v = X.eval x (D f) :=
  exists_tangent _ (by simp) (by simp [Derivation.leibniz]) (by simp)

end
end

public section
noncomputable section

variable {R A : Type} [CommRing R] [CommRing A] {a : R →+* A}
variable (X : Sch R) [X.Aff]

/-- The vector at a point induced by a derivation of global functions. -/
def vector (x : X.pt a) (D : Derivation R X.Func X.Func) : X.Tangent x :=
  (exists_vector x D).choose

@[simp] lemma deval_vector (x : X.pt a) (D : Derivation R X.Func X.Func) (f : X.Func) :
    X.deval x f (X.vector x D) = X.eval x (D f) :=
  (exists_vector x D).choose_spec f

end
end
end BSD.Common.Sch

end OAI.NumberTheory.BirchSwinnertonDyer
