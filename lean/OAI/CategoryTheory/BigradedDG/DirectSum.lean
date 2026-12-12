import OAI.CategoryTheory.BigradedDG.Cochain

/-!
Chain homotopies induce equality on cohomology. Direct sums of bigraded complexes preserve
quasi-isomorphisms.
-/

/-! ## Graded linear homotopies and quasi-isomorphisms -/

namespace OAI.CategoryTheory.BigradedDG

open OAI.Algebra.BigradedComplex
noncomputable section

variable {A B C X Y : Cochain}

def Homotopy (f g : Hom X Y) :=
  ∃ S : X →ₗ[ℂ] Y, (∀ ⦃i x⦄, x ∈ X.G i → S x ∈ Y.G (i-step))
    ∧ (∀ x, Y.d (S x) + S (X.d x) = g x - f x)

lemma Homotopy.parity (S : X →ₗ[ℂ] Y)
    (deg : ∀ ⦃i x⦄, x ∈ X.G i → S x ∈ Y.G (i-step)) (x) :
    Y.parity (S x) + S (X.parity x) = 0 := by
  induction x using X.cx.toGrading.induction with
  | H i x hx => rw [Y.parity_G (deg hx),X.parity_G hx,map_smul,sign_sub]; simp
  | A x y hx hy => rw [map_add,map_add,map_add,map_add,add_add_add_comm,hx,hy,add_zero]

lemma Homotopy.cohom_eq {f g : Hom X Y} (h : Homotopy f g) (i) :
    f.cohomologyMap i = g.cohomologyMap i := by
  obtain ⟨S, d, k⟩ := h
  apply LinearMap.ext; intro x
  obtain ⟨x, hx, rfl⟩ := X.cx.exists_representative i x
  rw [f.cohomologyMap_class, g.cohomologyMap_class]
  symm
  exact (Y.cx.cycleClass_eq_iff (g.maps_cycles hx) (f.maps_cycles hx)).mpr ⟨S x, d hx.1, by
    simpa [(X.cx.mem_cycles.mp hx).2, Cochain.d] using k x⟩

lemma quasi_of_homotopy_inverse (f : Hom X Y) (g : Hom Y X) (h : Homotopy (g.comp f) X.id)
    (k : Homotopy (f.comp g) Y.id) : f.QuasiIso := by
  intro i
  have a := h.cohom_eq i
  have b := k.cohom_eq i
  rw [CochainMap.cohomologyMap_comp, Cochain.id, CochainMap.cohomologyMap_id] at a b
  have l : Function.LeftInverse (g.cohomologyMap i) (f.cohomologyMap i) := DFunLike.congr_fun a
  have r : Function.RightInverse (g.cohomologyMap i) (f.cohomologyMap i) := DFunLike.congr_fun b
  exact ⟨l.injective, r.surjective⟩

/-- Obtain an actual homotopy inverse by contracting the cone. -/
theorem exists_homotopy_inverse (f : Hom X Y) (q : f.QuasiIso) :
    ∃ g : Hom Y X, Homotopy (g.comp f) X.id ∧ Homotopy (f.comp g) Y.id := by
  obtain ⟨S, d, k⟩ := (Cochain.bundle f.cone).contraction (f.quasiIso_iff_acyclic_cone.mp q)
  let T : (X × Y) →ₗ[ℂ] (X × Y) := S
  let inv := LinearMap.fst ℂ X Y ∘ₗ T ∘ₗ LinearMap.inr ℂ X Y
  have eY (y : Y) {i} (hy : y ∈ Y.G i) :
      (T (0, y)).1 ∈ X.G i ∧ (T (0, y)).2 ∈ Y.G (i-step) := by
    have e :=
      f.mem_cone_component.mp (d ((f.mem_cone_component (r := (0, y)) (i := i)).mpr
            ⟨Submodule.zero_mem _, hy⟩))
    rwa [sub_add_cancel] at e

  have wY (y : Y) : f.cone.d (T (0, y)) + T (0, Y.d y) = (0, y) := by
    have hh : f.cone.d (0,y) = (0,Y.d y) := by simp [Cochain.d]
    rw [← hh]; exact k (0, y)
  let g : Hom Y X := {
    map := inv
    preservesDegree i y hy := (eY y hy).1
    comm y := by
      have w := congrArg Prod.fst (wY y)
      rw [Prod.fst_add, f.cone_d_apply] at w
      exact neg_add_eq_zero.mp w |>.symm }
  use g
  constructor
  · refine ⟨-(LinearMap.fst ℂ X Y ∘ₗ T ∘ₗ LinearMap.inl ℂ X Y), ?_, ?_⟩
    · intro i x hx
      apply (X.G _).neg_mem
      have e := (f.mem_cone_component.mp (d ((f.mem_cone_component (r := (x, 0)) (i := i-step)).mpr
        ⟨by rwa [sub_add_cancel],Submodule.zero_mem _⟩))).1
      rwa [sub_add_cancel] at e
    · intro x
      change X.d (-(T (x, 0)).1) + -(T (X.d x, 0)).1 = x - (T (0, f x)).1
      have a : f.cone.d (x,0) = -(X.d x, (0:Y)) + (0,f x) := by simp [Cochain.d]
      have b : f.cone.d (T (x, 0)) + T (f.cone.d (x, 0)) = (x, 0) := k (x, 0)
      have c := congrArg Prod.fst b
      rw [a, map_add, map_neg, f.cone_d_apply, Prod.fst_add, Prod.fst_add, Prod.fst_neg] at c
      rw [← add_assoc] at c; rw [map_neg]
      exact eq_sub_of_add_eq c
  · refine ⟨LinearMap.snd ℂ X Y ∘ₗ T ∘ₗ LinearMap.inr ℂ X Y,
      @fun _ y hy => (eY y hy).2, ?_⟩
    intro y
    have w := congrArg Prod.snd (wY y)
    rw [Prod.snd_add, f.cone_d_apply, add_assoc, add_comm] at w
    exact eq_sub_of_add_eq w

end

end OAI.CategoryTheory.BigradedDG

/-! ## Direct sums, including over all lengths or all objects -/

namespace OAI.CategoryTheory.BigradedDG

open OAI.Algebra.BigradedComplex
noncomputable section

open scoped Classical
variable {ι : Type} (A : ι → Cochain)
variable {R : Type} [AddCommGroup R] [Module ℂ R]

namespace DirectSumComplex

abbrev Total := DirectSum ι (fun i => (A i).V)

instance : AddCommGroup (Total A) :=
  @DirectSum.instAddCommGroup _ (fun i => (A i).V) (fun _ => inferInstance)

def put (i : ι) : A i →ₗ[ℂ] Total A := DirectSum.lof ℂ ι (fun j => (A j).V) i

variable {A}

lemma induction (p : Total A → Prop) (_zero : p 0) (_put : ∀ i x, p (put A i x))
    (_add : ∀ x y, p x → p y → p (x+y)) (x) : p x :=
  DirectSum.induction_on x _zero _put _add

def cases (f : ∀ i, A i →ₗ[ℂ] R) : Total A →ₗ[ℂ] R :=
  DirectSum.toModule ℂ _ _ f

@[simp] lemma cases_put (f : ∀ i, A i →ₗ[ℂ] R) (i x) : cases f (put A i x) = f i x :=
  DirectSum.toModule_lof (M := fun i => (A i).V) (φ := f) ℂ i x

variable (A)
/-- Add a fixed vector of degrees to each summand in a direct sum. -/
def design (w : ι → Degree) : Grading.Generators ℂ (Total A) where
  proj d := cases (fun i => (put A i).comp ((A i).cx.proj (d - w i)))
  IsGenerator d t := ∃ i x, x ∈ (A i).G (d - w i) ∧ t = put A i x
  spans p z a g := induction p z (fun i x => by
    induction x using (A i).cx.toGrading.induction with
    | H j x hx => exact g (j+w i) _ ⟨i,x,by rwa [add_sub_cancel_right],rfl⟩
    | A x y hx hy => rw [map_add]; exact a _ _ hx hy) a
  proj_eq_self := by rintro _ _ ⟨i,x,h,rfl⟩; rw [cases_put,LinearMap.comp_apply,(A i).cx.mem_component.mp h]
  proj_eq_zero := by
    rintro _ _ _ ⟨i, x, h, rfl⟩ he
    rw [cases_put, LinearMap.comp_apply, (A i).cx.proj_eq_zero_of_ne (sub_left_injective.ne he) h,
        map_zero]

lemma degree (w : ι → Degree) {j} {i : ι} {x} (h : x ∈ (A i).G j) :
    put A i x ∈ (design A w).grading.component (j + w i) :=
  (design A w).mem_component ⟨i, x, by rwa [add_sub_cancel_right], rfl⟩

lemma part (w : ι → Degree) {d} (p : Total A → Prop) (z : p 0)
    (g : ∀ i x, x ∈ (A i).G (d-w i) → p (put A i x)) (a : ∀ x y, p x → p y → p (x+y))
    {x} (h : x ∈ (design A w).grading.component d) : p x :=
  (design A w).induction_component p z (by rintro _ ⟨_, _, _, rfl⟩; apply g; assumption) a h

def cx : Complex ℂ (Total A) where
  toGrading := (design A 0).grading
  d := cases (fun i => (put A i).comp (A i).d)
  d_sq x := by
    induction x using induction with
    | _zero => simp
    | _add => simp [*]
    | _put => simp
  d_mem := by
    intro d x h
    let f := cases (A := A) (fun i => (put A i).comp (A i).d)
    let G := (design A 0).grading.component (d+step)
    change f x ∈ G
    refine part A 0 (d := d) (fun x => f x ∈ G) (by simp)
      (fun i x hx => ?_) (fun _ _ hx hy => by rw [map_add]; exact G.add_mem hx hy) h
    dsimp only [f]; rw [cases_put, LinearMap.comp_apply]; simp only [Pi.zero_apply, sub_zero] at hx
    have e := degree A 0 ((A i).cx.d_mem hx); rw [Pi.zero_apply, add_zero] at e; exact e

end DirectSumComplex

def coprod : Cochain := Cochain.bundle (DirectSumComplex.cx A)

namespace Coprod

def put (i : ι) : Hom (A i) (coprod A) where
  map := DirectSumComplex.put A i
  preservesDegree d x hx := by have e := DirectSumComplex.degree A 0 hx; rw [Pi.zero_apply,add_zero] at e; exact e
  comm x := (DirectSumComplex.cases_put (fun i => (DirectSumComplex.put A i).comp (A i).d) i x).symm

variable {A}

lemma d_put (i : ι) (x : A i) : (coprod A).d (put A i x) = put A i ((A i).d x) :=
  ((put A i).commute_d x).symm

lemma induction (p : coprod A → Prop) (_zero : p 0) (_put : ∀ i x, p (put A i x))
    (_add : ∀ x y, p x → p y → p (x+y)) (x) : p x := DirectSumComplex.induction p _zero _put _add x

lemma on_degree {d} (p : coprod A → Prop) (z : p 0)
    (g : ∀ i x, x ∈ (A i).G d → p (put A i x)) (a : ∀ x y, p x → p y → p (x+y))
    {x} (h : x ∈ (coprod A).G d) : p x :=
  DirectSumComplex.part A 0 p z (fun i x hx => g i x (by rw [Pi.zero_apply, sub_zero] at hx; exact hx)) a h

def casesL (f : ∀ i, A i →ₗ[ℂ] R) : coprod A →ₗ[ℂ] R := DirectSumComplex.cases f

@[simp] lemma casesL_put (f : ∀ i, A i →ₗ[ℂ] R) (i x) : casesL f (put A i x) = f i x :=
  DirectSumComplex.cases_put _ _ _

variable {X Y : Cochain}

def cases (f : ∀ i, Hom (A i) X) : Hom (coprod A) X where
  map := casesL (fun i => (f i).map)
  preservesDegree d x h := on_degree (d := d)
    (fun z => casesL (fun i => (f i).map) z ∈ X.G d) (by simp)
    (fun _ _ hx => by rw [casesL_put]; exact (f _).preservesDegree hx)
    (fun _ _ hx hy => by rw [map_add]; exact (X.G _).add_mem hx hy) h
  comm x := by
    induction x using induction with
    | _zero => simp
    | _add => simp [*]
    | _put i x =>
      change casesL _ ((coprod A).d _) = X.d _
      rw [d_put, casesL_put, casesL_put]; exact (f i).comm _

@[simp] lemma cases_put (f : ∀ i, Hom (A i) X) (i x) : cases f (put A i x) = f i x :=
  casesL_put _ _ _

def rightL (f : ∀ i, X →ₗ[ℂ] A i →ₗ[ℂ] R) : X →ₗ[ℂ] coprod A →ₗ[ℂ] R :=
  (casesL fun i => (f i).flip).flip

@[simp] lemma rightL_put (f : ∀ i, X →ₗ[ℂ] A i →ₗ[ℂ] R) (x i y) :
    rightL f x (put A i y) = f i x y := by
  simp [rightL]

def right (f : ∀ i, Pairing X (A i) Y) : Pairing X (coprod A) Y where
  e := rightL (fun i => (f i).e)
  deg r s x t hx ht := on_degree (d := s)
    (fun t => rightL (fun i => (f i).e) x t ∈ Y.G (r+s)) (by simp)
    (fun i _ hy => by rw [rightL_put]; exact (f i).deg hx hy)
    (fun _ _ h k => by rw [map_add]; exact (Y.G _).add_mem h k) ht
  diff r x hx t := by
    induction t using induction with
    | _zero => simp
    | _add => simp only [map_add,smul_add, *]; abel
    | _put => rw [d_put,rightL_put,rightL_put,rightL_put]; apply Pairing.diff; exact hx

@[simp] lemma right_put (f : ∀ i, Pairing X (A i) Y) (x i y) :
    (right f).e x (put A i y) = (f i).e x y :=
  rightL_put (fun i => (f i).e) x i y

end Coprod

end

end OAI.CategoryTheory.BigradedDG

namespace OAI.CategoryTheory.BigradedDG

open OAI.Algebra.BigradedComplex
noncomputable section

variable {ι κ : Type} {A C : ι → Cochain} {B : κ → Cochain}
namespace Coprod

def map (r : ι → κ) (f : ∀ i, Hom (A i) (B (r i))) : Hom (coprod A) (coprod B) :=
  cases (fun i => (put B _).comp (f i))

@[simp] lemma map_put (r : ι → κ) (f : ∀ i, Hom (A i) (B (r i))) (i x) :
    map r f (put A i x) = put B _ (f i x) := by rw [map,cases_put]; rfl

lemma hom_ext {X : Cochain} {g h : Hom (coprod A) X} (e : ∀ i x, g (put A i x) = h (put A i x)) :
    g = h := by
  apply CochainMap.eq_of_apply_eq; intro x
  induction x using induction with
  | _zero => simp
  | _put => apply e
  | _add => simp [*]

variable (r : ι → κ) (B : κ → Cochain)

section
variable (v : Function.Bijective r)
include v
lemma reindex : (map (B := B) (A := fun i => B (r i)) r (fun i => (B (r i)).id)).QuasiIso := by
  -- Build inverse by components.
  let A := fun i => B (r i)
  let f := map (A := A) (B := B) r (fun i => (B (r i)).id)
  have li (j) : ∃ g : Hom (B j) (coprod A), ∀ i (h : r i = j), h ▸ put A i = g := by
    obtain ⟨i, rfl⟩ := v.surjective j
    use put A i
    intro t ht; have := v.injective ht; subst t; rfl
  choose g hg using li
  have w i : put A i = g (r i) := hg _ i rfl
  let z : Iso (coprod A).cx (coprod B).cx := {
    hom := f
    inv := cases g
    inv_hom_apply := fun x => by
      induction x using induction with
      | _zero => simp
      | _put =>
        dsimp only [f, A]
        rw [map_put, cases_put, ← w]; rfl
      | _add => simp [*]
    hom_inv_apply := fun y => by
      induction y using induction with
      | _zero => simp
      | _put j x =>
        obtain ⟨i, rfl⟩ := v.surjective j
        rw [cases_put, ← w]
        exact map_put _ _ _ _
      | _add => simp [*] }
  exact z.quasiIso
end

variable {r}

abbrev componentwiseMap (f : ∀ i, Hom (A i) (C i)) := map (B := C) id f

@[simp] lemma componentwiseMap_put (f : ∀ i, Hom (A i) (C i)) (i x) :
    componentwiseMap f (put A i x) = put C i (f i x) := map_put (B := C) id f i x

lemma componentwiseMap_id : (coprod A).id = componentwiseMap (fun i => (A i).id) := by
  apply hom_ext; intro i x; rw [componentwiseMap_put]; rfl

lemma componentwiseMap_comp {E : ι → Cochain} (f : ∀ i, Hom (A i) (C i))
    (g : ∀ i, Hom (C i) (E i)) :
    (componentwiseMap g).comp (componentwiseMap f) = componentwiseMap
      (fun i => (g i).comp (f i)) := by
  apply hom_ext; intro i x; simp only [CochainMap.comp_apply, componentwiseMap_put]

def componentwiseLinear (S : ∀ i, A i →ₗ[ℂ] C i) : coprod A →ₗ[ℂ] coprod C :=
  casesL (fun i => (put C i).map.comp (S i))

lemma componentwiseLinear_put (S : ∀ i, A i →ₗ[ℂ] C i) (i x) :
    componentwiseLinear S (put A i x) = put C i (S i x) := by
  rw [componentwiseLinear, casesL_put]; rfl

lemma htp {f g : ∀ i, Hom (A i) (C i)} (h : ∀ i, Homotopy (f i) (g i)) :
    Homotopy (componentwiseMap f) (componentwiseMap g) := by
  choose S d k using h
  refine ⟨componentwiseLinear S, fun i x hx => ?_, fun x => ?_⟩
  · let G := (coprod C).G (i-step)
    refine on_degree (fun z => componentwiseLinear S z ∈ G) (by simp)
      (fun j y hy => ?_) (fun _ _ hy hz => by rw [map_add]; exact G.add_mem hy hz) hx
    rw [componentwiseLinear_put]; exact (put C _).preservesDegree (d _ hy)
  induction x using induction with
  | _zero => simp
  | _put =>
    rw [d_put, componentwiseLinear_put, componentwiseLinear_put, d_put, ← CochainMap.map_add, k,
        componentwiseMap_put, componentwiseMap_put, CochainMap.map_sub]
  | _add x y a b => simp only [map_add,CochainMap.map_add]; rw [add_add_add_comm,a,b]; abel

lemma componentwiseMap_quasi (f : ∀ i, Hom (A i) (C i)) (k : ∀ i, (f i).QuasiIso) :
    (componentwiseMap f).QuasiIso := by
  choose g h j using fun i => exists_homotopy_inverse (f i) (k i)
  apply quasi_of_homotopy_inverse _ (componentwiseMap g)
  · rw [componentwiseMap_comp, componentwiseMap_id]; exact htp h
  · rw [componentwiseMap_comp, componentwiseMap_id]; exact htp j

theorem quasi (r : ι → κ) {B : κ → Cochain} (f : ∀ i, Hom (A i) (B (r i)))
    (v : Function.Bijective r) (k : ∀ i, (f i).QuasiIso) : (map (B := B) r f).QuasiIso := by
  let h := map (A := fun i => B (r i)) (B := B) r (fun i => (B (r i)).id)
  have u : map (B := B) r f = h.comp (componentwiseMap f) := by
    apply hom_ext; intro i x
    dsimp only [h]
    rw [map_put, CochainMap.comp_apply, componentwiseMap_put, map_put]; rfl
  rw [u]
  exact CochainMap.quasiIso_comp _ _ (componentwiseMap_quasi f k) (reindex r B v)

end Coprod

end

end OAI.CategoryTheory.BigradedDG

namespace OAI.CategoryTheory.BigradedDG.Coprod

open OAI.Algebra.BigradedComplex
noncomputable section

variable {I : Type} {A : I → Cochain} {X Y : Cochain}

def onLeft (f : ∀ i, Pairing (A i) X Y) : Pairing (coprod A) X Y where
  e := casesL (fun i => (f i).e)
  deg r s x y hx hy :=
    on_degree (fun x => casesL (fun i => (f i).e) x y ∈ Y.G (r+s)) (by simp)
      (fun i x h => by rw [casesL_put]; exact (f i).deg h hy)
      (fun x x' h h' => by rw [map_add, LinearMap.add_apply]; exact (Y.G _).add_mem h h') hx
  diff r x hx y :=
    on_degree (d := r) (fun x => Y.d (casesL (fun i => (f i).e) x y) =
      casesL (fun i => (f i).e) ((coprod A).d x) y + sign ℂ r • casesL (fun i => (f i).e) x (X.d y))
      (by simp) (fun i x h => by rw [casesL_put, d_put, casesL_put]; exact (f i).diff h _)
      (fun x x' h h' => by simp [*, smul_add]; abel) hx

@[simp] lemma use_onLeft (f : ∀ i, Pairing (A i) X Y) (i x y) :
    (onLeft f).e (put A i x) y = (f i).e x y := by simp [onLeft]

end

end OAI.CategoryTheory.BigradedDG.Coprod
