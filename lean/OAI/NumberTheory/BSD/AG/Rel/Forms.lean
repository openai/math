module
public import OAI.NumberTheory.BSD.AG.Rel.Section
public import OAI.NumberTheory.BSD.AG.Rel.Pic
public import OAI.NumberTheory.BSD.AG.Curve.Theta

/-!
# Lines used on the auxiliary powers

* `θ x`, with canonical section `zeta`.
* Poincaré expressions `P x y` (curve) and `pair x y` (power).
* `mat A x` where `A` is symmetric integral: theta-line for a quadratic form.
* `Deg L d`, `Deg' L d` and `Form L A`, `Form' L A` classify lines allowing
  algebraically trivial twists. The unprimed versions only allow twists
  from torsion points.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11.AuxGeom

open AG
open scoped AuxFast
local notation "k" => Kalg
local notation "𝕜" => LR.of k

variable {X Y : Shape}


@[implicit_reducible] def θ (x : Map X M) : Line X.sp :=
  (Curve.θ auxCurve).pull x.raw

def zeta (t : M.K) : k := Curve.Z auxCurve t

@[implicit_reducible] def zetaVal (x : Map X M) : Val X.sp :=
  x.raw.val (Curve.Z auxCurve)

@[simp] theorem atK_zetaVal (x : Map X M) (t : X.K) :
    atK t (zetaVal x) = zeta (x t) := rfl

theorem section_zetaVal [Curve.ThetaAPI] (x : Map X M) :
    (θ x).Section (zetaVal x) := Curve.section_pull_Z _

theorem zeta_mem' [Curve.ThetaAPI] (x : Map X M) :
    (fun t => zeta (x t)) ∈ Γ' (θ x) := ΓOn.mem (section_zetaVal x) id

theorem zeta_mem [Curve.ThetaAPI] (x : Map X M) :
    (fun t => zeta (x (X.pt t))) ∈ Γ (θ x) := Γ.restrict (zeta_mem' x)

@[simp] theorem zeta_zero [Curve.CoordAPI] : zeta 0 = 0 :=
  Curve.CoordAPI.Z_zero _

theorem zeta_one [Curve.CoordAPI] {t : M.K} (h : t ≠ 0) : zeta t = 1 :=
  Curve.Z_one h

@[simp] theorem zeta_eq_zero [Curve.CoordAPI] {t : M.K} : zeta t = 0 ↔ t = 0 := by
  by_cases h : t = 0
  · simp [h]
  · simp [zeta_one h,h]

theorem rigid_θ (x : Map X M) : Rigid (θ x) :=
  fun t => Curve.θ_pull_field (x.raw.comp (X.inc t))

@[simp] theorem θ_pull (x : Map X M) (f : Map Y X) :
    (θ x).pull f.hom = θ (x.comp f) := rfl

@[simp] theorem θ_zero : θ (0 : Map X M) = 0 := Curve.θ_pull_zero _ _

@[simp] theorem θ_const (t : M.K) : θ (Map.const (X := X) t) = 0 :=
  (rigid_θ Map.id).pull_const (Y := X) t

/-- The two-variable cross-effect of `θ`. -/
@[implicit_reducible] def P (x y : Map X M) : Line X.sp :=
  θ (x+y) - θ x - θ y

theorem rigid_P (x y : Map X M) : Rigid (P x y) :=
  ((rigid_θ _).sub (rigid_θ _)).sub (rigid_θ _)

@[simp] theorem P_pull (x y : Map X M) (f : Map Y X) :
    (P x y).pull f.hom = P (x.comp f) (y.comp f) := rfl

theorem P_comm (x y : Map X M) : P x y = P y x := by
  rw [P, P, add_comm, sub_right_comm]

@[simp] theorem P_zero_right (x : Map X M) : P x 0 = 0 := by simp [P]
@[simp] theorem P_zero_left (x : Map X M) : P 0 x = 0 := by rw [P_comm,P_zero_right]

@[simp] theorem P_const (s t : M.K) :
    P (Map.const (X := X) s) (.const t) = 0 := by
  simp [P, ← Map.const_add]

variable {ι : Type} [Fintype ι]

/-- The sum of Poincaré expressions across coordinates. -/
def pair (x y : Map X (pow ι)) : Line X.sp :=
  ∑ i, P ((Map.proj i).comp x) ((Map.proj i).comp y)

theorem rigid_pair (x y : Map X (pow ι)) : Rigid (pair x y) :=
  Rigid.sum _ fun _ _ => rigid_P _ _

@[simp] theorem pair_pull (x y : Map X (pow ι)) (f : Map Y X) :
    (pair x y).pull f.hom = pair (x.comp f) (y.comp f) :=
  map_sum (Line.pullHom f.hom) _ _

theorem pair_comm (x y : Map X (pow ι)) : pair x y = pair y x :=
  Finset.sum_congr rfl fun _ _ => P_comm _ _

@[simp] theorem pair_zero_right (x : Map X (pow ι)) : pair x 0 = 0 :=
  Finset.sum_eq_zero (fun _ _ => P_zero_right _)

@[simp] theorem pair_zero_left (x : Map X (pow ι)) : pair 0 x = 0 := by
  rw [pair_comm,pair_zero_right]

@[simp] theorem pair_const (s t : (pow ι).K) :
    pair (Map.const (X := X) s) (.const t) = 0 := by simp [pair]

/-- Chosen strict triangle. For symmetric A, only the choice of one of
each pair (i,j), (j,i) matters; by strict symmetry of `P`, this choice
does not affect the line. -/
def upper (A : Matrix ι ι ℤ) (i j : ι) : ℤ :=
  if Fintype.equivFin ι i < Fintype.equivFin ι j then A i j else 0

def mat (A : Matrix ι ι ℤ) (x : Map X (pow ι)) : Line X.sp :=
  (∑ i, A i i • θ ((Map.proj i).comp x)) +
    ∑ i, ∑ j, upper A i j • P ((Map.proj i).comp x) ((Map.proj j).comp x)

theorem rigid_mat (A : Matrix ι ι ℤ) (x : Map X (pow ι)) : Rigid (mat A x) :=
  .add (.sum _ fun _ _ => (rigid_θ _).zsmul _)
    (.sum _ fun _ _ => .sum _ fun _ _ => (rigid_P _ _).zsmul _)

@[simp] theorem mat_pull (A : Matrix ι ι ℤ) (x : Map X (pow ι)) (f : Map Y X) :
    (mat A x).pull f.hom = mat A (x.comp f) := by
  change Line.pullHom f.hom (mat A x) = _
  simp only [mat,map_add,map_sum,map_zsmul]
  rfl

@[simp] theorem mat_const (A : Matrix ι ι ℤ) (t : (pow ι).K) :
    mat A (Map.const (X := X) t) = 0 := by simp [mat]

@[simp] theorem mat_zero_right (A : Matrix ι ι ℤ) :
    mat A (0 : Map X _) = 0 := by rw [← Map.const_zero, mat_const]

@[simp] theorem mat_zero (x : Map X (pow ι)) : mat 0 x = 0 := by simp [mat, upper]

theorem mat_add (A B : Matrix ι ι ℤ) (x : Map X (pow ι)) :
    mat (A+B) x = mat A x + mat B x := by
  have hu (i j) : upper (A+B) i j = upper A i j + upper B i j := by
    unfold upper; split <;> simp
  simp only [mat, hu, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  exact add_add_add_comm ..

def matHom (x : Map X (pow ι)) : Matrix ι ι ℤ →+ Line X.sp where
  toFun A := mat A x
  map_zero' := mat_zero x
  map_add' A B := mat_add A B x

@[simp] theorem matHom_apply (A : Matrix ι ι ℤ) (x : Map X (pow ι)) :
    matHom x A = mat A x := rfl

theorem mat_diagonal [DecidableEq ι] (d : ι → ℤ) (x : Map X (pow ι)) :
    mat (Matrix.diagonal d) x = ∑ i, d i • θ ((Map.proj i).comp x) := by
  have hu (i j) : upper (Matrix.diagonal d) i j = 0 := by
    by_cases h : i = j <;> simp [upper,h]
  simp [mat, hu]

theorem mat_one [DecidableEq ι] (x : Map X (pow ι)) :
    mat 1 x = ∑ i, θ ((Map.proj i).comp x) := by
  simpa using mat_diagonal (fun _ => 1) x

/-- Degree, with allowed offset subgroup. -/
structure DegWith (U : AddSubgroup M.K) (L : Line M.sp) (d : ℤ) : Prop where
  rigid : Rigid L
  repr : ∃ t ∈ U,
    Pic.cl L = Pic.cl (d • θ .id + P .id (.const t))

abbrev Deg (L : Line M.sp) (d : ℤ) := DegWith M.pt.range L d
abbrev Deg' (L : Line M.sp) (d : ℤ) := DegWith ⊤ L d

/-- Matrix degree, with allowed offset subgroup. -/
structure FormWith (U : AddSubgroup M.K) (L : Line (pow ι).sp) (A : Matrix ι ι ℤ) : Prop where
  rigid : Rigid L
  symm : A.IsSymm
  repr : ∃ t : (pow ι).K, (∀ i, t i ∈ U) ∧
    Pic.cl L = Pic.cl (mat A .id + pair .id (.const t))

abbrev Form (L : Line (pow ι).sp) (A : Matrix ι ι ℤ) :=
  FormWith M.pt.range L A

abbrev Form' (L : Line (pow ι).sp) (A : Matrix ι ι ℤ) :=
  FormWith ⊤ L A

section deg

variable {U V : AddSubgroup M.K} {L N : Line M.sp} {d : ℤ}

theorem DegWith.mono (h : DegWith U L d) (e : U ≤ V) : DegWith V L d := by
  obtain ⟨t,ht,r⟩ := h.repr
  exact ⟨h.rigid,t,e ht,r⟩

theorem DegWith.deg' (h : DegWith U L d) : Deg' L d :=
  h.mono le_top

theorem DegWith.of_cl (h : DegWith U L d) (hN : Rigid N) (e : Pic.cl N = Pic.cl L) :
    DegWith U N d := by
  obtain ⟨t,ht,r⟩ := h.repr
  exact ⟨hN,t,ht,e.trans r⟩

theorem DegWith.standard (d : ℤ) : DegWith U (d • θ .id) d :=
  ⟨(rigid_θ _).zsmul _,0,U.zero_mem,by rw [Map.const_zero,P_zero_right,add_zero]⟩

theorem DegWith.zero : DegWith U 0 0 := by
  simpa using DegWith.standard (U := U) 0

theorem DegWith.theta : DegWith U (θ .id) 1 := by
  simpa using DegWith.standard (U := U) 1

theorem DegWith.poincare {t} (ht : t ∈ U) :
    DegWith U (P .id (.const t)) 0 :=
  ⟨rigid_P _ _,t,ht,by rw [zero_smul,zero_add]⟩

theorem Deg.repr_tors (h : Deg L d) :
    ∃ t : Tors, Nonempty (L.Iso (d • θ .id + P .id (.const t.pt))) := by
  obtain ⟨_,⟨t,rfl⟩,r⟩ := h.repr
  exact ⟨t, Pic.cl_eq.mp r⟩

end deg
section form

variable {U V : AddSubgroup M.K} {L N : Line (pow ι).sp} {A : Matrix ι ι ℤ}

theorem FormWith.mono (h : FormWith U L A) (e : U ≤ V) : FormWith V L A := by
  obtain ⟨t,ht,r⟩ := h.repr
  exact ⟨h.rigid,h.symm,t,fun i => e (ht i),r⟩

theorem FormWith.form' (h : FormWith U L A) : Form' L A :=
  h.mono le_top

theorem FormWith.of_cl (h : FormWith U L A) (hN : Rigid N) (e : Pic.cl N = Pic.cl L) :
    FormWith U N A := by
  obtain ⟨t,ht,r⟩ := h.repr
  exact ⟨hN,h.symm,t,ht,e.trans r⟩

theorem FormWith.standard (hA : A.IsSymm) : FormWith U (mat A .id) A :=
  ⟨rigid_mat _ _, hA, 0, fun _ => U.zero_mem, by rw [Map.const_zero,pair_zero_right,add_zero]⟩

theorem FormWith.zero : FormWith U (0 : Line (pow ι).sp) 0 := by
  simpa using FormWith.standard (U := U) (A := (0 : Matrix ι ι ℤ)) (by simp)

theorem FormWith.poincare {t : (pow ι).K} (ht : ∀ i, t i ∈ U) :
    FormWith U (pair .id (.const t)) 0 :=
  ⟨rigid_pair _ _, by simp, t, ht, by rw [mat_zero,zero_add]⟩

theorem Form.repr_tors (h : Form L A) :
    ∃ t : ι → Tors, Nonempty (L.Iso (mat A .id + pair .id (.const ((pow ι).pt t)))) := by
  obtain ⟨p,hp,r⟩ := h.repr
  have (i : ι) : ∃ s : Tors, M.pt s = p i := hp i
  choose t ht using this
  have e : (pow ι).pt t = p := funext ht
  exact ⟨t, by rw [e]; exact Pic.cl_eq.mp r⟩

end form
end OAI.NumberTheory.BSD.C11.AuxGeom
