module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Cohomology
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DGFiber
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.LinearAlgebra.Basis.Prod
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Free
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Abel

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG

/-!
### Free complexes over principal ideal domains

* Linear homotopies, `Hom.HE` homotopy equivalence. Whitehead `Hom.QI.he`.
* Projective boundaries: split, formality (`exists_formality` QI A→A.H).
  Projective homology gives `exists_H_representative` QI A.H→A.
* Basis: `exists_graded_basis`, any ring assuming free slices.
  Instances free subcomplexes, free slices of free (PID).
* Finite type: `exists_finite_model`, `exists_finite_he`: if A free
  complex over PID with homology finitely generated, A homotopy
  equivalent to a finite free complex.
-/

namespace Hom
variable {A B C : DG} (R : Type) [CommRing R]
variable [Module R A] [Module R B] [Module R C]

/-- R-linear homotopy (degree-zero maps). -/
def Homotopic (f g : A.Hom B) : Prop :=
  ∃ s : A →ₗ[R] B, A.OfDeg B (-1) s ∧ ∀ x, B.d (s x) + s (A.d x) = f x - g x

/-- R-linear homotopy equivalence. -/
def HE (f : A.Hom B) : Prop :=
  f.Linear R ∧ ∃ g : B.Hom A, g.Linear R ∧
    Homotopic R (g.comp f) A.id ∧ Homotopic R (f.comp g) B.id

namespace Homotopic

@[refl] theorem refl (f : A.Hom B) : Homotopic R f f :=
  ⟨0, fun _ _ _ => deg_zero .., by simp⟩

variable {R} {f g h : A.Hom B}

@[symm] theorem symm (e : Homotopic R f g) : Homotopic R g f := by
  obtain ⟨s, d, e⟩ := e
  refine ⟨-s, fun _ _ h => (d h).neg, ?_⟩
  simp [← neg_add, e]

theorem trans (e : Homotopic R f g) (e' : Homotopic R g h) : Homotopic R f h := by
  obtain ⟨s, d, e⟩ := e
  obtain ⟨t, d', e'⟩ := e'
  refine ⟨s+t, fun _ _ h => (d h).add (d' h), fun x => ?_⟩
  rw [LinearMap.add_apply, LinearMap.add_apply, map_add, add_add_add_comm, e, e']
  abel

theorem H (e : Homotopic R f g) : f.H = g.H := by
  obtain ⟨s, _, e⟩ := e
  exact H_homotopy f g s.toAddMonoidHom fun x => (e x).symm

theorem pre (e : Homotopic R f g) {u : C.Hom A} (hu : u.Linear R) :
    Homotopic R (f.comp u) (g.comp u) := by
  obtain ⟨s, d, e⟩ := e
  refine ⟨s.comp hu.map, fun _ _ h => d (u.graded h), fun x => ?_⟩
  simpa using e (u x)

theorem post (e : Homotopic R f g) {v : B.Hom C} (hv : v.Linear R) :
    Homotopic R (v.comp f) (v.comp g) := by
  obtain ⟨s, d, e⟩ := e
  refine ⟨hv.map.comp s, fun _ _ h => v.graded (d h), fun x => ?_⟩
  simpa using congrArg v (e x)

theorem of_eq (h : f = g) : Homotopic R f g := h ▸ refl R _

end Homotopic

variable {R} {f : A.Hom B}

theorem HE.linear (e : HE R f) : f.Linear R := e.1

theorem HE.qi (e : HE R f) : f.QI := by
  obtain ⟨_, g, _, h, k⟩ := e
  have h : Function.LeftInverse g.H f.H := fun x => by
    simpa using DFunLike.congr_fun h.H x
  have k : Function.LeftInverse f.H g.H := fun y => by
    simpa using DFunLike.congr_fun k.H y
  exact ⟨h.injective, k.surjective⟩

theorem HE.exists_symm (e : HE R f) : ∃ g : B.Hom A, HE R g := by
  obtain ⟨a, g, b, h, k⟩ := e
  exact ⟨g, b, f, a, k, h⟩

theorem HE.comp {g : B.Hom C} (eg : HE R g) (ef : HE R f) : HE R (g.comp f) := by
  obtain ⟨fg, i, hi, li, ri⟩ := eg
  obtain ⟨ff, j, hj, lj, rj⟩ := ef
  exact ⟨fg.comp ff, j.comp i, hj.comp hi,
    ((li.pre ff).post hj).trans lj, ((rj.pre hi).post fg).trans ri⟩

theorem HE.of_bijective (hf : f.Linear R) (h : Function.Bijective f) : HE R f :=
  ⟨hf, f.inverse₀ h, hf.inverse h,
    Homotopic.of_eq (by ext; simp), Homotopic.of_eq (by ext; simp)⟩

theorem HE.of_cone (hf : f.Linear R)
    (h : Homotopic R f.Cone.id 0) : HE R f := by
  obtain ⟨s, ds, hs⟩ := h
  simp only [id_apply, zero_apply, sub_zero] at hs
  let fst : f.Cone →ₗ[R] A := LinearMap.fst R A B
  let snd : f.Cone →ₗ[R] B := LinearMap.snd R A B
  let l : A →ₗ[R] f.Cone := LinearMap.inl R A B
  let r : B →ₗ[R] f.Cone := (f.coneIn_linear R).map
  have d_r y : f.Cone.d (r y) = r (B.d y) := f.coneIn.d_apply₀ y
  let lin := fst.comp (s.comp r)
  let g : B.Hom A := Hom.mkZero lin.toAddMonoidHom
    (fun i y hy =>
      (((Cone.deg_iff f).mp (ds (f.coneIn.graded hy))).1.cast (by omega)))
    (fun y => by
      have := hs (r y)
      rw [d_r] at this
      replace this := congrArg Prod.fst this
      change -A.d (lin y) + lin _ = 0 at this
      exact neg_add_eq_zero.mp this)
  refine ⟨hf, g, lin.map_smul, ⟨fst.comp (s.comp l), ?_, ?_⟩, ⟨-(snd.comp (s.comp r)), ?_, ?_⟩⟩
  · intro i x hx
    have hl : f.Cone.Deg (i-1) (l x) := (Cone.deg_iff f).mpr
      ⟨hx.cast (by omega), deg_zero ..⟩
    exact ((Cone.deg_iff f).mp (ds hl)).1.cast (by omega)
  · intro x
    have := hs (l x)
    have e : f.Cone.d (l x) = -l (A.d x) + r (f x) := by
      have (x : A) : l x = (x,0) := rfl
      ext <;> simp [this,r]
    rw [e, map_add, map_neg] at this
    replace this := congrArg Prod.fst this
    exact (show ∀ {a b c d : A}, -a + (-b + c) = d → a + b = c - d from by
      rintro a b c _ rfl; abel) this
  · exact fun _ _ h => ((Cone.deg_iff f).mp (ds (f.coneIn.graded h))).2.neg
  · intro y
    have := hs (r y)
    rw [d_r] at this
    replace this := congrArg Prod.snd this
    rw [LinearMap.neg_apply, map_neg, LinearMap.neg_apply]
    exact (show ∀ {a b c d : B}, c + a + b = d → -a + -b = c - d from by
      rintro a b c _ rfl; abel) this

end Hom

variable {A B : DG} {R : Type} [CommRing R]
variable [Module R A] [A.Linear R] [Module R B] [B.Linear R]

/-- Component of an arbitrary linear map in a single degree. -/
def component (k : ℤ) (f : A →ₗ[R] B) : A →ₗ[R] B :=
  let g : A →+ B := liftSlice fun i =>
    (B.part (i+k)).comp (f.toAddMonoidHom.comp (A.slice i).subtype)
  { g with
    map_smul' := by
      intro r x
      change g _ = r • g _
      induction x using DG.induction with
      | deg i x hx =>
        unfold g
        rw [hx.liftSlice, (hx.smul r).liftSlice]
        simp
      | add x y hx hy => simp [smul_add, hx, hy] }

theorem Deg.component (k : ℤ) (f : A →ₗ[R] B) {i x} (hx : A.Deg i x) :
    component k f x = B.part (i+k) (f x) := by
  simp [DG.component, hx.liftSlice]

theorem ofDeg_component (k : ℤ) (f : A →ₗ[R] B) : A.OfDeg B k (component k f) := by
  intro i x hx
  rw [hx.component]
  exact deg_part ..

/-- Turn an ungraded homotopy into graded homotopy. -/
theorem Hom.Homotopic.of_ungraded {f g : A.Hom B}
    (s : A →ₗ[R] B) (e : ∀ x, B.d (s x) + s (A.d x) = f x - g x) :
    Hom.Homotopic R f g := by
  refine ⟨_, ofDeg_component (-1) s, fun x => ?_⟩
  induction x using DG.induction with
  | deg i x hx =>
    rw [hx.component, hx.d.component, d_part]
    simpa [hx.eq] using congrArg (B.part i) (e x)
  | add x y hx hy =>
    simp only [map_add]
    rw [add_add_add_comm, hx, hy]
    abel

theorem Hom.linear_section [Module.Projective R B]
    {i} (f : A.Hom B i) (hf : f.Linear R) (h : Function.Surjective f) :
    ∃ s : B →ₗ[R] A, B.OfDeg A (-i) s ∧ ∀ x, f (s x) = x := by
  obtain ⟨t, ht⟩ := Module.projective_lifting_property hf.map LinearMap.id h
  have e x : f (t x) = x := DFunLike.congr_fun ht x
  refine ⟨_, ofDeg_component (-i) t, fun x => ?_⟩
  induction x using DG.induction with
  | deg j x hx => rw [hx.component, f.map_part, e]; simp [hx.eq]
  | add x y hx hy => simp [hx, hy]

def toBd (A : DG) : A.Hom A.boundaries.dg 1 :=
  A.differential.codRestrict _ (fun _ => boundary_d ..)

@[simp] theorem coe_toBd (A : DG) (x) : (A.toBd x : A) = A.d x := rfl

theorem surjective_toBd (A : DG) : Function.Surjective A.toBd := by
  rintro ⟨x,y,e⟩
  exact ⟨y, Subtype.ext e⟩

variable (A R)

theorem toBd_linear : A.toBd.Linear R := fun _ _ => Subtype.ext (d_smul ..)

/-- Section of d. -/
theorem exists_section_toBd [Module.Projective R A.boundaries.dg] :
    ∃ s : A.boundaries.dg →ₗ[R] A, A.boundaries.dg.OfDeg A (-1) s ∧ ∀ x, A.d (s x) = x := by
  obtain ⟨s,ds,e⟩ := A.toBd.linear_section (A.toBd_linear R) A.surjective_toBd
  exact ⟨s, ds, fun x => congrArg Subtype.val (e x)⟩

theorem Cycle.toBd {A : DG} {x} (hx : A.Cycle x) : A.toBd x = 0 := Subtype.ext hx

theorem exists_cycle_retraction [Module.Projective R A.boundaries.dg] :
    ∃ t : A →ₗ[R] A.cycles.dg, A.Graded A.cycles.dg t ∧
      ∀ x : A.cycles.dg, t x = x := by
  obtain ⟨s,ds,e⟩ := A.exists_section_toBd R
  let t : A →ₗ[R] A := LinearMap.id - s.comp (A.toBd_linear R).map
  have cyc x : A.Cycle (t x) := by simp [Cycle, t, e]
  refine ⟨t.codRestrict (A.cycles.toSubmodule R) cyc, ?_, fun x => Subtype.ext ?_⟩
  · intro i x hx
    exact Subtype.ext ((hx.sub ((ds (A.toBd.deg hx)).cast (by omega))).eq)
  · change t _ = _
    simp [t, Cycle.toBd (cycle_coe x)]

variable {A} in
theorem Acyclic.contract [Module.Projective R A.boundaries.dg] (h : A.Acyclic) :
    Hom.Homotopic R A.id 0 := by
  obtain ⟨s,_,e⟩ := A.exists_section_toBd R
  let t : A →ₗ[R] A := LinearMap.id - s.comp (A.toBd_linear R).map
  have cyc x : A.Boundary (t x) := h (by simp [Cycle, t, e])
  let b : A →ₗ[R] A.boundaries.dg := t.codRestrict (A.boundaries.toSubmodule R) cyc
  refine Hom.Homotopic.of_ungraded (s.comp b) (fun x => ?_)
  have bd : b (A.d x) = A.toBd x := Subtype.ext (show t _ = A.d x by
    simp [t, Cycle.toBd (cycle_d A x)])
  simp [e, bd]
  change x - _ + _ = _
  exact sub_add_cancel ..

theorem exists_formality [Module.Projective R A.boundaries.dg] :
    ∃ f : A.Hom A.H, f.Linear R ∧ f.QI ∧ ∀ x hx, f x = A.cl x hx := by
  obtain ⟨t,dt,e⟩ := A.exists_cycle_retraction R
  let s := (A.classMap_linear R).map.comp t
  have st x (hx : A.Cycle x) : s x = A.cl x hx := congrArg A.classMap (e ⟨x,hx⟩)
  let f : A.Hom A.H := .mkZero s.toAddMonoidHom
    (fun _ _ h => A.classMap.graded (dt h))
    (fun x => by change _ = s _; rw [st _ (cycle_d ..), d_H, cl_d])
  refine ⟨f, s.map_smul, ?_, st⟩
  have : f.H = A.H.classIso (cycle_H _) := by
    ext y
    induction y using H_induction with
    | cl x hx =>
      rw [Hom.H_cl, classIso_apply]
      exact cl_congr (st x hx)
  rw [Hom.QI, this]
  exact bijective_classIso ..

theorem exists_H_representative [Module.Projective R A.H] :
    ∃ f : A.H.Hom A, f.Linear R ∧ f.QI ∧
      ∀ x, A.cl (f x) (f.cycle (cycle_H ..)) = x := by
  obtain ⟨s,ds,e⟩ := A.classMap.linear_section (A.classMap_linear R) A.surjective_classMap
  let t := (A.cycles.ι_linear R).map.comp s
  have cyc x : A.Cycle (t x) := cycle_coe (s x)
  let f : A.H.Hom A := .mkZero t.toAddMonoidHom
    (fun _ _ h => A.cycles.ι.graded (ofDeg_zero.mp ds h))
    (fun x => by rw [d_H, map_zero]; exact cyc x)
  refine ⟨f, t.map_smul, ?_, e⟩
  have he (x) : f.H (A.H.cl x (cycle_H ..)) = x := by rw [Hom.H_cl]; exact e x
  refine ⟨?_, fun x => ⟨_, he x⟩⟩
  rintro x y
  obtain ⟨x, _, rfl⟩ := A.H.exists_cl x
  obtain ⟨y, _, rfl⟩ := A.H.exists_cl y
  rw [he, he]
  exact cl_congr

private theorem cone_acyclic_of_qi {A B : DG} {f : A.Hom B} (h : f.QI) : f.Cone.Acyclic := by
  rintro ⟨x,y⟩ e
  rw [Hom.Cone.cycle_iff] at e
  change A.Cycle x ∧ f x + B.d y = 0 at e
  obtain ⟨z, rfl⟩ := f.H_injective_iff.mp h.injective x e.1
    ⟨-y, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left e.2).symm⟩
  have : B.Cycle (y + f z) := by
    rw [Cycle, map_add, f.d_apply₀, add_comm]; exact e.2
  obtain ⟨a, ha, b, eb⟩ := f.H_surjective_iff.mp h.surjective _ this
  refine ⟨(a-z,b), ?_⟩
  ext <;> simp [ha.eq, eb]

omit [A.Linear R] [B.Linear R] in
instance free_cone [Module.Free R A] [Module.Free R B] (f : A.Hom B) :
    Module.Free R f.Cone := (inferInstance : Module.Free R (A × B))

omit [A.Linear R] [B.Linear R] in
instance free_fiber [Module.Free R A] [Module.Free R B] (f : A.Hom B) :
    Module.Free R f.Fiber := (inferInstance : Module.Free R (A × B))

section PID
variable {A} [IsDomain R] [IsPrincipalIdealRing R] [Module.Free R A]

omit [A.Linear R] in
instance Sub.free (s : A.Sub) [s.Linear R] : Module.Free R s.dg :=
  free_of_injective (s.ι_linear R).map (fun _ _ => Subtype.ext)

instance free_slice (i : ℤ) : Module.Free R (A.slice i) :=
  free_of_injective (A.sliceSubmodule R i).subtype (fun _ _ => Subtype.ext)

/-- Whitehead theorem for free complexes over a PID. -/
theorem Hom.QI.he [Module.Free R B] {f : A.Hom B} (h : f.QI) (hf : f.Linear R) : HE R f := by
  let := hf.cone
  exact HE.of_cone hf ((cone_acyclic_of_qi h).contract R)
end PID

/-- Existence of a homogeneous basis. For PID the slice-freeness hypothesis
follows from freeness of total via instance above. In finite (over nontrivial),
use `Module.Finite.finite_basis` to deduce finite index set. -/
theorem exists_graded_basis [∀ i, Module.Free R (A.slice i)] :
    ∃ (ι : Type) (d : ι → ℤ) (b : Module.Basis ι R A), ∀ i, A.Deg (d i) (b i) := by
  classical
  let ι := Σ i : ℤ, Module.Free.ChooseBasisIndex R (A.slice i)
  let b i := Module.Free.chooseBasis R (A.slice i)
  let v (t : ι) : A := b t.1 t.2
  have dv t : A.Deg t.fst (v t) := (b t.1 t.2).property
  refine ⟨ι, Sigma.fst, Module.Basis.mk (v := v) ?_ ?_, ?_⟩
  · rw [linearIndependent_iff']
    intro s g e t ht
    let c := ((b t.1).coord t.2).comp (A.sliceProjLinear R t.1)
    have hc z : c (v z) = if z = t then 1 else 0 := by
      change (b t.1).coord _ (A.sliceProj _ _) = _
      by_cases h : t.1 = z.1
      · rcases t with ⟨i,t⟩
        rcases z with ⟨j,z⟩
        obtain rfl : i = j := h
        rw [show A.sliceProj i (v ⟨i,z⟩) = b i z from Subtype.ext (dv ⟨_,z⟩).eq]
        simp [Module.Basis.coord_apply, Finsupp.single_apply, ι]
      · rw [show A.sliceProj t.1 (v z) = 0 from Subtype.ext ((dv _).eq_zero h),
          map_zero, _root_.ite_eq_right (by rintro rfl; contradiction)]
    replace e := congrArg c e
    rw [map_sum, map_zero, Finset.sum_eq_single_of_mem t ht] at e
    · simpa [hc] using e
    · intro j _ hn; simp [hc,hn]
  · intro x hx
    clear hx
    induction x using DG.induction with
    | add _ _ hx hy => exact Submodule.add_mem _ hx hy
    | deg i x hx =>
      let p : A.slice i →ₗ[R] A := (A.sliceSubmodule R i).subtype
      have : ⊤ ≤ (Submodule.span R (Set.range v)).comap p := by
        rw [← (b i).span_eq, Submodule.span_le]
        rintro _ ⟨j,rfl⟩
        exact Submodule.subset_span ⟨⟨i,j⟩,rfl⟩
      exact this (show (⟨x,hx⟩ : A.slice i) ∈ (⊤ : Submodule R _) from trivial)
  · intro i; rw [Module.Basis.mk_apply]; exact dv i

omit [A.Linear R] in
theorem finite_graded_generators [Module.Finite R A] :
    ∃ (ι : Type) (_ : Finite ι) (d : ι → ℤ) (v : ι → A),
      (∀ j, A.Deg (d j) (v j)) ∧ Submodule.span R (Set.range v) = ⊤ := by
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule R A).FG)
  refine ⟨Σ x : s, ↥(A.supp x), inferInstance, fun p => p.2,
    fun p => A.part p.2 p.1, fun _ => deg_part .., top_unique ?_⟩
  rw [← hs, Submodule.span_le]
  intro x hx
  rw [← A.sum_supp x]
  exact Submodule.sum_mem _ fun i hi => Submodule.subset_span ⟨⟨⟨x,hx⟩,⟨i,hi⟩⟩, rfl⟩

theorem finite_vanish [Module.Finite R A] :
    {i | ¬ A.Vanishes i}.Finite := by
  obtain ⟨ι,_,d,v,dv,e⟩ := A.finite_graded_generators R
  refine (Set.finite_range d).subset fun i hi => ?_
  by_contra hn
  refine hi (vanishes_iff.mpr fun x => ?_)
  have hx : x ∈ Submodule.span R (Set.range v) := by simp [e]
  induction hx using Submodule.span_induction with
  | mem _ hm => obtain ⟨j,rfl⟩ := hm; exact (dv j).eq_zero (fun h => hn ⟨_,h.symm⟩)
  | zero => simp
  | add _ _ _ _ ha hb => simp [ha,hb]
  | smul _ _ _ h => simp [h]

/-- A finite subcomplex representing homology. Lift finitely many generators;
then also lift (under d) the relations they have in homology. -/
theorem exists_finite_model [IsNoetherianRing R]
    [Module.Projective R A.boundaries.dg] [Module.Finite R A.H] :
    ∃ (S : A.Sub) (_ : S.Linear R), Module.Finite R S.dg ∧ S.ι.QI := by
  obtain ⟨ι,_,d,u,du,eu⟩ := A.H.finite_graded_generators R
  choose v cv dv ev using fun i => (du i).exists_cl
  let M := Submodule.span R (Set.range v)
  have Mfg : M.FG := Submodule.fg_span (Set.finite_range _)
  have cyc : M ≤ A.cycles.toSubmodule R := by
    rw [Submodule.span_le]; rintro _ ⟨i,rfl⟩; exact cv i
  have Mp i {x} (hx : x ∈ M) : A.part i x ∈ M := by
    induction hx using Submodule.span_induction with
    | mem _ hm =>
      obtain ⟨j,rfl⟩ := hm; rw [(dv j).part]
      split
      · exact Submodule.subset_span ⟨_,rfl⟩
      · exact M.zero_mem
    | zero => simp
    | add _ _ _ _ ha hb => rw [map_add]; exact M.add_mem ha hb
    | smul _ _ _ h => rw [part_smul]; exact M.smul_mem _ h
  let b := (A.boundaries.ι_linear R).map
  let P := M.comap b
  have Pfg : P.FG := Submodule.fg_of_fg_map b
    (LinearMap.ker_eq_bot.mpr (fun _ _ => Subtype.ext))
    (Mfg.of_le (Submodule.map_comap_le ..))
  obtain ⟨s,ds,e⟩ := A.exists_section_toBd R
  let N := M ⊔ P.map s
  have le : M ≤ N := le_sup_left
  have sle {x} (hx : x ∈ P) : s x ∈ N :=
    (show P.map s ≤ N from le_sup_right) ⟨x,hx,rfl⟩
  have decomp {x} (hx : x ∈ N) :
      A.toBd x ∈ P ∧ x - s (A.toBd x) ∈ M := by
    obtain ⟨y,hy,_,⟨z,hz,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add, Cycle.toBd (cyc hy), zero_add,
      show A.toBd (s z) = z from Subtype.ext (e z), add_sub_cancel_right]
    exact ⟨hz,hy⟩
  have Nd {x} (hx : x ∈ N) : A.d x ∈ N := le (decomp hx).1
  have Np {x} (hx : x ∈ N) (i) : A.part i x ∈ N := by
    obtain ⟨y,hy,_,⟨z,hz,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add, ds.part]
    exact N.add_mem (le (Mp _ hy)) (sle (Mp _ hz))
  let S : A.Sub := ⟨N.toAddSubgroup, @Nd, @Np⟩
  let : S.Linear R := ⟨fun _ _ => N.smul_mem _⟩
  refine ⟨S, inferInstance, Module.Finite.iff_fg.mpr (Mfg.sup (Pfg.map s)), ?_, ?_⟩
  · rw [Hom.H_injective_iff]
    intro x h hb
    let y : A.boundaries.dg := ⟨x,hb⟩
    have hm := (decomp x.property).2
    rw [Cycle.toBd (show A.Cycle x from S.ι.cycle h), map_zero, sub_zero] at hm
    exact ⟨⟨s y, sle hm⟩, Subtype.ext (e y)⟩
  · let l : S.dg.H →ₗ[R] A.H := (S.ι_linear R).H.map
    change Function.Surjective l
    rw [← LinearMap.range_eq_top]
    refine top_unique ?_
    rw [← eu, Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    let x : S.dg := ⟨v i, le (Submodule.subset_span ⟨_,rfl⟩)⟩
    exact ⟨S.dg.cl x (Subtype.ext (cv i)), (S.ι.H_cl ..).trans (ev i)⟩

theorem exists_finite_he [IsDomain R] [IsPrincipalIdealRing R]
    [Module.Free R A] [Module.Finite R A.H] :
    ∃ (B : DG) (_ : Module R B) (_ : B.Linear R)
      (_ : Module.Finite R B) (_ : Module.Free R B)
      (f : B.Hom A), f.HE R := by
  obtain ⟨S,_,_,qi⟩ := A.exists_finite_model R
  exact ⟨S.dg, inferInstance, inferInstance, inferInstance, inferInstance,
    S.ι, qi.he R (S.ι_linear R)⟩

theorem exists_finite_he_int [Module.Free ℤ A] [Module.Finite ℤ A.H] :
    ∃ (B : DG) (_ : Module.Finite ℤ B) (_ : Module.Free ℤ B)
      (f : B.Hom A), f.HE ℤ := by
  obtain ⟨S,_,_,qi⟩ := A.exists_finite_model ℤ
  exact ⟨S.dg, inferInstance, inferInstance, S.ι, qi.he ℤ (S.ι_linear ℤ)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG
