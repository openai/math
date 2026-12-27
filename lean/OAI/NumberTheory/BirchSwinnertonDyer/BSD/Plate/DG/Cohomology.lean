module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Quotient

/-!
# Cohomology

The cohomology `A.H` as a DG (zero differential). We only use its universal
property as quotient of cycles by boundaries; an abstract model tempers
unfolding in large applications. All sign conventions inherited.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace DG

variable {A B C : DG} {i j : ℤ} {R S : Type} [CommRing R] [CommRing S]

def cycles (A : DG) : A.Sub where
  carrier := {x | A.Cycle x}
  zero_mem' := cycle_zero _
  add_mem' := Cycle.add
  neg_mem' := Cycle.neg
  d_mem' _ _ := cycle_d ..
  part_mem' _ := Cycle.part

def boundaries (A : DG) : A.Sub where
  carrier := {x | A.Boundary x}
  zero_mem' := boundary_zero _
  add_mem' := Boundary.add
  neg_mem' := Boundary.neg
  d_mem' _ _ := boundary_d ..
  part_mem' _ := Boundary.part

@[simp] theorem mem_cycles {x} : x ∈ A.cycles ↔ A.Cycle x := Iff.rfl
@[simp] theorem mem_boundaries {x} : x ∈ A.boundaries ↔ A.Boundary x := Iff.rfl

instance [Module R A] [A.Linear R] : A.cycles.Linear R := ⟨fun _ _ h => Cycle.smul h _⟩
instance [Module R A] [A.Linear R] : A.boundaries.Linear R := ⟨fun _ _ h => Boundary.smul h _⟩

theorem boundaries_le_cycles : A.boundaries ≤ A.cycles := fun _ => Boundary.cycle

@[simp] theorem cycle_coe (x : A.cycles.dg) : A.Cycle x := x.prop
@[simp] theorem d_cycles (x : A.cycles.dg) : A.cycles.dg.d x = 0 := Subtype.ext x.prop

structure HModel (A : DG) where
  obj : DG
  q : A.cycles.dg.Hom obj
  onto : Function.Surjective q
  kernel (x : A.cycles.dg) : q x = 0 ↔ A.Boundary x
  mod (R : Type) [CommRing R] [Module R A] [A.Linear R] : Module R obj
  lin (R : Type) [CommRing R] [Module R A] [A.Linear R] :
    letI := mod R
    q.Linear R

theorem has_model (A : DG) : Nonempty (HModel A) :=
  ⟨{
    obj := A.cycles.layer A.boundaries
    q := A.cycles.π A.boundaries
    onto := A.cycles.surjective_π _
    kernel := fun _ => A.cycles.π_eq_zero _
    mod := fun _ _ _ _ => inferInstance
    lin := fun R _ _ _ => A.cycles.π_linear _ R
  }⟩

def hModel (A : DG) : HModel A := Classical.choice (has_model A)

/-- Cohomology, graded, with differential zero. -/
@[instance_reducible]
def H (A : DG) : DG :=
  A.hModel.obj.rez (A.hModel.mod ℤ).smul (int_smul_eq_zsmul _)

def classMap (A : DG) : A.cycles.dg.Hom A.H where
  toAddMonoidHom := A.hModel.q.toAddMonoidHom
  map_deg _ _ h := A.hModel.q.deg h
  d_map x := A.hModel.q.d_apply₀ x

theorem surjective_classMap (A : DG) : Function.Surjective A.classMap := A.hModel.onto

theorem classMap_eq_zero (x : A.cycles.dg) : A.classMap x = 0 ↔ A.Boundary x :=
  A.hModel.kernel x

instance [Module R A] [A.Linear R] : Module R A.H := A.hModel.mod R

theorem classMap_linear (A : DG) (R : Type) [CommRing R] [Module R A] [A.Linear R] :
    A.classMap.Linear R :=
  A.hModel.lin R

instance [Module R A] [A.Linear R] : A.H.Linear R :=
  .of_surjective A.classMap A.surjective_classMap (A.classMap_linear R)

@[simp] theorem d_H (A : DG) (x) : A.H.d x = 0 := by
  obtain ⟨x,rfl⟩ := A.surjective_classMap x
  simp

@[simp] theorem cycle_H (A : DG) (x) : A.H.Cycle x := d_H A x

theorem Vanishes.H (h : A.Vanishes i) : A.H.Vanishes i :=
  (h.of_injective A.cycles.ι A.cycles.injective_ι).of_surjective A.classMap A.surjective_classMap

theorem GE.H (h : A.GE i) : A.H.GE i := fun _ e => (h e).H
theorem LE.H (h : A.LE i) : A.H.LE i := fun _ e => (h e).H

section Class

/-- Class of a cycle. -/
def cl (A : DG) (x) (h : A.Cycle x) : A.H :=
  A.classMap ⟨x,h⟩

theorem exists_cl (A : DG) (a : A.H) : ∃ x h, A.cl x h = a := by
  obtain ⟨⟨x,h⟩,rfl⟩ := A.surjective_classMap a
  exact ⟨x,h,rfl⟩

@[elab_as_elim]
theorem H_induction {P : A.H → Prop} (a) (cl : ∀ x h, P (A.cl x h)) : P a := by
  obtain ⟨x,h,rfl⟩ := A.exists_cl a
  exact cl x h

theorem classMap_apply (A : DG) (x) : A.classMap x = A.cl x (cycle_coe x) := rfl

variable {x y : A}

theorem cl_congr {hx : A.Cycle x} {hy : A.Cycle y} (e : x = y) :
    A.cl x hx = A.cl y hy := by subst x; rfl

@[simp] theorem cl_zero (A : DG) : A.cl 0 (cycle_zero _) = 0 := map_zero A.classMap

theorem cl_add (hx : A.Cycle x) (hy : A.Cycle y) :
    A.cl (x+y) (hx.add hy) = A.cl x hx + A.cl y hy :=
  map_add A.classMap ⟨x,hx⟩ ⟨y,hy⟩

theorem cl_sub (hx : A.Cycle x) (hy : A.Cycle y) :
    A.cl (x-y) (hx.sub hy) = A.cl x hx - A.cl y hy :=
  map_sub A.classMap ⟨x,hx⟩ ⟨y,hy⟩

theorem cl_neg (hx : A.Cycle x) : A.cl (-x) hx.neg = -A.cl x hx :=
  map_neg A.classMap ⟨x,hx⟩

theorem cl_tw (hx : A.Cycle x) (i) :
    A.cl (tw i x) (hx.tw i) = tw i (A.cl x hx) := by
  unfold cl
  rw [← map_tw]
  exact congrArg _ (Subtype.ext (Sub.coe_tw i (⟨x,hx⟩ : A.cycles.dg)).symm)

theorem cl_smul [Module R A] [A.Linear R] (hx : A.Cycle x) (r : R) :
    A.cl (r • x) (hx.smul r) = r • A.cl x hx :=
  (A.classMap_linear R).map_smul r ⟨x,hx⟩

@[simp] theorem part_cl (hx : A.Cycle x) (i) :
    A.H.part i (A.cl x hx) = A.cl (A.part i x) (hx.part i) :=
  A.classMap.part_apply₀ i ⟨x,hx⟩

@[simp] theorem odd_cl (hx : A.Cycle x) :
    A.H.odd (A.cl x hx) = A.cl (A.odd x) hx.odd := by
  rw [cl,Hom.odd_apply₀,classMap_apply]
  exact cl_congr (Sub.coe_odd _)

@[simp] theorem par_cl (hx : A.Cycle x) (i) :
    A.H.par i (A.cl x hx) = A.cl (A.par i x) (hx.par i) := by
  rw [cl,A.classMap.graded.par,classMap_apply]
  exact cl_congr (Sub.coe_par ..)

theorem cl_sum {I : Type*} (s : Finset I) (f : I → A) (h : ∀ i, A.Cycle (f i)) :
    A.cl (∑ i ∈ s, f i) (cycle_sum (fun i _ => h i)) = ∑ i ∈ s, A.cl (f i) (h i) := by
  unfold cl
  rw [← map_sum]
  apply congrArg; ext; simp

@[simp] theorem cl_eq_zero (hx : A.Cycle x) : A.cl x hx = 0 ↔ A.Boundary x :=
  classMap_eq_zero ⟨x,hx⟩

@[simp] theorem cl_d (A : DG) (x) : A.cl (A.d x) (cycle_d ..) = 0 := by simp

theorem cl_eq (hx : A.Cycle x) (hy : A.Cycle y) :
    A.cl x hx = A.cl y hy ↔ A.Boundary (x-y) := by
  rw [← sub_eq_zero, ← cl_sub, cl_eq_zero]

theorem Deg.cl (dx : A.Deg i x) (hx : A.Cycle x) : A.H.Deg i (A.cl x hx) :=
  A.classMap.deg₀ (Sub.dg_deg.mpr dx)

theorem Deg.exists_cl {a : A.H} (da : A.H.Deg i a) :
    ∃ x h, A.Deg i x ∧ A.cl x h = a := by
  obtain ⟨x,h,rfl⟩ := A.exists_cl a
  exact ⟨_,h.part i,deg_part ..,(part_cl h i).symm.trans da.eq⟩

end Class

theorem vanishes_H_iff :
    A.H.Vanishes i ↔ ∀ x, A.Deg i x → A.Cycle x → A.Boundary x := by
  refine ⟨fun h x dx cx => (cl_eq_zero cx).mp (h (dx.cl cx)), ?_⟩
  intro h a da
  obtain ⟨x,cx,dx,rfl⟩ := da.exists_cl
  exact (cl_eq_zero cx).mpr (h x dx cx)

theorem acyclic_iff : A.Acyclic ↔ ∀ a : A.H, a = 0 := by
  constructor
  · intro h a
    obtain ⟨x,hx,rfl⟩ := A.exists_cl a
    exact (cl_eq_zero hx).mpr (h hx)
  · intro h x hx
    exact (cl_eq_zero hx).mp (h _)

theorem Acyclic.subsingleton (h : A.Acyclic) : Subsingleton A.H :=
  ⟨fun x y => (acyclic_iff.mp h x).trans (acyclic_iff.mp h y).symm⟩

theorem acyclic_iff_vanishes : A.Acyclic ↔ ∀ i, A.H.Vanishes i := by
  rw [acyclic_iff]
  exact ⟨fun h _ a _ => h a, fun h a => part_ext (by intro i; rw [(h i).part,map_zero])⟩

namespace Hom

def cycles (f : A.Hom B i) : A.cycles.dg.Hom B.cycles.dg i :=
  f.restrict _ _ fun _ => f.cycle

@[simp] theorem coe_cycles (f : A.Hom B i) (x) : (f.cycles x : B) = f x := rfl

/-- Induced homogeneous map on cohomology. -/
def H (f : A.Hom B i) : A.H.Hom B.H i :=
  A.classMap.desc (B.classMap.composeLeft f.cycles) A.surjective_classMap
    (fun x h => (classMap_eq_zero _).mpr (f.boundary ((classMap_eq_zero x).mp h)))

theorem H_classMap (f : A.Hom B i) (x) :
    f.H (A.classMap x) = B.classMap (f.cycles x) :=
  A.classMap.desc_apply ..

@[simp] theorem H_cl (f : A.Hom B i) (x) (hx : A.Cycle x) :
    f.H (A.cl x hx) = B.cl (f x) (f.cycle hx) :=
  f.H_classMap ⟨x,hx⟩

@[simp] theorem H_id (A : DG) : A.id.H = A.H.id := by
  apply ext; intro a
  induction a using H_induction
  simp

@[simp] theorem H_compose (f : B.Hom C j) (g : A.Hom B i) :
    (f.compose g).H = f.H.compose g.H := by
  apply ext; intro a
  induction a using H_induction
  simp

@[simp] theorem H_cast (f : A.Hom B i) (e : i = j) :
    (f.cast e).H = f.H.cast e := by subst j; rfl

@[simp] theorem H_comp (f : B.Hom C) (g : A.Hom B) :
    (f.comp g).H = f.H.comp g.H :=
  f.H_compose g

@[simp] theorem H_composeLeft (f : B.Hom C) (g : A.Hom B i) :
    (f.composeLeft g).H = f.H.composeLeft g.H := by
  rw [composeLeft,H_cast,H_compose]; rfl

@[simp] theorem H_composeRight (f : B.Hom C i) (g : A.Hom B) :
    (f.composeRight g).H = f.H.composeRight g.H := by
  rw [composeRight,H_cast,H_compose]; rfl

@[simp] theorem H_zero : (0 : A.Hom B i).H = 0 := by
  apply ext; intro a
  induction a using H_induction
  simp

@[simp] theorem H_add (f g : A.Hom B i) : (f+g).H = f.H + g.H := by
  apply ext; intro a
  obtain ⟨x,hx,rfl⟩ := A.exists_cl a
  rw [add_apply,H_cl,H_cl,H_cl]
  exact cl_add ..

def toH : A.Hom B i →+ A.H.Hom B.H i :=
  .mk' H H_add

@[simp] theorem H_neg (f : A.Hom B i) : (-f).H = -f.H := map_neg toH f
@[simp] theorem H_sub (f g : A.Hom B i) : (f-g).H = f.H - g.H := map_sub toH f g

theorem H_sum {I : Type*} (s : Finset I) (f : I → A.Hom B i) :
    (∑ k ∈ s, f k).H = ∑ k ∈ s, (f k).H :=
  map_sum toH ..

@[simp] theorem H_smul [Module R B] [B.Linear R] (r : R) (f : A.Hom B i) :
    (r • f).H = r • f.H := by
  apply ext; intro a
  obtain ⟨x,hx,rfl⟩ := A.exists_cl a
  rw [smul_apply,H_cl,H_cl]
  exact cl_smul ..

@[simp] theorem H_tw (j) (f : A.Hom B i) : (tw j f).H = tw j f.H := map_tw toH ..

theorem Semilinear.H [Module R A] [Module S B] [A.Linear R] [B.Linear S]
    {σ : R →+* S} {f : A.Hom B i} (hf : f.Semilinear σ) : f.H.Semilinear σ := by
  intro r a
  obtain ⟨x,hx,rfl⟩ := A.exists_cl a
  rw [← cl_smul,H_cl,H_cl,← cl_smul]
  exact cl_congr (hf r x)

@[simp] theorem H_scale (A : DG) (R : Type) [CommRing R] [Module R A] [A.Linear R] (r) :
    (A.scale R r).H = A.H.scale R r := by
  apply ext; intro a
  obtain ⟨x,hx,rfl⟩ := A.exists_cl a
  rw [H_cl,scale_apply _ _ _ (A.cl x hx)]
  exact cl_smul ..

@[simp] theorem H_differential : A.differential.H = 0 := by
  apply ext; intro a
  obtain ⟨x,hx,rfl⟩ := A.exists_cl a
  rw [H_cl, zero_apply]
  exact cl_d A x

/-- Pointwise equality on cycles, modulo boundaries, characterizes
equality on cohomology (even with heterogeneous degrees). -/
theorem H_eq_iff (f : A.Hom B i) (g : A.Hom B j) :
    (∀ a, f.H a = g.H a) ↔ ∀ x, A.Cycle x → B.Boundary (f x - g x) := by
  constructor
  · intro h x hx
    have := h (A.cl x hx)
    rwa [H_cl,H_cl,cl_eq] at this
  · intro h a
    obtain ⟨x,hx,rfl⟩ := A.exists_cl a
    rw [H_cl,H_cl,cl_eq]
    exact h x hx

theorem H_congr {f : A.Hom B i} {g : A.Hom B j} (h : ∀ x, f x = g x) :
    ∀ a, f.H a = g.H a :=
  (H_eq_iff f g).mpr (by simp [h])

/-- Homotopic maps induce the same map on cohomology. -/
theorem H_homotopy (f g : A.Hom B i) (s : A →+ B)
    (h : ∀ x, f x - g x = B.d (s x) + tw i (s (A.d x))) :
    f.H = g.H := by
  apply ext
  apply (H_eq_iff f g).mpr
  intro x hx
  simp [h,hx.eq]

theorem H_leftInverse {f : A.Hom B i} {g : B.Hom A j}
    (h : Function.LeftInverse g f) :
    Function.LeftInverse g.H f.H := by
  intro a
  obtain ⟨x,hx,rfl⟩ := A.exists_cl a
  rw [H_cl,H_cl]
  exact cl_congr (h x)

theorem H_comm {D : DG} {k l} {f : A.Hom B i} {g : B.Hom D j}
    {h : A.Hom C k} {t : C.Hom D l}
    (e : ∀ x, g (f x) = t (h x)) :
    ∀ a, g.H (f.H a) = t.H (h.H a) := by
  intro a
  obtain ⟨x,hx,rfl⟩ := A.exists_cl a
  simp [e]

theorem H_injective_iff (f : A.Hom B i) :
    Function.Injective f.H ↔ ∀ x, A.Cycle x → B.Boundary (f x) → A.Boundary x := by
  rw [injective_iff_map_eq_zero f.H]
  constructor
  · intro h x hx
    simpa using h (A.cl x hx)
  · intro h a
    obtain ⟨x,hx,rfl⟩ := A.exists_cl a
    simpa using h x hx

theorem H_surjective_iff (f : A.Hom B i) :
    Function.Surjective f.H ↔
      ∀ y, B.Cycle y → ∃ x, A.Cycle x ∧ B.Boundary (y - f x) := by
  constructor
  · intro h y hy
    obtain ⟨a,e⟩ := h (B.cl y hy)
    obtain ⟨x,hx,rfl⟩ := A.exists_cl a
    rw [H_cl,eq_comm,cl_eq] at e
    exact ⟨x,hx,e⟩
  · intro h b
    obtain ⟨y,hy,rfl⟩ := B.exists_cl b
    obtain ⟨x,hx,e⟩ := h y hy
    exact ⟨A.cl x hx,by rwa [H_cl,eq_comm,cl_eq]⟩

/-- Quasi-isomorphism, also for maps shifting the degree. -/
def QI (f : A.Hom B i) : Prop := Function.Bijective f.H

theorem qi_iff (f : A.Hom B i) :
    f.QI ↔ Function.Injective f.H ∧ Function.Surjective f.H := Iff.rfl

variable {f : A.Hom B i} {g : B.Hom C j}

theorem QI.bijective (h : f.QI) : Function.Bijective f.H := h

theorem QI.injective (h : f.QI) : Function.Injective f.H := h.1
theorem QI.surjective (h : f.QI) : Function.Surjective f.H := h.2

@[simp] theorem qi_id (A : DG) : A.id.QI := by rw [QI,H_id]; exact Function.bijective_id

theorem QI.compose (hg : g.QI) (hf : f.QI) : (g.compose f).QI := by
  rw [QI,H_compose]
  exact hg.bijective.comp hf.bijective

theorem QI.compose_left_iff (hg : g.QI) : (g.compose f).QI ↔ f.QI := by
  rw [QI,H_compose]
  exact hg.bijective.of_comp_iff' f.H

theorem QI.compose_right_iff (hf : f.QI) : (g.compose f).QI ↔ g.QI := by
  rw [QI,H_compose]
  exact hf.bijective.of_comp_iff g.H

theorem QI.comp {f : A.Hom B} {g : B.Hom C} (hg : g.QI) (hf : f.QI) :
    (g.comp f).QI :=
  hg.compose hf

theorem QI.comp_left_iff {f : A.Hom B} {g : B.Hom C} (hg : g.QI) :
    (g.comp f).QI ↔ f.QI := hg.compose_left_iff

theorem QI.comp_right_iff {f : A.Hom B} {g : B.Hom C} (hf : f.QI) :
    (g.comp f).QI ↔ g.QI := hf.compose_right_iff

@[simp] theorem qi_cast (e : i = j) : (f.cast e).QI ↔ f.QI := by subst j; rfl

theorem QI.composeLeft {g : B.Hom C} (hg : g.QI) (hf : f.QI) :
    (g.composeLeft f).QI :=
  (qi_cast _).mpr (hg.compose hf)

theorem QI.composeRight {f : A.Hom B} (hg : g.QI) (hf : f.QI) :
    (g.composeRight f).QI :=
  (qi_cast _).mpr (hg.compose hf)

theorem qi_of_bijective (f : A.Hom B i) (h : Function.Bijective f) : f.QI :=
  Function.bijective_iff_has_inverse.mpr
    ⟨(f.inverse h).H, H_leftInverse (f.inverse_apply h), H_leftInverse (f.apply_inverse h)⟩

theorem QI.acyclic_iff (h : f.QI) : A.Acyclic ↔ B.Acyclic := by
  rw [DG.acyclic_iff,DG.acyclic_iff]
  constructor
  · intro a y
    obtain ⟨x,rfl⟩ := h.surjective y
    rw [a x,map_zero]
  · intro b x
    apply h.injective
    rw [map_zero]; exact b _

theorem qi_of_acyclic (f : A.Hom B i) (a : A.Acyclic) (b : B.Acyclic) : f.QI :=
  ⟨fun _ _ _ => @Subsingleton.elim _ a.subsingleton _ _, fun _ => ⟨0,@Subsingleton.elim _ b.subsingleton _ _⟩⟩

end Hom

namespace Pair

/-- The pairing on cohomology. -/
def H (p : A.Pair B C) : A.H.Pair B.H C.H :=
  ((p.restrict A.cycles B.cycles C.cycles (fun _ hx _ hy => p.cycle hx hy)).post C.classMap).desc
    A.classMap B.classMap A.surjective_classMap B.surjective_classMap
    (fun x y h => (classMap_eq_zero _).mpr (p.boundary_left ((classMap_eq_zero x).mp h) y.prop))
    (fun x y h => (classMap_eq_zero _).mpr (p.boundary_right x.prop ((classMap_eq_zero y).mp h)))

@[simp] theorem H_cl (p : A.Pair B C) (x) (hx : A.Cycle x) (y) (hy : B.Cycle y) :
    p.H (A.cl x hx) (B.cl y hy) = C.cl (p x y) (p.cycle hx hy) := by
  rw [cl,cl,H,desc_apply]
  rfl

theorem Bilinear.H [Module R A] [Module R B] [Module R C] [A.Linear R] [B.Linear R] [C.Linear R]
    {p : A.Pair B C} (hp : p.Bilinear R) : p.H.Bilinear R where
  smul_left _ a b := by
    obtain ⟨x,hx,rfl⟩ := A.exists_cl a
    obtain ⟨y,hy,rfl⟩ := B.exists_cl b
    rw [← cl_smul,H_cl,H_cl,← cl_smul]
    exact cl_congr (hp.smul_left ..)
  smul_right _ a b := by
    obtain ⟨x,hx,rfl⟩ := A.exists_cl a
    obtain ⟨y,hy,rfl⟩ := B.exists_cl b
    rw [← cl_smul,H_cl,H_cl,← cl_smul]
    exact cl_congr (hp.smul_right ..)

@[simp] theorem H_flip (p : A.Pair B C) : p.flip.H = p.H.flip := by
  apply ext
  intro b a
  induction b using DG.induction with
  | add _ _ h h' => simp [h,h']
  | deg j b db =>
    rw [p.H.flip_left db]
    obtain ⟨y,hy,dy,rfl⟩ := db.exists_cl
    obtain ⟨x,hx,rfl⟩ := A.exists_cl a
    rw [H_cl,par_cl,H_cl]
    exact cl_congr (p.flip_left dy _)

variable {A' B' C' : DG}

@[simp] theorem H_compose {k} (p : A.Pair B C)
    (f : A'.Hom A i) (g : B'.Hom B j) (h : C.Hom C' k) (e) :
    (p.compose f g h e).H = p.H.compose f.H g.H h.H e := by
  apply ext
  intro a b
  induction a using H_induction
  induction b using H_induction
  simp

@[simp] theorem H_comp (p : A.Pair B C) (f : A'.Hom A) (g : B'.Hom B) :
    (p.comp f g).H = p.H.comp f.H g.H := by rw [comp,H_compose,Hom.H_id]; rfl

@[simp] theorem H_post (p : A.Pair B C) (h : C.Hom C') :
    (p.post h).H = p.H.post h.H := by rw [post,H_compose,Hom.H_id,Hom.H_id]; rfl

theorem H_left (p : A.Pair B C) (x) (dx : A.Deg i x) (hx) :
    (p.left x dx hx).H = p.H.left (A.cl x hx) (dx.cl hx) (cycle_H ..) := by
  apply Hom.ext
  intro b
  induction b using H_induction
  simp

theorem H_right (p : A.Pair B C) (y) (dy : B.Deg i y) (hy) :
    (p.right y dy hy).H = p.H.right (B.cl y hy) (dy.cl hy) (cycle_H ..) := by
  rw [right,H_left]
  simp [right]

end Pair

/-- Degree-`i` cohomology group as a type. -/
abbrev Hi (A : DG) (i : ℤ) : Type := A.H.slice i

def Hom.Hi (f : A.Hom B) (i) : A.Hi i →+ B.Hi i := f.H.slice i

@[simp] theorem Hom.coe_Hi (f : A.Hom B) (i x) : (f.Hi i x : B.H) = f.H x := rfl

theorem Hom.qi_iff_Hi (f : A.Hom B) :
    f.QI ↔ ∀ i, Function.Bijective (f.Hi i) :=
  f.H.bijective_iff_slice

section Formal

variable (A : DG)

/-- If differential-zero, taking classes is an isomorphism to cohomology. -/
def classIso (h : ∀ x, A.Cycle x) : A.Hom A.H :=
  A.classMap.comp (A.id.codRestrict A.cycles h)

@[simp] theorem classIso_apply (h) (x) : A.classIso h x = A.cl x (h x) := rfl

theorem bijective_classIso (h) : Function.Bijective (A.classIso h) := by
  constructor
  · intro x y e
    obtain ⟨z,hz⟩ := (cl_eq (h x) (h y)).mp e
    exact sub_eq_zero.mp (hz.symm.trans (Cycle.eq (h z)))
  · intro a
    obtain ⟨x,_,rfl⟩ := A.exists_cl a
    exact ⟨x,rfl⟩

theorem classIso_linear (R : Type) [CommRing R] [Module R A] [A.Linear R] (h) :
    (A.classIso h).Linear R :=
  fun r x => cl_smul (h x) r

end Formal

theorem Hom.qi_iff_bijective (f : A.Hom B i) (h : ∀ x, A.Cycle x) (h' : ∀ x, B.Cycle x) :
    f.QI ↔ Function.Bijective f := by
  have e : f.H ∘ A.classIso h = B.classIso h' ∘ f := by ext; simp
  rw [QI, ← (A.bijective_classIso h).of_comp_iff, e,
    (B.bijective_classIso h').of_comp_iff']

end DG
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
