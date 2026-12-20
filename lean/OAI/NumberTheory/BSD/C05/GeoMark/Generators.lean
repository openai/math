module

public import OAI.NumberTheory.BSD.C05.GeoMark.VModel
public import OAI.NumberTheory.BSD.Cat.Mat.CopowerTensor
public import OAI.NumberTheory.BSD.C05.TensorWall.Frame

/-!
# Coefficient object realization: generators

Given a coefficient object for each finite axis type, realize the
vector spaces of `VModel` in the stage by copowers of those coefficients.
Then check all the frame conditions on generators coming from
vectors (jointly epic). Coefficients must have the right volume
and be coherent with reindexing and tensor.

Here we construct data at a single level and prove the rules used
to compute diagrams at that level.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD.C05.GeoMark

-- Performance (Kalg)
attribute [-instance] IntermediateField.instSMulSubtypeMem
  IntermediateField.instMulActionSubtypeMem
  IntermediateField.instDistribMulActionSubtypeMem
  IntermediateField.instSMulWithZeroSubtypeMem
  IntermediateField.instMulActionWithZeroSubtypeMem
  IntermediateField.instModuleSubtypeMem
  IntermediateField.instAlgebraSubtypeMem
  Subsemiring.instModuleSubtypeMem

structure Coeff (C : Stage) [C.Tensor] where
  B (ι : Type) [Finite ι] : C.Obj
  re {ι κ : Type} [Finite ι] [Finite κ] : (ι ≃ κ) → (B ι ⟶ₒ B κ)
  j (ι κ : Type) [Finite ι] [Finite κ] : B ι ⊗ₒ B κ ⟶ₒ B (ι ⊕ κ)
  un : C.unit ⟶ₒ B Empty
  j_epi (ι κ : Type) [Finite ι] [Finite κ] : Function.Surjective (j ι κ)
  un_epi : Function.Surjective un
  refl (ι : Type) [Finite ι] : re (.refl ι) = (B ι).id
  trans {ι κ σ : Type} [Finite ι] [Finite κ] [Finite σ] (e : ι ≃ κ) (f : κ ≃ σ) :
    re (e.trans f) = re f ∘ₒ re e
  sumCongr {ι κ ι' κ' : Type} [Finite ι] [Finite κ] [Finite ι'] [Finite κ']
      (e : ι ≃ ι') (f : κ ≃ κ') :
    re (e.sumCongr f) ∘ₒ j ι κ = j ι' κ' ∘ₒ re e ⊗ₕ re f
  assoc (ι κ σ : Type) [Finite ι] [Finite κ] [Finite σ] :
    re (Equiv.sumAssoc ι κ σ) ∘ₒ j (ι ⊕ κ) σ ∘ₒ j ι κ ⊗ₕ (B σ).id =
      j ι (κ ⊕ σ) ∘ₒ (B ι).id ⊗ₕ j κ σ ∘ₒ (Obj.assoc ..).hom
  braid (ι κ : Type) [Finite ι] [Finite κ] :
    re (Equiv.sumComm ι κ) ∘ₒ j ι κ = j κ ι ∘ₒ (Obj.braid ..).hom
  unitLeft (ι : Type) [Finite ι] :
    re (Equiv.emptySum Empty ι) ∘ₒ j Empty ι ∘ₒ un ⊗ₕ (B ι).id = (Obj.unitLeft _).hom
  unitRight (ι : Type) [Finite ι] :
    re (Equiv.sumEmpty ι Empty) ∘ₒ j ι Empty ∘ₒ (B ι).id ⊗ₕ un = (Obj.unitRight _).hom

structure Layer (C : Stage) [C.Tensor] (M : MarkAlg) where
  c : Color
  d : VModel M
  b : Coeff C
  k : C.KLin Kalg

namespace Layer
variable {C : Stage} [C.Tensor] {M : MarkAlg} (L : Layer C M)
variable {ι κ σ : Type} [Finite ι] [Finite κ] [Finite σ]

abbrev obj (A : Herm ι ℚ) : C.Obj :=
  L.k.copower (L.d.V A) (L.b.B ι)

/-- Generator corresponding to a vector. Defined on *all* raw values,
using `proj` linear projection. -/
def gen (A : Herm ι ℚ) (x : MarkVal) : L.b.B ι ⟶ₒ L.obj A :=
  L.k.copIn _ (L.d.proj A x)

/-- Multiplication by a raw value, e.g. a marker. -/
def act (u : MarkVal) (A A' : Herm ι ℚ) : L.obj A ⟶ₒ L.obj A' :=
  L.k.copMap (L.d.via A A' (LinearMap.mul Kalg MarkVal u)) (L.b.B ι).id

def re (e : ι ≃ κ) (A : Herm ι ℚ) (B : Herm κ ℚ) : L.obj A ⟶ₒ L.obj B :=
  L.k.copMap (L.d.via A B (shift L.c e.toEmbedding).toLinearMap) (L.b.re e)

def join (A : Herm ι ℚ) (B : Herm κ ℚ) (S : Herm (ι ⊕ κ) ℚ) :
    L.obj A ⊗ₒ L.obj B ⟶ₒ L.obj S :=
  L.k.copJoin (L.d.prod L.c A B S) (L.b.j ι κ)

def one : C.unit ⟶ₒ L.obj (0 : Herm Empty ℚ) :=
  L.gen 0 1 ∘ₒ L.b.un

def frame : TensorWall.Frame ℚ C where
  obj := L.obj
  wall p := L.act (L.d.wall p)
  reindex e _ _ _ := L.re e _ _
  join _ := L.join _ _ _
  one := L.one

def mark : L.frame.Mark M where
  act a := L.act (L.d.read a)

variable {A : Herm ι ℚ} {B : Herm κ ℚ} {x y : MarkVal}

theorem vol (A : Herm ι ℚ) :
    (L.obj A).vol = Module.finrank Kalg (L.d.V A) * (L.b.B ι).vol :=
  L.k.vol_copower ..

theorem gen_coe (x : L.d.V A) : L.gen A x = L.k.copIn _ x := by
  rw [gen,VModel.proj_coe]

theorem gen_zero (A : Herm ι ℚ) : L.gen A 0 = 0 := by
  simp [gen]

theorem gen_add (A : Herm ι ℚ) (x y : MarkVal) : L.gen A (x+y) = L.gen A x + L.gen A y := by
  unfold gen
  rw [map_add, Scalars.copIn_add]

theorem gen_smul (A : Herm ι ℚ) (s : Kalg) (x : MarkVal) :
    L.gen A (s • x) = L.k.map _ s ∘ₒ L.gen A x := by
  unfold gen
  rw [map_smul, Scalars.copIn_smul]
  rfl

theorem act_gen (hx : x ∈ L.d.V A) (u : MarkVal) (A' : Herm ι ℚ) :
    L.act u A A' ∘ₒ L.gen A x = L.gen A' (u*x) := by
  unfold act gen
  rw [Scalars.copMap_copIn,Hom.comp_id,L.d.via_proj _ _ hx]
  rfl

theorem re_gen (hx : x ∈ L.d.V A) (e : ι ≃ κ) (B : Herm κ ℚ) :
    L.re e A B ∘ₒ L.gen A x =
      L.gen B (shift L.c e.toEmbedding x) ∘ₒ L.b.re e := by
  unfold re gen
  rw [Scalars.copMap_copIn,L.d.via_proj _ _ hx]
  rfl

theorem join_gen (hx : x ∈ L.d.V A) (hy : y ∈ L.d.V B) (S : Herm (ι ⊕ κ) ℚ) :
    L.join A B S ∘ₒ L.gen A x ⊗ₕ L.gen B y =
      L.gen S (pair L.c ι κ x y) ∘ₒ L.b.j ι κ := by
  unfold join gen
  rw [KLin.copJoin_copIn,L.d.prod_proj _ _ hx hy]

variable {Z : C.Obj}

theorem gen_ext {f g : L.obj A ⟶ₒ Z}
    (h : ∀ x ∈ L.d.V A, f ∘ₒ L.gen A x = g ∘ₒ L.gen A x) :
    f = g := by
  exact L.k.cop_ext fun x => L.gen_coe x ▸ h x x.property

theorem ext_two {f g : L.obj A ⊗ₒ L.obj B ⟶ₒ Z}
    (h : ∀ x ∈ L.d.V A, ∀ y ∈ L.d.V B,
      f ∘ₒ L.gen A x ⊗ₕ L.gen B y = g ∘ₒ L.gen A x ⊗ₕ L.gen B y) : f = g := by
  apply L.k.cop_tens_ext
  intro x y
  rw [← L.gen_coe, ← L.gen_coe]
  exact h x x.property y y.property

theorem ext_left {X : C.Obj} {f g : L.obj A ⊗ₒ X ⟶ₒ Z}
    (h : ∀ x ∈ L.d.V A, f ∘ₒ L.gen A x ⊗ₕ X.id = g ∘ₒ L.gen A x ⊗ₕ X.id) : f = g :=
  X.tensRight.cop_ext L.k.toScalars fun x =>
    show _ ∘ₒ _ ⊗ₕ _ = _ ∘ₒ _ ⊗ₕ _ from L.gen_coe x ▸ h x x.property

theorem ext_right {X : C.Obj} {f g : X ⊗ₒ L.obj A ⟶ₒ Z}
    (h : ∀ x ∈ L.d.V A, f ∘ₒ X.id ⊗ₕ L.gen A x = g ∘ₒ X.id ⊗ₕ L.gen A x) : f = g :=
  X.tensLeft.cop_ext L.k.toScalars fun x =>
    show _ ∘ₒ _ ⊗ₕ _ = _ ∘ₒ _ ⊗ₕ _ from L.gen_coe x ▸ h x x.property

theorem ext_three {D : Herm σ ℚ} {f g : (L.obj A ⊗ₒ L.obj B) ⊗ₒ L.obj D ⟶ₒ Z}
    (h : ∀ x ∈ L.d.V A, ∀ y ∈ L.d.V B, ∀ z ∈ L.d.V D,
      f ∘ₒ (L.gen A x ⊗ₕ L.gen B y) ⊗ₕ L.gen D z =
      g ∘ₒ (L.gen A x ⊗ₕ L.gen B y) ⊗ₕ L.gen D z) : f = g := by
  apply (L.obj D).tensRight.cop_tens_ext L.k.toScalars
  intro x y
  rw [← L.gen_coe, ← L.gen_coe, tensRight_map]
  apply L.ext_right
  intro z hz
  simp only [Hom.assoc, Hom.tens_comp_tens, Hom.comp_id, Hom.id_comp]
  exact h x x.property y y.property z hz

/-! ### Range tests -/

theorem range_test {U : Z.Cut} (f : L.obj A ⟶ₒ Z)
    (h : ∀ x ∈ L.d.V A, ∀ t, (f ∘ₒ L.gen A x) t ∈ U) : f.range ≤ U := by
  have e : U.proj ∘ₒ f = 0 := by
    apply L.gen_ext
    intro x hx
    rw [Hom.assoc, Hom.zero_comp]
    ext t
    exact (U.proj_eq_zero _).mpr (h _ hx t)
  intro _ hy
  obtain ⟨z,rfl⟩ := Hom.mem_range.mp hy
  exact (U.proj_eq_zero _).mp (DFunLike.congr_fun e z)

theorem top_test {U : (L.obj A).Cut}
    (h : ∀ x ∈ L.d.V A, ∀ t, L.gen A x t ∈ U) : U = ⊤ := by
  refine top_unique fun z _ => L.range_test (L.obj A).id h (Hom.mem_range.mpr ⟨z,rfl⟩)

theorem span_test {U : (L.obj A).Cut} {s : Set MarkVal} (hs : L.d.V A ≤ Submodule.span Kalg s)
    (h : ∀ x ∈ s, ∀ t, L.gen A x t ∈ U) : U = ⊤ := by
  refine L.top_test fun x hx => ?_
  replace hx := hs hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => intro t; rw [gen_zero]; exact U.zero_mem
  | add x y _ _ h k =>
    intro t; rw [gen_add]; exact U.add_mem (h t) (k t)
  | smul r x _ h =>
    intro t; rw [gen_smul, ← L.k.comm]; exact h _

theorem one_surjective
    (hs : L.d.V (0 : Herm Empty ℚ) ≤ Submodule.span Kalg {1}) :
    Function.Surjective L.one := by
  refine Hom.range_eq_top.mp (L.span_test hs ?_)
  rintro _ rfl t
  obtain ⟨t,rfl⟩ := L.b.un_epi t
  exact Hom.mem_range.mpr ⟨t,rfl⟩

theorem join_surjective {S : Herm (ι ⊕ κ) ℚ}
    (hs : L.d.V S ≤ Submodule.span Kalg (L.d.pairs L.c A B)) :
    Function.Surjective (L.join A B S) := by
  refine Hom.range_eq_top.mp (L.span_test hs ?_)
  rintro _ ⟨x,hx,y,hy,rfl⟩ t
  obtain ⟨t,rfl⟩ := L.b.j_epi ι κ t
  exact Hom.mem_range.mpr ⟨_, DFunLike.congr_fun (L.join_gen hx hy S) t⟩

section
variable {u v : MarkVal} {I J : Herm ι ℚ}

theorem cover_mem (A : Herm ι ℚ) (h : L.d.Decomp u v I J x) (t : L.b.B ι) :
    L.gen A x t ∈ ((L.act u I A).range ⊔ (L.act v J A).range : (L.obj A).Cut) := by
  obtain ⟨x,hx,y,hy,rfl⟩ := h
  rw [gen_add, ← L.act_gen hx, ← L.act_gen hy]
  refine add_mem ?_ ?_
  · exact (show (L.act u I A).range ≤ _ from le_sup_left) (Hom.mem_range.mpr ⟨_,rfl⟩)
  · exact (show (L.act v J A).range ≤ _ from le_sup_right) (Hom.mem_range.mpr ⟨_,rfl⟩)

theorem cover (h : ∀ x ∈ L.d.V A, L.d.Decomp u v I J x) :
    (L.act u I A).range ⊔ (L.act v J A).range = ⊤ :=
  L.top_test fun x hx => L.cover_mem A (h x hx)

end

theorem triangle {p q r : WallPos ι ℚ} (h : L.d.Tri p q r A) :
    L.frame.image r A ≤ L.frame.image p A ⊔ L.frame.image q A := by
  apply L.range_test (L.act (L.d.wall r) (A - r.weight) A)
  intro x hx
  rw [L.act_gen hx]
  exact L.cover_mem A (h x hx)

/-! ### Diagram checks -/

section
variable {A' A'' : Herm ι ℚ} {u v w : MarkVal}

theorem act_one (A : Herm ι ℚ) (hu : u = 1) : L.act u A A = (L.obj A).id := by
  apply L.gen_ext
  intro x hx
  rw [hu,L.act_gen hx,one_mul,Hom.id_comp]

theorem act_mul (A'' : Herm ι ℚ) (hw : w = u * v) (h : L.d.Map v A A') :
    L.act w A A'' = L.act u A' A'' ∘ₒ L.act v A A' := by
  apply L.gen_ext
  intro x hx
  rw [Hom.assoc,L.act_gen hx,L.act_gen hx,L.act_gen (h x hx),hw,mul_assoc]

theorem act_comm (A'' : Herm ι ℚ) {D : Herm ι ℚ} (hu : L.d.Map u A D) (hv : L.d.Map v A A') :
    L.act u A' A'' ∘ₒ L.act v A A' = L.act v D A'' ∘ₒ L.act u A D := by
  rw [← L.act_mul _ rfl hv]
  exact L.act_mul _ (mul_comm ..) hu

theorem act_add (A A' : Herm ι ℚ) (hw : w = u + v) :
    L.act w A A' = L.act u A A' + L.act v A A' := by
  apply L.gen_ext
  intro x hx
  rw [Hom.add_comp,L.act_gen hx,L.act_gen hx,L.act_gen hx,hw,add_mul,gen_add]

theorem act_scalar (A : Herm ι ℚ) {s : Kalg} (hu : u = algebraMap Kalg MarkVal s) :
    L.act u A A = L.k.map _ s := by
  apply L.gen_ext
  intro x hx
  rw [L.act_gen hx,hu,← Algebra.smul_def,gen_smul]

end

def In (A : Herm ι ℚ) : Prop :=
  ∀ x ∈ L.d.V A, MarkVal.In x (MarkPlace.std ι L.c).scope

def Shift (e : ι ≃ κ) (A : Herm ι ℚ) (B : Herm κ ℚ) : Prop :=
  ∀ x ∈ L.d.V A, shift L.c e.toEmbedding x ∈ L.d.V B

def Pair (A : Herm ι ℚ) (B : Herm κ ℚ) (S : Herm (ι ⊕ κ) ℚ) : Prop :=
  ∀ x ∈ L.d.V A, ∀ y ∈ L.d.V B, pair L.c ι κ x y ∈ L.d.V S

variable {S : Herm (ι ⊕ κ) ℚ} {e : ι ≃ κ}

theorem re_refl (h : L.In A) :
    L.re (.refl _) A A = (L.obj A).id := by
  apply L.gen_ext
  intro x hx
  have : shift L.c (Equiv.refl ι).toEmbedding x = x := shift_refl _ (h x hx)
  rw [L.re_gen hx,L.b.refl,this,Hom.id_comp,Hom.comp_id]

theorem re_trans (f : κ ≃ σ) (D : Herm σ ℚ) (h : L.Shift e A B) :
    L.re (e.trans f) A D = L.re f B D ∘ₒ L.re e A B := by
  apply L.gen_ext
  intro x hx
  rw [Hom.assoc,L.re_gen hx,L.re_gen hx,
      ← Hom.assoc,L.re_gen (h x hx),shift_shift,Hom.assoc,L.b.trans]
  rfl

theorem re_nat {A' : Herm ι ℚ} (B' : Herm κ ℚ) {u v : MarkVal}
    (h : L.Shift e A B) (hu : L.d.Map u A A') (hv : v = shift L.c e.toEmbedding u) :
    L.re e A' B' ∘ₒ L.act u A A' = L.act v B B' ∘ₒ L.re e A B := by
  apply L.gen_ext
  intro x hx
  rw [Hom.assoc, Hom.assoc, L.act_gen hx, L.re_gen hx, L.re_gen (hu x hx),
    ← Hom.assoc, L.act_gen (h x hx), map_mul, hv]

theorem join_nat {A' : Herm ι ℚ} {B' : Herm κ ℚ}
    (S' : Herm (ι ⊕ κ) ℚ) {u v w : MarkVal}
    (h : L.Pair A B S)
    (hu : L.d.Map u A A') (hv : L.d.Map v B B') (hw : w = pair L.c ι κ u v) :
    L.act w S S' ∘ₒ L.join A B S =
      L.join A' B' S' ∘ₒ L.act u A A' ⊗ₕ L.act v B B' := by
  apply L.ext_two
  intro x hx y hy
  rw [Hom.assoc, Hom.assoc, Hom.tens_comp_tens, L.act_gen hx, L.act_gen hy,
    L.join_gen hx hy, L.join_gen (hu x hx) (hv y hy),
    ← Hom.assoc, L.act_gen (h x hx y hy), hw, pair_mul]

/-! Whiskered generator formulas. -/

theorem re_gen' (hx : x ∈ L.d.V A) (e : ι ≃ κ) (B : Herm κ ℚ) (g : Z ⟶ₒ L.b.B ι) :
    L.re e A B ∘ₒ L.gen A x ∘ₒ g =
      L.gen B (shift L.c e.toEmbedding x) ∘ₒ L.b.re e ∘ₒ g := by
  rw [← Hom.assoc,L.re_gen hx,Hom.assoc]

theorem join_gen' (hx : x ∈ L.d.V A) (hy : y ∈ L.d.V B) (S : Herm (ι ⊕ κ) ℚ)
    {X Y : C.Obj} (f : X ⟶ₒ L.b.B ι) (g : Y ⟶ₒ L.b.B κ) :
    L.join A B S ∘ₒ (L.gen A x ∘ₒ f) ⊗ₕ (L.gen B y ∘ₒ g) =
      L.gen S (pair L.c ι κ x y) ∘ₒ L.b.j ι κ ∘ₒ f ⊗ₕ g := by
  rw [← Hom.tens_comp_tens, ← Hom.assoc,L.join_gen hx hy,Hom.assoc]

theorem gen_id (A : Herm ι ℚ) (x : MarkVal) :
    (L.obj A).id ∘ₒ L.gen A x = L.gen A x ∘ₒ (L.b.B ι).id := by
  rw [Hom.id_comp, Hom.comp_id]

theorem sumCongr {ι' κ' : Type} [Finite ι'] [Finite κ']
    {A' : Herm ι' ℚ} {B' : Herm κ' ℚ} (S' : Herm (ι' ⊕ κ') ℚ)
    {e : ι ≃ ι'} {f : κ ≃ κ'}
    (h : L.Pair A B S) (he : L.Shift e A A') (hf : L.Shift f B B') :
    L.re (e.sumCongr f) S S' ∘ₒ L.join A B S =
      L.join A' B' S' ∘ₒ L.re e A A' ⊗ₕ L.re f B B' := by
  apply L.ext_two
  intro x hx y hy
  rw [Hom.assoc, Hom.assoc, Hom.tens_comp_tens, L.join_gen hx hy, L.re_gen hx, L.re_gen hy,
    L.re_gen' (h x hx y hy), L.join_gen' (he x hx) (hf y hy), L.b.sumCongr, pair_reindex]

theorem braid (T : Herm (κ ⊕ ι) ℚ) (h : L.Pair A B S) :
    L.re (Equiv.sumComm ι κ) S T ∘ₒ L.join A B S =
      L.join B A T ∘ₒ (Obj.braid ..).hom := by
  apply L.ext_two
  intro x hx y hy
  conv_rhs =>
    rw [Hom.assoc,braid_nat, ← Hom.assoc,L.join_gen hy hx, Hom.assoc]
  rw [Hom.assoc,L.join_gen hx hy,L.re_gen' (h x hx y hy), L.b.braid, pair_braid]

theorem assoc {D : Herm σ ℚ} {T : Herm (κ ⊕ σ) ℚ}
    {U : Herm ((ι ⊕ κ) ⊕ σ) ℚ} (V : Herm (ι ⊕ κ ⊕ σ) ℚ)
    (hs : L.Pair A B S) (ht : L.Pair B D T) (hu : L.Pair S D U) :
    L.re (Equiv.sumAssoc ι κ σ) U V ∘ₒ L.join S D U ∘ₒ L.join A B S ⊗ₕ (L.obj D).id =
      L.join A T V ∘ₒ (L.obj A).id ⊗ₕ L.join B D T ∘ₒ (Obj.assoc ..).hom := by
  apply L.ext_three
  intro x hx y hy z hz
  have hs' := hs x hx y hy
  have ht' := ht y hy z hz
  conv_lhs =>
    simp only [Hom.assoc]
    rw [Hom.tens_comp_tens,L.join_gen hx hy,L.gen_id,L.join_gen' hs' hz,
      L.re_gen' (hu _ hs' z hz),pair_assoc,L.b.assoc]
  symm
  simp only [Hom.assoc]
  rw [assoc_nat, ← Hom.assoc ((L.obj A).id ⊗ₕ _), Hom.tens_comp_tens,
    L.gen_id,L.join_gen hy hz, ← Hom.assoc,L.join_gen' hx ht']
  simp only [Hom.assoc]

theorem unitLeft {S : Herm (Empty ⊕ ι) ℚ} (h : L.Pair 0 A S)
    (h1 : 1 ∈ L.d.V (0 : Herm Empty ℚ)) (ha : L.In A) :
    L.re (Equiv.emptySum Empty ι) S A ∘ₒ L.join 0 A S ∘ₒ L.one ⊗ₕ (L.obj A).id =
      (Obj.unitLeft _).hom := by
  apply L.ext_right
  intro x hx
  simp only [Hom.assoc]
  rw [Hom.tens_comp_tens, Hom.comp_id, L.gen_id,one,L.join_gen' h1 hx,
    L.re_gen' (h _ h1 _ hx),pair_unitLeft _ (ha x hx),L.b.unitLeft,unitLeft_nat]

theorem unitRight {S : Herm (ι ⊕ Empty) ℚ} (h : L.Pair A 0 S)
    (h1 : 1 ∈ L.d.V (0 : Herm Empty ℚ)) (ha : L.In A) :
    L.re (Equiv.sumEmpty ι Empty) S A ∘ₒ L.join A 0 S ∘ₒ (L.obj A).id ⊗ₕ L.one =
      (Obj.unitRight _).hom := by
  apply L.ext_left
  intro x hx
  simp only [Hom.assoc]
  rw [Hom.tens_comp_tens, Hom.comp_id, L.gen_id,one,L.join_gen' hx h1,
    L.re_gen' (h _ hx _ h1),pair_unitRight _ (ha x hx),L.b.unitRight,unitRight_nat]

end Layer
end OAI.NumberTheory.BSD.C05.GeoMark
