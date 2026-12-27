module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Vector
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.RingTheory.Finiteness.Basic

/-! Screen: describe solution tuples by a finite linear system, with a
unique witness. Observe solutions in any module. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch
open Matrix

variable {R : Type} [CommRing R] {I J K U V : Type} [Fintype J]
  {M : Type} [AddCommGroup M] [Module R M]
  {N : Type} [AddCommGroup N]

/-! ## Universal solutions -/

section Row

/-- The row span. -/
def rowMod (D : Matrix I J R) : Submodule R (J → R) :=
  Submodule.span R (Set.range fun i => D i)

variable (D : Matrix I J R)

omit [Fintype J] in
theorem mem_rowMod (i : I) : D i ∈ rowMod D :=
  Submodule.subset_span ⟨i,rfl⟩

/-- Universal quotient. -/
abbrev Ledger := (J → R) ⧸ rowMod D

open scoped Classical in
def issue (j : J) : Ledger D :=
  (rowMod D).mkQ (Pi.single j 1)

theorem bill_issue (y : J → R) :
    bill y (issue D) = (rowMod D).mkQ y := by
  classical
  change bill y ((rowMod D).mkQ ∘ (fun j => Pi.single j 1)) = _
  rw [← map_bill]
  congr 1; ext; simp [bill, Pi.single_apply]

theorem issue_zero (y : J → R) :
    bill y (issue D) = 0 ↔ y ∈ rowMod D := by
  rw [bill_issue, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

theorem issue_law : act D (issue D) = 0 :=
  funext fun i => (issue_zero D _).mpr (mem_rowMod D i)

theorem issue_surjective (y : K → Ledger D) :
    ∃ F : Matrix K J R, act F (issue D) = y := by
  choose f hf using fun k => (rowMod D).mkQ_surjective (y k)
  exact ⟨of f, funext fun k => (bill_issue D _).trans (hf k)⟩

theorem mem_rowMod_iff (y : J → R) :
    y ∈ rowMod D ↔ ∀ {M : Type} [AddCommGroup M] [Module R M] (x : J → M),
      act D x = 0 → bill y x = 0 := by
  refine ⟨?_, fun h => (issue_zero D _).mp (h _ (issue_law D))⟩
  intro h M _ _ x hx
  have : rowMod D ≤ LinearMap.ker ((billL (R:=R) M).flip x) := by
    rw [rowMod, Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact LinearMap.mem_ker.mpr (congrFun hx i)
  exact this h

omit [Fintype J] in
theorem mem_rowMod_vecMul [Fintype I] (y : J → R) :
    y ∈ rowMod D ↔ ∃ c, c ᵥ* D = y := by
  simp_rw [vecMul_eq_sum]
  exact Submodule.mem_span_range_iff_exists_fun R

theorem issue_factor [Fintype I] (F : Matrix K J R) (h : act F (issue D) = 0) :
    ∃ A : Matrix K I R, F = A * D := by
  choose c hc using fun k =>
    (mem_rowMod_vecMul D (F k)).mp ((issue_zero D _).mp (congrFun h k))
  exact ⟨of c, Matrix.ext fun k j => congrFun (hc k).symm j⟩

end Row

/-- Solutions of `D` observed through `F` separate on all modules. -/
def Detects (D : Matrix I J R) (F : Matrix U J R) : Prop :=
  ∀ ⦃M : Type⦄ [AddCommGroup M] [Module R M] (x : J → M),
    act D x = 0 → act F x = 0 → x = 0

variable {D : Matrix I J R} {F : Matrix U J R}

theorem Detects.span (h : Detects D F) (y : J → R) :
    y ∈ rowMod (fromRows F D) := by
  rw [mem_rowMod_iff]
  intro M _ _ x hx
  rw [h x (funext fun i => congrFun hx (.inr i)) (funext fun u => congrFun hx (.inl u)),
      bill_zero]

theorem Detects.unique (h : Detects D F) {x y : J → M} (hx : act D x = 0)
    (hy : act D y = 0) (eq : act F x = act F y) : x = y :=
  sub_eq_zero.mp (h _ (by rw [act_sub, hx, hy, sub_zero]) (by rw [act_sub, eq, sub_self]))

variable {A B : Type} [CommRing A] [CommRing B] {d : ℕ}

theorem Detects.map (h : Detects D F) (φ : R →+* A) :
    Detects (D.map φ) (F.map φ) := by
  intro M _ _ x
  let := Module.compHom M φ
  exact h x

/-! ## Screens -/

/-- Matrix model for a linear problem with observations indexed by `U`. -/
structure Screen (R U : Type) [CommRing R] where
  Row : Type
  Col : Type
  [fRow : Fintype Row]
  [fCol : Fintype Col]
  D : Matrix Row Col R
  read : Matrix U Col R
  detect : Detects D read

namespace Screen

attribute [instance] Screen.fRow Screen.fCol

variable (S : Screen R U)

/-- The column-row excess equals d. -/
def Size (d : ℕ) : Prop :=
  Fintype.card S.Col = d + Fintype.card S.Row

/-- A solution reading the specified coordinates exists. -/
def Accepts (z : U → M) : Prop :=
  ∃ x : S.Col → M, act S.D x = 0 ∧ act S.read x = z

theorem accepts_zero : S.Accepts (0 : U → M) :=
  ⟨0, act_zero _, act_zero _⟩

theorem accepts_read {x : S.Col → M} (h : act S.D x = 0) :
    S.Accepts (act S.read x) :=
  ⟨x,h,rfl⟩

/-- Transpose screen with chosen reads. -/
@[instance_reducible] def transpose (G : Matrix V S.Row R) (h : Detects S.Dᵀ G) : Screen R V where
  Row := S.Col
  Col := S.Row
  D := S.Dᵀ
  read := G
  detect := h

/-- Base change. -/
@[instance_reducible]
def map (φ : R →+* A) : Screen A U where
  Row := S.Row
  Col := S.Col
  D := S.D.map φ
  read := S.read.map φ
  detect := S.detect.map φ

theorem map_D (φ : R →+* A) : (S.map φ).D = S.D.map φ := rfl
theorem map_read (φ : R →+* A) : (S.map φ).read = S.read.map φ := rfl

@[simp] theorem map_id : S.map (RingHom.id _) = S := rfl

theorem map_map (φ : R →+* A) (g : A →+* B) : (S.map φ).map g = S.map (g.comp φ) := rfl

@[simp] theorem size_map (φ : R →+* A) : (S.map φ).Size d ↔ S.Size d := Iff.rfl

theorem accepts_compHom [Module A N] (φ : R →+* A) (z : U → N) :
    letI := Module.compHom N φ
    S.Accepts z ↔ (S.map φ).Accepts z := Iff.rfl

section
variable {S} {z w : U → M}

theorem Size.map (h : S.Size d) (φ : R →+* A) : (S.map φ).Size d := h

theorem Accepts.add (h : S.Accepts z) (k : S.Accepts w) :
    S.Accepts (z+w) := by
  obtain ⟨x,h,rfl⟩ := h
  obtain ⟨y,k,rfl⟩ := k
  exact ⟨x+y, by rw [act_add,h,k,zero_add], act_add ..⟩

theorem Accepts.smul (h : S.Accepts z) (a : R) :
    S.Accepts (a • z) := by
  obtain ⟨x,h,rfl⟩ := h
  exact ⟨a • x, by rw [act_smul,h,smul_zero], act_smul ..⟩

theorem Accepts.mapₛₗ [Module A N] {φ : R →+* A}
    (h : S.Accepts z) (f : M →ₛₗ[φ] N) :
    (S.map φ).Accepts (f ∘ z) := by
  obtain ⟨x,h,rfl⟩ := h
  refine ⟨f ∘ x, ?_, (map_actₛₗ f _ _).symm⟩
  rw [map_D, ← map_actₛₗ, h]
  exact funext fun _ => map_zero f

theorem Accepts.map [Module R N] (h : S.Accepts z) (f : M →ₗ[R] N) :
    S.Accepts (f ∘ z) :=
  h.mapₛₗ f

theorem Accepts.map_ring {z : U → R} (h : S.Accepts z) (φ : R →+* A) :
    (S.map φ).Accepts (φ ∘ z) :=
  h.mapₛₗ { φ.toAddMonoidHom with map_smul' := map_mul φ }

end

variable (M) in
/-- Image space. -/
def space : Submodule R (U → M) where
  carrier := {z | S.Accepts z}
  zero_mem' := S.accepts_zero
  add_mem' := Accepts.add
  smul_mem' a _ h := Accepts.smul h a

theorem mem_space (z : U → M) : z ∈ S.space M ↔ S.Accepts z := Iff.rfl

variable (M) in
def spaceMap : LinearMap.ker (actL M S.D) →ₗ[R] S.space M :=
  ((actL M S.read).comp (LinearMap.ker (actL M S.D)).subtype).codRestrict _ fun x =>
    S.accepts_read x.2

variable (M) in
/-- Solution bijection. -/
def spaceEquiv : LinearMap.ker (actL M S.D) ≃ₗ[R] S.space M :=
  LinearEquiv.ofBijective (S.spaceMap M) ⟨
    fun x y h => Subtype.ext (S.detect.unique x.2 y.2 (congrArg Subtype.val h)), by
    rintro ⟨z,x,h,rfl⟩
    exact ⟨⟨x,h⟩,rfl⟩⟩

theorem spaceEquiv_apply (x : LinearMap.ker (actL M S.D)) :
    (S.spaceEquiv M x).val = act S.read x.val := rfl

instance [Finite M] : Finite (S.space M) :=
  Finite.of_equiv _ (S.spaceEquiv M).toEquiv

/-! ## Detection by separate tests -/

/-- Recover a solution coordinate expression uniformly from the observed
coordinates. -/
private theorem recover (z : U → M) (y : S.Col → R) :
    ∃ m ∈ Submodule.span R (Set.range z),
      ∀ {N : Type} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (x : S.Col → N),
        act S.D x = 0 → act S.read x = f ∘ z → f m = bill y x := by
  have h := S.detect.span y
  unfold rowMod at h
  induction h using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨u|a,rfl⟩ := hb
    · exact ⟨z u, Submodule.subset_span ⟨u,rfl⟩, fun _ _ _ hx => congrFun hx.symm u⟩
    · exact ⟨0, Submodule.zero_mem _, fun f _ hx _ =>
        (map_zero f).trans (congrFun hx.symm a)⟩
  | zero =>
    exact ⟨0, Submodule.zero_mem _, by simp⟩
  | add _ _ _ _ i j =>
    obtain ⟨m,hm,H⟩ := i
    obtain ⟨n,hn,G⟩ := j
    exact ⟨m+n, Submodule.add_mem _ hm hn, fun f x hx k => by
      rw [map_add, add_bill, H f x hx k, G f x hx k]⟩
  | smul r _ _ i =>
    obtain ⟨m,hm,H⟩ := i
    exact ⟨r • m, Submodule.smul_mem _ _ hm, fun f x hx k => by
      rw [map_smul, smul_bill, H f x hx k]⟩

theorem accepts_separate (z : U → M)
    (h : ∀ m : M, (∀ {N : Type} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N),
      S.Accepts (f ∘ z) → f m = 0) → m = 0) :
    S.Accepts z := by
  classical
  choose x _ hx using fun j => S.recover z (Pi.single j 1)
  have q {N : Type} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (y : S.Col → N)
      (p : act S.D y = 0) (r : act S.read y = f ∘ z) :
      f ∘ x = y := funext fun j => by rw [Function.comp_apply, hx j f y p r, single_bill, one_smul]
  refine ⟨x, funext fun i => h (bill (S.D i) x) ?_,
      funext fun u => sub_eq_zero.mp (h (bill (S.read u) x - z u) ?_)⟩
  · rintro _ _ _ f ⟨y,p,r⟩
    rw [map_bill, q f y p r]
    exact congrFun p i
  · rintro _ _ _ f ⟨y,p,r⟩
    rw [map_sub, map_bill, q f y p r]
    exact sub_eq_zero.mpr (congrFun r u)

theorem accepts_map_iff [Module R N] {f : M →ₗ[R] N} (hf : Function.Injective f)
    (z : U → M) :
    S.Accepts (f ∘ z) ↔ S.Accepts z :=
  ⟨fun h => S.accepts_separate _ fun _ k => hf ((k f h).trans (map_zero f).symm),
    fun h => h.map f⟩

theorem accepts_mapₛₗ_iff [Module A N] {φ : R →+* A} {f : M →ₛₗ[φ] N}
    (hf : Function.Injective f) (z : U → M) :
    (S.map φ).Accepts (f ∘ z) ↔ S.Accepts z := by
  let := Module.compHom N φ
  exact S.accepts_map_iff (f := { f.toAddHom with map_smul' := f.map_smul' }) hf z

theorem span_read {x : S.Col → M} (hx : act S.D x = 0) :
    Submodule.span R (Set.range (act S.read x)) = Submodule.span R (Set.range x) := by
  classical
  apply le_antisymm <;> rw [Submodule.span_le]
  · rintro _ ⟨u,rfl⟩
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)
  · rintro _ ⟨j,rfl⟩
    obtain ⟨m,hm,h⟩ := S.recover (act S.read x) (Pi.single j 1)
    have : m = x j := (h LinearMap.id x hx rfl).trans (by rw [single_bill, one_smul])
    exact this ▸ hm

theorem Accepts.fg {S : Screen R U} {z : U → M} (h : S.Accepts z) :
    (Submodule.span R (Set.range z)).FG := by
  obtain ⟨x,h,rfl⟩ := h
  rw [S.span_read h]
  exact Submodule.fg_span (Set.finite_range _)

end Screen
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch
