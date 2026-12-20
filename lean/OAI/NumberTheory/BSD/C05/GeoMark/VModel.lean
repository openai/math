module

public import OAI.NumberTheory.BSD.C05.GeoMark.Rename
public import OAI.NumberTheory.BSD.C04.Wall.Defs
public import OAI.NumberTheory.BSD.C05.Mark.Basic

/-!
# Vector-space model of a marked tensor wall

Before tensoring with normalization coefficients and taking ultraproduct.
`VModel` at finite level; desired properties state eventual laws per
fixed tuple of parameters. There are no coherence conditions here;
those will follow formally from using raw marker values for everything,
as well as from coherence on the normalization coefficients.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Filter

namespace OAI.NumberTheory.BSD.C05.GeoMark
-- Performance (modules over Kalg)
attribute [-instance] IntermediateField.instSMulSubtypeMem
  IntermediateField.instMulActionSubtypeMem
  IntermediateField.instDistribMulActionSubtypeMem
  IntermediateField.instSMulWithZeroSubtypeMem
  IntermediateField.instMulActionWithZeroSubtypeMem
  IntermediateField.instModuleSubtypeMem
  IntermediateField.instAlgebraSubtypeMem
  Subsemiring.instModuleSubtypeMem

structure VModel (M : MarkAlg) where
  V {ι : Type} [Finite ι] : Herm ι ℚ → Submodule Kalg MarkVal
  fin {ι : Type} [Finite ι] (A : Herm ι ℚ) : Module.Finite Kalg (V A)
  wall {ι : Type} [Finite ι] : WallPos ι ℚ → MarkVal
  mark {ι : Type} [Finite ι] : M.Val →ₐ[Kalg] MarkVal

attribute [instance] VModel.fin

namespace VModel
variable {M : MarkAlg} {ι κ : Type} [Finite ι] [Finite κ]

variable (d : VModel M)

def read (a : M.Lbl ι) : MarkVal := d.mark (ι := ι) a.val

def Map (u : MarkVal) (A B : Herm ι ℚ) : Prop :=
  ∀ x ∈ d.V A, u * x ∈ d.V B

def Decomp (u v : MarkVal) (A B : Herm ι ℚ) (z : MarkVal) : Prop :=
  ∃ x ∈ d.V A, ∃ y ∈ d.V B, z = u * x + v * y

def WDecomp (p q : WallPos ι ℚ) (A : Herm ι ℚ) : MarkVal → Prop :=
  d.Decomp (d.wall p) (d.wall q) (A - p.weight) (A - q.weight)

def Tri (p q r : WallPos ι ℚ) (A : Herm ι ℚ) : Prop :=
  ∀ x ∈ d.V (A - r.weight), d.WDecomp p q A (d.wall r * x)

namespace Corner
def box : Herm (Fin 2) ℚ := Herm.diag fun _ => 4
def a (j : ℤ) : Wall (Fin 2) := (Col.axis 0).wall j
def b (j : ℤ) : Wall (Fin 2) := (Col.axis 1).wall (-j)
def c : Wall (Fin 2) := (Col.pair 0 1).wall 0
end Corner
open Corner in
def CornerTest (j : ℤ) (s t : Thick ℚ) : Prop :=
  d.Tri (WallPos.single (a j) s) (WallPos.single (b j) t) (WallPos.single c (s+t)) box ∧
  d.Tri (WallPos.single (a j) s) (WallPos.single c t) (WallPos.single (b j) (s+t)) box

def pairs (c : Color) (A : Herm ι ℚ) (B : Herm κ ℚ) : Set MarkVal :=
  Set.image2 (pair c ι κ) (d.V A) (d.V B)

/-- Properties required to get an approach to a marked tensor wall. -/
structure Good (c : Color) (D : ℕ → VModel M) : Prop where
  vol {ι : Type} [Finite ι] (A : Herm ι ℚ) :
    ∀ᶠ n in atTop, Module.finrank Kalg ((D n).V A) = scale n ^ Nat.card ι * A.delta
  inside {ι : Type} [Finite ι] (A : Herm ι ℚ) :
    ∀ᶠ n in atTop, ∀ x ∈ (D n).V A, MarkVal.In x (MarkPlace.std ι c).scope
  reindex {ι κ : Type} [Finite ι] [Finite κ] (e : ι ≃ κ) (A : Herm ι ℚ) :
    ∀ᶠ n in atTop, ∀ x ∈ (D n).V A,
      shift c e.toEmbedding x ∈ (D n).V (A.reindex e)
  join {ι κ : Type} [Finite ι] [Finite κ] (A : Herm ι ℚ) (B : Herm κ ℚ) :
    ∀ᶠ n in atTop, ∀ x ∈ (D n).V A, ∀ y ∈ (D n).V B, pair c ι κ x y ∈ (D n).V (A.block B)
  kunneth {ι κ : Type} [Finite ι] [Finite κ]
      {A : Herm ι ℚ} {B : Herm κ ℚ} (ha : A.PD) (hb : B.PD) :
    ∀ᶠ n in atTop, (D n).V (A.block B) ≤ Submodule.span Kalg ((D n).pairs c A B)
  one : ∀ᶠ n in atTop, 1 ∈ (D n).V (0 : Herm Empty ℚ)

  read_map {ι : Type} [Finite ι] (a : M.Lbl ι) (A : Herm ι ℚ) :
    ∀ᶠ n in atTop, (D n).Map ((D n).read a) A (A + a.wt)
  read_pad {ι κ : Type} [Finite ι] [Finite κ] (a : M.Lbl ι) (e : ι ↪ κ) :
    ∀ᶠ n in atTop, (D n).read (a.pad e) = shift c e ((D n).read a)
  read_cover {ι : Type} [Finite ι] {a b : M.Lbl ι} (h : a.Pencil b)
      (A : Herm ι ℚ) (ha : (A - a.wt - b.wt).PD) :
    ∀ᶠ n in atTop, ∀ x ∈ (D n).V A,
      (D n).Decomp ((D n).read a) ((D n).read b) (A-a.wt) (A-b.wt) x

  wall_map {ι : Type} [Finite ι] (p : WallPos ι ℚ) (A : Herm ι ℚ) :
    ∀ᶠ n in atTop, (D n).Map ((D n).wall p) A (A + p.weight)
  wall_zero (ι : Type) [Finite ι] :
    ∀ᶠ n in atTop, (D n).wall (0 : WallPos ι ℚ) = 1
  wall_add {ι : Type} [Finite ι] (p q : WallPos ι ℚ) :
    ∀ᶠ n in atTop, (D n).wall (p+q) = (D n).wall p * (D n).wall q
  wall_pad {ι κ : Type} [Finite ι] [Finite κ] (p : WallPos ι ℚ) (e : ι ↪ κ) :
    ∀ᶠ n in atTop, (D n).wall (p.pad e) = shift c e ((D n).wall p)
  wall_cover {ι : Type} [Finite ι] {a b : Wall ι} (h : a.Alt b)
      (s t : Thick ℚ) (A : Herm ι ℚ) (ha : (A - (s.val + t.val) • a.sq ℚ).PD) :
    ∀ᶠ n in atTop, ∀ x ∈ (D n).V A,
      (D n).WDecomp (WallPos.single a s) (WallPos.single b t) A x
  triangle (j : ℤ) (s t : Thick ℚ) (hs : 0 < s.val) (hs' : s.val < 1/100)
      (ht : 99/100 < t.val) (ht' : t.val < 101/100) :
    ∀ᶠ n in atTop, (D n).CornerTest j s t

@[simp] theorem read_one (ι : Type) [Finite ι] : d.read (1 : M.Lbl ι) = 1 :=
  map_one (d.mark (ι := ι))

theorem read_mul (a b : M.Lbl ι) : d.read (a*b) = d.read a * d.read b :=
  map_mul (d.mark (ι := ι)) _ _

theorem read_add {a b r : M.Lbl ι} (h : a.AddRel b r) :
    d.read r = d.read a + d.read b := by
  unfold read
  rw [← h.2.2, map_add]

theorem read_scalar (ι : Type) [Finite ι] (s : Kalg) :
    d.read (M.scalar ι s) = algebraMap Kalg MarkVal s := by
  simp [read]

namespace Good
variable {c : Color} {D : ℕ → VModel M} (h : Good c D)
include h

theorem read_pair (a : M.Lbl ι) (b : M.Lbl κ) :
    ∀ᶠ n in atTop, (D n).read (a.pad .inl * b.pad .inr) =
      pair c ι κ ((D n).read a) ((D n).read b) := by
  filter_upwards [h.read_pad a (.inl (β := κ)), h.read_pad b (.inr (α := ι))] with n ha hb
  rw [read_mul,ha,hb,pair]

theorem wall_pair (p : WallPos ι ℚ) (q : WallPos κ ℚ) :
    ∀ᶠ n in atTop, (D n).wall (p.pad .inl + q.pad .inr) =
      pair c ι κ ((D n).wall p) ((D n).wall q) := by
  filter_upwards [h.wall_add (p.pad .inl) (q.pad .inr),
    h.wall_pad p (.inl (β := κ)), h.wall_pad q (.inr (α := ι))] with n hadd hp hq
  rw [hadd,hp,hq,pair]

theorem one_span (hδ : (0 : Herm Empty ℚ).delta = 1) :
    ∀ᶠ n in atTop, (D n).V (0 : Herm Empty ℚ) ≤ Submodule.span Kalg {1} := by
  filter_upwards [h.one, h.vol (0 : Herm Empty ℚ)] with n ho hv
  refine le_of_eq (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
  · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ho)
  · rw [finrank_span_singleton one_ne_zero]
    simp [hδ] at hv
    exact_mod_cast hv.symm

end Good

/-! ### Projected operations
For forming unconditional arrows, don't require widths to match.
Compute the raw operation then project onto target generators.
The choice of projection does not matter: for a composite we can
ignore intermediate projections when intermediate operations already
land in generators (as required by mapping conditions); to show
equalities we can ignore even the final projection, without requiring
both sides actually land.
-/

/-- Arbitrary projection of raw values onto the model space. -/
def proj (A : Herm ι ℚ) : MarkVal →ₗ[Kalg] d.V A :=
  (LinearMap.exists_extend (LinearMap.id : d.V A →ₗ[Kalg] d.V A)).choose

theorem proj_coe (A : Herm ι ℚ) (x : d.V A) : d.proj A x = x :=
  LinearMap.congr_fun (LinearMap.exists_extend
    (LinearMap.id : d.V A →ₗ[Kalg] d.V A)).choose_spec x

theorem coe_proj {A : Herm ι ℚ} {x : MarkVal} (hx : x ∈ d.V A) :
    (d.proj A x : MarkVal) = x :=
  congrArg Subtype.val (proj_coe d A ⟨x,hx⟩)

/-- Operation via raw values. -/
def via (A : Herm ι ℚ) (B : Herm κ ℚ) (g : MarkVal →ₗ[Kalg] MarkVal) :
    d.V A →ₗ[Kalg] d.V B :=
  d.proj B ∘ₗ g ∘ₗ (d.V A).subtype

theorem via_proj (B : Herm κ ℚ) (g : MarkVal →ₗ[Kalg] MarkVal)
    {A : Herm ι ℚ} {x : MarkVal} (hx : x ∈ d.V A) :
    d.via A B g (d.proj A x) = d.proj B (g x) := by
  change d.proj B (g (d.proj A x)) = _
  rw [d.coe_proj hx]

/-- Pairing via raw values. -/
def prod (c : Color) (A : Herm ι ℚ) (B : Herm κ ℚ) (S : Herm (ι ⊕ κ) ℚ) :
    d.V A →ₗ[Kalg] d.V B →ₗ[Kalg] d.V S :=
  ((LinearMap.mul Kalg MarkVal).compl₁₂
    ((shift c (.inl (α := ι) (β := κ))).toLinearMap ∘ₗ (d.V A).subtype)
    ((shift c (.inr (β := κ) (α := ι))).toLinearMap ∘ₗ (d.V B).subtype)).compr₂ (d.proj S)

theorem prod_proj (c : Color) {A : Herm ι ℚ} {B : Herm κ ℚ} (S : Herm (ι ⊕ κ) ℚ)
    {x y : MarkVal} (hx : x ∈ d.V A) (hy : y ∈ d.V B) :
    d.prod c A B S (d.proj A x) (d.proj B y) =
      d.proj S (pair c ι κ x y) := by
  change d.proj S (pair c ι κ (d.proj A x) (d.proj B y)) = _
  rw [d.coe_proj hx, d.coe_proj hy]

end VModel
end OAI.NumberTheory.BSD.C05.GeoMark
