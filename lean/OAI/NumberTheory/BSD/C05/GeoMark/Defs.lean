module

public import OAI.NumberTheory.BSD.AG.Marks.Defs
public import OAI.NumberTheory.BSD.AG.Marks.NoBase
public import OAI.NumberTheory.BSD.C05.GeoMark.Generated
public import OAI.NumberTheory.BSD.C05.Mark.Basic

/-!
# Geometric marker algebra

`geoMarkAlg E c` packages sections for the geometry E, one color.
Read its labels on any uniform placement of that color by
`p.read`. This file is a stable interface to the construction.
The characterization of sections below is isolated as the gap
`GeoMarkAlg`.

Prefer using `read` over relying on definitional equality of
the value type with raw marker values.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.RankCircuits.EC (Geo)
open scoped Matrix

namespace OAI.NumberTheory.BSD

-- Performance (Kalg)
attribute [-instance] IntermediateField.instSMulSubtypeMem
  IntermediateField.instMulActionSubtypeMem
  IntermediateField.instDistribMulActionSubtypeMem
  IntermediateField.instSMulWithZeroSubtypeMem
  IntermediateField.instMulActionWithZeroSubtypeMem
  IntermediateField.instModuleSubtypeMem
  IntermediateField.instAlgebraSubtypeMem
  Subsemiring.instModuleSubtypeMem

/-- The marker section algebra on divided axes of one color. -/
def geoMarkAlg (E : Geo) (c : Color) : MarkAlg :=
  MarkAlg.generated (marks E) c

variable {E : Geo} {c : Color} {ι κ : Type} [Finite ι] [Finite κ]

/-- Value space for the algebra is just raw marker values. -/
def geoRaw (E : Geo) (c : Color) : (geoMarkAlg E c).Val ≃ₐ[Kalg] MarkVal :=
  AlgEquiv.refl

namespace MarkPlace
variable (p : MarkPlace ι)

/-- Read a label on the placement. -/
def read (a : (geoMarkAlg E c).Lbl ι) : MarkVal :=
  (std ι c).placeM p (geoRaw E c a.val)

end MarkPlace

/-- The generated section algebra consists exactly of actual markers
on the placement. -/
class GeoMarkAlg : Prop where
  iff {E : Geo} {c : Color} {ι : Type} [Finite ι] {p : MarkPlace ι}
      (hp : p.Uniform c) {A : Herm ι ℚ} {x : MarkVal} :
    x ∈ marks E (p.put A) ↔ ∃ a : (geoMarkAlg E c).Lbl ι, a.wt = A ∧ p.read a = x

namespace MarkPlace

variable (p : MarkPlace ι)
variable (a b : (geoMarkAlg E c).Lbl ι)

@[simp] theorem read_mul : p.read (a * b) = p.read a * p.read b := by simp [read]
@[simp] theorem read_smul (s : Kalg) : p.read (s • a) = s • p.read a := by simp [read]
@[simp] theorem read_neg : p.read (-a) = -p.read a := by simp [read]
@[simp] theorem read_add (h) : p.read (a.add b h) = p.read a + p.read b := by simp [read]

variable (E c) in
@[simp] theorem read_one : p.read (1 : (geoMarkAlg E c).Lbl ι) = 1 := by simp [read]

@[simp] theorem read_scalar (s : Kalg) :
    p.read ((geoMarkAlg E c).scalar ι s) = algebraMap Kalg MarkVal s := by simp [read]

@[simp] theorem read_zero (A) : p.read ((geoMarkAlg E c).zero A) = 0 := by simp [read]

theorem raw_in : MarkVal.In (geoRaw E c a.val) (std ι c).scope :=
  MarkAlg.Gen.Generated.scope (S := marks E) (W := a.wt) a.mem

theorem read_std : (std ι c).read a = geoRaw E c a.val :=
  placeM_self _ (raw_in a)

namespace Uniform
variable {p} (hp : p.Uniform c) {q : MarkPlace ι} {r : MarkPlace κ}
include hp

theorem read_in : MarkVal.In (p.read a) p.scope :=
  (uniform_std ..).placeM_in hp _

theorem placeM_read (hq : q.Uniform c) :
    p.placeM q (p.read a) = q.read a :=
  (uniform_std ..).placeM_placeM hp hq _

theorem read_pull (hr : r.Uniform c) (m : Matrix κ ι ℚ) :
    r.read (a.pull m) = pullM (p.mat r mᵀ) (p.read a) := by
  let s := std ι c
  let t := std κ c
  let x := geoRaw E c a.val
  have hs := uniform_std ι c
  have ht := uniform_std κ c
  change t.placeM r (pullM (s.mat t mᵀ) x) =
    pullM (p.mat r mᵀ) (s.placeM p x)
  exact (hs.placeM_pullM_mat ht hr _ _).trans (hs.pullM_mat_placeM hp hr _ _).symm

theorem read_lift (hr : r.Uniform c) (e : QEmb ι κ) :
    r.read (a.lift e) = pullM (p.mat r e.matᵀ) (p.read a) := by
  rw [MarkAlg.Lbl.lift,QEmb.M_rat,hp.read_pull a hr]

omit hp in
theorem read_pad (hr : r.Uniform c) (e : ι ↪ κ) :
    r.read (a.pad e) = (r.comp e).read a := by
  rw [MarkAlg.Lbl.pad,(hr.comp e).read_lift a hr, mat_pad]
  exact placeM_self _ ((hr.comp e).read_in a)

theorem raw_recover :
    (geoRaw E c).symm (p.placeM (std ι c) (p.read a)) = a.val := by
  rw [hp.placeM_read a (uniform_std ι c), read_std, AlgEquiv.symm_apply_apply]

theorem noBase_read :
    NoBase (p.read a) (p.read b) ↔ IsCoprime a.val b.val := by
  rw [noBase_iff_isCoprime]
  constructor
  · intro h
    rw [← hp.raw_recover a, ← hp.raw_recover b]
    exact (h.map (p.placeM _).toRingHom).map (geoRaw E c).symm.toAlgHom.toRingHom
  · intro h
    exact (h.map (geoRaw E c).toAlgHom.toRingHom).map ((std ι c).placeM p).toRingHom

theorem read_eq : p.read a = p.read b ↔ a.val = b.val := by
  constructor
  · intro h
    rw [← hp.raw_recover a, ← hp.raw_recover b, h]
  · intro h
    rw [read,read,h]

variable [GeoMarkAlg]

theorem read_mem : p.read a ∈ marks E (p.put a.wt) :=
  (GeoMarkAlg.iff hp).mpr ⟨a,rfl,rfl⟩

theorem exists_read {A : Herm ι ℚ} {x : MarkVal} (hx : x ∈ marks E (p.put A)) :
    ∃ a : (geoMarkAlg E c).Lbl ι, a.wt = A ∧ p.read a = x :=
  (GeoMarkAlg.iff hp).mp hx

end Uniform

theorem sect_iff [GeoMarkAlg] {A : Herm ι ℚ} {x : (geoMarkAlg E c).Val} :
    x ∈ (geoMarkAlg E c).sect A ↔ geoRaw E c x ∈ marks E ((std ι c).put A) := by
  rw [GeoMarkAlg.iff (uniform_std ..)]
  constructor
  · intro h
    exact ⟨⟨A,x,h⟩,rfl, read_std _⟩
  · rintro ⟨a,rfl,h⟩
    rw [read_std] at h
    rw [← (geoRaw E c).injective h]
    exact a.mem

end MarkPlace

namespace MarkPlace
variable (p : MarkPlace ι) {a b d : (geoMarkAlg E c).Lbl ι}

theorem read_addRel (h : a.AddRel b d) :
    p.read a + p.read b = p.read d := by
  unfold read
  rw [← map_add,← map_add,h.2.2]

theorem Uniform.addRel_iff {p : MarkPlace ι} (hp : p.Uniform c) :
    a.AddRel b d ↔ a.wt = b.wt ∧ a.wt = d.wt ∧ p.read a + p.read b = p.read d := by
  refine ⟨fun h => ⟨h.1,h.2.1,p.read_addRel h⟩, fun ⟨hab,had,e⟩ => ⟨hab,had,?_⟩⟩
  exact (hp.read_eq (a.add b hab) d).mp (by rw [read_add,e])

open Classical in
/-- Write a section as a label. Weight always `A`; value unspecified
if not an actual marker of the given weight. -/
def write (E : Geo) (c : Color) (A : Herm ι ℚ) (x : MarkVal) :
    (geoMarkAlg E c).Lbl ι where
  wt := A
  val :=
    let y := (geoRaw E c).symm (p.placeM (std ι c) x)
    if y ∈ (geoMarkAlg E c).sect A then y else 0
  mem := by
    dsimp only
    split
    · assumption
    · exact Submodule.zero_mem _

@[simp] theorem wt_write (E : Geo) (c : Color) (A : Herm ι ℚ) (x : MarkVal) :
    (p.write E c A x).wt = A := rfl

namespace Uniform
variable {p} (hp : p.Uniform c)
include hp

theorem label_ext (hw : a.wt = b.wt) (h : p.read a = p.read b) : a = b :=
  MarkAlg.Lbl.ext hw ((hp.read_eq a b).mp h)

theorem write_read (a : (geoMarkAlg E c).Lbl ι) :
    p.write E c a.wt (p.read a) = a := by
  refine MarkAlg.Lbl.ext rfl ?_
  simp [write,hp.raw_recover,a.mem]

theorem read_write [GeoMarkAlg] {A : Herm ι ℚ} {x : MarkVal} (hx : x ∈ marks E (p.put A)) :
    p.read (p.write E c A x) = x := by
  obtain ⟨a,rfl,rfl⟩ := hp.exists_read hx
  rw [hp.write_read]

end Uniform
end MarkPlace

/-- Concrete formula for label sections (definitional identification
of the value type and its module structure; for rewriting membership
prefer `MarkPlace.sect_iff`). -/
theorem geoMarkAlg_sect [GeoMarkAlg] (E : Geo) (c : Color) (A : Herm ι ℚ) :
    (geoMarkAlg E c).sect A = marks E ((MarkPlace.std ι c).put A) :=
  Submodule.ext fun _ => MarkPlace.sect_iff

end OAI.NumberTheory.BSD
