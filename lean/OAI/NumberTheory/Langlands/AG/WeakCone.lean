module

public import OAI.NumberTheory.Langlands.AG.GD.Stable
public import OAI.NumberTheory.Langlands.AG.EQCPic
public import OAI.NumberTheory.Langlands.AG.QC.Sec.Nonvanishing
public import OAI.NumberTheory.Langlands.AG.SpaceRed
public import OAI.LinearAlgebra.Langlands.PointedCone.ConeInterior

/-!
# The weak cone

An auxiliary equivariant positivity notion for P4 and P5.

A line is weak if on pullback to any reduced groupoid with a generic orbit
(for stable closed sets), its class is in the bidual of the cone of line classes
with a generically nonzero invariant section.

We also define the positive cone as the algebraic interior: unlike weakness,
positivity is fragile under pullback.

This design makes the cone easy to test locus-by-locus. The harder task,
reserved for more structured situations, is extracting enough actual sections.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space TensorProduct

variable {k : Type} [CommRing k] {X Y Z : Space k} {G : GD X} {H : GD Y} {I : GD Z}

def EQC.InvariantSec (M : EQC G) (s : M.val.Sec) : Prop :=
  ∀ ⦃A⦄ ⦃x y : X A⦄ ⦃a⦄ (h : G.Edge a x y), M.act h (s.eval x) = s.eval y

namespace GD

open LinearAlgebra.Langlands

abbrev lineR (G : GD X) := ℝ ⊗[ℤ] EPic G

abbrev linePull {f : X ⟶ Y} (F : Map G H f) : lineR H →ₗ[ℝ] lineR G :=
  LinearMap.liftBaseChange ℝ
    (((TensorProduct.mk ℤ ℝ (EPic G) 1).toAddMonoidHom.comp
      (EPic.pull F)).toIntLinearMap)

variable (G)

/-- A positivity test: a groupoid with reduced objects and a generic orbit,
a map into our groupoid and a linear form nonnegative on the line classes
with section at that orbit. -/
structure Bill where
  src : Space k
  groupoid : GD src
  f : src ⟶ X
  map : Map groupoid G f
  reduced : Reduced src
  generic : src.Pt
  principal : groupoid.PrincipalPoint generic
  charge : groupoid.lineR →ₗ[ℝ] ℝ
  nonneg (L : ELine groupoid) (s : L.sheaf.val.Sec) :
    L.sheaf.InvariantSec s → generic ∈ s.nonvanishing → 0 ≤ charge (1 ⊗ₜ[ℤ] L.cls)

variable {G}

def Bill.eval (b : G.Bill) : G.lineR →ₗ[ℝ] ℝ :=
  b.charge.comp (linePull b.map)

/-- The point at which the test is performed. -/
def Bill.pt (b : G.Bill) : X.Pt := ptMap b.f b.generic

variable (G)

/-- Local positivity test at a point. -/
def weakAt (x : X.Pt) : PointedCone ℝ G.lineR where
  carrier := {u | ∀ b : G.Bill, b.pt = x → 0 ≤ b.eval u}
  zero_mem' := fun _ _ => (map_zero _).symm.le
  add_mem' hu hv b hb := by rw [map_add]; exact add_nonneg (hu b hb) (hv b hb)
  smul_mem' r _ hu b hb := by
    change 0 ≤ b.eval ((r:ℝ) • _)
    rw [map_smul]
    exact mul_nonneg r.2 (hu b hb)

/-- Weak cone: testing on all maps with reduced source objects. -/
def weak : PointedCone ℝ G.lineR where
  carrier := {u | ∀ b : G.Bill, 0 ≤ b.eval u}
  zero_mem' := fun _ => (map_zero _).symm.le
  add_mem' hu hv b := by rw [map_add]; exact add_nonneg (hu b) (hv b)
  smul_mem' r _ hu b := by
    change 0 ≤ b.eval ((r:ℝ) • _)
    rw [map_smul]
    exact mul_nonneg r.2 (hu b)

abbrev positive : ConvexCone ℝ G.lineR := G.weak.algInterior

variable {G} {u : G.lineR}

lemma mem_weak : u ∈ G.weak ↔ ∀ b : G.Bill, 0 ≤ b.eval u := Iff.rfl

lemma mem_weak_iff : u ∈ G.weak ↔ ∀ x, u ∈ G.weakAt x :=
  ⟨fun h _ b _ => h b, fun h b => h _ b rfl⟩

lemma positive_weak (h : u ∈ G.positive) : u ∈ G.weak :=
  PointedCone.mem_of_mem_algInterior h

variable {f : X ⟶ Y} {g : Y ⟶ Z} (F : Map G H f)

lemma linePull_tmul (r : ℝ) (x : EPic H) :
    linePull F (r ⊗ₜ[ℤ] x) = r ⊗ₜ[ℤ] EPic.pull F x := by
  change r • ((1:ℝ) ⊗ₜ[ℤ] EPic.pull F x) = _
  rw [smul_tmul', smul_eq_mul, mul_one]

lemma linePull_trans (F' : Map H I g) (v : I.lineR) :
    linePull (F.trans F') v = linePull F (linePull F' v) := by
  induction v using TensorProduct.inductionOn with
  | tmul r x =>
    rw [linePull_tmul, linePull_tmul, linePull_tmul, EPic.pull_comp]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

lemma linePull_refl (u : G.lineR) : linePull (refl G) u = u := by
  induction u using TensorProduct.inductionOn with
  | tmul r x =>
    rw [linePull_tmul, EPic.pull_id]
  | add x y hx hy => rw [map_add, hx, hy]

namespace Bill

def push (b : G.Bill) : H.Bill :=
  { b with f := b.f ≫ f, map := b.map.trans F }

@[simp] lemma push_eval (b : G.Bill) (v : H.lineR) :
    (b.push F).eval v = b.eval (linePull F v) :=
  congrArg b.charge (linePull_trans b.map F v)

@[simp] lemma push_pt (b : G.Bill) : (b.push F).pt = ptMap f b.pt :=
  ptMap_comp b.f f b.generic

end Bill

lemma weakAt_pull (x : X.Pt) :
    Set.MapsTo (linePull F) (H.weakAt (ptMap f x)) (G.weakAt x) := by
  intro v hv b hb
  rw [← Bill.push_eval]
  exact hv _ (by rw [Bill.push_pt, hb])

lemma weak_pull : Set.MapsTo (linePull F) H.weak G.weak := by
  intro v hv b
  rw [← Bill.push_eval]
  exact hv (b.push F)

lemma positive_pull (h : ∃ v, linePull F v ∈ G.positive) :
    Set.MapsTo (linePull F) H.positive G.positive :=
  PointedCone.algInterior_mapsTo (weak_pull F) h

end GD

lemma EQC.InvariantSec.pull {M : EQC H} {s : M.val.Sec}
    (h : M.InvariantSec s) {f : X ⟶ Y} (F : GD.Map G H f) :
    ((EQC.pull F).obj M).InvariantSec (s.pull f) :=
  fun _ _ _ _ e => h (e.push F)

lemma GD.Bill.eval_nonneg (b : G.Bill) (L : ELine G) (s : L.sheaf.val.Sec)
    (h : L.sheaf.InvariantSec s) (hx : b.pt ∈ s.nonvanishing) :
    0 ≤ b.eval (1 ⊗ₜ[ℤ] L.cls) := by
  rw [eval, LinearMap.comp_apply, linePull_tmul]
  exact b.nonneg (L.pull b.map) (s.pull b.f) (h.pull b.map) (by
    change b.generic ∈ (s.pull b.f).nonvanishing
    rw [s.nonvanishing_pull L.isLine.isBundle]
    exact hx)

lemma GD.weakAt_of_section (L : ELine G) (s : L.sheaf.val.Sec)
    (h : L.sheaf.InvariantSec s) {x} (hx : x ∈ s.nonvanishing) :
    1 ⊗ₜ[ℤ] L.cls ∈ G.weakAt x := by
  rintro b rfl
  exact b.eval_nonneg L s h hx

end OAI.NumberTheory.Langlands.AG
