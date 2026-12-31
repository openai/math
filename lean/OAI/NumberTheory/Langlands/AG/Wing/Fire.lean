module

public import OAI.NumberTheory.Langlands.AG.Wing.Stem.Petals
public import OAI.NumberTheory.Langlands.AG.Space.Lift

/-! # The total space and its two wings

Strict inclusion maps (after perfection). In the usual geometry the
`none` cutter is a power of the trait parameter, the joint is at
infinity, and `e`, `b` are the sections whose product is that cutter.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Wing
open QC

variable {k : Type} [CommRing k] {X Z T : Space k} {ι : Type}
open QIdeal Space perfection


variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

/-- Specialization with cutters. At this level no geometric conditions. -/
structure Fire (u : Stem X ι) (T : Space k) where
  w : Stem T (Option ι)
  sp : X.perfection p ⟶ T
  none_sp : (w.x none).pull sp = 0
  some_sp : ∀ i, (w.x (some i)).pull sp = (u.x i).pull (proj p X)

variable {p}

namespace Fire

variable {u : Stem X ι} (F : Fire p u T)

def δ := F.w.x none

/-- Total modification. -/
abbrev Y := F.w.S.perfection p

def π : F.Y ⟶ T := proj p _ ≫ F.w.s

def v : Coords F.Y (Option ι) := F.w.v.pull (proj p _)

def stamp : Stamp F.Y := F.w.stamp.pull (proj p _)

/-- Exceptional ratio section as map to unit. -/
def e : F.v.L.sheaf ⟶ unit F.Y := F.stamp.e

lemma fac (i) : Sec.map F.e (F.v.v i) = (F.w.x i).pull F.π :=
  F.w.fac_pull _ i

/-- Scalar ratio section. -/
def b : F.v.L.sheaf.Sec := F.v.v none

lemma eb : Sec.map F.e F.b = F.δ.pull F.π := F.fac none

lemma ext [IsPerfect p Z] {f g : Z ⟶ F.Y} (h : f ≫ F.π = g ≫ F.π)
    (hv : (F.v.pull f).Same (F.v.pull g)) : f = g :=
  perfection.hom_ext p (F.w.extS h hv)

lemma none_pull (g : Z ⟶ X.perfection p) :
    (F.w.x none).pull (g ≫ F.sp) = 0 :=
  congrArg (Sec.pull g) F.none_sp

lemma some_pull (g : Z ⟶ X.perfection p) (i : ι) :
    (F.w.x (some i)).pull (g ≫ F.sp) = (u.x i).pull (g ≫ proj p X) :=
  congrArg (Sec.pull g) (F.some_sp i)

/-! ## Strict wing -/

/-- Map from the strict wing. -/
def rs : u.S.perfection p ⟶ F.Y :=
  homLift p <| F.w.liftS (u.s.perfection p ≫ F.sp)
    (u.v.pull (proj p _)).pad ((QC.pull (proj p _)).map u.e) (by
      rintro (_|i)
      · rw [F.none_pull]; exact Sec.map_zero_sec _
      · rw [F.some_pull]; exact u.fac_pull (proj p _) i)

@[reassoc (attr := simp)] lemma rs_π :
    F.rs ≫ F.π = u.s.perfection p ≫ F.sp := rfl

lemma rs_v : (F.v.pull F.rs).Same (u.v.pull (proj p _)).pad :=
  ((u.v.pull (proj p _)).pad).univ_map (u.s.perfection p ≫ F.sp)

lemma rs_v_pull (f : Z ⟶ u.S.perfection p) :
    (F.v.pull (f ≫ F.rs)).Same (u.v.pull (f ≫ proj p _)).pad :=
  (F.rs_v.pull f).trans ((u.v.pull (proj p _)).pad_pull f)

lemma rs_b : F.b.pull F.rs = 0 :=
  F.rs_v.symm.eq_zero (i := none) rfl

/-! ## Bubble wing -/

/-- Map of centers. -/
def csp : u.C.perfection p ⟶ F.w.C :=
  F.w.liftC (u.c.perfection p ≫ F.sp) (by
    rintro (_|i)
    · exact F.none_pull _
    · rw [F.some_pull]
      exact congrArg (Sec.pull (proj p _)) (u.x_c i))

@[reassoc (attr := simp)] lemma csp_c :
    F.csp ≫ F.w.c = u.c.perfection p ≫ F.sp := rfl

def replaceBase (f : Z ⟶ ProjSpace X ι) (g : Z ⟶ T) : Z ⟶ ProjSpace T ι where
  app z := ⟨g.app z, (f.app z).pt⟩
  naturality φ z := by
    symm
    refine Grass.map_eq_iff.mpr ⟨(g.naturality φ z).symm, ?_⟩
    exact Grass.pt_map_eq (f.naturality φ z).symm

/-- Map from the bubble wing. -/
def rq : u.Q.perfection p ⟶ F.Y :=
  homLift p (replaceBase (proj p u.Q) (u.q.perfection p ≫ F.csp) ≫ F.w.ds)

@[reassoc (attr := simp)] lemma rq_π :
    F.rq ≫ F.π = u.q.perfection p ≫ u.c.perfection p ≫ F.sp := rfl

lemma rq_v : F.v.pull F.rq = (Coords.univ _ _).pull (proj p _) := rfl

lemma rq_b : F.b.pull F.rq = (ProjSpace.coord _ none).pull (proj p u.Q) := rfl

lemma diamond : u.ds.perfection p ≫ F.rs = u.dq.perfection p ≫ F.rq := by
  apply F.ext
  · rw [Category.assoc, Category.assoc, F.rs_π, F.rq_π,
      ← Category.assoc, ← Hom.perfection_comp, u.ds_s,
      Hom.perfection_comp, Category.assoc, ← Category.assoc (u.dq.perfection p),
      ← Hom.perfection_comp, u.dq_q]
  · exact (F.rs_v_pull _).trans (u.dq_pull (proj p _)).symm

end Fire
end OAI.NumberTheory.Langlands.AG.Wing
