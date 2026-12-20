module

public import OAI.NumberTheory.BSD.C14.Box.PointDefs
public import OAI.NumberTheory.BSD.C13.Change.Follows
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Statistic
public import OAI.NumberTheory.BSD.Central.Point.Flat
public import OAI.NumberTheory.BSD.C13.Change.Wave
public import OAI.NumberTheory.BSD.C03.TensorMaps
import OAI.NumberTheory.BSD.Central.Point.RegularTensor
import OAI.NumberTheory.BSD.Cat.Grid.RectStage
import OAI.NumberTheory.BSD.C09.Rect

/-!
# Matching with specialization

`Trail`: a length-preserving rank match which also matches specializations.
Built by composing elementary steps: bundle isomorphisms, cylinder
extensions by rank-one spectators, and sequences of waves.

To transport fixed-width laws, we use this same track at generic and
local Points. Thus an identity saying that an expression commutes with
specialization also transports.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage Obj OrderDual
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD.C13

variable {A : AC} [A.Tensor] {B C D E : A.Bundle}

structure Trail (B C : A.Bundle) where
  rel (P : A.Point) : RankRel (P.obj B).DCut (P.obj C).DCut
  scale (P : A.Point) : (rel P).scale = 1
  spec {x : B.DCut} {y : C.DCut} :
    (rel A.genPoint) x y →
    ∀ P, (rel P) (P.dspec B x) (P.dspec C y)

namespace Trail

abbrev gen (t : Trail B C) : RankRel B.DCut C.DCut :=
  t.rel A.genPoint

def trans (t : Trail B C) (u : Trail C D) : Trail B D where
  rel P := (t.rel P).trans (u.rel P)
  scale P := show (u.rel P).scale * _ = 1 by rw [u.scale, t.scale, mul_one]
  spec := fun ⟨_, h, h'⟩ P => ⟨_, t.spec h P, u.spec h' P⟩

variable (t : Trail B C) {x : B.DCut} {y : C.DCut} {z : D.DCut}

theorem len_eq (h : t.gen x y) : len y = len x :=
  (t.gen.len h).trans (by rw [gen, t.scale, one_mul])

theorem then_gen {u : Trail C D} (h : t.gen x y) (k : u.gen y z) :
    (t.trans u).gen x z := ⟨_, h, k⟩

/-- Transfer the fact that an expression specializes correctly. -/
theorem transfer_spec (h : t.gen x y) {P : A.Point}
    {v : (P.obj B).DCut} {w : (P.obj C).DCut} (k : (t.rel P) v w)
    (e : P.dspec B x = v) :
    P.dspec C y = w :=
  (t.rel P).eq (t.spec h P) k e

end Trail

/-- The same trail is available after tensoring by any fixed bundle. -/
structure Echo (B C : A.Bundle) extends Trail B C where
  left (K : A.Bundle) : Trail (K ⊗ᵦ B) (K ⊗ᵦ C)
  follows {x y} : toTrail.gen x y →
    ∀ {K : A.Bundle} (z : K.DCut), (left K).gen (z ⊗ᵈ x) (z ⊗ᵈ y)

def Echo.trans (t : Echo B C) (u : Echo C D) : Echo B D where
  toTrail := t.toTrail.trans u.toTrail
  left K := (t.left K).trans (u.left K)
  follows := fun ⟨_, h, h'⟩ _ z => ⟨_, t.follows h z, u.follows h' z⟩

section Iso

variable {S : Stage} [S.Full] {X Y : S.Obj}

def isoRel (e : X ≅ₒ Y) : RankRel X.DCut Y.DCut :=
  (RankRel.ofMap (e.hom.rIso e.bijective).toOrderIso
    1 zero_le_one (fun x => (Hom.len_map_of_injective e.injective x).trans (one_mul _).symm)).dual

theorem isoRel_of (e : X ≅ₒ Y) {x : X.DCut} {y : Y.DCut} (h : e.hom.dcomap x = y) :
    isoRel e x y := h

variable [S.Tensor] {X' Y' : S.Obj}

theorem isoRel_braid (x : X.DCut) (y : Y.DCut) :
    isoRel (X.braid Y) (x ⊗ᵈ y) (y ⊗ᵈ x) :=
  map_braid_cross (ofDual x) (ofDual y)

theorem isoRel_tens {e : X ≅ₒ Y} {e' : X' ≅ₒ Y'}
    {x : X.DCut} {x' : X'.DCut} {y : Y.DCut} {y' : Y'.DCut}
    (h : isoRel e x y) (h' : isoRel e' x' y') :
    isoRel (e.tens e') (x ⊗ᵈ x') (y ⊗ᵈ y') := by
  change e.hom.dcomap x = y at h
  change e'.hom.dcomap x' = y' at h'
  rw [← h, ← h']
  exact Hom.map_cross_of_surjective e.surjective e'.surjective (ofDual x) (ofDual x')

end Iso

namespace Trail

def ofIso (e : B ≅ᵦ C) : Trail B C where
  rel P := isoRel (P.mapIso e)
  scale _ := rfl
  spec {x y} h P := by
    change e.fiber.hom.dcomap x = y at h
    rw [← h]
    exact P.mapIso_map_spec e (ofDual x)

theorem ofIso_gen (e : B ≅ᵦ C) {x : B.DCut} {y : C.DCut} (h : e.fiber.hom.dcomap x = y) :
    (ofIso e).gen x y := h

def cylMap (B K : A.Bundle) (P : A.Point) :
    BoundedLatticeHom (P.obj B).Cut (P.obj (B ⊗ᵦ K)).Cut where
  toFun := P.cyl B K
  map_top' := by simp [AC.Point.cyl]
  map_bot' := by simp [AC.Point.cyl]
  map_inf' x y := by simp [AC.Point.cyl, Hom.comap_inf]
  map_sup' x y := by
    simp only [AC.Point.cyl, AddFun.cut_sup]
    exact ((P.tensIso B K).hom.rIso (P.tensIso B K).bijective).toOrderIso.symm.map_sup _ _

def cyl (B K : A.Bundle) (hK : K.rank = 1) : Trail B (B ⊗ᵦ K) where
  rel P := (RankRel.ofMap (cylMap B K P) 1 zero_le_one
    (fun x => (P.len_cyl B K x).trans (by rw [hK, mul_comm]))).dual
  scale _ := rfl
  spec {x y} h P := by
    change K.fiber.tensRight.cut (ofDual x) = ofDual y at h
    change P.cyl B K (P.spec B (ofDual x)) = P.spec (B ⊗ᵦ K) (ofDual y)
    rw [← h, P.spec_cyl]

theorem cyl_gen {K : A.Bundle} (hK : K.rank = 1) (x : B.DCut) :
    (cyl B K hK).gen x (x ⊗ᵈ ⊤) := by
  change K.fiber.tensRight.cut (ofDual x) =
    (ofDual x).cross (⊥ : K.fiber.Cut)
  rw [tensRight_cut, Cut.cross_bot]

theorem cyl_gen_eq {K : A.Bundle} {hK : K.rank = 1} {x : B.DCut} {y : (B ⊗ᵦ K).DCut}
    (h : (cyl B K hK).gen x y) :
    y = x ⊗ᵈ ⊤ :=
  (cyl B K hK).gen.unique h (cyl_gen hK x)

end Trail

namespace Echo

def right (t : Echo B C) (K : A.Bundle) : Trail (B ⊗ᵦ K) (C ⊗ᵦ K) :=
  (Trail.ofIso (B.braid K)).trans ((t.left K).trans (Trail.ofIso (K.braid C)))

variable (t : Echo B C) {x : B.DCut} {y : C.DCut}

theorem follows_right (h : t.gen x y) {K : A.Bundle} (z : K.DCut) :
    (t.right K).gen (x ⊗ᵈ z) (y ⊗ᵈ z) :=
  ⟨_, isoRel_braid _ _, _, t.follows h z, isoRel_braid _ _⟩

def both (t : Echo B C) (u : Echo D E) : Trail (B ⊗ᵦ D) (C ⊗ᵦ E) :=
  (t.right D).trans (u.left C)

theorem follows_both (u : Echo D E) (h : t.gen x y) {x' : D.DCut} {y' : E.DCut}
    (h' : u.gen x' y') :
    (t.both u).gen (x ⊗ᵈ x') (y ⊗ᵈ y') :=
  ⟨_, t.follows_right h _, u.follows h' _⟩

def ofIso (e : B ≅ᵦ C) : Echo B C where
  toTrail := Trail.ofIso e
  left K := Trail.ofIso ((AC.Bundle.Iso.refl K).tens e)
  follows h K z := by exact isoRel_tens (isoRel_of _ (Hom.id_map (ofDual z))) h

def cyl (B K : A.Bundle) (hK : K.rank = 1) : Echo B (B ⊗ᵦ K) where
  toTrail := Trail.cyl B K hK
  left D := (Trail.cyl (D ⊗ᵦ B) K hK).trans (Trail.ofIso (D.assoc B K))
  follows {x y} h D z := by
    rw [Trail.cyl_gen_eq h]
    exact ⟨_, Trail.cyl_gen hK _, map_assoc_cross (ofDual z) (ofDual x) ⊥⟩

end Echo

namespace PWave

def tens (x : PWave B C) (y : PWave D E) : PWave (B ⊗ᵦ D) (C ⊗ᵦ E) where
  map P := P.tensIsoMap (x.map P) (y.map P)
  sync P := by
    rw [AC.Point.tensIsoMap_hom, AC.Point.genPoint_tensHom]
    exact (x.sync P).tens (y.sync P)

def trail (t : ℕ → PWave B C) : Trail B C where
  rel P := (followsRel (fun n => (t n).map P)).dual
  scale _ := rfl
  spec {x y} h P := by
    change Follows (fun n => (t n).gen) (ofDual x) (ofDual y) at h
    exact h.act (P.continuous_spec C) (fun n => ((t n).sync P).spec_map
      ((t n).gen.injective) ((t n).map P).injective (ofDual x) |>.symm)

def echo (t : ℕ → PWave B C) : Echo B C where
  toTrail := trail t
  left K := trail (fun n => (refl K).tens (t n))
  follows {x y} h K z := by
    change Follows (fun n => (t n).gen) (ofDual x) (ofDual y) at h
    change Follows (fun n => ((refl K).tens (t n)).gen)
      ((ofDual z).cross (ofDual x)) ((ofDual z).cross (ofDual y))
    apply h.act
    · exact (K.fiber.rect C.fiber).continuous_cross_comp continuous_const continuous_id
    · intro n
      change (A.genPoint.tensHom (B := K) (B' := K) (C := B) (C' := C)
        K.fiber.id (t n).gen.hom).map _ = _
      rw [AC.Point.genPoint_tensHom, Hom.map_cross_of_surjective Function.surjective_id
        (t n).gen.surjective, Hom.id_map]

end PWave

open C07

section Stat
variable {ι G τ : Type*} [Fintype ι]

variable {S : Stage} [S.Full] [S.Tensor] {X Y K : S.Obj}
variable {p : ι → G → ℝ → X.DCut} {q : ι → G → ℝ → Y.DCut} {f g : τ → ι → G}

/-- Compare statistics using rank relations. -/
theorem stat_len_eq (R : RankRel X.DCut Y.DCut)
    (P : RankRel (X ⊗ₒ K).DCut (Y ⊗ₒ K).DCut) (hs : P.scale = 1)
    (hp : ∀ x y, R x y → ∀ z, P (x ⊗ᵈ z) (y ⊗ᵈ z))
    (h : ∀ j i r, R (p i (f j i) r) (q i (g j i) r))
    (k : τ → K.DCut) (v : ℝ) :
    len (statistic q g k v) = len (statistic p f k v) := by
  have : P (statistic p f k v) (statistic q g k v) :=
    P.iSup fun j => hp _ _ (R.iSup fun _ => R.iInf fun i => h j i _) _
  rw [P.len this, hs, one_mul]

theorem iso_stat (e : X ≅ₒ Y)
    (h : ∀ j i r, e.hom.dcomap (p i (f j i) r) = q i (g j i) r)
    (k : τ → K.DCut) (v : ℝ) :
    len (statistic q g k v) = len (statistic p f k v) := by
  refine stat_len_eq (isoRel e) (isoRel (e.tens (.refl K))) rfl
    (fun _ _ h z => isoRel_tens h ?_) h k v
  exact Hom.id_map (ofDual z)

theorem Echo.stat {K : A.Bundle} (t : Echo B C)
    {p : ι → G → ℝ → B.DCut} {q : ι → G → ℝ → C.DCut}
    (h : ∀ i j r, t.gen (p i j r) (q i j r))
    (tag : τ → ι → G) (k : τ → K.DCut) (v : ℝ) :
    len (statistic q tag k v) = len (statistic p tag k v) := by
  exact stat_len_eq t.gen (t.right K).gen ((t.right K).scale A.genPoint)
    (fun _ _ h z => t.follows_right h z) (fun _ _ _ => h ..) k v

end Stat

end OAI.NumberTheory.BSD.C13
