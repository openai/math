module

public import Mathlib.Topology.MetricSpace.Isometry
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Based
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleComparison
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.CutExact
public import OAI.NumberTheory.Langlands.AF.SubVia
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IsoCut

/-!
# Calculating through a tensor arithmetic comparison
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
open scoped Ac

variable {R S : Arith}

namespace TMap

/-- Single bundle framing for a tensor map. -/
structure Plate (m : TMap R S) (A : R.Bundle) (B : S.Bundle) where
  i : IsoA (m.c A.obj) B.obj

namespace Plate

variable {m : TMap R S} {A B C : R.Bundle} {A' B' C' : S.Bundle}
    (x : m.Plate A A') (y : m.Plate B B') (z : m.Plate C C')

def g : IsoA (m.g A.gen) A'.gen := m.cmp _ _ x.i
def cut (p : A.Cut) : A'.Cut := m.g.subVia x.g p

def tensor : m.Plate (A.tensor B) (A'.tensor B') := ⟨m.tc.cmul x.i y.i⟩

theorem tensor_g : (x.tensor y).g = m.tg.cmul x.g y.g := m.cmp_tensor ..

def Arrow (f : Mor A.obj B.obj) (f' : Mor A'.obj B'.obj) : Prop :=
  m.c.Carries x.i y.i f f'

theorem id : x.Arrow x (aid _) (aid _) := m.c.carries_aid _


namespace Arrow
variable {x y z} {f : Mor A.obj B.obj} {f' : Mor A'.obj B'.obj}

theorem c (h : x.Arrow y f f') : m.c.Carries x.i y.i f f' := h

theorem seq {g g'} (h : x.Arrow y f f') (k : y.Arrow z g g') :
    x.Arrow z (f ≫ₐ g) (f' ≫ₐ g') := h.c.seq k

theorem inv {e : IsoA A.obj B.obj} {e' : IsoA A'.obj B'.obj}
    (h : x.Arrow y e.hom e'.hom) : y.Arrow x e.inv e'.inv := h.c.inv

theorem tensor {D : R.Bundle} {D' : S.Bundle} {w : m.Plate D D'} {g g'}
    (h : x.Arrow y f f') (k : z.Arrow w g g') :
    (x.tensor z).Arrow (y.tensor w) (f ⊗ₐ g) (f' ⊗ₐ g') :=
  h.c.tensor m.tc.toSemMonoidal k

theorem g (h : x.Arrow y f f') :
    m.g.Carries x.g y.g (A.map B f) (A'.map B' f') :=
  (m.carries_iff ..).mp h

theorem pull (h : x.Arrow y f f') (p) :
    x.cut ((A.map B f).pull p) = (A'.map B' f').pull (y.cut p) :=
  h.g.subVia_pull m.exactG p

theorem push (h : x.Arrow y f f') (p) :
    y.cut ((A.map B f).push p) = (A'.map B' f').push (x.cut p) :=
  h.g.subVia_push m.exactG p

theorem range (h : x.Arrow y f f') :
    y.cut (A.map B f).range = (A'.map B' f').range :=
  h.g.subVia_range m.exactG


variable (z)

theorem lpull (h : x.Arrow y f f') (p) :
    (z.tensor x).cut ((C.gen ◁ₐ A.map B f).pull p) =
      (C'.gen ◁ₐ A'.map B' f').pull ((z.tensor y).cut p) := by
  have k := (z.id.tensor h).pull p
  rw [Bundle.map_tensor, Bundle.map_tensor, Bundle.map_aid, Bundle.map_aid] at k
  exact k

theorem rpull (h : x.Arrow y f f') (p) :
    (x.tensor z).cut (((A.map B f) ▷ₐ C.gen).pull p) =
      ((A'.map B' f') ▷ₐ C'.gen).pull ((y.tensor z).cut p) := by
  have k := (h.tensor z.id).pull p
  rw [Bundle.map_tensor, Bundle.map_tensor, Bundle.map_aid, Bundle.map_aid] at k
  exact k

end Arrow

theorem cut_inf (p q) : x.cut (p ⊓ q) = x.cut p ⊓ x.cut q :=
  m.exactG.subVia_inf _ _ _

theorem assoc : ((x.tensor y).tensor z).Arrow (x.tensor (y.tensor z))
    (tAssoc ..).hom (tAssoc ..).hom := m.tc.carries_assoc ..

theorem braid : (x.tensor y).Arrow (y.tensor x) (tBraid ..).hom (tBraid ..).hom :=
  m.tc.carries_braid ..

theorem degree (h : ∀ p, (m.bundle A).d (m.g.sub p) = A.d p) (p) :
    A'.d (x.cut p) = A.d p :=
  ((m.bundle A).d_iso _ x.i _).trans (h p)


theorem lcyl (p : B.Cut) :
    (x.tensor y).cut ((tLeft A.gen).sub p) =
      (tLeft A'.gen).sub (y.cut p) := by
  obtain ⟨j,hj⟩ := m.exactG.carries_incl (i := y.g) (S := p) rfl
  have h := ((m.g.carries_aid x.g).tensor m.tg.toSemMonoidal hj).subVia_range m.exactG
  rw [← tensor_g] at h
  exact h

theorem rcyl (p : A.Cut) :
    (x.tensor y).cut ((tRight B.gen).sub p) =
      (tRight B'.gen).sub (x.cut p) := by
  obtain ⟨j,hj⟩ := m.exactG.carries_incl (i := x.g) (S := p) rfl
  have h := (hj.tensor m.tg.toSemMonoidal (m.g.carries_aid y.g)).subVia_range m.exactG
  rw [← tensor_g] at h
  exact h

variable (hr : ∀ X, S.rank (m.g X) = R.rank X)
include hr

theorem rank (p : A.Cut) : Ranked.rk (x.cut p) = Ranked.rk p := by
  obtain ⟨j,_⟩ := m.exactG.carries_incl (i := x.g) (S := p) rfl
  exact ((len S.G).iso j).symm.trans (hr _)

theorem isometry : Isometry x.cut :=
  Isometry.of_dist_eq fun p q => by
    simp [dist_eq_rdist, rdist, gap, ← cut_inf, x.rank hr]

theorem le_iff {p q} : x.cut p ≤ x.cut q ↔ p ≤ q := by
  rw [← inf_eq_left, ← cut_inf, (x.isometry hr).injective.eq_iff, inf_eq_left]

end Plate

end TMap


namespace BasedTMap
variable {C : Ac} [Tensor C] {F : TFun C R.B} {G : TFun C S.B} (m : BasedTMap F G)

def frame (X : C) : m.Plate (F.bundle X) (G.bundle X) := ⟨m.ciso X⟩

theorem frame_cut {X : C} (p : (F.bundle X).Cut) :
    (m.frame X).cut p = m.cut p := rfl

theorem frame_arrow {X Y} (f : Mor X Y) :
    (m.frame X).Arrow (m.frame Y) (R.obj.map (F.map f)) (S.obj.map (G.map f)) :=
  m.iso.natural f

theorem frame_mul (X Y : C) :
    ((m.frame X).tensor (m.frame Y)).Arrow (m.frame (X ⊗ₒ Y))
      (R.obj.map (F.mul X Y).hom) (S.obj.map (G.mul X Y).hom) := by
  let e := m.tc.mul (F.bundle X).obj (F.bundle Y).obj
  let g := (m.ciso X).hom ⊗ₐ (m.ciso Y).hom
  change m.c.map _ ≫ₐ _ = (e.inv ≫ₐ g) ≫ₐ _
  have h : (e.hom ≫ₐ m.c.map (R.obj.map (F.mul X Y).hom)) ≫ₐ (m.ciso _).hom =
      g ≫ₐ S.obj.map (G.mul X Y).hom := m.iso_mul X Y
  rw [Mor.seq_assoc, ← h, Mor.seq_assoc, e.inv_hom_seq]
  rfl

end BasedTMap
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
