module

public import Mathlib.Algebra.QuadraticAlgebra.Defs
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LieAlgebras.Tan

/-!
# Pair infinitesimal tests

To-linear-order relations for points at a principal congruence level.
The pair ring is a convenient source of interpolation tests in the
construction of the local syntomic complexes.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence DualNumber

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Depth

variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']

/-- The pair ring, with a generator e satisfying e² = we.
For regular w this is R ×_{R/w} R. -/
abbrev Pair (w : R) := QuadraticAlgebra R 0 w

namespace Pair

def start (w : R) : Pair w →+* R where
  toFun x := x.re
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' := by simp

def stop (w : R) : Pair w →+* R where
  toFun x := x.re + w * x.im
  map_zero' := by simp
  map_one' := by change 1 + w * 0 = 1; simp
  map_add' := by simp; intros; ring
  map_mul' := by simp; intros; ring

variable {w : R} {w' : R'}

def tangent (g : R →+* R') (hg : g w = 0) : Pair w →+* R'[ε] where
  toFun x := ⟨g x.re, g x.im⟩
  map_zero' := by ext <;> simp
  map_one' := by
    ext
    · exact map_one _
    · exact map_zero _
  map_add' := by
    intro x y
    ext
    · change g (x + y).re = g x.re + g y.re
      simp
    · change g (x + y).im = g x.im + g y.im
      simp
  map_mul' := by
    intro x y
    ext
    · change g (x * y).re = g x.re * g y.re
      simp
    · change g (x * y).im = g x.re * g y.im + g x.im * g y.re
      simp [hg]

@[simp] lemma start_apply (x : Pair w) : start w x = x.re := rfl
@[simp] lemma stop_apply (x : Pair w) : stop w x = x.re + w*x.im := rfl
lemma tangent_apply (g : R →+* R') (hg : g w = 0) (x : Pair w) :
    tangent g hg x = ⟨g x.re, g x.im⟩ := rfl

def map (f : R →+* R') (hf : f w = w') : Pair w →+* Pair w' where
  toFun x := ⟨f x.re, f x.im⟩
  map_zero' := by ext <;> simp
  map_one' := by
    ext
    · exact map_one _
    · exact map_zero _
  map_add' := by intros; ext <;> simp
  map_mul' := by intros; ext <;> simp [hf]

@[simp] lemma map_apply (f : R →+* R') (hf : f w = w') (x : Pair w) :
    map f hf x = ⟨f x.re, f x.im⟩ := rfl

end Pair

variable {S : Scheme.{0}}

def interval (s : S.pt R) (w : R) : S.pt (Pair w) :=
  s.map (algebraMap _ _)

lemma interval_start (s : S.pt R) (w : R) : (interval s w).map (Pair.start w) = s := by
  unfold interval
  rw [Scheme.pt.map_map]
  exact s.map_id

lemma interval_stop (s : S.pt R) (w : R) : (interval s w).map (Pair.stop w) = s := by
  unfold interval
  rw [Scheme.pt.map_map]
  convert s.map_id using 2
  ext
  simp

variable {s : S.pt R} {s' : S.pt R'} {w : R} {w' : R'} {G : AGp S}

lemma interval_tangent (g : R →+* R') (hg : g w = 0) (h : s.map g = s') :
    (interval s w).map (Pair.tangent g hg) = AGp.thick s' := by
  unfold interval AGp.thick
  rw [← h, Scheme.pt.map_map, Scheme.pt.map_map]
  congr 1
  ext <;> simp [Pair.tangent_apply]

lemma interval_map (f : R →+* R') (hf : f w = w') (h : s.map f = s') :
    (interval s w).map (Pair.map f hf) = interval s' w' := by
  unfold interval
  rw [← h, Scheme.pt.map_map, Scheme.pt.map_map]
  congr 1
  ext <;> simp

structure Ends (y : G.pt (interval s w)) (x : G.pt s) : Prop where
  start : G.map _ (interval_start s w) y = 0
  stop : G.map _ (interval_stop s w) y = x

def Direction (y : G.pt (interval s w)) (v : G.Tan s) : Prop :=
  ∀ {R' : Type} [CommRing R'] (g : R →+* R') (hg : g w = 0)
    {s' : S.pt R'} (h : s.map g = s'),
    G.map _ (interval_tangent g hg h) y = (G.tanMap _ h v).pt
/-- `x = exp(wv) mod w²`. -/
def Matches (w : R) (x : G.pt s) (v : G.Tan s) : Prop :=
  ∃ y : G.pt (interval s w), Ends y x ∧ Direction y v

variable {x x' : G.pt s} {v v' : G.Tan s}

lemma Matches.zero (w : R) : Matches w (0 : G.pt s) 0 :=
  ⟨0, ⟨map_zero _, map_zero _⟩, by intro _ _ _ _ _ _; simp⟩

lemma Matches.sub (m : Matches w x v) (m' : Matches w x' v') :
    Matches w (x - x') (v - v') := by
  obtain ⟨y, e, d⟩ := m
  obtain ⟨y', e', d'⟩ := m'
  refine ⟨y - y', ⟨?_, ?_⟩, ?_⟩
  · rw [map_sub, e.start, e'.start, sub_self]
  · rw [map_sub, e.stop, e'.stop]
  · intro _ _ g hg _ h
    rw [map_sub, d g hg h, d' g hg h, map_sub]
    rfl

lemma Matches.map (f : R →+* R') (hf : f w = w') (h : s.map f = s') (m : Matches w x v) :
    Matches w' (G.map f h x) (G.tanMap f h v) := by
  obtain ⟨y, e, d⟩ := m
  refine ⟨G.map _ (interval_map f hf h) y, ⟨?_, ?_⟩, ?_⟩
  · rw [← (G.map _ h).map_zero, ← e.start, AGp.map_map, AGp.map_map]
    rfl
  · rw [← e.stop, AGp.map_map, AGp.map_map]
    apply DFunLike.congr_fun
    apply AGp.map_congr
    ext; simp [hf]
  · intro _ _ g hg _ h'
    rw [AGp.map_map, AGp.tanMap_tanMap]
    exact d (g.comp f) (by rw [RingHom.comp_apply,hf,hg]) (by rw [← Scheme.pt.map_map,h,h'])

end OAI.AlgebraicGeometry.FunctionFieldBSD.Depth
