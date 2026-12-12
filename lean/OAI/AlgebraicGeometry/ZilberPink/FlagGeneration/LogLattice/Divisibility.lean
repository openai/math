module

public import Mathlib.FieldTheory.Separable
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Simple zero testing on a line
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice
open Polynomial Matrix

variable {A R : Type} [CommRing A] [CommRing R] {p : A →+* ℂ}
  {n : Type}

abbrev ev (p : A →+* ℂ) (c : ℂ) : A[X] →+* ℂ := eval₂RingHom p c

lemma ev_def (p : A →+* ℂ) (c) (f) :
    ev p c f = (f.map p).eval c := eval₂_eq_eval_map ..

lemma ev_map (φ : A →+* R) (q : R →+* ℂ) (c) (f) :
    ev q c (f.map φ) = ev (q.comp φ) c f := eval₂_map ..

lemma mat_ev_map (φ : A →+* R) (q : R →+* ℂ) (c) (M : Matrix n n A[X]) :
    (M.map (mapRingHom φ)).map (ev q c) = M.map (ev (q.comp φ) c) :=
  Matrix.ext (fun _ _ => ev_map ..)

lemma mat_map_smul (φ : A →+* R) (a : A) (M : Matrix n n A) :
    (a • M).map φ = φ a • M.map φ := Matrix.ext fun i j => map_mul φ a (M i j)

structure Line (p : A →+* ℂ) (g : A[X]) : Prop where
  inj : Function.Injective p
  mon : g.Monic
  sep : g.Separable

namespace Line
variable {g : A[X]}

lemma ne (l : Line p g) : g.map p ≠ 0 := (l.mon.map p).ne_zero

lemma dvd (l : Line p g) {f : A[X]} (h : ∀ c, ev p c g = 0 → ev p c f = 0) :
    g ∣ f := by
  apply (Polynomial.map_dvd_map p l.inj l.mon).mp
  by_cases hf : f.map p = 0
  · rw [hf]; exact dvd_zero _
  refine (IsAlgClosed.splits _).dvd_of_roots_le_roots l.ne
    ((Multiset.le_iff_subset (nodup_roots l.sep.map)).mpr fun c => ?_)
  rw [mem_roots l.ne,mem_roots hf]
  simpa only [ev_def, IsRoot] using h c

lemma dvd_mat (l : Line p g) {M : Matrix n n A[X]}
    (h : ∀ c, ev p c g = 0 → M.map (ev p c) = 0) :
    ∃ N, M = g • N := by
  have d i j : g ∣ M i j := l.dvd fun _ hc => congrFun (congrFun (h _ hc) i) j
  choose u hu using d
  exact ⟨Matrix.of u, Matrix.ext hu⟩

lemma finite (l : Line p g) : Set.Finite {c | ev p c g = 0} := by
  simp_rw [ev_def]
  exact finite_setOfPred_isRoot l.ne

lemma dg (l : Line p g) (P : A[X] →+* ℂ) (z : P g = 0) : P (derivative g) ≠ 0 := by
  have ⟨a,b,e⟩ := l.sep
  intro t
  apply zero_ne_one' ℂ
  simpa [z,t] using congrArg P e

lemma divisor (l : Line p g) {f : A[X]} (m : f.Monic) (d : f ∣ g) : Line p f :=
  ⟨l.inj,m,l.sep.of_dvd d⟩

lemma separate (l : Line p g) {a b : A[X]} (e : g = a*b) {P : A[X] →+* ℂ} (z : P a = 0) :
    P b ≠ 0 := by
  intro t
  refine l.dg P (by rw [e,map_mul,z,zero_mul]) ?_
  simp [e, derivative_mul,z,t]
