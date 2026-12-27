module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Collision.Prefix
import Mathlib.Algebra.Polynomial.RingDivision

/-!
# Interpolation projectors
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Finset Polynomial Real

namespace BSD.P2.Collision

variable {K L : Type*} [Field K] [Field L]

/-- Vanishing at `x` through order `k`. -/
def Vanish (p : K[X]) (x : K) (k : ℕ) : Prop := X^k ∣ taylor x p

variable {p q g : K[X]} {x : K} {k l d : ℕ}

lemma vanish_iff : Vanish p x k ↔ (X-C x)^k ∣ p := by
  constructor
  · intro h
    simpa [taylor_X,taylor_pow,taylor_taylor,sub_eq_add_neg] using
      _root_.map_dvd (taylorAlgHom (-x)) h
  · intro h
    simpa [Vanish,taylor_pow,taylor_X,taylor_C] using
      _root_.map_dvd (taylorAlgHom x) h

lemma Vanish.weaken (h : Vanish p x k) (hl : l ≤ k) : Vanish p x l :=
  dvd_trans (pow_dvd_pow X hl) h

lemma vanish_sub : Vanish (p-q) x k ↔ low k (taylor x p) = low k (taylor x q) := by
  rw [Vanish,map_sub,low_eq_low]

lemma Vanish.sub (hp : Vanish p x k) (hq : Vanish q x k) : Vanish (p-q) x k := by
  rw [Vanish,map_sub]
  exact dvd_sub hp hq

lemma vanish_map_iff (φ : K →+* L) :
    Vanish (p.map φ) (φ x) k ↔ Vanish p x k := by
  rw [Vanish, ← map_taylor, X_pow_dvd_iff,Vanish,X_pow_dvd_iff]
  simp only [coeff_map,_root_.map_eq_zero]

/-- Interpolate at `x`: match prefix there, vanish at zeros of the shifted `g`. -/
def atPatch (k l : ℕ) (x : K) (g p : K[X]) :=
  taylor (-x) (patched k l g (taylor x p))

lemma degree_atPatch (hg : g.natDegree ≤ d) :
    (atPatch k l x g p).degree < (↑(l*d+k) : WithBot ℕ) := by
  rw [atPatch,degree_taylor]
  exact degree_patched hg

lemma vanish_sub_atPatch (hg : g.coeff 0 = 1) :
    Vanish (p - atPatch k l x g p) x k := by
  rw [vanish_sub,atPatch,taylor_taylor,add_neg_cancel,taylor_zero,low_patched hg]

lemma vanish_atPatch {y : K} (hg : g.IsRoot (y-x)) :
    Vanish (atPatch k l x g p) y l := by
  rw [Vanish,atPatch,taylor_taylor,← sub_eq_add_neg,patched,taylor_mul,taylor_pow]
  refine dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd ?_ _) _
  rw [X_dvd_iff,taylor_coeff_zero]
  exact hg

@[simp] lemma map_atPatch (φ : K →+* L) :
    (atPatch k l x g p).map φ = atPatch k l (φ x) (g.map φ) (p.map φ) := by simp [atPatch]

/-- The kernel `1-DX` for collision with `x+1/D`. -/
def linkPoly (D : K) : K[X] := 1 - C D * X

@[simp] lemma linkPoly_coeff (D : K) : (linkPoly D).coeff 0 = 1 := by simp [linkPoly]

lemma degree_linkPoly (D : K) : (linkPoly D).natDegree ≤ 1 :=
  natDegree_sub_le_of_le (n := 1) (m := 1) (by simp) (natDegree_mul_le.trans (by simp))

lemma root_linkPoly {D : K} (h : D ≠ 0) : (linkPoly D).IsRoot (D⁻¹) := by simp [IsRoot,linkPoly,h]

@[simp] lemma map_linkPoly (φ : K →+* L) (D : K) :
    (linkPoly D).map φ = linkPoly (φ D) := by simp [linkPoly]

namespace Gauge

variable {v : Gauge K} {r t u : ℝ}

lemma patch_fit_low (hd : (atPatch k l x g p).natDegree ≤ d)
    (hu : 0 ≤ u) (hx : v.av x ≤ exp u) (hp : v.Fits (low k (taylor x p)) r)
    (hg : v.Fits g t) (ht : 0 ≤ t) :
    v.Fits (atPatch k l x g p) (r + ((k:ℝ)+l)*t + (3*k+l)*v.H + d*(u + 2*v.H)) := by
  rw [atPatch,natDegree_taylor] at hd
  exact (patched_fit hp hg ht).taylor_bound hd hu (by simpa)

lemma link_fit {D : K} (ht : 0 ≤ t) (hD : v.av D ≤ exp t) :
    v.Fits (linkPoly D) (t+v.H) :=
  (v.one_fit.mono ht).sub (by simpa using (v.C_fit hD).mul v.X_fit)

end Gauge
end BSD.P2.Collision

end OAI.NumberTheory.BirchSwinnertonDyer
