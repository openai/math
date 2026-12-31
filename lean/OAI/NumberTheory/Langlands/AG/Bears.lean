module

public import OAI.NumberTheory.Langlands.AG.ValEnv.Extend
public import OAI.NumberTheory.Langlands.AG.SmoothDefs
import OAI.NumberTheory.Langlands.EtaleLift

/-! # Finite values and étale lifts of centered valuation points -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open Langlands

open _root_.CategoryTheory Space QC

variable {k : Type} [CommRing k] {A B : ValEnv k}

namespace ValEnv

/-- Nonzero and has the specified value. -/
def Bears (A : ValEnv k) (x : A.R) (r : ℝ) : Prop := x ≠ 0 ∧ A.val (A.ι x) = r

namespace Bears

variable {x y : A.R} {r s : ℝ}

lemma unique (h : A.Bears x r) (h' : A.Bears x s) : r = s :=
  h.2.symm.trans h'.2

lemma exists_val (hx : x ≠ 0) : ∃ r, A.Bears x r :=
  ⟨_, hx, rfl⟩

lemma mul (h : A.Bears x r) (h' : A.Bears y s) : A.Bears (x*y) (r+s) :=
  ⟨mul_ne_zero h.1 h'.1, by rw [A.ι_mul, A.val_mul (A.ι_eq_zero.not.mpr h.1)
    (A.ι_eq_zero.not.mpr h'.1), h.2, h'.2]⟩

lemma cancel (h : A.Bears (x*y) (r+s)) (h' : A.Bears y s) : A.Bears x r := by
  obtain ⟨u, hu⟩ := exists_val (mul_ne_zero_iff.mp h.1).1
  obtain rfl := add_right_cancel ((hu.mul h').unique h)
  exact hu

lemma unit (h : IsUnit x) : A.Bears x 0 := ⟨h.ne_zero, A.val_isUnit h⟩

lemma nonneg (h : A.Bears x r) : 0 ≤ r :=
  h.2 ▸ A.val_nonneg (A.ι_eq_zero.not.mpr h.1)

lemma eq_zero (h : A.Bears x r) : r = 0 ↔ IsUnit x := by
  rw [← h.2, A.val_eq_zero_iff (A.ι_eq_zero.not.mpr h.1)]

lemma pos (h : A.Bears x r) (hx : ¬ IsUnit x) : 0 < r :=
  h.nonneg.lt_of_ne (Ne.symm (h.eq_zero.not.mpr hx))

lemma pow (h : A.Bears x r) (n : ℕ) : A.Bears (x^n) (n * r) := by
  induction n with
  | zero => simpa using (unit (A := A) isUnit_one)
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul h

lemma of_pow {n : ℕ} (hn : 0 < n) (h : A.Bears (x^n) s) : A.Bears x (s / n) := by
  obtain ⟨u, hu⟩ := exists_val (show x ≠ 0 by rintro rfl; exact h.1 (zero_pow hn.ne'))
  rw [h.unique (hu.pow n), mul_div_cancel_left₀ _ (by positivity)]
  exact hu

lemma ext (h : A.Bears x r) (e : A.Ext B) : B.Bears (e.r x) r :=
  ⟨e.ne_r h.1, (e.val_r h.1).trans h.2⟩

lemma ext_iff (e : A.Ext B) : B.Bears (e.r x) r ↔ A.Bears x r := by
  refine ⟨fun h => ?_, (·.ext e)⟩
  obtain ⟨u, hu⟩ := exists_val (show x ≠ 0 by rintro rfl; exact h.1 (map_zero e.r.hom))
  exact h.unique (hu.ext e) ▸ hu

end Bears
end ValEnv

variable {X Y : Space k} {f : Y ⟶ X}
open IsLocalRing

lemma ValEnv.Ext.closed (e : A.Ext B) (x : X A.R) :
    point (X.map e.r x) (closedPoint _) = point x (closedPoint _) := by
  have := e.isLocal_r
  rw [point_map, show primeMap e.r _ = _ from comap_closedPoint e.r.hom.toRingHom]

lemma Space.closed_over {R : CommAlgCat.{0} k} [IsLocalRing R]
    (x : X R) (p : Y.Pt) (he : ptMap f p = point x (closedPoint _)) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (π : R ⟶ CommAlgCat.of k K)
      (y : Y (CommAlgCat.of k K)),
      f.app y = X.map π x ∧ point y ⊥ = p ∧
        primeMap π ⊥ = closedPoint _ ∧ IsLocalHom π.hom.toRingHom := by
  obtain ⟨q, hq, hq'⟩ := (pb.isPullback f (ofPoint x)).exists_pt p
    ((ptSpec R).symm (closedPoint _)) (by rw [ptMap_ofPoint, he, Homeomorph.apply_symm_apply])
  induction q using Pt.inductionField with
  | point K y =>
    rcases y with ⟨⟨y, π⟩, e⟩
    have hc : primeMap π ⊥ = closedPoint _ :=
      (ptSpec_point π _).symm.trans ((congrArg (ptSpec R) hq').trans ((ptSpec R).apply_symm_apply _))
    refine ⟨K, _, _, π, y, e, hq, hc, ⟨fun a ha => ?_⟩⟩
    by_contra hn
    have : a ∈ (primeMap π ⊥).asIdeal := hc.symm ▸ hn
    exact ha.ne_zero this

lemma ValEnv.etale_lift (A : ValEnv k) [IsAlgClosed A.K] (hf : Etale f)
    (x : X A.R) (p : Y.Pt) (he : ptMap f p = point x (closedPoint _)) :
    ∃ y, f.app y = x ∧ point y (closedPoint _) = p := by
  obtain ⟨K, _, _, π, y, e, hp, hπ, _⟩ := Space.closed_over x p he
  have := (VClosed.of_frac (R := A.R) A.K).strictLocal
  obtain ⟨z, ⟨hz, rfl⟩, -⟩ := hf.etaleLift (Field.toIsField K) π y x e
  exact ⟨z, hz, by rwa [point_map, hπ] at hp⟩

lemma ValEnv.etale_ext (A : ValEnv k) (hf : Etale f)
    (x : X A.R) (p : Y.Pt) (he : ptMap f p = point x (closedPoint _)) :
    ∃ (B : ValEnv k) (e : A.Ext B), ∃ y,
      f.app y = X.map e.r x ∧ point y (closedPoint _) = p := by
  obtain ⟨B, ⟨e⟩, _⟩ := A.extend_algClosed
  exact ⟨B, e, B.etale_lift hf _ p (by rwa [e.closed])⟩

end OAI.NumberTheory.Langlands.AG
