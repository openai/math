module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.DimensionInvariant
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Twist
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Euler
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import OAI.NumberTheory.Transcendence.Geo.Proj.TwistQC
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic

/-!
# Finite differences

Twisting by a line bundle acts on additive invariants of coherent
sheaves. Its difference operator increases filtration.

Consequences:

* In top degree, differences are additive in the line bundle.
* Torsion twist preserves Euler characteristic.
-/

noncomputable section

open _root_.AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X : Scheme.{0}} {A : Type*} [AddCommGroup A]

/-- First difference given by twisting. -/
@[expose] public def diff (e : X.Mod → A) (L : X.Line) (M : X.Mod) : A :=
  e (M.twist L) - e M

public lemma diff_mul (e : X.Mod → A) (L K : X.Line) (M : X.Mod) :
    diff e (L * K) M = diff e L M + diff e K M + diff (diff e L) K M := by
  simp only [diff, twist_twist]
  abel

public lemma diff_one (e : X.Mod → A) (M : X.Mod) : diff e 1 M = 0 := by
  simp [diff, twist_one]

section
variable [AlgebraicGeometry.IsNoetherian X] {e : X.Mod → A} {n : ℕ}

public lemma DimInvariant.diff (he : DimInvariant e n) (L : X.Line) :
    DimInvariant (diff e L) (n+1) where
  additive {M N P u v} se hm hn hp := by
    have tw : ShortExact (u.twist L) (v.twist L) := ⟨se.inj, se.exact, se.surj⟩
    unfold ModSh.diff
    rw [he.additive se hm hn hp, he.additive tw (hm.twist L) (hn.twist L) (hp.twist L)]
    abel
  zero hm hd := sub_eq_zero.mpr
    (he.congr_length (hm.twist L) hm hd hd (fun _ _ => rfl))

public lemma diff_mul_of_dimLT (he : DimInvariant e n) (L K : X.Line)
    {M : X.Mod} (hm : M.FP) (hd : M.DimLT (n+2)) :
    diff e (L * K) M = diff e L M + diff e K M := by
  rw [diff_mul, ((he.diff L).diff K).zero hm hd, add_zero]

public lemma diff_of_torsion [IsAddTorsionFree A]
    {L : X.Line} {r : ℕ} (hr : r ≠ 0) (h : (L ^ r).Isomorphic 1)
    (he : DimInvariant e n) {M : X.Mod} (hm : M.FP)
    {d : ℕ} (hd : M.DimLT (d+1)) :
    diff e L M = 0 := by
  induction j : d - n generalizing n e with
  | zero =>
    exact (he.diff L).zero hm (fun x hx => hd x ((Nat.cast_le.mpr (by omega)).trans hx))
  | succ j ih =>
    have pow (t : ℕ) : diff e (L ^ t) M = t • diff e L M := by
      induction t with
      | zero => simp [diff_one]
      | succ t ih' =>
        rw [pow_succ, diff_mul, ih (he.diff (L ^ t)) (by omega), add_zero, ih', succ_nsmul]
    rw [← nsmul_right_inj hr, ← pow, smul_zero]
    let E := (M.twistIso h).trans M.twistOne
    exact sub_eq_zero.mpr (he.congr_of_bijective E.toHom (hm.twist _) hm
      (fun x _ => (E x).bijective))

end

variable {k : Type} [Field k] (f : X ⟶ Sp k) [IsProper f]

public lemma dimInvariant_euler :
    DimInvariant (fun M : X.Mod => M.euler f) 0 :=
  CoherentAdditive.dimInvariant_zero (fun se hm _ hp => se.euler_add f hm hp)

/-- Twisting by torsion preserves Euler characteristic. -/
public theorem euler_twist_torsion {L : X.Line} {r : ℕ} (hr : r ≠ 0)
    (h : (L ^ r).Isomorphic 1) {M : X.Mod} (hm : M.FP) :
    (M.twist L).euler f = M.euler f := by
  have := f.noetherian_dom
  obtain ⟨d, hd⟩ := f.exists_krullDim_le
  exact sub_eq_zero.mp (diff_of_torsion hr h (dimInvariant_euler f) hm (dimLT_of_krullDim hd M))

end OAI.NumberTheory.Transcendence.ModSh
