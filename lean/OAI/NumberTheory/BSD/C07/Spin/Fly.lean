module

public import OAI.NumberTheory.BSD.C07.Spin.Widths
public import OAI.NumberTheory.BSD.C12.Test.Defs
public import OAI.NumberTheory.BSD.C06.Poly.EulerAPI

/-!
# Fixed probe
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage
open scoped Quaternion
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.Spin
open EP

variable {E : Geo} {C : Stage} {P : Probes E C}

def test (q : UQuat) : Test := ⟨a, b, q, rfl, rfl, ne_ab⟩

abbrev fly (P : Probes E C) (q : UQuat) : LexMod (widthChart E ab) C := P.one (test q)

theorem probe_eq (q : UQuat) (t g : ℚ) : probe t g = (test q).diag (↑(g-t)) t := by
  rw [Test.diag, Rat.cast_smul_eq_qsmul, Rat.cast_smul_eq_qsmul]
  rfl

variable [C.Tensor] {k : C.KLin Kalg}

theorem good_fly (hp : P.Good k) (q) (t) {g : ℚ} (hg : 0 < g) :
    (fly P q).Good (probe t g) := by
  rw [probe_eq q]
  exact hp.good_diag _ (by simpa only [sub_add_cancel] using hg)

theorem euler_fly (hp : P.Good k) (q) (t g : ℚ) :
    (fly P q).volEuler (probe t g) = g := by
  rw [probe_eq q]
  exact ((hp.single (test q)).diag ..).trans (by rw [← Rat.cast_add, sub_add_cancel])

theorem vol_fly [EulerAPI] (hp : P.Good k) (q) (t) {g : ℚ} (hg : 0 < g) :
    ((fly P q).eval (probe t g)).vol = g :=
  ((fly P q).volEuler_eval (good_fly hp q t hg)).symm.trans (euler_fly hp q t g)

end OAI.NumberTheory.BSD.Spin
