module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.UniformRankGap.Shore
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.ClassPush
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Tilt
import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.ClassPushBound

/-! # Push along a tilt -/

public section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Panel.Tilt

open Scheme Scheme.TC

variable {k : Type} [Field k] {d : ℕ} {P : Panel k d}
    {r : ℕ} (T : P.Tilt r) {A : P.X.TC}

lemma tcFinite : T.hom.TCFinite :=
  ⟨T.isFinite, T.flat, ⟨_,T.finrank⟩, inferInstance⟩

lemma tcFiniteD {n : ℕ} (hn : 0 < n) : (T.totalD n).TCFinite := by
  have := P.nonempty_D hn
  exact T.tcFinite.pull (T.totalD_cart n)

variable [EtIntegralBC.{0}] [EtIntegralBC.{1}]

lemma rank_tcPush (A : P.X.TC) : (T.hom.tcPush A).rank = r^2 * A.rank :=
  T.tcFinite.rank T.finrank A

lemma tcD_push (A : P.X.TC) {n : ℕ} (hn : 0 < n) :
    P.tcD n (T.hom.tcPush A) = (T.totalD n).tcPush (P.tcD (r*n) A) := by
  have := P.nonempty_D hn
  exact T.tcFinite.bc (T.totalD_cart n) A

lemma calm_push (ha : P.Calm A) : P.Calm (T.hom.tcPush A) := by
  intro n hn
  rw [T.tcD_push A hn]
  exact (ha (Nat.mul_pos T.pos hn)).push (T.tcFiniteD hn)

variable {T}

lemma Over.eulerD_push (o : T.Over) (ha : P.Calm A) {n : ℕ} (hn : 0 < n) :
    P.eulerD n (T.hom.tcPush A) = P.eulerD (r*n) A := by
  rw [eulerD, T.tcD_push A hn,
    (T.tcFiniteD hn).euler _ (ha (Nat.mul_pos T.pos hn)), o.onD, eulerD]

lemma Over.euler_push (o : T.Over) (ha : A.Neutral) :
    (T.hom.tcPush A).euler P.π = A.euler P.π := by
  rw [T.tcFinite.euler _ ha, o]

lemma Over.h_push (o : T.Over) (ha : A.Neutral) (i : ℤ) :
    (T.hom.tcPush A).h P.π i = A.h P.π i := by
  rw [T.tcFinite.h _ ha, o]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Panel.Tilt
