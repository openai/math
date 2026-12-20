module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.PushSpec
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Pi

/-!
# Template lists at the Hermitian endpoint

All modules considered in this file live on a fixed path jet of length j,
restricted to the curve of thickness m. Geometrically, the curve, along
with its finite set of marks, is stationary in the argument.

An input module E of rank e (possibly enormous) can be compared at the
marks to a freely chosen small "proxy" of rank a, after amplifying to
equal rank. For usefulness there is a second comparison, from many
copies of the proxy (up to filtration) to a member of a predetermined
template list. We define this comparison property here.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint

variable {k : Type} [Field k] {d : ℕ} {P : Panel k d}
variable (R : P.Path) {j m : ℕ} (hj : 0 < j) (hm : 0 < m)

/-- A manageable test bundle. -/
structure Tame (c : ℤ) (r : ℕ) (M : ((R.jetF j).D m).Mod) : Prop where
  vb : M.VBOfRank r
  good : P.Good hm c r (M.pb (R.closedD hj m))


def Hits (M N : ((R.jetF j).D m).Mod) : Prop :=
  ∃ f : M.Hom N, ∀ b, Function.Bijective (f (R.pointD hj hm b))

/-- A family of test bundles with two scale parameters a,b:
a is the rank of each proxy and b the length of a filtration. -/
structure Templates (c : ℤ) (limit : ℕ) where
  a : ℕ
  b : ℕ
  pos_a : 0 < a
  pos_b : 0 < b
  size : ℕ
  size_le : size ≤ limit
  rank_le : b * a ≤ limit
  model : Fin size → ((R.jetF j).D m).Mod
  tame (i) : Tame R hj hm c (b * a) (model i)

namespace Templates

variable {R hj hm} {c : ℤ} {limit : ℕ}

/-- The two comparison arrows. -/
def Covers (T : Templates R hj hm c limit) (e : ℕ)
    (E : ((R.jetF j).D m).Mod) : Prop :=
  ∃ proxy B i, Tame R hj hm c T.a proxy ∧
    Hits R hj hm (ModSh.pi fun _ : Fin e ↦ proxy) (ModSh.pi fun _ : Fin T.a ↦ E) ∧
    ModSh.IterExt proxy T.b B ∧ Hits R hj hm B (T.model i)

end Templates

end OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint
