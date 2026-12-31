module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.Calendar
public import OAI.NumberTheory.Langlands.FundamentalCurve.ProductJet
public import OAI.NumberTheory.Langlands.WireSys.Image

/-!
# Diagonal lengths — intrinsic part

An axis `y` active. Another axis `i`. Addresses `z` in the full
time group. We specify

* `T.diagRead y i z s` readings (at duration s)
* `T.residue y i z` diagonal residue
* `A.arc y i` tape predicates (also grades)

and some of their properties. Addresses always at full level;
passage to smaller levels understood by covariance.

There is also an extrinsic part — realizing actual evaluations as
giving these readings; and a germ law for generator trials.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open TimeGroup
open scoped Ac

namespace Tower

variable {B : Base} [B.R.NeutralTensor] (T : Tower B)
variable {J : Type} [Finite J]

structure Clock (T : Tower B) (J : Type) [Finite J] where
  read : T.Z → ℝ → WinRead (T.prod J)
  res : T.Z → ∀ {X}, (T.prod J).pred X → (T.prod J).pred X

def clock (y i : J) : T.Clock J :=
  have : Nonempty (T.Clock J) :=
    ⟨⟨fun _ _ => ⟨_, (T.prod J).ten, id, fun _ => ⊤⟩, fun _ => id⟩⟩
  Classical.epsilon fun c =>
    WinRead.Calendar c.read (T.const y) c.res ∧
    ∀ (A : T.Atlas) [A.Valid] {w : NNReal} {f : Profile T.K}, f.mass ≤ w →
      (A.arc y i).Shows (kappa T.K) w f c.read

/-- One reading giving the intrinsic diagonal lengths; only trial values
are meaningful. Use at distinct axes. -/
def diagRead (y i : J) : T.Z → ℝ → WinRead (T.prod J) := (T.clock y i).read

/-- Horizontal residue for axis y at diagonal address z on axis i.
Use at distinct axes. -/
def residue (y i : J) (z : T.Z) {X} : (T.prod J).pred X → (T.prod J).pred X :=
  (T.clock y i).res z

/-- Properties of diagonal lengths and residue. -/
structure DiagLaws (y i : J) : Prop extends
    WinRead.Calendar (T.diagRead y i) (T.const y) (fun z => T.residue y i z) where
  val_act (v : J → T.Z) (z s) {X} {V : B.R.N → Type} {I : Type}
      (t : PPTrial V I X) (x : ∀ {Y}, V Y → (T.prod J).pred Y) (a : I → ℝ) :
    (T.diagRead y i ((v y)⁻¹ * z * v i) (scale (v y) * s)).val t
      (fun k => T.act v (x k)) (fun k => scale (v y) * a k) =
    scale (v y) * (T.diagRead y i z s).val t x a
  val_reindex {J' : Type} [Finite J'] (g : J ↪ J')
      (z s) {X} {V : B.R.N → Type} {I : Type}
      (t : PPTrial V I X) (x : ∀ {Y}, V Y → (T.prod J).pred Y) (a : I → ℝ) :
    (T.diagRead (g y) (g i) z s).val t (fun k => T.reindex g (x k)) a =
    (T.diagRead y i z s).val t x a
  residue_act (v : J → T.Z) (z) {X} (x : (T.prod J).pred X) :
    T.residue y i ((v y)⁻¹ * z * v i) (T.act v x) =
    T.act v (T.residue y i z x)
  residue_reindex {J' : Type} [Finite J'] (g : J ↪ J') (z) {X} (x : (T.prod J).pred X) :
    T.residue (g y) (g i) z (T.reindex g x) = T.reindex g (T.residue y i z x)
  residue_axis (z) {X} (x : T.unary.pred X) :
    T.residue y i z (T.axis y x) = T.axis i (T.D.action.act z x)
  lights (z s) : (T.diagRead y i z s).Lights (T.axis y).range

namespace Atlas

variable {T} (A : T.Atlas) [A.Valid]

structure DiagArcLaws (y i : J) : Prop extends A.JetArc y i (A.arc y i) where
  shows {w : NNReal} {f : Profile T.K} (hf : f.mass ≤ w) :
    (A.arc y i).Shows (kappa T.K) w f (T.diagRead y i)
  const {w : NNReal} {f : Profile T.K} (hf : f.mass ≤ w)
      {X} (x : (T.prod J).pred X) :
    (T.const y).mem ((A.arc y i).wCut w f x)
  residue_jet {w : NNReal} {f : Profile T.K} (hf : f.mass ≤ w)
      {X} (x : (T.prod J).pred X) (z) :
    T.residue y i z (A.jet y w f x) =
    (A.arc y i).wCut w (f.right z) x
  residue_gCut {w : NNReal} {a b : Profile T.K} (hab : a ≤ b) (hb : b.mass ≤ w)
      {X} (x : (T.prod J).pred X) (z) :
    T.residue y i z ((A.vertical y).gCut w a b x) =
    (A.arc y i).gCut w (a.right z) (b.right z) x
  residue_capsule {w : NNReal} {a b : Profile T.K} (hab : a ≤ b) (hb : b.mass ≤ w)
      {X} (x : (T.prod J).pred X) (z) :
    T.residue y i z ((A.vertical y).capsule w a b x) =
    (A.arc y i).capsule w (a.right z) (b.right z) (T.residue y i z x)
  axis {w : NNReal} {f : Profile T.K} (hf : f.mass ≤ w)
      {X} (x : T.unary.pred X) :
    (A.arc y i).wCut w f (T.axis y x) =
    A.jet i w f (T.axis i x)
  reindex {J' : Type} [Finite J'] (g : J ↪ J') {w : NNReal} {f : Profile T.K} (hf : f.mass ≤ w)
      {X} (x : (T.prod J).pred X) :
    (A.arc (g y) (g i)).wCut w f (T.reindex g x) =
    T.reindex g ((A.arc y i).wCut w f x)
  act {v : J → T.Z} (hv : v y = 1) {w : NNReal} {f : Profile T.K} (hf : f.mass ≤ w)
      {X} (x : (T.prod J).pred X) :
    T.act v ((A.arc y i).wCut w f x) =
    (A.arc y i).wCut w (f.right (v i)) (T.act v x)

end Atlas
end Tower

class HaveDiagLength : Prop extends HaveVertical where
  diagLaws {B : Base} [B.Valid] [B.R.NeutralTensor] (T : Tower B) [T.Valid]
    [SecondCountableTopology T.K] {J : Type} [Finite J] {y i : J} (hi : i ≠ y) :
    T.DiagLaws y i
  diagArcLaws {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K] {J : Type} [Finite J] (A : T.Atlas) [A.Valid]
    {y i : J} (hi : i ≠ y) :
    A.DiagArcLaws y i

namespace Tower
export HaveDiagLength (diagLaws)
namespace Atlas
export HaveDiagLength (diagArcLaws)
end Atlas
end Tower

end OAI.NumberTheory.Langlands.FundamentalCurve
