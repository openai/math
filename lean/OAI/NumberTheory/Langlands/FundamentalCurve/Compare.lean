module

public import OAI.NumberTheory.Langlands.FundamentalCurve.PatternLaws
public import OAI.NumberTheory.Langlands.FundamentalCurve.Marks.Classification

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Sites Sites.Display Context TopologicalSpace

variable {k l : Type} [CommRing k] [CommRing l] {G H : Ground}
variable {D : Display k} {E : Display l}

/-- The unary closed loci classification in terms of opens: the complements of the
patches indexed by compact sets are pointwise unions, closed subsets therein are
exactly those given by compact subsets of the indexing set, and every nonempty
invariant closed contains one of these point loci. -/
structure Marks.Spectrum (M : Marks G.Pt D) [ContinuousConstSMul G.Z G.Pt]
    (T : G.Z → DisplayMap D D) : Prop where
  turn (a z) : (M.ord a).restrict (T z) = M.ord (a.turn z)
  patches {s t} : M.patch t ≤ M.patch s ↔ s ≤ t
  patch_bot : M.patch ⊥ = ⊤
  union (s) (X : D.Test) (q : X.base.space) :
    q ∈ (M.patch s).on X ↔ ∀ x ∈ s, q ∈ (M.patch {x}).on X
  upper {s U} : M.patch s ≤ U → ∃ t, M.patch t = U
  invariant {U : D.Patch} : U ≠ ⊤ → (∀ z, U.restrict (T z) = U) →
    ∃ x : G.Pt, U ≤ M.patch {x}

/-- The unary input to the recovery argument. -/
structure Marks.Unary (M : Marks G.Pt D) [ContinuousConstSMul G.Z G.Pt]
    (T : G.Z → DisplayMap D D) : Prop extends M.Classifies where
  spectrum : M.Spectrum T

/-- An intrinsic predicate on ideals. -/
def EqnPositive (I m : D.Eqn) : Prop :=
  IsInvertible (m.frac m.patch) (I.frac m.patch)


/-- What is needed from comparison of ringed topoi for unary recovery.
Arbitrary fields on the two sides. -/
structure TraceIso (D : Display k) (E : Display l) where
  patch : D.Patch ≃o E.Patch
  eqn : D.Eqn ≃o E.Eqn
  patch_eqn (I) : patch I.patch = (eqn I).patch
  mul (I J) : eqn (I * J) = eqn I * eqn J
  positive (I m) : EqnPositive (eqn I) (eqn m) ↔ EqnPositive I m

/-- Witness of comparison of the unary data, including the motion group
as an abstract group and its action. -/
structure UnaryWitness (T : G.Z → DisplayMap D D) (S : H.Z → DisplayMap E E)
    extends TraceIso D E where
  motion : G.Z ≃* H.Z
  turn_patch (z U) : patch (U.restrict (T z)) = (patch U).restrict (S (motion z))
  turn_eqn (z I) : eqn (I.restrict (T z)) = (eqn I).restrict (S (motion z))

namespace Sites.Frame

abbrev oneStage (F : Frame k G.Z) (sep : Bool) := F.stage sep (free G.Z 1)

abbrev twoStage (F : Frame k G.Z) (sep : Bool) := F.stage sep (free G.Z 2)

abbrev turnOne (F : Frame k G.Z) (sep : Bool) (z : G.Z) :=
  F.sub sep (Context.shift (free G.Z 1) z)

abbrev restrictDiag (F : Frame k G.Z) (sep : Bool) (x y : G.Z) :=
  F.sub sep (pairDiag x y)

end Sites.Frame


/-- Input comparison for calibration: on the curve (or Y), and on its square
compatibly with translated diagonal restrictions. -/
structure CalibrationWitness (F : Frame k G.Z) (F' : Frame l H.Z) (sep sep' : Bool)
    extends UnaryWitness (F.turnOne sep) (F'.turnOne sep') where
  eqn₂ : (F.twoStage sep).Eqn ≃o (F'.twoStage sep').Eqn
  diag (x y I) :
    eqn (I.restrict (F.restrictDiag sep x y)) =
      (eqn₂ I).restrict (F'.restrictDiag sep' (motion x) (motion y))

/-- Predicate describing how patterns match under a comparison. -/
structure MatchOrder {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X → Y) (c : X → ℝ) (a : Pattern X) (b : Pattern Y) : Prop where
  carrier (x) : e x ∈ b.carrier ↔ x ∈ a.carrier
  height (x) : b (e x) = c x * a x

variable [G.Places] [H.Places]

open TimeGroup

variable {T : G.Z → DisplayMap D D} {S : H.Z → DisplayMap E E}

/-- Output comparison for unary recovery. Time and point topology, labels,
and orders up to one scale on each orbit. -/
structure Readback (w : UnaryWitness T S) (M : Marks G.Pt D) (N : Marks H.Pt E) where
  continuous : Continuous w.motion
  continuous_symm : Continuous w.motion.symm
  scale_eq (z) : scale (w.motion z) = scale z
  pt : G.Pt ≃ₜ H.Pt
  place (x) : H.place (pt x) = G.place x
  equivariant (z x) : pt (z • x) = w.motion z • pt x
  patch (x) : w.patch (M.patch {x}) = N.patch {pt x}

  factor : Option Nat.Primes → ℝ
  pos (v) : 0 < factor v
  unary (a) : ∃ b, MatchOrder pt (factor ∘ G.place) a b ∧ w.eqn (M.ord a) = N.ord b

variable {F : Frame k G.Z} {F' : Frame l H.Z} {sep sep' : Bool}

/-- Output comparison for calibration. All unary and graph orders up to one
common scale, and equality of contact measures as stated. -/
structure Calibrated (w : CalibrationWitness F F' sep sep')
    (M : Marks G.Pt (F.oneStage sep)) (M' : Marks H.Pt (F'.oneStage sep'))
    (N : Marks G.Z (F.twoStage sep)) (N' : Marks H.Z (F'.twoStage sep'))
    extends Readback w.toUnaryWitness M M' where
  common : ℝ
  factor_eq (v) : factor v = common
  binary (a) : ∃ b, MatchOrder w.motion (fun _ => common) a b ∧ w.eqn₂ (N.ord a) = N'.ord b
  contact (x) : (G.contact x).map w.motion = H.contact (pt x)

section
omit [G.Places] [H.Places]

def TraceIso.symm (w : TraceIso D E) : TraceIso E D where
  patch := w.patch.symm
  eqn := w.eqn.symm
  patch_eqn I := by
    apply w.patch.injective
    rw [w.patch.apply_symm_apply, w.patch_eqn, w.eqn.apply_symm_apply]
  mul I J := by
    apply w.eqn.injective
    simp [w.mul]
  positive I m := by rw [← w.positive]; simp


def UnaryWitness.symm (w : UnaryWitness T S) : UnaryWitness S T where
  toTraceIso := w.toTraceIso.symm
  motion := w.motion.symm
  turn_patch z U := by
    apply w.patch.injective
    change w.patch (w.patch.symm _) = w.patch ((w.patch.symm _).restrict _)
    rw [w.turn_patch, w.patch.apply_symm_apply, w.patch.apply_symm_apply, w.motion.apply_symm_apply]
  turn_eqn z I := by
    apply w.eqn.injective
    change w.eqn (w.eqn.symm _) = w.eqn ((w.eqn.symm _).restrict _)
    rw [w.turn_eqn, w.eqn.apply_symm_apply, w.eqn.apply_symm_apply, w.motion.apply_symm_apply]

def CalibrationWitness.symm (w : CalibrationWitness F F' sep sep') :
    CalibrationWitness F' F sep' sep where
  toUnaryWitness := w.toUnaryWitness.symm
  eqn₂ := w.eqn₂.symm
  diag x y I := by
    apply w.eqn.injective
    change w.eqn (w.eqn.symm _) =
      w.eqn ((w.eqn₂.symm _).restrict (F.restrictDiag sep (w.motion.symm x) (w.motion.symm y)))
    rw [w.diag, w.eqn.apply_symm_apply, w.eqn₂.apply_symm_apply,
        w.motion.apply_symm_apply, w.motion.apply_symm_apply]

theorem MatchOrder.unique {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {e : X → Y} {c a b d} (h : MatchOrder e c a b) (g : MatchOrder e c a d)
    (he : Function.Surjective e) : b = d :=
  Pattern.ext'
    (Set.ext (he.forall.mpr (fun x => (h.carrier x).trans (g.carrier x).symm)))
    (he.forall.mpr (fun x => (h.height x).trans (g.height x).symm))

end


theorem Readback.ord {w : UnaryWitness T S} {M N} (r : Readback w M N)
    {a b} (h : MatchOrder r.pt (r.factor ∘ G.place) a b) :
    w.eqn (M.ord a) = N.ord b := by
  obtain ⟨_,g,i⟩ := r.unary a
  exact i.trans (congrArg _ (g.unique h r.pt.surjective))

theorem Calibrated.common_pos {w : CalibrationWitness F F' sep sep'} {M M' N N'}
    (r : Calibrated w M M' N N') : 0 < r.common := by
  rw [← r.factor_eq none]
  exact r.pos _

theorem Calibrated.ord₂ {w : CalibrationWitness F F' sep sep'} {M M' N N'}
    (r : Calibrated w M M' N N') {a b} (h : MatchOrder w.motion (fun _ => r.common) a b) :
    w.eqn₂ (N.ord a) = N'.ord b := by
  obtain ⟨_,g,i⟩ := r.binary a
  exact i.trans (congrArg _ (g.unique h w.motion.surjective))

/-- Unary recovery theorem package. -/
class HaveReadback : Prop where
  readback {k l : Type} [CommRing k] [CommRing l] {G H : Ground}
    [G.Places] [H.Places] [G.OrbitRules] [H.OrbitRules]
    [ContinuousConstSMul G.Z G.Pt] [ContinuousConstSMul H.Z H.Pt]
    {D : Display k} {E : Display l} {T S} {M : Marks G.Pt D} {N : Marks H.Pt E}
    (m : M.Unary T) (n : N.Unary S) (w : UnaryWitness T S) :
    Nonempty (Readback w M N)

end OAI.NumberTheory.Langlands.FundamentalCurve
