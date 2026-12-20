module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Fit
public import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.Frob
public import OAI.NumberTheory.Transcendence.Geo.ModSh.VB
import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.PushBasis
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.TwistRank
import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.FitEuler
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBase
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.BoundPush
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.BoundExists
import OAI.AlgebraicGeometry.FunctionFieldBSD.RelativeFrobenius.Smooth

/-! Frobenius goodness on a reduced panel divisor. -/

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Filter

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Panel

variable {k : Type} [Field k] [PerfectField k] {d : ℕ} (P : Panel k d)
variable [Fact (ringChar k).Prime]
local notation "p" => ringChar k

open ModSh

public theorem eventually_fit_frob {E : (P.D 1).Mod} {r : ℕ} (hE : E.VBOfRank r)
    (hr : 0 < r) :
    ∀ᶠ q : ℕ in atTop, ∀ i : ℕ, i < p ^ q →
      P.Fit 3 (r * p ^ q)
        ((E.twist (P.HD 1 ^ (-(i:ℤ)))).fwd ((P.D 1).iterateFrobenius p
          ((P.ι 1 ≫ P.π).charP p) q)) := by
  have hp := (Fact.out : Nat.Prime p)
  have pt : Tendsto (fun q : ℕ => ((p ^ q : ℕ) : ℤ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt hp.one_lt)
  have pol : (P.HD 1).Polarized := (P.surface.ample.pull_affine (P.ι 1)).polarized (P.πD 1)
  obtain ⟨b, _, hb⟩ := hE.vb.fp.exists_regular pol
  filter_upwards [pt.eventually (eventually_ge_atTop b), pt.eventually
    (eventually_ge_atTop (E.euler (P.πD 1)))] with q hq he
  change b ≤ _ at hq
  change E.euler _ ≤ _ at he
  intro i hi
  have := LocallyOfFiniteType.isLocallyNoetherian (P.πD 1)
  have := (P.πD 1).iterateFrobenius_finite p ((P.πD 1).charP p) q
  have m := hE.twist (P.HD 1 ^ (-(i:ℤ)))
  refine ⟨m.vb.fp.fwd _, ?_, ?_, P.basis_iterateFrobenius_pointD m q⟩
  · have : PerfectRing k p := PerfectField.toPerfectRing p
    change euler _ (P.πD 1) ≤ _
    rw [euler_fwd _ m.vb.fp.qc, ← Scheme.iterateFrobenius_naturality _ _
        (Scheme.natCast_zero_Sp p (CharP.cast_eq_zero k p)),
      Scheme.iterateFrobenius_Sp, euler_restrict_bijective _ _ (iterateFrobeniusEquiv k p q).bijective,
      P.euler_twist zero_lt_one (r := r) hE.vb.fp (fun _ => hE.exists_basis _),
      neg_mul, neg_mul, neg_mul, Nat.cast_mul]
    have hd := P.surface.two_le
    calc
      _ ≤ E.euler _ := add_le_of_nonpos_right (neg_nonpos.mpr (by positivity))
      _ ≤ 1 * (1 * (p ^ q : ℕ) : ℤ) * 1 := by simpa using he
      _ ≤ _ := by gcongr <;> omega
  · apply (hb.twist _).fwd _ m.vb.fp.qc (q := (p ^ q : ℕ)) _ (by omega) (by omega)
    rw [Scheme.iterateFrobenius_lineMap, zpow_natCast]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Panel
