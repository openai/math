module

public import OAI.AlgebraicGeometry.ZilberPink.Period.System
public import OAI.AlgebraicGeometry.ZilberPink.Period.LieAlgebra
public import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.Operations
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.HorizontalFlags

/-!
# Rank constancy

On a preconnected family with all point MT inside a rational
subgroup G, the flag orbit rank for G stays constant: its
Lie algebra is a sub-MHS, and Hodge numbers are locally constant.
As throughout, using the OpenAI Periods release;
in particular, drawing on SchwarzBounds (`Counts`, `Sway`).
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Period

open OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open SchwarzBounds Module Filter _root_.Topology

variable {S : Type*} [TopologicalSpace S] [PreconnectedSpace S]
variable {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]

private theorem exists_pulled {M : MHS n} {f : Matrix n m ℂ}
    (h : M.IsSub f.mulVecLin.range) (hr : IsRationalPoint ℚ f) (hi : Function.Injective f.mulVec) :
    ∃ N, MHS.IsHom N M f := by
  -- As in Groups.Hodge.Encoding
  obtain ⟨X, hx⟩ := (MHS.sys_isSub.mpr h).exists_domain hr hi
  obtain ⟨N, hn⟩ := M.sys_hasMHS.isMHS.of_mono hx hi
  exact ⟨N, hx.toMHS hn M.sys_hasMHS⟩

theorem finrank_sub_const {X : S → MHS n} (hx : ∀ s, HodgeConvergence (𝓝 s) X (X s))
    {U} (hu : ∀ s, (X s).IsSub U) (x y : S) (p : ℤ) :
    finrank ℂ ↥(U ⊓ (X x).F p) = finrank ℂ ↥(U ⊓ (X y).F p) := by
  obtain ⟨k, _, f, h, hi, rfl⟩ := (hu x).exists_mono
  choose Y hY using fun s => exists_pulled (hu s) h.rat hi
  have lc : IsLocallyConstant (fun s => finrank ℂ ((Y s).F p)) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro s
    have a := (hx s).mono hi (hY s) (.of_forall hY)
    exact a.numbersF.mono fun _ b => b p
  have e s : finrank ℂ ((Y s).F p) = finrank ℂ ↥(f.mulVecLin.range ⊓ (X s).F p) := by
    rw [← (hY s).strictF]
    exact (Submodule.equivMapOfInjective _ hi _).finrank_eq
  rw [← e x, ← e y]
  exact lc.apply_eq_of_preconnectedSpace x y

variable {i : FI} {X : AffineSystem i}

theorem AffineSystem.Good.orbitRank_const (hx : X.Good) {b : S → X.H.Mark}
    (hb : Continuous b) {G} (h : ∀ s, (X.V.fiber (b s)).mt ≤ G)
    (hG : DefinedOver ℚ (SetLike.coe G)) (x y : S) :
    orbitRank (tangent G) (X.V.fiber (b x)).F = orbitRank (tangent G) (X.V.fiber (b y)).F := by
  let Y s := (X.V.fiber (b s)).dual.tens (X.V.fiber (b s))
  have hw s : HodgeConvergence (𝓝 s) Y (Y s) := by
    have a := hx.sound.horizontal
    exact ((a.dual.tensor a).hodgeConvergence _).along (hb.tendsto s)
  have e := finrank_sub_const hw (fun s => isSub_tangentVec hG (h s)) x y 0
  unfold Y at e
  have p := orbitRank_end G (X.V.fiber (b x))
  rw [e, ← orbitRank_end G (X.V.fiber (b y))] at p
  exact add_right_cancel p

end OAI.AlgebraicGeometry.ZilberPink.Period
