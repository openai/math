module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.BoundaryPeriods
import OAI.NumberTheory.Transcendence.Groups.Affine.Euclidean
import OAI.NumberTheory.Transcendence.PeriodSystems.TateCharacter

/-!
# Purity via the weight decomposition and the escape input

We work on an arbitrary pullback chart.
Applies to any representation giving both Hodge and arithmetic data;
we use for V or V + Tate.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.PeriodGeneration

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems Matrix Set Filter _root_.Topology

open Pink AG PurePeriod Period
open Purity Arith.Local

variable [DomainLaws] [PureDomainLaws] [HodgeRealization]
  {s : System} {J : PointedDomain} {S B : Flank s}
  {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {sng : JacobiPresentation s J S B} {k : GeometricPeriods B}
  {r : Scene E sng k} {c : IntegralCoordinates sng.toScore} {t : Tune r c}
  (a : BoundaryPeriods r c t)

variable {H : Hall} {n : FI}

/-- Representation certifying the panel (on a pullback chart). -/
structure TateExtension (f : Pass H r.X.H) (V : Panel 2 H n) where
  R : J.P.Rep n
  faith : Function.Injective R
  acts (x u) : (V.fiber x).action u = R.rep (J.h (a.f (f.lift x)) u⁻¹)
  tr (x y w) : dyad (V.tr x y w) = R.rep (a.g _ _ (f.sendLift x y w))

section
omit [DomainLaws] [PureDomainLaws] [HodgeRealization]
variable {G L : QGrp} (p : G.Hom L)

-- As Domains.QPower.gm_root (avoid dependencies).
private lemma root {m : ℕ} (z : ℂˣ) (h : 0 < m) : ∃ y, y^m = z :=
  let ⟨_,e⟩ := IsAlgClosed.exists_pow_nat_eq z.val h
  ⟨((isUnit_pow_iff h.ne').mp (e.symm ▸ z.isUnit)).unit,Units.ext e⟩

private lemma project {u : ℂˣ →* G} (t : Test u) (fin : Finite p.hom.ker) :
    Test (p.hom.comp u) where
  regular := p.regular.comp t.regular
  gal σ z := by rw [MonoidHom.comp_apply, t.gal, p.gal]; rfl
  ne e := t.ne (MonoidHom.ext fun z => by
    obtain ⟨y,rfl⟩ := root z (show 0 < Nat.card p.hom.ker from Nat.card_pos)
    let x : p.hom.ker := ⟨u y,DFunLike.congr_fun e y⟩
    rw [map_pow]
    exact congrArg Subtype.val (pow_card_eq_one' (x := x)))

private lemma ext_proj {u : ℂˣ →* G} {d : G} (h : Extends u d) :
    Extends (p.hom.comp u) (p d) := by
  obtain ⟨v,r,e⟩ := h
  refine ⟨_,p.regular.comp r,fun z => ?_⟩
  rw [Function.comp_apply,e,map_mul,map_mul,map_inv]
  rfl

end

namespace TateExtension
variable {a} {f : Pass H r.X.H} {V : Panel 2 H n} (D : TateExtension a f V)

abbrev rep := D.R.comp sng.j
abbrev weight := D.R.rep.comp sng.w

private lemma split (g : J.P) (z : ℂˣ) (h : sng.n ≠ 1 → sng.m g = z^2) :
    ∃ d, Graded D.rep D.weight (D.R.rep g) z d ∧ sng.p (sng.j d) = sng.p g := by
  obtain ⟨d,eq,v,rv,v0,vt⟩ := sng.split g z h
  refine ⟨d,?_,eq⟩
  have l : Tendsto (fun t : ℂˣ => v t) tendZero (𝓝 (sng.w z * sng.j d)) :=
    v0 ▸ (rv.continuous_euclidean.tendsto 0).comp tendsto_comap
  have lim := (D.R.regular_rep.continuous_euclidean.tendsto _).comp l
  rw [map_mul] at lim
  exact lim.congr fun t => by rw [Function.comp_apply, vt,map_mul,map_mul,map_inv]; rfl

lemma clearAt (x : H.Mark) (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F]
    (m : ∀ a, H.loc x a ∈ F) : ClearAt D.rep D.weight V.toArithmeticSystem x F m := by
  have m' (a) : r.X.H.loc (f.lift x) a ∈ F := by rw [f.loc_lift]; exact m (f.ψ a)
  let g := fun σ h => a.g _ _ (loop m' σ h)
  have pair (σ h) (z : ℂˣ) (hz : z^2 = cyc σ) :
      ∃ d, Graded D.rep D.weight (dyad (V.tr x x (loop m σ h))) z d ∧
        sng.p (sng.j d) = sng.p (g σ h) := by
    rw [D.tr, show f.sendLift x x (loop m σ h) = loop m' σ h from f.send_via ..]
    refine D.split _ _ (fun ne => Units.ext ?_)
    let := OAI.NumberTheory.Transcendence.PeriodSystems.TateCharacter.Theory.holds
    erw [hz,a.scale _ _ _ ne,loop,Hall.chi_via]
    rfl
  constructor
  · intro σ h z hz
    obtain ⟨d,gd,-⟩ := pair σ h z hz
    exact ⟨d,gd⟩
  · intro u hu
    obtain ⟨σ,h,bad⟩ := a.escapes _ _ inferInstance m' _
      (project (sng.p.comp sng.j) hu sng.finite)
    obtain ⟨z,hz⟩ := root (cyc σ) (by decide : 0 < 2)
    obtain ⟨d,gd,eq⟩ := pair σ h z hz
    refine ⟨σ,h,z,d,hz,gd,fun h => bad ?_⟩
    exact eq ▸ ext_proj (sng.p.comp sng.j) h

lemma clear : Clear D.rep D.weight V where
  red := sng.red
  regular := D.R.regular_rep.comp sng.w_reg
  gal σ z := by
    rw [weight, MonoidHom.comp_apply, sng.w_gal]
    exact congrArg Subtype.val (D.R.gal σ _)
  wt x := by
    simp_rw [D.acts, ← sng.sound_action]
    exact sng.sound_weight ..
  clearAt x F _ := D.clearAt x F

end TateExtension

def basic (f : Pass H r.X.H) : TateExtension a f (a.V.pull f) where
  R := c.T
  faith _ _ e := c.faithful (congrArg Subtype.val e)
  acts x u := by
    rw [Panel.pull_toRail,HodgeSystem.pull_fiber,a.fiber]
    exact sng.sound_action ..
  tr _ _ _ := a.tr ..

end OAI.AlgebraicGeometry.ZilberPink.Jacobi.PeriodGeneration
