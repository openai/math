module

public import OAI.NumberTheory.BSD.C08.Replace.RealizedRed
public import OAI.NumberTheory.BSD.C08.Replace.Run
public import OAI.NumberTheory.BSD.C08.Ext.Lift
import OAI.NumberTheory.BSD.C08.Replace.Call
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic
import OAI.NumberTheory.BSD.Cat.Ultra.CutTens
import OAI.NumberTheory.BSD.C03.Slope.Law
import OAI.NumberTheory.BSD.Prob.Law.Limits
import OAI.NumberTheory.BSD.C03.Transport.UI

/-!
# Realization via lifted intervals

Given a pose with shadow and a lift, the lifted interval is nearly
the shadow interval tensored on the left by the bag. This yields existence
of realization between any links on both sides.

We also transport across the realization: cuts lifted and shadowed
pass to the limit of lifts via generic tensor and realization.
Does not require interval UI or a bound on ambient ranks.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage
namespace OAI.NumberTheory.BSD

variable {A A' : AC} [A.Tensor] [A'.Tensor]
variable {pr : Set Nat.Primes} {V : PlaceEnv A pr} {V' : PlaceEnv A' pr} {G : PhaseGroup}
variable {I : Type} {u : Ultrafilter I}
variable {R : Rot V G} {R' : Rot V' G} {S : AC.Strong A A'}
variable {T : AC.Transport u (fun _ => A) A'}
variable (K : ReSetting R R' S T)

open AC Filter Topology

variable {x : MObj R} {B : Box} {k : SlotKey G} {w : ℝ} {c : I → ℝ} {t : ℝ}
variable {C D X X' Y : I → A.Bundle}
variable {ℓ : ∀ i, x.bag B k (w + c i) ⊗ᵦ C i ≅ᵦ D i}
variable {P : ∀ i, (C i).Pose (X i)}
variable {P' : ∀ i, (C i).Pose (X' i)} {Q : ∀ i, (D i).Pose (Y i)}

namespace MObj

variable (x B k w c ℓ P')

open Bundle.Pose in
private theorem pre_lhs (i : I) (s : (X' i).Cut) :
    (x.lhs B k w P' i).pre (⊤ ⊗ₛ s) = ⊤ ⊗ₛ (P' i).pre s := by
  rw [lhs, pre_tens, tens_lo, full_pre, full_lo, Obj.Cut.bot_cross]
  exact sup_eq_right.mpr (Obj.Cut.tens_mono le_rfl ((P' i).le_pre s))

variable [A.Ambient] [R.Rich] [InduceAPI] [CoreAPI]

private theorem lift_lhs (u : Ultrafilter I) (hk : x.masks.BagGood B k)
    (i : I) (hc : 0 ≤ c i) (s : (X' i).Cut) (hs : (C i).Clear ((P' i).pre s)) :
    x.LiftBase B k (w+c i) (ℓ i) ((P' i).pre s)
      ((x.flight B k w c ℓ u i).fiber.map ((x.lhs B k w P' i).pre (⊤ ⊗ₛ s))) := by
  have code := R.code_clear hs
  refine ⟨hk, code, ?_⟩
  have b := (x.good.induce x.full).bag hk
  rw [pre_lhs, ← b.clear hs, flight, BDiag.leap_eq _ _ _ hc,
    Bundle.Hom.comp_fiber, Obj.Hom.comp_map]
  exact congrArg _ (b.rad code (V.escaping u i) (le_add_of_nonneg_right hc)).symm

end MObj

variable {U : ∀ i, (X i).Cut} {U' : ∀ i, (X' i).Cut} {Z : ∀ i, (Y i).Cut}
variable [A.Ambient] [R.Rich] [InduceAPI]

section
variable [CoreAPI]
variable (hc : ∀ᶠ i in (u : Filter I), 0 ≤ c i)
include hc

private theorem AC.Bundle.Pose.ShadowCut.close_lift
    (s : ShadowCut u P P' U U')
    (h : ∀ i, x.LiftCut B k (w+c i) (ℓ i) (P i) (Q i) (U i) (Z i)) :
    Obj.Pose.Close u (fun i => (x.lhs B k w P' i).fiber)
      (fun i => (Q i).fiber) (fun i => (x.flight B k w c ℓ u i).fiber)
      (fun i => ⊤ ⊗ₛ U' i) Z := by
  have t := s.dist.mul_const (x.x.rho * (k.profile B).mass)
  rw [zero_mul] at t
  refine t.congr' ?_
  filter_upwards [hc] with i hi
  have d := (h i).liftBase
  rw [← d.law.bag_rank (w+c i)]
  exact ((x.lift_lhs B k w c ℓ P' u d.bagGood i hi _ (s.clear i)).dist d).symm

theorem ReSetting.Realized.relCut {K : ReSetting R R' S T} {j y}
    {l : T.G.Link (fun i => (X' i).fiber) j}
    {m : T.G.Link (fun i => (Y i).fiber) y} {e}
    (r : K.Realized x B k w c ℓ P' Q l m e)
    (s : Bundle.Pose.ShadowCut u P P' U U')
    (h : ∀ i, x.LiftCut B k (w+c i) (ℓ i) (P i) (Q i) (U i) (Z i))
    {J} (rel : l.relCut U' J) :
    m.relCut Z (e.hom.map (⊤ ⊗ₛ J)) :=
  r.covers.close T.limit (s.close_lift hc h) ((K.fiber _).rel_top.tens rel)

namespace AC.Bundle.Pose.Shadow
variable [BagAPI] (s : Shadow u P P')
variable (q : ∀ i, x.LiftPos B k (w+c i) (ℓ i) (P i) (Q i))
include s q

theorem juxtaposed : x.Juxtaposed B k w c ℓ P' Q u := by
  obtain ⟨i⟩ := Filter.nonempty_of_neBot (u : Filter I)
  have hk := x.base.bagLaw (q i).bagGood
  refine ⟨hk,hc, ?_, ?_, ?_⟩
  · exact hc.mono fun j => x.flight_bijective B k w c ℓ hk u j
  · have t := s.bot.close_lift hc (fun i => (q i).bot)
    simp only [Obj.Cut.tens_bot] at t
    exact t
  · have t := s.top.close_lift hc (fun i => (q i).top)
    simp only [Obj.Cut.top_tens_top] at t
    exact t

theorem realized {j y}
    (l : T.G.Link (fun i => (X' i).fiber) j)
    (m : T.G.Link (fun i => (Y i).fiber) y) :
    ∃ e, K.Realized x B k w c ℓ P' Q l m e :=
  (s.juxtaposed hc q).realized K l m

end AC.Bundle.Pose.Shadow
end

/-! ## Numerical invariants -/

namespace Rot.Run

variable (r : R.Run u c t P P')
variable (q : ∀ i, x.LiftPos B k (w+c i) (ℓ i) (P i) (Q i))
include r q

theorem lift_rank :
    Tendsto (fun i => (Y i).rank) u (𝓝 (x.bag B k w).rank) := by
  have h := r.tendsto_rank.mul_const (x.bag B k w).rank
  rw [one_mul] at h
  refine h.congr (fun i => ?_)
  rw [(q i).rank, (q i).lo.law.bag_rank, (q i).lo.law.bag_rank]

theorem lift_mass :
    Tendsto (fun i => (Y i).mass) u
      (𝓝 ((x.bag B k w).mass + t * (x.x.rho * (k.profile B).comass))) := by
  obtain ⟨i⟩ := Filter.nonempty_of_neBot (u : Filter I)
  exact (r.tendsto_lift _ _ (q i).lo.law.bag_mass w).congr fun j => (q j).mass.symm


variable {y : A'.Bundle}

theorem link_rank (l : T.Link Y y) : y.rank = (x.bag B k w).rank :=
  tendsto_nhds_unique l.tendsto_rank (r.lift_rank q)

theorem link_mass (l : T.Link Y y) :
    y.mass = (x.bag B k w).mass + t * (x.x.rho * (k.profile B).comass) :=
  tendsto_nhds_unique l.tendsto_mass (r.lift_mass q)

omit q [A.Ambient] [R.Rich] [InduceAPI]
variable {j : A'.Bundle}

private theorem shadow_law :
    Tendsto (fun i => (X' i).law) u (𝓝 ((1 : Law).amp 1)) :=
  ((Law.continuous_amp.tendsto _).comp (tendsto_const_nhds.prodMk_nhds
    r.tendsto_shadow_rank)).congr fun i =>
    (Bundle.neutral_iff_law.mp (r.shadow.clear i).neutral).symm

theorem shadow_ui : UI u X' :=
  .of_tendsto r.shadow_law

theorem shadow_rank (l : T.Link X' j) : j.rank = 1 :=
  tendsto_nhds_unique l.tendsto_rank r.tendsto_shadow_rank

theorem shadow_neutral (l : T.Link X' j) : j.Neutral := by
  rw [Bundle.neutral_iff_law, r.shadow_rank l]
  exact tendsto_nhds_unique l.tendsto_law r.shadow_law

end Rot.Run
end OAI.NumberTheory.BSD
