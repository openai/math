module

public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.EtaleBasis
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PathAction
import OAI.AlgebraicGeometry.ZilberPink.Tangent.BaseChange

/-!
# Permutation of sheets under transport

Every route downstairs has a unique lift from each sheet at its source.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Coefficients

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Matrix

namespace EtaleBasis

variable {H J : Hall} {I : Type}
  [Algebra H.A J.A] [Algebra.Etale H.A J.A] [Module.Finite H.A J.A] [Module.Free H.A J.A]
  [DecidableEq I] [Fintype I] (g : EtaleBasis H J I)
local notation "ℛ[" s ", " t "]" => H.Route (H.loc s) (H.loc t)
local notation "𝒯[" s ", " i "; " t ", " j "]" => J.Route (J.loc (g.sheetLift i s)) (J.loc (g.sheetLift j t))

def perm (s t) (r : ℛ[s,t]) : Equiv.Perm I :=
  (g.sol s).trans (r.sol.trans (g.sol t).symm)

def send (s i t j) : 𝒯[s,i; t,j] → ℛ[s,t] :=
  g.f.send (g.sheetLift_over i s) (g.sheetLift_over j t)

variable {s t : H.Mark} {i j : I}

open _root_.AlgebraicGeometry in
lemma injective_send : Function.Injective (g.send s i t j) := by
  have : IsNoetherianRing H.A := Algebra.FiniteType.isNoetherianRing H.E H.A
  have : IsNoetherianRing J.A := Algebra.FiniteType.isNoetherianRing J.E J.A
  have : Etale g.f.spec := HasRingHomProperty.Spec_iff.mpr g.et
  have : IsFinite g.f.spec := (IsFinite.SpecMap_iff _).mpr g.fin
  exact Tangent.Boarding.injectivePilot g.f.spec
    (g.f.seatOfEq (g.sheetLift_over i s)) (g.f.seatOfEq (g.sheetLift_over j t))

private lemma self_ext {x : J.Pt} (b : Sol x.toRingHom J.A) :
    b.toRingHom.comp (.id J.A) = x.toRingHom :=
  RingHom.ext b.commutes

omit [Algebra.Etale H.A J.A] [Module.Finite H.A J.A] [Module.Free H.A J.A] in
private lemma sol_ext {x : H.Pt} {u v : Sol x.toRingHom J.A} (e : u.toRingHom = v.toRingHom) :
    u = v := by
  have h := DFunLike.congr_fun e
  exact Sol.ext h

lemma perm_send (q : 𝒯[s,i; t,j]) : g.perm s t (g.send s i t j q) i = j := by
  change (g.sol t).symm ((g.send s i t j q).sol (g.sol s i)) = j
  apply (g.sol t).symm_apply_eq.mpr
  let b : Sol (J.loc (g.sheetLift i s)).toRingHom J.A := ⟨_, fun _ => rfl⟩
  have h := g.f.sol_send (g.sheetLift_over i s) (g.sheetLift_over j t)
    (RingHom.id J.A) rfl q (g.sol s i) b rfl
  exact sol_ext (h.trans (self_ext (q.sol b)))

lemma via (r : ℛ[s,t]) (i : I) : ∃ j q, g.send s i t j q = r := by
  have : IsNoetherianRing H.A := Algebra.FiniteType.isNoetherianRing H.E H.A
  have e : (g.sol s i).toRingHom.comp (algebraMap H.A J.A) = (H.loc s).toRingHom :=
    RingHom.ext (g.sol s i).commutes
  have : ∃ b : Sol (H.loc t).toRingHom J.A, ∃ q, Tangent.send _ e
      (show b.toRingHom.comp (algebraMap H.A J.A) = (H.loc t).toRingHom from
        RingHom.ext b.commutes) q = r := by
    obtain ⟨b,h,q,p⟩ := Tangent.lift_send (y := (H.loc t).toRingHom) e r
    exact ⟨⟨b, DFunLike.congr_fun h⟩, q, p⟩
  obtain ⟨b,q,h⟩ := this
  obtain ⟨j,rfl⟩ := (g.sol t).surjective b
  exact ⟨j,q,h⟩

lemma lift_exists (r : ℛ[s,t]) (h : g.perm s t r i = j) :
    ∃ q, g.send s i t j q = r := by
  obtain ⟨k,q,rfl⟩ := g.via r i
  rw [g.perm_send] at h
  subst j; exact ⟨q,rfl⟩

lemma perm_dock (e : H.loc s = H.loc t) (d : J.loc (g.sheetLift i s) = J.loc (g.sheetLift j t)) :
    g.perm s t (H.dock e) i = j := by
  rw [← g.f.send_dock (g.sheetLift_over i s) (g.sheetLift_over j t) d]
  exact g.perm_send (J.dock d)

lemma sheetLift_dock (e : H.loc s = H.loc t) (i) :
    J.loc (g.sheetLift i s) = J.loc (g.sheetLift (g.perm s t (H.dock e) i) t) := by
  obtain ⟨j,h⟩ := g.sheetLift_surj t _ ((g.sheetLift_over i s).trans e)
  rw [g.perm_dock e h.symm, h]

lemma loc_perm (s t) : IsLocallyConstant (g.perm s t) :=
  Hall.Route.locallyConstant_sol.comp (fun e => (g.sol s).trans (e.trans (g.sol t).symm))

private lemma via_sigma {L X Y : Type*} {Z : L → Type*} [Finite L]
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    [∀ j, TopologicalSpace (Z j)] [∀ j, CompactSpace (Z j)]
    {F : X → Y} (s : ∀ j, Z j → X)
    (hs : ∀ j, Continuous (s j)) (cov : ∀ x, ∃ j q, s j q = x)
    (h : ∀ j, Continuous (F ∘ s j)) : Continuous F := by
  let f : (Σ j, Z j) → X := fun p => s p.1 p.2
  have hf : Continuous f := continuous_sigma_iff.mpr hs
  have surj : Function.Surjective f := by
    intro x
    obtain ⟨j,q,e⟩ := cov x
    exact ⟨⟨j,q⟩,e⟩
  exact (hf.isClosedMap.isQuotientMap hf surj).continuous_iff.mpr
    (continuous_sigma_iff.mpr h)

lemma continuous_via {Y : Type*} [TopologicalSpace Y] {F : ℛ[s,t] → Y}
    (i : I) (h : ∀ j, Continuous (F ∘ g.send s i t j)) : Continuous F := by
  exact via_sigma (g.send s i t)
    (fun j => g.f.continuous_send (g.sheetLift_over i s) (g.sheetLift_over j t))
    (fun r => g.via r i) h

open OAI.NumberTheory.Transcendence.IteratedPeriods
attribute [local instance] etaleAnFacts

lemma send_sail (i : I) (p : Path.Homotopic.Quotient s t) :
    g.send s i t i (J.sail ((p.map (g.sheetLift i)).map J.loc)) = H.sail (p.map H.loc) := by
  -- Cf. ArithmeticSystem.sendLift_sail
  unfold Hall.sail
  rw [Arch.path_map, Arch.path_map, Arch.path_map]
  exact OAI.NumberTheory.Transcendence.Curves.Paths.mapEtalePath_arch g.f.spec (g := (J.seat.comp J.loc).comp (g.sheetLift i))
    (i := H.seat.comp H.loc) (fun z => g.f.seatOfEq (g.sheetLift_over i z)) p

end EtaleBasis
end OAI.AlgebraicGeometry.ZilberPink.Coefficients
