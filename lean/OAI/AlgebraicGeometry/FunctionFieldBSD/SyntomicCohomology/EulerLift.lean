module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.Probe
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.PB
import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.PBPad
import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.Edge
import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.PBLog
import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.DualPad

/-! # Complete probe lifts with parameter

Such a lift is unique up to unique isomorphism: we use that maps
exist uniquely. For existence of probes it suffices to have a lift
of the underlying ring, then both Frobenius and the Euler derivation lift.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal
open OAI.NumberTheory.Transcendence Syn Function

variable {p : ℕ} [Fact p.Prime] {R k : Type} [CommRing R] [CommRing k]
  {π : R →+* k} {τ : R}

open DualNumber

structure CoordBase (p : ℕ) [Fact p.Prime] (π : R →+* k) where
  τ : R
  reduction : Reduction p π
  regular : IsRegular (p : R)
  pb : PB p (π τ)

variable {S S' S'' T : Type} [CommRing S] [CommRing S'] [CommRing S''] [CommRing T]

structure EulerLift (L : CoordBase p π) (r : k →+* S) where
  T : Type
  [inst : CommRing T]
  s : R →+* T
  ρ : T →+* S
  σ : T →+* T
  δ : Derivation ℤ T T
  regular : IsRegular (p : T)
  complete : IsAdicComplete (powerIdeal p T) T
  reduction : Reduction p ρ
  comm : ρ.comp s = r.comp π
  pb : PB p (r (π L.τ))
  frob : FrobLift p σ
  dlog : ∀ x, ρ (δ x) = pb.δ (ρ x)
  σ_t : σ (s L.τ) = s L.τ ^ p
  δ_t : δ (s L.τ) = s L.τ

namespace EulerLift

attribute [instance] inst complete
attribute [local instance] adicComplete

variable {L : CoordBase p π} {r : k →+* S} {r' : k →+* S'} {r'' : k →+* S''}
  (X : EulerLift L r) (Y : EulerLift L r') (Z : EulerLift L r'')

lemma ρ_s (a) : X.ρ (X.s a) = r (π a) := DFunLike.congr_fun X.comm a

lemma pb' : PB p (X.ρ (X.s L.τ)) := by rw [X.ρ_s]; exact X.pb

lemma ρ_σ (a) : X.ρ (X.σ a) = X.ρ a ^ p := X.frob.π X.ρ X.pb.char a

lemma rel (x) : X.δ (X.σ x) = p * X.σ (X.δ x) := by
  have e : X.δ.edge.comp X.σ = (mapCoeff X.σ).comp ((p : X.T) • X.δ).edge := by
    apply X.pb'.ext_adic X.regular X.reduction X.reduction.dual
    · refine RingHom.ext fun y => TrivSqZeroExt.ext rfl ?_
      change X.ρ (X.δ (X.σ y)) = X.ρ (X.σ (p * X.δ y))
      rw [X.dlog, X.ρ_σ, X.pb.δ_pow, map_mul, map_natCast, map_mul, map_natCast,
          X.pb.char, zero_mul]
    · refine TrivSqZeroExt.ext rfl ?_
      change X.δ (X.σ (X.s L.τ)) = X.σ (p * X.δ (X.s L.τ))
      rw [X.δ_t, map_mul, map_natCast, X.σ_t, X.δ.leibniz_pow, X.δ_t, smul_eq_mul,
          ← pow_succ, Nat.sub_add_cancel (NeZero.pos p), nsmul_eq_mul]
  calc X.δ (X.σ x) = X.σ (p * X.δ x) :=
        congrArg TrivSqZeroExt.snd (DFunLike.congr_fun e x)
       _ = _ := by rw [map_mul, map_natCast]

abbrev probe : Probe p π where
  T := X.T
  S := S
  s := X.s
  r := r
  ρ := X.ρ
  σ := X.σ
  δ := X.δ
  good := ⟨.of_adicComplete _ _, X.regular⟩
  reduction := X.reduction
  comm := X.comm
  frob := X.frob
  rel := X.rel

lemma map_exists (f : S →+* S') (e : f.comp r = r') :
    ∃ g : X.probe.Map Y.probe, g.ψ = f := by
  have ht : f (r (π L.τ)) = r' (π L.τ) := DFunLike.congr_fun e _
  obtain ⟨φ,⟨hφ,a⟩,-⟩ := X.pb'.lift_adic X.regular X.reduction Y.reduction (f.comp X.ρ)
    (Y.s L.τ) (by rw [Y.ρ_s, RingHom.comp_apply, X.ρ_s, ht])
  have c (x) : Y.ρ (φ x) = f (X.ρ x) := DFunLike.congr_fun hφ x
  refine ⟨⟨φ,f,?_,e,hφ.symm,?_,?_⟩,rfl⟩
  · change φ.comp X.s = Y.s
    refine L.pb.ext_adic L.regular L.reduction Y.reduction ?_ a
    rw [Y.comm, ← RingHom.comp_assoc, hφ, RingHom.comp_assoc, X.comm,
      ← RingHom.comp_assoc, e]
  · change φ.comp X.σ = Y.σ.comp φ
    apply X.pb'.ext_adic X.regular X.reduction Y.reduction
    · ext; simp only [RingHom.comp_apply, c, X.ρ_σ, Y.ρ_σ, map_pow]
    · simp only [RingHom.comp_apply, X.σ_t, map_pow, a, Y.σ_t]
  · suffices (mapCoeff φ).comp X.δ.edge = Y.δ.edge.comp φ from
      fun x => congrArg TrivSqZeroExt.snd (DFunLike.congr_fun this x)
    apply X.pb'.ext_adic X.regular X.reduction Y.reduction.dual
    · refine RingHom.ext fun x => TrivSqZeroExt.ext rfl ?_
      change Y.ρ (φ (X.δ x)) = Y.ρ (Y.δ (φ x))
      rw [c, X.dlog, Y.dlog, c, X.pb.δ_map f Y.pb ht]
    · refine TrivSqZeroExt.ext rfl ?_
      change φ (X.δ (X.s L.τ)) = Y.δ (φ (X.s L.τ))
      rw [X.δ_t, a, Y.δ_t]

def map (f : S →+* S') (e : f.comp r = r') : X.probe.Map Y.probe :=
  { (X.map_exists Y f e).choose with
    ψ := f
    r := e
    ρ := by
      nth_rw 1 [← (X.map_exists Y f e).choose_spec]
      exact Probe.Map.ρ _ }

lemma map_ψ (f : S →+* S') (e : f.comp r = r') : (X.map Y f e).ψ = f := rfl

lemma map_ext {f g : X.probe.Map Y.probe} (e : f.ψ = g.ψ) : f = g := by
  apply Probe.Map.ext
  apply X.pb'.ext_adic X.regular X.reduction Y.reduction
  · exact f.ρ.symm.trans (by rw [e]; exact g.ρ)
  · exact DFunLike.congr_fun (f.s.trans g.s.symm) _

lemma map_id : X.map X (.id S) rfl = .id _ := X.map_ext X rfl

lemma map_map (f : S →+* S') (g : S' →+* S'')
    (e : f.comp r = r') (e' : g.comp r' = r'') :
    (Y.map Z g e').comp (X.map Y f e) =
      X.map Z (g.comp f) (by rw [RingHom.comp_assoc, e, e']) :=
  X.map_ext Z rfl

lemma exists_of_lift [IsAdicComplete (powerIdeal p T) T]
    (pb : PB p (r (π L.τ))) {ρ : T →+* S}
    (regular : IsRegular (p : T)) (red : Reduction p ρ) :
    Nonempty (EulerLift L r) := by
  obtain ⟨t,et⟩ := red.surjective (r (π L.τ))
  have h : PB p (ρ t) := et.symm ▸ pb
  obtain ⟨s,⟨comm,st⟩,-⟩ := L.pb.lift_adic L.regular L.reduction red (r.comp π) t et
  obtain ⟨σ,⟨cσ,σt⟩,-⟩ := h.lift_adic regular red red ((fro p pb.char).comp ρ)
    (t ^ p) (by rw [map_pow, RingHom.comp_apply, fro_apply])
  obtain ⟨g,⟨cg,gt⟩,-⟩ := h.lift_adic regular red red.dual (pb.δ.edge.comp ρ)
    ⟨t,t⟩ (TrivSqZeroExt.ext rfl (by change ρ t = pb.δ (ρ t); rw [et, pb.δ_t]))
  have fst : (DualNumber.red T).comp g = .id T := by
    apply h.ext_adic regular red red
    · exact RingHom.ext fun x => congrArg TrivSqZeroExt.fst (DFunLike.congr_fun cg x)
    · exact congrArg TrivSqZeroExt.fst gt
  obtain ⟨δ,rfl⟩ := Derivation.exists_edge g (DFunLike.congr_fun fst)
  exact ⟨{
    T := T
    s := s
    ρ := ρ
    σ := σ
    δ := δ
    regular := regular
    reduction := red
    complete := inferInstance
    comm := comm
    pb := pb
    frob := by
      intro x
      rw [← red.eq_iff, map_pow, ← RingHom.comp_apply, cσ, RingHom.comp_apply, fro_apply]
    dlog := fun x => congrArg TrivSqZeroExt.snd (DFunLike.congr_fun cg x)
    σ_t := by rw [st, σt]
    δ_t := by rw [st]; exact congrArg TrivSqZeroExt.snd gt
  }⟩

end EulerLift
end OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal
