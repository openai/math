module

public import OAI.GroupTheory.Langlands.GC.Test
public import OAI.NumberTheory.Langlands.Duality.ProjectiveDevissage.EulerAPI
public import OAI.NumberTheory.Langlands.FRep.Invariants
public import Mathlib.Algebra.Module.ZMod
import Mathlib.FieldTheory.Finiteness

/-!
# Reduction of the discrepancy to projective multiplicities

The discrepancy is additive on residual modules for the covering group Δ
as soon as we know quality. Use rational generation by projectives
(`ProjectiveDevissage`, in Duality.Euler). Parametrize the *second*
coefficient of the duality datum by residual representations, which
simplifies comparison to Kummer theory.
-/

@[expose] public section

noncomputable section

namespace OAI.GroupTheory.Langlands.GC

open NumberTheory.Langlands

variable {G Δ : Type} [Group G] [TopologicalSpace G] [Group Δ]
  {p : ℕ} [Fact p.Prime]

section

variable (p) (V : Type) [AddCommGroup V] [Module (ZMod p) V]

theorem kills_field : Kills p V :=
  fun x ↦ by rw [← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_self,zero_smul]

variable [Module.Finite (ZMod p) V]

include p in
theorem fin_field : Finite V := Module.finite_of_finite (ZMod p)

theorem len_finrank : len p V = Module.finrank (ZMod p) V := by
  have := fin_field p V
  let := Fintype.ofFinite V
  apply len_prime_pow
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]

end

variable (V W : FRep (ZMod p) Δ)

theorem fin_rep : Finite V := fin_field p V

theorem len_dim : len p V = V.dim := len_finrank _ _

theorem len_hom : len p (V.Hom W) = V.homDim W := len_finrank _ _

abbrev repLinear (p : ℕ) [Fact p.Prime] {A : Type} [AddCommGroup A] [Finite A]
    [Module (ZMod p) A]
    (act : Δ → A →+ A) (one : ∀ x, act 1 x = x)
    (mul : ∀ d e x, act (d*e) x = act d (act e x)) :
    FRep (ZMod p) Δ where
  V := A
  finite := Module.Finite.of_finite
  ρ := {
    toFun d := (act d).toZModLinearMap p
    map_one' := LinearMap.ext one
    map_mul' d e := LinearMap.ext (mul d e) }

/-- Representations built from additive actions. -/
abbrev repAdd {A : Type} [AddCommGroup A] [Finite A] (k : Kills p A)
    (act : Δ → A →+ A) (one : ∀ x, act 1 x = x)
    (mul : ∀ d e x, act (d*e) x = act d (act e x)) :
    FRep (ZMod p) Δ :=
  letI : Module (ZMod p) A := AddCommGroup.zmodModule k
  repLinear p act one mul

namespace Cover

variable [IsTopologicalGroup G]

abbrev infRep (c : Cover G Δ) (V : FRep (ZMod p) Δ) : GMod G :=
  letI : TopologicalSpace V := ⊥
  letI : DiscreteTopology V := ⟨rfl⟩
  GMod.ofDiscrete (fun g ↦ (V.ρ (c.q g)).toAddMonoidHom)
    (fun x ↦ by rw [map_one,map_one]; rfl)
    (fun g h x ↦ by rw [map_mul,map_mul]; rfl)
    (fun x ↦ c.smooth.mono fun _ hg ↦ by rw [hg,map_one]; rfl)

variable (c : Cover G Δ)

theorem kills_infRep : Kills p (c.infRep V) := kills_field p V

theorem split_infRep : c.Split (c.infRep V) :=
  fun _ hg x ↦ show V.ρ _ x = x by rw [hg,map_one]; rfl

theorem finiteP_infRep : (c.infRep V).FiniteP p :=
  letI : TopologicalSpace V := ⊥
  ⟨fin_rep V,⟨rfl⟩,1,by rw [pow_one]; exact c.kills_infRep V⟩

variable {V W}

def infMap (f : V.Hom W) : GMod.Hom (c.infRep V) (c.infRep W) where
  f := f.toLinearMap.toAddMonoidHom
  cont :=
    letI : TopologicalSpace V := ⊥
    letI : TopologicalSpace W := ⊥
    letI := (c.finiteP_infRep V).discrete; continuous_of_discreteTopology
  comm _ := f.comm _


variable (V)

theorem h0_infRep : len p ((c.infRep V).H 0) = V.h0 := by
  let e : (c.infRep V).invariants ≃ V.ρ.invariants := {
    toFun x := ⟨x.1,fun d ↦ by obtain ⟨g,rfl⟩ := c.surj d; exact x.2 g⟩
    invFun x := ⟨x.1,fun _ ↦ x.2 _⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  rw [len_eq p (Nat.card_congr (c.infRep V).h0Equiv.toEquiv),
    len_eq p (Nat.card_congr e), len_finrank, FRep.h0, FRep.homDim_one]

theorem h0_res {J : Type} [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
    (r : J →ₜ* G) :
    len p (((c.infRep V).res r).H 0) = (V.comp (c.q.comp r.toMonoidHom)).h0 := by
  rw [len_eq p (Nat.card_congr ((c.infRep V).res r).h0Equiv.toEquiv),
    FRep.h0, FRep.homDim_one, ← len_finrank]
  rfl

variable {c}

theorem Split.rep {A : GMod G} (s : c.Split A) [Finite A] [DiscreteTopology A]
    (k : Kills p A) :
    ∃ (V : FRep (ZMod p) Δ) (f : GMod.Hom A (c.infRep V)),
      Function.Bijective f.f := by
  let V := repAdd k _ s.act_one s.act_mul
  let f : GMod.Hom A (c.infRep V) := {
    f := AddMonoidHom.id _
    cont := @continuous_of_discreteTopology A _ _ A ⊥ _
    comm g x := (s.act_q g x).symm }
  exact ⟨V,f,Function.bijective_id⟩

end Cover

variable {D : GMod G}

omit [Fact p.Prime] in
theorem DM.bijective_adjoint (X Y : DM p D) (f : GMod.Hom X.A Y.A)
    (h : Function.Bijective f.f) :
    Function.Bijective (X.adjoint Y f).f :=
  let ⟨g,hg,hg'⟩ := f.exists_inv h
  ⟨Function.LeftInverse.injective (Y.adjoint_retract X g f hg'),
   Function.LeftInverse.surjective (X.adjoint_retract Y f g hg)⟩

variable [IsTopologicalGroup G]

/-- Cartier dual as a function of residual representations. -/
abbrev dualRep (d : Dualizing p D) (c : Cover G Δ) (V : FRep (ZMod p) Δ) : DM p D :=
  (DM.left d _ (c.finiteP_infRep V)).flip

namespace Test

open Duality

/-- Reduction to projective multiplicities. -/
theorem Core.euler [ProjectiveDevissage] [Finite Δ]
    {T : Test p D} {c : Cover G Δ} {w : ℤ}
    (b : T.Core c) (d : Dualizing p D) (s : c.Split (D.tor p))
    (proj : ∀ V : FRep (ZMod p) Δ, V.Proj → T.defect (dualRep d c V) w = 0) :
    T.Euler c w := by
  let X := dualRep d c
  have q W : T.Quality (X W) :=
    b _ ((X W).flip.kills (c.kills_infRep W))
      ((X W).flip.split s (c.kills_infRep W) (c.split_infRep W))
  let δ W := T.defect (X W) w
  have add : IsAdditive δ := by
    rintro U V W ⟨i,r,h⟩
    rw [add_comm]
    have ses : SES (c.infMap i).f (c.infMap r).f :=
      ⟨h.injective,h.exact,h.surjective⟩
    exact T.defect_add (X W) (X V) (X U) _ _
      ((X U).flip.ses_adjoint (X V).flip (X W).flip ses) (q W) (q U) _
  intro Y k t
  obtain ⟨W,f,h⟩ := (Y.split s k t).rep (Y.kills k)
  have e := T.defect_iso (X W) Y _ (Y.flip.bijective_adjoint (X W).flip f h) w
  rw [← e]
  exact ProjectiveDevissage.vanish add proj W

end Test

end OAI.GroupTheory.Langlands.GC
