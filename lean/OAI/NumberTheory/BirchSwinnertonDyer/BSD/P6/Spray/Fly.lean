module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Pose
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cycl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Draft
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Class
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Fetch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Gal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Feeds.PourGal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.PushQP

/-!
# The universal cocycle of one kite

A cocycle that Flies: it reads the ordered unit pair edge after
each finite specialization. Existence by the finite probe principle:
at each probe there's a prescribed cohomology class, compatible
even as the arithmetic classes giving the edges vary in level,
weight twist and coefficients. This uses the unit norm compatibilities
(via Shutter).

Each of the two responses (critical and positive) will target this
very cocycle.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray

open Common Plate Patch Sing Esis Esis.Garden
open _root_.Matrix Matrix Filter _root_.Topology Topology
open scoped Common.Analytic
open Nat (Primes)

variable {p : Primes} {s : Stair p} {g : Tail s} {E : EC ℚ}
  {R : Type} [CommRing R] [TopologicalSpace R] [Algebra ℤ_[p] R]

lemma Turns.probe_stair {M : ℕ} [NeZero M] {χ : Γ →* R}
    (h : Turns p M χ) (a : Probe ℤ_[p] R) (s : Stair p)
    (d : M ∣ s.D 0) :
    ∀ᶠ j in atTop,
      Nonempty (ZMod (p.val^j) →+* a.A) ∧
      ∃ ν : (ZMod (s.D j))ˣ →* a.A, ∀ g, a.f (χ g) = ν (cycMod ℚ _ g) := by
  obtain ⟨i,ν,hν⟩ := h.probe a
  filter_upwards [eventually_ge_atTop i,
    factors_pow p (algebraMap _ a.A) (lc_finite _)] with j hj ⟨φ,_⟩
  exact ⟨⟨φ⟩, _, through_raise ((pitch_dvd hj).trans (s.big j d)) ν hν⟩

/-- Representing the poured fetched edge, at each probe and each level
where one can see the twist and take the weight. -/
structure Flies (φ : Pose s E) (k : Kite g) (χ : Γ →* R)
    (z : Γ → E.cofShape → R) : Prop where
  continuous : Continuous z
  law : Law (E.gear p χ) z
  spray {A : Type} [CommRing A] [Finite A] (q : R →+* A) (lc : IsLocallyConstant q)
    {a j} (u : a ≤ j)
    (ρ : ZMod (p.val ^ j) →+* A) (ν : (ZMod (s.D j))ˣ →* A)
    (hν : ∀ σ, q (χ σ) = ν (cycMod ℚ _ σ))
    (e) (he : (k.spray Vista.qq u ρ ν).Sends e) :
    Coin (pushM q (E.gear p χ)) (rinse q z)
      (fun σ => E.fetch Vista.qq.emb A ((φ.feedsLow a Vista.qq.emb).pour A (e σ)))

namespace Flies

theorem map {T : Type} [CommRing T] [TopologicalSpace T] [Algebra ℤ_[p] T]
    {φ : Pose s E} {k : Kite g} {χ : Γ →* R} {z}
    (h : Flies φ k χ z) (f : R →ₐ[ℤ_[p]] T) (hf : Continuous f)
    {ψ : Γ →* T} (hψ : ∀ σ, f (χ σ) = ψ σ) :
    Flies φ k ψ (rinse f z) := by
  obtain rfl : ψ = pushC f.toRingHom χ := (MonoidHom.ext hψ).symm
  constructor
  · exact continuous_pi fun i => hf.comp ((continuous_apply i).comp h.continuous)
  · rw [← E.pushM_gear]
    exact h.law.map_ring _
  · intro A _ _ q l a j u ρ ν n e d
    rw [← E.pushM_gear, ← shapePush]
    exact h.spray _ (l.comp_continuous hf) u ρ ν n e d

/-! ## Existence -/

variable (φ : Pose s E)

/-- Composite on Betti at a given level. -/
@[expose] def project (a : ℕ) (A : Type) [CommRing A] :
    (vine (s.D a) 0).B Vista.qq.emb A →+ (E.cofShape → A) :=
  (E.fetch Vista.qq.emb A).comp ((φ.feedsLow a Vista.qq.emb).pour A)

variable {A : Type} [CommRing A]

lemma project_coeff {B : Type} [CommRing B] (a) (f : A →+* B) (x) :
    project φ a B (bCoeff _ f.toAddMonoidHom x) = f ∘ project φ a A x := by
  unfold project
  erw [AddMonoidHom.comp_apply, (φ.feedsLow a Vista.qq.emb).pour_bCoeff, E.fetch_bCoeff]
  rfl

lemma project_transfer (a) (x : (vine (s.D a) 0).B Vista.qq.emb A) :
    project φ 0 A (((down_cover (s.base a) 0).top Vista.qq.emb).bTransfer A x)
      = project φ a A x :=
  congrArg (E.fetch Vista.qq.emb A) ((φ.feedsLow 0 Vista.qq.emb).pour_bTransfer_et
    (φ.feedsLow a Vista.qq.emb) (down_cover (s.base a) 0) (φ.low_down (Nat.zero_le a)) x)

lemma project_gal [Finite A] [Algebra ℤ_[p] A] (ψ : Γ →* A) (a σ x) :
    project φ a A (((cycl A σ).val * ψ σ) • Vista.qq.act (vine (s.D a) 0) A σ x) =
      act (E.gear p ψ σ) (project φ a A x) := by
  let r := algebraMap ℚ Qbar
  have map0 : E.qp.space.map (arch r) rfl (0 : E.pt (.id ℚ)) =
      (0 : E.pt (arch r)) := map_zero (E.map _ rfl)
  have he := (φ.feedsLow a (arch r)).gact_pour E.qp_proj _ map0
    (show σ ∈ fixer r from Subsingleton.elim ..) x
  rw [pow_zero, one_smul] at he
  unfold project
  erw [act_eq, E.gear_apply, smul_mulVec, Vista.act_qq, AddMonoidHom.comp_apply,
     (φ.feedsLow a Vista.qq.emb).pour_smul, E.fetch_smul]
  erw [← he, E.fetch_gact p (algebraMap _ A), ← mul_smul,
    mul_comm _ (ψ σ), mul_assoc, Units.mul_inv, mul_one]
  rfl

/-- The arithmetic class at the base level, obtained on ascending to
a high enough level then tracing. -/
private def Sprayed (k : Kite g) (ψ : Γ →* A)
    (c : Scint Vista.qq (vine (s.D 0) 0) A) : Prop :=
  ∃ (j : ℕ) (ρ : ZMod (p.val ^ j) →+* A) (ν : (ZMod (s.D j))ˣ →* A),
    (∀ σ, ψ σ = ν (cycMod ℚ _ σ)) ∧
    c = k.spray Vista.qq (Nat.zero_le j) ρ ν

variable {k : Kite g} {ψ : Γ →* A}

private lemma Sprayed.unique {c c'} (h : Sprayed k ψ c) (h' : Sprayed k ψ c') :
    c = c' := by
  obtain ⟨j,ρ,ν,n,rfl⟩ := h
  obtain ⟨i,σ,μ,m,rfl⟩ := h'
  rcases le_total i j with l|l
  · obtain rfl : ν = μ.comp (ZMod.unitsMap (s.step l)) :=
      through_unique (fun x => (n x).symm.trans (through_raise _ μ m x))
    exact k.spray_raise _ _ _ _ l _
  · obtain rfl : μ = ν.comp (ZMod.unitsMap (s.step l)) :=
      through_unique (fun x => (m x).symm.trans (through_raise _ ν n x))
    exact (k.spray_raise _ _ _ _ l _).symm

private lemma Sprayed.coeff {B : Type} [CommRing B] (f : A →+* B)
    {c} (h : Sprayed k ψ c) : Sprayed k (pushC f ψ) (c.coeff f) := by
  obtain ⟨j,ρ,ν,n,rfl⟩ := h
  exact ⟨j,f.comp ρ,f.toMonoidHom.comp ν, fun σ => congrArg f (n σ), k.coeff_spray ..⟩

private lemma Sprayed.tw [Finite A] {c} (h : Sprayed k ψ c) (σ) :
    c.tw σ = (cycl A σ).val * ψ σ := by
  obtain ⟨j,ρ,ν,n,rfl⟩ := h
  rw [k.tw_spray, cycl_of_zmod ρ, n]
  rfl

private def Lands (k : Kite g) (ψ : Γ →* A) (w : Γ → E.cofShape → A) : Prop :=
  ∃ c e, Sprayed k ψ c ∧ c.Sends e ∧ w = project φ 0 A ∘ e

variable {φ}

private lemma Lands.coeff {B : Type} [CommRing B] (f : A →+* B) {w}
    (h : Lands φ k ψ w) : Lands φ k (pushC f ψ) (rinse f w) := by
  obtain ⟨c,e,hc,he,rfl⟩ := h
  exact ⟨_,_,hc.coeff f,he.coeff f,funext fun _ => (project_coeff ..).symm⟩

variable (φ) in
private lemma lands_project
    {a j} (u : a ≤ j)
    (ρ : ZMod (p.val ^ j) →+* A) (ν : (ZMod (s.D j))ˣ →* A)
    (hν : ∀ σ, ψ σ = ν (cycMod ℚ _ σ))
    (e) (he : (k.spray Vista.qq u ρ ν).Sends e) :
    Lands φ k ψ (project φ a A ∘ e) :=
  ⟨_,_,⟨_,_,ν,hν,k.tr_spray _ u _ _ (Nat.zero_le a)⟩,
    he.tr (down_cover (s.base a) 0), funext fun _ => (project_transfer ..).symm⟩

variable [Finite A] [Algebra ℤ_[p] A]

private lemma Lands.law {w} (h : Lands φ k ψ w) :
    Law (E.gear p ψ) w ∧ IsLocallyConstant w := by
  obtain ⟨c,e,hc,he,rfl⟩ := h
  refine ⟨fun σ τ => ?_, he.lc.comp _⟩
  dsimp only [Function.comp_apply]
  rw [he.cocycle, hc.tw, map_add]
  rw [project_gal]

private lemma Lands.coin {v w} (h : Lands φ k ψ v) (h' : Lands φ k ψ w) :
    Coin (E.gear p ψ) v w := by
  obtain ⟨c,e,hc,he,rfl⟩ := h
  obtain ⟨c',e',hc',he',rfl⟩ := h'
  obtain rfl := hc.unique hc'
  obtain ⟨x,_,hx⟩ := he.unique_mod he'
  refine ⟨project φ 0 A x, funext fun σ => ?_⟩
  rw [Pi.add_apply, post, Function.comp_apply, Function.comp_apply, add_comm,
    ← sub_eq_iff_eq_add, ← map_sub, hx, hc.tw, map_sub, project_gal]

variable [IsTopologicalRing R] [CompactSpace R] [T2Space R] [IsLinearTopology R R]

/-- Existence of a universal cocycle. -/
theorem exist (φ : Pose s E) (k : Kite g) {χ : Γ →* R} {M : ℕ} [NeZero M]
    (h : Turns p M χ) (d : M ∣ s.D 0) :
    ∃ z : Γ → E.cofShape → R, Flies φ k χ z := by
  let W (a : Probe ℤ_[p] R) := Lands φ k (pushC a.f.toRingHom χ)
  have ne a : ∃ w, W a w := by
    obtain ⟨j,⟨ρ⟩,ν,n⟩ := (h.probe_stair a s d).exists
    obtain ⟨e,he⟩ := (k.spray Vista.qq (Nat.zero_le j) ρ ν).sends_vine (k.deg_spray ..)
    exact ⟨_, lands_project φ _ ρ ν n e he⟩
  obtain ⟨z,hl,hc,hz⟩ := exists_of_probe (h.continuous_gear E) W ne
    (by
      intro a w hw
      rw [E.pushM_gear]
      exact Lands.law hw)
    (by
      intro a b f ef v w hv hw
      unfold W at hv
      rw [E.pushM_gear, ← ef]
      rw [← ef] at hv
      exact (Lands.coeff f.toRingHom hw).coin hv)
  refine ⟨z, hc, hl, ?_⟩
  intro B _ _ q lc a j u ρ ν n e he
  let : Algebra ℤ_[p] B := (q.comp (algebraMap _ R)).toAlgebra
  let t : Probe ℤ_[p] R := ⟨B, ⟨q,fun _ => rfl⟩, lc⟩
  exact hz t _ (lands_project φ u ρ ν n e he)

end Flies
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray
