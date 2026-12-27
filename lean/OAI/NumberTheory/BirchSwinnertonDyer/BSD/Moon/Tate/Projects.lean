module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.SS
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Tate

/-!
# Coinvariants through semisimplification and Tate twisting
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Tate

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open BSDSpec.Moon BSDSpec.Trace _root_.Representation Representation
variable {G H : Type} [Group G] [Group H] {V : Rho G} {W : Rho H}
variable {φ : G →* H}

/-- Relation span for coinvariants by the kernel. -/
def relations (φ : G →* H) (V : Rho G) : Submodule ℂ V :=
  Submodule.span ℂ { z | ∃ g : G, φ g = 1 ∧ ∃ x, V.ρ g x - x = z }

/-- Equivariant quotient realizing the coinvariants. -/
structure Projects (φ : G →* H) (V : Rho G) (W : Rho H)
    (p : V →ₗ[ℂ] W) : Prop where
  equiv : ∀ g x, p (V.ρ g x) = W.ρ (φ g) (p x)
  surj : Function.Surjective p
  ker : p.ker ≤ relations φ V

namespace Projects

variable {p : V →ₗ[ℂ] W}

lemma twist (h : Projects φ V W p) (χ : H →* ℂ) :
    Projects φ (V.twist (χ.comp φ)) (W.twist χ) p where
  equiv g x := by
    rw [Rho.rho_twist, Rho.rho_twist, LinearMap.smul_apply, map_smul, h.equiv]
    rfl
  surj := h.surj
  ker := h.ker.trans <| Submodule.span_mono <| by
    rintro _ ⟨g, r, x, rfl⟩
    exact ⟨g, r, x, by rw [Rho.rho_twist, MonoidHom.comp_apply, r, map_one, one_smul]⟩

lemma semisimple (h : Projects φ V W p) (hφ : Function.Surjective φ)
    (hv : V.Semisimple) : W.Semisimple :=
  (W.semisimple_pull_iff φ (by rw [MonoidHom.range_eq_top.mpr hφ]; infer_instance)).1 <|
    hv.of_surjective ⟨p, fun g ↦ LinearMap.ext (h.equiv g)⟩ h.surj

private lemma inv {l : Module.Dual ℂ V} :
    l ∈ V.ρ.dual.invariants ↔ ∀ g x, l (V.ρ g x) = l x := by
  rw [Representation.mem_invariants]
  constructor
  · intro h g x
    simpa only [inv_inv] using
      show l (V.ρ (g⁻¹)⁻¹ x) = l x from DFunLike.congr_fun (h g⁻¹) x
  · exact fun h g ↦ LinearMap.ext (h g⁻¹)

lemma dual_invDim (h : Projects φ V W p) (hφ : Function.Surjective φ) :
    V.dual.invDim = W.dual.invDim := by
  let r : W.ρ.dual.invariants →ₗ[ℂ] V.ρ.dual.invariants :=
    p.dualMap.restrict <| by
      intro l hl
      apply inv.2
      intro g x
      change l (p _) = l (p _)
      rw [h.equiv, inv.1 hl]
  have i := LinearMap.dualMap_injective_of_surjective h.surj
  symm
  refine (LinearEquiv.ofBijective r ⟨?_, ?_⟩).finrank_eq
  · intro _ _ e
    exact Subtype.ext (i (congrArg Subtype.val e))
  · rintro ⟨l, hl⟩
    have kill : relations φ V ≤ l.ker := Submodule.span_le.mpr <| by
      rintro _ ⟨g, -, x, rfl⟩
      exact LinearMap.mem_ker.mpr (by rw [map_sub, inv.1 hl, sub_self])
    obtain ⟨m, rfl⟩ : l ∈ p.dualMap.range := by
      rw [p.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
      exact fun _ hx ↦ kill (h.ker hx)
    refine ⟨⟨m, inv.2 ?_⟩, rfl⟩
    intro k y
    obtain ⟨g, rfl⟩ := hφ k
    obtain ⟨x, rfl⟩ := h.surj y
    rw [← h.equiv]
    exact inv.1 hl g x

lemma invDim_ss (h : Projects φ V W p) (hφ : Function.Surjective φ)
    (hv : V.Semisimple) : V.ss.invDim = W.ss.invDim := by
  have hw := h.semisimple hφ hv
  rw [← hv.iso_ss.invDim_eq, ← hw.iso_ss.invDim_eq,
    ← hv.invDim_dual, ← hw.invDim_dual]
  exact h.dual_invDim hφ

end Projects

/-- Spectrum of a quotient. -/
lemma roots_le {V' : Rho G} (f : V.ρ.IntertwiningMap V'.ρ) (hf : Function.Surjective f)
    (g : G) : V'.roots g ≤ V.roots g := by
  let S := f.ker
  have ses : Rho.SES (A := V.sub S) S.subtype f := by
    refine ⟨Subtype.val_injective, fun x ↦ ⟨fun e ↦ ⟨⟨x, e⟩, rfl⟩, ?_⟩, hf⟩
    rintro ⟨y, rfl⟩
    exact y.2
  have ch : V.char = ((V.sub S).prod V').char :=
    funext fun i ↦ by rw [Rho.char_prod, ses.char]
  rw [Rho.roots_eq_of_char ch, Rho.roots_prod]
  exact le_add_self

lemma Projects.roots_le {p : V →ₗ[ℂ] W} (h : Projects φ V W p)
    (g : G) : W.roots (φ g) ≤ V.roots g :=
  Tate.roots_le (V' := W.pull φ) (.ofLinearMap p h.equiv) h.surj g

section Tate
open BSDSpec.Abelian
variable {k K : Type} [Field k] [Field K] {V₁ : Rho (Galois k)} {W₁ : Rho (Galois K)}
variable {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ] {d : ℕ} {r : Galois k →* Galois K}

/-- Tate multiplicities agree across the top push-forward. -/
lemma Projects.tateDim_eq {p : V₁ →ₗ[ℂ] W₁}
    (h : Projects r V₁ (W₁.twist (cyclo K ℓ ^ d)) p)
    (hr : Function.Surjective r) (hc : (cyclo K ℓ).comp r = cyclo k ℓ)
    (hv : V₁.Semisimple) (j : ℕ) :
    tateDim V₁ ℓ j = tateDim W₁ ℓ (d+j) := by
  rw [tateDim, tateDim, pow_add, ← Rho.twist_twist, ← hc]
  exact (h.twist (cyclo K ℓ ^ j)).invDim_ss hr (hv.twist _)

end Tate

/-- Equivariant split injection. -/
structure Split (U V : Rho G) where
  i : U →ₗ[ℂ] V
  π : V →ₗ[ℂ] U
  imap : ∀ g x, i (U.ρ g x) = V.ρ g (i x)
  pmap : ∀ g y, π (V.ρ g y) = U.ρ g (π y)
  retract : ∀ x, π (i x) = x

namespace Split

variable {U : Rho G} (s : Split U V)

def e : Module.End ℂ V := s.i ∘ₗ s.π

lemma idem : IsIdempotentElem s.e :=
  LinearMap.ext fun _ ↦ congrArg s.i (s.retract _)

def twist (χ : G →* ℂ) : Split (U.twist χ) (V.twist χ) where
  i := s.i
  π := s.π
  imap g x := by rw [Rho.rho_twist, LinearMap.smul_apply, map_smul, s.imap]; rfl
  pmap g x := by rw [Rho.rho_twist, LinearMap.smul_apply, map_smul, s.pmap]; rfl
  retract := s.retract

include s

lemma roots_le (g : G) : U.roots g ≤ V.roots g :=
  Tate.roots_le (.ofLinearMap s.π s.pmap) (fun x ↦ ⟨_, s.retract x⟩) g

lemma ker_le : V.ρ.ker ≤ U.ρ.ker := by
  intro g hg
  change V.ρ g = 1 at hg
  exact LinearMap.ext fun x ↦ by rw [← s.retract x, ← s.pmap, hg]; rfl

lemma trace (g : G) : LinearMap.trace ℂ V (V.ρ g * s.e) = U.char g := by
  change LinearMap.trace ℂ V ((V.ρ g ∘ₗ s.i) ∘ₗ s.π) = _
  have hi : s.π ∘ₗ (V.ρ g ∘ₗ s.i) = U.ρ g := LinearMap.ext fun x ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, s.pmap, s.retract]
  rw [LinearMap.trace_comp_comm', hi]
  rfl

omit s in
lemma of_idem (a : Module.End ℂ V) (ha : IsIdempotentElem a)
    (h : ∀ g x, a (V.ρ g x) = V.ρ g (a x)) :
    ∃ (U : Rho G) (s : Split U V), s.e = a := by
  let S := IntertwiningMap.range V.ρ V.ρ (.ofLinearMap a h)
  refine ⟨V.sub S, {
    i := a.range.subtype
    π := a.rangeRestrict
    imap := fun _ _ ↦ rfl
    pmap := fun _ _ ↦ Subtype.ext (h _ _)
    retract := ?_ }, rfl⟩
  rintro ⟨_, x, rfl⟩
  exact Subtype.ext (DFunLike.congr_fun ha.eq x)

end Split

/-- Direct summand of coinvariants. -/
lemma Projects.retract {U : Rho G} {Z : Rho H} {p : V →ₗ[ℂ] W}
    (h : Projects φ V W p) (s : Split U V) (t : Split Z W)
    (hc : ∀ x, p (s.e x) = t.e (p x)) :
    Projects φ U Z (t.π ∘ₗ p ∘ₗ s.i) where
  equiv g x := by simp only [LinearMap.comp_apply, s.imap, h.equiv, t.pmap]
  surj z := by
    obtain ⟨x, hx⟩ := h.surj (t.i z)
    refine ⟨s.π x, ?_⟩
    change t.π (p (s.e x)) = _
    rw [hc, hx, Split.e, LinearMap.comp_apply, t.retract, t.retract]
  ker := by
    intro x hx
    change t.π (p (s.i x)) = 0 at hx
    have hz : p (s.i x) = 0 := by
      simpa only [Split.e, LinearMap.comp_apply, s.retract, hx, map_zero] using hc (s.i x)
    have map : relations φ V ≤ (relations φ U).comap s.π := Submodule.span_le.mpr <| by
      rintro _ ⟨g, hg, y, rfl⟩
      change s.π _ ∈ relations φ U
      rw [map_sub, s.pmap]
      exact Submodule.subset_span ⟨g, hg, _, rfl⟩
    rw [← s.retract x]
    exact map (h.ker hz)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Tate
