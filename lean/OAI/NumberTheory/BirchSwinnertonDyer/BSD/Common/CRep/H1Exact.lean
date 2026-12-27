module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.H1
public import Mathlib.Algebra.Exact.Basic

/-!
# Low-degree exact sequence

The connecting map from invariants to H¹ for a short exact sequence
of continuous modules. We require that the injection into the middle term
be a topological embedding; no strictness or splitting hypothesis is
needed on the surjection.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep
open CategoryTheory

variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G]
  {M N P : CRep R G} {f : M ⟶ N} {g : N ⟶ P}

/-- A short exact sequence of continuous representations with an
embedding on the left. -/
structure LeftStrictSES (f : M ⟶ N) (g : N ⟶ P) : Prop where
  injective : Function.Injective f
  inducing : Topology.IsInducing f
  exact : Function.Exact f g
  surjective : Function.Surjective g

lemma Hom.invts_injective (f : M ⟶ N) (hf : Function.Injective f) :
    Function.Injective f.invts :=
  fun _ _ h => Subtype.ext (hf (congrArg Subtype.val h))

lemma Hom.Z1_injective (f : M ⟶ N) (hf : Function.Injective f) :
    Function.Injective f.Z1 :=
  fun _ _ h => Z1.ext fun σ => hf (DFunLike.congr_fun h σ)

lemma Hom.exists_Z1_preimage (f : M ⟶ N) (hf : Function.Injective f)
    (hi : Topology.IsInducing f)
    (z : N.Z1) (hz : ∀ σ, ∃ x, f x = z σ) :
    ∃ z', f.Z1 z' = z := by
  choose x hx using hz
  have hc : Continuous x :=
    hi.continuous_iff.mpr (z.continuous.congr fun σ => (hx σ).symm)
  have hm (σ τ) : x (σ*τ) = x σ + M.ρ σ (x τ) := by
    apply hf
    rw [map_add, f.comm, hx, hx, hx, z.mul]
  exact ⟨.mk x hc hm, Z1.ext hx⟩

lemma exact_invts (hf : Function.Injective f) (he : Function.Exact f g) :
    Function.Exact f.invts g.invts := by
  intro y
  constructor
  · intro hy
    obtain ⟨x, hx⟩ := (he y.val).mp (congrArg Subtype.val hy)
    have hx' (σ : G) : M.ρ σ x = x := by
      apply hf
      rw [f.comm, hx, N.ρ_invariants]
    exact ⟨⟨x, hx'⟩, Subtype.ext hx⟩
  · rintro ⟨x, rfl⟩
    exact Subtype.ext (he.apply_apply_eq_zero x)

lemma exact_Z1 (hf : Function.Injective f) (hi : Topology.IsInducing f)
    (he : Function.Exact f g) :
    Function.Exact f.Z1 g.Z1 := by
  intro z
  constructor
  · intro hz
    exact f.exists_Z1_preimage hf hi z fun σ =>
      (he (z σ)).mp (DFunLike.congr_fun hz σ)
  · rintro ⟨z', rfl⟩
    exact Z1.ext fun σ => he.apply_apply_eq_zero (z' σ)

namespace LeftStrictSES
variable (s : LeftStrictSES f g)

include s

lemma invts_injective : Function.Injective f.invts :=
  f.invts_injective s.injective

lemma invts_exact : Function.Exact f.invts g.invts :=
  exact_invts s.injective s.exact

lemma z1_injective : Function.Injective f.Z1 :=
  f.Z1_injective s.injective

lemma z1_exact : Function.Exact f.Z1 g.Z1 :=
  exact_Z1 s.injective s.inducing s.exact

lemma H1_exact : Function.Exact f.H1 g.H1 := by
  intro c
  constructor
  · cases c with
    | mk z =>
      intro hz
      rw [Hom.H1_mk, H1.mk_eq_zero_iff] at hz
      obtain ⟨x, hx⟩ := hz
      obtain ⟨y, rfl⟩ := s.surjective x
      obtain ⟨z', hz'⟩ := (s.z1_exact (z - N.coboundary y)).mp (by
        rw [map_sub, Hom.Z1_coboundary, hx, sub_self])
      exact ⟨H1.mk z', by rw [Hom.H1_mk, hz', map_sub, H1.mk_coboundary, sub_zero]⟩
  · rintro ⟨c, rfl⟩
    cases c
    rw [Hom.H1_mk, Hom.H1_mk, s.z1_exact.apply_apply_eq_zero, map_zero]

lemma exists_coboundary_preimage (y : N) (hy : g y ∈ P.invariants) :
    ∃ z, f.Z1 z = N.coboundary y :=
  (s.z1_exact _).mp (by rw [Hom.Z1_coboundary, coboundary_eq_zero_iff]; exact hy)

private lemma mk_eq {y y' : N} {z z' : M.Z1} (h : g y = g y')
    (hz : f.Z1 z = N.coboundary y) (hz' : f.Z1 z' = N.coboundary y') :
    H1.mk z = H1.mk z' := by
  obtain ⟨x, hx⟩ := (s.exact (y - y')).mp (by rw [map_sub, h, sub_self])
  refine (H1.mk_eq_mk_iff _ _).mpr ⟨x, s.z1_injective ?_⟩
  rw [map_sub, Hom.Z1_coboundary, hz, hz', hx, map_sub]

lemma exists_connecting : ∃ δ : P.invariants →ₗ[R] M.H1,
    ∀ (p : P.invariants) (y : N) (_ : g y = p) (z : M.Z1),
      f.Z1 z = N.coboundary y → δ p = H1.mk z := by
  choose y hy using fun p : P.invariants => s.surjective p.val
  choose z hz using fun p =>
    s.exists_coboundary_preimage (y p) (by rw [hy]; exact p.2)
  refine ⟨{ toFun p := H1.mk (z p), map_add' := ?_, map_smul' := ?_ }, ?_⟩

  · intro p q
    rw [← map_add]
    exact s.mk_eq (y' := y p + y q) (by simp [hy]) (hz _) (by simp [hz])
  · intro r p
    rw [RingHom.id_apply, ← map_smul]
    exact s.mk_eq (y' := r • y p) (by simp [hy]) (hz _) (by simp [hz])
  · intro p y' hy' z' hz'
    exact s.mk_eq ((hy p).trans hy'.symm) (hz p) hz'

/-- Connecting map from invariants to H¹. -/
def connecting : P.invariants →ₗ[R] M.H1 :=
  s.exists_connecting.choose

lemma connecting_eq (p : P.invariants) (y : N) (hy : g y = p) (z : M.Z1)
    (hz : f.Z1 z = N.coboundary y) : s.connecting p = H1.mk z :=
  s.exists_connecting.choose_spec p y hy z hz

/-- Every representative of the boundary is obtained by lifting. -/
lemma connecting_eq_iff (p : P.invariants) (z : M.Z1) :
    s.connecting p = H1.mk z ↔ ∃ y, g y = p ∧ f.Z1 z = N.coboundary y := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := s.surjective p.val
    obtain ⟨z', hz'⟩ := s.exists_coboundary_preimage y (by rw [hy]; exact p.2)
    obtain ⟨x, hx⟩ := (H1.mk_eq_mk_iff z z').mp
      (h.symm.trans (s.connecting_eq p y hy z' hz'))
    refine ⟨f x + y, by rw [map_add, s.exact.apply_apply_eq_zero, zero_add, hy], ?_⟩
    rw [map_add, ← Hom.Z1_coboundary, hx, map_sub, hz', sub_add_cancel]
  · rintro ⟨y,hy,hz⟩
    exact s.connecting_eq p y hy z hz

lemma exact_connecting_left : Function.Exact g.invts s.connecting := by
  intro p
  rw [← H1.mk.map_zero, connecting_eq_iff]
  constructor
  · rintro ⟨y, hy, hz⟩
    rw [map_zero, eq_comm, coboundary_eq_zero_iff] at hz
    exact ⟨⟨y, hz⟩, Subtype.ext hy⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, rfl, by rw [map_zero, coboundary_invariants]⟩

lemma exact_connecting_right : Function.Exact s.connecting f.H1 := by
  intro c
  cases c with
  | mk z =>
    rw [Hom.H1_mk, H1.mk_eq_zero_iff]
    constructor
    · rintro ⟨y, hy⟩
      have hy' : g y ∈ P.invariants := (P.coboundary_eq_zero_iff _).mp (by
        rw [← Hom.Z1_coboundary, hy, s.z1_exact.apply_apply_eq_zero])
      exact ⟨⟨_, hy'⟩, s.connecting_eq _ y rfl z hy.symm⟩
    · rintro ⟨p, hp⟩
      obtain ⟨y, -, hy⟩ := (s.connecting_eq_iff p z).mp hp
      exact ⟨y, hy.symm⟩

lemma ab : LeftStrictSES f.ab g.ab :=
  ⟨s.injective, s.inducing, s.exact, s.surjective⟩

variable {G' : Type} [Group G'] [TopologicalSpace G']

lemma res (φ : G' →ₜ* G) : LeftStrictSES (f.res φ) (g.res φ) :=
  ⟨s.injective, s.inducing, s.exact, s.surjective⟩

lemma connecting_ab (p : P.invariants) :
    s.ab.connecting (P.abInv.symm p) = M.abH1.symm (s.connecting p) := by
  obtain ⟨y, hy⟩ := s.surjective p.val
  obtain ⟨z, hz⟩ := s.exists_coboundary_preimage y (by rw [hy]; exact p.2)
  rw [s.connecting_eq p y hy z hz, abH1_symm_mk]
  apply s.ab.connecting_eq _ y hy
  exact Z1.ext fun σ => DFunLike.congr_fun hz σ

lemma connecting_map {M' N' P' : CRep R G'} {f' : M' ⟶ N'} {g' : N' ⟶ P'}
    (t : LeftStrictSES f' g') (φ : G' →ₜ* G)
    (u : M.res φ ⟶ M') (v : N.res φ ⟶ N') (w : P.res φ ⟶ P')
    (hf : f.res φ ≫ v = u ≫ f') (hg : g.res φ ≫ w = v ≫ g') (p : P.invariants) :
    t.connecting (mapInv φ w p) = mapH1 φ u (s.connecting p) := by
  obtain ⟨y, hy⟩ := s.surjective p.val
  obtain ⟨z, hz⟩ := s.exists_coboundary_preimage y (by rw [hy]; exact p.2)
  rw [s.connecting_eq p y hy z hz, mapH1_mk]
  apply t.connecting_eq _ (v y)
  · rw [coe_mapInv, ← hy]
    exact congrArg (fun k => k.hom y) hg.symm
  · rw [← mapZ1_coboundary, ← hz]
    exact Z1.ext fun σ => congrArg (fun k => k.hom (z (φ σ))) hf.symm

lemma connecting_natural {M' N' P' : CRep R G} {f' : M' ⟶ N'} {g' : N' ⟶ P'}
    (t : LeftStrictSES f' g') (u : M ⟶ M') (v : N ⟶ N') (w : P ⟶ P')
    (hf : f ≫ v = u ≫ f') (hg : g ≫ w = v ≫ g') (p : P.invariants) :
    t.connecting (w.invts p) = u.H1 (s.connecting p) :=
  s.connecting_map t (ContinuousMonoidHom.id G) u v w hf hg p

lemma connecting_res (φ : G' →ₜ* G) (p : P.invariants) :
    (s.res φ).connecting (P.restInv φ p) = M.restH1 φ (s.connecting p) :=
  s.connecting_map (s.res φ) φ (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp) p

end LeftStrictSES

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep
