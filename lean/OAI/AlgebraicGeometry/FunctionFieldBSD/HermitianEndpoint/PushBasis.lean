module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.Frob
public import OAI.NumberTheory.Transcendence.Geo.ModSh.VB
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.PanelCorner
public import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.PushRank
import OAI.NumberTheory.Transcendence.Geo.Scheme.StalkInstances
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.PushBC
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Pull
import OAI.AlgebraicGeometry.FunctionFieldBSD.RelativeFrobenius.Smooth

/-!
# Frobenius push at the marks

By the smooth calculation on neighborhoods of the marks; the panel
and its boundary curve need not be globally smooth.
-/

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Panel

variable {k : Type} [Field k] {d : ℕ} (P : Panel k d)

open Scheme

variable [PerfectField k]

public lemma smoothAt_pointD (b : BFlag.Mark d) :
    (P.πD 1).SmoothAt (P.pointD zero_lt_one b) := by
  have := P.integral_D
  have := LocallyOfFiniteType.isLocallyNoetherian (P.πD 1)
  rw [Hom.smoothAt_iff_regular]
  let A := (P.D 1).Os (P.pointD zero_lt_one b)
  have : IsPrincipalIdealRing A :=
    ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain A).out 1 5).mpr
      (show (IsLocalRing.maximalIdeal A).IsPrincipal from ⟨⟨_, P.maximalIdeal_D b⟩⟩)
  change IsRegularLocalRing A
  infer_instance

open Function

private lemma basis_of_bijective {R S M N I : Type} [CommRing R] [CommRing S]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module S N] {f : R →+* S}
    (hf : Bijective f) (u : M →ₛₗ[f] N) (hu : Bijective u) (b : Module.Basis I S N) :
    Nonempty (Module.Basis I R M) := by
  let e := RingEquiv.ofBijective f hf
  let := Module.compHom N f
  let v : M →ₗ[R] N := { u with map_smul' := u.map_smul' }
  refine ⟨(b.mapCoeffs e.symm ?_).map (LinearEquiv.ofBijective v hu).symm⟩
  intro c n
  change e (e.symm c) • n = _
  rw [RingEquiv.apply_symm_apply]

variable [Fact (ringChar k).Prime]
local notation "p" => ringChar k

public lemma basis_iterateFrobenius {X : Scheme.{0}} (f : X ⟶ Sp k)
    [LocallyOfFiniteType f] {x : X} (hf : f.SmoothAt x)
    {M : X.Mod} {r : ℕ} (hM : M.VBOfRank r) (q : ℕ) :
    Nonempty (Module.Basis (Fin ((p ^ q) ^ f.rdim x * r)) (X.Os x)
      (M.fwd (X.iterateFrobenius p (f.charP p) q) x)) := by
  obtain ⟨U, hx, hU⟩ := hf.nhds
  have := LocallyOfFiniteType.isLocallyNoetherian f
  let y : U.toScheme := ⟨x, hx⟩
  have hdim : (U.ι ≫ f).rdim y = f.rdim x := by
    rw [(U.ι.smoothAt y).rdim_comp hf, (U.ι.etaleAt y).rdim, zero_add]
    rfl
  let F := X.iterateFrobenius p (f.charP p) q
  have : IsFinite F := f.iterateFrobenius_finite ..
  let G := U.toScheme.iterateFrobenius p ((U.ι ≫ f).charP p) q
  have : IsFinite G := (U.ι ≫ f).iterateFrobenius_finite ..
  have : Flat G := (U.ι ≫ f).iterateFrobenius_flat ..
  let e : ((M.fwd F).pb U.ι).Equiv ((M.pb U.ι).fwd G) :=
    ModSh.pbFwd (U.ι.isPullback_iterateFrobenius p (f.charP p) q).flip hM.vb.fp.qc
  apply basis_of_bijective (U.ι.bijective_mapOs y) ((M.fwd F).unit U.ι y)
    (((ModSh.Map.isBC_iff_bijective _ U.ι.bijective_mapOs).mp ((M.fwd F).isBC_unit U.ι)) y)
  refine Module.Basis.map ?_ (e y).symm
  have m := hM.pb U.ι
  have t := m.vb.fwd G y
  have := t.free
  have := t.finite
  have (z : U.toScheme) : Nontrivial (U.toScheme.𝒪.stalk z) :=
    inferInstanceAs (Nontrivial (U.toScheme.Os z))
  refine Module.finBasisOfFinrankEq (U.toScheme.𝒪.stalk y) (((M.pb U.ι).fwd G).stalk y) ?_
  rw [m.vb.finrank_fwd G y (fun z _ => m.finrank z),
    (U.ι ≫ f).iterateFrobenius_finrank, hdim]

public lemma basis_iterateFrobenius_pointD
    {M : (P.D 1).Mod} {r : ℕ} (hM : M.VBOfRank r) (q : ℕ) (b : BFlag.Mark d) :
    let x := P.pointD zero_lt_one b
    Nonempty (Module.Basis (Fin (r * p ^ q)) ((P.D 1).Os x)
      (M.fwd ((P.D 1).iterateFrobenius p ((P.πD 1).charP p) q) x)) := by
  have := P.integral_D
  have h := P.smoothAt_pointD b
  have t := h.rdim_eq_of_irreducible
  rw [Scheme.topologicalKrullDim_eq, P.surface.dim_D] at t
  have u : (P.πD 1).rdim (P.pointD zero_lt_one b) = 1 := by exact_mod_cast t
  have v := basis_iterateFrobenius (P.πD 1) h hM q
  rw [u, pow_one, mul_comm] at v
  exact v

end OAI.AlgebraicGeometry.FunctionFieldBSD.Panel
