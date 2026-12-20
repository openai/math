module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.BoundedGerbeExponent.Exponent
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceTate.Exclusion
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Bridge
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Frobenius
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.GenericClass
public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Coord

/-!
# Exponent bound implies arithmetic exclusion

Here we apply the geometric bound with the fixed compression degree
provided by the deformation theorem & carrier argument.
The possible scalar loss in passing from input classes to carriers
is fixed (independent of the coefficient exponent), hence harmless.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Synthesis

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

variable {k : Type} [Field k] [IsAlgClosed k] {d : ℕ}


open Scheme SurfaceTate

variable {q n : ℕ}

section

variable [Fld.Generic]

variable (B : Board k d q)

private lemma br_kill (L : B.Level)
    {z : KummerRoot.On L.N B.X} {u : ℕ} {v}
    (h : L.g.HasPairClass (P := B.F.pair) z (u • v))
    {x : ℤ} (he : ¬ L.Bad x) :
    (x.natAbs * u) • absBr z v = 0 := by
  have : Smooth B.sch.π := B.smooth_X
  have hb := br_zero_generic B.sch (h.zpow x).hasClass L.nz (not_not.mp he)
  rw [map_zsmul, map_nsmul, map_zsmul, map_nsmul] at hb
  rw [mul_smul]
  change x • (u • absBr z v) = 0 at hb
  rcases x.natAbs_eq with e|e <;> rw [e] at hb <;> simpa using hb

variable [Carrier.Compression] [Fact (ringChar k).Prime]

private lemma bound_of_exponent {ℓ : ℕ} [Fact ℓ.Prime] (hne : ℓ ≠ ringChar k)
    (hex : BoundedExponent B)
    (D : DeformationData B.toPanel) (hD : ∀ t : ℕ, D.Sufficient (ℓ ^ t))
    (f : B.F.pair.Hom B.F.pair) (hf : f.map = B.Q.hom) :
    Bound B.π ℓ q f := by
  obtain ⟨A,ha⟩ := Carrier.Compression.compress B.toPanel D
  obtain ⟨R,hR⟩ := hex A
  refine ⟨R * D.scalar, fun t z v hv he ↦ ?_⟩
  have hp : (ringChar k).Prime := Fact.out
  have hl : ℓ.Prime := Fact.out
  have co := Nat.Coprime.pow_right t ((Nat.coprime_primes hp hl).mpr hne.symm)
  have nz : ((ℓ ^ t : ℕ) : k) ≠ 0 :=
    (ringChar.spec ..).not.mpr (hp.coprime_iff_not_dvd.mp co)
  obtain ⟨g,r,G,hg,hr,ch,cmp⟩ := ha (pow_pos hl.pos _) co (hD t) z v hv
  have h := hg.pull f
  rw [← KummerRoot.pull_comp, hf, B.Q_over, map_nsmul, he, smul_comm D.scalar q] at h
  have h := (hg.pow q).div h
  rw [sub_self] at h
  obtain ⟨c,curv,cn,cD⟩ := h.of_zero
  let L : B.Level := ⟨_, nz, g, hg.killed, hg.boundary _ (fun _ ↦ id), c, cn, cD _ (fun _ ↦ id), curv⟩
  obtain ⟨x,hx,bx,ex⟩ := hR L r hr G ch cmp fun m ↦ hg.boundary (B.ι m) (by
    rintro _ ⟨p,rfl⟩
    rw [B.F.boundary_iff]
    intro hu
    apply (B.F.reg_x.thick m).nonunit p
    rw [Pi.pow_apply]; exact hu.pow _)
  exact ⟨_, Nat.mul_pos (Int.natAbs_pos.mpr hx) D.pos, Nat.mul_le_mul_right _ bx,
    br_kill B L (v := v) (z := z.pull B.π) hg ex⟩

end

theorem exclusion_of_boundedExponent
    [Fld.Generic] [Carrier.Compression] [GeometricDeformation]
    (hex : ∀ {k : Type} [Field k] [IsAlgClosed k] [Fact (ringChar k).Prime]
      {d q : ℕ} (B : Board k d q), BoundedExponent B) : Exclusion where
  bound {k} _ _ _ p _ _ Y _ _ _ dim ℓ _ ne := by
    obtain ⟨d,P,g,hg,hiso,hs,hs',hm⟩ := GeometricDeformation.move p Y dim
    refine ⟨P.sch, P.schD 1, ⟨g, hg⟩, ⟨P.ι 1, rfl⟩,
      inferInstanceAs (IsClosedImmersion (P.ι 1)),
      P.projective, hs, P.integral, P.surface.dim, hiso, hs', P.integral_D, P.surface.dim_D, ?_⟩
    obtain ⟨D,hD⟩ := hm ℓ Fact.out ne
    have : Fact (ringChar k).Prime := by rw [ringChar.eq k p]; infer_instance
    filter_upwards [P.high_board p hs'] with n hn
    obtain ⟨B,rfl,hB⟩ := hn
    intro f hf
    exact bound_of_exponent B (by rwa [ringChar.eq k p]) (hex B) D hD f (hf.trans hB.symm)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Synthesis
