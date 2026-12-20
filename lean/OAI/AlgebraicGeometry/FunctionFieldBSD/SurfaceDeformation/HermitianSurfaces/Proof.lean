module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.HermitianSurfaces.Chern
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.HermitianSurfaces.Lattice


open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Deformation

public instance [Spectral] [Fld.Generic] [EtHomotopy]
    [OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.Finiteness] : Hermitian where
  exists_sheet k _ _ _ p _ _ e pos := by
    have hq : 1 < p^e := one_lt_pow₀ (Fact.out : p.Prime).one_lt pos.ne'
    have hd : ((p^e+1 : ℕ) : k) ≠ 0 := by simp [pos.ne']
    obtain ⟨S,h⟩ := Fermat.sheet (by omega) hd
    have sm : Smooth S.s := (Fermat.ofSheet S h).smooth hd
    refine ⟨S, Fermat.poly k (p^e+1), Fermat.book (by omega), h, sm,
      (Fermat.ofSheet S h).smooth_D hd, fun ℓ prime ne => ?_⟩
    have : Fact ℓ.Prime := ⟨prime⟩
    have hl : (ℓ : k) ≠ 0 := CharP.cast_ne_zero_of_ne_of_prime k prime (Ne.symm ne)
    have : IsProper S.s := S.cover.proper
    exact Fermat.lattice S (Mu.FiniteCoh.of_proper S.s hl) fun t =>
      Fermat.c1 (by rw [Nat.cast_pow]; exact pow_ne_zero t hl) hq S h

end OAI.AlgebraicGeometry.FunctionFieldBSD.Deformation
