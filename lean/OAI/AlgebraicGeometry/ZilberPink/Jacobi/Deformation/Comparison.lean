module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Deformation.Interior
import OAI.AlgebraicGeometry.ZilberPink.Tangent.Diagram
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Deformation.Diagram

/-!
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence AG PeriodBounds.MarkedSystems

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {ι : Type} (W : AffineChart E) (z : ι → W.A) (b : Finset ι) (rate : ι → ℕ)

open Transport

variable {W z b rate} {S : AffineChart E} {κ : Type}
  (D : Delta W z b rate) (σ : Hom S.H D.R.H)
  (V : AffineChart.Away W (∏ i ∈ b, z i))

open Tangent

variable {D σ} {B : CurveInduction S.H} {n : ℕ} (p : ThickeningBase D σ B n)

namespace ThickeningBase

lemma branch_exists : ∃ f, D.star.loc.comp f = p.k.comp B.star.loc :=
  D.star.factor _ (by
    change IsUnit (B.star.loc.ψ (p.k.ψ D.t))
    rw [p.time,map_pow]
    exact B.star.unit.pow n)

def branch : Hom B.star.U.H D.star.U.H := p.branch_exists.choose

lemma branch_eq : D.star.loc.comp p.branch = p.k.comp B.star.loc :=
  p.branch_exists.choose_spec

def tap := (D.proj V).comp p.branch

lemma tap_eq :
    V.loc.comp (p.tap V) = D.v.comp (p.k.comp B.star.loc) := by
  rw [tap, ← Hom.comp_assoc, D.loc_proj, Hom.comp_assoc, p.branch_eq]

end ThickeningBase

variable {M U : Hall} (e : Edge M.A U.A) (g : Hom M S.H)

structure Port (D : Delta W z b rate) (σ : Hom S.H D.R.H) (V : AffineChart.Away W (∏ i ∈ b, z i))
    (e : Edge M.A U.A) (g : Hom M S.H) (j : Hom U V.U.H) (n : ℕ) where
  pos : 0 < n
  ambient : D.R.A →+* e.A
  k : Hom U D.star.U.H
  power : ambient D.t = e.t ^ n
  face : g.ψ.comp σ.ψ = e.base.comp ambient
  loc : k.ψ.comp D.star.loc.ψ = e.loc.comp ambient
  proj : (D.proj V).comp k = j

def Port.sq [Finite ι] {V e g} {j : Hom U _} (u : Port D σ V (M := M) e g j n)
    (h : σ.ψ D.t = 0) : e.Square (D.edge σ h) :=
  ⟨u.ambient,g.ψ,u.k.ψ,n,u.pos,u.power,u.face,u.loc⟩

private lemma port (n : ℕ) (pos : 0 < n) (j : Hom U V.U.H)
    (a : D.R.A →+* e.A)
    (pow : a D.t = e.t ^ n)
    (face : g.ψ.comp σ.ψ = e.base.comp a)
    (proj : ∀ y, e.loc (a (D.v.ψ y)) = j.ψ (V.loc.ψ y)) :
    Nonempty (Port D σ V e g j n) := by
  let f := V.loc.comp j
  let r : Hom U D.R.H := ⟨e.loc.comp a,j.le,fun x => by
    change e.loc (a (algebraMap E D.R.A x)) = _
    rw [← D.core.v.commutes]
    exact (proj _).trans (f.comm x)⟩
  obtain ⟨k,h⟩ := D.star.factor r (by
    change IsUnit (e.loc (a D.t))
    rw [pow,map_pow]
    exact e.loc_unit.pow _)
  refine ⟨⟨pos,a,k,pow,face,congrArg Hom.ψ h,V.hom_inj ?_⟩⟩
  rw [← Hom.comp_assoc,D.loc_proj,Hom.comp_assoc,h]
  exact Hom.ext (RingHom.ext proj)

lemma ThickeningBase.toPort (pos : 0 < n)
    (f : Hom U B.star.U.H) (a : B.Y.A →+* e.A)
    (onOpen : f.ψ.comp B.star.loc.ψ = e.loc.comp a)
    (onFace : g.ψ = (e.base.comp a).comp B.x.ψ)
    (d : e.A) (unit : IsUnit d) (one : e.base d = 1)
    (coord : e.t = a B.t * d) :
    Nonempty (Port D σ V e g ((p.tap V).comp f) n) := by
  obtain ⟨q,v,t,h⟩ := D.adjust (a.comp p.k.ψ) (unit.pow n) e.base (by simp [one])
  have zero := e.zero
  rw [coord,map_mul,one,mul_one] at zero
  refine port _ _ _ _ pos _ q ?_ ?_ ?_
  · rw [t,coord,RingHom.comp_apply,p.time,map_pow,mul_pow]
  · rw [onFace]
    exact RingHom.ext fun y => ((h y).trans (p.center (e.base.comp a) zero y)).symm
  · intro y
    rw [v]
    exact ((RingHom.congr_fun onOpen _).symm.trans
      (congrArg f.ψ (RingHom.congr_fun (congrArg Hom.ψ (p.tap_eq V)) y).symm))

end OAI.AlgebraicGeometry.ZilberPink.Jacobi
