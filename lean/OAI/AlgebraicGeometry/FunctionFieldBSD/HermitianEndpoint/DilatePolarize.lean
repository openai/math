module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Dilation
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Over
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Polarized
import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.High
import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.RegularPull
import OAI.NumberTheory.Transcendence.Geo.Proj.AmpleRel

/-! Two-parameter Serre vanishing on a dilation. -/

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Dilation

variable {k : Type} [Field k] {d : ℕ} (L : Dilation k d)

open BFlag

attribute [local instance] integral projective

attribute [local instance] IsProjective.isProper

open LineBundle ModSh

private lemma bipos {X Y : Scheme.{0}} {K : Y.Line} (pk : K.Polarized)
    (u : X ⟶ Y) (v : X ⟶ L.B) (R : L.B.Line)
    (pol : (u.lineMap K * v.lineMap R).Polarized)
    {M : X.Mod} (h : M.FP) :
    ∃ c : ℤ, ∀ (A : L.B.Line), c ≤ A.degree L.β →
      ∀ n : ℤ, c ≤ n → (M.twist (u.lineMap K ^ n * v.lineMap A)).Acyclic := by
  obtain ⟨B, hB⟩ := IsProjective.exists_isVeryAmple L.β
  have db := hB.polarized.ample.degree_pos L.β L.dim
  obtain ⟨d₀, dd⟩ := exists_acyclic_of_degree L.dim.le L.β
  obtain ⟨a, _, ha⟩ := Y.𝒪.vb_self.fp.exists_regular pk
  obtain ⟨b, _, hb⟩ := h.exists_regular pol
  obtain ⟨C, hC⟩ := hB.polarized.regular_twist_pull pol v 0
  obtain ⟨D, hD⟩ := pk.regular_twist_pull pol u 0
  let t := b + C + D
  refine ⟨max (a + t) (d₀ + t * R.degree L.β), ?_⟩
  intro A hA n hn
  have rc : (R ^ (-t) * A).toMod.Regular B 0 := by
    intro i hi
    rw [← toMod_mul]
    apply dd
    simp only [degree_mul _ L.dim.le, degree_zpow _ L.dim.le, neg_mul]
    have := mul_nonneg hi db.le
    omega
  have rd : (K ^ (n-t)).toMod.Regular K 0 := (ha.line _).mono (by omega)
  have hh := hD _ rd (h.qc.twist _) (hC _ rc h.qc hb) t le_rfl
  rw [twist_twist, twist_twist, map_mul, map_zpow, map_zpow] at hh
  rw [show u.lineMap K ^ n * v.lineMap A =
    ((u.lineMap K * v.lineMap R)^t * u.lineMap K ^ (n-t)) *
      (v.lineMap R ^ (-t) * v.lineMap A) by
        rw [mul_zpow, zpow_sub, zpow_neg]
        rw [mul_right_comm (_ ^ t), mul_left_comm (_ ^ t) (_ ^ n)]
        simp [mul_assoc]]
  exact hh

public theorem acyclic_high {m : ℕ} {M : (L.F.D m).Mod} (h : M.FP) :
    ∃ c : ℤ, ∀ (A : L.B.Line), c ≤ A.degree L.β →
      ∀ n : ℤ, c ≤ n →
        (M.twist (L.F.HD m ^ n * (L.F.ι m ≫ L.π).lineMap A)).Acyclic := by
  obtain ⟨B, hB⟩ := IsProjective.exists_isVeryAmple L.β
  obtain ⟨r, hr⟩ := ((PSpace.isVeryAmple_relO1 Side L.B).isRelAmple.eventually_isAmple
    hB.polarized.ample).exists
  have := (L.over.finite_flat m).1
  have pol := (hr.polarized (prod.fst ≫ L.β)).pull (L.F.onLine L.π m)
  rw [PSpace.relO1, map_mul, ← map_pow,
    ← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap,
    ← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap, onLine_fst, onLine, prod.lift_snd] at pol
  have pk := (PSpace.isAmple_O1 Side).polarized
    (terminal.from _ ≫ (terminalIsTerminal.uniqueUpToIso specZIsTerminal).hom)
  obtain ⟨c, hc⟩ := L.bipos pk _ _ _ pol h
  refine ⟨c, fun A hA n hn => (hc A hA n hn).of_equiv (M.twistIso ?_)⟩
  exact ((L.F.generatesD m).hom_lineMap.zpow _).mul (by rfl)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Dilation
