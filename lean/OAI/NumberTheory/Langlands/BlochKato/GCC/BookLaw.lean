module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Inputs
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Inflation
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Ze.Standard
import OAI.NumberTheory.Langlands.ParamRestriction
import OAI.NumberTheory.Langlands.UnitaryCore
import OAI.NumberTheory.Langlands.FRep.Char
import OAI.NumberTheory.Langlands.Param.FactorMap

/-! # Analytic assertions via P6 -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC

open Analysis.Langlands

variable
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {G : Type} [Group G] [TopologicalSpace G] [GalCompact G]
  {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}

open scoped Classical
open GlobalLanglandsGroup

variable (c : Cover K G)
  {Y : Param (KF G e)}
  {E : URep.Class (ZF K e)}

private lemma mult_table (hs : Y.Simple) (h : E.toParam = Y.dual.comp (c.proj e))
    (t : ℝ) : E.timeMult t = if Y = 1 ∧ t = 0 then 1 else 0 := by
  have hes : E.rep.Simple := by
    change E.Simple
    rw [← E.simple_toParam, h, Param.simple_comp_of_denseRange _ _ (c.proj_surjective e).denseRange]
    rwa [Param.simple_dual]
  have he : E.rep.char = fun g => Y.dual.char (c.proj e g) := by
    exact congrArg Param.char h
  let χ := (timeChar t).comp (ContinuousMonoidHom.fst (Multiplicative ℝ) (KF K e))
  let L := FRep.line χ.toMonoidHom
  have hs' : L.Simple := FRep.simple_line _
  change L.homDim E.rep = _
  split
  · rename_i hh
    have hi : L.Iso E.rep := hs'.iso_iff_char_eq.mpr (by funext g; rw [he]; simp [L, χ, hh.1, hh.2])
    exact (hi.homDim (.refl _)).trans hes.homDim_self
  · rename_i hh
    apply hs'.homDim_zero hes
    rw [hs'.iso_iff_char_eq, he]
    intro hchar
    have H (g : ZF K e) : timeChar t g.1 = Y.dual.char (c.proj e g) := by
      simpa [L, χ] using congrFun hchar g
    have ht : t = 0 := by
      apply timeChar_injective
      ext x
      simp only [timeChar_zero_apply]
      have h0 := H 1
      rw [map_one, Prod.fst_one, map_one] at h0
      have : c.proj e (x,1) = 1 := map_one (c.map e)
      exact (H (x,1)).trans ((congrArg _ this).trans h0.symm)
    apply hh
    refine ⟨?_, ht⟩
    have : Y.dual = 1 := by
      ext g
      obtain ⟨x,rfl⟩ := c.proj_surjective e g
      rw [← H, ht]
      simp
    simpa using congrArg Param.dual this

lemma bookLaw_of_ze [Stabilizers K] [FullLocal K]
    {D : EulerData F} {ε : ℂˣ} (ze : ZeLaw D ε E)
    (hs : Y.Simple) (h : E.toParam = Y.dual.comp (c.proj e)) :
    BookLaw Y D := by
  obtain ⟨m, hm⟩ := ze.exists_spectrum
  have po (s : ℂ) := congrFun (ze.divisor m hm) s
  simp only [EulerData.signedSpectrum, mult_table c hs h] at po
  have cl : clearing E.timeMult = (linearFactor 0 * linearFactor 1) ^
      (if Y = 1 then 1 else 0 : ℕ) := by
    rw [clearing, finprod_eq_single _ (0 : ℝ)]
    · simp [mult_table c hs h]
    · intro t ht
      simp [mult_table c hs h, ht]
  refine ⟨ze.continuation, fun h => ?_, fun h => ?_, fun s => ?_, fun s => ?_, ze.rh⟩
  · simpa only [cl, ite_eq_left h, pow_one] using ze.cleared
  · simpa only [cl, ite_eq_right h, pow_zero, one_mul] using ze.cleared
  · rw [po]
    constructor
    · split_ifs <;> try omega
      rename_i hre hy
      have : s.im = 0 := neg_eq_zero.mp hy.2
      intro
      exact ⟨hy.1, hre.imp (fun h => Complex.ext h this) (fun h => Complex.ext h this)⟩
    · rintro ⟨hy, rfl|rfl⟩ <;> norm_num [hy]
  · rw [po]; split_ifs <;> omega

end OAI.NumberTheory.Langlands.BlochKato.GCC
