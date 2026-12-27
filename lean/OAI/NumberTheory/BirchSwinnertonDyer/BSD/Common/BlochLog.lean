module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.BlochPower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.LogNormCompat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Gm.GmUnit

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

namespace Biext
variable {K : Type} [Field K] {F L : Type} [NormedField F] [NormedField L]
  {A B : GS K} [A.IsAV] [B.IsAV] {ι : Type} [Finite ι]
  (P : Biext A B) (q : ι → B.pts K) (f : K →+* F)

/-- Toric logs of a Bloch point, the log norms of the frame components. -/
def blochLog : (P.bloch q).pt f →+ (ι → ℝ) :=
  AddMonoidHom.mk' (fun x i => P.logNorm f (x.frame i))
    (fun x y => funext fun i => (P.logNorm_h_add f ((x.snd i).trans (y.snd i).symm)))

theorem blochLog_apply (x i) : P.blochLog q f x i = P.logNorm f (x.frame i) := rfl

@[simp] theorem blochLog_incl (t i) :
    P.blochLog q f ((P.blochIncl q).app f t) i =
      Real.log ‖(GS.Gm.unit (t i) : F)‖ := by
  rw [blochLog_apply,blochIncl_frame,logNorm_smul,logNorm_h_zero,add_zero]
  rfl

@[simp] theorem blochLog_power (n : ℕ) (x) :
    P.blochLog (n • q) f ((P.blochPower q n).app f x) = n • P.blochLog q f x := by
  funext i
  simp [blochLog_apply]

theorem blochLog_map {f : K →+* F} {g : K →+* L}
    (i : F →+* L) (e : i.comp f = g) (hi : ∀ a, ‖i a‖ = ‖a‖) (x) :
    P.blochLog q g ((P.bloch q).map i e x) = P.blochLog q f x :=
  funext fun _ => P.logNorm_map i e hi _

end Biext

namespace AV
variable {K : Type} [Field K] {F : Type} [NormedField F]
  {ι : Type} [Finite ι]
  (A : AV K) (q : ι → A.dual.pts K) (f : K →+* F)

abbrev blochLog : (A.bloch q).pt f →+ (ι → ℝ) := A.poincare.blochLog q f

end AV
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
