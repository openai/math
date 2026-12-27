module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.LogRank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Plot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.RankDecay

/-!
# Rank completeness of the Banach endomorphism log ring
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban

open CategoryTheory BSD.Log

universe u
variable {P : Probe.{u}} [P.Saturated] {𝕜 : Type} [RCLike 𝕜]

theorem complete (W : Ban 𝕜 P) (h : W.Finite) (hd : W.dim = 1) :
    Complete (archPlot W) (logRank W h hd) := by
  intro I b x hx low
  simp_rw [logRank_scalar] at low ⊢
  obtain ⟨y,hy,_,lim⟩ := ScaledWeight.exists_limit_rank (fun _ : I => arrowRank)
    (fun _ => costRank h)
    (v := b.v) (T := b.T) (w := 0)
    (F := fun i n => (x (i,n)).asHom) hx low
  exact ⟨y,hy,lim⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban
