module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Web.Cast.Kit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.LogRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ExactRank

/-! The rank approximation upgrade. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion
open _root_.CategoryTheory CategoryTheory P3.Vol Ban Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {P : Probe.{0}} [P.Saturated]
variable {I K D : Type} {W : Ban ℝ P}
variable {A : Base W I} {X Y Z : A.FCat D}

namespace Web

lemma rk_pi_le (h : W.Finite) {m n : Log.Shape} (a : Matrix m n (End W)) :
    rk (matrixPi a) ≤ ENNReal.ofReal (evalMatRank (RingHom.id (End W)) a) := by
  let ρ := RingHom.id (End W)
  let f : Raw.free (End W) n ⟶ Raw.free (End W) m :=
    Raw.hom a (Matrix.mul_one _) (Matrix.one_mul _)
  have eq := evalMatRank_matrix ρ h f
  change evalMatRank ρ a = _ at eq
  rw [eq, arrowRank, ← rk_toReal_eq_dim_image (finite_evalRaw ρ h _),
    ENNReal.ofReal_toReal]
  · have e : descPi (evalIncl ρ _) ≫ (evalRaw ρ).map f ≫ liftPi (evalProj ρ _) =
        matrixPi a := by
      rw [eq_matrixPi_iff]
      intro i j
      erw [Category.assoc, Category.assoc, ι_descPi_assoc,liftPi_π]
      exact evalIncl_map_proj ρ f j i
    rw [← e]
    exact (rk_comp_le_right ..).trans (rk_comp_le_left ..)
  · exact ne_top_of_le_ne_top (finite_evalRaw _ h _).rank_ne_top (rk_le_source _)

lemma Cast.thorough {G : Web P D} (d : G.Cast W) (h : W.Finite) :
    d.kit.Thorough (fun {_ _} => evalMatRank (RingHom.id (End W))) where
  raw {_ A X Y a b} f B r hpoly hprec hstrict g heq J c hc hr := by
    obtain ⟨x, -, hx⟩ := d.speaks a
    obtain ⟨y, -, hy⟩ := d.speaks b
    have hg := ((hx.pull r).square_iff (hy.pull r) ..).mp heq
    have hh : rate B = (rate A).pull Prod.fst := by
      unfold rate
      rw [hprec,hstrict]
      rfl
    rw [hh] at hg
    apply (hx.square_iff hy ..).mpr
    exact Quiet.rank_approx (run f) x y hpoly (run g) hg J hc (fun i k z => by
      erw [run, run, ← matrixPi_sub]
      exact (rk_pi_le h _).trans (ENNReal.ofReal_le_ofReal
        (by rw [neg_sub]; exact hr i k z)))

end Web
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion
