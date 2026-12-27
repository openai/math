module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Plot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.EvalRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Limit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.RankDecay
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic

/-!
# Log completeness on the lattice rings

Uses rank summation and scaled archimedean weight summation.
-/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal

namespace BSD.P3.Vol

open Probe Probe.RAb


open Filter Topology _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

namespace Lat

variable {P : Probe.{u}} [P.Saturated]
variable {I : Type} {X Y : I → Lat P} {b : Budget I}

theorem bump_u_poly (b : Budget I) :
    Poly (fun p : I × ℕ ↦ |b.u p.1| + p.2) b.bump.u := by
  let v (p : I × ℕ) := |b.u p.1| + p.2
  refine ((Poly.refl v).mul ((Poly.const _ 1).add (Poly.refl v))).of_le' ?_
  rintro ⟨i,n⟩
  have s : scale (b.T i) ≤ b.u i :=
    le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (abs_nonneg _))
  have eq : b.bump.u (i,n) = b.u i + scale (b.T i) * n := by
    simp [Budget.u, Budget.bump, abs_of_nonneg (by positivity : 0 ≤ |b.v i| + n)]
    ring
  have u0 := le_trans (zero_le_one.trans (one_le_scale _)) s
  dsimp [v]
  rw [eq, abs_of_nonneg (by positivity), abs_of_nonneg u0,
    mul_add, mul_one]
  gcongr <;> linarith

theorem ScaledTame.exists_limit_rank {F : ∀ i, ℕ → (X i ⟶ Y i)}
    (h : ScaledTame b.bump (fun p ↦ F p.1 p.2))
    (low : ∀ i n, (F i (n+1) - F i n).rank ≤ Real.exp (-scale (b.T i) * n)) :
    ∃ f, ScaledTame b f ∧
      (∀ i, Tendsto (fun n ↦ (F i n - f i).rank) atTop (𝓝 0)) ∧
      ∀ i, (∀ n, (F i n).Integral) → (f i).Integral := by
  obtain ⟨g, w, lim, klim⟩ := ScaledWeight.exists_limit_rank (fun _ ↦ Ban.arrowRank)
    (fun i ↦ Ban.costRank (X i).finite) (F := fun i n ↦ (F i n).arch)
    (v := b.v) (T := b.T) (w := fun _ ↦ 0) h.weight low
  have low' : StretchedSeq b.u
      (fun p ↦ ENNReal.ofReal (F p.1 (p.2 + 1) - F p.1 p.2).rank) := by
    refine (Stretched.exp _ _).of_le (fun p ↦ ENNReal.ofReal_le_ofReal ((low p.1 p.2).trans ?_))
    rw [Real.exp_le_exp, neg_mul, neg_le_neg_iff]
    exact le_mul_of_one_le_left (by positivity) (one_le_scale _)
  obtain ⟨f, d, e⟩ := (h.denom.mono (bump_u_poly b)).exists_limit low' lim
  rw [← funext e] at lim klim w
  exact ⟨f, ⟨w, d⟩, klim, fun i hi ↦ integral_of_arch_limit (lim i) (.of_forall hi)⟩

variable (W : Lat P)

theorem complete_plot (hd : W.dim = 1) : Complete W.plot (W.logRank hd) := by
  intro I b x hx low
  rw [plot_tame_iff] at hx
  simp only [logRank_scalar, map_sub] at low
  obtain ⟨f, hf, lim, _⟩ := ScaledTame.exists_limit_rank
    (F := fun i n ↦ (W.act (x (i,n))).coeHom) hx low
  refine ⟨fun i ↦ W.mkΛ (f i) (hf.tame.single i), ?_, ?_⟩
  · simpa [plot_tame_iff]
  · simpa [logRank_scalar]

theorem complete_plotA (hd : W.dim = 1) : Complete W.plotA (W.logRankA hd) := by
  intro I b x hx low
  rw [plotA_tame_iff] at hx
  simp only [logRankA_scalar, map_sub] at low
  obtain ⟨f, hf, lim, integral⟩ := ScaledTame.exists_limit_rank
    (F := fun i n ↦ (W.actA (x (i,n))).coeHom) hx low
  refine ⟨fun i ↦ W.mkA (f i) (hf.tame.single i) (integral i (fun _ ↦ integral_actA _ _)), ?_, ?_⟩
  · simpa [plotA_tame_iff]
  · simpa [logRankA_scalar]

end Lat
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
