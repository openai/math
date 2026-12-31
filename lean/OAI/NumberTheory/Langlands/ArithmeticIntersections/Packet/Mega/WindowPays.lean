module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Window
public import OAI.NumberTheory.Langlands.CutPays
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Neutral.ArrayNeutral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.HeightExcess

/-! # Hub windows and gauge payments -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega

open Arith

variable {R : Arith} {W : Wires R} (M : Mega W) [M.Quality]

private theorem bonus {v : M.S.Place} (s : Specialization v) [s.Good] (a b : ℝ)
    {d : Mat} (p q : M.space.pred d) :
    (M.window s a b).bonus p q =
      s.excess a b (M.hub.array d)
        (M.hub.arrayCut d (M.rep p)) (M.hub.arrayCut d (M.rep q)) := by
  unfold RankPP.Window.bonus Specialization.excess
  rw [Obs.len, window_scale, ← M.quality.len_rep, M.rep.app_inf]
  rfl

variable {M}

theorem Realizes.window_pays {g : M.space.Gauge} (h : M.Realizes g)
    {ι : Type*} [Fintype ι] {v : ι → M.S.Place}
    (hv : Pairwise (fun i j => (v i).Coprime (v j)))
    (s : ∀ i, Specialization (v i)) [∀ i, (s i).Good] (a b : ι → ℝ) :
    g.Pays (fun i => (v i).weight) (fun i => M.window (s i) (a i) (b i)) := by
  intro d p q
  simp only [bonus, ← h.rep, M.rep.app_inf, M.rep.app_sup]
  exact (M.quality.neutral.array d).height_pays hv s Finset.univ a b
    (M.hub.arrayCut d (M.rep p)) (M.hub.arrayCut d (M.rep q))

theorem Realizes.window_pay {g : M.space.Gauge} (h : M.Realizes g)
    {v : M.S.Place} (s : Specialization v) [s.Good] (a b : ℝ) :
    g.Pays (fun _ : Unit => v.weight) (fun _ => M.window s a b) :=
  h.window_pays (fun i j hij => (hij (Subsingleton.elim i j)).elim)
    (fun _ => s) (fun _ => a) (fun _ => b)

theorem Realizes.window_flatExact {g : M.space.Gauge} (h : M.Realizes g)
    {v : M.S.Place} (s : Specialization v) [s.Good] (a b : ℝ) :
    (M.window s a b).FlatExact g :=
  RawPP.Height.Pays.flatExact (h.window_pay s a b) (fun _ => v.weight_pos.le) (i := ()) v.weight_pos

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega
