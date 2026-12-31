module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Sky.Stage.WeftLimit
import OAI.NumberTheory.Langlands.BlochKato.Eye.Readings
import OAI.NumberTheory.Langlands.CAT0Ray

/-!
# Stitching solar distances on a pane

By prismaticity they ignore the extra arrays, and by convexity we
can sandwich their variable-temperature readings between fixed ones.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR.Sky.Stage

open Analysis.Langlands

open EN Lab _root_.Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {n m : ℕ} {B : Movie K n m} {S : Roll K}
    {T : Screen B S} {o : Bool} {Y : Sky T}
    {D : Deck} (s : Y.Stage o D) (N : ℕ → ℕ+)

private lemma mono {Ω : Type} {X : Geo finiteKit} [IsCone X] [MeasurableSpace Ω]
    {μ : Measure Ω} {A : Lab finiteKit} {e : Eye X Ω} (h : e.Law μ)
    (x y : State X A) (ω : Ω) {u v} (hu : 0 < u) (le : u ≤ v) :
    e.δ x y u ω / u ≤ e.δ x y v ω / v := by
  rw [h.δ_eq,h.δ_eq]
  have l := h.law ω
  obtain ⟨F⟩ := l.exists_image A
  simpa only [l.dir_ray F _ hu.le,l.dir_ray F _ (hu.le.trans le),F.dist_pt]
    using (F.dir x).ratio_mono (F.dir y) (F.pt 0) hu le

variable {f g : Age T.music.G}

theorem sun (hf : T.music.Tile f) (h : Y.Ready)
    (hg : Continuous g) (gp : ∀ z, 0 < f z → 0 < g z)
    (x y : D.X) (u : ∀ w z, Y.Sees w z → s.Sunny w x y) :
    (s.pane N hf).Preserves g x y := by
  intro w hw
  let R (p : Σ i : ℕ × T.I, TimeGroup (T.Gr i.2)) (b : ℝ) :=
    (T.view o p.1.2).rel.δ (Y.rep p.1 (s.asPoint x)) (Y.rep p.1 (s.asPoint y)) b p.2 / b
  have t (b : ℝ) (bpos : 0 < b) :
      Tendsto (fun p => R p b) w.U.f (𝓝 (dist x y)) := by
    have i := (u _ _ (s.sees N hw) b bpos).div_const b
    rw [mul_div_cancel_left₀ _ bpos.ne'] at i
    exact i
  have m p {a b} (ha : 0 < a) (hab : a ≤ b) : R p a ≤ R p b := by
    let := ((h.arena 0).sound o p.1.2).cone
    exact mono ((h.arena 0).rel o p.1.2).1 _ _ _ ha hab
  have t' : Tendsto (fun p => R p (g (T.blur _ p.2))) w.U.f (𝓝 (dist x y)) := by
    have b := gp _ w.pos
    have a := ((hg.tendsto _).comp (s.sees N hw)).eventually
      (Ioo_mem_nhds (half_lt_self b) (lt_add_one _))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (t _ (half_pos b)) (t _ (b.trans (lt_add_one _)))
      (a.mono fun _ ha => m _ (half_pos b) ha.1.le)
      (a.mono fun _ ha => m _ ((half_pos b).trans ha.1) ha.2.le)
  refine t'.congr' (Eventually.of_forall ?_)
  rintro ⟨i,z⟩
  let := ((h.arena 0).sound o i.2).cone
  have l := (h.arena 0).rel o i.2
  apply Eq.symm
  change 1 * (T.view o i.2).rel.δ _ _ _ z / _ = _
  rw [one_mul]
  exact congrArg (· / _) (l.1.δ_prism l.2 _ _ _ _ _)

end OAI.NumberTheory.Langlands.BlochKato.SR.Sky.Stage
