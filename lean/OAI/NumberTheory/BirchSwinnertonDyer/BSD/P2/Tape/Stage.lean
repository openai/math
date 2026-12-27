module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Projection
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Anchor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Gap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteCore


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology

namespace BSD.P2.Tape
open SharedCat H

variable {A : Arith} {F : Level} {X Y Z : A.C}

variable [Shifts A] [H.Good A] {T : Tape A} [T.Good]
    {p q : Profile} {w : ℝ}

variable [T.Detection] {s : ℝ}

/-- Anchoring to one fixed probe. Crucially, after passing to the pin by
arbitrarily accurate probes *at this grade*, the additive comparison
still uses frequency-mass as Lipschitz constant. -/
private lemma anchor_probe (P : T.Shuttle F (T.obj 1)) (v : Place F) (hs : 0 < s)
    {e : ℝ} (he : DNear P.web ((A.shiftAt F v s).down _) e)
    {l : Cut (T.obj w ⊗ T.obj 1)} (hl : Anchored F (A.shiftAt F v s) l)
    (d : Depth A) (g : Inc F w p q) :
    d.gap (sat (l ⊓ T.wall w p _)) (sat (T.wall w q _)) ≤
      T.projection d w p q P.s P.f + (q-p).nu * e := by
  let i : Filter ℝ := 𝓝[>] 0
  have t : Tendsto (fun ε => ε) i (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have t' := ((t.const_mul 6).mul_const d.cost).add
    (((t.add_const e).const_mul (q-p).nu).const_add (T.projection d w p q P.s P.f))
  rw [mul_zero, zero_mul, zero_add, zero_add] at t'
  have : i.NeBot := by unfold i; infer_instance
  refine ge_of_tendsto t' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨Q, hQ⟩ := T.exists_pair v hs (show 0 < ε from hε)
  have r := T.rational_wall g.lo (T.obj 1)
  refine (d.gap_triangle ..).trans (add_le_add ?_ ((Q.gap_sections_le g d).trans ?_))
  · refine (gap_cut_le d (hl.clear.rational.inf r) ((Q.clear_strand w).rational.inf r)).trans
      (mul_le_mul_of_nonneg_right ((dirDist_inf_right_le ..).trans
        ((dirDist_le_dist ..).trans (hl.probe _ hQ))) d.cost_nonneg)
  · have k := hQ.trans he.symm
    exact (change_cell P Q k.lift.symm d g).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left k.fwd.le (Profile.nu_nonneg (sub_nonneg.mpr g.le))))

open MeasureTheory in
private lemma nu_bound (y : TimeAxis) (hp : 0 ≤ p) (h : p.Within F y 1) :
    p.nu ≤ p.mu * (y.R * Real.exp 1) := by
  rw [Profile.nu, Profile.mu, ← integral_mul_const]
  refine integral_mono p.integrable_R (p.integrable.mul_const _) fun z => ?_
  by_cases hz : p z = 0
  · simp [hz]
  rw [mul_comm z.R]
  apply mul_le_mul_of_nonneg_left _ (hp z)
  have ht := (abs_le.mp (h.radius z hz)).2
  calc
    z.R ≤ Real.exp (y.t+1) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := Real.exp_add ..

variable (T)

lemma stage (v : Place F) (hs : 0 < s) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (y : TimeAxis) {w : ℝ} {p q : Profile}, Inc F w p q →
      (q-p).Within F y δ → ∀ {l : Cut (T.obj w ⊗ T.obj 1)}, Anchored F (A.shiftAt F v s) l →
      (wind A F v s y).gap (sat (l ⊓ T.wall w p _)) (sat (T.wall w q _)) ≤
        ε * y.R * (q-p).mu := by
  have c := mul_pos (F.mass_pos v) hs
  let e := ε / (F.mass v * s + 1 + Real.exp 1)
  have den : 0 < F.mass v * s + 1 + Real.exp 1 := by positivity
  have he : 0 < e := div_pos hε den
  obtain ⟨P,i⟩ := T.exists_pair v hs he
  obtain ⟨δ,d,t⟩ := P.core.induced_thin he
  refine ⟨min δ 1, lt_min d one_pos, fun y w p q g hy l hl => ?_⟩
  let D := wind A F v s y
  have ll := anchor_probe P v hs i hl D g
  have pz := sub_nonneg.mpr g.le
  have a := P.core.projection_le P.rat g ((P.core.rational_tr y).mpr P.rat) P.f D
  have b : D.gap (P.thread y) ⊥ ≤ y.R * e := by
    rw [← D.gapLE_sup_down, bot_sup_eq]
    refine ⟨by rw [D.liftCut_down]; exact le_top, ?_⟩
    have hp := i.lift.trans (Depth.liftCut_down ..)
    rw [dgap_wind P hp v hs y]
    exact mul_le_mul_of_nonneg_left i.fwd.le y.R_pos.le
  have t₀ := t g y (hy.mono (min_le_left ..))
  rw [← Profile.mu_sub] at a t₀
  refine ll.trans ((add_le_add (a.trans (add_le_add
    (mul_le_mul_of_nonneg_right t₀ D.cost_nonneg)
    (mul_le_mul_of_nonneg_left b (Profile.mu_nonneg pz))))
    (mul_le_mul_of_nonneg_right (nu_bound y pz (hy.mono (min_le_right ..))) he.le)).trans_eq ?_)
  have eq : ε = e * (F.mass v * s + 1 + Real.exp 1) :=
    (div_mul_cancel₀ _ den.ne').symm
  rw [cost_wind hs.le, eq]
  ring

end BSD.P2.Tape

end OAI.NumberTheory.BirchSwinnertonDyer
