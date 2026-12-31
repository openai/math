module

public import OAI.NumberTheory.Langlands.BlochKato.Kit.CastAPI
public import OAI.NumberTheory.Langlands.BlochKato.Gauge.Reads.GaugeTop
import OAI.NumberTheory.Langlands.BlochKato.Cast
import OAI.NumberTheory.Langlands.BlochKato.Cart.Temp
import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneBasic
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-!
# Local solar estimate

In an ordinary gauge the cast-local model reads the one active
prescription. If slot prescriptions approximate the heat signals,
the reading is close to the corresponding solar point.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato

open EN Lab Section Mark _root_.MeasureTheory _root_.Filter _root_.Topology TimeGroup

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]
  {A : Lab finiteKit} {K : Kit F}

omit [Scene F] [Gates F] in
lemma Gauge.Reads.pt_here [F.Sound] [Fam.PaintAPI] {g : Gauge F} (hg : g.Reads)
    {d} (hd : g.val d ≠ 0) {m n} (h : Here d m n) :
    g.scope.pt m = g.scope.pt n := by
  obtain ⟨e,de,z⟩ := h
  have r := congrArg g.val de
  rw [hg.inf, map_zero] at r
  have v : g.val e = 0 := by
    rcases min_choice (g.val d) (g.val e) with a|b
    · exact (hd (a.symm.trans r)).elim
    · exact b.symm.trans r
  exact F.pf.global_null hg v z

namespace Kit

@[expose]
def Snap.Accurate (S : K.Snap A) (w : Place A) (C : Script.Chart B A) (ε : ℝ) : Prop :=
  ∀ j, dist (S.clip (C.d j) (C.t j)) (K.temp w (C.t j)) ≤ ε

variable {w : Place A} {C : Script.Chart B A} {ε : ℝ}

lemma Job.Valid.accurate {J : K.Job A} (h : J.Valid w)
    (hc : C.Good) (he : 0 < ε) :
    ∀ᶠ n in atTop, (J n).Accurate w C ε := by
  unfold Snap.Accurate
  exact eventually_all.mpr fun j =>
    (Metric.tendsto_nhds.mp (h.clip (hc.slot j) (hc.tone j)) _ he).mono fun _ e => e.le

namespace Snap

theorem fuel_actual (S : K.Snap A) (d t r) :
    F.Actual ((S.fuel d t).ge r) :=
  F.actual_gen (K.ext.inc ((S.clip d t).ge r))

lemma dist_fuel [StabilizeAPI] [Fam.SweepAPI] (k : K.Valid) (S : K.Snap A) (d t) :
    dist (S.fuel d t) (K.draw w (t.state K.X)) =
      dist (S.clip d t) (K.temp w t) := by
  rw [← k.cart.temp_eval, fuel, K.toCart.isometry_score.dist_eq]

variable
  [Fam.BasicAPI] [Fam.OrdinaryAPI] [Fam.PaintAPI] [Scope.RoomAPI] [Scope.SunAPI]
  [Fam.SweepAPI] [StabilizeAPI]
  {S : K.Snap A}

lemma Valid.accurate_local (h : S.Valid) (k : K.Valid)
    {g : Gauge F} (hg : g.Reads) (hc : C.Good) (a : S.Accurate w C ε)
    (v : LHom B.D ℝ) (hv : ∀ j, g.val (C.d j) = v (C.d j)) :
    dist (g.scope.pt (S.close C))
      (g.scope.sun (K.draw w ((C.script.see v).state K.X))) ≤ ε * v C.total := by
  have := k.cart.sound
  have := k.cart.cone
  rw [Script.Chart.script, Script.Chart.total, map_sum]
  by_cases he : ∀ j, v (C.d j) = 0
  · have z : g.val C.total = 0 := by simp [Script.Chart.total,hv,he]
    have p : g.scope.pt (S.close C) = g.scope.pt F.free :=
      (F.pf.global_null hg z (h.near_close hc)).symm
    simp [Script.see_chart,he,p,hg.pt_free,Tone.state_zero,k.cart.draw_zero,hg.valid.sf.sun_zero]

  obtain ⟨j,hj⟩ := not_forall.mp he
  have hj' : g.val (C.d j) ≠ 0 := by simpa [hv] using hj
  have hn := (hc.slot j).nonneg
  have ht := hc.tone j
  have hn' := v.nonneg hn
  rw [hc.see_eq v hj,
    Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (fun _ _ => hc.alone v hj),
    ← hg.pt_here hj' (h.here_close hc j)]
  have p : g.scope.pt (S.coat (C.d j) (C.t j)) =
      g.scope.sun ((S.fuel (C.d j) (C.t j)).scale (g.val (C.d j))) :=
    F.pf.global_paint hg hn (h.fuel_step (hc.slot j) ht).bounded
      (S.fuel_actual (C.d j) (C.t j))
  rw [p,hv,Tone.state_smul _ ht hn',k.cart.draw_dilate]
  apply (hg.valid.sf.sun_dist ..).trans
  rw [← Score2.dilate_eq,dist_dilate _ _ hn',dist_fuel k,mul_comm ε]
  exact mul_le_mul_of_nonneg_left (a j) hn'

lemma Valid.accurate_rel (h : S.Valid) (k : K.Valid)
    (hc : C.Good) (a : S.Accurate w C ε) :
    ∀ᵐ z ∂kappa G, dist
        ((K.radar.rel z).scope.pt (S.close C))
        ((K.radar.rel z).scope.sun (K.draw w ((C.script.rel z).state K.X))) ≤
      ε * B.age C.total z := by
  filter_upwards [ae_all_iff.mpr (fun j => k.radar.rel_val (C.d j))] with z hz
  exact h.accurate_local k (k.radar.rel_laws.reads z) hc a (B.readRel z) hz

end Snap
end Kit
end OAI.NumberTheory.Langlands.BlochKato
