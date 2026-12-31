module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing.Trip.Latitude
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing.Runway

/-! Tableau geometry and tracking. -/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

/-! Row formulas and tableaux. -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing

open Studio Filter Scale
open scoped Slices

variable {K : Type} [Group K] [TopologicalSpace K]
  [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] {I : Batch}

namespace Trip

variable {t : Trip K I}

variable (t)

lemma draw_base : Draw t.base (fun _ _ => rect t.d.v) :=
  (HD.draw_const (I := I) (rect t.d.v)).fst.rect

lemma draw_bit (i : ℕ) :
    Draw (t.d.start I i) (fun _ _ => rect (t.d.zero i)) :=
  by
    simp only [Desk.zero, map_sub]
    exact t.draw_base.sub ((HP.draw_const _).mark i)

lemma draw_stripe {k} (hk : swift k) :
    Draw (t.d.stripe I k) (fun n _ => t.d.run (k n)) := by
  rw [hk.stripe]
  exact ((hk.draw_pace I).pow 10).stamp _

lemma draw_port (i : ℕ) {k} (hk : swift k) :
    Draw (t.d.spend i (t.d.stripe I k)) (fun n _ => rect (port t.d i (k n))) :=
  (((t.draw_stripe hk).width.tag (fun _ _ => sparePlace t.S)).mark i)

lemma tab {A : Aura K} (e : A.b = t.d.b) {a : HD I K} {f}
    (he : a.2 = 0) (hw : ∀ i, 0 ≤ (t.bed A.P).w a i)
    (d : Draw a f) : A.Tableau a f := by
  refine ⟨he, ⟨fun r => ?_, ?_⟩, d⟩
  · rw [he]
    exact (A.hbar I).null.zero_mem
  · change ∀ i, 0 ≤ (A.P.hbed I A.b).w a i
    rw [e]
    exact hw

namespace Road

variable {t} (h : t.Road)
include h

lemma tab_page {A : Aura K} (e : A.b = t.d.b) (i) {k} (hk : swift k) :
    A.Tableau (t.d.Page I i k) (fun n _ => rect (t.d.page i (k n))) := by
  apply t.tab e
  · simp [Desk.Page, Desk.Pad, Desk.start, Desk.spend, Desk.head, Desk.base, REC.charge_snd]
  · intro j
    change 0 ≤ (t.bed A.P).w (t.base - t.d.head I i + t.d.spend i _) j
    have step : (t.bed A.P).shift (t.d.head I i) = Finsupp.single i (t.width i) := by
      simp [t.d.head_eq_tag, bed, width]
    rw [Bed.w_add, Bed.w_sub, t.w_base, step, t.shift_spend _ _ hk]
    by_cases ij : i = j
    · subst j
      simpa using mul_nonneg (Nat.cast_nonneg (α := HB I) t.S.card)
        (pow_nonneg (zero_le_one.trans (hk.one_le_pace I)) 10)
    · simpa [Finsupp.single_apply, ij] using h.width_nn j
  · simp only [Desk.page, Desk.pad, map_add]
    exact (t.draw_bit i).add (t.draw_port i hk)

lemma draw_lag :
    Draw t.lag (fun n _ => rect (Wing.lag t.d t.x t.y (t.l n) (t.k n))) := by
  have x := t.draw_port t.x h.swift_x
  have y := t.draw_port t.y h.swift_y
  simp only [Wing.lag, map_add]
  exact (x.add x).add (y.add y)

lemma draw_w :
    Draw t.w (fun n _ => rect (wharf t.d t.x t.y (t.l n) (t.k n))) := by
  simp only [wharf, map_add, map_sub]
  exact ((t.draw_bit t.x).sub ((t.draw_stripe h.swift_x).mark t.x)).add h.draw_lag

lemma draw_g {r} (hr : Draw t.r r) :
    Draw t.g (fun n i => rect (bank t.d t.x t.y (t.k n) (r n i))) := by
  have ds : Draw (HP.stamp t.S t.sun : HP I K)
      (fun n i => banner t.S ((dy (t.k n) : ℝ)^10 + r n i)) :=
    (((h.swift_x.draw_pace I).pow 10).add hr).stamp _
  simp only [bank, map_add]
  exact (t.draw_base.add (ds.mark t.x)).add (ds.mark t.y)

lemma draw_v {r} (hr : Draw t.r r) :
    Draw t.v (fun n i => rect (yard t.d t.x t.y (t.l n) (t.k n) (r n i))) := by
  simp only [yard, map_add]
  exact (h.draw_g hr).add h.draw_lag

end Road

end Trip
end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing

/-! Dial and Track validity. -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing

open scoped Echo.High
open Echo Studio Scale

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable {d : Desk K} {x y : ℕ} {l : ℕ → Label K} {k : ℕ → ℕ}
  {I : Batch} {A : Aura K} {J : Type} {r : Radar K J}

omit [GalCompact K] [Stabilizers K] [MeasurableSpace K] [BorelSpace K]
  [SecondCountableTopology K] [HasContact K] in
lemma dial_ok (I : Batch) (xy : x ≠ y) (hd : Drive l k) : (dial x y l k I).OK := by
  have hu : Hot (pace I k) := ⟨hd.le_pace I⟩
  refine ⟨xy, ?_, hd.swift.draw_pace I, hd.draw_path I,
    _, (hd.dab_path I).grow (hu.poly _ (by decide))⟩
  obtain ⟨c, hc⟩ := swift_iff.mp hd.swift
  exact ⟨c, hd.reaches.and hc⟩

lemma track_ok (v : d.Valid) (xy : x ≠ y) (hd : Drive l k) (e : A.b = d.b) (se : r.S = d.S)
    (span : RowQP ((dial x y l k I).span r)) :
    (track d r x y l k I).OK r A := by
  let t := route d r x y l k I
  have h : t.Run := route_run r I v xy hd
  have eq : A.hbed I = t.bed A.P := by unfold Aura.hbed; rw [e]; rfl
  have hr : Draw t.r _ := radius_draw span
  exact {
    toOK := dial_ok I xy hd
    aTab := h.toRoad.tab_page e x h.toRoad.swift_x
    bTab := h.toRoad.tab_page e y h.toRoad.swift_y
    gTab := t.tab e t.g_rect (h.g_nn _) (h.toRoad.draw_g hr)
    wTab := t.tab e t.w_rect (h.toRoad.w_nn _) h.toRoad.draw_w
    vTab := t.tab e t.v_rect (h.v_nn _) (h.toRoad.draw_v hr)
    gHot := by rw [eq]; exact h.g_hot _
    wHot := by rw [eq]; exact h.toRoad.w_hot _
    aPay := h.a_v
    bPay := by rw [se]; exact h.b_v
    gPay := h.g_v
    wPay := h.w_v
    room := ⟨t.r, hr, by rw [eq]; exact h.room A.P⟩
  }

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing
