module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Measurement.Assignment

/-!
# Stability against noise
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus
open FlagInterpolation hiding ht Maps

variable [M : World] [Arith M] [BandRules M]
variable {k β : ★ ℝ} {a : ★ Arena} {c : ℕ}

namespace OrientationData
variable (e : OrientationData k β a c)
variable {I J : Type} [DecidableEq I] [Fintype I] [FrameIx I]
  [DecidableEq J] [Fintype J] [FrameIx J]
variable {P Q : ℕ} {F G : ModuleFlag (★ℂ) I} {F' G' : ModuleFlag (★ℂ) J}
variable {X : Case I} {Y : Case J}

include e in
lemma jump : Gap k (swell k β) := Gap.exp_rpow e.huge_k e.generic.limited e.generic.pos

include e in
lemma giant' : Giant (swell k β) := ⟨e.jump.upper⟩

private lemma bright_le (h : Fits P F) (t : Fits P G)
    (w : NearFlags (sharp k (c+3)) F G) : e.bright P F ≤ e.bright P G := by
  obtain ⟨g,p,b⟩ := w
  have := e.giant
  have u : Both (Subpower k) g := p.both fun _ a x => ((x.tiny
    (by exact neg_neg_of_pos (by positivity)) a e.huge_k.exp).limited).subpower e.huge_k
  have y := e.bright_maps P (good_of_fits h) (good_of_fits t) u.val (push_le.mp b.le)
  have z := e.maps_thin p.val (e.row_box h)
    (Y := padSections I (e.lo P)) ⟨le_rfl,e.bound ..⟩
  simpa using y.sub (z.mono ((e.generic.cuts P I).active_le (e.row_box h).1)
    (le_active ..))

lemma bright_stable (h : Fits P F) (t : Fits P G)
    (w : NearFlags (sharp k (c+3)) F G) : e.bright P F = e.bright P G :=
  (e.bright_le h t w).antisymm (e.bright_le t h w.symm)

private lemma dimmed_le (h : Fits P F) (t : Fits P G) {ε} (r : 0 < ε)
    (w : NearFlags (vague k β ε) F G) : e.dimmed P F ≤ e.dimmed P G := by
  obtain ⟨g,p,b⟩ := w
  have := e.giant
  have u : Both (Subpower k) g := p.both fun _ a x =>
    (x.tiny (neg_neg_of_pos r) a e.jump.upper).limited.subpower e.huge_k
  have y := e.dimmed_maps P (good_of_fits h) (good_of_fits t) u.val (push_le.mp b.le)
  have z := e.generic.maps_kill (neg_neg_of_pos r) p.val P
  have cut := e.generic.cuts P I
  simpa using y.sub (z.mono (cut.dormant_mem (e.row_box h)).2
    (cut.dormant_mem (e.row_box t)).1)

lemma dimmed_stable (h : Fits P F) (t : Fits P G) {ε} (r : 0 < ε)
    (w : NearFlags (vague k β ε) F G) : e.dimmed P F = e.dimmed P G :=
  (e.dimmed_le h t r w).antisymm (e.dimmed_le t h r w.symm)

lemma weigh_regauge (a : X.Costs k P) {D} (l : GaugeClose (Subpower k) X.D D) :
    e.weigh X = e.weigh (X.regauge D) := by
  have := e.giant
  have b := a.regauge l
  have p := e.weigh_maps a.good b.good (f := 1)
  have q := e.weigh_maps b.good a.good (f := 1)
  rw [Matrix.map_one _ (map_zero _) (map_one _),maps_one] at p q
  refine le_antisymm (p ⟨?_,?_,l.gaze⟩) (q ⟨?_,?_,l.symm.gaze⟩) <;>
    rw [Matrix.map_one _ (map_zero _) (map_one _),maps_one_iff] <;> exact le_rfl

lemma weigh_stable {Z : Case I} (a : X.Good k) (w : X.NearCases k β (c+3) Z) :
    e.weigh X = e.weigh Z := by
  have := e.giant
  have := e.giant'
  have : Giant (sExp k) := ⟨e.huge_k.exp⟩
  obtain ⟨P,a⟩ := a
  have b := a.of_haze w
  have r := b.regauge w.gauge.symm
  have tame : Both (Poly k) X.rack⁻¹ := a.good.gauge.cx.inv
  obtain ⟨_,pos,d⟩ := w.dormant
  rw [e.weigh_regauge b w.gauge.symm,e.weigh_eq a,e.weigh_eq r]
  unfold base blend branch
  rw [e.bright_stable a.lit r.lit (w.active.act (tame.relax (Gap.exp e.huge_k).lift)),
      e.dimmed_stable a.unlit r.unlit pos (d.act (tame.relax e.jump.lift))]
  rfl

end OrientationData
end OAI.AlgebraicGeometry.ZilberPink.Availability
