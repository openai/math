module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Sharp.SymbolAlgebra
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Sharp.Preset

/-!
# Closing the aperture geometry

* At a full stamp, read the short-path state at the last panel;
  derive the neighboring chord criterion.
* Partial activations too: compare short paths by walking through sheets.
* Compatibility on the suffix and coverage of the longer path:
  through-aperture guarantee.
-/

open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.ShearAmplifier.Sharp

open Analysis.AsymptoticField Set Matrix GramTriple Loom
open Real (exp)
open scoped FastCol Matrix.Norms.Elementwise Estimates Rules

set_option autoImplicit false

/-!
## Full stamps

Full stamp here means through plate 14; no condition on the slot 14
dose beyond ordinariness. The short film through 14 (i.e., just
_before_ that probe) can be compared with the lens-frame panel.
Thus it enjoys the low-depth column bounds and tracks the focus
well enough even with brush perturbations present
(`Full.low` through `Full.focused`).

With access also to strong-slot panels, two neighbors on the same
full stamp can be compared like this on the same sheet at each
index (`couple`), yielding the chord criterion.
-/

section Full
variable [Scale] [p : Params] [Separated p]

omit [Separated p] in
private lemma state_congr (e : AsymptoticVector2) {f g : Path} {a t : 𝓡}
    (eq : EqOn f g (uIcc a t)) : state e a f t = state e a g t := by
  apply Prod.ext
  · exact congrArg (figure (mount2 e)) (eq right_mem_uIcc)
  · exact intervalIntegral_congr fun _ hu => congrArg (fun F => (figure (mount2 e) F).Q) (eq hu)

namespace Arena

structure Full (w : Arena) (x : AsymptoticVector3) (s : Stamp) (q : Address) : Prop where
  mem : x ∈ w.patch
  good : s.Good w
  ordinary : q.Ordinary
  plate : s.Plate 14 x q

variable {w : Arena} (a : w.Ready)
variable {x y : AsymptoticVector3} {s : Stamp} {q q' : Address} {t : 𝓡}
include a

omit [Separated p] in
lemma Ready.late_short : w.late ⊆ w.c.U' := a.late.trans a.ok.sub'

lemma Ready.firm_proxy (hx : x ∈ w.patch) (hq : q.Ordinary) (i) (ht : t ∈ w.c.U') :
    Firm (w.shortFilm x q.clean i t) (w.shortFilm x q i t) (kp (-0.04)) :=
  (a.clean_firm hx hq i ht).mono (by tfast) (by tfast)

namespace Full
variable (l : w.Full x s q)
include l

omit [Separated p] in
private lemma ideal (ht : t ∈ w.c.U') :
    w.shortFilm x q.clean 14 t = s.lens.frame w 1 x t :=
  (l.plate.pre a l.mem ht).trans (by rw [Stamp.sheet_end])

lemma low (ht : t ∈ w.c.U') : Low w.e (w.shortFilm x q 14 t) (w.r t) := by
  have f := a.firm_proxy l.mem l.ordinary 14 ht
  rw [l.ideal a ht] at f
  exact (a.low_panel l.mem ht (l.good.lens.panel 1 (by simp)) f.f).firm f

lemma runs (ht : t ∈ w.c.U') :
    Runs w.e (w.shortFilm x q 14 t) (w.shortState x q t).T := by
  have f := (a.short_ok l.mem).film w.e q 14
  apply (l.low a ht).runs
  · exact f.clock a.unit ht (a.short t ht)
      fun _ hu => (l.low a (f.span ht hu)).qbound
  · exact fun turn => f.clock a.unit ht (a.short t ht)
      fun u hu => (l.low a (f.span ht hu)).qturn (a.turn t ht turn u hu)

lemma long_runs (ht : t ∈ w.c.U) :
    Runs w.e (q.film w.e w.c.a (w.V x) 14 t) (q.focus w.e w.c.a (w.V x) t).T := by
  rcases a.cover ht with h | h
  · have m := a.matched l.mem l.ordinary
    rw [m.film 14 h, m.shape h]
    exact l.runs a (a.ok.sub' h)
  · exact a.deep_runs l.mem l.ordinary h

lemma focused :
    Focused (s.lens.focus x) (q.focus w.e w.c.a (w.V x)) w.late := by
  refine ⟨(((a.long_ok l.mem).film w.e q 14).ni_state a.unit).mono (a.late.trans a.ok.sub), _,
    l.good.lens.focus x l.mem, fun t ht => ?_⟩
  rw [(a.matched l.mem l.ordinary).shape (a.late ht)]
  have ht := a.late_short ht
  have eq : w.shortState x q.clean t = state w.e w.c.a' (s.lens.frame w 1 x) t :=
    state_congr _ fun _ hu => l.ideal a ((a.short_ok l.mem).span ht hu)
  rw [← eq]
  exact a.clean_error l.mem l.ordinary ht

private lemma on_sheet (i : I) (ht : t ∈ w.c.U') :
    Firm (s.sheet w i x t) (w.shortFilm x q i.castSucc t) (kp (-0.04)) := by
  rw [← l.plate.through a l.mem (m := i) (Fin.le_last _) ht]
  exact a.firm_proxy l.mem l.ordinary _ ht

variable (b : w.Access)
include b

private lemma low_through (i : I) (ht : t ∈ w.c.U') :
    Low w.e (w.shortFilm x q i.castSucc t) (w.r t) :=
  have f := l.on_sheet a i ht
  (a.low_panel l.mem ht (l.good.panel b i) f.f).firm f

variable (r : w.Full y s q') (h : Hop x y)
include r h

private lemma couple (i : I) (ht : t ∈ w.c.U') :
    Firm (w.shortFilm x q i.castSucc t) (w.shortFilm y q' i.castSucc t) (kp (-0.04)) :=
  have f := l.on_sheet a i ht
  have g := r.on_sheet a i ht
  f.symm.trans ((a.firm_panel l.mem h ht (l.good.panel b i) f.f g.f).trans g)

private lemma likes (ht : t ∈ w.c.U') :
    Likes (w.shortState x q t) (w.shortState y q' t) (kp (-0.04)) :=
  (l.couple a b r h 14 ht).likes_state a.unit

lemma chord : w.Chord x q y q' where
  K i d _ ht := (l.low_through a b i ht).address (l.couple a b r h i ht) d
  likes _ ht := (l.likes a b r h ht).mono (by tfast)
  clock t ht := by
    have f := (a.short_ok l.mem).film w.e q 14
    refine f.clock_diff a.unit ((a.short_ok r.mem).film w.e q' 14) ht (a.short t ht)
      (fun _ hu => ?_)
    have hu := f.span ht hu
    exact (l.likes a b r h hu).Q.trans ((mul_le_mul_of_nonneg_left
      (l.low a hu).qbound (by positivity)).trans (by tfast))

end Full
end Arena

end Full

/-!
## Short path through earlier frames, including partial gates

Compare positions using the last hold with nonzero dose on
either side; brushes are suppressed. A stamp there gives the clean
post-frame on both sides, so one panel family handles the comparison.
This avoids needing a common stamp for the whole sequence.
-/

section Walk
variable [Scale] [p : Params] [Separated p]

section
omit [Separated p]

lemma Close.refl (z) : Close z z := by
  unfold Close
  simp [(Real.exp_pos _).le]

lemma Close.symm {z z'} (h : Close z z') : Close z' z := by
  unfold Close
  rw [← neg_sub z'.1, map_neg, norm_neg, Pi.neg_apply, norm_neg]
  exact ⟨h.1, h.2.1, fun i hi => (norm_sub_rev ..).trans_le (h.2.2 i hi)⟩

lemma Signed.here {s w v i z} (l : Signed s w v i z) :
    s.Plate i z.1 (v z) :=
  l.plate z (.refl z)

end

namespace Arena

abbrev pureFilm (w : Arena) (v : Stations) (z : Stop) :=
  w.shortFilm z.1 (v z).clean

namespace Program
variable {w : Arena} {v : Stations} (u : w.Program v)
variable {z z' : Stop} (hz : z.1 ∈ w.patch) {r : Part} {s : Stamp}
include u hz

lemma neighbor (h : Close z z') : z'.1 ∈ w.patch :=
  u.ready.hop_patch hz h.hop

lemma sync : w.Match z.1 (v z) := u.ready.matched hz (u.ordinary hz)

omit [Separated p] in
lemma full (l : Signed s w v 14 z) : w.Full z.1 s (v z) :=
  ⟨hz, l.good, u.ordinary hz, l.here⟩

variable {t : 𝓡}

/-- On the suffix, relative comparison of clean short film with
actual long film. -/
lemma suffix_firm (ht : t ∈ w.c.S) (i) :
    Firm (w.pureFilm v z i t) (w.F v z i t) (kp (-0.04)) := by
  rw [F, (u.sync hz).film i ht]
  exact u.ready.firm_proxy hz (u.ordinary hz) i (u.ready.ok.sub' ht)

omit u hz [Separated p] in
private lemma skip (h : ¬ (r.holds ∧ (v z).dose r.place ≠ 0)) :
    w.pureFilm v z r.place.succ = w.pureFilm v z r.place.castSucc := by
  have zero : ((v z).clean.1 r.index).dose = 0 := by
    rw [Address.clean_dose]
    split
    · rename_i holds
      rw [← Address.dose_cast]
      exact not_not.mp fun d => h ⟨holds, d⟩
    · rfl
  simp only [pureFilm, shortFilm, Part.place, Address.film_cast,
    Shot.move_zero _ zero]

variable (h : Close z z') (ht : t ∈ w.c.U')
include h ht

private def Pairing (w : Arena) (v : Stations) (z z' : Stop) (t : 𝓡) (i) :=
  Firm (w.pureFilm v z i t) (w.pureFilm v z' i t) (kp (-0.04))

private lemma pair_active (act : r.holds ∧ (v z).dose r.place ≠ 0) :
    Pairing w v z z' t r.place.succ := by
  obtain ⟨s, l⟩ := u.licensed z _ hz act.2
  have hy := u.neighbor hz h
  have dx : (w.pureFilm v z r.place.succ t).det = 1 := u.ready.short_det hz _ _ t ht
  have dy : (w.pureFilm v z' r.place.succ t).det = 1 := u.ready.short_det hy _ _ t ht
  by_cases kick : r = .kick
  · subst r
    obtain ⟨m, c⟩ := l.kick rfl
    have here := c z (.refl z)
    have there := c z' h
    exact u.ready.firm_family hz h.hop ht dx dy l.good.lens.panel
      (u.ready.frame_affine hy ht s.lens)
      (l.here.post_kick u.ready hz here.1 ht)
      ((l.plate z' h).post_kick u.ready hy there.1 ht)
      le_rfl here.2.1 there.2.2
  have hr := Part.strong_iff.mpr ⟨act.1, kick⟩
  refine u.ready.firm_family hz h.hop ht dx dy (u.access.strong _ (l.good.sight r))
    (u.ready.one_affine hy ht _)
    (l.here.post_strong u.ready hz hr ht)
    ((l.plate z' h).post_strong u.ready hy hr ht)
    (by tfast) (l.good.setting (u.ordinary hz) r) ?_
  rw [Stamp.setting, Stamp.setting, add_sub_add_left_eq_sub]
  exact l.strong r rfl hr z' h

private lemma pair_next (ih : Pairing w v z z' t r.place.castSucc) :
    Pairing w v z z' t r.place.succ := by
  by_cases act : r.holds ∧ (v z).dose r.place ≠ 0
  · exact u.pair_active hz h ht act
  by_cases act' : r.holds ∧ (v z').dose r.place ≠ 0
  · exact Firm.symm (u.pair_active (u.neighbor hz h) h.symm ht act')
  rw [Pairing, skip act, skip act']
  exact ih

private lemma pairing (i : I) : Pairing w v z z' t i.castSucc := by
  induction i using Fin.induction with
  | zero =>
    simp only [Pairing, pureFilm, shortFilm, Fin.castSucc_zero, Address.film_zero]
    exact u.ready.firm_panel hz h.hop ht u.access.base ((u.ready.short_ok hz).det t ht)
      ((u.ready.short_ok (u.neighbor hz h)).det t ht)
  | succ i ih =>
    obtain ⟨r, rfl⟩ := Part.index_bij.2 i
    exact u.pair_next hz h ht (r := r) ih

omit ht in
lemma suffix_moves (ht : t ∈ w.c.S) (i : I) :
    Firm (w.F v z i.castSucc t) (w.F v z' i.castSucc t) 1 :=
  have f := (((u.suffix_firm hz ht _).symm.trans (u.pairing hz h (u.ready.ok.sub' ht) i)).trans
    (u.suffix_firm (u.neighbor hz h) ht _))
  f.mono f.small le_rfl

end Program
end Arena

end Walk

/-!
## Through-aperture guarantee

Compatibility on the suffix lets us transfer comparisons.
Combine with the deep estimates, covering the longer path.
-/

section Closing
variable [Scale] [p : Params] [Separated p]

namespace Arena.Program
variable {w : Arena} {v : Stations} (u : w.Program v)
variable {z z' : Stop} (hz : z.1 ∈ w.patch) {s : Stamp} {t t' : 𝓡}
include u hz

/-! Early eligibility comparisons on the suffix. -/

omit [Separated p] in
private lemma flat_strong (a b) :
    w.MoonFlat (w.one a b z.1) (mk3 w.e (-a⁻¹)) := by
  have f := u.ready.short_ok hz
  let k := mk3 w.e (-a⁻¹)
  have g := f.flash k (-b • asymptoticUnitVec 2)
  have co t (ht : t ∈ w.c.S) :
      (w.one a b z.1 t)⁻¹ᵀ *ᵥ mk3 w.e (-a⁻¹) = (w.N z.1 t)⁻¹ᵀ *ᵥ k :=
    g.child_K f.mem (u.ready.ok.sub' ht)
  intro t ht t' ht' h
  rw [co t ht, co t' ht']
  exact (u.ready.moon_firm hz ht ht' h).co k

omit [Separated p] in
private lemma flat_sheet {i} (l : Signed s w v i z) :
    w.MoonFlat (s.sheet w i z.1) ((v z).k w.e i) := by
  induction i using Fin.lastCases with
  | last =>
    change w.MoonFlat (s.sheet w 14 z.1) (final w.e)
    rw [Stamp.sheet_end]
    exact l.good.lens.low_end _ hz
  | cast i =>
    obtain ⟨r, rfl⟩ := Part.index_bij.2 i
    rw [Address.k_cast, l.here.slope r le_rfl]
    change w.MoonFlat (s.sheet w r.place z.1) _
    by_cases h : r.strong
    · rw [Stamp.sheet_one (Part.strong_iff.mp h).2, Stamp.strong_slope h]
      exact u.flat_strong hz _ _
    cases r with
    | kick =>
      rw [Stamp.sheet_kick, Lens.frame_zero]
      exact l.good.lens.low_kick _ hz
    | brush j =>
      rw [Stamp.sheet_one (by simp)]
      exact l.open_ j rfl
    | _ => contradiction

private lemma firm_pre {i} (l : Signed s w v i z) (ht : t ∈ w.c.S) :
    Firm (s.sheet w i z.1 t) (w.F v z i.castSucc t) (kp (-0.04)) := by
  rw [← l.here.pre u.ready hz (u.ready.ok.sub' ht)]
  exact u.suffix_firm hz ht i.castSucc

/-- On a licensed pulse, moon comparisons preserve phase-normal length:
use deep coupling, or, on the suffix, compare with the sheet. -/
lemma moon {i} (l : Signed s w v i z) (h : w.moon t t') :
    ‖w.K v z i t'‖ = ‖w.K v z i t‖ := by
  let k := (v z).k w.e i
  rcases u.ready.moon t t' h with ⟨ht, ht'⟩ | ⟨ht, ht'⟩
  · exact (u.ready.deep_couple hz (u.ordinary hz) hz (u.ordinary hz) ht ht'
      (u.ready.low _ hz t t' h) i.castSucc).co k
  exact ((u.firm_pre hz l ht').co k).trans ((u.flat_sheet hz l t ht t' ht' h).trans
    ((u.firm_pre hz l ht).co k).symm)

/-! Wedge and tilt. -/

private lemma wedge_one {a b} {G : AsymptoticMatrix3} {δ} (ht : t ∈ w.late)
    (ha : Sight a) (hb : ‖b‖ ≤ spn 1.062) (f : Firm (w.one a b z.1 t) G δ) :
    Wedge G (cap 724) ∧ Y G ≤ kp 0.9 := by
  have lo := (u.ready.low_panel hz (u.ready.late_short ht)
    (u.access.strong a ha b hb) f.f).firm f
  have wed := u.access.wedge a ha b hb z.1 hz t ht
  exact ⟨⟨fun i hi => (f.column _).trans_le ((wed.horiz i hi).trans (by tfast)),
      le_trans (by tfast) (wed.lower.trans_eq (f.co _).symm)⟩,
    (lo.late (u.ready.endDepth t ht)).2⟩

lemma strong {r : Part} (hr : r.strong) (l : Signed s w v r.place z) :
    ∀ n ∈ ({r.place.castSucc, r.place.succ} : Set (Fin 16)), ∀ t ∈ w.late,
      Wedge (w.F v z n t) (cap 724) ∧ Y (w.F v z n t) ≤ kp 0.9 := by
  rintro n (rfl | hn) t ht
  · have f := u.firm_pre hz l (u.ready.late ht)
    rw [Stamp.sheet_one (Part.strong_iff.mp hr).2] at f
    exact u.wedge_one hz ht (l.good.sight r) (l.good.base r) f
  · have f := u.suffix_firm hz (u.ready.late ht) r.place.succ
    rw [pureFilm, l.here.post_strong u.ready hz hr (u.ready.late_short ht)] at f
    rw [show n = r.place.succ from hn]
    exact u.wedge_one hz ht (l.good.sight r) (l.good.setting (u.ordinary hz) r) f

lemma tilt (l : Signed s w v 14 z) :
    ∀ n ∈ ({14, 15} : Set (Fin 16)), ∀ t ∈ w.late,
      ‖probe‖ * ‖normalOf (w.F v z n t) (EW w.e)‖ ≤
        cap 795 * ‖normalOf (w.F v z n t) (final w.e)‖ := by
  intro n hn t ht
  have suf := u.ready.late ht
  have long := u.ready.ok.sub suf
  have low : Low w.e (w.F v z 14 t) (w.r t) := by
    rw [F, (u.sync hz).film 14 suf]
    exact (u.full hz l).low u.ready (u.ready.late_short ht)
  exact Address.tilted u.ready.unit (u.ordinary hz) (u.ready.long_ok hz) long
    ((u.full hz l).long_runs u.ready long).scale (low.late (u.ready.endDepth t ht)).1 n hn

/-- Static projection test after horizontal probe factor.
Also a deep bound for the whole slip. -/
lemma horizontal (ht : t ∈ w.c.U) :
    let F := w.F v z 14 t
    let l := (w.stroke v z 14).l w.c.a t
    let K := w.K v z 14 t
    ‖probe * (EW w.e ⬝ᵥ l)‖ * ‖K‖ ≤ cap 760 * ‖normalOf F (asymptoticUnitVec 2)‖ ∧
    (t ∈ w.deep → ‖F *ᵥ l‖ * ‖K‖ ≤ (cap 703)⁻¹) :=
  ⟨Address.bill u.ready.unit (u.ordinary hz) (u.ready.long_ok hz) ht (by
    intro d
    obtain ⟨s, l⟩ := u.licensed z 14 hz d
    exact (u.full hz l).long_runs u.ready ht),
    u.ready.deep_slip hz (u.ordinary hz)⟩

lemma moves (ht : t ∈ w.c.U) (pet : w.Pet t z z') (i : I) :
    Firm (w.F v z i.castSucc t) (w.F v z' i.castSucc t) 1 := by
  rcases u.ready.cover ht with g | g
  · exact u.suffix_moves hz pet.2 g i
  have hy := u.neighbor hz pet.2
  have h := u.ready.relative _ hz t ht _ pet.1
  rw [add_sub_cancel] at h
  exact u.ready.deep_couple hz (u.ordinary hz) hy (u.ordinary hy) g g h _

lemma pair_last (l : Signed s w v 14 z) (ht : t ∈ w.c.U) (h : Close z z') :
    ‖(w.shape v z' t).T - (w.shape v z t).T‖ ≤ bp ^ 2 / cap 792 ∧
      (t ∈ w.late → Likes (w.shape v z t) (w.shape v z' t) (cap 792)⁻¹) := by
  have hy := u.neighbor hz h
  unfold shape
  by_cases a : t ∈ w.c.S
  · have right : w.Full z'.1 s (v z') := ⟨hy, l.good, u.ordinary hy, l.plate z' h⟩
    have c := (u.full hz l).chord u.ready u.access right h.hop
    rw [(u.sync hz).shape a, (u.sync hy).shape a]
    have ht := u.ready.ok.sub' a
    exact ⟨c.clock t ht, fun _ => c.likes t ht⟩
  refine ⟨?_, fun e => (a (u.ready.late e)).elim⟩
  have ht := (u.ready.cover ht).resolve_left a
  trop [u.ready.deep_clock hy (u.ordinary hy) ht, u.ready.deep_clock hz (u.ordinary hz) ht]

end Arena.Program

end Closing

end PressureFeedback.ShearAmplifier.Sharp

end

end OAI.MathematicalPhysics.NavierStokes
