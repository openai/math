module
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.LaunchBasic
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Calibration
import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Screen

/-!
# Asymptotic specialization comparison on initial pages
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Jet

open OAI.NumberTheory.HeckeWeil.AR Find Set Filter

namespace Page.Initial

variable {T : First} {E : Curve} {g : ℕ} {p : Page T E (Fin g)}
    {W R : ℝ} {k : ℕ} {s : Sim E g}

variable {s' : Sim E g}

/-- Data for matching a source generator with another in a component.
Geometrical shape equality (not requiring equality of lower frequencies);
duration growth; active-width local level comparison. -/
structure Coupling [AngleAPI.{1,0}]
    (p : Page T E (Fin g)) (W R : ℝ) (k : ℕ) (v : T.Place)
    (s s' : Sim E g) (α : ℝ) : Prop where
  valid : s'.Valid W k
  deg : s'.color.degree = s.color.degree
  ell : s'.box.ell = s.box.ell
  thick : s'.box.h = s.box.h
  slope : slopes R s' = slopes R s
  grow : s.box.h * s.box.nuLo * logPrime v.1 ≤ α
  push {w r t z : ℝ} (hw : s.box.h * logPrime v.1 ≤ w)
      (hrt : r ≤ t) (ht : t ≤ s.box.h) (hz : z ≤ α / s.box.h * (t - r)) :
    (p.A w).red v z (p.level w s.box (colorsOf T s.color) (horiz T s.P) (slopes R s) r) ≤
    (p.A w).red v z (p.level w s'.box (colorsOf T s'.color) (horiz T s'.P) (slopes R s) t)

variable {α w : ℝ}

private lemma cap (p : Page T E (Fin g)) (R w : ℝ) (hα : 0 ≤ α) (s) :
    InCap 0 α (dil α ((p.tuner w R).sim s)) := by
  simpa only [mul_zero,mul_one] using (p.tuner_sim_cap (W := w) (R := R) s).dil hα

variable [GeometryAPI] [T.Valid] (h : p.Initial W R k)
include h

private lemma cut_width (hs : s.Valid W k) (hw : W ≤ w) (hα : 0 < α) {t : ℝ} (ht : 0 < t) :
    cut (dil α ((p.tuner w R).sim s)) t =
      p.level w s.box (colorsOf T s.color) (horiz T s.P) (slopes R s) ((1-t/α)*s.box.h) := by
  dsimp only [tuner]
  rw [cut_dil hα, cut_dil (inv_pos.mpr hs.pos), div_inv_eq_mul,
    h.valid.geo.cut_simplex (hs.mass.trans hw) _ (h.named hs.rational) (h.slopes_nonneg hs)
      (mul_pos (div_pos ht hα) hs.pos), sub_mul, one_mul]

private lemma len_width (hs : s.Valid W k) (hw : W ≤ w) (hα : 0 < α) :
    len (dil α ((p.tuner w R).sim s)) =
      ∫ t in Ioc 0 α, (W*s.color.degree)⁻¹ * s.box.ell *
        (fiber s.box.h p.span).real (levelTest (slopes R s) ((1-t/α)*s.box.h)) := by
  rw [len_capped hα.le (cap p R w hα.le s), intervalIntegral.integral_of_le hα.le]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
  rw [h.cut_width hs hw hα ht.1, level, h.valid.geo.len_event (hs.mass.trans hw) _
    (h.named hs.rational) (lower_levelTest (h.slopes_nonneg hs) _), h.scale hs.depth]

variable [JetRowThm]

private lemma cut_drop (hs : s.Valid W k) (hw : W ≤ w) (hα : 0 < α) (t) (ht : 0 < t)
    (_ : t ≤ α) :
    (T.drop p.dim w W).map (cut (dil α ((p.tuner w R).sim s)) t) ≤
      cut (dil α ((p.tuner W R).sim s)) t := by
  rw [h.cut_width hs hw hα ht, h.cut_width hs le_rfl hα ht]
  exact (h.valid.drop_event hs.mass hw _ (h.named hs.rational)
    (desc (lower_levelTest (h.slopes_nonneg hs) _))).le

variable [AngleAPI.{1,0}]

private lemma loss (hs : s.Valid W k) :
    ∃ C : ℝ, ∀ {v : T.Place}, E.PGood v.1 →
      ∀ {s' α}, Coupling p W R k v s s' α → 0 < α →
      dist ((p.A W).R v (dil α ((p.tuner W R).sim s)))
        ((p.A W).R v (dil α ((p.tuner W R).sim s'))) ^ 2 ≤ α * (2 * C) := by
  obtain ⟨C,hC⟩ := T.beta_joint_deficit p.dim hs.mass
  refine ⟨C, ?_⟩
  intro v hv s' α link hα
  let w := max W (s.box.h * logPrime v.1)
  have hw : W ≤ w := le_max_left ..
  have wide : s.box.h * logPrime v.1 ≤ w := le_max_right ..
  refine screen_loss (A := p.A w) (B := p.A W) v hα.le (cap p R w hα.le s)
    (T.drop p.dim w W) (cap p R w hα.le s') (cap p R W hα.le s) (cap p R W hα.le s')
    ?_ ?_ (h.cut_drop hs hw hα) (h.cut_drop link.valid hw hα) ?_
    (⨆ g, T.slot p.dim w s.box g) ?_ ?_
  · rw [h.len_width hs le_rfl hα, h.len_width hs hw hα]
  · rw [h.len_width link.valid le_rfl hα, h.len_width hs hw hα, link.deg, link.ell,
      link.thick, link.slope]
  · intro a b ha hab _
    rw [h.cut_width hs hw hα (ha.trans hab), h.cut_width link.valid hw hα ha,
      link.slope, link.thick]
    refine link.push wide (by gcongr) (mul_le_of_le_one_left hs.pos.le
      (sub_le_self _ (div_nonneg ha.le hα.le))) ?_
    exact le_of_eq (by field_simp [hs.pos.ne']; ring)
  · intro a ha _
    rw [h.cut_width hs hw hα ha]
    exact h.valid.event_le_full (hs.mass.trans hw) _ (h.named hs.rational)
      (desc (lower_levelTest (h.slopes_nonneg hs) _))
  · rw [p.drop_red_full (h.unram hv) h.width.le hw wide, T.len_iSup_slot _ (hs.mass.trans hw)]
    exact hC v (h.unram hv) α

theorem eventually_close [Curve.PacketFields] (hs : s.Valid W k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in cofinite, E.PGood q ∧
      ∀ (v : OAI.NumberTheory.RankCircuits.FinEmb T.big q) {s' α}, Coupling p W R k ⟨q,v⟩ s s' α →
        Close (p.A W) ⟨q,v⟩ ((p.tuner W R).sim s) ((p.tuner W R).sim s') α ε := by
  obtain ⟨C,hC⟩ := h.loss hs
  have pos := mul_pos hs.pos s.box.nuLo_pos
  filter_upwards [E.eventually_pgood, (tendsto_logPrime.const_mul_atTop pos).eventually
    (eventually_ge_atTop (2*C/ε^2))] with q hq ge
  refine ⟨hq, fun v s' α link => ?_⟩
  have hp : 0 < α := (mul_pos pos (logPrime_pos q)).trans_le link.grow
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (mul_pos hε hp).le
  refine (hC hq link hp).trans ?_
  have r := (div_le_iff₀ (by positivity : 0 < ε^2)).mp (ge.trans link.grow)
  exact (mul_le_mul_of_nonneg_left r hp.le).trans_eq (by ring)

end Page.Initial

end OAI.NumberTheory.BSD.RADCOM.Jet
