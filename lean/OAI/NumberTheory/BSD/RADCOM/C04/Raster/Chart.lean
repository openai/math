module
public import OAI.NumberTheory.BSD.RADCOM.C04.Raster.Diagram
import OAI.NumberTheory.BSD.RADCOM.C04.Jet.GeometryBasic

/-!
# Age charts at live indices

Fix a residual frame and point assignment to its axes. A chart on
a color slice is obtained by reading lower events on the residual
pages. All queries attached to the frame with matching active labels
can be read on that chart. This suffices also for pairs.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Raster

open Filter OAI.NumberTheory.HeckeWeil.AR Jet FA First

variable {s : Study} {x : TI} {B : Box} {k : ℕ} {v : QRow ℕ}
variable {i j : s.Ax} {P Q : s.Pt}

namespace Hatch
variable (h : Hatch s x) (hw : B.mass ≤ s.p.w x) (c : FA.Color s.E k)
variable {M : s.Ax → s.Pt} (hm : ∀ i, M i ∈ s.E.labels)

private lemma scale_color :
    ∀ᶠ n in s.U, (h.page n).scale (colorsOver _ c) = (s.arena x).portion s.E k := by
  filter_upwards [s.field_const k] with n hn
  rw [(h.page n).scale_colorsOver hn, h.rho, Arena.portion,
    ← Nat.card_eq_fintype_card, ← IsGalois.card_aut_eq_finrank]
  rfl

private def event (B : Box) (M : s.Ax → s.Pt) (V : Jet.Event s.Ax) : s.L :=
  h.take (fun n => (h.page n).event (s.p.w x) B (colorsOver _ c) (horiz _ M) V)

variable [GeometryAPI] [ProjectionAPI]
include hw hm

private def chart : Prechart s.L (Age.law B h.r.a) where
  lo := s.stem x
  hi := h.event c B M Set.univ
  scale := (s.arena x).portion s.E k
  scale_nonneg := div_nonneg h.live.ρ_pos.le (Nat.cast_nonneg _)
  Has e y := MeasurableSet e ∧ ∃ V, IsLowerSet V ∧
    e = Prod.snd ⁻¹' V ∧ y = h.event c B M V
  empty := by
    refine ⟨.empty, _, isLowerSet_empty, rfl, h.take_bot.symm.trans ?_⟩
    exact h.take_congr (.of_forall fun n => ((h.valid n).geo.event_empty hw _ _).symm)
  univ := ⟨.univ, _, isLowerSet_univ, rfl, rfl⟩
  nullMeasurable he := he.1.nullMeasurableSet
  len_eq := by
    rintro _ _ ⟨_, V, hv, rfl, rfl⟩
    rw [law_snd]
    apply h.len_take_eq
    filter_upwards [s.named M hm, h.scale_color c] with n hn hc
    rw [(h.valid n).geo.len_event hw _ hn hv, hc, h.span, mul_assoc]
  has_union := by
    rintro _ _ _ _ ⟨me, U, hu, rfl, rfl⟩ ⟨mf, V, hv, rfl, rfl⟩
    refine ⟨me.union mf, _, hu.union hv, rfl, (h.take_sup _ _).symm.trans ?_⟩
    exact h.take_congr ((s.named M hm).mono fun n hn =>
      ((h.valid n).geo.event_union hw _ hn hu hv).symm)
  has_inter := by
    rintro _ _ _ _ ⟨me, U, hu, rfl, rfl⟩ ⟨mf, V, hv, rfl, rfl⟩
    refine ⟨me.inter mf, _, hu.inter hv, rfl, (h.take_inf _ _).symm.trans ?_⟩
    exact h.take_congr ((s.named M hm).mono fun n hn =>
      ((h.valid n).geo.event_inter hw _ hn hu hv).symm)

/-- Chart shows all attached queries at the indicated labels. -/
private lemma chart_has {q : s.Addr} {a : s.Patch}
    (hq : q.Inks k) (ha : q.Attached h.r a) (he : ∀ j ∈ a.active, a.label j = M j)
    {β : ℝ} (hb : 0 < β) {A : Box} (hA : A.band = B.band) (ht : A.h ≤ B.h) :
    (h.chart hw c hm).Has (Age.simplex A.h (a.coef β)) (s.swatchC x c q β A) := by
  have hl : A ≤ B := ⟨hA.le, ht⟩
  rw [h.swatchC ((Box.mass_le_mass hl).trans hw) hq ha hb]
  have hc := a.coef_nonneg hb.le
  refine ⟨Age.measurableSet_simplex .., _, lower_levelTest hc A.h, rfl, h.take_congr ?_⟩
  filter_upwards [s.named M hm] with n hn
  refine Eq.trans ?_ ((h.valid n).geo.level_thin hw hl hA _ hn hc le_rfl).symm
  apply (h.valid n).geo.level_congr
  intro g _ l hne
  have hl : l ∈ a.active := by_contra fun hla => hne (by simp [Mask.coef, hla])
  exact congrArg _ (he l hl)

private lemma backs :
    Backs (s.arena x) (s.D.root x) k c (h.chart hw c hm) where
  pos := h.ready.apos
  lo := rfl
  scale := rfl
  bare {A} hA ht := by
    have d := h.chart_has hw c hm Query.inks_empty Query.attached_empty
      (by simp) one_pos hA ht
    simp only [Age.simplex, Mask.coef_empty, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero] at d
    exact d

private lemma tracks (hf : h.Focus j v) (hp : P ∈ fieldLabels s.E k) (he : M j = P) :
    Tracks (s.D.shoot x v) k c P (s.p.span x v) (h.chart hw c hm) j where
  span := hf.span.symm
  cone hA ht hb := by
    have d := h.chart_has hw c hm (Query.inks_column hf.probe hp)
      (Query.attached_column hf.row _) (by simp [he]) hb hA ht
    simp only [Age.simplex, Mask.coef_sum, Mask.score_single] at d
    exact d

omit hm

variable {h} in
lemma Focus.path (hf : h.Focus j v) (hp : P ∈ fieldLabels s.E k) :
    FA.Path (s.arena x) (s.p.span x v) (s.D.root x) (s.D.shoot x v) k c P B :=
  ⟨_, inferInstance, _, _, _, h.backs hw c (M := fun _ => P) (fun _ => ⟨k, hp⟩),
    h.tracks hw c _ hf hp rfl⟩

open QMat in
lemma pair_path (hd : h.r.φ = 1) (hij : i ≠ j)
    (hp : P ∈ fieldLabels s.E k) (hq : Q ∈ fieldLabels s.E k)
    {n : ℤ} (hn : n = 1 ∨ n = -1) :
    PairPath (s.arena x) (s.D.root x) (s.D.shoot x (unitRow i.val)) (s.D.shoot x (unitRow j.val))
      (s.p.span x (unitRow i.val)) (s.p.span x (unitRow j.val)) k c P Q B
      (fun β y => Tagged s.Z y ∧
        y ≤ (s.D.shoot x (unitRow i.val + n • unitRow j.val)).cone (P + n • Q) β B) := by
  have hf (l) : h.Focus l (unitRow l.val) :=
    ⟨probe_unitRow (Finset.mem_range.mpr l.isLt), Frame.row_id hd l⟩
  have he := Query.inks_pair hp hq i j
  have ha : (Query.axis (.pair i j P Q)).Attached h.r (.pair i j P Q) :=
    .inl ⟨rfl, .inr hd⟩
  have hm := he.test.attached ha
  refine ⟨_, inferInstance, _, _, i, j, hij, h.backs hw c hm,
    h.tracks hw c hm (hf i) hp (Mask.label_pair_left ..),
    h.tracks hw c hm (hf j) hq (Mask.label_pair_right hij ..), ?_⟩
  intro β hb
  refine ⟨_, ?_, s.swatchC_tagged h.live.index hw he.test hb c,
    s.pair_swatch h.live hw c hij hp hq hn hb⟩
  simpa only [Age.simplex, Mask.coef_sum, Mask.score_pair hij, _root_.mul_add, ← add_assoc] using
    h.chart_has hw c hm he ha (fun _ _ => rfl) hb rfl le_rfl

end Hatch

end OAI.NumberTheory.BSD.RADCOM.C04.Raster
