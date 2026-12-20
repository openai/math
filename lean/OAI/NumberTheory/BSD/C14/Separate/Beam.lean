module

public import OAI.NumberTheory.BSD.Central.Arith.Defs
public import OAI.NumberTheory.BSD.C14.Separate.Lights
public import OAI.NumberTheory.BSD.C14.Separate.LocalPeak
public import OAI.NumberTheory.BSD.C07.Horiz.Packets.LawSpec
import OAI.NumberTheory.BSD.AG.Deck.Field
import OAI.NumberTheory.ShaFiniteness.Twist.Grid

/-!
# Illuminated horizontal markers (single column)

At a return scale, choose a field containing i and defining the full
torsion grid. This suffices to set up archimedean sectors and lenses
for **all** the necessary marker tests at this scale.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.C14.Separate
open RankCircuits RankCircuits.EC ShaFiniteness Stage Obj AG Lit Horiz

@[implicit_reducible, expose] def spots (S : ArithSys) (E : Geo) (F : Amb) [NumberField F] :
    StageLights S.A (Spot F none) where
  lens v := E.auto (Peaks.sigma v)
  place := S.spot
  root := S.rat none
  splits := S.splits F none
  n := S.n_rat _

structure Beam (s : Seed) (E : Geo) (F : Amb) (u : Param) : Prop where
  I : Complex.I ∈ F
  grid_le : grid u.D ≤ Defined E F
  jet : jetCost E ≤ s.C
  decay : 4 ≤ peakRate E * s.C ^ 2

theorem beam_seed [PeakAPI] (E : Geo) :
    ∃ s : Seed, ∀ u, ∃ (F : Amb) (_ : NumberField F), Beam s E F u := by
  obtain ⟨s, hs⟩ := Seed.exists_C (max (max 1 (jetCost E)) (4 / peakRate E))
    ((le_max_left ..).trans (le_max_left ..))
  refine ⟨s, fun u => ⟨gaussField ⊔ gridField E u.D, inferInstance,
    gaussField_le_iff.mp le_sup_left, gridField_le.mp le_sup_right, ?_, ?_⟩⟩
  · rw [hs]; exact (le_max_right ..).trans (le_max_left ..)
  · exact (div_le_iff₀' (peakRate_pos E)).mp <|
      ((le_max_right ..).trans hs.ge).trans (le_self_pow₀ s.cost.1 (by decide))

variable {s : Seed} {E : Geo} {F : Amb} {u : Param} {n d : ℕ} {a b r : ℝ}

section Charge
open Real

private lemma tangent {w y t : ℝ} (hw : 0 < w) (hy : 0 < y) (ht : 0 ≤ t) :
    logBall w t ≤ y + t * log (w / y) := by
  rcases ht.eq_or_lt with rfl | ht
  · simpa using hy.le
  have h : t * log (y/t) ≤ y - t :=
    (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy ht)) ht.le).trans_eq <| by
      rw [mul_sub, mul_div_cancel₀ _ ht.ne', mul_one]
  unfold logBall
  rw [show exp 1 * w / t = exp 1 * (y/t) * (w/y) by field_simp,
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_exp]
  linarith

theorem sum_cost [PktAPI] (beam : Beam s E F u) {w : ℝ}
    (fit : Fits s u n d w a b r) {t : Fin d → ℝ} (ht : 0 ≤ t) (hs : ∑ i, t i ≤ a) :
    ∑ i, jetCost E * logBall w (t i) ≤ 1/r := by
  let y := a / d
  have hw : 0 < w := one_pos.trans_le fit.width
  have hd : (1:ℝ) ≤ d := by exact_mod_cast fit.dpos
  have hd0 := one_pos.trans_le hd
  have hy : 0 < y := div_pos fit.apos hd0
  have hyw : y ≤ w :=
    (div_le_self fit.apos.le hd).trans <| fit.shallow.trans ((by norm_num : (0.1:ℝ) ≤ 1).trans fit.width)
  have hlog := Real.log_nonneg ((one_le_div hy).mpr hyw)
  rw [← Finset.mul_sum]
  apply le_trans _ fit.charge_le
  rw [charge, mul_assoc]
  calc
    _ ≤ jetCost E * (a * (1 + log (w/y))) := by
      apply mul_le_mul_of_nonneg_left _ (jetCost_nn E)
      apply le_trans (Finset.sum_le_sum fun i _ => tangent hw hy (ht i))
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_div_cancel₀ _ hd0.ne', ← Finset.sum_mul,
        mul_add a, mul_one]
      gcongr
    _ ≤ _ := by
      have ha := fit.apos
      have hc := one_pos.trans_le s.cost.1
      gcongr
      · exact beam.jet
      · rw [← log_exp 1, ← log_mul (by positivity) (by positivity)]
        rw [show w/y = w*d/a by rw [show y = a/d from rfl]; field_simp, ← mul_div_assoc, ← mul_assoc]
        gcongr
        exact exp_one_lt_d9.le.trans (by norm_num)

end Charge

variable {w : ℚ} (S : ArithSys)

lemma Fits.width_pos (fit : Fits s u n d w a b r) : 0 < w :=
  Rat.cast_pos.mp (one_pos.trans_le fit.width)

lemma Fits.err_le {w : ℝ} (fit : Fits s u n d w a b r) : 1/r ≤ 1 :=
  one_div_le_one_div_of_le one_pos
    ((Real.one_le_exp (by norm_num)).trans fit.big) |>.trans_eq one_div_one

/-- Single marker. -/
@[expose] def lamp (E : Geo) (w : ℚ) (g : u.Γ) (t : ℝ) : (Horiz.Z S.coord w).DCut :=
  pkt S.coord E w (u.asDyad g) t

open scoped HeckeWeil.AR.DualLen in
lemma lamp_span [PktAPI] [PktLawAPI] (E : Geo) (hw : 0 < w) (hn : 0 < n) (hn' : n ∣ u.D)
    {t : ℝ} (ht : (w:ℝ) / (n:ℝ)^2 ≤ t) (x : u.Γ) :
    (⨆ g, ⨆ (_ : n • (g-x) = 0), lamp S E w g t) = ⊤ := by
  let : NeZero n := ⟨hn.ne'⟩
  let emb := (Grid.ofPair (n := u.D)).symm.toAddMonoidHom.comp
    (AddSubgroup.inclusion (grid_mono hn'))
  have hej : Function.Injective emb :=
    Grid.ofPair.symm.injective.comp (AddSubgroup.inclusion_injective _)
  let P := (dyadPanel S.coord E hw).relabel
    (⟨fun g => u.asDyad (emb g + x), fun _ _ h =>
      hej (add_right_cancel (u.asDyad_injective h))⟩ : Grid n ↪ Dyad)
  have h : (Finset.univ.sup fun g => P.pkt g t) = ⊤ := by
    apply P.span
    rw [Finset.sum_const, Finset.card_univ, Grid.card, nsmul_eq_mul, Nat.cast_pow]
    exact (div_le_iff₀' (by positivity : 0 < (n:ℝ)^2)).mp (ht.trans (le_max_left ..))
  apply top_unique
  rw [← h]
  refine Finset.sup_le fun g _ => le_iSup₂_of_le (emb g + x) ?_ le_rfl
  have hz : n • g = 0 := Subtype.ext g.property
  rw [add_sub_cancel_right, ← map_nsmul, hz, map_zero]

/-- Needed consequence of semistable shift. -/
@[expose] def LampTwists : Prop :=
  ∀ {B : S.A.Bundle}, B.Neutral → ∀ c : ℝ,
    (S.coord.tw (c • Budget.rat (some Peaks.two)) B).Semistable c

section Unary
open Real

variable [NumberField F]

private def color (s : Seed) (E : Geo) (u : Param) (w : ℚ)
    (v : Spot F none) (z : Pt) : Set u.Γ :=
  {g | dist (E.auto (Peaks.sigma v) (u.asDyad g)) z ≤ s.C / √w}

variable [PeakAPI] [AC.Coord.LocalAPI]

open scoped Classical in
def unary (beam : Beam s E F u) (hw : 0 < w) :
    Lighting (spots S E F) (Horiz.Z S.coord w) u 1 (2*s.C / √w) where
  Block := Set u.Γ
  near v b g := g 0 ∈ b ∧ ∃ z, color s E u w v z = b
  close v b g g' h h' j := by
    obtain ⟨hg,z,rfl⟩ := h
    rw [Subsingleton.elim j 0, mul_div_assoc, two_mul]
    exact (dist_triangle _ z _).trans (add_le_add hg ((dist_comm ..).le.trans h'.1))
  proj v := Peaks.block S.coord E w v (color s E u w v)
  total v := Peaks.sum_block S.coord E w hw beam.I v _
  orth v _ _ h := (Peaks.block_mul S.coord E w hw beam.I v _ _ _).trans (ite_eq_right h)
  free v := Peaks.block_free S.coord E w hw beam.I v _

omit [NumberField F] [AC.Coord.LocalAPI] in
private lemma far (beam : Beam s E F u) (hw : 0 < w)
    {δ : ℝ} (h : ¬ δ ≤ s.C / √w) : 4 ≤ peakRate E * w * δ^2 := by
  have wc : (0:ℝ) < w := Rat.cast_pos.mpr hw
  have hh := (div_le_iff₀' (sqrt_pos.mpr wc)).mp (not_le.mp h).le
  have hh' := pow_le_pow_left₀ (zero_le_one.trans s.cost.1) hh 2
  rw [mul_pow, sq_sqrt wc.le] at hh'
  rw [mul_assoc]
  exact beam.decay.trans (mul_le_mul_of_nonneg_left hh' (peakRate_pos E).le)

variable [PktAPI] [JetMatAPI]

lemma unary_generator (h : LampTwists S) (beam : Beam s E F u)
    (hw : 0 < w) (g : Site u 1) {t c : ℝ} (ht : 0 ≤ t) (htw : t ≤ w) (ht1 : t ≤ 1)
    (hc : jetCost E * logBall w t ≤ c) :
    (unary S beam hw).Generator c g (lamp S E w (g 0) t) := by
  obtain ⟨B,f,hB,hf,hkill⟩ := Peaks.generator S.coord E w hw beam.I
    (beam.grid_le (u.asDyad_mem (g 0))) (Dyad.horiz_height E _) ht htw ht1
  refine ⟨_, f, _, hc, h hB _, hf, ?_⟩
  rintro v b hd
  apply hkill v (color s E u w v) b
  rintro z rfl
  exact far beam hw fun h' => hd ⟨h', z, rfl⟩

theorem unary_enough [PktLawAPI] (h : LampTwists S) (beam : Beam s E F u)
    (fit : Fits s u n 1 w a b r) :
    (unary S beam fit.width_pos).Enough n (1/r) (fun g => lamp S E w (g 0) a) where
  lo := (one_div_pos.mpr fit.rpos).le
  hi := fit.err_le
  neutral := neutral_Z S.coord w
  pos := by rw [rank_Z S.coord fit.width_pos]; exact one_pos.trans_le fit.width
  gen g := by
    have ha1 : a ≤ 1 := fit.shallow.trans (by norm_num)
    have hc : jetCost E * logBall w a ≤ 1/r := by
      simpa using sum_cost beam fit (t := fun _ => a) (fun _ => fit.apos.le) (by simp)
    exact ⟨Unit, fun _ => _, iSup_const.symm, fun _ =>
      unary_generator S h beam _ g fit.apos.le (ha1.trans fit.width) ha1 hc⟩
  spans offset := by
    apply top_unique
    rw [← lamp_span S E fit.width_pos fit.npos fit.divides (t := a)
      (by simpa using fit.grid) (offset 0)]
    refine iSup₂_le fun x hx => le_iSup₂_of_le (fun _ => x) ?_ le_rfl
    unfold GridCell
    funext i
    rw [Subsingleton.elim i 0]
    exact hx

end Unary

end OAI.NumberTheory.BSD.C14.Separate
