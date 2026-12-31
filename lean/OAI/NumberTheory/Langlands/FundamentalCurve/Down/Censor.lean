module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.CensorAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.RankUpper.RankUpperUniversal
public import OAI.NumberTheory.Langlands.ExReg
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Rating
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Prod
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Slice
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Atelier.Tile
import OAI.NumberTheory.Langlands.ProtoResolution

/-! Cost on event intervals. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down
open MeasureTheory Set
open scoped ENNReal

private def spot (s t : ℝ) := if t ≤ 0 then t - s else s - t

private theorem triangle (s : ℝ) :
    2 * ∫⁻ t, ENNReal.ofReal (spot s t) = ENNReal.ofReal (s ^ 2) := by
  suffices e : ∫⁻ t, ENNReal.ofReal (spot s t) = ENNReal.ofReal (s ^ 2 / 2) by
    rw [e, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  have aux (a b : ℝ) (h : a ≤ b) (f : ℝ → ℝ) (c : Continuous f)
      (good : ∀ t ∈ Ioc a b, spot s t = f t ∧ 0 ≤ f t)
      (bad : ∀ t ∉ Ioc a b, spot s t ≤ 0)
      (eq : ∫ t in a..b, f t = s ^ 2 / 2) :
      ∫⁻ t, ENNReal.ofReal (spot s t) = ENNReal.ofReal (s ^ 2 / 2) := by
    rw [← eq, intervalIntegral.integral_of_le h,
      ofReal_integral_eq_lintegral_ofReal (c.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => (good t ht).2),
      ← lintegral_indicator measurableSet_Ioc]
    apply lintegral_congr
    intro t
    by_cases ht : t ∈ Ioc a b
    · rw [indicator_of_mem ht, (good t ht).1]
    · rw [indicator_of_notMem ht, ENNReal.ofReal_of_nonpos (bad t ht)]
  rcases le_total s 0 with h | h
  · refine aux s 0 h (fun t => t - s) (by fun_prop) ?_ ?_ ?_
    · intro t ht
      exact ⟨ite_eq_left ht.2, sub_nonneg.mpr ht.1.le⟩
    · intro t ht
      simp only [mem_Ioc] at ht
      unfold spot
      split <;> grind
    · rw [intervalIntegral.integral_sub (continuous_id'.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _), integral_id, intervalIntegral.integral_const]
      simp only [smul_eq_mul]
      ring
  · refine aux 0 s h (fun t => s - t) (by fun_prop) ?_ ?_ ?_
    · intro t ht
      exact ⟨ite_eq_right ht.1.not_ge, sub_nonneg.mpr ht.2⟩
    · intro t ht
      simp only [mem_Ioc] at ht
      unfold spot
      split <;> grind
    · rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
        (continuous_id'.intervalIntegrable _ _), integral_id, intervalIntegral.integral_const]
      simp only [smul_eq_mul]
      ring

theorem Rated.rent_eq {L Ω : Type} [Lattice L] [Ranked L] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {cell : Set Ω → L} {a : L → ℝ} {s : Ω → ℝ}
    (r : Rated μ cell a s) {E F} (h : Span E F) :
    rent a (cell E) (cell F) = ∫⁻ x in F \ E, ENNReal.ofReal (s x ^ 2) ∂μ := by
  have ke (t) : ENNReal.ofReal (kernel a (cell E) (cell F) t) =
      ∫⁻ x in F \ E, ENNReal.ofReal (spot (s x) t) ∂μ := by
    unfold spot kernel
    by_cases ht : t ≤ 0
    · simp only [ite_eq_left ht]
      rw [r.backs h, ofReal_integral_eq_lintegral_ofReal
        (f := fun x => max (t - s x) 0)
        (((integrable_const t).sub r.int).sup (integrable_const 0)).restrict
        (Filter.Eventually.of_forall fun _ => le_max_right _ _)]
      simp
    · simp only [ite_eq_right ht]
      rw [r.wins h, ofReal_integral_eq_lintegral_ofReal
        (f := fun x => max (s x - t) 0)
        ((r.int.sub (integrable_const t)).sup (integrable_const 0)).restrict
        (Filter.Eventually.of_forall fun _ => le_max_right _ _)]
      simp
  unfold rent
  simp_rw [ke]
  rw [lintegral_lintegral_swap,
    ← lintegral_const_mul' _ _ (by norm_num)]
  · simp_rw [triangle]
  · apply Measurable.aemeasurable
    unfold Function.uncurry spot
    apply Measurable.ennreal_ofReal
    have u : Measurable (fun p : ℝ × Ω => s p.2) := r.meas.comp (measurable_snd (α := ℝ))
    exact Measurable.ite (measurableSet_le measurable_fst measurable_const)
      (measurable_fst.sub u) (u.sub measurable_fst)

end OAI.NumberTheory.Langlands.FundamentalCurve.Down

/-! Universal filtrations on slices pay. Uses effective exact completion of Atelier. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down
open scoped Ac
open ED RankUpper

variable {G : Ac} [Abel G] {J : Type} {S : Atelier G J}
  {s : Pigment G} [Division] {d : Type} [Fintype d] {A : Diagram d G}

namespace Atelier

abbrev P (S : Atelier G J) := S.proto S.tr

@[instance_reducible] def target (h : S.Tints s) : Target S.P.B where
  scalar a x := S.P.arrow (h.good a (S.P.sym x))
  short := S.P.SES

omit [Division] in
theorem effective [ExRegAPI] (h : S.Tints s) : (target h).Effective where
  scalar_add a b x := S.P.ext (h.add a b (S.P.gen x))
  scalar_mul a b x := S.P.ext (h.mul a b (S.P.gen x))
  scalar_one x := S.P.ext (h.one (S.P.gen x))
  natural a _ _ f := S.P.ext (h.natural a (S.P.gen.map f))
  realization := by
    obtain ⟨C, _, i, hi, _⟩ := ProtoAdd.Saturated.resolution (P := S.P) (S.saturated S.tr)
    refine ⟨⟨C, i, fun _ _ => ⟨fun _ _ e => hi.resolves.faithful e, fun x => hi.resolves.full x⟩,
      fun _ _ => hi.ses.symm, ?_, .inr (fun _ _ m _ => hi.resolves.sub _ m)⟩⟩
    intro X Y f g e
    exact hi.resolves.sub f
      ((show (f ≫ₐ g).Monic by rw [e]; exact (IsoA.refl _).hom_monic).of_seq)

@[instance_reducible] def lift (T : S.Table A) : Diagram d S.P.B where
  obj W := S.P.obj (T.m W)
  map f := S.P.arrow (T.sec f)

theorem paint_lift (h : S.Tints s) (T : S.Table A) (a : Sketches (gallery s) A) :
    Sketches (target h) (lift T) where
  id W := S.P.ext (a.id W)
  comp f g := S.P.ext (a.comp f g)
  add f g := S.P.ext (a.add f g)
  scalar W b := S.P.ext (a.scalar W b)
  short W u :=
    let i := T.sub W u
    let j := T.qu (W + twice u) u
    ⟨⟨i.monic, i.strict⟩, ⟨j.epic, j.strict⟩, (a.short W u).exact⟩

variable [Measured G]

def charge (x : S.P.B) := parcel (S.fees (S.P.sym x)) ⊥ ⊤

omit [Division] in
theorem sheets {h : S.Tints s} {x : S.P.B} {l} (m : Filtration (target h) x l) :
    S.Pages (S.P.sym x) ⊥ ⊤ (l.reverse.map charge) := by
  induction m with
  | @nil x e =>
    have v := congrArg S.P.gen.map e
    rw [AF.map_zero, AF.map_aid] at v
    have w := congrArg Mor.range v
    simp only [Mor.range_aid, Mor.range_zero] at w
    rw [w]; exact .empty _
  | @cons x y z l i p m _ ih =>
    change S.P.SES _ _ at m
    have k : S.Short S.tr (S.P.sym y) (S.P.sym x) (S.P.sym z)
        (S.P.gen.map i) (S.P.gen.map p) :=
      ⟨(sub_strict m.sm.monic).mpr m.sm.strict,
       (qu_strict m.se.epic).mpr m.se.strict, m.exact⟩
    rw [List.reverse_cons, List.map_append]
    exact k.pages_full ih (.single bot_le)

omit [Division]

open Spindle

variable {X Y : G} {x : S.M X} {y : S.M Y} {f : Mor X Y}

omit [Measured G] in
theorem subcopies (m : S.Sub S.tr x y f) (hx : ∀ j, S.d j x ⊤ = 0) (n : ℕ) :
    let z := copies (S.P.obj x) n
    (∀ j, S.d j (S.P.sym z) ⊤ = 0) ∧ ∃ c : Col, ∃ g,
      S.Sub S.tr (S.P.sym z) (S.col c y) g := by
  induction n with
  | zero =>
    refine ⟨fun j => ?_, Col.zero, _, (S.iso_refl _ S.nil).sub⟩
    change S.d j S.nil ⊤ = _
    have e : aid (0:G) = 0 := (IsZeroA.zero G).eq_from _
    have w := congrArg Mor.range e
    rw [Mor.range_aid, Mor.range_zero] at w
    rw [w, S.d_bot]
  | succ n ih =>
    obtain ⟨d, c, _, h⟩ := ih
    refine ⟨fun j => ?_, .plus .one c, _, m.map h⟩
    change S.d j (S.plus x (S.P.sym (copies (S.P.obj x) n))) ⊤ = 0
    rw [S.plus_top, hx, d, zero_add]

variable [S.Tame]

theorem charge_sub (m : S.Sub S.tr x y f) :
    charge (S.P.obj x) = parcel (S.fees y) ⊥ f.range := by
  let q := Sq.mono f m.monic
  have h : S.Part y x q := m.part
  change parcel (S.fees x) ⊥ ⊤ = _
  have lo : q.pull ⊥ = ⊥ := Sq.mono_lo ..
  have hi : q.pull ⊤ = f.range := Sq.mono_hi ..
  rw [← lo, ← hi]
  unfold parcel fees
  congr 1
  · rw [rk_pull, rk_pull]; ring
  · funext j; rw [h.pull, h.pull]; ring
  · funext j
    exact (rent_same (fun t => h.win_pull j t bot_le) (fun t => h.gain_pull j t _ _)).symm

end Atelier

namespace Cloth

open Atelier

theorem universal [ExRegAPI] [Division.Laws] [Measured G] [S.Tame]
    (h : S.Tints s) (F : Cloth S A) (ha : Sketches (gallery s) A)
    {detect a : J} {cross : ℝ → J} {r : Parcel J → ℝ}
    (pay : ∀ c, S.Pays (S.col c (F.m 0)) detect a cross r)
    {ws : List (Width d)} (hw : Universal ws) (K : F.Pool) :
    Funded (ws.reverse.map fun W => parcel (S.fees (F.m W)) ⊥ (K W)) detect a cross r := by
  let k := K.flat.toInvariant
  let B := lift (F.slice k)
  obtain ⟨n, hn⟩ := hw
  have sheets := Atelier.sheets (hn (effective h)
    (paint_lift h (F.slice k) (k.paints h.toTints F.patch ha)).pencil)
  have e : (fun W => charge (B W)) = (fun W => parcel (S.fees (F.m W)) ⊥ (K W)) := by
    funext W
    have eqn := charge_sub (F.slice_sub k W)
    rw [k.inc_range] at eqn
    exact eqn
  rw [← e]
  rw [← List.map_reverse, List.map_map] at sheets
  obtain ⟨d, c, g, m⟩ := subcopies (F.slice_sub k 0)
    (fun j => by rw [slice_total]; exact K.flat.zero j) n
  change S.Pages (S.P.sym (copies (S.P.obj (F.sliceM k 0)) n)) ⊥ ⊤ _ at sheets
  have pages := m.part.pages sheets
  rw [Sq.mono_pull, Sq.mono_pull, Mor.push_bot, Mor.push_top] at pages
  exact pay c pages (fun _ => S.d_bot ..) (fun j => by rw [(m.all j).degree]; exact d j)

end Cloth
end OAI.NumberTheory.Langlands.FundamentalCurve.Down

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open MeasureTheory RankUpper Filter
open scoped ENNReal

theorem ShowsAt.focus {J Ω Y L : Type} [Lattice L] [Ranked L] [MeasurableSpace Ω]
    [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : Measure Ω} [IsFiniteMeasure μ] {cell : Set Ω → L}
    {d : J → L → ℝ} {u : Ω → Y} {y : Y} {j : J} {r : ℝ}
    (h : ShowsAt μ cell d u y j r) {E} (pin : Pinch μ u y E) (hu : Measurable u) :
    Focus (fun n => μ.real (E n)) (fun n => parcel d (cell ∅) (cell (E n))) j r := by
  obtain ⟨f, hf, rfl, rate⟩ := h
  have e (n) : Span ∅ (E n) := ⟨.empty, pin.meas _, Set.empty_subset _⟩
  have sq : Continuous (fun x => f x ^ 2) := hf.pow 2
  have rent : ∀ᶠ n in atTop, rent (d j) (cell ∅) (cell (E n)) =
      ENNReal.ofReal (∫ x in E n, f (u x) ^ 2 ∂μ) := by
    filter_upwards [pin.integrable hu sq] with n hn
    rw [rate.rent_eq (e n), Set.sdiff_empty]
    exact (ofReal_integral_eq_lintegral_ofReal hn (.of_forall fun _ => sq_nonneg _)).symm
  constructor <;> dsimp only [parcel]
  · intro n
    rw [rate.size (e n), Set.sdiff_empty]
  · apply (pin.mean hu hf).congr
    intro n
    rw [rate.due (e n), Set.sdiff_empty]
    rfl
  · filter_upwards [rent] with n hn using hn.symm ▸ ENNReal.ofReal_ne_top
  · apply (pin.mean hu sq).congr'
    filter_upwards [rent] with n hn
    rw [hn, ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]

public theorem censorAPI [ED.Division] [ExRegAPI] [UniversalAPI] : CensorAPI where
  rank := by
    intro _ G _ _ J S _ s h ι _ A F sk β d a b z curve pay Ω Y _ _ _ _ μ _ u hu y E pin
      cell bot X Y' B M scores seen
    apply UniversalAPI.rank_le scores
    intro ws hw
    let p W n := parcel (S.fees (F.m W)) ⊥ (cell (E n) W)
    have lift W {j r} (s : ShowsAt μ (fun e => cell e W) (S.fees (F.m W)) u y j r) :
        Focus (fun n => μ.real (E n)) (p W) j r := by
      simpa [bot] using s.focus pin hu
    have m := funding_slope pin.pos
      (fun W => lift W (seen W).2.1) (fun W => lift W (seen W).2.2.1)
      (C := B) (fun W => lift W (seen W).2.2.2.1)
      (fun W => lift W (seen W).1.choose_spec)
      (curve := curve) (fun t ht W => lift W ((seen W).2.2.2.2 t ht))
      (fun n => F.universal h sk pay hw (cell (E n)))
    rw [List.map_reverse, List.sum_reverse] at m
    exact m

end OAI.NumberTheory.Langlands.FundamentalCurve.Down
