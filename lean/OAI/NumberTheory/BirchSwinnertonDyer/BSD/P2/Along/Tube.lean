module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Along.Half
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Along.Pairs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Estimates
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Place.Size
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Below
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Guard.Orbit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesWidth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TimeCell.CellsGeo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Bands

/-!
# Moving poles across a fine edge
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Along

open Filter Topology
open scoped Classical

open Real Set

/-- Generation of moves across the edge by guards. -/
inductive Across (p : Seam) : Pole → Pole → Prop
  | basic {X Y : Pole} (hX : 0 ≤ X) (hY : 0 ≤ Y)
      (test : p.Side X Y ∨ (X.IsPin ∧ Guards (.ofSeam p) (.ofX X) Y)) : Across p X Y
  | add {X Y X' Y'} : Across p X Y → Across p X' Y' → Across p (X+X') (Y+Y')

def Movable (T : TubeSeq) (X : Pole) : Prop :=
  ∀ ε > 0, ∀ᶠ n in atTop, ∃ Y ≥ X, Y.width ≤ X.width + ε ∧ Across (T.edge n) X Y


open Guard

variable {F K : Level} {δ z h : ℝ} {p : Seam}

/-! ## The guards at places -/

private lemma Fine.rad (f : Fine F δ z h p) (x : TimeAxis) (hx : 0 < p x) : x.R ≤ exp δ :=
  exp_le_exp.mpr ((le_abs_self _).trans ((f.support x hx.ne').1.trans
    (half_le_self f.pos.le)))

private lemma Fine.one (f : Fine F δ z h p) (x : F.Time) (hx : 0 < p.down F x) : x.g = 1 :=
  (congrArg TimeType.g (F.resTime_liftTime x)).symm.trans
    (f.support (F.liftTime x) hx.ne').2

private lemma unique (f : Fine F δ z h p) (w : FPlace F)
    {x y : F.Time} (o : SameOrbit w x y)
    (hx : 0 < p.down F x) (hy : 0 < p.down F y) : x = y := by
  have span (u : F.Time) (hu : 0 < p.down F u) : |u.t| ≤ δ/2 :=
    (f.support (F.liftTime u) hu.ne').1
  have close : |y.t-x.t| ≤ δ := (abs_sub _ _).trans (by linarith [span x hx, span y hy])
  have gap : δ < log 2 := (lt_log_iff_exp_lt (by norm_num)).mpr (exp_lt_two f.pos f.small)
  exact TimeType.ext (o.t_eq ((close.trans_lt gap).trans_le (log_two_le_period w)))
    ((f.one x hx).trans (f.one y hy).symm)

private lemma arch_room (d : 0 < δ) (small : δ ≤ 1/100) :
    δ/4 ≤ 1 - exp (δ/2-δ) := by
  rw [show δ/2-δ = -(δ/2) by ring, exp_neg, le_sub_comm, ← one_div,
    div_le_iff₀ (exp_pos _)]
  nlinarith [add_one_le_exp (δ/2)]

private def fee (v : Place ℚ) : ℝ := max 8 (2 * log v.size)

private lemma pin (f : Fine F δ z h p) (v : Place F)
    {A : Pole} {s : ℝ} (bd : ∀ w, A.down F w ≤ s) :
    cost F v (.ofSeam p) (.ofX A) ≤
      ENNReal.ofReal (exp δ * s + fee (v.below ℚ) * h) := by
  have hh := f.height_pos
  have d := f.pos
  have y (x : TimeAxis) : x.R * p x ≤ 2*h := by
    have hh := f.sup x⁻¹
    rw [← f.self, Seam.toProfile_transpose, Profile.transpose_apply] at hh
    simpa using hh
  cases v with
  | finite v =>
    refine cost_fin_unique_pin (fun x hx _ y o hy => unique f v o hx hy) ?_
    intro x hx ha
    refine add_le_add
      (mul_le_mul (f.rad (F.liftTime x) hx) (bd _) ha.le (exp_pos _).le) ?_
    have idx : (1:ℝ) ≤ index v := by exact_mod_cast index_pos v
    have pp := period_pos v
    have coeff : 2 * period v ≤ fee ((Place.finite v).below ℚ) := by
      refine le_trans ?_ (le_max_right ..)
      rw [Place.below_finite, Place.size_finite, period, ← FPlace.p_below ℚ v]
      exact le_rfl
    calc
      _ ≤ period v * (2*h) := mul_le_mul
        (div_le_self pp.le idx) (y (F.liftTime x)) (mul_nonneg x.R_pos.le hx.le) pp.le
      _ = (2 * period v) * h := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right coeff hh.le
  | infinite v =>
    refine (cost_arch_span_pin (show -(δ/2) ≤ δ/2 by linarith) (show δ/2 < δ by linarith)
      f.nonneg (by positivity : 0 ≤ 2*h)
      (fun x hx => abs_le.mp (f.support x hx.ne').1) y (fun _ => bd _)).trans
        (ENNReal.ofReal_le_ofReal (add_le_add le_rfl ?_))
    have room := arch_room d f.small
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (show 8 ≤ fee _ from le_max_left ..) hh.le)
    rw [div_le_iff₀ (by linarith)]
    nlinarith

private lemma across_place (f : Fine F δ z h p)
    (hK : K ≤ F) (w : Place K) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (err : exp δ * s + fee (w.below ℚ) * h ≤ t) :
    Across p (s • (Cell.place K w).pole) (t • (Cell.place K w).pole) := by
  let c := (Cell.place K w).pole
  have lev : c.AtLevel K := Cell.atLevel _
  have place : c.IsPin := Cell.isPin_place K w
  have hy : 0 ≤ t • c := smul_nonneg ht (Cell.pole_nonneg _)
  refine .basic (smul_nonneg hs (Cell.pole_nonneg _)) hy (.inr
    ⟨place.smul s, F, hy, place.smul t, (Rx.atLevel_ofSeam ..).mpr f.level,
      (Rx.atLevel_ofX ..).mpr ((lev.mono hK).smul s), (lev.mono hK).smul t, ?_⟩)
  intro v
  by_cases e : Level.below hK v = w
  · have eb : v.below ℚ = w.below ℚ := by rw [← e, Level.below_base]
    rw [Pole.down_smul, lev.down_of_le hK, Pole.down_place, _root_.ite_eq_left e, mul_one]
    refine (pin f v (s := s) ?_).trans (ENNReal.ofReal_le_ofReal (by rwa [eb]))
    intro u
    rw [Pole.down_smul, lev.down_of_le hK, Pole.down_place]
    split <;> simp [hs]
  · refine le_trans (cost_zero_pin ?_).le bot_le
    intro x hx
    rw [f.one x hx, one_smul, Pole.down_smul, lev.down_of_le hK, Pole.down_place, _root_.ite_eq_right e, mul_zero]
    exact lt_irrefl _

/-! ## The guards at anchors -/

private lemma across_time (f : Fine F δ z h p)
    (c : TimeCell) (hK : c.F ≤ F) {s : ℝ} (hs : 0 < s) :
    ∃ Y ≥ s • c.pole,
      Y.width = exp δ * (s + 2*h) * ((c.b + δ - (c.a - δ)) / c.F.degree) ∧
      Across p (s • c.pole) Y := by
  have hδ := f.pos.le
  have := f.height_pos
  have hh : 0 ≤ 2*h := by positivity
  let X : Tick := ⟨c,s,hs⟩
  let d : TimeCell := ⟨c.F,c.g,c.a - δ,c.b + δ,by linarith [c.lt]⟩
  let Y : Tick := ⟨d,exp δ * (s + 2*h), by positivity⟩
  refine ⟨Y.pole, show X.pole ≤ Y.pole from ?_, ?_,
    .basic X.nonneg Y.nonneg (.inl ⟨X.isAnchor,Y.isAnchor,?_⟩)⟩
  · rintro (w|u)
    · rw [X.isAnchor w,Y.isAnchor w]
    by_cases hu : u ∈ X.cell.set
    · have hx : u ∈ Y.cell.set := ⟨⟨(sub_le_self c.a hδ).trans hu.1.1,
        hu.1.2.trans_le (le_add_of_nonneg_right hδ)⟩,hu.2⟩
      rw [X.pole_inr, Y.pole_inr, _root_.ite_eq_left hu, _root_.ite_eq_left hx]
      exact (le_add_of_nonneg_right hh).trans
        (le_mul_of_one_le_left (add_nonneg hs.le hh) (one_le_exp hδ))
    · rw [X.pole_inr, _root_.ite_eq_right hu]
      exact Y.nonneg _
  · rw [Tick.pole, Pole.width_smul, TimeCell.width_pole]
    rfl
  · intro u v huv hx
    have hu := Tick.thick_pos (x := X).mp hx
    have hp := (Profile.thick_pos ..).mp huv
    have hy : v ∈ Y.cell.set := by
      obtain ⟨ht,hg⟩ := f.support (u/v) hp.ne'
      rw [TimeType.div_t,abs_le] at ht
      change u ∈ c.set at hu
      have ge : c.F.res (u/v).g = 1 := by rw [← Level.restr_res hK, hg,map_one]
      rw [TimeType.div_g, map_div, div_eq_one] at ge
      refine ⟨show c.a - δ ≤ v.t ∧ v.t < c.b + δ from ?_, ge.symm.trans hu.2⟩
      constructor <;> linarith [hu.1.1,hu.1.2]
    have hr : u.R ≤ v.R * exp δ := by
      rw [mul_comm, ← div_le_iff₀ v.R_pos, ← TimeType.div_R]
      exact f.rad _ hp
    change _ + X.pole.thick u ≤ _
    rw [Tick.thick_eq hu, Tick.thick_eq hy, Profile.thick, ← mul_add, add_comm _ X.depth]
    change u.R * (s + p (u/v)) ≤ v.R * (exp δ * (s + 2*h))
    rw [← mul_assoc]
    exact mul_le_mul hr (add_le_add le_rfl (f.sup _)) (by positivity) (by
      have := v.R_pos; positivity)

/-! ## Summing the comparisons -/

private lemma movable_zero (T : TubeSeq) : Movable T 0 := fun ε hε =>
  Eventually.of_forall fun n => ⟨_, le_rfl, le_add_of_nonneg_right hε.le,
    .basic le_rfl le_rfl (.inl ⟨.zero,.zero,(fun _ _ _ h => by simp at h)⟩)⟩

private lemma movable_add {T : TubeSeq} {A B} (ha : Movable T A) (hb : Movable T B) :
    Movable T (A+B) := by
  intro ε hε
  filter_upwards [ha _ (half_pos hε), hb _ (half_pos hε)] with n
  rintro ⟨X,ax,ex,mx⟩ ⟨Y,by',ey,my⟩
  refine ⟨_, add_le_add ax by', ?_, mx.add my⟩
  rw [Pole.width_add, Pole.width_add]
  linarith

structure Efficient (T : TubeSeq) : Prop where
  self (n) : (T.edge n).transpose = T.edge n
  mu (n) : (T.edge n).mu = T.z n
  energy : Tendsto (fun n => (T.edge n).energy / T.z n) atTop (𝓝 0)
  move (X) : 0 ≤ X → Movable T X

theorem efficient_tube : ∃ T : TubeSeq, T.Samples ∧ Efficient T := by
  obtain ⟨T,F,d,u,cof,lim,fine⟩ := fine_tube
  refine ⟨T,samples lim fine,fun n => (fine n).self, fun n => (fine n).mu, ?_, ?_⟩
  · exact squeeze_zero
      (fun n => div_nonneg (Profile.energy_nonneg _) (T.z_pos n).le)
      (fun n => (div_le_iff₀ (T.z_pos n)).mpr (fine n).energy) lim
  intro X hX
  suffices cells : ∀ (c : Cell) (s : ℝ), 0 ≤ s → Movable T (s • c.pole) by
    obtain ⟨_,S,part,h⟩ := X.exists_adapted
    rw [h.expand part]
    exact Finset.sum_induction _ (Movable T) (fun _ _ => movable_add) (movable_zero T)
      (fun _ _ => cells _ _ (hX _))
  intro c s hs
  rcases hs.eq_or_lt with h|h
  · rw [← h, zero_smul]; exact movable_zero T
  intro ε hε
  have hl : Tendsto u atTop (𝓝 0) :=
    squeeze_zero (fun n => (fine n).height_pos.le) (fun n => (fine n).height_le) lim
  have cv (f : ℝ × ℝ → ℝ) (hf : Continuous f) (hz : f (0,0) = (s • c.pole).width) :
      ∀ᶠ n in atTop, f (d n,u n) ≤ (s • c.pole).width + ε :=
    (hf.continuousAt.tendsto.comp (lim.prodMk_nhds hl)).eventually (ge_mem_nhds (by linarith))
  cases c with
  | time c =>
    let f (x : ℝ × ℝ) := exp x.1 * (s + 2*x.2) * ((c.b + x.1 - (c.a - x.1)) / c.F.degree)
    filter_upwards [cof.eventually (eventually_ge_atTop c.F),
      cv f (by unfold f; fun_prop) (by simp [f,Cell.mass,TimeCell.mass,TimeCell.dur])] with n hn bd
    obtain ⟨Y,hy,e,my⟩ := across_time (fine n) c hn h
    exact ⟨Y,hy,e.trans_le bd,my⟩
  | place K w =>
    let t (x : ℝ × ℝ) := max s (exp x.1 * s + fee (w.below ℚ) * x.2)
    filter_upwards [cof.eventually (eventually_ge_atTop K),
      cv (fun x => t x * (Cell.place K w).pole.width) (by unfold t; fun_prop) (by simp [t])]
      with n hn bd
    have ht : s ≤ t (d n,u n) := le_max_left ..
    refine ⟨_, smul_le_smul_of_nonneg_right ht (Cell.pole_nonneg _), ?_,
      across_place (fine n) hn w hs (hs.trans ht) (le_max_right ..)⟩
    rwa [Pole.width_smul]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Along
