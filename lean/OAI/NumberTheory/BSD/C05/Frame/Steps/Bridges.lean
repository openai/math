module
import OAI.NumberTheory.BSD.C05.Energy.Grad.Window
import OAI.NumberTheory.BSD.C05.Energy.Continuity
import OAI.NumberTheory.BSD.Prob.Energy.Domain
public import OAI.NumberTheory.BSD.C05.Energy.Grad.API
public import OAI.NumberTheory.BSD.C05.Frame.Steps.Spin
public import OAI.NumberTheory.BSD.C05.Frame.Steps.Wallet

noncomputable section
set_option autoImplicit false
open Filter Topology OAI.NumberTheory.HeckeWeil.AR
open scoped RealInnerProductSpace
open scoped OAI.NumberTheory.BSD.GFrame.Studio.Fast

namespace OAI.NumberTheory.BSD.GFrame.Bridges
open Paints

/-! ## Objectives with list charges -/

section Wallet
variable (T : Studio) {X Y : T.P.Swatch} {xs : List T.F}

private def askList (X : T.P.Swatch) (xs : List T.F) := ask X xs.get 1

private lemma good (hX : 0 ≤ X) (hxs : T.okList xs) :
    (askList T X xs).On T.d.Regular :=
  Request.on_ask hX (fun _ => hxs _ (List.get_mem ..)) (fun _ => zero_le_one)

private lemma valid (hX : 0 ≤ X) (xs : List T.F) : T.d.OK (askList T X xs) :=
  T.ei.finite.ok (ask_nonneg _ hX fun _ => zero_le_one)

private lemma sum_ref {α : Type*} (l : List α) {β : Type*} [AddCommMonoid β] (f : α → β) :
    ∑ i, f (l.get i) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    change ∑ i : Fin (l.length+1), f ((a :: l).get i) = _
    rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons, ← ih]
    rfl

private lemma cost_eq (X : T.P.Swatch) (xs : List T.F) (y : T.F) :
    T.cost X xs y = T.d.eval (askList T X xs) y := by
  rw [askList, T.d.eval_ask, Studio.cost, Studio.charge, T.D_eq]
  simp only [Pi.one_apply, one_mul, ← sum_ref]

private lemma obj_eq (X : T.P.Swatch) (xs : List T.F) (y : T.F) :
    T.obj X xs y = 2 * T.d.obj (askList T X xs) y := by
  rw [Studio.obj, cost_eq, MatrixDegree.obj]; ring

private lemma size_q (hX : 0 ≤ X) (xs : List T.F) :
    size (T.q X xs)^2 = 2 * T.d.energy (askList T X xs) :=
  (valid T hX xs).size_sq

private lemma guaranty_bound (hX : 0 ≤ X) (hxs : T.okList xs) (hY : 0 ≤ Y) :
    T.guaranty X Y xs ≤ T.D (T.q X xs) Y := by
  have h := T.ei.pay_le_eval T.closed (good T hX hxs) (Request.on_bare hY)
  rw [T.d.eval_bare, T.d.pay_bare_right, askList, ask_fst, Request.ask_tally] at h
  simp only [Pi.one_apply, one_mul] at h
  rw [Studio.guaranty, ← sum_ref]
  exact h

end Wallet

public theorem wallet : Studio.Wallet where
  zero_ok T := T.d.regular_zero
  q_nil T X := by simp [Studio.q, ask_eq, T.G_eq]
  q_ok T _ _ hX hxs := (T.ei.attains T.closed (good T hX hxs)).regular
  q_hit T _ _ hX hxs := by rw [cost_eq]; exact (T.ei.attains T.closed (good T hX hxs)).eval_eq
  q_support T _ _ _ hX hxs hy := by
    rw [cost_eq]
    exact (T.ei.attains T.closed (good T hX hxs)).eval_le_pair hy
  q_guaranty T := guaranty_bound T

/-! ## Spin (two charges and opposite mixed signs) -/

section Spin
private def two {α : Type*} (F J : α) : Bool → α
| true => F
| false => J

variable (T : Studio)

private lemma eval_two (X : T.P.Swatch) (F J : T.F) (a : ℝ) (x : T.F) :
    T.d.eval (ask X (two F J) fun _ => a) x = T.D x X + a * (pair F x + pair J x) := by
  rw [T.d.eval_ask, Fintype.sum_bool, mul_add, T.D_eq]
  rfl

private lemma pay_two (X Y : T.P.Swatch) (F J : T.F) (a u : ℝ) :
    T.d.pay T.e (ask X (two F J) fun _ => a) (ask Y (two F J) fun _ => a*u^2) =
      T.e X Y + a * (T.D F Y + T.D J Y) + a*u^2 * (T.D F X + T.D J X) +
      (a*u)^2 * size (cadd F J)^2 := by
  rw [T.d.pay_ask, size_sq_cadd]
  simp only [Fintype.sum_bool, two, pair_self, pair_comm J F, T.D_eq]
  ring

private lemma tax_two (Z : T.P.Swatch) (F J : T.F) (c : ℝ) :
    T.d.tax (ask Z (two F J) (two (-c) c)) =
      (-2) * c * (T.D F Z - T.D J Z) + c^2 * dist F J ^ 2 := by
  rw [T.d.tax_ask, dist_sq_eq]
  simp only [Fintype.sum_bool, two, pair_self, pair_comm J F, T.D_eq]
  ring

private lemma usc :
    UpperSemicontinuousOn (fun z => T.D z.1 z.2)
      ({x | T.ok x} ×ˢ Set.Ici 0) := by
  rintro ⟨x,X⟩ ⟨hx,hX⟩ b hb
  have hb' : X ⬝ₘ (T.d.spread x + (0:ℝ) • 1) < b := by rw [zero_smul,add_zero]; exact hb
  have h : Continuous (fun (ε : ℝ) => X ⬝ₘ (T.d.spread x + ε • 1)) := by fun_prop
  obtain ⟨ε,hε,hbε⟩ := (eventually_mem_nhdsWithin.and
    (((h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).eventually (gt_mem_nhds hb'))).exists
  have h₂ : Continuous (fun z : T.F × T.P.Swatch => z.2 ⬝ₘ (T.d.spread x + ε • 1)) := by fun_prop
  rw [eventually_nhdsWithin_iff]
  filter_upwards [(continuous_fst.tendsto (x,X)).eventually (T.ei.spread_usc T.closed hx hε),
    (h₂.tendsto (x,X)).eventually (gt_mem_nhds hbε)]
    with ⟨y,Y⟩ hu hbY ⟨hy,hY⟩
  exact (T.P.dot_mono_right (show 0 ≤ Y from hY) (hu hy)).trans_lt hbY

end Spin

public theorem spin : Studio.State.Spin where
  usc s := usc s.here
  obtain_pay := by
    intro T s i x y a ha u F J hF hJ
    let X := s.here.P.probe i x
    let q := ask X (two F J) (fun _ => a)
    let B := s.here.d.opt q
    have hok (j : Bool) : s.here.ok (two F J j) := by cases j <;> assumption
    have opt : s.here.d.Attains q :=
      s.here.ei.attains s.here.closed (Request.on_ask (s.here.P.probe_nonneg i x) hok (fun _ => ha))
    refine ⟨B,⟨opt.regular, ?_, ?_⟩, ?_⟩
    · exact (eval_two s.here X F J a B).symm.trans opt.eval_eq
    · intro w hw
      exact (eval_two s.here X F J a w).symm.trans_le (opt.eval_le_pair hw)
    · have hb : 0 ≤ fun (_ : Bool) => a*u^2 := fun _ => mul_nonneg ha (sq_nonneg _)
      have hc (j : Bool) : two (-(a*u)) (a*u) j ^ 2 ≤ a * (a*u^2) := by
        cases j <;> simp only [two] <;> exact le_of_eq (by ring)
      have h := s.here.ei.pay_mix_le_eval (i := i) (x := x) (y := y) s.here.closed
        (Request.joint_ask (s.here.P.probe_nonneg i x) (s.here.P.probe_nonneg i y)
          (s.here.P.mix i x y) hok (a := fun _ => a) (fun _ => ha) hb hc)
        le_rfl le_rfl rfl
      rw [pay_two,tax_two,eval_two] at h
      exact h

/-! ## Geometry of the center in √mass coordinates -/

section Geometry
open ShaFiniteness
variable {T : Studio} (s : T.State)

private def scores : s.Z →ₗ[ℝ] (s.grade.I → ℝ) where
  toFun z i := z i / √(s.w i)
  map_add' x y := funext fun i => add_div (x i) (y i) _
  map_smul' r x := funext fun i => mul_div_assoc r (x i) _

private lemma mark (z : s.Z) : s.mark z = LatPi.central (scores s z) := rfl
private lemma slide (x : s.F) (z : s.Z) : s.slide x z = LatPi.slide (scores s z) x := rfl

private lemma cen_mark (z : s.Z) : s.cen (s.mark z) = z := by
  ext i
  rw [s.cen_apply, mark, LatPi.get_central, len_anchor, rate_F]
  change s.w i * (z i / √(s.w i)) / _ = _
  rw [← mul_div_assoc, div_div, ← sq, Real.sq_sqrt (s.w_pos i).le,
      mul_div_cancel_left₀ _ (s.w_pos i).ne']

private lemma pair_mark (x : s.F) (z : s.Z) :
    pair x (s.mark z) = ⟪s.cen x, z⟫ := by
  rw [mark, LatPi.pair_central, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [s.cen_apply, Real.inner_apply]
  change (z i / √(s.w i)) * _ = _
  ring

private lemma ok_mark (z : s.Z) : s.ok (s.mark z) :=
  (MatrixDegree.simple_central (T.d.cell s.regular) _).regular

private lemma D_mark (z : s.Z) (X : T.P.Swatch) :
    s.D (s.mark z) X = ⟪z, s.g X⟫ := by
  rw [s.D_eq, mark]
  change X ⬝ₘ (MatrixDegree.pi (T.d.cell s.regular)).spread _ = _
  rw [MatrixDegree.spread_central, Paint.dot_sum_right, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [← (T.d.cell s.regular i).total_smul_mean, s.mean_cell i,
    Paint.dot_smul_right, Paint.dot_smul_right, s.g_apply, Real.inner_apply]
  let r := √(s.w i)
  have hr : 0 < r := Real.sqrt_pos.mpr (s.w_pos i)
  have e : r^2 = s.w i := Real.sq_sqrt (s.w_pos i).le
  change (z i / r) * (s.w i * _) = z i * (r * _)
  rw [← e]
  field_simp

private lemma pair_slide (x : s.F) (z : s.Z) (y : s.F) :
    pair (s.slide x z) y = pair x y + ⟪z, s.cen y⟫ := by
  rw [pair_comm, slide, LatPi.pair_slide_right, ← mark, pair_mark, pair_comm, real_inner_comm]

private lemma ok_slide {x : s.F} (hx : s.ok x) (z : s.Z) :
    s.ok (s.slide x z) :=
  (s.closed.cadd s.ei.finite hx (ok_mark s z)).1

private lemma D_slide {x : s.F} (hx : s.ok x) (z : s.Z) (X : T.P.Swatch) :
    s.D (s.slide x z) X = s.D x X + ⟪z, s.g X⟫ := by
  have ps (Y : T.P.Swatch) (hY : 0 ≤ Y) :
      s.D (s.slide x z) Y = s.D x Y + ⟪z, s.g Y⟫ := by
    have lo {u : s.F} (hu : s.ok u) (w : s.Z) :
        s.D u Y + ⟪w, s.g Y⟫ ≤ s.D (s.slide u w) Y := by
      rw [← D_mark, s.D_eq, s.D_eq, s.D_eq, ← Paint.dot_add_right]
      exact T.P.dot_mono_right hY (s.closed.cadd s.ei.finite hu (ok_mark s w)).2
    refine le_antisymm ?_ (lo hx z)
    have e := lo (ok_slide s hx z) (-z)
    rw [slide, slide, map_neg, LatPi.slide_neg_slide, ← slide, inner_neg_left, ← sub_eq_add_neg] at e
    exact sub_le_iff_le_add.mp e
  let Y := ‖X‖ • (1 : T.P.Swatch)
  have hY := T.P.smul_nonneg (norm_nonneg X) T.P.one_nonneg
  have hZ := sub_nonneg.mpr (T.P.le_norm_smul_one X)
  rw [← sub_sub_cancel Y X, map_sub, map_sub (s.D x), map_sub s.g,
      inner_sub_right, ps Y hY, ps (Y-X) hZ]
  ring

private lemma q_zero [Studio.Wallet] (T : Studio) {X : T.P.Swatch} (hX : 0 ≤ X) :
    T.q X [0] = T.G X := by
  rw [← T.q_nil]
  have ho := T.one_ok T.zero_ok
  apply eq_of_pair
  · rw [pair_comm, ← T.q_hit hX ho, T.cost_cons, pair_zero_left, add_zero]
    exact T.q_support hX T.nil_ok (T.q_ok hX ho)
  · rw [← T.q_hit hX T.nil_ok]
    simpa only [T.cost_cons, pair_zero_left, add_zero] using
      T.q_support hX ho (T.q_ok hX T.nil_ok)

private lemma cont : ContinuousOn s.G (Set.Ici 0) :=
  (show ContinuousOn s.here.G (Set.Ici 0) from fun _ hX =>
    (s.ei.settles_bare hX (tendsto_id.mono_left nhdsWithin_le_nhds) eventually_mem_nhdsWithin).opt)
    |>.congr (fun _ => s.G_here)

private lemma ok_dil {x : s.F} (hx : s.ok x) (r : ℝ) : s.ok (dil r x) :=
  (s.closed.regular_view s.ei.finite T.P.pd_one).mp
    (((s.closed.regular_view s.ei.finite T.P.pd_one).mpr hx).dil r)

end Geometry

/-! ## Bonus from centering -/

private lemma center [GradeTheory] {T : Studio} (s : T.State) :
    (MatrixDegree.pi fun i => (T.d.cell s.regular i).center).EI
      (T.e - ∑ i, s.w i • T.P.price (s.mean i)) := by
  simp only [← s.mean_cell]
  exact MatrixDegree.EI.pi_center (E := T.d.cell s.regular) s.ei

private lemma energy_pi_center {T : Studio} (s : T.State) {X : T.P.Swatch} (hX : 0 ≤ X) :
    (MatrixDegree.pi fun i => (T.d.cell s.regular i).center).energy (bare X) =
    s.d.energy (bare X) - ‖s.g X‖ ^ 2 / 2 := by
  have hf := s.ei.finite hX
  rw [MatrixDegree.energy_bare, MatrixDegree.energy_bare, s.norm_g_sq]
  change _ = ((MatrixDegree.pi (T.d.cell s.regular)).view X).energy - _
  change ((MatrixDegree.pi (T.d.cell s.regular)).view X).Finite at hf
  simp only [MatrixDegree.view_pi _ hX, MatrixDegree.view_center _ hX] at hf ⊢
  rw [Degree.energy_pi_center _ hf]
  simp only [MatrixDegree.mean_view _ hX, MatrixDegree.mean_cell, MatrixDegree.squareMean]

private lemma dec_bonus [GradeTheory] {T : Studio} (s : T.State)
    {X Y : T.P.Swatch} (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    s.d.energy (bare X) + s.b X Y ≤ s.d.energy (bare (X+Y)) := by
  have h := (center s).dec_bare hX hY
  simp only [energy_pi_center s hX, energy_pi_center s (add_nonneg hX hY),
    Biform.sub_apply, Biform.sum_apply, Biform.smul_apply] at h
  rw [← s.b_sub, map_add, norm_add_sq_real] at h
  linear_combination h + (sq_nonneg ‖s.g Y‖) / 2

private lemma bonus [GradeTheory] {T : Studio} (s : T.State) {X Y : T.P.Swatch}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    s.b X Y ≤ s.D (s.G X) Y := by
  rw [s.G_eq hX, s.D_eq, ← s.d.eval_bare]
  apply (s.ei.earn_iff s.closed (Request.on_bare hX) (Request.on_bare hY) _).mp
  intro t ht
  rw [← Biform.smul_right, ← bare_smul, ← bare_add]
  exact dec_bonus s hX (T.P.smul_nonneg ht.le hY)

private lemma pushReg {T : Studio} (s : T.State) {x : T.F} (hx : T.ok x) :
    s.ok (s.push x) :=
  (T.d.gradeMap_grade s.regular).regular s.closed s.ei.finite hx

public theorem palette [Studio.Wallet] [GradeTheory] : Palette where
  size_push s := s.grade.size_gradeF
  dist_push s := s.grade.dist_gradeF_le
  ok_push s := pushReg s
  le_D_push := by
    intro T s X x hX hx
    exact T.P.dot_mono_right hX ((T.d.gradeMap_grade s.regular).spread_le_regular hx (pushReg s hx))
  ok_dil := by intro T s x r hx; exact ok_dil s hx r
  D_dil := by
    intro T s r x hr hx X
    rw [s.D_eq, s.D_eq, s.d.dot_spread (ok_dil s hx r).2,
        s.d.dot_spread (show s.d.Regular x from hx).2]
    exact ShaFiniteness.spread_dil (by simp) hr x
  cen_mark := cen_mark
  pair_mark := pair_mark
  ok_mark := ok_mark
  D_mark := D_mark
  pair_slide := pair_slide
  ok_slide s := ok_slide s
  D_slide s := D_slide s
  ok_prox := by
    intro T s X x hX hx
    exact s.here.q_ok hX (s.here.one_ok hx)
  prox_support := by
    intro T s X x y hX hx hy
    exact (s.here.cost_one X x y).symm.trans_le (s.here.q_support hX (s.here.one_ok hx) hy)
  prox_hit := by
    intro T s X x hX hx
    exact (s.here.cost_one X x _).symm.trans (s.here.q_hit hX (s.here.one_ok hx))
  prox_zero := by
    intro T s X hX
    rw [s.G_here hX]; exact q_zero s.here hX
  continuousOn_G s := cont s
  G_smul := by
    intro T s r X hr hX
    rw [s.G_eq (T.P.smul_nonneg hr hX), s.G_eq hX, bare_smul]
    exact (s.ei.finite.ok (bare_nonneg hX)).opt_smul hr
  G_bound s := by
    exact ⟨_, fun X hX => by rw [s.G_eq hX]; exact s.ei.size_le hX⟩
  G_bonus := bonus

/-! ## From refinement to Travel -/

section Travel
variable {T : Studio} (s t : T.State) (r : s.grade.Refinement t.grade)

private def moveScores (r : s.grade.Refinement t.grade) : s.Z →ₗ[ℝ] (t.grade.I → ℝ) where
  toFun z := r.up (scores s z)
  map_add' z w := by rw [map_add]; rfl
  map_smul' a z := by rw [map_smul]; rfl

private lemma stepReg {x : s.F} (hx : s.ok x) : t.ok (r.gradeF x) :=
  (T.d.gradeMap_refine r s.regular t.regular).regular t.closed t.ei.finite hx

private def travel (r : s.grade.Refinement t.grade) : Travel s t where
  move := r.gradeF
  up := (wEuclidean t.w).comp (moveScores s t r)
  size_move := r.size_gradeF
  dist_move x y := le_of_sq_le_sq
    ((r.grade_gradeMap.toPush.dist_pushF_sq_le x y).trans_eq (one_mul _)) dist_nonneg
  ok_move := stepReg s t r
  le_D_move hX hx := T.P.dot_mono_right hX
    ((T.d.gradeMap_refine r s.regular t.regular).spread_le_regular hx (stepReg s t r hx))
  move_push x := r.gradeF_gradeF x
  move_mark z := by
    rw [LinearMap.comp_apply, t.mark_scaled, mark, r.gradeF_central]
    rfl

end Travel

private lemma map_askList {P : Paint} {L M : Type*} [RankLat L] [RankLat M]
    (f : ShaFiniteness.F L → ShaFiniteness.F M) (X : P.Swatch) (xs : List (ShaFiniteness.F L)) :
    Request.map f (ask X xs.get 1) = ask X (xs.map f).get 1 := by
  rw [Request.map_ask, ask_eq, ask_eq]
  simp only [Pi.one_apply]
  rw [sum_ref xs (fun x => atom (f x) 1), sum_ref (xs.map f) (fun x => atom x 1), List.map_map]
  rfl

/-! ## PD windows -/

private lemma size_q_move {T : Studio} (t : T.State)
    {L : Type*} [RankLat L] (f : ShaFiniteness.F L → t.F) {X : T.P.Swatch}
    (hX : 0 ≤ X) (xs : List (ShaFiniteness.F L)) :
    size (t.q X (xs.map f)) ^ 2 = 2 * t.d.energy (Request.map f (ask X xs.get 1)) := by
  rw [map_askList]
  exact size_q t.here hX _

private def state [GradeTheory] (T : Studio) {g : Grading T.L}
    (hg : T.d.GradingRegular g) (hp : g.Positive) (hu : (T.d.graded hg).Usable) : T.State where
  grade := g
  pos := hp.total_pos
  regular := hg
  closed := T.closed.graded hg
  ei := T.ei.graded hu

private lemma twice {a b ε : ℝ} (h : a < b + ε/2) : 2*a ≤ 2*b + ε := by linarith

private lemma pd_askList (T : Studio) {X : T.P.Swatch} (hX : T.P.PD X) (xs : List T.F) :
    T.P.PD (askList T X xs).1 := by rw [askList, ask_fst]; exact hX

set_option backward.isDefEq.respectTransparency false in
private lemma root [GradeTheory] (T : Studio)
    {X : T.P.Swatch} (hX : T.P.PD X) (xs : List T.F) {ε : ℝ} (hε : 0 < ε) :
    T.Play X xs ε := by
  obtain ⟨g,hg,x,hp,hx,w⟩ := T.closed.window (valid T hX.nonneg xs)
    (pd_askList T hX xs) (half_pos hε)
  let t := state T hg hp w.usable
  obtain ⟨a, ha⟩ : ∃ a : t.grade.I → ℝ, g.gradeF x = LatPi.central a :=
    ⟨_, w.central⟩
  refine ⟨t, x, wEuclidean t.w a, w.simple.regular, ?_, ?_, ?_⟩
  · rw [t.mark_scaled]; exact ha
  · intro y; rw [pair_comm, pair_comm x]; exact g.pair_gradeF y hx
  · rw [size_q_move _ _ hX.nonneg, obj_eq]
    exact twice (w.energy.trans_lt w.near)

set_option backward.isDefEq.respectTransparency false in
private lemma step [GradeTheory] {T : Studio} (s : T.State)
    {X : T.P.Swatch} (hX : T.P.PD X) (xs : List s.F) {ε : ℝ} (hε : 0 < ε) :
    s.Play X xs ε := by
  obtain ⟨g,hg,r,x,hp,hx,w⟩ := T.d.window_refine s.regular s.closed
    (valid s.here hX.nonneg xs) (pd_askList s.here hX xs) (half_pos hε)
  let t := state T hg hp w.usable
  obtain ⟨a, ha⟩ : ∃ a : t.grade.I → ℝ, r.gradeF x = LatPi.central a :=
    ⟨_, w.central⟩
  refine ⟨t, travel s t r, x, wEuclidean t.w a, w.simple.regular, ?_, ?_, ?_⟩
  · rw [t.mark_scaled]; exact ha
  · intro y; rw [pair_comm, pair_comm x]; exact r.pair_gradeF y hx
  · rw [size_q_move _ _ hX.nonneg, obj_eq]
    exact twice (w.energy.trans_lt w.near)

public theorem dial [GradeTheory] : Studio.Dial where
  root T _ xs hX _ := ⟨1, T.P.one_nonneg, fun _ hh =>
    root T (T.P.pd_add_smul_one hX hh) xs hh⟩
  step := by
    intro T s X xs hX _
    exact ⟨1, T.P.one_nonneg, fun _ hh => step s (T.P.pd_add_smul_one hX hh) xs hh⟩

end OAI.NumberTheory.BSD.GFrame.Bridges
