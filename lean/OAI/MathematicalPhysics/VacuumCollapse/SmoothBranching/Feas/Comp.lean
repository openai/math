module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecArithmetic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecIntegral
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Roll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Roll.RollListen
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecElementary
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Feasible pulses and periodic operations

Feasibility here means `Comp`. Despite the piecewise
definitions we require no exact floor or sign decisions on input reals. Using
approximate lattice indices we go to *slightly extended* fundamental cells.
The seam collars are standard at the program stage so errors in rational
approximants are negligible even on these scales.

* `Comp.phase_shift`: a computable representative modulo a period.
* `Comp.periodic_eval`: periodic evaluation from a slightly enlarged cube.
* Feasibility of `clipRad` and the send and receive pulses used by the roll.
* `Comp.roll_adjust`: feasibility of adjusting the scale component of a
  perturbation to match the roll. Uses `Comp.roll_listen`: we can integrate
  the reading given computational access to a field on a small spatial disk.
  Also uses `Comp.roll_trail`: we can compute accumulated values from a
  computable list of values indexed by integer periods.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.Comp

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra PDE Set

open scoped FilterAll RealArith Ultra.Grow

variable {P : Plan} {W : Work} {T δ : Hy ℝ}

private lemma sep [Point] (s : Std P.stage T) (p : Ev (0 < T)) : 1 ≲[P.poly] T := by
  ugrow [P.std_bound (s.map Inv.inv), p]

private lemma div_pos_std {x : Var ℝ} (h : Comp P W x) (c : Comp P W T)
    (s : Std P.stage T) (p : Ev (0 < T)) : Comp P W (x / T) :=
  h.div c fun _ => sep s p

/-- Approximate floor via rational floor. -/
lemma collar_floor {x : Var ℝ} (h : Comp P W x)
    (sd : Std P.stage δ) (pd : Ev (0 < δ)) :
    ∃ i : Var ℤ, Comp P W (i : Var ℝ) ∧ Here W (x - i ∈ Ioo (-δ) (1 + δ)) := by
  obtain ⟨u, ru, e⟩ := h.approx
  have b : Here W (|x - u| < δ) := .of fun a => by
    ugrow [sep sd pd, pd, e.strict a]
  refine ⟨⌊u⌋, ru.floor_int.feasible P (fun a => ?_), ?_⟩
  · have l : Ev ((⌊u⌋ : ℝ) ≤ u) := .of_forall (Int.floor_le _)
    have g : Ev (u < (⌊u⌋ : ℝ) + 1) := .of_forall (Int.lt_floor_add_one _)
    ugrow [l, g, e.strict a, h.bound a]
  · exact here_all by
      obtain ⟨l, v⟩ := abs_lt.mp (¿b)
      exact ⟨by rarith [l, Int.floor_le u], by rarith [v, Int.lt_floor_add_one u]⟩

lemma phase_shift {x : Var ℝ} (h : Comp P W x) (ct : Comp P W T)
    (st : Std P.stage T) (pt : Ev (0 < T))
    (sd : Std P.stage δ) (pd : Ev (0 < δ)) :
    ∃ i : Var ℤ, Comp P W (i : Var ℝ) ∧ Here W (x - i * T ∈ Ioo (-δ) (T + δ)) := by
  have sv : Std P.stage (δ / T) := sd.map₂ st (· / ·)
  obtain ⟨i, ci, b⟩ := (h.div_pos_std ct st pt).collar_floor sv
    (filter_all _ => div_pos ¡pd ¡pt)
  refine ⟨i, ci, ?_⟩
  exact here_all by
    obtain ⟨l, r⟩ := (¿b)
    have hT := (¡pt)
    have l' := mul_lt_mul_of_pos_right l hT
    have r' := mul_lt_mul_of_pos_right r hT
    simp only [neg_mul, sub_mul, add_mul, div_mul_cancel₀ _ hT.ne', one_mul] at l' r'
    exact ⟨l', r'⟩

lemma half_roll {x : Var ℝ} (h : Comp P W x) (sd : Std P.stage δ) (pd : Ev (1 / 2 < δ)) :
    ∃ i : Var ℤ, Comp P W (i : Var ℝ) ∧ Here W (|x - i| < δ) := by
  have half : Comp P W (1 / 2 : Var ℝ) :=
    one.div_pos_std ofNat (.const _) (.of_forall (by norm_num))
  obtain ⟨i, ci, b⟩ := (h.add half).collar_floor (sd.map (· - 1 / 2))
    (filter_all _ => sub_pos.mpr ¡pd)
  refine ⟨i, ci, ?_⟩
  exact here_all by
    obtain ⟨l, r⟩ := (¿b)
    exact abs_lt.mpr ⟨by rarith [l], by rarith [r]⟩

lemma lattice_shift {x : Var (V 3)} (h : Comp P W x)
    (sd : Std P.stage δ) (pd : Ev (1 / 2 < δ)) :
    ∃ m : Var (Fin 3 → ℤ), Comp P W (latt m) ∧ Here W (‖x - latt m‖ < δ) := by
  choose i hi b using fun j : Fin 3 => (h.app j).half_roll sd pd
  let m : Var (Fin 3 → ℤ) := fun j => i j
  refine ⟨m, pi_fixed hi, ?_⟩
  exact here_all by
    apply (pi_norm_lt_iff ((by norm_num : (0 : ℝ) < 1 / 2).trans ¡pd)).mpr
    intro j
    fin_cases j
    · exact (¿(b 0))
    · exact (¿(b 1))
    · exact (¿(b 2))

lemma periodic_eval {E : Type} [Coords E] {f : Var (V 3 → E)}
    {x : Var (V 3)} (h : Comp P W x)
    (sd : Std P.stage δ) (pd : Ev (1 / 2 < δ)) (per : Here W (IsPeriodic f))
    (hf : ∀ y : Var (V 3), Comp P W y → Here W (‖y‖ < δ) → Comp P W (f y)) :
    Comp P W (f x) := by
  obtain ⟨m, cm, b⟩ := h.lattice_shift sd pd
  refine (hf _ (h.sub cm) b).congr ?_
  exact here_all by
    exact ((¿per) (x - latt m) m).symm.trans
      (congrArg f (sub_add_cancel x (latt m)))

lemma cutRad {x : Var (V 3)} {a b : Hy ℝ} (hx : Comp P W x)
    (sa : Std P.stage a) (sb : Std P.stage b) (h : Ev (0 ≤ a ∧ a < b))
    (ca : Comp P W a) (cb : Comp P W b) :
    Comp P W (cutRad a b x) := by
  have cr : Comp P W (rad x ^ 2) := (sum_univ (fun i => x i * x i)
    (fun i => (hx.app i).mul (hx.app i))).congr (here_all (rad_sq _).symm)
  exact smoothTransition (((cb.pow 2).sub cr).div_pos_std ((cb.pow 2).sub (ca.pow 2))
    (sa.map₂ sb (fun u v => v ^ 2 - u ^ 2))
    (filter_all _ => sub_pos.mpr (pow_lt_pow_left₀ (¡h).2 (¡h).1 (by decide))))

lemma clipRad {x : Var (V 3)} {a b : Hy ℝ} (hx : Comp P W x)
    (sa : Std P.stage a) (sb : Std P.stage b) (h : Ev (0 ≤ a ∧ a < b ∧ b < 1 / 2))
    (ca : Comp P W a) (cb : Comp P W b) :
    Comp P W (clipRad a b x) := by
  have h' : Ev (1 / 2 < 1 - b) := filter_all _ => by
    rarith [(¡h).2.2]
  refine hx.periodic_eval (sb.map (1 - ·)) h' (here_all isPeriodic_clipRad a b) ?_
  intro y hy by'
  exact ((hy.cutRad sa sb (filter_all _ => ⟨(¡h).1, (¡h).2.1⟩) ca cb).smul hy).congr
    (here_all (clipRad_formula (¡h).1 (¡h).2.1 (¡h).2.2 ¿by').symm)

lemma clipRad_const {x : Var (V 3)} {a b : ℝ} (hx : Comp P W x)
    (h : 0 ≤ a ∧ a < b ∧ b < 1 / 2) (ca : Comp P W a) (cb : Comp P W b) :
    Comp P W (PDE.clipRad a b x) :=
  hx.clipRad (.const _) (.const _) (.of_forall h) ca cb

open Ha

lemma roll_step {t : Var ℝ} {a b : Hy ℝ} (ht : Comp P W t)
    (sa : Std P.stage a) (sb : Std P.stage b) (h : Ev (a < b))
    (ca : Comp P W a) (cb : Comp P W b) :
    Comp P W (deriv (Roll.step a b) t) := by
  have s := sb.map₂ sa (· - ·)
  have p : Ev (0 < b - a) := filter_all _ => sub_pos.mpr ¡h
  have d : Comp P W ((t - a) / (b - a)) :=
    (ht.sub ca).div_pos_std (T := b - a) (cb.sub ca) s p
  exact (d.deriv_transition.div_pos_std (T := b - a) (cb.sub ca) s p).congr
    (here_all (Roll.deriv_step a b t).symm)

lemma roll_kernel {x : Var (V 3)} (hx : Comp P W x) :
    Comp P W (Roll.kernel x) := by
  refine hx.periodic_eval (.const (1 - 1 / 32)) (.of_forall (by norm_num))
    (here_all Roll.isPeriodic_kernel) ?_
  intro y hy b
  have z : Comp P W (Roll.bump y) :=
    product Finset.univ (fun i => deriv (Roll.step 0 (1 / 32)) (y i)) fun i _ =>
      (hy.app i).roll_step (.const _) (.const _) (.of_forall (by norm_num)) zero
        (one.div_pos_std ofNat (.const _) (.of_forall (by norm_num)))
  exact z.congr (here_all (Roll.kernel_eq ¿b).symm)

lemma roll_span {r : Hy Roll}
    (sr : Std P.stage r) (hr : Ev r.Valid) (c : Comp P W r.T) :
    Comp P W r.span :=
  c.div_pos_std (nat_std (sr.map (·.reps))) (sr.map fun r => (r.reps : ℝ))
    (filter_all _ => Nat.cast_pos.mpr (¡hr).reps_pos)

private lemma eighth {r : Hy Roll}
    (sr : Std P.stage r) (hr : Ev r.Valid) (c : Comp P W r.T)
    (z : ℝ) (cz : Comp P W z) : Comp P W (r.eighth z) :=
  let cs := roll_span sr hr c
  (c.sub cs).add ((cz.mul cs).div_pos_std ofNat (.const _) (.of_forall (by norm_num)))

private lemma shift_roll {r : Hy Roll} {t : Var ℝ}
    (sr : Std P.stage r) (hr : Ev r.Valid) (c : Comp P W r.T) (ht : Comp P W t) :
    ∃ i : Var ℤ, Comp P W (i : Var ℝ) ∧
      Here W (t - i * r.T ∈ Ioo (-(r.span / 8)) (r.T + r.span / 8)) :=
  ht.phase_shift c (sr.map (·.T)) (filter_all _ => (¡hr).pos)
    (sr.map (fun r => r.span / 8))
    (filter_all _ => div_pos (¡hr).span_pos (by norm_num))

lemma roll_waves {t : Var ℝ} {r : Hy Roll} (ht : Comp P W t)
    (sr : Std P.stage r) (hr : Ev r.Valid) (c : Comp P W r.T) :
    Comp P W (r.sense t) ∧ Comp P W (r.rate t) := by
  have ce := eighth sr hr c
  have se (z : ℝ) := sr.map (fun r => r.eighth z)
  obtain ⟨i, ci, b⟩ := shift_roll sr hr c ht
  have cd := ht.sub (ci.mul c)
  constructor
  · refine (cd.roll_step (se 1) (se 3) (filter_all _ => (¡hr).hear_gap)
      (ce _ one) (ce _ ofNat)).congr ?_
    exact here_all by simpa only [add_sub_cancel] using! ((¡hr).sense_eq i ¿b).symm
  · refine (cd.roll_step (se 5) (se 7) (filter_all _ => (¡hr).rise_gap)
      (ce _ ofNat) (ce _ ofNat)).congr ?_
    exact here_all by simpa only [add_sub_cancel] using! ((¡hr).rate_eq i ¿b).symm

lemma spike {n : ℕ} (j : Fin n) : Comp P W (Pi.single j 1 : Var (V n)) := by
  refine pi_fixed fun i => ?_
  simp only [Pi.single_apply]
  split
  · exact one
  · exact zero

lemma roll_recv {t : Var ℝ} {x : Var (V 3)} {r : Hy Roll}
    (ht : Comp P W t) (hx : Comp P W x)
    (sr : Std P.stage r) (hr : Ev r.Valid) (c : Comp P W r.T) :
    Comp P W (r.recv t x) :=
  ((ht.roll_waves sr hr c).1.mul hx.roll_kernel).smul (spike _)

lemma roll_send {t : Var ℝ} {x : Var (V 3)} {r : Hy Roll}
    (ht : Comp P W t)
    (sr : Std P.stage r) (hr : Ev r.Valid) (c : Comp P W r.T) :
    Comp P W (r.send t x) :=
  (ofNat.mul (ht.roll_waves sr hr c).2).smul (spike _)

lemma roll_dell (r : Hy Roll) (δ : Hy (ℤ → ℝ)) (t : Var ℝ) (x : Var (V 3)) :
    Comp P W ((r.paint δ).dell t x) := by
  refine pi_fixed fun i => ?_
  change Comp P W ((Pi.single 0 (2 * (-1 : ℝ)) : V 4) i)
  simp only [Pi.single_apply]
  split
  · exact ofNat.mul one.neg
  · exact zero

lemma roll_index {n : Var ℤ} {r : Hy Roll} (hn : Comp P W (n : Var ℝ))
    (sr : Std P.stage r) (hr : Ev r.Valid) :
    Comp P W (Int.cast (R := ℝ) (n / r.reps)) := by
  let v : Var ℝ := (n : ℝ) / ((r.reps : ℤ) : ℝ)
  have d := sr.map fun r => (r.reps : ℤ)
  have p : Ev (0 < ((r.reps : ℤ) : ℝ)) := filter_all _ => by exact_mod_cast (¡hr).reps_pos
  have c : Comp P W v := hn.div_pos_std (T := Int.cast (r.reps : ℤ)) (int_std d) (d.map Int.cast) p
  have q : ExactRat P W v := hn.int_exact.div (.int_std d)
  have cf : Comp P W (Int.cast (R := ℝ) ⌊v⌋) := q.floor_int.feasible P (fun a => by
    have l : Ev ((⌊v⌋ : ℝ) ≤ v) := .of_forall (Int.floor_le _)
    have g : Ev (v < (⌊v⌋ : ℝ) + 1) := .of_forall (Int.lt_floor_add_one _)
    ugrow [c.bound a, l, g])
  refine cf.congr ?_
  exact here_all by
    dsimp only [v]
    rw [Int.cast_inj, Int.floor_eq_iff, le_div_iff₀ ¡p, div_lt_iff₀ ¡p]
    have h : 0 < (r.reps : ℤ) := by exact_mod_cast (¡hr).reps_pos
    exact_mod_cast And.intro (Int.ediv_mul_le n h.ne') ((Int.ediv_lt_iff_lt_mul h).mp
      (Int.lt_add_one_iff.mpr (le_refl (n / r.reps))))

lemma roll_bias {n : Var ℤ} {r : Hy Roll} (hn : Comp P W (n : Var ℝ))
    (sr : Std P.stage r) (hr : Ev r.Valid) {δ : Var (ℤ → ℝ)}
    (h : Comp P W (δ (n / r.reps))) :
    Comp P W (r.bias δ n) := by
  let i : Var ℤ := n / r.reps
  have ci : Comp P W (i : Var ℝ) := hn.roll_index sr hr
  have e : Comp P W (Int.cast (R := ℝ) (r.last i)) :=
    (((ci.add one).mul (nat_std (sr.map (·.reps)))).sub one).congr (here_all by
      simp only [Roll.last, Int.cast_sub, Int.cast_add, Int.cast_mul,
        Int.cast_natCast, Int.cast_one])
  have f : Flag P W (n = r.last i) :=
    (hn.int_exact.eq e.int_exact).congr (here_all Int.cast_inj)
  exact Comp.ite (P := P) f h zero

lemma roll_trail {r : Hy Roll} {t : Var ℝ} (ht : Comp P W t)
    (sr : Std P.stage r) (hr : Ev r.Valid) (c : Comp P W r.T)
    {b : Var (ℤ → ℝ)}
    (cb : ∀ i : Var ℤ, Comp P W (i : Var ℝ) → Comp P W (b i)) :
    Comp P W (r.trail b t) := by
  obtain ⟨i, ci, hi⟩ := shift_roll sr hr c ht
  have ce := eighth sr hr c
  have cr : Comp P W (r.rise (t - i * r.T)) :=
    smoothTransition <| ((ht.sub (ci.mul c)).sub (ce _ ofNat)).div_pos_std
      ((ce _ ofNat).sub (ce _ ofNat))
      (sr.map fun r => r.eighth 7 - r.eighth 5)
      (filter_all _ => sub_pos.mpr (¡hr).rise_gap)
  have cp := cb (i - 1) <| (ci.sub one).congr (here_all by push_cast; rfl)
  refine (cp.add (cr.mul ((cb i ci).sub cp))).congr ?_
  exact here_all by simpa only [add_sub_cancel] using! ((¡hr).trail_eq b i ¿hi).symm

/-! ## Integrating the scale reading -/
open MeasureTheory EAlg
section Window
open SmoothBranching.Extensions

private def lo (r : Roll) (i : ℤ) : V 4 := tx (r.last i * r.span) (fun _ => -(1 / 16))
private def topEdge (r : Roll) (i : ℤ) : V 4 :=
  tx (r.last i * r.span + r.span / 2) (fun _ => 1 / 16)

variable {r : Roll} {i : ℤ}

private lemma inside {x : V 4} :
    x ∈ Icc (lo r i) (topEdge r i) ↔
      x 0 ∈ first r.span (r.last i) ∧ ‖sp x‖ ≤ 1 / 16 := by
  rw [pi_norm_le_iff_of_nonneg (by norm_num)]
  constructor
  · exact fun h => ⟨⟨h.1 0, h.2 0⟩, fun j => abs_le.mpr ⟨h.1 j.succ, h.2 j.succ⟩⟩
  · rintro ⟨h, hs⟩
    constructor <;> intro j <;> cases j using Fin.cases
    · exact h.1
    · exact (abs_le.mp (hs _)).1
    · exact h.2
    · exact (abs_le.mp (hs _)).2

private lemma radius {x : V 4} (h : x ∈ Icc (lo r i) (topEdge r i)) :
    rad (sp x) ≤ 1 / 8 := by
  have ht := Real.sqrt_le_iff.mpr (show 0 ≤ (2 : ℝ) ∧ (↑(3 : ℕ) : ℝ) ≤ 2 ^ 2 by norm_num)
  exact (rad_le _).trans ((mul_le_mul ht (inside.mp h).2 (norm_nonneg _) (by norm_num))
    |>.trans (by norm_num))

private def weigh (r : Roll) (u : Ground (Ten ℝ)) (x : V 4) : ℝ :=
  r.recv.uncurry x (ix 1 1) * u.uncurry x (ix 1 1)

private lemma listens {u : Ground (Ten ℝ)} (hr : r.Valid) (hu : r.Audible u i) :
    r.listen u i = ∫ x in Icc (lo r i) (topEdge r i), weigh r u x := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (3 + 1) => ℝ) 0
  have ee : (e : V 4 → ℝ × V 3) = fun x => (x 0, sp x) := by
    change (fun x : V 4 => (x 0, fun j => x (Fin.succAbove 0 j))) = _
    rw [Fin.succAbove_zero]
    rfl
  have mp : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove _ _
  rw [hr.listen_eq hu, ← mp.setIntegral_preimage_emb e.measurableEmbedding]
  have hm := (measurableSet_Icc.prod measurableSet_closedBall).preimage e.measurable
    (t := first r.span (r.last i) ×ˢ Ha.cube)
  rw [ee] at hm ⊢
  refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hm ?_ ?_).trans
    (setIntegral_congr_fun measurableSet_Icc ?_)
  · intro x hx
    refine ⟨(inside.mp hx).1, ?_⟩
    simpa [Ha.cube] using (inside.mp hx).2.trans (by norm_num : (1 : ℝ) / 16 ≤ 1 / 2)
  · rintro x ⟨⟨ht, hx⟩, he⟩
    have hz : r.recv (x 0) (sp x) = 0 := not_not.mp fun h => he <|
      inside.mpr ⟨ht, (norm_le_rad _).trans (Roll.recv_radius hx h)⟩
    simp only [hz, zero_dotProduct]
  · intro x _
    dsimp only
    rw [Roll.recv_dot]
    simp [weigh, Roll.recv, Ground.uncurry, Roll.slot]

private lemma recvBound (hr : r.Valid) (k : ℕ) :
    ∃ C, ∀ i : ℤ, ∀ x ∈ Icc (lo r i) (topEdge r i), jnorm k r.recv.uncurry x ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := lo r 0) (b := topEdge r 0)).bddAbove_image
    ((hr.smooth_recv.of_le (WithTop.coe_le_coe.mpr le_top)).continuous_jnorm (k := k)).continuousOn
  refine ⟨C, fun i x hx => ?_⟩
  let v : V 4 := tx (i * r.T) 0
  have e : (fun z => r.recv.uncurry (z + v)) = r.recv.uncurry := by
    funext z
    change r.recv (z 0 + i * r.T) (sp z + 0) = r.recv (z 0) (sp z)
    rw [hr.recv_periodic.int_mul i (z 0), add_zero]
  have hy : x - v ∈ Icc (lo r 0) (topEdge r 0) := by
    rw [inside] at hx ⊢
    have z := hr.last_start 0
    rw [Int.cast_zero] at z
    change x 0 - i * r.T ∈ _ ∧ ‖sp x - 0‖ ≤ _
    rw [sub_zero]
    exact ⟨⟨by rarith [hx.1.1, hr.last_start i, z], by rarith [hx.1.2, hr.last_start i, z]⟩, hx.2⟩
  have j := jnorm_comp_add_right k r.recv.uncurry v (x - v)
  rw [e, sub_add_cancel] at j
  exact hC ⟨_, hy, j⟩

end Window

private lemma weighs [Point] {r : Hy Roll} (sr : Std P.stage r) (hr : Ev r.Valid)
    {i : Hy ℤ} {x : Hy (V 4)} (hx : Ev (x ∈ Icc (lo r i) (topEdge r i)))
    {u : Hy (Ground (Ten ℝ))} (ju : JetAt P.poly 1 1 u.uncurry x) :
    JetAt P.poly 1 1 (weigh r u) x := by
  obtain ⟨C, sC, hC⟩ := (sr.map (fun r C => ∀ i, ∀ x ∈ Icc (lo r i) (topEdge r i),
    jnorm 1 r.recv.uncurry x ≤ C)).ev_exists.mp (filter_all _ => recvBound ¡hr 1)
  have jr : JetAt P.poly 1 1 r.recv.uncurry x :=
    .of_bound (P.std_bound sC) (filter_all _ =>
      ⟨((¡hr).smooth_recv.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt, (¡hC) i x ¡hx⟩)
  simpa only [one_mul] using! (jr.apply (ix 1 1)).mul (ju.apply (ix 1 1)) (.const 1)

lemma roll_listen {r : Hy Roll} {i : Var ℤ} (hi : Comp P W (i : Var ℝ))
    (sr : Std P.stage r) (hr : Ev r.Valid) (c : Comp P W r.T)
    {u : Var (Ground (Ten ℝ))}
    (hj : ∀ [Point], Active W → ∀ x : Hy (V 4), Ev (rad (sp x) ≤ 1 / 8) →
      JetAt P.poly 1 1 u.uncurry x)
    (hc : ∀ ⦃U : Work⦄, U ⊒[P] W → ∀ x : Var (V 4), Comp P U x → Here U (rad (sp x) ≤ 1 / 8) →
      Comp P U (u.uncurry x)) :
    Comp P W (r.listen u i) := by
  have cs := roll_span sr hr c
  have d : Comp P W (1 / 16 : Var ℝ) :=
    one.div_pos_std ofNat (.const _) (.of_forall (by norm_num))
  have ct : Comp P W ((r.last i : ℝ) * r.span) :=
    (((hi.mul c).add c).sub cs).congr (here_all ((¡hr).last_start i).symm)
  have cl : Comp P W (lo r i) := by
    refine pi_fixed fun j => ?_
    cases j using Fin.cases
    · exact ct
    · exact d.neg
  have cr : Comp P W (topEdge r i) := by
    refine pi_fixed fun j => ?_
    cases j using Fin.cases
    · exact ct.add (cs.div_pos_std (T := 2) ofNat (.const _) (.of_forall (by norm_num)))
    · exact d
  have hbox : Here W (lo r i ≤ topEdge r i) := here_all by
    intro j
    cases j using Fin.cases
    · exact le_add_of_nonneg_right (div_nonneg (¡hr).span_pos.le (by norm_num))
    · change -(1 / 16 : ℝ) ≤ 1 / 16
      norm_num
  refine (cl.integral_box_jet cr hbox (weigh r u) ?_ ?_).congr ?_
  · intro _ a x hx
    exact weighs sr hr hx (hj a x (filter_all _ => radius ¡hx))
  · intro U ref x cx hx
    have cy : Comp P U (sp x) := pi_fixed fun j => cx.app j.succ
    have recv := (cx.app 0).roll_recv cy sr hr (c.mono ref)
    exact (recv.app _).mul ((hc ref x cx (here_all radius ¿hx)).app _)
  · refine .of fun a => ?_
    have aud : Ev (r.Audible u i) := ev_forall.mpr fun x => ev_imp.mpr fun hx => by
      have cd := (hj a x (filter_all _ => (¡hx).2.trans (by norm_num))).cd
      exact filter_all _ => (¡cd).continuousAt
    exact filter_all _ => (listens ¡hr ¡aud).symm

lemma roll_adjust {r : Hy Roll} {t : Var ℝ} (ht : Comp P W t)
    (sr : Std P.stage r) (hr : Ev r.Valid) (c : Comp P W r.T)
    {u : Var (Ground (Ten ℝ))}
    (hj : ∀ [Point], Active W → ∀ x : Hy (V 4), Ev (rad (sp x) ≤ 1 / 8) →
      JetAt P.poly 1 1 u.uncurry x)
    (hc : ∀ ⦃U : Work⦄, U ⊒[P] W → ∀ x : Var (V 4), Comp P U x → Here U (rad (sp x) ≤ 1 / 8) →
      Comp P U (u.uncurry x))
    {y : Var (V 3)} (hy : Comp P W (u t y)) :
    Comp P W (r.adjust u t y) :=
  let b := ht.roll_trail sr hr c (b := r.listen u)
    (fun _ hi => hi.roll_listen sr hr c hj hc)
  hy.sub (b.smul (spike _))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.Comp
