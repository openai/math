module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Baker.BakerSpec
import OAI.MathematicalPhysics.NewtonianGravity.Three.Baker.Job.Edit
import OAI.MathematicalPhysics.NewtonianGravity.Three.Baker.Test
import OAI.MathematicalPhysics.NewtonianGravity.Three.Entire
import OAI.MathematicalPhysics.NewtonianGravity.NC.Index.IndexOps
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.NC.List
import OAI.MathematicalPhysics.NewtonianGravity.NC.Runs.RawQRuns

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Baker

open NC Filter

variable {d : ℕ}

/-! ## Coefficient clipping and subdivision -/

/-- One slice of the clipped step. -/
def slice (R : ℕ) (e : Elem d RawQ) : Elem d RawQ :=
  (e.1, if (-(R : RawQ)).toRat ≤ e.2.toRat ∧ e.2.toRat ≤ (R : RawQ).toRat then e.2 / (R : RawQ) else 0)

def subdivide (R : ℕ) (w : Word d) : Word d :=
  w.flatMap (fun e => List.replicate R (slice R e))

variable {R : ℕ}

theorem length_subdivide (R : ℕ) (w : Word d) :
    (subdivide R w).length = w.length * R :=
  UniformBlocks.length (fun _ _ => List.length_replicate)

theorem valid_slice (hr : 0 < R) (e : Elem d RawQ) :
    |(slice R e).2.toRat| ≤ 1 := by
  simp only [slice, RawQ.toRat_neg, RawQ.toRat_natCast]
  split
  next h =>
    have hp := Nat.cast_pos (α := ℚ) |>.mpr hr
    rw [RawQ.toRat_div, RawQ.toRat_natCast, abs_div, abs_of_pos hp]
    exact (div_le_one hp).mpr (abs_le.mpr h)
  next => simp

theorem valid_subdivide (hr : 0 < R) (w : Word d) : Valid (subdivide R w) := by
  intro _ hm
  obtain ⟨e, _, he⟩ := List.mem_flatMap.mp hm
  rw [(List.mem_replicate.mp he).2]
  exact valid_slice hr e

@[local nc]
theorem subdivide_nc {α : Type} {C : Ctx α} {R} {w : α → Word d}
    (hr : Runs .nc C R) (hw : Index .nc C w) :
    Index .nc C (fun x => subdivide (R x) (w x)) := by
  unfold subdivide slice
  nc

section

variable {n : ℕ} {B : ℝ} {D : Set (Phase d)}
  {e : Elem d RawQ} {H : Lift d ℂ}

theorem Trace.blank (hb : 0 ≤ B) (h0 : e.2.toRat = 0) (k) :
    Trace n B D (List.replicate k e) 1 := by
  induction k with
  | zero => exact .nil
  | succ k ih =>
    rw [List.replicate_succ', ← one_mul (1 : Lift d ℂ)]
    refine .snoc ih ⟨by simpa [h0], .one, Or.inr ⟨h0, ?_⟩⟩
    have hp : 0 ≤ eps n := by unfold eps; positivity
    simpa only [Lift.f_one, Equiv.Perm.one_apply, Lift.k_one, sub_self, norm_zero]
      using fun _ _ => And.intro hp hp

theorem repeat_exact (hc : |(e.2.toRat : ℝ)| ≤ B) (hd : Reads B D e.1) (k : ℕ) :
    Trace n B D (List.replicate k e) (e.1.lift (k * (e.2.toRat : ℂ))) := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, zero_mul, Shape.lift_zero]
    exact .nil
  | succ k ih =>
    rw [List.replicate_succ', Nat.cast_succ, add_mul, one_mul, add_comm, Shape.lift_add]
    exact .snoc ih (.op hc (hd.after _))

theorem slice_trace (hr : 0 < R) (h : Atom n (R : ℝ) D e H) :
    Trace n (R : ℝ) D (List.replicate R (slice R e)) H := by
  have hv := valid_slice hr e
  have hc : |((slice R e).2.toRat : ℝ)| ≤ R := by
    apply le_trans _ (Nat.one_le_cast.mpr hr)
    exact_mod_cast hv
  have he : (slice R e).2.toRat = e.2.toRat / R := by
    have h0 : |e.2.toRat| ≤ R := by exact_mod_cast h.coeff
    simp [slice, (abs_le.mp h0).1, (abs_le.mp h0).2]
  rcases h.step with ⟨rfl, hd⟩ | ⟨h0, ht⟩
  · have wt := repeat_exact (n := n) hc hd R
    rw [he, Rat.cast_div, Rat.cast_natCast, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hr.ne')] at wt
    exact wt
  · rw [h0, zero_div] at he
    have one : Atom n (R : ℝ) D (slice R e) H :=
      ⟨hc, h.good, Or.inr ⟨he, ht⟩⟩
    obtain _ | k := R
    · omega
    rw [List.replicate_succ, ← List.singleton_append, ← one_mul H]
    exact (Trace.single one).append (Trace.blank (Nat.cast_nonneg _) he k)

theorem subdivide_trace (hr : 0 < R) {w}
    (h : Trace n (R : ℝ) D w H) : Trace n (R : ℝ) D (subdivide R w) H := by
  induction h with
  | nil => exact Trace.nil
  | snoc _ ha ih =>
    rw [subdivide, List.flatMap_append, List.flatMap_singleton]
    exact ih.append (slice_trace hr ha)

end

/-! ## From traces to paths -/

section

variable {n : ℕ} {B : ℝ} {D : Set (Phase d)} {H : Lift d ℂ}

theorem Atom.incr (hb : 1 ≤ B) {e} (h : Atom n B D e H) {z}
    (hz : z ∈ D) : ‖H.f z - z‖ ≤ B ^ 4 ∧ ‖H.k z‖ ≤ B ^ 4 := by
  rcases h.step with h' | ⟨_, ht⟩
  case inr =>
    have he : eps n ≤ B ^ 4 := (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
      (one_le_pow₀ (by norm_num))).trans (by rw [div_one]; exact one_le_pow₀ hb)
    exact ⟨(ht z hz).1.trans he, (ht z hz).2.trans he⟩
  obtain ⟨rfl, hd⟩ := h'
  obtain ⟨s, t⟩ := e
  let y : Phase d := fun a => if a ∈ s.drivers then z a else 0
  have hy (a) (ha : a ∈ s.drivers) : z a = y a := (ite_eq_left ha).symm
  have hb0 := zero_le_one.trans hb
  have hyb : ‖y‖ ≤ B := by
    apply (pi_norm_le_iff_of_nonneg hb0).mpr
    intro a; dsimp only [y]
    split
    · exact hd z hz _ ‹_›
    · exact (norm_zero.trans_le hb0)
  have hy3 {m} (hm : m ≤ 3) : ‖y‖ ^ m ≤ B ^ 3 :=
    (pow_le_pow_left₀ (norm_nonneg _) hyb _).trans (pow_le_pow_right₀ hb hm)
  have hs : s.degree ≤ 3 := by cases s <;> norm_num [Shape.degree]
  have hc : ‖(t.toRat : ℂ)‖ ≤ B := by
    rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
    exact h.coeff
  simp only [opC, Shape.f_lift, Shape.step, add_sub_cancel_left, norm_smul, Shape.k_lift,
    norm_mul, Shape.X_congr s hy, Shape.contact_congr s hy, show B ^ 4 = B * B ^ 3 from pow_succ' ..]
  exact ⟨mul_le_mul hc ((s.norm_X_le y).trans (hy3 (by omega))) (norm_nonneg _) hb0,
    mul_le_mul hc ((s.norm_contact_le y).trans (hy3 hs)) (norm_nonneg _) hb0⟩

variable {w : Word d}

theorem Trace.bound (hb : 1 ≤ B) (h : Trace n B D w H)
    {z} (hz : z ∈ D) (h0 : ‖z‖ ≤ B) :
    ‖H.f z‖ ≤ B + w.length * B ^ 4 ∧ ‖H.k z‖ ≤ B + w.length * B ^ 4 := by
  induction h with
  | nil => simpa using And.intro h0 (zero_le_one.trans hb)
  | snoc _ ha ih =>
    obtain ⟨hf, hk⟩ := ha.incr hb (Set.mem_image_of_mem _ hz)
    rw [Lift.f_mul, Equiv.Perm.mul_apply, Lift.k_mul,
      List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
    constructor
    · est [hf, ih.1]
    · est [hk, ih.2]

variable {x : Pairs d ℝ}

theorem Path.snoc {r η : ℝ} {L : Lift d ℝ} {P}
    (hp : Path x r B η w L P)
    {e} {L' : Lift d ℝ}
    (hb : ABound r (pairFn L') x B)
    (hd : |(fderiv ℝ L'.f x).det| = 1)
    (hs : L' = op e * L ∨ e.2.toRat = 0 ∧ ABound r (pairFn L' - pairFn L) x η) :
    ∃ Q, Path x r B η (w ++ [e]) L' Q := by
  refine ⟨(fun i => if i ≤ w.length then P i else L'), ?_, ?_, ?_, ?_, ?_⟩
  · rw [ite_eq_left (Nat.zero_le _)]
    exact hp.start
  · simp
  · intro i _
    split
    next hi => exact hp.bound i hi
    next => exact hb
  · intro i _
    split
    next hi => exact hp.det i hi
    next => exact hd
  · intro i hi
    have hi' : i ≤ w.length := Nat.le_of_lt_succ (by simpa using hi)
    rw [ite_eq_left hi']
    rcases hi'.lt_or_eq with hlt | rfl
    · rw [ite_eq_left (Nat.succ_le_of_lt hlt), List.getElem_append_left hlt]
      exact hp.step i hlt
    · rw [ite_eq_right (by omega), hp.finish]
      simpa only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]

theorem opC_realPart (e : Elem d RawQ) : (opC e).realPart = op e := by
  rw [opC, ← Complex.ofReal_ratCast]
  exact Lift.realPart_eq (.shape ..)

theorem Trace.path (hb : 1 ≤ B) (h : Trace n B D w H)
    {r K : ℝ} (hk : B + w.length * B ^ 4 ≤ K)
    (hx : Metric.ball (Pairs.castVec Complex.ofRealHom x) r ⊆ D)
    (h0 : ∀ z ∈ D, ‖z‖ ≤ B) :
    ∃ P, Path x r K (eps n) w H.realPart P := by
  have bound {v L} (ht : Trace n B D v L) (hn : B + v.length * B ^ 4 ≤ K) :
      ABound r (pairFn L.realPart) x K := by
    apply ht.good.aBound
    intro z hz
    obtain ⟨hf, hk'⟩ := ht.bound hb (hx hz) (h0 _ (hx hz))
    exact ⟨hf.trans hn, hk'.trans hn⟩
  induction h with
  | nil =>
    refine ⟨(fun _ => Lift.realPart 1), Lift.realPart_one, rfl, fun _ _ => bound .nil hk,
      fun _ _ => Lift.Good.one.realPart_abs_det _, fun i hi => ?_⟩
    exact (Nat.not_lt_zero _ hi).elim
  | snoc ht ha ih =>
    have endTrace := ht.snoc ha
    obtain ⟨P, hp⟩ := ih (by
      rw [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one] at hk
      est [hk, hb])
    refine hp.snoc (bound endTrace hk) (endTrace.good.realPart_abs_det _) ?_
    rcases ha.step with ⟨rfl, _⟩ | ⟨he, hinc⟩
    · left
      rw [Lift.realPart_mul ha.good.real ht.good.real, opC_realPart]
    · refine Or.inr ⟨he, endTrace.good.aBound_sub ht.good ?_⟩
      intro z hz
      rw [Lift.k_mul, add_sub_cancel_left]
      exact hinc _ (Set.mem_image_of_mem _ (hx hz))

end

/-! ## Assembly -/

namespace Device

variable (M : Device d)

def job (n b : ℕ) : Job M := ⟨n, min b (M.k * n)⟩

def tob (n b t p q) := (M.job n b).gate t p q

def read (n b t a r) := (M.job n b).probe t a r

def format (n : ℕ) (w : Word d) : Word d :=
  fit (qp (M.K + 1) n) idle (subdivide (qp M.K n) w)

theorem length_format (n w) : (M.format n w).length = qp (M.K + 1) n :=
  length_fit ..

theorem valid_format (n w) : Valid (M.format n w) := by
  intro e he
  rcases List.mem_append.mp he with hl | hr
  · exact valid_subdivide (qp_pos ..) w e (List.mem_of_mem_take hl)
  · rw [(List.mem_replicate.mp hr).2]
    simp [idle]

section

variable {α : Type} {C : Ctx α} {n b : α → ℕ} {t : α → Wire d}
    (hn : Runs .nc C n) (pn : C.Poly n)
    (hb : Runs .nc C b) (ht : Runs .nc C t)

theorem poly_job_b (pn : C.Poly n) : C.Poly (fun x => (M.job (n x) (b x)).b) :=
  ((NC.IsPoly.const M.k).mul pn).mono (Eventually.of_forall (fun _ => min_le_right ..))

include hn pn

include hb ht in
theorem tob_nc {p q} (hp : Runs .nc C p) (hq : Runs .nc C q) :
    Runs .nc C (fun x => M.tob (n x) (b x) (t x) (p x) (q x)) :=
  Job.gate_nc hn pn (by simp only [job]; nc) (M.poly_job_b pn) ht hp hq

include hb ht in
theorem read_nc {a r} (ha : Runs .nc C a) (hr : Runs .nc C r) :
    Runs .nc C (fun x => M.read (n x) (b x) (t x) (a x) (r x)) :=
  Job.probe_nc hn pn (by simp only [job]; nc) (M.poly_job_b pn) ht ha hr

theorem index_format {β : Type} [Encode β] {m} {z : α → β}
    (hz : Runs m C z)
    {w : α → Word d}
    (hw : ∀ D : Ctx α, Runs .nc D n → D.Poly n → Runs .nc D z → Runs .nc D w) :
    Index m C (fun x => M.format (n x) (w x)) := by
  refine Index.supply hz (by simp only [length_format]; nc) ?_
  have e := Ext.more hz.small
  have hn' := hn.lift e
  have hw' := hw _ hn' (e.poly pn) Runs.extra
  unfold format
  nc

end

attribute [local nc] tob_nc read_nc

/-! ### Uniform raw word length

An easy way to deduce the length bound on valid requests from
NC propagation: enumerate (overenumerate) the requests as a
function of `n`, still in NC. We can fix one operand `r` in `read`
thanks to length invariance.
-/

def cross {β γ : Type} (xs : List β) (ys : List γ) : List (β × γ) :=
  xs.flatMap (fun x => ys.map (fun y => (x, y)))

theorem mem_cross {β γ : Type} {xs : List β} {ys : List γ}
    {x y} (hx : x ∈ xs) (hy : y ∈ ys) : (x, y) ∈ cross xs ys :=
  List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨y, hy, rfl⟩⟩

@[local nc]
theorem cross_nc {α β γ : Type} [Encode β] [Encode γ] {C : Ctx α}
    {xs : α → List β} {ys : α → List γ}
    (hx : Runs .nc C xs) (hy : Runs .nc C ys) :
    Runs .nc C (fun a => cross (xs a) (ys a)) := by
  unfold cross
  nc

def axes (d : ℕ) : List (Axis d) := Finset.univ.toList

theorem axes_mem (a : Axis d) : a ∈ axes d := by simp [axes]

def wires (n : ℕ) := cross (axes d) (List.range (M.k * n + M.side))

def pins (n : ℕ) : List (Option (Wire d)) := none :: (M.wires n).map some

def starts (n : ℕ) := cross (List.range (M.k * n + 1)) (M.wires n)

def pool (n : ℕ) : List (Word d) :=
  (cross (M.starts n) (cross (M.pins n) (M.pins n))).map
    (fun a => M.tob n a.1.1 a.1.2 a.2.1 a.2.2) ++
  (cross (M.starts n) (axes d)).map (fun a => M.read n a.1.1 a.1.2 a.2 0)

theorem pool_nc {α : Type} {C : Ctx α} :
    Runs .nc C (fun a => (M.pool (C.n a)).flatten) := by
  unfold pool starts pins wires
  nc

theorem pool_short :
    ∀ᶠ n in atTop, (M.pool n).flatten.length ≤ qp M.K n := by
  let C : Ctx ℕ := ⟨fun n => n, atTop, fun _ => 0, .const _⟩
  have h : NC.IsPoly atTop (fun n => n) (fun n => (M.pool n).flatten.length) :=
    (M.pool_nc (C := C)).polyLength
  exact (qp_dominates h).mono fun n hn =>
    hn.trans (qp_mono (by unfold K level; omega) _)

section

variable {n b : ℕ} {t : Wire d}

theorem wires_mem (hb : b ≤ M.k * n) (ht : t.2 < b + M.side) :
    t ∈ M.wires n :=
  mem_cross (axes_mem t.1) (List.mem_range.mpr (by omega))

theorem starts_mem (hb : b ≤ M.k * n) (ht : t.2 < b + M.side) :
    (b, t) ∈ M.starts n :=
  mem_cross (List.mem_range.mpr (by omega)) (M.wires_mem hb ht)

theorem pins_mem (hb : b ≤ M.k * n) {p} (hp : Control (b + M.side) t p) :
    p ∈ M.pins n := by
  cases p with
  | none => exact List.mem_cons_self
  | some s =>
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨s, M.wires_mem hb (hp s rfl).2, rfl⟩)

theorem tob_short (hb : b ≤ M.k * n) (ht : t.2 < b + M.side)
    {p q} (hp : Control (b + M.side) t p) (hq : Control (b + M.side) t q) :
    (M.tob n b t p q).length ≤ (M.pool n).flatten.length := by
  apply List.Sublist.length_le
  apply List.sublist_flatten_of_mem
  apply List.mem_append.mpr
  exact Or.inl (List.mem_map.mpr ⟨_, mem_cross (M.starts_mem hb ht)
    (mem_cross (M.pins_mem hb hp) (M.pins_mem hb hq)), rfl⟩)

theorem read_short (hb : b ≤ M.k * n) (ht : t.2 < b + M.side) (a r) :
    (M.read n b t a r).length ≤ (M.pool n).flatten.length := by
  rw [read, Job.probe_length _ _ _ r 0]
  apply List.Sublist.length_le
  apply List.sublist_flatten_of_mem
  apply List.mem_append.mpr
  exact Or.inr (List.mem_map.mpr ⟨_, mem_cross (M.starts_mem hb ht) (axes_mem a), rfl⟩)

end

/-! ### Final formatting -/

theorem format_realizes :
    ∀ᶠ n in atTop,
      ∀ {b w z L}, w.length ≤ (M.pool n).flatten.length →
        (M.job n b).Delivers z w L →
        Realizes (M.K + 2) n z (M.format n w) L := by
  filter_upwards [M.pool_short, qp_pow_eventually M.K 2, qp_pow_eventually (M.K + 1) 6]
    with n hpool h2 h6
  intro b w z L hw hd
  obtain ⟨h0, H, ht, rfl⟩ := hd
  let B : ℝ := qp M.K n
  have hb : 1 ≤ B := Nat.one_le_cast.mpr (qp_pos ..)
  have hf : Trace n B ((M.job n b).tube z) (M.format n w) H := by
    have hlen : (subdivide (qp M.K n) w).length ≤ qp (M.K + 1) n := by
      rw [length_subdivide]
      rw [sq] at h2
      exact (Nat.mul_le_mul_right _ (hw.trans hpool)).trans h2
    rw [format, fit_of_le hlen, ← one_mul H]
    exact (subdivide_trace (qp_pos ..) ht).append
      (Trace.blank (zero_le_one.trans hb) RawQ.toRat_zero _)
  apply hf.path hb _ _ h0
  · rw [length_format]
    let U : ℝ := qp (M.K + 1) n
    have hu : B ≤ U := Nat.cast_le.mpr (qp_mono (Nat.le_succ _) _)
    have hu2 : 2 ≤ U := by
      have hn : 2 ≤ qp (M.K + 1) n :=
        ((Nat.le_add_left ..).trans (qp_ge_self n)).trans (qp_mono (by omega) _)
      unfold U
      exact_mod_cast hn
    have hu6 : U ^ 6 ≤ (qp (M.K + 2) n : ℝ) := by
      unfold U
      exact_mod_cast h6
    change B + U * B ^ 4 ≤ _
    est [hb, hu, hu2, hu6]
  · exact (Metric.ball_subset_ball (gap_anti (Nat.le_add_right ..) _)).trans
      Metric.ball_subset_closedBall

/-- Finished macro compiler. -/
def compiler : Compiler d M.side M.k where
  J := M.K + 1
  K := M.K + 2
  tob n b t p q := M.format n (M.tob n b t p q)
  read n b t a r := M.format n (M.read n b t a r)
  length_tob _ _ _ _ _ := M.length_format ..
  length_read _ _ _ _ _ := M.length_format ..
  valid_tob _ _ _ _ _ := M.valid_format _ _
  valid_read _ _ _ _ _ := M.valid_format _ _
  index_tob hn pn hb ht hp hq :=
    M.index_format hn pn ((hb.pair ht).pair (hp.pair hq)) fun _ hn' pn' hz =>
      M.tob_nc hn' pn' hz.fst.fst hz.fst.snd hz.snd.fst hz.snd.snd
  index_read hn pn hb ht ha hr :=
    M.index_format hn pn ((hb.pair ht).pair (ha.pair hr)) fun _ hn' pn' hz =>
      M.read_nc hn' pn' hz.fst.fst hz.fst.snd hz.snd.fst hz.snd.snd
  sound_tob := by
    filter_upwards [M.format_realizes, Job.eventual_ready M] with n hf hh
    intro b hb t ht p q hp hq z u hd
    apply hf (b := b) (M.tob_short hb ht hp hq)
    rw [tob, job, min_eq_left hb]
    exact Job.gate_delivers (hh b hb) ht hp hq hd
  sound_read := by
    filter_upwards [M.format_realizes, Job.eventual_ready M] with n hf hh
    intro b hb t ht a e r hr z u hz hd
    apply hf (b := b) (M.read_short hb ht a r)
    rw [read, job, min_eq_left hb]
    exact Job.probe_delivers (hh b hb) ht e hr hz hd

end Device

public theorem compilerTheorem : CompilerTheorem := by
  intro d k hd
  obtain ⟨T, ht⟩ := thresholdTheorem d (level k)
  refine ⟨T.K + level k + 2, fun side hs => ?_⟩
  exact ⟨Device.compiler ⟨hd, side, hs, k, T, ht⟩, rfl⟩

end OAI.MathematicalPhysics.NewtonianGravity.Three.Baker
