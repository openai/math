module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.LABand
import Mathlib.Analysis.Matrix.Spectrum
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Transfer of finite-dimensional matrix results along Pins

The raw matrices are called Boxes here. Slot conventions to also cover
the possibility of empty node sets.

* Transfer spectral theorem.
* Simultaneous selection for strict metric inequalities, jointly liftable
  with band parameter. To impose the tail condition exactly we select through
  a compression parametrization `stamp` instead of imposing equations.
* A propagation/commutator estimate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable

set_option autoImplicit false

noncomputable section
open scoped ZoomCalc.ZRead
open Ultra ZoomCalc Pins
open scoped ComplexConjugate Matrix Classical
variable [Zoom]

namespace Pins
variable (p : Pins)

section
variable [UIdx]

abbrev Box := Matrix ↥p.nodes ↥p.nodes ℂ

def slot (M : p.Box) (x y : p.Index) :=
  if hx : x ∈ p.nodes then if hy : y ∈ p.nodes then M ⟨x, hx⟩ ⟨y, hy⟩ else 0 else 0

theorem slot_mem (M : p.Box) {x y : p.Index} (hx : x ∈ p.nodes) (hy : y ∈ p.nodes) :
    p.slot M x y = M ⟨x, hx⟩ ⟨y, hy⟩ := by rw [slot, dite_eq_left hx, dite_eq_left hy]

def act (M : p.Box) (u : p.Index → ℂ) (x : p.Index) : ℂ :=
  ∑ y ∈ p.nodes, p.slot M x y * u y

theorem slot_mul (M N : p.Box) {x y} (hx : x ∈ p.nodes) (hy : y ∈ p.nodes) :
    p.act M (fun z => p.slot N z y) x = p.slot (M * N) x y := by
  rw [act, slot_mem p (M * N) hx hy, ← Finset.sum_coe_sort, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun z _ => by rw [slot_mem _ _ hx z.prop, slot_mem _ _ z.prop hy]

end

abbrev Boxes := [UIdx] → p.Box

variable {p}

def BoxRead (A : p.V → p.V) (M : p.Boxes) : Prop :=
  ∀ ⦃i j : p.Pin⦄ ⦃x y : Hy p.Index⦄,
    Reads i x → Reads j y → Reads (A (p.e j) i) (p.slot M x y)

namespace BoxRead
variable {A B A' B' : p.V → p.V} {M N : p.Boxes}

theorem congr (h : BoxRead A M) (e : Ev (M = N)) : BoxRead A N :=
  fun _ _ _ _ hx hy => (h hx hy).congr (e.mono fun he => congrArg (fun m => p.slot m _ _) he)

theorem column (h : BoxRead A M) {i} {y : Hy p.Index} (hi : Reads i y) :
    Reads (A (p.e i)) (fun x => p.slot M x y) :=
  fun _ _ _ hx => h hx hi

theorem one (p : Pins) : BoxRead (fun u : p.V => u) 1 := by
  intro i j x y hx hy
  apply ((reads_e hy).pin_apply hx).congr
  filter_upwards [hx.pin_mem, hy.pin_mem] with k hx' hy'
  rw [slot_mem _ _ hx' hy', Matrix.one_apply]
  simp only [Subtype.mk.injEq]

variable [GenericTheory]

theorem act (h : BoxRead A M) (ha : CoOp A B)
    {u : p.V} {v : Hy (p.Index → ℂ)} (hu : Reads u v) :
    Reads (A u) (p.act M v) := by
  intro i _ x hx
  rw [ha.kernel]
  exact reads_sum (fun _ _ _ hy => (h hx hy).mul (hu.pin_apply hy))

theorem mul (h : BoxRead A M) (g : BoxRead A' N) (ha : CoOp A B) :
    BoxRead (fun u => A (A' u)) (M * N) := by
  intro i j x y hx hy
  apply ((h.act ha (g.column hy)).pin_apply hx).congr
  filter_upwards [hx.pin_mem, hy.pin_mem] with k hx' hy'
  exact slot_mul _ _ _ hx' hy'

theorem adj (h : BoxRead A M) (ha : CoOp A B) : BoxRead B Mᴴ := by
  intro i j x y hx hy
  rw [← V.e_ip, ← ha.ip, V.ip_e]
  apply (h hy hx).conj.congr
  filter_upwards [hx.pin_mem, hy.pin_mem] with k hx' hy'
  rw [slot_mem _ _ hy' hx', slot_mem _ _ hx' hy']
  rfl

theorem eq (h : BoxRead A M) (g : BoxRead A' M) (ha : CoOp A B) (hb : CoOp A' B') :
    A = A' :=
  ha.ext hb fun _ => (h.column (.rep _)).uniq (g.column (.rep _))

theorem of_herm (ha : Herm A) :
    ∃ M : p.Boxes, BoxRead A M ∧ ∀ [UIdx], Mᴴ = M := by
  obtain ⟨k, hk⟩ := show Lifts (fun t : p.Pin × p.Pin => A (p.e t.2) t.1) by zread [ha.lifts]
  let M : p.Boxes := Matrix.of fun i j =>
    (k (i.1, j.1) + conj (k (j.1, i.1))) / 2
  refine ⟨M, ?_, ?_⟩
  · intro i j x y hx hy
    have h₁ : Reads (A (p.e j) i) (k (x, y)) := hk trivial (hx.pair hy)
    have h₂ : Reads (A (p.e j) i) (conj (k (y, x))) := by
      rw [← V.e_ip, ← ha.ip, V.ip_e]
      exact (hk trivial (hy.pair hx)).conj
    have h := (h₁.add h₂).div (.ofNat 2) two_ne_zero
    rw [add_self_div_two] at h
    apply h.congr
    filter_upwards [hx.pin_mem, hy.pin_mem] with m hx' hy'
    exact (slot_mem p M hx' hy').symm
  · intro _
    apply Matrix.ext
    intro i j
    simp only [M, Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def,
      map_div₀, map_add, map_ofNat, starRingEnd_self_apply]
    rw [add_comm]

theorem of_bound {c : Hy ℝ} (hc : Moderate c) (h : Ev (∀ x ∈ p.nodes, ∀ y ∈ p.nodes,
    ‖p.slot M x y‖ ≤ c)) :
    ∃ A B, CoOp A B ∧ BoxRead A M := by
  have each (j : p.Pin) : ∃ u : p.V, Reads u (fun x => p.slot M x (rep j)) := by
    apply exists_reads_vec_of_each
    intro i
    let z : Hy ℂ := p.slot M (rep i) (rep j)
    have hz : Ev (‖z‖ ≤ |c|) := by
      filter_upwards [h, (Reads.rep i).pin_mem, (Reads.rep j).pin_mem] with k hk hi hj
      exact (hk _ hi _ hj).trans (le_abs_self _)
    have h₁ : Moderate z.re := hc.of_bound (.of_abs_le (hz.mono fun he =>
      (Complex.abs_re_le_norm _).trans he))
    have h₂ : Moderate z.im := hc.of_bound (.of_abs_le (hz.mono fun he =>
      (Complex.abs_im_le_norm _).trans he))
    exact ⟨_, h₁.reads.mk h₂.reads⟩
  choose w hw using each
  have model : Models w (fun y x => p.slot M x y) := by
    intro j _ y hy
    exact (hw j).congr (((Reads.rep j).ev_pin_eq hy).mono fun he =>
      funext fun _ => congrArg _ (he.mpr rfl))
  obtain ⟨_, _, ha, e⟩ := CoOp.of_columns ⟨_, model⟩
  exact ⟨_, _, ha, fun _ _ _ _ hx hy => by rw [e]; exact (model trivial hy).pin_apply hx⟩

end BoxRead

/-! ## Spectral theorem -/

structure Diagonalizes [UIdx] (M N : p.Box) : Prop where
  left : Nᴴ * N = 1
  right : N * Nᴴ = 1
  off (x y) (h : x ≠ y) : (Nᴴ * (M * N)) x y = 0
  bound (x) (hx : x ∈ p.nodes) (y) (hy : y ∈ p.nodes) : ‖p.slot N x y‖ ≤ 1

theorem box_diagonalize [UIdx] {M : p.Box} (h : M.IsHermitian) :
    ∃ N, Diagonalizes M N := by
  refine ⟨h.eigenvectorUnitary, h.eigenvectorUnitary.prop.1, h.eigenvectorUnitary.prop.2,
    fun x y hxy => ?_, fun x hx y hy => ?_⟩
  · have e := h.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star, mul_assoc,
      Matrix.star_eq_conjTranspose] at e
    rw [e, Matrix.diagonal_apply_ne _ hxy]
  · rw [slot_mem _ _ hx hy, h.eigenvectorUnitary_apply]
    exact (PiLp.norm_apply_le ..).trans (h.eigenvectorBasis.orthonormal.norm_eq_one _).le

theorem spectral [GenericTheory] {A : p.V → p.V} (h : Herm A) :
    ∃ U V d, CoOp U V ∧ (∀ x, V (U x) = x) ∧ (∀ x, U (V x) = x) ∧
      (∀ i, conj ((d : p.V) i) = d i) ∧ ∀ x, A (U x) = U (p.diag d x) := by
  obtain ⟨M, hm, hme⟩ := BoxRead.of_herm h
  let N : p.Boxes := (box_diagonalize hme).choose
  have dg [UIdx] : Diagonalizes M N := (box_diagonalize hme).choose_spec
  obtain ⟨U, V, hU, hu⟩ := BoxRead.of_bound (M := N) (Moderate.const 1) (.of_forall dg.bound)
  have hv := hu.adj hU
  have leq := ((hv.mul hu hU.symm).congr (.of_forall dg.left)).eq (.one p)
    (hU.symm.comp hU) (.id p)
  have req := ((hu.mul hv hU).congr (.of_forall dg.right)).eq (.one p)
    (hU.comp hU.symm) (.id p)
  let B (x) := V (A (U x))
  have hb : Herm B := hU.symm.comp (h.comp hU)
  have br := hv.mul (hm.mul hu h) hU.symm
  let d : p.V := ⟨fun i => B (p.e i) i, by zread [hb.lifts]⟩
  refine ⟨_, _, d, hU, congrFun leq, congrFun req, fun i => ?_, fun x => ?_⟩
  · change conj (B _ _) = B _ _
    rw [← Pins.V.ip_e, hb.ip, Pins.V.e_ip]

  · have be : B = p.diag d := by
      apply hb.ext (.diag d)
      intro j
      apply Pins.V.ext
      intro i
      rw [diag_apply, e_apply]
      split
      · subst j
        rw [mul_one]
      rename_i hij
      rw [mul_zero]
      apply (br (.rep i) (.rep j)).eq .zero
      filter_upwards [(Reads.rep i).pin_mem, (Reads.rep j).pin_mem,
        (Reads.rep i).ev_pin_eq (.rep j)] with k hi hj e
      rw [slot_mem _ _ hi hj]
      exact dg.off _ _ (fun he => hij (e.mp (congrArg Subtype.val he)))
    rw [← be]
    exact (congrFun req _).symm

end Pins

/-! ## Metric selection -/

namespace Selection
variable {p q : Pins}
variable {b : TrackBand p} {G : p.V → p.V} {r : ℝ}

def clip (t x : p.V) := x - p.diag t x

def stamp (t : p.V) (G : p.V → p.V) (x : p.V) :=
  p.diag t x + clip t (G (clip t x))

theorem herm_stamp (hb : b.Good) (hg : Herm G) : Herm (stamp b.tail G) := by
  have hc : Herm (clip b.tail) := (.sub (.id p) hb.tail_herm)
  exact hb.tail_herm.add (hc.comp (hg.comp hc))

section
variable [GenericTheory]

theorem stamp_tail (hg : Herm G) (x) (hx : b.AtTail x) :
    stamp b.tail G x = x := by
  rw [stamp]
  have hz : p.diag b.tail 0 = 0 := (CoOp.diag _).map_zero
  rw [clip, clip, hx.diag_eq, sub_self, hg.map_zero, hz, sub_zero, add_zero]

theorem stamp_eq (hb : b.Good) (hg : Herm G) (ht : ∀ x, b.AtTail x → G x = x) :
    stamp b.tail G = G := by
  have tail (x) : p.diag b.tail (G x) = p.diag b.tail x :=
    V.ext_ip' fun y => by rw [hb.tail_herm.ip, hg.ip, ht _ (hb.atTail y), hb.tail_herm.ip]
  funext x
  rw [stamp, clip, clip, tail, hb.tail_herm.map_sub, (hb.atTail x).diag_eq,
    sub_self, sub_zero, hg.map_sub, ht _ (hb.atTail x), add_sub_cancel]

end

section
variable (p) [UIdx]

def stampR (t : p.Index → ℂ) (M : p.Box) (x : p.Index → ℂ) : p.Index → ℂ :=
  let u := p.act M (x - t * x)
  t * x + (u - t * u)

def score (t : p.Index → ℂ) (M : p.Box) (x : p.Index → ℂ) : ℝ :=
  (inner ℂ (p.cut x) (p.cut (stampR p t M x))).re

def speed (t : p.Index → ℂ) (M : p.Box) (x y : p.Index → ℂ) : ℝ :=
  (inner ℂ (p.cut (stampR p t M x)) (p.cut y)).re

def Accept (r : ℝ) (t : p.Index → ℂ) (R : (p.Index → ℂ) → (p.Index → ℂ))
    (M : p.Box) : Prop :=
  Mᴴ = M ∧
  (∀ x ∈ p.nodes, ∀ y ∈ p.nodes, ‖p.slot M x y‖ ≤ 2 * stepR (-r)) ∧
  ∀ u, ‖p.cut u‖ = 1 →
    stepR r < score p t M u ∧ score p t M u < stepR (-r) ∧
      speed p t M u (R u) < 0.899 * score p t M u

end

variable [GenericTheory]
variable {M : p.Boxes} {t : Hy (p.Index → ℂ)}
  {R : Hy ((p.Index → ℂ) → (p.Index → ℂ))}

section
variable {a x y : p.V} {u v : Hy (p.Index → ℂ)}

theorem reads_stamp (h : BoxRead G M) (hg : Herm G) (ht : Reads a t) (hx : Reads x u) :
    Reads (stamp a G x) (stampR p t M u) := by
  have hr := h.act hg (hx.sub (reads_diag ht hx))
  exact (reads_diag ht hx).add (hr.sub (reads_diag ht hr))

theorem reads_score (h : BoxRead G M) (hg : Herm G) (ht : Reads a t) (hx : Reads x u) :
    Reads (quad (stamp a G) x) (score p t M u) :=
  (hx.ip (reads_stamp h hg ht hx)).re

theorem reads_speed (h : BoxRead G M) (hg : Herm G) (ht : Reads a t)
    (hx : Reads x u) (hy : Reads y v) :
    Reads ((stamp a G x).ip y).re (speed p t M u v) :=
  ((reads_stamp h hg ht hx).ip hy).re

end

omit [GenericTheory] in
theorem reads_rate : Reads (0.899 : K) 0.899 := by
  convert Reads.real 0.899 using 1
  norm_num [map_ofNat]

theorem exists_accept (hb : b.Good) (hs : b.Stable r) (ht : Reads b.tail t)
    (hr : Models b.rhs R) :
    Ev (∃ M, Accept p r t R M) := by
  obtain ⟨G, hg, htail, hx⟩ := hs
  obtain ⟨M, hm, herme⟩ := BoxRead.of_herm hg
  suffices h : Ev (Accept p r t R M) from h.mono fun h => ⟨_, h⟩
  unfold Accept
  rw [ev_and, ev_and]
  refine ⟨.of_forall herme, ?_, ?_⟩
  · have pos (x : p.V) : 0 ≤ quad G x := by
      by_cases hz : x = 0
      · rw [hz, quad_zero]
      exact le_trans (mul_nonneg (mon_pos _).le (sq_nonneg _)) (hx x hz).1.le
    have upper (x : p.V) : quad G x ≤ mon (-r) * x.size ^ 2 := by
      by_cases hz : x = 0
      · rw [hz, quad_zero]
        exact mul_nonneg (mon_pos _).le (sq_nonneg _)
      exact (hx x hz).2.1.le
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx' => ev_forall.mpr fun y =>
      ev_imp.mpr fun hy' => ?_
    have hxy := hm (p.reads_pin hx') (p.reads_pin hy')
    refine (hxy.norm.ev_lt ((Reads.ofNat 2).mul (.mon _)) ?_).mono fun e => e.le
    apply lt_of_le_of_lt ((V.abs_le ..).trans (hg.psd_le pos (mon_pos _).le upper _))
    rw [V.size_e, mul_one, two_mul]
    exact lt_add_of_pos_right _ (mon_pos _)
  · refine ev_forall.mpr fun u => ev_imp.mpr fun hu => ?_
    obtain ⟨x, hxx, hxu⟩ := sphere_model.sound hu
    change x.size = 1 at hxx
    have he := hx x (x.size_pos.mp (by rw [hxx]; exact zero_lt_one))
    rw [hxx, one_pow, mul_one, mul_one] at he
    have sc := reads_score hm hg ht hxu
    have sp := reads_speed hm hg ht hxu (hr trivial hxu)
    rw [stamp_eq hb hg htail] at sc sp
    exact ((Reads.mon _).ev_lt sc he.1).and
      ((sc.ev_lt (.mon _) he.2.1).and (sp.ev_lt (reads_rate.mul sc) he.2.2))

theorem tested {H : p.V → p.V} (hb : b.Good) (h : Herm H)
    (htail : ∀ x, b.AtTail x → H x = x)
    (unit : ∀ x : p.V, x.size = 1 → mon r ≤ quad H x ∧ quad H x ≤ mon (-r) ∧
      ((H x).ip (b.rhs x)).re ≤ 0.899 * quad H x) :
    b.StableWeak r H := by
  have aux (x : p.V) : mon r * x.size ^ 2 ≤ quad H x ∧
      quad H x ≤ mon (-r) * x.size ^ 2 ∧ ((H x).ip (b.rhs x)).re ≤ 0.899 * quad H x := by
    induction x using V.unit_induction with
    | zero => simp [h.map_zero]
    | step x hx a ha =>
      obtain ⟨lo, up, gr⟩ := unit x hx
      rw [h.quad_ksmul, V.size_ksmul, abs_of_pos ha, hx, mul_one]
      rw [h.map_ksmul, hb.rhs.map_ksmul, V.ksmul_ip, V.ip_ksmul,
        ← mul_assoc (a : KC), ← KC.ofK_mul, ← KC.smul_def, KC.smul_re,
        ← pow_two, mul_left_comm (0.899 : K), mul_comm (mon r), mul_comm (mon (-r))]
      exact ⟨mul_le_mul_of_nonneg_left lo (sq_nonneg _),
        mul_le_mul_of_nonneg_left up (sq_nonneg _), mul_le_mul_of_nonneg_left gr (sq_nonneg _)⟩
  exact ⟨h, htail, fun x => (aux x).1, fun x => (aux x).2.1, fun x => (aux x).2.2⟩

theorem of_accept (hb : b.Good) (ht : Reads b.tail t) (hr : Models b.rhs R)
    (h : Ev (Accept p r t R M)) :
    ∃ H, b.StableWeak r H ∧ Models H (stampR p t M) := by
  obtain ⟨G, D, hg, hm⟩ := BoxRead.of_bound
    ((Moderate.const 2).mul (moderate_stepR _)) (h.mono fun e => e.2.1)
  have e := ((hm.adj hg).congr (h.mono fun a => a.1)).eq hm hg.symm hg
  subst D
  refine ⟨stamp b.tail G, tested hb (herm_stamp hb hg) (stamp_tail hg) ?_,
    fun _ _ _ hx => reads_stamp hm hg ht hx⟩
  intro x hx
  obtain ⟨u, hu, hxu⟩ := sphere_model.complete hx
  have tests := (h.and hu).mono fun he => he.1.2.2 u he.2
  have sc := reads_score hm hg ht hxu
  have sp := reads_speed hm hg ht hxu (hr trivial hxu)
  exact ⟨(Reads.mon _).le sc (tests.mono fun e => e.1.le),
    sc.le (.mon _) (tests.mono fun e => e.2.1.le),
    sp.le (reads_rate.mul sc) (tests.mono fun e => e.2.2.le)⟩

public theorem simultaneous (b : q.Pin → TrackBand p)
      (mask : q.V) (hm : ∀ i, mask i = 0 ∨ mask i = 1)
      (ht : LiftsOn (fun i => (b i).tail) {i | mask i = 1})
      (hr : LiftsOn (fun ix : q.Pin × p.V => (b ix.1).rhs ix.2) {ix | mask ix.1 = 1})
      (hb : ∀ i, mask i = 1 → (b i).Good)
      {r : ℝ} (hs : ∀ i, mask i = 1 → (b i).Stable r) :
    ∃ G : q.Pin → p.V → p.V, Lifts (fun ix : q.Pin × p.V => G ix.1 ix.2) ∧
      ∀ i, mask i = 1 → (b i).StableWeak r (G i) := by
  obtain ⟨t, ht⟩ := ht
  obtain ⟨R, hR⟩ := hr
  let want [UIdx] (i : q.Index) := Accept p r (t i) (fun x => R (i, x))
  let M [UIdx] (i : q.Index) : p.Box := Classical.epsilon (want i)
  let H [UIdx] (i : q.Index) :=
    if 1 < (rep mask i).re * 2 then stampR p (t i) (M i) else fun _ => 0
  have each (i : q.Pin) :
      ∃ G, (mask i = 1 → (b i).StableWeak r G) ∧ Models G (H (rep i)) := by
    have hr := ((Reads.rep mask).pin_apply (.rep i)).re.mul (.ofNat 2)
    rcases hm i with e | e <;> rw [e] at hr
    · refine ⟨fun _ => 0, fun h => (zero_ne_one (e.symm.trans h)).elim,
        fun _ _ _ _ => Reads.zero.congr ?_⟩
      filter_upwards [hr.ev_lt Reads.one (by rw [KC.zero_re, zero_mul]; exact zero_lt_one)]
        with k hk
      unfold H
      rw [ite_eq_right hk.not_gt]

    · have hi := Reads.rep i
      have hv : Models (b i).rhs (fun x => R (rep i, x)) :=
        fun _ _ _ hx => hR e (hi.pair hx)
      obtain ⟨G, hg, mod⟩ := of_accept (M := M (rep i)) (hb _ e) (ht e hi) hv
        ((exists_accept (hb _ e) (hs _ e) (ht e hi) hv).mono Classical.epsilon_spec)
      refine ⟨G, fun _ => hg, fun _ _ _ hx => (mod trivial hx).congr ?_⟩
      filter_upwards [Reads.one.ev_lt hr (by rw [KC.one_re, one_mul]; exact one_lt_two)] with k hk
      unfold H
      rw [ite_eq_left hk]
  choose G hg model using each
  refine ⟨G, ⟨fun t => H t.1 t.2, ?_⟩, hg⟩
  intro ix _ y hy
  apply (model ix.1 trivial hy.snd).congr
  exact ((Reads.rep ix.1).ev_pin_eq hy.fst).mono fun he =>
    congrArg (fun i => H i y.2) (he.mpr rfl)

end Selection

/-! ## The locality commutator estimate

Use two bounded sawtooth functions offset from each other applied to the
observable divided by an intermediate scale. On each row of the commutator
one can replace the observable with one of these two, multiplied by the
scale. This works because all the other columns hitting that row are very
close to it on this scale.
-/

namespace Steps
open scoped RealArith

def Mid (x : ℝ) := 1 / 4 ≤ Int.fract x ∧ Int.fract x ≤ 3 / 4

omit [Zoom] in
theorem mid_shift (x : ℝ) (hx : ¬ Mid x) : Mid (x + 1 / 2) := by
  have lo := Int.floor_le x
  have hi := Int.lt_floor_add_one x
  unfold Mid Int.fract at *
  rcases not_and_or.mp hx with hx | hx
  · have e : ⌊x + 1 / 2⌋ = ⌊x⌋ := by
      apply Int.floor_eq_iff.mpr
      constructor <;> rarith [lo, hi, not_le.mp hx]
    rw [e]
    constructor <;> rarith [lo, hi, not_le.mp hx]
  · have e : ⌊x + 1 / 2⌋ = ⌊x⌋ + 1 := by
      apply Int.floor_eq_iff.mpr
      push_cast
      constructor <;> rarith [lo, hi, not_le.mp hx]
    rw [e, Int.cast_add, Int.cast_one]
    constructor <;> rarith [lo, hi, not_le.mp hx]

omit [Zoom] in
theorem near {x y c : ℝ} (hx : Mid (x + c)) (h : |x - y| < 1 / 4) :
    Int.fract (x + c) - Int.fract (y + c) = x - y := by
  unfold Mid Int.fract at *
  rw [abs_lt] at h
  have e : ⌊y + c⌋ = ⌊x + c⌋ := by
    apply Int.floor_eq_iff.mpr
    constructor <;> rarith [hx.1, hx.2, h.1, h.2]
  rw [e, sub_sub_sub_cancel_right, add_sub_add_right_eq_sub]

variable {p : Pins}

theorem saw {u : p.Pin → K} {g : Hy (p.Index → ℝ)} (hu : Models u g) (c : ℝ) :
    ∃ r : p.V, (∀ i, Price 0 (r i)) ∧
      ∀ i, Ev (Mid (g (rep i) + c)) → ∀ j, High 0 (u i - u j) →
        r i - r j = ((u i - u j : K) : KC) := by
  have each (i : p.Pin) : Moderate (Int.fract (g (rep i) + c)) :=
    (Moderate.const 1).of_bound (.of_abs_le (.of_forall (by
      intro _
      rw [abs_of_nonneg (Int.fract_nonneg _), abs_one]
      exact (Int.fract_lt_one _).le)))
  obtain ⟨r, hr⟩ := exists_reads_vec_of_each
    (x := fun x => ((Int.fract (g x + c) : ℝ) : ℂ))
    (p := p) fun i => ⟨_, (each i).reads.ofK⟩
  refine ⟨r, fun i => ?_, fun i hi j h => ?_⟩
  · apply price_norm_iff.mp
    exact Price.one.of_le (KC.abs_nonneg _) ((hr.pin_apply (.rep i)).norm.le .one
      (.of_forall (by intro _; rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Int.fract_nonneg _)]; exact (Int.fract_lt_one _).le)))
  · have hz := (hu trivial (.rep i)).sub (hu trivial (.rep j))
    have small : Ev (|g (rep i) - g (rep j)| < 1 / 4) := by
      apply hz.abs.ev_lt (Reads.one.div (.ofNat 4) (by norm_num))
      rw [← abs_of_pos (show (0 : K) < 1 / 4 by norm_num)]
      exact h.abs_lt (by zprice [])
    apply ((hr.pin_apply (.rep i)).sub (hr.pin_apply (.rep j))).eq hz.ofK
    exact (hi.and small).mono fun he => by rw [← Complex.ofReal_sub, near he.1 he.2]

variable [GenericTheory]

theorem price_choice {x y z : p.V} (hx : Price 0 x) (hy : Price 0 y)
    (h : ∀ i, z i = x i ∨ z i = y i) : Price 0 z := by
  refine sub_add_cancel z x ▸ Price.add ?_ hx
  apply V.price_mono _ (hy.sub hx)
  intro i
  rw [V.sub_apply, V.sub_apply]
  rcases h i with e | e
  · rw [e, sub_self, KC.abs_zero]
    exact KC.abs_nonneg _
  · rw [e]

variable {A B : p.V → p.V}

def comm (A : p.V → p.V) (m v : p.V) := p.diag m (A v) - A (p.diag m v)

theorem formula (h : CoOp A B) (m v : p.V) (i) :
    comm A m v i = ∫ᶻ j, (m i - m j) * (A (p.e j) i * v j) ∂p.pinZ := by
  rw [comm, V.sub_apply, diag_apply, h.kernel v, h.kernel (p.diag m v),
    ← pinZ_mul, ← integralZ_sub]
  refine integralZ_congr fun j _ => ?_
  rw [sub_mul, diag_apply, mul_left_comm (m j)]

theorem normalized (h : CoOp A B) (ha : OpBound 0 A)
    {m : p.V} (hr : ∀ i, ((m i).re : KC) = m i)
    (hnear : ∀ i j, A (p.e j) i ≠ 0 → High 0 (m i - m j)) :
    OpBound 0 (comm A m) := by
  obtain ⟨g, hg⟩ := show Lifts (fun i => (m i).re) by zread
  intro v hv
  have each (c : ℝ) : ∃ x, Price 0 x ∧
      ∀ i, Ev (Mid (g (rep i) + c)) → comm A m v i = (x : p.V) i := by
    obtain ⟨r, hp, e⟩ := saw hg c
    refine ⟨comm A r v, ((OpBound.diag hp) _ (ha v hv)).sub
      (ha _ (OpBound.diag hp _ hv)), fun i hi => ?_⟩
    rw [formula h, formula h]
    refine integralZ_congr fun j _ => ?_
    by_cases hz : A (p.e j) i = 0
    · rw [hz, zero_mul, mul_zero, mul_zero]
    rw [e i hi j]
    · rw [KC.ofK_sub, hr, hr]
    · rw [← KC.sub_re]
      zprice [hnear i j hz]
  obtain ⟨x, hx, ex⟩ := each 0
  obtain ⟨y, hy, ey⟩ := each (1 / 2)
  apply price_choice hx hy
  intro i
  simp only [add_zero] at ex
  by_cases he : Ev (Mid (g (rep i)))
  · exact .inl (ex i he)
  · exact .inr (ey i ((ev_not.mpr he).mono (mid_shift _)))

theorem comm_ksmul (h : CoOp A B) (a : K) (m v : p.V) :
    comm A (a • m) v = a • comm A m v := by
  have e (u) : p.diag (a • m) u = a • p.diag m u :=
    V.ext fun _ => by rw [diag_apply, V.ksmul_apply, V.ksmul_apply, diag_apply, mul_assoc]
  rw [comm, e, e, h.map_ksmul, comm, smul_sub]

theorem estimate (h : CoOp A B) (ha : OpBound 0 A)
    {m : p.V} (hm : ∀ i, conj (m i) = m i)
    {b : ℝ} (hnear : ∀ i j, A (p.e j) i ≠ 0 → Price b (m i - m j)) :
    OpBound b (comm A m) := by
  intro v hv
  refine Price.close fun a hlt => ?_
  have real (i) : conj ((mon (-a) • m) i) = (mon (-a) • m) i := by
    rw [V.ksmul_apply, map_mul, KC.conj_ofK, hm]
  have e : Price 0 (comm A (mon (-a) • m) v) := by
    refine normalized h ha (fun i => KC.ext (KC.ofK_re _) ?_) ?_ v hv
    · rw [KC.ofK_im]
      exact (neg_eq_self.mp ((KC.conj_im _).symm.trans (congrArg KC.im (real i)))).symm
    · intro i j hij
      rw [V.ksmul_apply, V.ksmul_apply, ← mul_sub]
      zprice [hnear i j hij, hlt]
  rw [comm_ksmul h] at e
  zprice [e]

end Steps
omit [Zoom] in
public theorem expansionTheory [GenericTheory] : Pins.ExpansionTheory where
  spectral := Pins.spectral
  comm := Steps.estimate

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.WStable.expansionTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable
