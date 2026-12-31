module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Smear.Window.Corridor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Man

/-!
# Short radial evolution on the annulus

This is the proof of `SmearTheory`. We instantiate the local
short-evolution geometry of `Room.Radial` and iterate its success
estimates. The window's `fee` covers the low costs of the geometry;
the width hypotheses leave plenty of gain over that cost.

* We start from the geometry developed in `Corridor`, instantiating
  shortness with `Good.short` and metric soundness with `Sound.sector`.
* `Good.collect`: recovering via flux.
* `Good.respond`: given a tangential source of some price, respond
  by an edit, using two integrations of the radial impulse. Scalar
  tapering is legitimate on the depths in question. The source is
  already stopped away from the top, so the primitives have zero
  inlet jets.
* `Good.smear`: iteration on the price of the projected defect.
  We taper the tangential target to zero near the top (`Good.aim`);
  there the `untouched` hypothesis kicks in. On the low side
  we trust the result only after a small outward shift, to leave
  room for tapering the edit itself. Thus both top and bottom
  internal thresholds advance in each step (`Stage`).
* Lastly, the regularity and covariance results about the bare
  equation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Smear.Window

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open scoped RealArith

open ZoomCalc T.Glide EE.Spot
open scoped Matrix

/-!
## Tangential projection and divergence recovery
-/

section

variable [Zoom] {w : Window} (h : w.Good)

open Matrix Rotate Room.Radial Geo

variable {x : K4}

variable {i : Iso} {A B A' B' : KMat 4 4}

/-- Matrix covariance under Euclidean isometry. -/
def Cov (i : Iso) (A A' : KMat 4 4) := A' = i.m * A * i.mᵀ

namespace Cov

theorem mul (a : Cov i A A') (b : Cov i B B') : Cov i (A * B) (A' * B') := by
  unfold Cov at *
  rw [a, b, mul_assoc, ← mul_assoc i.mᵀ, ← mul_assoc i.mᵀ, i.orth, one_mul]
  simp only [mul_assoc]

theorem sub (a : Cov i A A') (b : Cov i B B') : Cov i (A - B) (A' - B') := by
  unfold Cov at *
  rw [a, b, mul_sub, sub_mul]

theorem transpose (a : Cov i A A') : Cov i Aᵀ A'ᵀ := by
  unfold Cov at *
  rw [a, transpose_mul, transpose_transpose, transpose_mul, mul_assoc]

theorem one : Cov i 1 1 := by
  rw [Cov, mul_one, mul_eq_one_comm.mp i.orth]

theorem outer {y z y' z' : K4} (e : y' = i.m *ᵥ y) (f : z' = i.m *ᵥ z) :
    Cov i (vecMulVec y z) (vecMulVec y' z') := by
  rw [Cov, e, f, mul_vecMulVec, vecMulVec_mul, vecMul_transpose]

end Cov

theorem price_outer {p q} {y z : K4} (a : Price p y) (b : Price q z) :
    Price (p + q) (vecMulVec y z) := fun i j => (a i).mul (b j)

theorem project_symm (m : A.IsSymm) : (w.proj x A).IsSymm := by
  rw [proj, Matrix.IsSymm, transpose_mul, transpose_transpose, transpose_mul, m.eq, mul_assoc]

/-- Gap from the projection, in terms of the flux. -/
theorem gap_proj (m : A.IsSymm) :
    A - w.proj x A =
      w.projMat x * vecMulVec (A *ᵥ w.conormal x) (w.n x) +
        vecMulVec (w.n x) (A *ᵥ w.conormal x) := by
  rw [proj, mul_assoc, ← mul_vecMulVec]
  have a : (A *ᵥ w.conormal x) = w.conormal x ᵥ* A := by rw [← mulVec_transpose, m.eq]
  rw [a, ← vecMulVec_mul, projMat, transpose_sub, transpose_one, transpose_vecMulVec,
    mul_sub, mul_one, mul_sub, sub_mul, one_mul]
  abel

theorem fix_proj (m : A.IsSymm) (z : A *ᵥ w.conormal x = 0) : w.proj x A = A := by
  symm
  rw [← sub_eq_zero, gap_proj m, z]
  simp

def project (w : Window) (f : Bed) : Bed := fun v x => w.proj x (f v x)

namespace Good
include h
variable [ArcTheory] [StaffTheory]

theorem proj_flux (hx : x ∈ w.zone) (A) : w.proj x A *ᵥ w.conormal x = 0 := by
  rw [proj, ← mulVec_mulVec, projMat, transpose_sub, transpose_one, transpose_vecMulVec,
    sub_mulVec, one_mulVec, vecMulVec_mulVec, dotProduct_comm, h.normed hx]
  simp

theorem proj_price (hx : x ∈ w.zone) : Price (- (w.fee / 10)) (w.projMat x) :=
  (Price.one.mono (by rarith [h.fee_pos])).sub
    ((price_outer (h.n_fair hx).price (h.c_fair hx).price).mono (by rarith [h.fee_pos]))

theorem project_fee (hx : x ∈ w.zone) {p} (a : Price p A) : Price (p - w.fee / 4) (w.proj x A) :=
  (((h.proj_price hx).mul a).mul (h.proj_price hx).transposeZ).mono (by rarith [h.fee_pos])

theorem restore (hx : x ∈ w.zone) (m : A.IsSymm) {p}
    (a : Price p (w.proj x A)) (b : Price (p + w.fee) (A *ᵥ w.conormal x)) : Price p A := by
  have n := (h.n_fair hx).price
  rw [← sub_add_cancel A (w.proj x A), gap_proj m]
  exact ((((h.proj_price hx).mul (price_outer b n)).mono (by rarith [h.fee_pos])).add
    ((price_outer n b).mono (by rarith [h.fee_pos]))).add a

variable [Locate] [TransferTheory] [FilterTheory]

theorem fine_project {shifts} {f} (k : w.Fine shifts f) : w.Fine shifts (w.project f) where
  symm _ _ hx := project_symm (k.symm _ _ hx)
  wx := h.wx.mpr fun p hp v => by
    have q : Hol w.projMat (w.patch p) :=
      (Hol.const 1).sub (hol_matrix_iffZ.mpr fun i j =>
        ((h.patch_n hp).apply i).mul ((h.patch_c hp).apply j))
    have u : Hol (fun z => w.projMat z.2) (w.cloud v p) :=
      q.comp Hol.id.snd fun _ a => a.2
    exact (u.matMulZ (h.wx.mp k.wx p hp v)).matMulZ u.transposeZ
  lifts := by
    have q : LiftsOn w.projMat w.zone :=
      (LiftsOn.const 1).sub (.matrix fun i j => (h.lifts_n.apply i).mul (h.lifts_c.apply j))
    have u : LiftsOn (fun z : K × K4 => w.projMat z.2) (Set.univ ×ˢ w.zone) :=
      q.comp LiftsOn.id.snd fun _ a => a.2
    exact (u.matMul k.lifts).matMul (.matrix fun i j => u.entry j i)
  deck := by_move.mpr fun {i _} m v x hx =>
    have a : Cov i (w.projMat x) (w.projMat (i.pos x)) :=
      Cov.one.sub (.outer (h.move_n m hx) (h.move_c m hx))
    (a.mul (by_move.mp k.deck m v x hx)).mul a.transpose

end Good

omit [Zoom] in
theorem iterate {P : ℝ → Prop} {p q f : ℝ} (a : P p) (b : 0 < f)
    (step : ∀ r, p ≤ r → r < q → P r → P (r + f)) : ∃ r ≥ q, P r := by
  by_contra! k
  have loop (n : ℕ) : P (p + n * f) := by
    induction n with
    | zero => simpa using a
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact step _ (le_add_of_nonneg_right (by positivity))
        (lt_of_not_ge fun h => k _ h ih) ih
  obtain ⟨n, hn⟩ := exists_nat_gt ((q - p) / f)
  exact k _ ((sub_lt_iff_lt_add'.mp ((div_lt_iff₀ b).mp hn)).le) (loop n)

namespace Good
include h

variable [ArcTheory] [StaffTheory] [Locate] [TransferTheory] [FilterTheory]
  [ElemTheory] [Room.Radial.Theory]

theorem collect {g F : Bed} {l u : K} {B : Set K4} {p q : ℝ}
    (a : w.Sound g) (f : w.Reg F) (k : w.Sector l u B)
    (start : ∀ v x, x ∈ B → Price p (F v x))
    (tangent : ∀ v x, x ∈ B → Price q (w.proj x (F v x)))
    (inlet : ∀ v x, x ∈ B → w.b.level x = u → Price q (F v x))
    (div : ∀ r ∈ Set.Icc p q, (∀ v x, x ∈ B → Price r (F v x)) →
      ∀ v x, x ∈ B → Price (r - w.fee) (divDen (g v) (F v) x)) :
    ∀ v x, x ∈ B → Price (q - 100000 * w.fee) (F v x) := by
  refine Exists.elim (iterate (P := fun t => ∀ v x, x ∈ B → Price t (F v x))
    (q := q - 100000 * w.fee) start h.fee_pos ?_) fun _ j v x hx => (j.2 v x hx).mono j.1
  intro r pr rq m v x hx
  have sy : (w.strip u B).SymmOn (F v) := fun _ hy => f.symm _ _ (k.subset hy)
  refine h.restore (k.subset hx) (sy _ hx) ((tangent _ _ hx).mono (by rarith [rq, h.fee_pos])) ?_
  have j := Theory.flux_improves (h.short k) (a.sector h k v) sy (h.strip_reg k f (start v))
    (m v) (div r ⟨pr, by rarith [rq, h.fee_pos]⟩ m v) ?_ x hx
  · exact j.mono (show _ ≤ r + 10000 * w.fee by rarith [h.fee_pos])
  · intro y hy
    exact ((inlet v y hy.1 hy.2).mulVec (h.c_fair (k.subset hy.1)).price).mono
      (show r + 10000 * w.fee ≤ _ by rarith [rq, h.fee_pos])

end Good

end

/-!
## Impulse on the annular sector
-/

section

variable [Zoom] {w : Window} (h : w.Good)

open Matrix Rotate Room.Radial Geo

def pulse (w : Window) (g F : Bed) : Bed := fun v x =>
  (Strip.sq (g v x) (w.conormal x))⁻¹ •
    ((-(Cal.rt (g v x).det)⁻¹) • EE.rev (g v x) (g v x)⁻¹ (EE.raise (g v x) (F v x)))

variable {x : K4}

theorem pulse_eq (g F : Bed) (v u B) :
    w.pulse g F v x = (w.strip u B).impulse (g v) (F v) 0 x := by
  have t (c : K4) : EE.sym c 0 = 0 := by ext; simp [EE.sym]
  rw [Strip.impulse, Pi.zero_apply, t, add_zero]
  rfl

theorem pulse_zero {g F : Bed} {v} (e : F v x = 0) : w.pulse g F v x = 0 := by
  simp [pulse, e, EE.raise, EE.rev, EE.pair]

namespace Cov

variable {i : Iso} {A B A' B' : KMat 4 4}

theorem inv (a : Cov i A A') : Cov i A⁻¹ A'⁻¹ := by
  unfold Cov at *
  rw [a, Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_right_inv i.orth,
    inv_eq_right_inv (mul_eq_one_comm.mp i.orth), mul_assoc]

theorem det (a : Cov i A A') : A'.det = A.det := by
  unfold Cov at a
  rw [a, det_mul, mul_comm, ← det_mul, ← mul_assoc, i.orth, one_mul]

theorem trace (a : Cov i A A') : A'.trace = A.trace := by
  unfold Cov at a
  rw [a, trace_mul_cycle, i.orth, one_mul]

theorem pair (a : Cov i A A') (b : Cov i B B') : EE.pair A' B' = EE.pair A B :=
  (a.mul b.transpose).trace

theorem smul (a : Cov i A A') (s : K) : Cov i (s • A) (s • A') := by
  unfold Cov at *
  rw [a, mul_smul_comm, smul_mul_assoc]

theorem sq (a : Cov i A A') {c c' : K4} (e : c' = i.m *ᵥ c) :
    Strip.sq A' c' = Strip.sq A c := by
  have b := a.inv
  unfold Cov at b
  rw [Strip.sq, Strip.sq, e, b, mulVec_mulVec, mul_assoc _ i.mᵀ _, i.orth, mul_one,
    ← vecMul_transpose, dotProduct_mulVec, vecMul_vecMul, ← mul_assoc,
    i.orth, one_mul, dotProduct_mulVec]

end Cov

variable {g F : Bed} {shifts : K → K → Prop}

theorem symm_pulse {v} (a : (g v x).IsSymm) (b : (F v x).IsSymm) :
    (w.pulse g F v x).IsSymm := by
  have c : (EE.raise (g v x) (F v x)).IsSymm := by
    rw [EE.raise, Matrix.IsSymm, transpose_mul, transpose_mul, a.eq, b.eq, mul_assoc]
  exact ((c.sub (a.smul _)).smul _).smul _

variable [ArcTheory]

include h in
theorem Good.deck_pulse (a : Deck shifts w.zone g) (b : Deck shifts w.zone F) :
    Deck shifts w.zone (w.pulse g F) := by
  rw [by_move]
  intro i s m v x hx
  have t : Cov i _ _ := by_move.mp a m v x hx
  have r := (t.mul (by_move.mp b m v x hx)).mul t
  unfold pulse EE.rev EE.raise
  rw [t.sq (h.move_c m hx), t.det, t.inv.pair r]
  exact ((r.sub (t.smul _)).smul _).smul _

omit [ArcTheory] in
theorem price_pair {a b} {A B : KMat 4 4} (a' : Price a A) (b' : Price b B) :
    Price (a + b) (EE.pair A B) := .sum fun i _ => .sum fun j _ => (a' i j).mul (b' i j)

omit [ArcTheory] in
theorem rt_exact {x : K} {p} (e : ExactPrice p x) : ExactPrice (p / 2) (Cal.rt x) :=
  e.abs.sqrt (abs_nonneg _)

namespace Sound
include h
variable [StaffTheory] (s : w.Sound g)
include s

theorem sq_low (hx : x ∈ w.zone) (v) : Low w.fee (Strip.sq (g v x) (w.conormal x)) :=
  let ⟨_, a, k⟩ := s.normal h
  (k x hx v).low.mono a

omit [StaffTheory] in
theorem rt_low (hx : x ∈ w.zone) (v) : Low w.fee (Cal.rt (g v x).det) :=
  let ⟨_, e⟩ := exists_exact (s.det_low h hx v).ne_zero
  (rt_exact e).low.mono (by rarith [e.price.le (s.det_low h hx v), h.fee_pos])

theorem price_pulse (hx : x ∈ w.zone) {v p} (f : Price p (F v x)) :
    Price (p - 10 * w.fee) (w.pulse g F v x) := by
  have a := s.price h hx v
  have b := (a.mul f).mul a
  have c := (EE.MatchPrice.price_half.mul (price_pair (s.inv h hx v) b)).smul a
  exact ((s.sq_low h hx v).inv.smul ((s.rt_low h hx v).inv.neg.smul
    ((b.mono (by rarith [h.fee_pos])).sub c))).mono (by rarith [h.fee_pos])

theorem wx_pulse [ElemTheory] (f : w.HasWx F) : w.HasWx (w.pulse g F) := by
  rw [h.wx]
  intro p hp v z hz xz
  have a := h.wx.mp s.wx p hp v hz xz
  have b := h.wx.mp f p hp v hz xz
  have c := h.patch_c hp hz.snd (fun _ k => (xz k).2)
  obtain ⟨d, ed⟩ := s.patch_det h hp
  have m := fun t k => ed _ (xz (x := t) k).2 (z t).1
  have i := arc_inv a m
  have r := arc_rt a.detZ m
  have u := r.inv (fun _ k => (rt_exact (m _ k)).price) (rt_exact (m 0 zero_mem_delta)).low
  obtain ⟨e, _, n⟩ := s.normal h
  have l := fun t k => n _ (h.patch_sub hp (xz (x := t) k).2) (z t).1
  have q := (c.dotZ (i.mulVecZ c)).inv (fun _ k => (l _ k).price) (l 0 zero_mem_delta).low
  have t := (a.matMulZ b).matMulZ a
  exact q.smul (u.neg.smul (t.sub (((Arc.const EE.half).mul
    (.sum fun j _ => .sum fun k _ => (i j k).mul (t j k))).smul a)))

end Sound

section
variable {X R : Type} [Reps X R] {U : Set X} {m : X → KMat 4 4}
omit [ArcTheory]

theorem lifts_rt (k : LiftsOn m U) : LiftsOn (fun x => Cal.rt (m x).det) U := by
  obtain ⟨r, p⟩ := k
  have j : LiftsOn (fun x => (m x).det) U :=
    ⟨fun x => (r x).det, fun _ hx _ z => (p hx z).det⟩
  exact j.abs.sqrt

theorem lifts_inv (k : LiftsOn m U) (d : ∀ x ∈ U, (m x).det ≠ 0) :
    LiftsOn (fun x => (m x)⁻¹) U :=
  let ⟨r, p⟩ := k
  ⟨fun x => (r x)⁻¹, fun _ hx _ z => (p hx z).inv_mat (d _ hx)⟩
end

variable [StaffTheory] [ElemTheory] [TransferTheory] [FilterTheory]

include h in
theorem Sound.fine_pulse (s : w.Sound g) (a : Deck shifts w.zone g)
    (k : w.Fine shifts F) : w.Fine shifts (w.pulse g F) where
  symm v x hx := symm_pulse (s.symm v x hx) (k.symm v x hx)
  deck := h.deck_pulse a k.deck
  wx := s.wx_pulse h k.wx
  lifts := by
    have c : LiftsOn (fun z : K × K4 => w.conormal z.2) (Set.univ ×ˢ w.zone) :=
      h.lifts_c.comp LiftsOn.id.snd fun _ t => t.2
    have i := lifts_inv s.lifts fun _ t => (s.det h t.2 _).ne
    have q : LiftsOn (fun z => Strip.sq (g z.1 z.2) (w.conormal z.2)) (Set.univ ×ˢ w.zone) :=
      .sum (s := Finset.univ) fun j _ => (c.apply j).mul ((i.mulVec c).apply j)
    have r := (lifts_rt s.lifts).inv fun _ t => (s.rt_low h t.2 _).ne_zero
    have u := (s.lifts.matMul k.lifts).matMul s.lifts
    exact (q.inv fun _ t => (s.sq_low h t.2 _).ne_zero).smul (r.neg.smul
      (u.sub (((LiftsOn.const EE.half).mul
        (.sum fun j _ => .sum fun l _ => (i.entry j l).mul (u.entry j l))).smul s.lifts)))

end

/-!
## One-step bare-density response to a tangential target
-/

section

variable [Zoom] {w : Window} (h : w.Good)

open Room.Radial Geo

/-- A worldwide admissible edit, with stops at l and b. -/
structure Pencil (w : Window) (shifts : K → K → Prop) (p : ℝ) (b : K) (k : Bed) : Prop where
  wx : w.HasWx k
  symm : ∀ v x, (k v x).IsSymm
  deck : Deck shifts Set.univ k
  width : UniformZ w.width (Function.uncurry k)
  price : ∀ v x, Price p (k v x)
  low : ∀ v x, Fuzzy (w.b.level x) w.l → k v x = 0
  stop : ∀ v x, Fuzzy b (w.b.level x) → k v x = 0

def Pays (w : Window) (a : K) (p : ℝ) (F : Bed) :=
  ∀ v x, x ∈ w.rear a → Price p (F v x)

def Stops (w : Window) (b : K) (F : Bed) :=
  ∀ v x, x ∈ w.rear b → F v x = 0

variable {a a' b : K} {p : ℝ} {F k : Bed} {shifts : K → K → Prop}

theorem Pencil.reg (j : w.Pencil shifts p b k) : w.Reg k where
  wx := j.wx
  symm v x _ := j.symm v x
  lifts := j.width.lifts.mono (Set.subset_univ _)

theorem rear_mono (e : Fuzzy a a') : w.rear a' ⊆ w.rear a :=
  fun _ t => ⟨t.1, e.trans t.2⟩

namespace Good
include h

theorem stops_primitive (j : w.Stops b F) : w.Stops b (w.primitive F) :=
  fun _ _ hx => h.zero_primitive _ hx.1 fun _ hy e => j _ _ ⟨hy, hx.2.trans e⟩

variable [ArcTheory] [ElemTheory]

theorem trim (wa : Gap w.l a) (aa : Gap a a') (bw : Gap b w.u)
    (r : w.Fine shifts F) (s : w.Stops b F) (e : w.Pays a p F) :
    ∃ k, w.Pencil shifts p b k ∧ ∀ v x, x ∈ w.rear a' → k v x = F v x := by
  obtain ⟨m, j, l, u⟩ := Weight.up (wa.pos h.pos) aa
  let f := w.weighted m F
  have t := h.fine_weighted j r
  have i v x (d : Fuzzy (w.b.level x) a) : f v x = 0 := by unfold f weighted; rw [l _ d, zero_smul]
  have z : w.Stops b f := fun _ _ hx => by unfold f weighted; rw [s _ _ hx, smul_zero]
  refine ⟨w.extend f, {
    wx := h.extend_wx t.wx
    symm v x := by
      by_cases hx : x ∈ w.zone
      · rw [extend_on hx]; exact t.symm _ _ hx
      · rw [extend_off hx]; rfl
    deck := h.extend_deck t.deck
    width := h.extend_uniform t.toReg wa.lt bw.lt fun v x hx d =>
      d.elim (i v x) (fun k => z v x ⟨hx, k⟩)
    price := ?_
    low := ?_
    stop := ?_
  }, fun v x hx => ?_⟩
  · intro v x
    by_cases hx : x ∈ w.zone
    · rw [extend_on hx]
      by_cases d : Fuzzy (w.b.level x) a
      · rw [i v x d]; exact .zero
      · exact ((j.price _).smul (e v x ⟨hx, Gap.fuzzy d⟩)).mono (zero_add p).symm.le
    · rw [extend_off hx]; exact .zero
  · intro v x d
    by_cases hx : x ∈ w.zone
    · rw [extend_on hx, i _ _ (d.trans wa.fuzzy)]
    · rw [extend_off hx]
  · intro v x d
    by_cases hx : x ∈ w.zone
    · rw [extend_on hx, z v x ⟨hx, d⟩]
    · rw [extend_off hx]
  · rw [extend_on hx.1]
    unfold f weighted
    rw [u _ hx.2, one_smul]

end Good

include h in
theorem Good.nhds_rear {x} (hx : x ∈ w.rear a) : w.rear a ∈ nhdsZ x :=
  mem_nhdsZ.mpr ⟨w.width, fun _ hy => ⟨h.wide hx.1 hy, hx.2.trans (h.wide_fuzzy hx.1 hy).1⟩⟩

namespace Stops
include h

theorem dm_nil (s : w.Stops b k) (v) {x} (hx : x ∈ w.rear b) : dm (k v) x = 0 := by
  ext i j l
  change difZ (fun y => k v y j l) x (Pi.single i 1) = 0
  refine (difZ_congr ?_ _).trans (difZ_const 0 _ _)
  filter_upwards [h.nhds_rear hx] with y hy
  rw [s v y hy]
  rfl

theorem ddm_nil (s : w.Stops b k) (v) {x} (hx : x ∈ w.rear b) : ddm (k v) x = 0 := by
  ext i j l m
  change difZ (fun y => dm (k v) y j l m) x (Pi.single i 1) = 0
  refine (difZ_congr ?_ _).trans (difZ_const 0 _ _)
  filter_upwards [h.nhds_rear hx] with y hy
  rw [dm_nil h s _ hy]
  rfl

end Stops

namespace Good
include h

variable [ArcTheory]
variable [Locate] [IntegrationTheory] [GenericAPI.BoundTheory]

theorem pays_primitive (r : w.Reg F) (e : w.Pays a p F) :
    w.Pays a (w.du + p) (w.primitive F) :=
  fun _ _ hx => h.pay_primitive r _ hx.1 p fun _ hy d => e _ _ ⟨hy, hx.2.trans d⟩

omit [GenericAPI.BoundTheory] in
theorem primitive_nn (r : w.Reg F)
    (e : ∀ v x, x ∈ w.rear a → k v x = w.primitive (w.primitive F) v x)
    (v u B) {x} (hx : x ∈ w.rear a) :
    (w.strip u B).N ((w.strip u B).N (k v)) x = F v x := by
  change difZ (fun y => difZ (k v) y (w.n y)) x (w.n x) = _
  refine (difZ_congr ?_ _).trans (h.dif_primitive r _ hx.1)
  filter_upwards [h.nhds_rear hx] with y hy
  refine (difZ_congr ?_ _).trans (h.dif_primitive (h.reg_primitive r) _ hy.1)
  filter_upwards [h.nhds_rear hy] with z hz using e _ _ hz

variable [ElemTheory] [StaffTheory] [TransferTheory] [FilterTheory] [Theory]

theorem respond (wa : Gap w.l a) (aa : Gap a a') (ab : Gap a' b) (bw : Gap b w.u)
    {g : Bed} {Λ : K} (l : Price (-w.fee) Λ) (cash : 1000 * w.fee ≤ p)
    (s : w.Sound g) (d : Deck shifts w.zone g)
    (r : w.Fine shifts F) (top : w.Stops b F) (pay : w.Pays a p F)
    (flux : ∀ v x, x ∈ w.zone → F v x *ᵥ w.conormal x = 0) :
    ∃ k, w.Pencil shifts (p + w.fee) b k ∧
      w.Pays a' (p + w.fee) (bare Λ (g + k) - bare Λ g - F) := by
  have i := s.fine_pulse h d r
  have j := h.fine_primitive i
  have z : w.Stops b (w.pulse g F) := fun _ _ hx => pulse_zero (top _ _ hx)
  have y := h.pays_primitive j.toReg (h.pays_primitive i.toReg
    (show w.Pays a (p - 10 * w.fee) (w.pulse g F) from
      fun _ _ hx => s.price_pulse h hx.1 (pay _ _ hx)))
  have u : 1000000 * w.fee ≤ w.du := by
    simpa only [(h.exact h.u_mem).uniq h.price_u] using h.lower (h.mem h.u_mem)
  obtain ⟨k, pk, e⟩ := h.trim (p := p + w.fee) wa aa bw (h.fine_primitive j)
    (h.stops_primitive (h.stops_primitive z))
    (fun _ _ hx => (y _ _ hx).mono (by rarith [u, h.fee_pos]))
  have R := h.rear_sector (wa.trans aa).lt.le (ab.trans bw).lt.le
  let Q := w.strip w.u (w.rear a')
  refine ⟨k, pk, ?_⟩
  intro v
  have t : Q.Target p (F v) 0 := {
    symm := fun _ hx => r.symm _ _ hx.1
    pay := fun _ hx => pay _ _ (rear_mono aa.fuzzy hx)
    pay_b := fun _ _ => .zero
    flux := fun x hx => by
      change Price _ (F v x *ᵥ w.conormal x)
      rw [flux v x hx.1]
      exact .zero
  }
  have stop : w.Stops b k := fun _ _ hx => pk.stop _ _ hx.2
  have sub : Q.inlet ⊆ w.rear b := fun _ hx => ⟨hx.1.1, by rw [hx.2]; exact bw.fuzzy⟩
  have m : Q.Primitive p (Q.impulse (g v) (F v) 0) (k v) := {
    symm := fun _ _ => pk.symm _ _
    reg := h.strip_reg R pk.reg (fun _ _ => pk.price _ _)
    residual := fun x hx => by
      unfold Q
      rw [Pi.sub_apply, h.primitive_nn i.toReg e _ _ _ hx, ← pulse_eq, sub_self]
      exact .zero
    inlet := fun _ hx => by rw [stop _ _ (sub hx)]; exact .zero
    inlet_d := fun _ hx => by rw [stop.dm_nil h _ (sub hx)]; exact .zero
    inlet_mixed := fun _ _ _ hx => by
      beta_reduce
      rw [stop.ddm_nil h _ (sub hx)]
      simp only [Pi.zero_apply, smul_zero, Finset.sum_const_zero]
      exact .zero
  }
  exact (succeeds (h.short R) l cash (s.sector h R v) t m).accuracy

end Good

end

/-!
## Iteration for the projected equation
-/

section

variable [Zoom] {w : Window} (h : w.Good)

open Geo

variable {g e k : Bed} {a b b' : K} {p p' : ℝ} {shifts : K → K → Prop}
variable {s : Sweep w} {Λ : K} {R : Bed → Bed}

theorem HasWx.plus (r : w.HasWx g) (m : w.HasWx e) : w.HasWx (g + e) :=
  fun _ _ c d _ j => (r _ _ c d _ j).add (m _ _ c d _ j)

theorem deck_add {U} (r : Deck shifts U g) (m : Deck shifts Set.univ e) :
    Deck shifts U (g + e) := by
  refine by_move.mpr fun n t x hx => ?_
  simp only [Pi.add_apply, by_move.mp r n t x hx, by_move.mp m n t x (Set.mem_univ _),
    mul_add, add_mul]

namespace Pencil

theorem weaken (m : w.Pencil shifts p b e) (l : p' ≤ p) (u : Fuzzy b b') :
    w.Pencil shifts p' b' e :=
  ⟨m.wx, m.symm, m.deck, m.width, fun v x => (m.price v x).mono l, m.low,
    fun _ _ d => m.stop _ _ (u.trans d)⟩

theorem plus (m : w.Pencil shifts p b e) (n : w.Pencil shifts p b k) :
    w.Pencil shifts p b (e + k) :=
  ⟨m.wx.plus n.wx, fun v x => (m.symm v x).add (n.symm _ _), deck_add m.deck n.deck,
    ⟨m.width.lifts.add n.width.lifts, fun z => (m.width.hol z).add (n.width.hol z)⟩,
    fun v x => (m.price v x).add (n.price _ _),
    fun v x d => by simp [m.low v x d, n.low v x d],
    fun v x d => by simp [m.stop v x d, n.stop v x d]⟩

theorem nil : w.Pencil shifts p b 0 :=
  ⟨fun _ _ _ _ _ _ => Hol.const _, fun _ _ => rfl, by_move.mpr (by simp),
    ⟨LiftsOn.const _, fun _ => Hol.const _⟩, fun _ _ => .zero, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem fix (m : w.Pencil s.shifts s.p b e) (stop : Gap b s.t') : s.Fix e :=
  ⟨m.wx, m.symm, m.deck, m.width, m.price, fun _ _ nz =>
    ⟨fun z => nz (m.low _ _ z), fun z => nz (m.stop _ _ (stop.fuzzy.trans z))⟩⟩

theorem sound (m : w.Pencil shifts p b e) (l : 4 * w.width ≤ p) (r : w.Sound g) :
    w.Sound (g + e) where
  wx := r.wx.plus m.wx
  symm v x hx := (r.symm v x hx).add (m.symm _ _)
  lifts := r.lifts.add m.reg.lifts
  close v x hx := by
    rw [Pi.add_apply, Pi.add_apply, add_sub_right_comm]
    exact (r.close _ _ hx).add ((m.price _ _).mono l)

end Pencil

/-- Intermediate stage, price p; inward start a and support stop b are
kept strictly in the margin so they can both move out. -/
def Stage (s : Sweep w) (R : Bed → Bed) (p : ℝ) : Prop :=
  ∃ a b, Gap w.l a ∧ Gap a s.l' ∧ Gap s.t b ∧ Gap b s.t' ∧
    ∃ e, w.Pencil s.shifts s.p b e ∧ w.Pays a p (w.project (R e))

omit [Zoom] in
theorem difference {X : Type} [AddCommGroup X] (u v r t f : X) :
    u - v - f = ((u - r) - (v - t)) + (r - t - f) := by abel

variable (r : s.Spec Λ g R)
include r

theorem holds {F : Bed} (m : s.Fix e) (n : s.Fix (e + k))
    (u : s.p ≤ p) (v : p ≤ s.q)
    (cost : ∀ v x, Price p (k v x))
    (resp : w.Pays a p (bare Λ (g + e + k) - bare Λ (g + e) - F)) :
    w.Pays a p (R (e + k) - R e - F) := by
  intro t x hx
  change Price _ (R (e + k) t x - R e t x - _)
  rw [difference _ _ (bare Λ (g + (e + k)) t x) (bare Λ (g + e) t x)]
  refine ((r.lip _ _ n m _ u ?_ _ _ hx.1).mono (le_min v le_rfl)).add ?_
  · intro j y
    simpa using cost j y
  · rw [← add_assoc]
    exact resp t x hx

theorem gaps : Gap w.l s.l' ∧ Gap s.l' s.t ∧ Gap s.t s.t' ∧ Gap s.t' w.u :=
  r.order

namespace Good
include h
variable [ArcTheory] [StaffTheory]

theorem start : Stage s R s.p := by
  obtain ⟨a, i, j⟩ := (gaps r).1.between h.pos
  obtain ⟨b, m, n⟩ := (gaps r).2.2.1.between (((i.trans j).trans (gaps r).2.1).pos h.pos)
  exact ⟨a, b, i, j, m, n, 0, .nil, fun _ _ k =>
    (h.project_fee k.1 (r.start _ _ k.1)).mono (by rarith [h.fee_pos])⟩

variable [Locate] [ElemTheory] [TransferTheory] [FilterTheory]

/-- Taper the tangential defect to a compactly stopped target. -/
theorem aim (pq : p + w.fee ≤ s.q)
    (m : w.Pencil s.shifts s.p b e) (i : Gap s.t b) (j : Gap b s.t')
    (paid : w.Pays a p (w.project (R e))) (gap : Gap b b') :
    ∃ F, w.Fine s.shifts F ∧ w.Stops b' F ∧ w.Pays a p F ∧
      (∀ v x, x ∈ w.zone → F v x *ᵥ w.conormal x = 0) ∧
      w.Pays a (p + w.fee / 2) (w.project (R e + F)) := by
  obtain ⟨f, t, l, u⟩ := Weight.down ((((gaps r).1.trans (gaps r).2.1).trans i).pos h.pos) gap
  have rf := r.regular _ (m.fix j)
  let F := w.weighted (-f) (w.project (R e))
  have fine : w.Fine s.shifts F :=
    h.fine_weighted t.neg (h.fine_project ⟨rf, r.deck_out _ (m.fix j)⟩)
  have flux v x (hx : x ∈ w.zone) : F v x *ᵥ w.conormal x = 0 := by
    unfold F weighted project
    rw [Matrix.smul_mulVec, h.proj_flux hx, smul_zero]
  refine ⟨F, fine, ?_, ?_, flux, ?_⟩
  · intro v x hx
    unfold F weighted
    rw [Pi.neg_apply, u _ hx.2, neg_zero, zero_smul]
  · exact fun _ _ hx => ((t.neg.price _).smul (paid _ _ hx)).mono (zero_add p).symm.le
  · intro v x hx
    rw [project, Pi.add_apply, Pi.add_apply, proj_add,
      fix_proj (fine.symm v x hx.1) (flux v x hx.1)]
    unfold F weighted project
    by_cases d : Fuzzy (w.b.level x) b
    · rw [Pi.neg_apply, l _ d, neg_one_smul, add_neg_cancel]
      exact .zero
    have k := h.project_fee hx.1 (r.untouched e (m.fix j) b i j m.stop v x hx.1 d)
    exact (k.mono (by rarith [pq, h.fee_pos])).add
      (((t.neg.price _).smul k).mono (by rarith [pq, h.fee_pos]))

variable [Room.Radial.Theory] [IntegrationTheory] [GenericAPI.BoundTheory]

theorem step (sp : s.p ≤ p) (l : p < s.q - w.fee) (k : Stage s R p) :
    Stage s R (p + w.fee / 2) := by
  obtain ⟨a, b, i, j, m, n, e, t, paid⟩ := k
  have pq := (lt_sub_iff_add_lt.mp l).le
  have ab := (j.trans (gaps r).2.1).trans m
  obtain ⟨a', aa, j'⟩ := j.between (i.pos h.pos)
  obtain ⟨b', bb, n'⟩ := n.between ((i.trans ab).pos h.pos)
  obtain ⟨F, f, top, pay, flux, defect⟩ := h.aim r pq t m n paid bb
  obtain ⟨k, u, resp⟩ := h.respond i aa (((j'.trans (gaps r).2.1).trans m).trans bb)
    (n'.trans (gaps r).2.2.2) r.lam (by rarith [h.fee_pos, h.cash, r.room, sp])
    (t.sound r.room r.sound) (deck_add r.deck t.deck) f top pay flux
  have fee : s.p ≤ p + w.fee := by rarith [h.fee_pos, sp]
  have y := (t.weaken le_rfl bb.fuzzy).plus (u.weaken fee (.refl _))
  have z := holds r (t.fix n) (y.fix n') fee pq u.price resp
  refine ⟨a', b', i.trans aa, j', m.trans bb, n', e + k, y, fun v x hx => ?_⟩
  rw [project, ← sub_add_cancel (R (e + k) v x) ((R e + F) v x), proj_add,
    Pi.add_apply, Pi.add_apply, ← sub_sub]
  exact ((h.project_fee hx.1 (z v x hx)).mono (by rarith [h.fee_pos])).add
    (defect _ _ (rear_mono aa.fuzzy hx))

theorem smear :
    ∃ e, s.Fix e ∧ ∀ v x, x ∈ w.zone → Fuzzy s.l' (w.b.level x) →
      Price (s.q - w.fee) (w.proj x (R e v x)) := by
  obtain ⟨_, u, _, _, _, j, _, n, e, t, pay⟩ := iterate (h.start r) (half_pos h.fee_pos)
    (fun _ => h.step r)
  exact ⟨e, t.fix n, fun _ _ hx d => (pay _ _ ⟨hx, j.fuzzy.trans d⟩).mono u⟩

end Good

end

/-!
## Bare Einstein density on the corridor
-/

section

variable [Zoom] {w : Window} (h : w.Good)

open Rotate
variable {g : Bed} (s : w.Sound g)

section
variable {X R : Type} [Reps X R] {U : Set X}

def liftRel (U : Set X) : EE.Rel K (X → K) where
  r _ _ f := LiftsOn f U
  mono h _ := h
  add := LiftsOn.add
  mul := LiftsOn.mul
  neg := LiftsOn.neg
  zero := LiftsOn.const _
  one := LiftsOn.const _
  half := LiftsOn.const EE.half

theorem lifts_density {Λ μ : X → K} {g u : X → KMat 4 4}
    {d : X → Fin 4 → KMat 4 4} {dd : X → Fin 4 → Fin 4 → KMat 4 4}
    (l : LiftsOn Λ U) (m : LiftsOn μ U) (k : LiftsOn g U) (i : LiftsOn u U)
    (a : LiftsOn d U) (b : LiftsOn dd U) :
    LiftsOn (fun x => EE.density (Λ x) (μ x) (g x) (u x) (d x) (dd x)) U :=
  .matrix ((liftRel U).density_pi (p := 0) (Λ := 0) (μ := 0) (g := 0) (u := 0) (dg := 0) (ddg := 0)
    (Λ' := Λ) (μ' := μ) (g' := g) (u' := u) (dg' := d) (ddg' := dd)
    l m k.entry i.entry (fun j => (a.apply j).entry) (fun j n => ((b.apply j).apply n).entry))

end

variable [ArcTheory]

section
variable [TransferTheory] [FilterTheory]

include h

-- Separate specialization of a parameter-family map from instantiation with
-- difZ to keep definitional equality (beta reduction vs instances) cheap.

omit [ArcTheory] [TransferTheory] [FilterTheory] in
theorem lifts_family (D : (K4 → K) → K4 → K4 → K)
    (step : ∀ {f : K × K4 → K4 → K} {a v} {U : Set (K × K4)},
      LiftsOn (fun z : (K × K4) × K4 => f z.1 z.2) {z | z.1 ∈ U ∧ z.2 ∈ disc w.width (a z.1)} →
      (∀ i ∈ U, Hol (f i) (disc w.width (a i))) → LiftsOn a U → LiftsOn v U →
        LiftsOn (fun i => D (f i) (a i) (v i)) U)
    {f : K → K4 → K}
    (l : LiftsOn (Function.uncurry f) (Set.univ ×ˢ w.zone))
    (k : ∀ v x, x ∈ w.zone → Hol (f v) (disc w.width x)) (r : K4) :
    LiftsOn (fun z => D (f z.1) z.2 r) (Set.univ ×ˢ w.zone) :=
  step (f := fun z => f z.1)
    (l.comp (.pair LiftsOn.id.fst.fst LiftsOn.id.snd)
      (fun _ hz => ⟨trivial, h.wide hz.1.2 hz.2⟩))
    (fun _ hz => k _ _ hz.2) LiftsOn.id.snd (.const r)

omit [ArcTheory] in
theorem lifts_dif {f : K → K4 → K}
    (l : LiftsOn (Function.uncurry f) (Set.univ ×ˢ w.zone))
    (k : ∀ v x, x ∈ w.zone → Hol (f v) (disc w.width x)) (r : K4) :
    LiftsOn (fun z => difZ (f z.1) z.2 r) (Set.univ ×ˢ w.zone) :=
  lifts_family h difZ LiftsOn.difZ_family l k r

omit [ArcTheory] in
theorem lifts_dm
    (l : LiftsOn (Function.uncurry g) (Set.univ ×ˢ w.zone))
    (k : ∀ v x, x ∈ w.zone → Hol (g v) (disc w.width x)) (j) :
    LiftsOn (fun z => dm (g z.1) z.2 j) (Set.univ ×ˢ w.zone) :=
  .matrix fun r t => lifts_dif h (f := fun v x => g v x r t) (l.entry r t)
    (fun _ _ hx => (k _ _ hx).entryZ r t) (Pi.single j 1)

include s

theorem Sound.lifts_bare (Λ : K) : LiftsOn (Function.uncurry (bare Λ g)) (Set.univ ×ˢ w.zone) := by
  have l v x (hx : x ∈ w.zone) := h.hol_disc s.wx hx v
  have a := lifts_dm h s.lifts l
  have b i j := lifts_dm h (g := fun v x => dm (g v) x j) (a j)
    (fun v x hx => (hol_dm (l v x hx) (.disc ..)).apply j) i
  exact lifts_density (LiftsOn.const Λ) (lifts_rt s.lifts) s.lifts
    (lifts_inv s.lifts fun _ t => (s.det h t.2 _).ne) (.pi a) (.pi fun i => .pi (b i))

end

namespace Sound
include h s

theorem wx_bare [ElemTheory] (Λ : K) : w.HasWx (bare Λ g) := by
  refine h.wx.mpr ?_
  intro p hp v z hz m
  have a : ArcFamily (fun t => g (z t).1) (w.patch p) :=
    ⟨fun _ _ => h.hol_patch s.wx hp _, fun x hx =>
      (h.wx.mp s.wx p hp v) (hz.fst.pair (Arc.const x)) fun _ t => ⟨(m t).1, hx⟩⟩
  obtain ⟨_, e⟩ := s.patch_det h hp
  exact (a.jet ⟨_, fun _ => h.patch_wide hp⟩ hz.snd (fun _ t => (m t).2)).density
    (fun _ t => e _ (m t).2 _) (.const Λ)

variable {x : K4}

theorem metric (hx : x ∈ w.zone) (v) : IsMetricAt (g v) x :=
  ⟨s.nice h hx v, mem_nhdsZ.mpr ⟨w.width, fun _ hy => s.symm _ _ (h.wide hx hy)⟩, (s.det h hx v).ne⟩

variable [Cal.ZoomTheory] [EE.Theory]

theorem vac_div (hx : x ∈ w.zone) (Λ v) : divDen (g v) (bare Λ g v) x = 0 :=
  (s.metric h hx v).divDen_density Λ (s.metric h hx v).isVolumeAt

omit [EE.Theory] in
theorem reg_bare [ElemTheory] [TransferTheory] [FilterTheory] (Λ : K) :
    w.Reg (bare Λ g) :=
  ⟨s.wx_bare h Λ, fun _ _ hx => (s.metric h hx _).isSymmAt.density_isSymm Λ _, s.lifts_bare h Λ⟩

end Sound

section

variable (i : Iso)

omit [ArcTheory]

theorem Jac_pos (x) : Cal.Jac i.pos x = i.m := by
  ext j l
  have k := ((pos_dif i x (Pi.single l 1)).apply j).difZ
  rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul] at k
  exact k

theorem jac_pos (x) : EE.Spot.jac K i.pos x = i.m := by
  rw [EE.Spot.jac, Jac_pos]; rfl

theorem chart_pos (x) : IsChartAt i.pos x := by
  refine ⟨fun j => (((HolAt.const i.m).mulVecZ HolAt.id).add (HolAt.const i.a)).apply j, ?_⟩
  have k := congrArg Matrix.det i.orth
  rw [Matrix.det_mul, Matrix.det_one] at k
  rw [Jac_pos]
  exact right_ne_zero_of_mul_eq_one k

theorem undo {A B : KMat 4 4} (e : Cov i A B) : A = EE.pull i.m B := by
  unfold Cov at e
  rw [EE.pull, e, ← mul_assoc, ← mul_assoc, i.orth, one_mul, mul_assoc, i.orth, mul_one]

end

variable [Cal.ZoomTheory]

include h s in
theorem Sound.deck_bare [EE.Theory] {shifts} (d : Deck shifts w.zone g) (Λ : K) :
    Deck shifts w.zone (bare Λ g) := by
  rw [by_move]
  intro i t m v x hx
  let f := g (v + t)
  have cov y (hy : y ∈ w.zone) : Cov i (g v y) (f (i.pos y)) := by_move.mp d m v y hy
  have near y (hy : y ∈ w.zone) : g v y = EE.Spot.pull i.pos f y := by
    rw [EE.Spot.pull, jac_pos]
    exact undo i (cov y hy)
  have a : density Λ (vol (g v)) (g v) x = density Λ (vol (g v)) (EE.Spot.pull i.pos f) x := by
    have e : Filter.EventuallyEq (Cal.hood x) (g v) (EE.Spot.pull i.pos f) :=
      mem_nhdsZ.mpr ⟨w.width, fun _ k => near _ (h.wide hx k)⟩
    rw [density, density, near _ hx, dm_congr (s.nice h hx v) e, ddm_congr (s.nice h hx v) e]
  have b : vol (g v) x = 1 * vol f (i.pos x) := by
    rw [one_mul, vol, vol, (cov _ hx).det]
  have e := (chart_pos i x).density_push (s.metric h ((h.move_zone m).mpr hx) (v + t)) Λ (vol f) 1 b
  rw [jac_pos, one_smul, ← a] at e
  exact e.symm

namespace Sound
variable {x : K4}
local notation "φ" => algebraMap K KC

omit [ArcTheory] [Cal.ZoomTheory] in
theorem minus (A : KMat 4 4) : -(A.map φ).det = KC.ofK (-A.det) := by
  rw [KC.ofK, map_neg, RingHom.map_det]
  rfl

include h s

public theorem E (hx : x ∈ w.zone) (Λ v) :
    Raw.E (φ Λ) (fun y => (g v y).map φ) x = (bare Λ g v x).map φ := by
  rw [bare, ← (scalarMap_algebraMap K KC).density_map _ _ (s.nice h hx v)]
  have d := s.det h hx v
  have r : Raw.vol (fun y => (g v y).map φ) x = φ (vol (g v) x) := by
    rw [Raw.vol, minus, KC.sqrt_ofK (neg_pos.mpr d)]
    change _ = φ (K.sqrt |(g v x).det|)
    rw [abs_of_neg d]
    rfl
  simp only [Raw.E, density, r]

omit [Cal.ZoomTheory] in
theorem patch (hx : x ∈ w.zone) (v) : Raw.Patch w.width (fun y => (g v y).map φ) x where
  nonneg := by rarith [h.cash, h.fee_pos]
  hol := fun _ a b i j => ((h.hol_disc s.wx hx v) a b i j).ofK
  price := fun _ t i j => ((s.price h (h.wide hx t) _ i j).mono (by rarith [h.cash, h.fee_pos])).ofK
  symm := fun _ t => (s.symm _ _ (h.wide hx t)).map _
  pos := by rw [minus, KC.ofK_re]; exact neg_pos.mpr (s.det h hx v)
  low := by rw [minus, KC.ofK_re]; exact (s.det_low h hx v).neg.mono (by rarith [h.cash, h.fee_pos])

theorem lip_bare [RawTheory] {g'} {Λ v} {p} (s' : w.Sound g') (l : Price (-w.fee) Λ)
    (hx : x ∈ w.zone)
    (d : ∀ y ∈ disc w.width x, Price p (g v y - g' v y)) :
    Price (p - 10000 * w.width) (bare Λ g v x - bare Λ g' v x) ∧
      Price (p - 10000 * w.width) (christ (g v) x - christ (g' v) x) := by
  have m := s.patch h hx v
  have m' := s'.patch h hx v
  have e : Raw.PriceOn (disc w.width x) p
      ((fun y => (g v y).map φ) - (fun y => (g' v y).map φ)) := by
    intro y t i j
    rw [Pi.sub_apply, Matrix.sub_apply, Matrix.map_apply, Matrix.map_apply, ← map_sub]
    exact (d y t i j).ofK
  constructor
  · have b := Raw.E_sub (Λ := φ Λ) m m' ((l.mono (by rarith [h.cash, h.fee_pos])).ofK) e
    rw [s.E h hx, s'.E h hx] at b
    intro i j
    apply price_ofK_iff.mp
    rw [Matrix.sub_apply, KC.ofK, map_sub]
    exact b i j
  · intro i j k
    apply price_ofK_iff.mp
    rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, KC.ofK, map_sub,
      ← (scalarMap_algebraMap K KC).christ_map (s.nice h hx v),
      ← (scalarMap_algebraMap K KC).christ_map (s'.nice h hx v)]
    exact Raw.gamma_sub m m' e i j k

end Sound

end

/-!
## Proof of SmearTheory
-/

section

open Geo

public theorem smearTheory [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericAPI.BoundTheory]
    [TransferTheory] [FilterTheory] [Cal.ZoomTheory] [EE.Theory] [RawTheory] [Locate]
    [StaffTheory] [Room.Radial.Theory] : SmearTheory where
  smear h s := h.smear s
  collect h := Good.collect h
  wide h := Good.wide h
  hol h := Good.hol h
  sound_cart h := h.cart
  det h s := Sound.det h s
  reg_bare h s := Sound.reg_bare h s
  deck_bare h s := Sound.deck_bare h s
  lip_bare h s := Sound.lip_bare h s
  vac_div h s := Sound.vac_div h s
  charge h hx a := (h.project_fee hx a).mono (by rarith [h.fee_pos])
  prices h hx := ⟨_,h.mem hx,h.exact hx⟩
  box_inside h := Good.box_inside h
  box_outside h := Good.box_outside h

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.Campaign.Smear.Window.smearTheory

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Smear.Window
