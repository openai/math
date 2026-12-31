module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.LAEllipse

/-!
# Fast norm (cf. hstable, AdS reference)

On the gap space the energy `-g` is positive definite but is not the
right metric at high levels, where we need exact agreement with the
standard one. Work with a modified force operator `A` commuting with
the signature matrix `J` at high levels. Extend `-A` (restricted to the
gap space) to a positive definite energy B on the whole space. In
axes simultaneously diagonalizing B and J, take the absolute value
of J. This is a conserved positive form comparable to B; equation
and ellipticity put the wrong-sign components of the axes strictly
below the tail. This yields a metric on the gap space; putting
back the true force costs little growth.

Attention: the frame of the center graph and the fast projector need
*not* be price-zero. Use energy geometry throughout.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped ZoomCalc.ZPrice ZoomCalc.ZRead
open Ultra ZoomCalc Pins
open scoped ComplexConjugate Matrix

variable [Zoom] {p : Pins} {v : p.V}

structure Positive (A : p.V → p.V) : Prop where
  herm : Herm A
  positive (v : p.V) : v ≠ 0 → 0 < quad A v

namespace Positive
variable {A : p.V → p.V}

theorem nonneg (h : Positive A) (v : p.V) : 0 ≤ quad A v := by
  by_cases hv : v = 0
  · simp [hv]
  · exact (h.positive _ hv).le

variable [GenericTheory]

theorem sqrt_pair [ExpansionTheory] (h : Positive A) :
    ∃ S L : p.V → p.V, Herm S ∧ Herm L ∧ (∀ v, S (S v) = A v) ∧
      (∀ v, S (L v) = v) ∧ ∀ v, L (S v) = v := by
  obtain ⟨d, m, l, e⟩ := Axes.spectral h.herm
  have hm i : 0 < m i := by
    have he : 0 < (d.U (p.e i)).size := by simp
    have hx := h.positive _ ((V.size_pos _).mp he)
    rw [quad, d.eigen e, V.ip_ksmul, V.ip_self] at hx
    simpa using hx
  have hs : Lifts (fun i => K.sqrt (m i)) := by zread [l]
  obtain ⟨L, Lh, -, ls, sl, -⟩ := d.invert (d.reads hs) hs (fun i => (K.sqrt_pos.mpr (hm i)).ne')
  refine ⟨_, L, d.herm hs, Lh, fun v => d.ext (fun i => ?_), sl, ls⟩
  rw [e, d.reads hs, d.reads hs, ← mul_assoc, ← sq, ← KC.ofK_pow, K.sq_sqrt (hm i).le]
end Positive

section
variable [GenericTheory]
omit [GenericTheory] in
theorem v_le {x y : K} (hx : 0 ≤ x) (h : x ≤ y) : valZ y ≤ valZ x :=
  valZ_le_valZ.mpr fun _ g => g.of_abs_le (by rw [abs_of_nonneg hx]; exact h.trans (le_abs_self _))

namespace Axes

theorem comparable (d : Axes p) {A} {m : p.Pin → K}
    (e : d.ReadsOp A m) (l : Lifts m)
    (hp : ∀ i, 0 < m i) (he : ∀ i, ExactPrice 0 (m i))
    (x : p.V) :
    0 ≤ quad A x ∧ valZ (quad A x) = valZ (x.size ^ 2) := by
  cases isEmpty_or_nonempty p.Pin
  · simp [show x = 0 from V.ext isEmptyElim]
  obtain ⟨i, _, hi⟩ := p.compact.exists_isMinOn Set.univ_nonempty l
  obtain ⟨j, _, hj⟩ := p.compact.exists_isMaxOn Set.univ_nonempty l
  have lo := d.lower e l (s := m i) (fun _ => hi trivial) x
  have up := d.upper e l (s := m j) (fun _ => hj trivial) x
  have ge := mul_nonneg (hp i).le (sq_nonneg x.size)
  refine ⟨ge.trans lo, ?_⟩
  zprice [v_le ge lo, v_le (ge.trans lo) up, he i, he j]

end Axes

structure Polar (B J : p.V → p.V) (Tail : p.V → Prop) (E : p.V → p.V) : Prop where
  herm : Herm E
  nonneg (v : p.V) : 0 ≤ quad E v
  value (v : p.V) : valZ (quad E v) = valZ (quad B v)
  tail (v : p.V) : Tail v → E v = v
  commute (v : p.V) : E (J (B v)) = B (J (E v))

/-- Take the absolute value in axes simultaneously adapted to B
(positive) and J (signature). -/
theorem polar [ExpansionTheory] {B J : p.V → p.V}
    (b : Positive B) (j : Herm J) (jj : ∀ v, J (J v) = v) (Tail : p.V → Prop)
    (eig : ∀ μ : K, ∀ x : p.V, quad B x = 1 → J x = μ • B x →
      ExactPrice 0 μ ∧ ∀ v, Tail v → (|μ| : K) * (B x).ip v = x.ip v) :
    ∃ E, Polar B J Tail E := by
  obtain ⟨S, L, s, l, ss, sl, ls⟩ := b.sqrt_pair
  have size v : (S v).size ^ 2 = quad B v := by rw [V.sq_size, s.ip, ss, quad]
  obtain ⟨d, m, h, e⟩ := Axes.spectral (by exact l.comp (j.comp l) : Herm (fun x => L (J (L x))))
  have spec i : ExactPrice 0 (m i) ∧
      ∀ v, Tail v → (|m i| : K) * d.r (S v) i = d.r (L v) i := by
    let u := d.U (p.e i)
    have hu : J (L u) = m i • B (L u) := by
      have he : L (J (L u)) = m i • u := d.eigen e i
      rw [← sl (J _), he, s.map_ksmul, ← ss, sl]
    obtain ⟨hp, ht⟩ := eig _ _ (by simp [← size, sl, u]) hu
    refine ⟨hp, fun v hv => ?_⟩
    specialize ht v hv
    rw [← ss, sl, s.ip, l.ip] at ht
    simpa [u, d.op.ip] using ht
  have la : Lifts fun i => |m i| := by zread [h]
  have nz i := (spec i).1.ne_zero
  have ha := d.reads la
  let D := d.act fun i => |m i|
  let E v := S (D (S v))

  have co v : 0 ≤ quad E v ∧ valZ (quad E v) = valZ (quad B v) := by
    have hr : quad E v = quad D (S v) := by rw [quad, quad, s.ip]
    rw [hr, ← size]
    exact d.comparable ha la (fun i => abs_pos.mpr (nz i)) (fun i => by zprice [(spec i).1]) _
  refine ⟨E, s.comp ((d.herm la).comp s), fun v => (co v).1, fun v => (co v).2, ?_, ?_⟩
  · intro v hv
    have he : D (S v) = L v := d.ext (fun i => (ha _ _).trans ((spec i).2 v hv))
    unfold E; rw [he, sl]
  · intro v
    have comm w : L (J (L (D w))) = D (L (J (L w))) := by
      apply d.ext
      intro i
      rw [e, ha, ha, e, mul_left_comm]
    have he := congrArg (fun x => B (J (S x))) (comm (S (J (S (S v)))))
    rw [sl, jj, ← ss, sl, ls, jj, ls, ss v] at he
    exact he

omit [GenericTheory] in
theorem Polar.flat {B J : p.V → p.V} {Tail : p.V → Prop} {E}
    (h : Polar B J Tail E) (b : Herm B) (j : Herm J)
    (v : p.V) (u : K) :
    ((E v).ip ((KC.I * u) • J (B v))).re = 0 := by
  have hr : conj ((E v).ip (J (B v))) = (E v).ip (J (B v)) := by
    rw [V.conj_ip, j.ip, b.ip, h.herm.ip, h.commute]
  have hi : ((E v).ip (J (B v))).im = 0 := by
    have := congrArg KC.im hr
    simp [-V.conj_ip] at this
    linarith
  simp [V.ip_smul, hi]

section
omit [GenericTheory]
variable {ι : Type} [Fintype ι] (x : ι → KC)

def qₗ := (star x ⬝ᵥ x).re

theorem qₗ_eq : qₗ x = ∑ i, (x i).abs ^ 2 := by
  simp [qₗ, dotProduct, KC.sq_abs, KC.normSq_apply, ← sq]

theorem qₗ_nonneg : 0 ≤ qₗ x := by rw [qₗ_eq]; positivity

theorem qₗ_le (i) : (x i).abs ^ 2 ≤ qₗ x := by
  rw [qₗ_eq]
  exact Finset.single_le_sum (f := fun i => (x i).abs ^ 2)
    (by intros; exact sq_nonneg _) (Finset.mem_univ i)

theorem qₗ_eq_zero : qₗ x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext i
    simpa using (qₗ_le x i).trans_eq h
  · rintro rfl
    simp [qₗ]

omit [Fintype ι] in
@[zprice_rule star] theorem vec_star_value : valZ x ≤ valZ (star x) :=
  valZ_le_valZ.mpr fun _ h => price_pi_iff.mpr fun i => (price_pi_iff.mp h i).conj

theorem qₗ_price {a : ℝ} : Price (a + a) (qₗ x) ↔ Price a x := by
  constructor
  · intro h
    apply price_pi_iff.mpr
    intro i
    zprice [h, v_le (sq_nonneg _) (qₗ_le x i)]
  · intro h
    unfold qₗ
    zprice [h]

end

namespace TrackBand

variable {ι : Type} [Fintype ι] [DecidableEq ι] {b : TrackBand p}

structure FastData (b : TrackBand p) (ι : Type) [Fintype ι] [DecidableEq ι] where
  good : b.Good
  A : p.V → p.V
  modified : b.Modified A
  c : TrackChart p ι
  fits : b.Fits c
  f : TrackGraph p ι
  graph : b.Graph c f

namespace FastData
variable (d : FastData b ι)

def m (x : p.V) := p.row d.f.z (b.J x)
def G := b.gram d.f.z
def Z := p.frame d.f.z
def coord (x : p.V) := d.G⁻¹ *ᵥ d.m x
def P (x : p.V) := x - d.Z (d.coord x)
def R (x : p.V) := x - b.J (d.Z (d.G⁻¹ *ᵥ p.row d.f.z x))

/-- Extend the fast energy `-A` to a positive form, using the split
along the graph. On the center part we use the squared size of the
charges `m`. -/
def B (x : p.V) := b.J (d.Z (d.m x)) - d.A (d.P x)

variable (x y : p.V) (t : ι → KC)

theorem m_Z : d.m (d.Z t) = d.G *ᵥ t := (d.good.gram_mulVec _ _).symm

theorem coord_Z : d.coord (d.Z t) = t := d.graph.center.coords d.good _

@[simp] theorem P_Z : d.P (d.Z t) = 0 := by rw [P, coord_Z, sub_self]

theorem p_op : CoOp d.P d.R := by
  have cr := CoOp.crossbar d.f.z d.f.z d.G⁻¹
  rw [Matrix.conjTranspose_nonsing_inv, show d.Gᴴ = d.G from d.good.gram _] at cr
  exact (CoOp.id p).sub (cr.comp d.good.J)

theorem m_sub : d.m (x - y) = d.m x - d.m y := by simp only [m, d.good.J.map_sub, row_sub]

omit [GenericTheory] in
theorem fixed {x} (h : d.m x = 0) : d.P x = x := by simp [P, coord, h, Z]

@[simp] theorem m_P : d.m (d.P x) = 0 := by
  have hu : IsUnit d.G.det := isUnit_iff_ne_zero.mpr d.graph.center.det
  rw [P, d.m_sub, m_Z, coord, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu,
    Matrix.one_mulVec, sub_self]

@[simp] theorem PP : d.P (d.P x) = d.P x := d.fixed (d.m_P _)

omit [GenericTheory] in
theorem narrow : b.Narrow (d.Z t) := Supported.frame d.graph.center.narrow _

theorem A_Z : d.A (d.Z t) = b.J (d.Z (d.f.d *ᵥ t)) := by
  rw [d.modified.same d.good (d.narrow t)]
  exact d.graph.eqn d.good t

omit [GenericTheory] in
theorem z_ip : (d.Z t).ip (b.J x) = star t ⬝ᵥ d.m x := frame_ip ..

omit [GenericTheory] in
theorem ip_z : x.ip (b.J (d.Z t)) = star (d.m x) ⬝ᵥ t := by rw [← d.good.J.ip]; exact ip_frame ..

theorem z_AP : (d.Z t).ip (d.A (d.P x)) = 0 := by
  rw [← d.modified.herm.ip, A_Z, d.good.J.ip, z_ip, m_P, dotProduct_zero]

theorem row_AP : p.row d.f.z (d.A (d.P x)) = 0 := by
  funext i
  simpa [Z, row] using d.z_AP x (Pi.single i 1)

theorem r_AP : d.R (d.A (d.P x)) = d.A (d.P x) := by simp [R, row_AP, Z, d.good.J.map_zero]

theorem herm : Herm d.B := by
  have h := d.p_op.symm.comp (d.modified.herm.comp d.p_op)
  simp only [r_AP] at h
  exact (d.good.J.comp ((CoOp.frame_row _ _).comp d.good.J)).sub h

theorem split : quad d.B x = qₗ (d.m x) + -quad d.A (d.P x) := by
  have hr : (d.P x).ip (d.A (d.P x)) = x.ip (d.A (d.P x)) := by rw [d.p_op.ip, r_AP]
  rw [quad, B, V.ip_sub, ip_z, KC.sub_re, qₗ, quad, hr, sub_eq_add_neg]

theorem orthogonal : quad d.A (d.P x) + quad d.A (d.Z (d.coord x)) = quad d.A x := by
  have he : d.Z (d.coord x) + d.P x = x := by simp [P]
  conv_rhs => rw [← he]
  rw [d.modified.herm.quad_add, z_AP]
  simp [add_comm]

omit [GenericTheory] in
theorem gprice : Price 0 d.G := d.graph.center.gram_price

omit [GenericTheory] in
theorem coord_price {x} {a : ℝ} (h : Price a (d.m x)) : Price a (d.coord x) := by
  unfold coord G
  zprice [d.graph.center.inverse, h]

theorem mixed {x a} (h : d.c.Excited x) (hx : Price a x) : Price a (d.m x) := by
  apply price_pi_iff.mpr
  intro i
  change Price _ ((d.f.z i).ip _)
  have hc : Price a ((d.c.c i).ip (b.J x)) := by
    rw [← d.good.J.ip, ← d.fits.ip' h]
    zprice [d.fits.mixed_J i, hx]
  have hd : Price a ((d.f.z i - d.c.c i).ip (b.J x)) := by
    zprice [d.graph.small i, d.good.J_price hx]
  simpa [← V.add_ip] using hd.add hc

theorem z_quiet {t} (ht : Price 0 t) : High 0 (quad d.A (d.Z t)) := by
  rw [quad, A_Z, ip_z, m_Z]
  zprice [ht, d.graph.high, d.gprice]

theorem span : ∃ y, d.c.Excited y ∧ d.P y = d.P x := by
  obtain ⟨t, w, h, rfl⟩ := d.fits.span x
  refine ⟨_, d.fits.sub h (d.fits.frame (z := d.f.z - d.c.c) d.graph.excited t), ?_⟩
  have he : w - p.frame (d.f.z - d.c.c) t = (p.frame d.c.c t + w) - d.Z t := by
    have ha := add_frame (d.f.z - d.c.c) d.c.c t
    rw [sub_add_cancel] at ha
    rw [Z, ha]
    abel
  rw [he, d.p_op.map_sub, P_Z, sub_zero]

section
variable [ExpansionTheory]

theorem excited : d.c.Excited x →
    quad d.A (d.P x) ≤ 0 ∧ valZ (quad d.A (d.P x)) = valZ (x.size ^ 2) := by
  induction x using V.unit_induction with
  | zero => simp [d.p_op.map_zero]
  | step x h a ha =>
    intro he
    have hv : d.c.Excited x := by
      simpa [inv_smul_smul₀ ha.ne'] using d.fits.ksmul he a⁻¹
    have gap := (d.modified.elliptic d.good).deep d.fits hv (V.exact_unit h)
    have hp := V.price_of_unit h
    have quiet := d.z_quiet (d.coord_price (d.mixed hv hp))
    rw [d.p_op.map_ksmul, d.modified.herm.quad_ksmul, V.size_ksmul, h, mul_one, sq_abs,
      eq_sub_of_add_eq (d.orthogonal x), sub_eq_add_neg]
    have dp := gap.add quiet.neg
    have hg : Price 0 (quad d.A x) := by
      unfold quad
      zprice [hp, d.modified.bound _ hp]
    exact ⟨mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) dp.1.le, by zprice [dp.2, hg, quiet]⟩

theorem fast_nonneg : 0 ≤ -quad d.A (d.P x) := by
  obtain ⟨y, h, e⟩ := d.span x
  rw [← e]
  exact neg_nonneg.mpr (d.excited _ h).1

theorem cheap_x : valZ (quad d.B x) ≤ valZ (quad d.A (d.P x)) := by
  rw [d.split]
  simpa only [valZ_neg] using v_le (d.fast_nonneg x) (le_add_of_nonneg_left (qₗ_nonneg (d.m x)))

theorem cheap_m : valZ (quad d.B x) ≤ valZ (qₗ (d.m x)) := by
  rw [d.split]
  exact v_le (qₗ_nonneg _) (le_add_of_nonneg_right (d.fast_nonneg x))

theorem positive : Positive d.B where
  herm := d.herm
  positive x hx := by
    rw [d.split]
    apply lt_of_le_of_ne (add_nonneg (qₗ_nonneg _) (d.fast_nonneg x))
    intro he
    have he' := (add_eq_zero_iff_of_nonneg (qₗ_nonneg _) (d.fast_nonneg x)).mp he.symm
    obtain ⟨y, h, e⟩ := d.span x
    have hy := (d.excited y h).2
    rw [e, neg_eq_zero.mp he'.2] at hy
    have : y = 0 := by zprice [hy]
    rw [this, d.p_op.map_zero, d.fixed ((qₗ_eq_zero _).mp he'.1)] at e
    exact hx e.symm

/-- The unit ball in the energy norm has well-controlled components. -/
theorem decomp (h : Price 0 (quad d.B x)) :
    ∃ t y, d.c.Excited y ∧ Price 0 t ∧ Price 0 y ∧ x = y + d.Z t := by
  obtain ⟨y, hx, e⟩ := d.span x
  have hy := (d.excited y hx).2
  rw [e] at hy
  have py : Price 0 y := by zprice [d.cheap_x x, hy, h]
  have px : Price 0 (d.m x) := (qₗ_price _).mp (by zprice [h, d.cheap_m x])
  refine ⟨d.coord x - d.coord y, y, hx,
    (d.coord_price px).sub (d.coord_price (d.mixed hx py)), py, ?_⟩
  rw [Z, frame_sub]
  unfold P Z at e
  nth_rw 1 [sub_eq_iff_eq_add.mp e]
  abel

theorem cheap_J (h : Price 0 (quad d.B x)) : Price 0 (quad b.J x) := by
  obtain ⟨t, y, e, pt, py, rfl⟩ := d.decomp x h
  rw [d.good.J.quad_add]
  unfold quad
  rw [ip_z, ip_z, m_Z]
  zprice [d.good.J_price py, py, pt, d.mixed e py, d.gprice]

theorem eig_price {μ : K} (h : quad d.B x = 1) (e : b.J x = μ • d.B x) : ExactPrice 0 μ := by
  constructor
  · have pc := d.cheap_J x (by rw [h]; exact .one)
    rw [quad, e, V.ip_ksmul, d.herm.real, h] at pc
    simpa using pc
  by_contra hn
  have hc : d.m x = (μ : KC) • (d.G *ᵥ d.m x) := by
    rw [← d.m_Z]
    conv_lhs =>
      rw [m, e, V.ksmul, row_smul, B, row_sub, row_AP, sub_zero]
    rfl
  have hz : d.m x = 0 := by zprice [hc, d.gprice, hn]
  have eb : d.B x = -d.A x := by simp [B, hz, Z, d.good.J.map_zero, d.fixed hz]
  rw [eb] at e
  have he : valZ (b.J x) = valZ x := by rw [← V.valZ_size, d.good.J_size, V.valZ_size]
  have : x = 0 := by zprice [he, e, hn, d.modified.bound.val d.modified.herm x]
  simp [this] at h
end

/-- Wrong-sign projection of a generalized eigenvector vanishes
on the tail. -/
theorem eig_tail {μ : K} (hμ : μ ≠ 0) (e : b.J x = μ • d.B x)
    (v : p.V) (hv : b.AtTail v) : (|μ| : K) * (d.B x).ip v = x.ip v := by
  obtain ⟨a, r, ha, hr, comm, tail⟩ := d.modified.commutes
  obtain ⟨s, h₁, h₂, hs, hss⟩ : ∃ s : K, |μ|⁻¹ * s = μ⁻¹ ∧
      s * μ⁻¹ = |μ|⁻¹ ∧ s * μ = |μ| ∧ s * s = 1 := by
    rcases lt_or_gt_of_ne hμ with h|h
    · exact ⟨-1, by simp [abs_of_neg h]⟩
    · exact ⟨1, by simp [abs_of_pos h]⟩
  let f := d.A x + μ⁻¹ • b.J x
  have hn : b.Narrow f := by
    have he : f = b.J (d.Z (d.m x)) + b.J (d.Z (d.f.d *ᵥ d.coord x)) := by
      unfold f
      rw [e, inv_smul_smul₀ hμ, B, P, d.modified.herm.map_sub, A_Z]
      abel
    exact he.symm ▸ ((d.narrow _).J b).add ((d.narrow _).J b)
  let w := b.J x - s • x
  have residual : b.OffFar a (|μ|⁻¹ • w - d.A w) := by
    have he : |μ|⁻¹ • w - d.A w = (b.J (d.A x) - d.A (b.J x)) + (s • f - b.J f) := by
      unfold w f
      rw [smul_sub, smul_smul, h₁, d.modified.herm.map_sub, d.modified.herm.map_ksmul,
        smul_add, smul_smul, h₂, d.good.J.map_add, d.good.J.map_ksmul, d.good.JJ]
      abel
    rw [he]
    exact (comm x).add (Narrow.offFar ((hn.ksmul s).sub (hn.J b)) ha)
  have hpos := inv_pos.mpr (abs_pos.mpr hμ)
  have hw : b.OffFar r w := d.modified.gain (fun hd => lt_asymm hpos hd.1) ha residual r hr
  have hi : (s • w).ip v = 0 := by rw [V.ksmul_ip, hw.ip (hv.far tail), mul_zero]
  unfold w at hi
  rw [e, smul_sub, smul_smul, hs, smul_smul, hss, one_smul, V.sub_ip, V.ksmul_ip] at hi
  exact sub_eq_zero.mp hi

theorem exists_polar [ExpansionTheory] : ∃ E, Polar d.B b.J b.AtTail E := by
  apply polar d.positive d.good.J d.good.JJ
  intro μ x h e
  have hp := d.eig_price _ h e
  exact ⟨hp, d.eig_tail _ hp.ne_zero e⟩

omit [GenericTheory] in
theorem m_far {a : ℝ} (ha : 0 < a) {v} (hv : b.Far a v) : d.m v = 0 := by
  funext i
  exact (d.graph.center.narrow i).ip ha (hv.J b)

omit [GenericTheory] in
theorem m_tail {v} (hv : b.AtTail v) : d.m v = 0 := by
  obtain ⟨a, ha, t⟩ := d.good.far
  exact d.m_far ha (hv.far t)

theorem r_tail {v} (hv : b.AtTail v) : d.R v = v := by
  have hr : p.row d.f.z v = 0 := funext fun i => d.good.ip_tail (d.graph.center.narrow i) hv
  simp [R, hr, Z, d.good.J.map_zero]

theorem rhs_P : b.rhs (d.P x) = d.P (b.rhs x) := by
  have hm : d.m (b.rhs (d.P x)) = 0 := by
    rw [m, d.graph.row d.good, show p.row _ (b.J _) = 0 from d.m_P x, Matrix.mulVec_zero]
  rw [← d.fixed hm]
  conv_lhs =>
    enter [2, 2]
    rw [P]
  have hr t : b.rhs (d.Z t) = d.Z (b.gen d.f *ᵥ t) := d.graph.rhs d.good t
  rw [d.good.rhs.map_sub, d.p_op.map_sub, hr, d.P_Z, sub_zero]

theorem b_simple {x} (h : d.m x = 0) : d.B x = -d.A x := by
  simp [B, h, Z, d.good.J.map_zero, d.fixed h]

variable [ExpansionTheory] {E : p.V → p.V} (e : Polar d.B b.J b.AtTail E)
include e

/-- The defect of conservation costs little growth, since the
modification only sees the well-conditioned excited component. -/
theorem growth {v} (hv : d.m v = 0) :
    ((E v).ip (b.rhs v)).re ≤ 2⁻¹ * quad E v := by
  by_cases hz : v = 0
  · simp [hz, e.herm.map_zero]
  let r := KC.I • b.J (b.u • (b.g v - d.A v))
  have hr : r = b.rhs v + (KC.I * b.u) • b.J (d.B v) := by
    unfold r rhs
    rw [d.b_simple hv, d.good.J.map_neg, d.good.J.map_ksmul, V.ksmul,
      d.good.J.map_sub, smul_smul, sub_eq_add_neg, smul_add]
  have hm : d.m r = 0 := by
    obtain ⟨a, ha, far⟩ := d.modified.change_far
    exact d.m_far ha ((((far v).ksmul _).J b).smul _)
  have simple (x) (h : d.m x = 0) : valZ (quad E x) = valZ (quad d.A x) := by
    rw [e.value, quad, d.b_simple h, V.ip_neg, KC.neg_re, valZ_neg, quad]
  have cheap : valZ (quad E v) < valZ (quad E r) := by
    obtain ⟨x, hx, h⟩ := d.span v
    rw [d.fixed hv] at h
    have q := (d.excited x hx).2
    rw [h] at q
    have xe : x ≠ 0 := by rintro rfl; exact hz (h.symm.trans d.p_op.map_zero)
    obtain ⟨β, hβ, -, bound⟩ := d.modified.small
    have he : b.g v - d.A v = b.g x - d.A x := by
      rw [← h, P, d.good.herm.map_sub, d.modified.herm.map_sub,
        d.modified.same d.good (d.narrow _)]
      abel
    have g : valZ x < valZ r := by
      unfold r
      rw [he]
      zprice [bound.val ((d.good.herm.sub d.modified.herm).ksmul _) x,
        d.good.J_bound.val d.good.J (b.u • (b.g x - d.A x)), xe, hβ]
    rw [simple v hv, simple r hm, q, quad]
    zprice [g, d.modified.bound.val d.modified.herm r]
  have hi : ((E v).ip (b.rhs v)).re = (v.ip (E r)).re := by
    rw [← e.herm.ip, hr, V.ip_add, KC.add_re, e.flat d.herm d.good.J, add_zero]
  rw [hi]
  by_contra! hn
  zprice [cheap, v_le (mul_nonneg (by norm_num) (e.nonneg v)) hn.le,
    v_le (sq_nonneg _) (e.herm.cs e.nonneg v r)]
end FastData

structure Fast (b : TrackBand p) (f : TrackGraph p ι) (F : p.V → p.V) : Prop where
  herm : Herm F
  nonneg (x) : 0 ≤ quad F x
  tail (x) : b.AtTail x → F x = x
  growth (x) : ((F x).ip (b.rhs x)).re ≤ 2⁻¹ * quad F x
  upper {x} : Price 0 x → Price (-40) (quad F x)
  lower {a x} : Price (a + a) (quad F x) → Price a (p.row f.z (b.J x)) → Price (a - 10) x

variable [ExpansionTheory]

theorem FastData.run (d : FastData b ι) : ∃ F, Fast b d.f F := by
  obtain ⟨E, e⟩ := d.exists_polar
  let F v := d.R (E (d.P v))
  have eq v : quad F v = quad E (d.P v) := by rw [quad, quad, d.p_op.ip]
  have q v : valZ (quad F v) = valZ (quad d.A (d.P v)) := by
    rw [eq, e.value, quad, d.b_simple (d.m_P v), V.ip_neg, KC.neg_re, valZ_neg, quad]
  have pz := price_pi_iff.mpr d.graph.center.price
  refine ⟨F, d.p_op.symm.comp (e.herm.comp d.p_op),
    fun v => by rw [eq]; exact e.nonneg _, ?_, ?_, ?_, ?_⟩
  · intro v hv; unfold F; rw [d.fixed (d.m_tail hv), e.tail _ hv, d.r_tail hv]
  · intro v
    rw [eq]
    unfold F
    rw [d.p_op.symm.ip, ← d.rhs_P]
    exact d.growth e (d.m_P v)
  · intro v hv
    have pv : Price (-20) (d.P v) := by
      unfold P Z coord G m
      zprice [pz, d.graph.center.inverse, d.good.J_price hv, hv]
    rw [price_iff_valZ, q, quad]
    zprice [pv, d.modified.bound.keep d.modified.herm pv]
  · intro a v h hm
    obtain ⟨x, hx, he⟩ := d.span v
    rw [price_iff_valZ, q, ← he, (d.excited x hx).2] at h
    have px : Price a x := by zprice [h]
    have ev : v = d.P x + d.Z (d.coord v) := by rw [he, P, sub_add_cancel]
    rw [ev]
    unfold P Z
    zprice [pz, d.coord_price hm, d.coord_price (d.mixed hx px), px]

theorem fast {c : TrackChart p ι} {f : TrackGraph p ι}
    (hb : b.Good) (hc : b.Fits c) (hf : b.Graph c f) : ∃ F, Fast b f F := by
  obtain ⟨A, h⟩ := hb.modification
  exact FastData.run ⟨hb, A, h, c, hc, f, hf⟩

end TrackBand
end

/-! ## Combining with a finite-center estimate -/

namespace Capsule
variable {ι κ : Type} [Fintype ι] [Fintype κ]

def test (x y : ι → KC) := (star x ⬝ᵥ y).re
def cast (M : Matrix ι κ K) := M.map KC.ofK

/-- A form for dual evolution y' = -B* y with modest upper
growth rate. -/
structure Rest (B : Matrix ι ι KC) (rate : K) (N : Matrix ι ι KC) : Prop where
  herm : Nᴴ = N
  price : Price 0 N
  nonneg (x) : 0 ≤ test (N *ᵥ x) x
  growth (x) : test (N *ᵥ x) (-Bᴴ *ᵥ x) ≤ rate * test (N *ᵥ x) x

/-- Together, the form and the readings through H control the data. -/
def Recover (N : Matrix ι ι KC) (H : Matrix ι κ KC) : Prop :=
  ∀ (a : ℝ) (x), Price (a + a) (test (N *ᵥ x) x) → Price a (Hᴴ *ᵥ x) →
    Price (a - 6 * Fintype.card ι) x

/-- A certificate for the exceptional case. -/
structure Report (B : Matrix ι ι KC) where
  m : ℕ
  bound : m ≤ Fintype.card ι
  γlo : ℝ
  γhi : ℝ
  lo : 0.901 < γlo
  gap : γlo < γhi
  hi : γhi < 0.939
  N : Matrix ι ι KC
  W : Matrix ι (Fin m) K
  D : Matrix (Fin m) (Fin m) K
  P : Matrix (Fin m) (Fin m) K
  A : Matrix (Fin m) (Fin m) K
  C : Matrix (Fin m) (Fin m) K
  iso : Wᵀ * W = 1
  pair : D * P = 1
  diag (i j) : i ≠ j → P i j = 0
  intertwine : B * cast W = cast (W * C)
  change_basis : P * C = -Aᵀ * P
  price_W : Price 0 W
  price_D : Price 0 D
  price_P : Price (-6 * Fintype.card ι) P
  price_A : Price (-4 - 6 * Fintype.card ι) A
  price_C : Price (-4) C
  rest : Rest B (algebraMap ℝ K γlo) N
  expanding (x) : algebraMap ℝ K γhi * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x)
  recover : Recover N (cast (W * D))

theorem qₗ_scale (x : ι → KC) (a : K) :
    qₗ ((a : KC) • x) = a ^ 2 * qₗ x := by
  simp [qₗ, smul_dotProduct, dotProduct_smul, sq, mul_assoc]

end Capsule
open Capsule

namespace TrackBand
variable {ι κ : Type} [Fintype ι] [Fintype κ] {r : ℝ}

def rods (b : TrackBand p) (f : TrackGraph p ι) (i) := KC.I • b.J (f.z i)
def readout (b : TrackBand p) (f : TrackGraph p ι) := p.row (b.rods f)

variable {b : TrackBand p} {c : TrackChart p ι} {f : TrackGraph p ι}

omit [Fintype ι] in
theorem readout_eq (g : b.Good) (f : TrackGraph p ι) (v) :
    b.readout f v = (-KC.I) • p.row f.z (b.J v) := by
  funext i; simp [readout, row, rods, V.smul_ip, g.J.ip]

structure Joined (b : TrackBand p) (r : ℝ) (rate : K) (y : κ → p.V) (G : p.V → p.V) : Prop where
  herm : Herm G
  tail (x) : b.AtTail x → G x = x
  nonneg (x) : 0 ≤ quad G x
  growth (x) : ((G x).ip (b.rhs x)).re ≤ rate * quad G x
  bounds (x) : x ≠ 0 →
    mon r * x.size ^ 2 < quad G x + qₗ (p.row y x) ∧ quad G x < mon (-r) * x.size ^ 2

variable [DecidableEq ι] (g : b.Good) (h : b.Graph c f)
include h

theorem rods_narrow (i) : b.Narrow (b.rods f i) := ((h.center.narrow i).J b).smul _

variable [GenericTheory]
include g

theorem rods_price : Price (-10) (b.rods f) := by
  apply price_pi_iff.mpr
  intro i
  unfold rods
  zprice [g.J_price (h.center.price i)]

theorem readout_rhs (x) : b.readout f (b.rhs x) = -(b.gen f)ᴴ *ᵥ b.readout f x := by
  rw [readout_eq g, h.row g, readout_eq g, Matrix.mulVec_smul]

variable [ExpansionTheory]

/-- Combine fast metric with a finite-center form. -/
theorem join (e : b.Fits c) {rate : K} (hr : 500 * (Fintype.card ι + 1 : ℝ) ≤ r)
    {N : Matrix ι ι KC} {H : Matrix ι κ KC}
    (rest : Rest (b.gen f) rate N) (hlo : 2⁻¹ ≤ rate) (recall : Recover N H) :
    ∃ G, Joined b r rate (p.mix (b.rods f) H) G := by
  obtain ⟨F, w⟩ := fast g e h
  let y := p.mix (b.rods f) H
  let G x := F x + p.frame (b.rods f) (N *ᵥ b.readout f x)
  have op : Herm G := by
    have cr := CoOp.crossbar (b.rods f) (b.rods f) N
    rw [rest.herm] at cr
    exact w.herm.add cr
  let fee x := test (N *ᵥ b.readout f x) (b.readout f x)
  have split x : quad G x = quad F x + fee x := by
    rw [quad, quad]
    unfold G
    rw [V.ip_add, KC.add_re, V.ip_re x (p.frame _ _), frame_ip]
    rfl
  refine ⟨G, op, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have : b.readout f x = 0 := funext fun i => g.ip_tail (rods_narrow h i) hx
    simp [G, w.tail _ hx, this]
  · intro x; rw [split]; exact add_nonneg (w.nonneg x) (rest.nonneg _)
  · intro x
    rw [split, mul_add]
    unfold G
    rw [V.add_ip, KC.add_re, frame_ip]
    refine add_le_add ((w.growth x).trans (mul_le_mul_of_nonneg_right hlo (w.nonneg _))) ?_
    change test _ (b.readout f _) ≤ _
    rw [readout_rhs g h]
    exact rest.growth _
  intro x hx
  obtain ⟨v, hv, he⟩ := V.to_unit hx
  have pv := V.exact_unit hv
  have out : Price (-10) (b.readout f v) := by
    unfold readout; zprice [pv, rods_price g h]
  have upper : quad G v < mon (-r) := by
    have pg : Price (-40) (quad G v) := by
      rw [split]
      refine (w.upper pv.price).add ?_
      unfold fee test
      zprice [rest.price, out]
    by_contra! hn
    zprice [v_le (mon_pos _).le hn, pg, hr, show (0 : ℝ) ≤ Fintype.card ι by positivity]
  have lower : mon r < quad G v + qₗ (p.row y v) := by
    rw [split]
    by_contra! hn
    have gn := w.nonneg v
    have fn : 0 ≤ fee v := rest.nonneg _
    have qn := qₗ_nonneg (p.row y v)
    have pm : Price (r / 2 + r / 2) (mon r) := by zprice []
    have pf : Price (r / 2 + r / 2) (quad F v) :=
      valZ_le_valZ.mp (v_le gn (by linarith only [fn, qn, hn])) _ pm
    have pr : Price (r / 2 + r / 2) (fee v) :=
      valZ_le_valZ.mp (v_le fn (by linarith only [gn, qn, hn])) _ pm
    have pq : Price (r / 2) (p.row y v) :=
      (qₗ_price _).mp (valZ_le_valZ.mp (v_le qn (by linarith only [gn, fn, hn])) _ pm)
    unfold y at pq
    rw [row_mix] at pq
    have pm' := recall _ (b.readout f v) pr pq
    rw [readout_eq g] at pm'
    have nn : (0 : ℝ) ≤ Fintype.card ι := by positivity
    have below := w.lower (a := r / 2 - 6 * Fintype.card ι)
      (pf.mono (by linarith only [nn])) (by zprice [pm'])
    zprice [pv, below, nn, hr]
  have hp := (x.size_pos).mpr hx
  rw [← he, V.size_ksmul, hv, mul_one, abs_of_pos hp, op.quad_ksmul,
    V.ksmul, row_smul, qₗ_scale, ← mul_add, mul_comm (mon _), mul_comm (mon (-r))]
  exact ⟨mul_lt_mul_of_pos_left lower (pow_pos hp 2), mul_lt_mul_of_pos_left upper (pow_pos hp 2)⟩

theorem use_stable (e : b.Fits c) (hr : 500 * (Fintype.card ι + 1 : ℝ) ≤ r)
    {N : Matrix ι ι KC} (rest : Rest (b.gen f) 0.8985 N)
    (recall : Recover N (0 : Matrix ι ι KC)) : b.Stable r := by
  obtain ⟨G, j⟩ := join g h e hr rest (by norm_num) recall
  refine ⟨G, j.herm, j.tail, fun x hx => ?_⟩
  obtain ⟨lo, hi⟩ := j.bounds _ hx
  simp only [row_mix, Matrix.conjTranspose_zero, Matrix.zero_mulVec,
    (qₗ_eq_zero 0).mpr rfl, add_zero] at lo
  have hp : 0 < quad G x := (mul_nonneg (mon_pos _).le (sq_nonneg _)).trans_lt lo
  exact ⟨lo, hi, (j.growth x).trans_lt (mul_lt_mul_of_pos_right (by norm_num) hp)⟩

end TrackBand

namespace Capsule
variable {ι κ α : Type}

@[simp] theorem cast_apply (M : Matrix ι κ K) (i j) : cast M i j = M i j := rfl

@[zprice_rule cast] theorem cast_price (M : Matrix ι κ K) : valZ M ≤ valZ (cast M) := by
  refine valZ_le_valZ.mpr fun a ha => price_matrix_iff.mpr fun i j => ?_
  rw [cast_apply]; zprice [ha]

theorem cast_transpose (M : Matrix ι κ K) : cast Mᵀ = (cast M)ᴴ := by
  ext <;> simp

theorem cast_neg (M : Matrix ι κ K) : cast (-M) = -cast M := by ext <;> simp

theorem cast_mul [Fintype κ] (M : Matrix ι κ K) (N : Matrix κ α K) :
    cast (M * N) = cast M * cast N := by
  ext <;> simp [Matrix.mul_apply]

theorem cast_one [DecidableEq ι] : cast (1 : Matrix ι ι K) = 1 := by
  ext <;> simp [Matrix.one_apply] <;> split <;> simp

namespace Report
variable [Fintype ι] {B : Matrix ι ι KC} (d : Report B)
def H := cast (d.W * d.D)
def dual := cast (d.W * d.Pᵀ)

theorem left : d.P * d.D = 1 := mul_eq_one_comm.mp d.pair

theorem dual_ok : d.Hᴴ * d.dual = 1 := by
  rw [H, dual, ← cast_transpose, ← cast_mul, Matrix.transpose_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc d.Wᵀ, d.iso, Matrix.one_mul, ← Matrix.transpose_mul,
    d.left, Matrix.transpose_one, cast_one]

theorem link : d.H * cast d.P = cast d.W := by
  rw [H, ← cast_mul, Matrix.mul_assoc, d.pair, Matrix.mul_one]

theorem evolve : d.Hᴴ * (-Bᴴ) = cast d.A * d.Hᴴ := by
  have core : d.C * d.D = d.D * (-d.Aᵀ) := by
    calc _ = d.D * (d.P * d.C) * d.D := by rw [← Matrix.mul_assoc _ d.P, d.pair, Matrix.one_mul]
         _ = _ := by rw [d.change_basis, Matrix.mul_assoc, Matrix.mul_assoc, d.left, Matrix.mul_one]
  have he : B * d.H = d.H * cast (-d.Aᵀ) := by
    rw [H, cast_mul, ← Matrix.mul_assoc, d.intertwine, ← cast_mul, Matrix.mul_assoc, core,
      ← Matrix.mul_assoc, cast_mul, cast_mul]
  rw [Matrix.mul_neg, ← Matrix.conjTranspose_mul, he, Matrix.conjTranspose_mul,
    cast_neg, cast_transpose, Matrix.conjTranspose_neg, Matrix.conjTranspose_conjTranspose,
    Matrix.neg_mul, neg_neg]

theorem price_H : Price 0 d.H := by
  unfold H; zprice [d.price_W, d.price_D]
theorem price_dual : Price (-6 * Fintype.card ι) d.dual := by
  unfold dual; zprice [d.price_W, d.price_P]

end Report
end Capsule

namespace TrackBand
variable [GenericTheory] {ι : Type} [Fintype ι] [DecidableEq ι]
  {b : TrackBand p} {c : TrackChart p ι} {f : TrackGraph p ι}
  (g : b.Good) (h : b.Graph c f) {sharp : p.V → p.V} (r : b.Respects sharp)
  (real : ∀ i, sharp (f.z i) = f.z i)

omit [Fintype ι] [DecidableEq ι] in
include r real in
theorem rods_real (i) : sharp (b.rods f i) = b.rods f i := by
  simp [rods, r.map_smul, r.J, real]

include g h r real

theorem seed {a : ℝ} {y : ι → KC} (py : Price a y) (yr : ∀ i, conj (y i) = y i) :
    ∃ x, b.readout f x = y ∧ b.Narrow x ∧ Price (a - 10) x ∧ sharp x = x := by
  let t := (b.gram f.z)⁻¹ *ᵥ (KC.I • y)
  have rr : b.readout f (p.frame f.z t) = y := by
    rw [readout_eq g, ← g.gram_mulVec]
    unfold t
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.center.det),
      Matrix.one_mulVec, smul_smul]
    simp [KC.I_mul_I]
  refine ⟨_, rr, Supported.frame h.center.narrow _, ?_, ?_⟩
  · unfold t
    zprice [h.center.inverse, price_pi_iff.mpr h.center.price, py]
  have rs : sharp (p.frame f.z t) = p.frame f.z (star t) := by
    rw [r.frame]; simp [real]

  have ray : b.readout f (p.frame f.z (star t)) = y := by
    funext i
    rw [← rs, ← yr i, ← rr, readout, row, row, ← rods_real r real i, r.ip, V.conj_ip,
      rods_real r real i]
  rw [readout_eq g] at ray
  have : t = star t := calc
    t = (b.gram f.z)⁻¹ *ᵥ p.row f.z (b.J (p.frame f.z (star t))) := by
      nth_rw 1 [show t = (b.gram f.z)⁻¹ *ᵥ (KC.I • y) from rfl]
      rw [← ray, smul_smul]
      simp [KC.I_mul_I]
    _ = _ := h.center.coords g _
  rw [rs, ← this]

theorem use_report [ExpansionTheory] (e : b.Fits c) {radius : ℝ}
    (hr : 500 * (Fintype.card ι + 1 : ℝ) ≤ radius) (d : Report (b.gen f)) :
    ∃ u W, b.Exception radius sharp u ∧ b.Scored f u W ∧ u.m ≤ Fintype.card ι := by
  have lo : 2⁻¹ ≤ algebraMap ℝ K d.γlo := by
    have h : 2⁻¹ ≤ d.γlo := by linarith only [d.lo]
    simpa only [map_inv₀, map_ofNat] using! K.real_strictMono.monotone h
  obtain ⟨G, j⟩ := join g h e hr d.rest lo (H := d.H) d.recover
  choose s sr sn sp ss using fun k => seed g h r real
    (y := d.dual.col k) (a := -6 * Fintype.card ι)
    (price_pi_iff.mpr fun i => price_matrix_iff.mp d.price_dual i k)
    (fun i => by simp [Matrix.col, Report.dual])
  let Y := p.mix (b.rods f) d.H
  let u : TrackDial p := ⟨d.m, d.γlo, d.γhi, Y, s, d.A, d.P, d.C, G⟩
  have nn : (0 : ℝ) ≤ Fintype.card ι := by positivity
  refine ⟨u, d.W, ?_, ⟨d.iso, d.intertwine, ?_⟩, d.bound⟩
  · refine ⟨d.lo, d.gap, d.hi, j.herm, j.tail, j.nonneg, ?_, ?_, j.growth, ?_, ?_, ?_,
      ss, sn, fun k => (sp k).mono (by linarith only [nn, hr]), ?_, ?_, d.expanding,
      d.price_A.mono (by linarith only [nn, hr]), d.price_P.mono (by linarith only [nn, hr]),
      d.price_C.mono (by linarith only [nn, hr]), ?_, ?_, d.diag, d.change_basis⟩
    · intro x
      rw [← qₗ_eq]
      by_cases hx : x = 0
      · simpa [hx] using qₗ_nonneg (u.row x)
      · exact (j.bounds _ hx).1.le
    · intro x
      by_cases hx : x = 0
      · simp [hx]
      · exact (j.bounds _ hx).2.le
    · intro i; exact r.real_frame (rods_real r real) ((d.W * d.D).col i)
    · intro i; exact Supported.frame (rods_narrow h) _
    · intro i
      change Price _ (p.mix (b.rods f) d.H i)
      zprice [rods_price g h, d.price_H, hr, nn]
    · intro i k
      change p.row (p.mix _ _) (s k) i = _
      rw [row_mix, ← readout, sr]
      change (d.Hᴴ * d.dual) i k = _
      rw [d.dual_ok, Matrix.one_apply]
    · intro x
      change p.row (p.mix _ _) (b.rhs _) = Capsule.cast d.A *ᵥ p.row (p.mix _ _) x
      rw [row_mix, row_mix, ← readout, readout_rhs g h, Matrix.mulVec_mulVec, d.evolve,
        ← Matrix.mulVec_mulVec]
    · change Price _ d.P⁻¹
      rw [Matrix.inv_eq_left_inv d.pair]
      exact d.price_D.mono (by linarith only [nn, hr])
    · change d.P.det ≠ 0
      intro hn
      apply one_ne_zero (α := K)
      rw [← Matrix.det_one (n := Fin d.m), ← d.pair, Matrix.det_mul, hn, mul_zero]

  · intro k
    change _ • b.J (p.frame (p.mix _ _) ((Capsule.cast d.P).col k)) = _
    rw [frame_mix]
    have col : d.H *ᵥ (Capsule.cast d.P).col k = (Capsule.cast d.W).col k := by
      rw [← d.link]; rfl
    rw [col]
    have fr := (g.J.smul (-KC.I)).map_frame (b.rods f) ((Capsule.cast d.W).col k)
    simpa [rods, g.J.map_smul, g.JJ, smul_smul, KC.I_mul_I] using! fr

end TrackBand

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable
