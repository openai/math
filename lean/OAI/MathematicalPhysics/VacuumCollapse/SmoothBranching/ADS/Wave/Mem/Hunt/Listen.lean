module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hunt.Wide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hunt.Chord
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Circular coordinates and incidence

Translation of spinor geometry to the chord and song tests. For tracking
in the collinear case we also write a common quadratic phase timing all
four legs: extend the momentum prescription on the complex line of the
centers to a Hermitian form. This chirp cancels under mixing.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hunt

set_option autoImplicit false

@[expose] public section

noncomputable section

open Pack ZoomCalc
open scoped ComplexConjugate

variable [Zoom]

open KSpin

/-! ## Ears -/

def sign (i : Bool) : KC :=
  if i then -KC.I else KC.I

def raw (i : Bool) (z : Sp) : KC :=
  asSpin z 0 + sign i * asSpin z 1

lemma free_raw (i : Bool) : FreeLin (raw i) where
  add x y := by simp [raw, mul_add]; abel
  smul t x := by simp [raw, KC.smul_def]; ring
  price h := by
    have g := free_asSpin.price h
    cases i <;> simp only [raw, sign, ↓reduceIte, Bool.false_eq_true] <;> zprice [g 0, g 1]

def listen (r : KS3) (i : Bool) (z : Sp) : KC :=
  raw i (spin r⁻¹ z)

lemma ear (r : KS3) (i : Bool) : FreeLin (listen r i) :=
  (free_raw i).comp (kOrth_spin r⁻¹).free

lemma listen_spC (r : KS3) (i : Bool) (a : KC) (z : Sp) :
    listen r i (spC a z) = a * listen r i z := by
  simp [listen, spin_spC, raw]
  ring

lemma listen_J (r : KS3) (i : Bool) (z : Sp) :
    listen r i (uprightJ r z) = sign i * listen r i z := by
  cases i <;> ext <;> simp [listen, uprightJ, raw, sign, asSpin] <;> exact add_comm _ _

lemma listen_lon (r : KS3) (i : Bool) (φ : K) :
    listen r i (spin r (lonSp φ 0)) =
      KC.phase (if i then -(φ/2) else φ/2) := by
  cases i <;> ext <;> norm_num [listen, raw, lonSp, sign, asSpin]

lemma spIP_listen (r : KS3) (z w : Sp) : spIP z w =
    (conj (listen r false z) * listen r false w +
     conj (listen r true z) * listen r true w)/2 := by
  rw [← spIP_spin r⁻¹]
  simp only [spIP, dotProduct, Fin.sum_univ_two, Pi.star_apply, ← starRingEnd_apply,
    listen, raw, sign, Bool.false_eq_true, ↓reduceIte, map_add, map_mul, map_neg, KC.conj_I]
  linear_combination
    (conj (asSpin (spin r⁻¹ z) 1) * asSpin (spin r⁻¹ w) 1) * KC.I_sq

lemma slope_eq (L : Line) (i : Bool) :
    slope L i = ((L.τ/2 : K) : KC) + ((L.β/2 : K) : KC) * sign i := by
  ext <;> cases i <;> simp [slope, sign, -KC.ofK_div]
  ring

lemma listen_graph (L : Line) (i : Bool) (z : Sp) :
    listen L.frm i (L.graph z) = slope L i * listen L.frm i z := by
  rw [Line.graph, (ear ..).add, (ear ..).smul, (ear ..).smul,
    KC.smul_def, KC.smul_def, listen_J, slope_eq]
  ring

/-- Twistor center (at unit scale; physical center is often $\ell^{-1}$ times this). -/
def Head.anchor (x : Head) : Zond :=
  (phase x.θ x.post.Z, phase x.θ x.post.ζ)

def Head.coeff (x : Head) : KC :=
  (2 * (x.post.f.sqrt : KC)) * KC.phase x.θ

lemma Head.anchor_fst (x : Head) : x.anchor.1 = spC x.coeff x.post.V := by
  rw [anchor, phase_eq_spC, Post.Z, ← ofK_spC, ← mul_spC, coeff, KC.ofK_mul]
  norm_num
  rw [mul_comm]

variable {x y w z : Head} {R : KS3}

lemma listen_pos (h : x.post.L.frm = R) (i) :
    listen R i x.anchor.1 = x.note i := by
  rw [← h, x.anchor_fst, listen_spC, Post.V, listen_lon, Head.coeff,
    mul_assoc, ← KC.phase_add]
  rfl

lemma listen_mom (h : x.post.L.frm = R) (i) :
    listen R i x.anchor.2 = x.mom i := by
  rw [Head.mom, ← listen_pos h, ← h]
  simp only [Head.anchor, phase_eq_spC, listen_spC, Post.ζ, listen_graph]
  ring

lemma listen_sub {p : ℝ} (hx : x.post.L.frm = y.post.L.frm)
    (h : Price p (x.anchor.1 - y.anchor.1)) (i) :
    Price p (x.note i - y.note i) := by
  rw [← listen_pos hx, ← listen_pos (x := y) rfl, ← (ear ..).sub]
  exact (ear ..).price h

variable {q : KS3} {p : ℝ} {X Y W Z : Zond}

lemma Aligned.scale (h : Aligned p (tilt q.1) X Y W Z)
    {r : ℝ} {t : K} (ht : Price r t) :
    Aligned (r+p) (tilt q.1) (t • X) (t • Y) (t • W) (t • Z) := by
  have a := ht.smul h.1
  have b := ht.smul h.2
  rw [smul_sub, ← free_tilt.smul_right] at a b
  exact ⟨a, b⟩

lemma Aligned.inv (h : Aligned p (tilt q.1) X Y W Z) :
    Aligned p (tilt q⁻¹.1) W Z X Y := by
  constructor
  · apply (price_L (tilt_orth q)).mp
    rw [← tilt_mul, mul_inv_cancel, tilt_one, ← neg_sub]
    exact h.1.neg
  · apply (price_L (tilt_orth q)).mp
    rw [← tilt_mul, mul_inv_cancel, tilt_one, ← neg_sub]
    exact h.2.neg

private lemma chord {a b : KC} (hx : x.post.L.frm = z.post.L.frm)
    (hy : y.post.L.frm = z.post.L.frm)
    (pos : Price p (spC a x.anchor.1 + spC b y.anchor.1 - z.anchor.1))
    (mom : Price p (spC a x.anchor.2 + spC b y.anchor.2 - z.anchor.2)) :
    Chord p a b x y z := by
  constructor
  · intro i
    simpa only [(ear _ _).sub, (ear _ _).add, listen_spC, listen_pos hx,
      listen_pos hy, listen_pos (x := z) rfl] using (ear z.post.L.frm i).price pos
  · intro i
    simpa only [(ear _ _).sub, (ear _ _).add, listen_spC, listen_mom hx,
      listen_mom hy, listen_mom (x := z) rfl] using (ear z.post.L.frm i).price mom

lemma Aligned.chord (h : Aligned p (tilt q.1) x.anchor y.anchor W z.anchor)
    (hx : x.post.L.frm = z.post.L.frm)
    (hy : y.post.L.frm = z.post.L.frm) :
    Chord p (-qb q.1) (qa q.1) x y z := by
  have a := h.inv.1.snd
  have b := h.inv.2.snd
  simp only [Prod.snd_sub, tilt, qb_inv, qa_inv, starRingEnd_self_apply] at a b
  exact Hunt.chord hx hy a b

lemma Aligned.song
    (h : Aligned p (tilt q.1) x.anchor y.anchor w.anchor z.anchor)
    (hx : x.post.L.frm = R) (hy : y.post.L.frm = R)
    (hw : w.post.L.frm = R) (hz : z.post.L.frm = R) :
    Song p (qa q.1) (qb q.1) x y w z :=
  ⟨Hunt.chord (hw.trans hx.symm) (hz.trans hx.symm) h.1.fst h.2.fst,
   Hunt.chord (hw.trans hy.symm) (hz.trans hy.symm) h.1.snd h.2.snd⟩

lemma twX_smul (t : K) (U V : Zond) :
    twX (t • U) (t • V) = (t:KC)^2 * twX U V := by
  change (spIP _ _ - spIP _ _)/2 = _ * ((spIP _ _ - spIP _ _)/2)
  simp only [Prod.smul_fst, Prod.smul_snd, spIP_smul_left, spIP_smul_right]
  ring

lemma note_moment (e : x.post.L = y.post.L) (v : x.post.L.Valid)
    (h : Price p (twX x.anchor y.anchor)) :
    Price p (conj (x.note false) * y.note false - conj (x.note true) * y.note true) := by
  have a : twX x.anchor y.anchor =
      (KC.I * x.post.L.β / 4) *
      (conj (x.note false) * y.note false - conj (x.note true) * y.note true) := by
    change (spIP _ _ - spIP _ _)/2 = _
    have ey : y.post.L.frm = x.post.L.frm := by rw [e]
    simp only [spIP_listen x.post.L.frm, listen_pos (x := x) rfl, listen_pos ey,
      listen_mom (x := x) rfl, listen_mom ey, Head.mom]
    rw [← e]
    simp only [slope_eq, sign, Bool.false_eq_true, ↓reduceIte, map_mul, map_add,
      KC.conj_ofK, KC.conj_I, map_neg]
    simp
    ring
  rw [a] at h
  zprice [v.radius, h]

/-! ## Chirp -/

/-- Quadratic phase about the equatorial ruling line with heading α.
Its gradient gives exactly the desired momentum on that line. -/
def chirp (L : Line) (α : K) (v : Sp) : K :=
  (slope L true * conj (KC.phase α) *
    (conj (listen L.frm true v) * listen L.frm false v)).re / 2

lemma unit (q : KS3) :
    qa q.1 * conj (qa q.1) + qb q.1 * conj (qb q.1) = 1 := by
  rw [KC.mul_conj, KC.mul_conj, ← KC.ofK_add, qa_qb, KC.ofK_one]

lemma chirp_tilt (L : Line) (α : K) (q : KS3) (v : Duo) :
    chirp L α (tilt q.1 v).1 + chirp L α (tilt q.1 v).2 =
      chirp L α v.1 + chirp L α v.2 := by
  unfold chirp
  rw [← add_div, ← add_div, ← KC.add_re, ← KC.add_re, ← mul_add, ← mul_add]
  congr 3
  simp only [tilt, (ear _ _).add, listen_spC, map_add, map_mul, map_neg,
    starRingEnd_self_apply]
  linear_combination
    (conj (listen L.frm true v.1) * listen L.frm false v.1 +
     conj (listen L.frm true v.2) * listen L.frm false v.2) * unit q

private lemma coeff_times (x : Head) :
    slope x.post.L true * conj (KC.phase x.post.α) * conj (x.note true) =
      conj (x.mom false) := by
  have e : slope x.post.L true = conj (slope x.post.L false) := by ext <;> simp [slope]; ring
  rw [e, ← map_mul, ← map_mul, Head.mom, mul_assoc, x.tone]

private lemma coeff_times' (x : Head) :
    slope x.post.L true * conj (KC.phase x.post.α) * x.note false =
      x.mom true := by
  rw [← x.tone, ← mul_assoc, mul_assoc (slope ..), mul_comm (conj _), KC.mul_conj]
  simp [Head.mom]

lemma note_norm (hx : 0 ≤ x.post.f) (i) :
    (x.note i).normSq = 4 * x.post.f := by
  rw [Head.note, KC.normSq_mul, KC.normSq_phase, mul_one, KC.normSq_mul,
    KC.normSq_ofK, K.sq_sqrt hx]
  rw [show (2 : KC) = ((2:K):KC) by norm_num, KC.normSq_ofK]
  norm_num

private lemma chirp_pos (hx : 0 ≤ x.post.f) :
    chirp x.post.L x.post.α x.anchor.1 = x.post.L.τ * x.post.f := by
  rw [chirp, listen_pos (x := x) rfl, listen_pos (x := x) rfl,
    mul_comm (conj (x.note true)), ← mul_assoc, coeff_times', Head.mom,
    mul_assoc, KC.mul_conj, note_norm hx, KC.mul_re]
  simp only [KC.ofK_re, KC.ofK_im, slope]
  simp
  ring

private lemma expand (c a b u v z w : KC) (h : c * conj b = conj z)
    (g : c * a = w) (t : K) :
    (c * (conj (t • b + v) * (t • a + u))).re / 2 =
      (c * (conj v * u)).re / 2 + t^2 * ((c * (conj b * a)).re / 2) +
        t * ((conj z * u + conj w * v)/2).re := by
  have e : c * (conj (t • b + v) * (t • a + u)) =
      c * (conj v * u) + t^2 • (c * (conj b * a)) +
        t • (conj z * u + conj (conj w * v)) := by
    simp only [map_add, KC.smul_def, map_mul, KC.conj_ofK, KC.ofK_pow,
      starRingEnd_self_apply, ← g, ← h]
    ring
  rw [e]
  have d (s : KC) : s / 2 = (2:K)⁻¹ • s := by simp [KC.smul_def]; ring
  rw [d]
  simp only [KC.add_re, KC.smul_re, KC.conj_re]
  ring

lemma chirp_at (hx : 0 ≤ x.post.f) (t : K) (v : Sp) :
    chirp x.post.L x.post.α (t • x.anchor.1 + v) =
      chirp x.post.L x.post.α v + t^2 * (x.post.L.τ * x.post.f) +
        pairZ (t • x.anchor.2) v := by
  rw [← chirp_pos hx, pairZ_smul_left, pairZ_spIP, spIP_listen x.post.L.frm]
  simp only [chirp, (ear _ _).add, (ear _ _).smul,
    listen_pos (x := x) rfl, listen_mom (x := x) rfl]
  exact expand _ _ _ _ _ _ _ (coeff_times x) (coeff_times' x) _

/-! ## Localization of the mixer -/

lemma localize {r : ℝ} {q₀ : KS3} {u v : Duo}
    (h : Price p (tilt q.1 u - v)) (g : Price p (tilt q₀.1 u - v)) (lo : Low r u) :
    Price (p-r) (q.1 - q₀.1) := by
  have a : Price p (tilt (q.1-q₀.1) u) := by
    rw [free_tilt.sub_left]
    simpa using h.sub g
  rw [← KSph.krad_smul_toSph (q.1 - q₀.1)] at a ⊢
  set t : KS3 := KSph.toSph _
  rw [free_tilt.smul_left] at a
  zprice [a, (tilt_orth t).low_iff.mpr lo, KSph.price_iff.mp (KSph.price_zero t)]

lemma Head.low_pos (hx : 0 < x.post.f) (lo : Low p x.post.f) :
    Low (p/2) x.anchor.1 := by
  have h := low_note hx lo false
  rw [← listen_pos (x := x) rfl] at h
  intro b
  apply h
  obtain ⟨r, l, b⟩ := b
  exact ⟨r, l, (ear ..).price b⟩

lemma tilt_mix (θ φ : K) : tilt (kHopf θ φ 0).1 = mixPt θ φ := by
  funext p
  simp [tilt_hopf, phaseOpp]

lemma qa_mix (θ φ : K) : qa (kHopf θ φ 0).1 = (K.cos (θ/2) : KC) := by
  simp [qa_hopf, KC.smul_def]

lemma cos_half {θ : K} (h : θ ∈ Set.Icc 0 K.pi) (cut : mixCut θ ≠ 0) :
    0 ≤ K.cos (θ/2) ∧ Low 0 (K.cos (θ/2)) := by
  have lo : 0 < 1/2 + K.cos θ :=
    lt_of_not_ge (fun g => cut (K.smoothTransition.zero_of_nonpos g))
  have e := K.cos_two_mul (θ/2)
  rw [show 2*(θ/2)=θ by ring] at e
  have s : 1/4 ≤ K.cos (θ/2)^2 := by linarith [K.sin_sq_add_cos_sq (θ/2)]
  refine ⟨?_, by zprice +sign [s]⟩
  have g := K.sin_nonneg_of_nonneg_of_le_pi (x := K.pi/2 + θ/2)
    (by linarith [h.1, h.2]) (by linarith [h.2])
  simpa [K.sin_add] using g

/-! ## Costs along arcs -/

variable {b : ℝ}

lemma trail_inv {Q : K → KS3} (h : Trail b p (fun t => (Q t).1)) :
    Trail b p (fun t => (Q t)⁻¹.1) :=
  (trail_lin free_ofCol ((trail_lin free_qa h).star.pair (trail_lin free_qb h).neg)).congr
    fun _ _ => by
      change ofCol (conj (qa _)) (-qb _) = _
      rw [← qa_inv, ← qb_inv, ofCol_qa_qb]

lemma trail_spin {Q : K → KS3} (h : Trail b 0 (fun t => (Q t).1))
    {v : K → Sp} (hv : Trail b p v) :
    Trail b p (fun t => spin (Q t) (v t)) :=
  (trail_bil free_spMat (trail_lin free_qmat h) hv).mono (by simp)

private lemma trail_half {f : K → K} (h : Trail b p f) :
    Trail b p (fun t => f t/2) := by
  simp only [div_eq_mul_inv]
  exact (h.mul (.const (show Price 0 (2:K)⁻¹ by zprice []))).mono (by simp)

variable {P : K → Post}

private lemma trail_frame (h : Post.Move P b) : Trail b 0 (fun t => (P t).L.frm.1) :=
  ⟨h.arc.1.1.ksph_val, fun _ _ => qprice _, by simpa using h.frm⟩

variable [ElemTheory]

lemma trail_V (h : Post.Move P b) (hb : 0 ≤ b) :
    Trail b 0 (fun t => (P t).V) := by
  refine trail_spin (trail_frame h) (v := fun t => lonSp (P t).α 0) ?_
  have ph : Trail b 0 (fun t => KC.phase ((P t).α/2)) := by
    apply Trail.phase _ hb
    · intro t ht; rw [← sub_div]; zprice [h.angle t ht]
    · simp only [div_eq_mul_inv]; exact h.arc.2.1.mul (.const _)
  apply Trail.pi
  intro i
  norm_num [lonSp]
  fin_cases i
  · simpa using ph.re
  · simpa using ph.im
  · exact Trail.const Price.zero
  · exact Trail.const Price.zero

lemma trail_chirp (h : Post.Move P b) (v : (P 0).L.Valid) (hb : 0 ≤ b)
    {u : K → Sp} (hu : Trail b p u) :
    Trail b (p+p) (fun t => chirp (P t).L (P t).α (u t)) := by
  have e i : Trail b p (fun t => listen (P t).L.frm i (u t)) :=
    trail_lin (free_raw i) (trail_spin (trail_inv (trail_frame h)) hu)
  have s : Trail b 0 (fun t => slope (P t).L true) := by
    simp only [slope_eq, sign, ↓reduceIte]
    have r := Trail.mk' h.arc.1.2.2 v.radius.1 hb (by simpa using h.radius)
    exact (trail_half (Trail.mk' h.arc.1.2.1 v.time hb (by simpa using h.time))).ofK.add
      (((trail_half r).ofK.mul (.const (show Price 0 (-KC.I) by zprice []))).mono (by simp))
  have ph := Trail.phase h.arc.2.1 hb h.angle
  exact (trail_half ((s.mul ph.star).mul ((e true).star.mul (e false))).re).mono (by simp)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hunt
