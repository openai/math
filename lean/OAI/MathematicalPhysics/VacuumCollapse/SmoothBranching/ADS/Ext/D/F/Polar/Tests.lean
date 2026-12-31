module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Polar.Pole

/-!
# Polarization coefficient algebra
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Polar

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-!
## Two polarization tests

Continue the pole calculation (ADS demit, real screen lead).

* Circular polarization at a glider: a reliable cubic coefficient
  for driving any such glider (and back-reacting on the rays).
* Plus and cross at a carrier: the former responds first to **fourth**
  order in inclination. Both coefficients again reliable, giving
  independent control easily with two seeds.

We do the algebra and nondegeneracy here. The actual matrix S being
tested is in `Pole`; its results control the pairing by precisely
these coefficients.
-/

section
namespace Pole
open ZoomCalc Matrix Geo.Meridian EE

variable [Zoom] {ε η : ℝ} {k k' : V} {F e e' u : M}

/-- Axial pitch is significant (even in the frame). -/
structure Signal (ε : ℝ) (k : V) : Prop extends OK ε k where
  pos : 0 < ε
  axial : Low ε (k 2)

theorem Signal.pitch (K : Signal ε k) : Low (2*ε) (beta k) := by
  rw [beta]
  zprice [K.price, K.low, K.axial]

/-- Deviation from null. -/
def defect (k : V) : KC := beta k ^ 2 + a k ^ 2 - 2 * b k

def Basis (u F : M) : Prop := u = F * nullGram * Fᵀ

theorem Basis.raise (f : Basis u F) (k : V) :
    u *ᵥ k = F *ᵥ (nullGram *ᵥ inFrame F k) := by
  rw [show u = _ from f, inFrame, ← mulVec_mulVec, ← mulVec_mulVec]

theorem Basis.defect_eq (f : Basis u F) (ne : inFrame F k 0 ≠ 0) :
    defect (inFrame F k) = (k ⬝ᵥ (u *ᵥ k)) / (inFrame F k 0)^2 := by
  rw [f.raise, dotProduct_mulVec, ← mulVec_transpose]
  change defect _ = (inFrame F k ⬝ᵥ _) / _
  generalize inFrame F k = p at *
  rw [defect, beta, a, b, Matches.gramVec, dotProduct, Fin.sum_univ_four]
  change _ = (_ * -p 1 + _ * -p 0 + _ * p 2 + _ * p 3) / _
  field_simp
  ring

theorem pull (F e B : M) : pair e (F * B * Fᵀ) = pair (read F e) B := by
  rw [pair_eq_trace, pair_eq_trace, read, transpose_mul, transpose_mul, transpose_transpose,
    ← mul_assoc, trace_mul_comm]
  simp only [mul_assoc]

theorem Basis.pull (f : Basis u F) (e e' : M) :
    pair e' (u * e * u) =
      pair (read F e') (nullGram * read F e * nullGram) := by
  rw [show u = _ from f, ← Pole.pull]
  simp only [read, mul_assoc]

theorem price_gram : Price 0 (nullGram : M) := by
  have n : Price 0 (-1 : KC) := Price.one.neg
  intro i j
  fin_cases i <;> fin_cases j <;> first | exact Price.zero | exact n | exact Price.one

theorem price_pair {x y : M} {p q : ℝ} (h : Price p x) (g : Price q y) :
    Price (p + q) (pair x y) :=
  Price.sum fun i _ => Price.sum fun j _ => (h i j).mul (g i j)

theorem price_read {p} (f : Price 0 F) (h : Price p e) : Price p (read F e) :=
  ((Price.matMul (show Price 0 Fᵀ from fun i j => f j i) h).matMul f).mono (by simp)

/-! ## Glider -/

/-- Glider polarization conditions *in frame components*. -/
structure Glance (k : V) (e : M) : Prop where
  ne : k 0 ≠ 0
  cone : defect k = 0
  symm : e.IsSymm
  shade (i) : e i 2 = 0
  transverse : e *ᵥ (nullGram *ᵥ k) = 0
  traceless : pair e nullGram = 0
  null : pair e (nullGram * e * nullGram) = 0

def glint (k : V) (e : M) : KC := -(k 0)⁻¹ * c3 k e

theorem Basis.glance (f : Basis u F) (ne : inFrame F k 0 ≠ 0)
    (cone : k ⬝ᵥ (u *ᵥ k) = 0) (hs : e.IsSymm)
    (shade : e *ᵥ F.col 2 = 0) (ht : e *ᵥ (u *ᵥ k) = 0)
    (hz : pair e u = 0) (hn : pair e (u * e * u) = 0) :
    Glance (inFrame F k) (read F e) where
  ne := ne
  cone := by rw [f.defect_eq ne, cone, zero_div]
  symm := by rw [Matrix.IsSymm, read, transpose_mul, transpose_mul, transpose_transpose, hs.eq, mul_assoc]
  shade i := by
    rw [read, mul_assoc]
    change _ ⬝ᵥ (e *ᵥ F.col 2) = _
    rw [shade, dotProduct_zero]
  transverse := by rw [read, ← mulVec_mulVec, ← f.raise, ← mulVec_mulVec, ht, mulVec_zero]
  traceless := by rw [← Pole.pull, ← (show u = _ from f), hz]
  null := by rw [← f.pull, hn]

namespace Glance

private theorem row (e : M) (i j) :
    ((nullGram : M) * e) i j = ![-e 1 j, -e 0 j, e 2 j, e 3 j] i :=
  congrFun (Matches.gramVec (e.col j)) i

private theorem r0 (e : M) (j) : ((nullGram : M) * e) 0 j = -e 1 j := row e 0 j
private theorem r1 (e : M) (j) : ((nullGram : M) * e) 1 j = -e 0 j := row e 1 j
private theorem r2 (e : M) (j) : ((nullGram : M) * e) 2 j = e 2 j := row e 2 j
private theorem r3 (e : M) (j) : ((nullGram : M) * e) 3 j = e 3 j := row e 3 j

private theorem trace4 (x : M) : x.trace = x 0 0 + x 1 1 + x 2 2 + x 3 3 :=
  Fin.sum_univ_four x.diag

private theorem diagonal (x : M) (i) :
    (x * x) i i = x i 0 * x 0 i + x i 1 * x 1 i + x i 2 * x 2 i + x i 3 * x 3 i :=
  Fin.sum_univ_four (fun j => x i j * x j i)

variable (G : Glance k e)
include G

theorem tilted (i) : e i 1 = a k * e i 3 - b k * e i 0 := by
  have h := congrFun G.transverse i
  rw [Matches.gramVec, mulVec, dotProduct, Fin.sum_univ_four] at h
  change _ * -k 1 + _ * -k 0 + _ * k 2 + _ * k 3 = 0 at h
  rw [G.shade] at h
  apply mul_left_cancel₀ G.ne
  rw [mul_sub, ← mul_assoc, ← mul_assoc, a, b, mul_div_cancel₀ _ G.ne, mul_div_cancel₀ _ G.ne]
  linear_combination -h

theorem endpt : e 3 3 = 2 * e 0 1 := by
  have h := G.traceless
  rw [pair_eq_trace_of_isSymm G.symm, trace_mul_comm, trace4, r0, r1, r2, r3, G.shade,
    G.symm.apply 0 1] at h
  linear_combination h

theorem spin :
    2 * e 0 0 * e 1 1 + 6 * (e 0 1)^2 - 4 * e 0 3 * e 3 1 = 0 := by
  have h := G.null
  rw [pair_eq_trace_of_isSymm G.symm, ← mul_assoc, trace_mul_comm, ← mul_assoc, trace4] at h
  simp only [diagonal, r0, r1, r2, r3, G.shade, neg_zero, zero_mul, mul_zero, add_zero, G.endpt,
    G.symm.apply 0 1, G.symm.apply 0 3, G.symm.apply 3 1] at h
  linear_combination h

theorem b_eq : b k = (beta k ^ 2 + a k ^ 2) / 2 := by
  have h := G.cone
  rw [defect] at h
  linear_combination -h / 2

theorem response : c3 k e = beta k ^ 2 * (e 0 3 - a k * e 0 0) := by
  rw [c3, c2, c1, c0, p3, p2, p1, p0, G.symm.apply 3 1, G.tilted 3,
    G.endpt, G.symm.apply 0 3, G.symm.apply 0 1, G.tilted 0, G.b_eq]
  ring

theorem factor :
    beta k ^ 2 * ((e 0 3 - a k * e 0 0)^2 + beta k ^ 2 * (e 0 0)^2) = 0 := by
  have h := G.spin
  rw [G.tilted 1, G.symm.apply 3 1, G.tilted 3,
    G.endpt, G.symm.apply 0 3, G.symm.apply 0 1, G.tilted 0, G.b_eq] at h
  linear_combination h / 2

theorem detectable (K : Signal ε k) (quiet : Price (80*ε) (glint k e)) :
    Price (4*ε) e := by
  have pitch := K.pitch
  have V := K.toOK.refl (η := 0)
  have pa := V.hor.left
  have pb : Price (-4*ε) (b k) := (V.ratio 1).left
  rw [glint, G.response] at quiet
  have p : Price (75*ε) (e 0 3 - a k * e 0 0) := by
    zprice [quiet, pitch, K.price, K.low]
  have y : Price (73*ε) (e 0 0) := by
    have eq := (mul_eq_zero.mp G.factor).resolve_left (pow_ne_zero _ pitch.ne_zero)
    zprice [p, eq, pitch]
  have x : Price (69*ε) (e 0 3) := by zprice [p, y, pa, K.nn]
  have col1 (i) {r} (hd : Price (r + 4*ε) (e i 3)) (ho : Price (r + 4*ε) (e i 0)) :
      Price r (e i 1) := by
    rw [G.tilted]
    exact ((pa.mul hd).sub (pb.mul ho)).mono (by price [])
  have u : Price (65*ε) (e 0 1) :=
    col1 0 (x.mono (by price [])) (y.mono (by price [K.nn]))
  have d : Price (65*ε) (e 3 3) := by
    rw [G.endpt]
    exact ((Price.ofNat _).mul u).mono (zero_add _).ge
  have m : Price (61*ε) (e 3 1) := by
    apply col1 3 (d.mono (by price []))
    rw [G.symm.apply 0 3]
    exact x.mono (by price [K.nn])
  have row0 (j) : Price (4*ε + 4*ε) (e 0 j) := by
    fin_cases j
    · exact y.mono (by price [K.nn])
    · exact u.mono (by price [K.nn])
    · change Price _ (e 0 2)
      rw [G.shade]; exact Price.zero
    · exact x.mono (by price [K.nn])
  have row3 (j) : Price (4*ε + 4*ε) (e 3 j) := by
    fin_cases j
    · rw [G.symm.apply]; exact row0 3
    · exact m.mono (by price [K.nn])
    · change Price _ (e 3 2)
      rw [G.shade]; exact Price.zero
    · exact d.mono (by price [K.nn])
  intro i j
  have o : Price (4*ε + 4*ε) (e i 0) := by rw [G.symm.apply]; exact row0 i
  have x : Price (4*ε + 4*ε) (e i 3) := by rw [G.symm.apply]; exact row3 i
  fin_cases j
  · exact o.mono (by price [K.nn])
  · exact col1 i x o
  · change Price _ (e i 2)
    rw [G.shade]; exact Price.zero
  · exact x.mono (by price [K.nn])

end Glance

theorem Basis.low (f : Basis u F) (G : Glance k (read F e)) (K : Signal ε k)
    (pf : Price 0 F) (pe : Price (-ε) e)
    (visible : Low ε (pair (star e) (u * e * u))) :
    Low (80*ε) (glint k (read F e)) := by
  intro quiet
  have tiny := G.detectable K quiet.price
  have ps : Price (-ε) (star e) := fun i j => (pe j i).conj
  rw [f.pull] at visible
  have cost := price_pair (price_read pf ps) ((price_gram.mul tiny).mul price_gram)
  have := cost.le visible
  price [this, K.pos]

theorem OK.bright (K : OK ε k) {r} (h : Price r e) :
    Price (r - 13*ε) (glint k e) :=
  (K.low.inv.neg.mul ((K.refl (η := 0)).run3 (.refl h)).left).mono (by price [])

/-! ## Carrier -/

/-- Components of the two screen co-vectors. -/
def ax (k : V) : V := ![0, beta k, 1, 0]

def radial (k : V) : V := ![0, a k, 0, 1]

/-- Plus polarization in frame components. -/
def plus (k : V) : M :=
  vecMulVec (ax k) (ax k) - vecMulVec (radial k) (radial k)

/-- Cross polarization in frame components. -/
def cross (k : V) : M :=
  vecMulVec (ax k) (radial k) + vecMulVec (radial k) (ax k)

/-- Plus numerator. -/
def tilt (k : V) : KC := beta k ^ 2 / 2 - defect k / 4

def major (k : V) : KC := (k 0)⁻¹ * beta k
def minor (k : V) : KC := -(k 0)⁻¹ * tilt k

theorem Signal.major_low (K : Signal ε k) : Low (3*ε) (major k) := by
  rw [major]
  zprice [K.pitch, K.low, K.price]

theorem Signal.minor_low (K : Signal ε k) (h : High (4*ε) (defect k)) :
    Low (5*ε) (minor k) := by
  rw [minor, tilt]
  zprice [K.pitch, K.low, K.price, h]

private theorem chain0 (k : V) (x : M) (hz : x 0 0 = 0)
    (hl : x 0 3 = 0) (hr : x 3 0 = 0) :
    c3 k x = p3 x + a k * p2 x ∧
    c4 k x = p4 x + a k * c3 k x - (b k / 2) * p2 x := by
  have h0 : c0 x = 0 := hz
  have h1 : c1 k x = 0 := by
    rw [c1, p1, hl, hr, h0]
    ring
  have h2 : c2 k x = p2 x := by rw [c2, h1, h0, mul_zero, mul_zero, add_zero, sub_zero]
  exact ⟨by rw [c3, h2, h1, mul_zero, sub_zero], by rw [c4, h2]⟩

theorem plus_left (k : V) (j) : plus k 0 j = 0 := by
  change (0 : KC) * _ - 0 * _ = _
  rw [zero_mul, zero_mul, sub_zero]

theorem plus_right (k : V) (j) : plus k j 0 = 0 := by
  change _ * (0 : KC) - _ * 0 = _
  rw [mul_zero, mul_zero, sub_zero]

theorem cplus (k : V) :
    c3 k (plus k) = 0 ∧ c4 k (plus k) = tilt k := by
  have pl := plus_left k
  have pr := plus_right k
  obtain ⟨h,g⟩ := chain0 k _ (pl _) (pl _) (pr _)
  have m : p2 (plus k) = -1 := by
    rw [p2, pl, pr]
    change (0 : KC) * 0 - 1 * 1 + _ = _
    ring
  have z : c3 k (plus k) = 0 := by
    rw [h, m, p3]
    change -((beta k * 0 - a k * 1 + (0 * beta k - 1 * a k)) / _) + _ = _
    ring
  refine ⟨z, ?_⟩
  rw [g, m, z, tilt, defect, p4]
  change (beta k * beta k - a k * a k) / _ + _ - _ = _
  ring

theorem ccross (k : V) : c3 k (cross k) = -beta k := by
  have pl j : cross k 0 j = 0 := by
    change (0 : KC) * _ + 0 * _ = _
    rw [zero_mul, zero_mul, add_zero]
  have pr j : cross k j 0 = 0 := by
    change _ * (0 : KC) + _ * 0 = _
    rw [mul_zero, mul_zero, add_zero]
  rw [(chain0 k _ (pl _) (pl _) (pr _)).1, p2, pl, pr, p3]
  change -((beta k * 1 + a k * 0 + (0 * a k + 1 * beta k)) / _) +
    a k * (0 * 1 + 1 * 0 + _) = _
  ring

theorem Both.eyes (K : Both η ε k k') :
    Couple η (-8*ε) (plus k) (plus k') ∧ Couple η (-8*ε) (cross k) (cross k') := by
  have h : Couple η (-4*ε) (1 : KC) 1 := Couple.one.mono (by price [K.nn])
  have z : Couple η (-4*ε) (Pole.ax k) (Pole.ax k') := by
    refine Couple.pi fun i => ?_
    fin_cases i
    · exact Couple.zero
    · exact K.ax
    · exact h
    · exact Couple.zero
  have x : Couple η (-4*ε) (radial k) (radial k') := by
    refine Couple.pi fun i => ?_
    fin_cases i
    · exact Couple.zero
    · exact K.hor
    · exact Couple.zero
    · exact h
  rw [show -8*ε = -4*ε + -4*ε by ring]
  constructor
  · exact Couple.mat fun i j => ((z.apply i).mul (z.apply j)).sub ((x.apply i).mul (x.apply j))
  · exact Couple.mat fun i j => ((z.apply i).mul (x.apply j)).add ((x.apply i).mul (z.apply j))

theorem OK.eyes (K : OK ε k) :
    Price (-21*ε) (major k) ∧ Price (-25*ε) (minor k) := by
  have V := K.refl (η := 0)
  constructor
  · exact (K.low.inv.mul V.ax.left).mono (by price [K.nn])
  · rw [minor, ← (cplus k).2]
    exact (K.low.inv.neg.mul (V.run4 V.eyes.1).left).mono (by price [])

variable {E g : M} {Q : V}

/-- Carrier uses the reverse null frame and possibly another normalization
of the target frequency. -/
structure Eyes (F E g : M) (k Q : V) : Prop where
  basis : Fᵀ * g * F = nullGram
  z : Pit.screen E 0 = F.col 2
  x : Pit.screen E 1 = F.col 3
  turn : ∃ t : KC, t ≠ 0 ∧ Pit.back E = t • F.col 0
  scale : ∃ s : KC, s ≠ 0 ∧ Q = s • k

theorem slot (F : M) (k : V) (i) : k ⬝ᵥ F.col i = inFrame F k i :=
  dotProduct_comm _ _

namespace Eyes
variable (A : Eyes F E g k Q)
include A

theorem wing {i j} (ei : Pit.screen E i = F.col j) :
    Pit.wing E Q i =
      F.col j - (inFrame F k j / inFrame F k 0) • F.col 0 := by
  obtain ⟨t, ht, et⟩ := A.turn
  obtain ⟨s, hs, es⟩ := A.scale
  rw [Pit.wing, Pit.pitch, Pit.gain, ei, et, es, smul_dotProduct, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, slot, slot,
    mul_div_mul_left _ _ hs, mul_comm t, ← div_div, smul_smul, div_mul_cancel₀ _ ht]

private theorem cocol {i j} (ei : Pit.screen E i = F.col j) :
    inFrame F (Pit.co g E Q i) =
      (nullGram : M).col j - (inFrame F k j / inFrame F k 0) • (nullGram : M).col 0 := by
  rw [inFrame, Pit.co, A.wing ei, mulVec_mulVec, mulVec_sub, mulVec_smul, ← A.basis]
  rfl

theorem wing_z : Pit.wing E Q 0 = F.col 2 - beta (inFrame F k) • F.col 0 :=
  A.wing A.z

theorem wing_x : Pit.wing E Q 1 = F.col 3 - a (inFrame F k) • F.col 0 :=
  A.wing A.x

omit A in
private theorem zero (r : KC) : 0 - r * 0 = 0 := by simp

omit A in
private theorem one (r : KC) : 1 - r * 0 = 1 := by simp

omit A in
private theorem neg (r : KC) : 0 - r * -1 = r := by simp

theorem co_z : inFrame F (Pit.co g E Q 0) = ax (inFrame F k) := by
  rw [A.cocol A.z]
  funext i
  fin_cases i
  · exact zero _
  · exact neg _
  · exact one _
  · exact zero _

theorem co_x : inFrame F (Pit.co g E Q 1) = radial (inFrame F k) := by
  rw [A.cocol A.x]
  funext i
  fin_cases i
  · exact zero _
  · exact neg _
  · exact zero _
  · exact one _

omit A in
private theorem tensor (F : M) (x y : V) :
    Fᵀ * vecMulVec x y * F = vecMulVec (inFrame F x) (inFrame F y) := by
  rw [mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose]
  rfl

theorem look_plus : read F (Pit.pol g E Q 0) = plus (inFrame F k) := by
  rw [Pit.pol, SW.pols, ite_eq_left rfl, read, mul_sub, sub_mul, tensor, tensor, A.co_z, A.co_x, plus]

theorem look_cross : read F (Pit.pol g E Q 1) = cross (inFrame F k) := by
  rw [Pit.pol, SW.pols, ite_eq_right (by decide), read]
  change Fᵀ * (vecMulVec _ _ + vecMulVec _ _) * F = _
  rw [mul_add, add_mul, tensor, tensor, A.co_z, A.co_x, cross]

theorem cost (K : OK ε (inFrame F k)) (f : Price 0 F) (pg : Price 0 g) (i) :
    Price (-8*ε) (Pit.pol g E Q i) := by
  have V := K.refl (η := 0)
  have col (j) : Price 0 (F.col j) := fun i => f i j
  have sub {r : KC} (j) (h : Price (-4*ε) r) : Price (-4*ε) (F.col j - r • F.col 0) :=
    ((col j).mono (by price [K.nn])).sub ((h.smul (col 0)).mono (add_zero _).ge)
  have co (j) : Price (-4*ε) (Pit.co g E Q j) := by
    refine (pg.mulVec (show Price (-4*ε) (Pit.wing E Q j) from ?_)).mono (zero_add _).ge
    fin_cases j
    · exact A.wing_z.symm ▸ sub 2 V.ax.left
    · exact A.wing_x.symm ▸ sub 3 V.hor.left
  rw [show -8*ε = -4*ε + -4*ε by ring]
  intro j l
  fin_cases i
  · exact ((co 0 j).mul (co 0 l)).sub ((co 1 j).mul (co 1 l))
  · exact ((co 0 j).mul (co 1 l)).add ((co 1 j).mul (co 0 l))

end Eyes

variable {ι : Type} [Fintype ι] {D : ℝ} {d s r : KC} {P : ι → V}

namespace Paid

variable (H : Paid η D d P F s r)

include H

theorem eyes (gap : 4*ε < D) (A : Eyes F E g k Q) (K : Both η ε (inFrame F k) k') :
    Couple η (-31*ε) (pair (Pit.pol g E Q 1) (S d P k)) (s * major k') ∧
    Couple η (-31*ε) (pair (Pit.pol g E Q 0) (S d P k) / d) (r * minor k') := by
  rw [show -31*ε = -8*ε - 23*ε by ring]
  constructor
  · rw [major, ← neg_mul_neg (k' 0)⁻¹, ← ccross]
    exact H.cubic gap K (A.look_cross.symm ▸ K.eyes.2)
  · rw [minor, ← (cplus k').2]
    exact H.quartic gap K (A.look_plus.symm ▸ K.eyes.1)
      (A.look_plus.symm ▸ (cplus (inFrame F k)).1)

omit H in
theorem price_step (hD : 0 ≤ D) {t : KC} (h : Price D t) :
    Price 0 (N t) ∧ Price D (N t - Pi.single 0 1) := by
  have f : Price D (N t - Pi.single 0 1) := by
    have l : Low 0 (2 : KC) := by zprice []
    intro i
    rw [Pi.sub_apply, Pi.single_apply]
    fin_cases i
    · rw [ite_eq_left (by decide)]
      change Price D ((1 : KC) - 1)
      rw [sub_self]
      exact Price.zero
    all_goals rw [ite_eq_right (by decide), sub_zero]
    · exact ((h.pow 2).div l).mono (by price [hD])
    · exact Price.zero
    · exact h.neg
  have o : Price 0 (Pi.single 0 1 : V) := by
    intro i
    rw [Pi.single_apply]
    split
    · exact Price.one
    · exact Price.zero
  exact ⟨sub_add_cancel (N t) (Pi.single 0 1) ▸ (f.mono hD).add o, f⟩

theorem each (A : Eyes F E g k Q) (K : OK ε (inFrame F k)) (i) :
    Price (D - 8*ε) (pair (Pit.pol g E Q 0) (vecMulVec (P i) (P i))) := by
  obtain ⟨L, t, G, shape⟩ := H
  rw [measured (shape i), A.look_plus, num]
  obtain ⟨pn, step⟩ := price_step (G.pos.le.trans G.room) (G.small i)
  let e := plus (inFrame F k)
  have pe : Price (-8*ε) e := ((K.refl (η := 0)).eyes.1.left)
  have z : e *ᵥ (Pi.single 0 1) = 0 := by
    funext j
    rw [mulVec, dotProduct_single, mul_one]
    exact plus_right _ _
  have g := pe.mulVec step
  rw [mulVec_sub, z, sub_zero] at g
  have f : Price (0 + (-8*ε + D)) (N (t i) ⬝ᵥ (e *ᵥ N (t i))) :=
    Price.sum fun j _ => (pn j).mul (g j)
  exact (((G.mass i).price.pow 2).mul f).mono (by price [])

end Paid

theorem Paid.circular {Φ : KC} {F' : M} {p : ℝ}
    (H : Paid η D d P F s r) (gap : 4*ε < D)
    (K : Both η ε (inFrame F k) k')
    (f : Couple η 0 F F') (h : Price p e') (ph : Price 0 Φ)
    (he : Couple η p e (Φ • e')) :
    Couple η (p - 23*ε) (pair e (S d P k)) (s * (Φ * glint k' (read F' e'))) := by
  let S₀ := S d P k
  have cost := Couple.refl (η := η) (H.cost gap K.left f.left)
  have near : Couple η (p - 23*ε) (pair e S₀) (pair (Φ • e') S₀) := by
    rw [show p - 23*ε = p + -23*ε by ring]
    exact Couple.sum fun i _ => Couple.sum fun j _ => (he.entry i j).mul (cost.entry i j)
  apply near.trans
  rw [smul_pair, mul_left_comm s]
  exact ((Couple.refl ph).mul (H.cubic gap K ((f.transpose.matMul (.refl h)).matMul f))).mono
    (by price [])

end Pole
end

/-!
## Frame optics in a close metric

Accessing the complex pole calculation from pocket coordinates over the
real symbolic field. We also price angle separation from the hard direction
and give tests for the pay premise.
-/

open ZoomCalc Geo Geo.Meridian Matrix

variable [Zoom] {ε η : ℝ}

/-- Complexification. -/
def cv (x : Vec K) : Pole.V := KC.ofK ∘ x

def cm (x : Mat K) : Pole.M := x.map KC.ofK

def outer (x : Vec K) : Pole.M := vecMulVec (cv x) (cv x)

def frameC (g : Mat K) : Pole.M := cm (Geo.frame g true)

def refC (g : Mat K) (k : Vec K) : Pole.V :=
  Pole.inFrame (frameC g) (cv k)

theorem dot_cv (x y : Vec K) : cv x ⬝ᵥ cv y = (↑(x ⬝ᵥ y) : KC) :=
  ((algebraMap K KC).map_dotProduct x y).symm

theorem mv_cm (u : Mat K) (x : Vec K) : cm u *ᵥ cv x = cv (u *ᵥ x) :=
  funext fun _ => dot_cv _ x

theorem mm_cm (u v : Mat K) : cm u * cm v = cm (u * v) := by
  ext1 i j
  exact dot_cv _ _

theorem refC_eq (g : Mat K) (k : Vec K) (i) :
    refC g k i = (↑(k ⬝ᵥ (Geo.frame g true).col i) : KC) := by
  rw [dotProduct_comm]
  exact dot_cv _ _

theorem cv_smul (a : K) (x : Vec K) : cv (a • x) = (a : KC) • cv x :=
  funext fun _ => KC.ofK_mul ..

theorem Couple.cv {x y : Vec K} (h : Couple η ε x y) :
    Couple η ε (cv x) (cv y) :=
  Couple.pi fun i => (h.apply i).ofK

theorem price_cm {x : Mat K} (h : Price ε x) :
    Price ε (cm x) := fun i j => (h i j).ofK

theorem price_outer {x : Vec K} (h : Price 0 x) : Price 0 (outer x) :=
  fun i j => ((h i).ofK.mul (h j).ofK).mono (by simp)

/-- Frame geometry at price 0. -/
structure Lens (g : Mat K) : Prop where
  close : Meridian.Close g
  metric : Price 0 g
  inverse : Price 0 g⁻¹

/-- A target satisfying the requirements for pole evaluation. -/
structure Sight (ε : ℝ) (g : Mat K) (k : Vec K) : Prop where
  pos : 0 < ε
  price : Price (-ε) k
  meridian : Low ε (k ⬝ᵥ forward g true 0)
  axial : Low ε (k 1)

variable [Geo.MeridianTheory] {g : Mat K} {k p : Vec K}

namespace Lens
variable (f : Lens g)
include f

theorem ok (d) : IsFrame g d := MeridianTheory.isFrame f.close d

theorem frame_cost : Price 0 (frameC g) := price_cm (f.ok true).price

theorem basis : Pole.Basis (cm g⁻¹) (frameC g) := by
  have t := (Pit.gram_frame f.close true).table
  change cm ((Geo.frame g true)ᵀ) * cm g * cm (Geo.frame g true) = _ at t
  rw [mm_cm, mm_cm, (f.ok true).basis] at t
  rw [Pole.Basis, (f.ok true).g_inv, ← mm_cm, ← mm_cm, t]
  rfl

theorem ray_cost (d) : Price 0 (forward g d 0) :=
  fun i => (f.ok d).price i 0

theorem entry (d i j) :
    (Geo.frame g d).col i ⬝ᵥ (g *ᵥ (Geo.frame g d).col j) =
      nullGram i j := by
  rw [← (f.ok d).basis, mul_assoc]
  rfl

theorem ez_low : Low 0 (root (g 1 1))⁻¹ := by
  have h := f.entry true 2 2
  rw [Geo.frame_axial, smul_dotProduct, smul_eq_mul] at h
  have c : Price 0 ((Geo.frame g true).col 2) :=
    fun i => (f.ok true).price i 2
  rw [← Geo.frame_axial g true] at h
  rw [single_dotProduct] at h
  change _ = 1 at h
  zprice [h, c, f.metric]

theorem turn : ExactPrice 0 (normT g ^ 2 / 2) := by
  let t := normT g ^ 2 / 2
  let z := forward g true 0
  have c := f.ray_cost false
  have d : Price 0 ((Geo.frame g true).col 1) :=
    fun i => (f.ok true).price i 1
  have lower : Low 0 z := by
    have h : z ⬝ᵥ (g *ᵥ (Geo.frame g true).col 1) = -1 := f.entry true 0 1
    zprice [h, d, f.metric]
  have upper : Price 0 z := f.ray_cost true
  have pr : Price 0 (t • z) := fun i => (f.ok false).price i 1
  have r : t • z ⬝ᵥ (g *ᵥ forward g false 0) = -1 := f.entry false 1 0
  change ExactPrice 0 t
  zprice [pr, lower, upper, c, r, f.metric]

theorem from_gain (h : Low ε (k ⬝ᵥ Meridian.counter g false)) :
    Low ε (k ⬝ᵥ forward g true 0) := by
  change Low ε (k ⬝ᵥ ((normT g ^ 2/2) • forward g true 0)) at h
  rw [dotProduct_smul, smul_eq_mul] at h
  zprice [h, f.turn]

theorem eyes {Q : Vec K} {r : K} (nz : r ≠ 0) (eq : k = r • Q) :
    Pole.Eyes (frameC g) (cm (Geo.frame g false)) (cm g) (cv k) (cv Q) where
  basis := (Pit.gram_frame f.close true).table
  z := by
    change cv ((Geo.frame g false).col 2) = cv ((Geo.frame g true).col 2)
    rw [frame_axial, frame_axial]
  x := by
    change cv ((Geo.frame g false).col 3) = cv ((Geo.frame g true).col 3)
    have E (d) : (Geo.frame g d).col 3 = Meridian.ex g := rfl
    rw [E, E]
  turn := by
    have e₁ : Pit.back (cm (Geo.frame g false)) = cv ((Geo.frame g false).col 1) := rfl
    have e₂ : (frameC g).col 0 = cv ((Geo.frame g true).col 0) := rfl
    rw [e₁, e₂]
    exact ⟨_, f.turn.ofK.low.ne_zero, cv_smul _ (forward g true 0)⟩
  scale := by
    have h : (r : KC) ≠ 0 := by zprice [nz]
    refine ⟨_, inv_ne_zero h, ?_⟩
    rw [eq, cv_smul, inv_smul_smul₀ h]

end Lens

theorem Sight.signal (h : Sight ε g k) (f : Lens g) :
    Pole.Signal ε (refC g k) where
  pos := h.pos
  nn := h.pos.le
  price := by
    have hc : Price (-ε) (cv k) := fun i => (h.price i).ofK
    rw [refC, Pole.inFrame]
    zprice [f.frame_cost, hc]
  low := by rw [refC_eq]; exact h.meridian.ofK
  axial := by
    rw [refC_eq, frame_axial, dotProduct_smul, dotProduct_single, smul_eq_mul, mul_one]
    exact ((f.ez_low.mul h.axial).mono (by simp)).ofK

omit [MeridianTheory] in
theorem Sight.both {g' k'}
    (h : Sight ε g k) (h' : Sight ε g' k')
    (fc : Couple η 0 (frameC g) (frameC g'))
    (kc : Couple η (-ε) k k') :
    Pole.Both η ε (refC g k) (refC g' k') where
  nn := h.pos.le
  cost := (fc.transpose.mulVec kc.cv).mono (zero_add _).ge
  low := by rw [refC_eq]; exact h.meridian.ofK
  low' := by rw [refC_eq]; exact h'.meridian.ofK

/-- Hard ray (p covariant). -/
structure Ray (q : ℝ) (g : Mat K) (p : Vec K) : Prop where
  cone : p ⬝ᵥ (g⁻¹ *ᵥ p) = 0
  points : ∃ t : K, ExactPrice 0 t ∧
    Price q (g⁻¹ *ᵥ p - t • forward g true 0)

namespace Ray
variable {q : ℝ}

theorem price (h : Ray q g p) (f : Lens g) (hq : 0 ≤ q) :
    Price 0 (g⁻¹ *ᵥ p) := by
  obtain ⟨_,t,near⟩ := h.points
  zprice [t, near, f.ray_cost true, hq]

omit [MeridianTheory] in
theorem separated (h : Ray q g p) (s : Sight ε g k) (hq : 2 * ε < q) :
    Low ε (k ⬝ᵥ (g⁻¹ *ᵥ p)) := by
  obtain ⟨t,e,near⟩ := h.points
  have eq := dotProduct_sub k (g⁻¹ *ᵥ p) (t • forward g true 0)
  rw [dotProduct_smul, smul_eq_mul] at eq
  zprice [s.price, e, s.meridian, eq, near, hq]

theorem of_heading (f : Lens g) {t : K} (te : ExactPrice 0 t)
    (near : Price q (p - heading g true 0))
    (cone : p ⬝ᵥ (g⁻¹ *ᵥ p) = 0) :
    Ray q g (t • p) where
  cone := by rw [mulVec_smul, smul_dotProduct, dotProduct_smul, cone, smul_zero, smul_zero]
  points := by
    refine ⟨-t, by zprice [te], ?_⟩
    have h := f.inverse.mulVec near
    have e := MeridianTheory.isDirection f.close true (q := 0) (by norm_num)
    rw [mulVec_sub, e.dual] at h
    rw [mulVec_smul, neg_smul, ← smul_neg, ← smul_sub]
    exact (te.price.smul h).mono (by simp)

theorem cone_frame (h : Ray q g p) (f : Lens g) :
    refC g p ⬝ᵥ (nullGram *ᵥ refC g p) = 0 := by
  have e : cv p ⬝ᵥ (cm g⁻¹ *ᵥ cv p) = 0 := by
    rw [mv_cm, dot_cv, h.cone, KC.ofK_zero]
  rw [f.basis.raise, dotProduct_mulVec, ← mulVec_transpose] at e
  exact e

end Ray

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Polar
