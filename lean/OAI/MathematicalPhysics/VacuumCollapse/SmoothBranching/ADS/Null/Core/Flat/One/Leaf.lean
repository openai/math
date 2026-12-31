module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core.Common
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core.Flat.Harmonic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APISlotsCuts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VPrice

/-!
# Frozen monomials and leaf geometry

We decompose the frozen interactions into terms using a single
tone in each input ("monomials"). On those we have exact frequency
conservation including shifts from the weights. Here we express
the interaction as a contraction of the symbols, using the calculation
of the pre-kernel on tones from `Common`.

We write the cubic vertex in the form `row` and the correction as
`corr` (with cutoffs on the high states already in `Leaf.u`).
The results include:

* coefficient and support formulas for contributing monomials;
* sum expansions;
* vanishing for a coarse frequency mismatch in the raw cubic.

In the second half of this file we study the geometry of a leaf:
the mapping of its frequencies to the frozen head, relation of
wave modulation and proximity to the root, and identities that
will be used to control angles.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core.Flat.One

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Ultra.Auction Ultra.VPrice

open Action Micro Ultra RM
open scoped Real Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

/-! ## A leaf and its state -/

/-- An individual leaf in a monomial. -/
structure Leaf where
  A : Ledger
  n : Note

namespace Leaf

abbrev p (a : Leaf) := a.A.p
abbrev j (a : Leaf) := a.n.1
abbrev x (a : Leaf) := a.A.x a.n
def clip (a : Leaf) : Clip := by
  classical
  exact Pi.single a.n a.x

structure Good (a : Leaf) : Prop where
  pos : 0 < a.p
  mem : a.n ∈ a.A.page

abbrev z (a : Leaf) (H : Head) := H.zeta a.j

def fast (a : Leaf) (H : Head) : ℝ := 1 - bumpLow (64 * (-a.z H 0) / a.p)

def u [KitSym] (a : Leaf) (H : Head) : Body :=
  a.x • bandFactor a.p (a.z H) • seed H (a.z H) a.n.2

theorem band_ne [KitSym] {a : Leaf} {H : Head} (h : a.u H ≠ 0) :
    bandFactor a.p (a.z H) ≠ 0 :=
  fun hz => h (by rw [u, hz, zero_smul, smul_zero])

end Leaf

lemma band_neg (p : ℝ) (ξ : V 4) : bandFactor p (-ξ) = bandFactor p ξ := by
  simp only [bandFactor, rad_neg]

lemma band_size [CutAPI] {p : ℝ} (hp : 0 < p) {ξ : V 4} (h : bandFactor p ξ ≠ 0) :
    rad ξ ∈ Set.Icc (p / 2) (2 * p) := by
  have hh := bumpBand_support hp h
  rw [abs_of_nonneg (rad_nonneg _)] at hh
  exact ⟨hh.1.le, hh.2.le⟩

lemma band_wide [CutAPI] {p : ℝ} (hp : 0 < p) {ξ : V 4} (h : bandFactor p ξ ≠ 0) :
    wideRing (p⁻¹ • ξ) = 1 := by
  obtain ⟨h₁, h₂⟩ := band_size hp h
  apply wideRing_one_scale hp
  exact ⟨by linarith, by linarith⟩

lemma band_modes [CutAPI] {p : ℝ} (hp : 0 < p) {H : Head} (hh : H.Spherical)
    {j : Λ 4} (h : bandFactor p (H.zeta j) ≠ 0) : j ∈ modes p :=
  hh.to_modes ((band_size hp h).2.trans (by linarith))

lemma zeta_add (H : Head) (i j : Λ 4) : H.zeta (i + j) = H.zeta i + H.zeta j := by
  simp only [Head.zeta, freq_add, Matrix.mulVec_add]

lemma zeta_neg (H : Head) (j : Λ 4) : H.zeta (-j) = - H.zeta j := by
  simp only [Head.zeta, freq_neg, Matrix.mulVec_neg]

/-! ## Single tones -/

def tone {E : Type} [SMul ℂ E] (i : Λ 4) (u : E) (X : V 4) := osc i X • u

lemma hears_tone (i j : Λ 4) (u v : Body) :
    hears (tone i u) (tone j v) = if i + j = 0 then u ⬝ᵥ v else 0 := by
  rw [hears, ← hintegral_tone]
  simp only [tone, osc_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, mul_assoc,
    mul_left_comm]

lemma cubic_tone (H : Head) (p q r : ℝ) (l i j k : Λ 4) (x y z : Display) :
    cubic H (osc l) p q r (tone i x) (tone j y) (tone k z) =
      if i + (l + j + k) = 0 then wheel H p q r x y z else 0 := by
  rw [cubic, ← hintegral_tone]
  apply congrArg
  funext X
  simp only [tone, osc_add, (wheel_lin₁ ..).map_smul, (wheel_lin₂ ..).map_smul,
    (wheel_lin₃ ..).map_smul, smul_eq_mul]
  ring

lemma listen_tone {J : Type} (H : Head) (p : ℝ) (T : TorSel J)
    (j : Λ 4) (hz : j ∉ modes p → T (H.zeta j) = 0) (u : Body) :
    listen H p T (tone j u) = tone j (T (H.zeta j) *ᵥ u) := by
  have ht (k) : (fun i => analyze (fun Y => tone j u Y i) k) =
      if j = k then u else 0 := by
    funext i
    simp only [tone, Pi.smul_apply, smul_eq_mul, analyze_tone]
    split <;> rfl
  funext X
  simp only [listen, ht]
  rw [Finset.sum_eq_single j]
  · rw [ite_eq_left rfl, tone]
  · intro i _ h
    rw [ite_eq_right (Ne.symm h), Matrix.mulVec_zero, smul_zero]
  · intro h
    rw [hz h, Matrix.zero_mulVec, smul_zero]

section
variable [KitSym] (H : Head)

/-- Show both state and connection for a mode. -/
def shine (p : ℝ) (ξ : V 4) (u : Body) : Display :=
  Sum.elim u (p • (symConn H.q H.e ξ *ᵥ u))

lemma shine_zero (p ξ) : shine H p ξ 0 = 0 := by
  simp only [shine, Matrix.mulVec_zero, smul_zero]
  funext i
  cases i <;> rfl

def gleam (a : Leaf) : Display :=
  shine H a.p (a.z H) (a.u H)

namespace Leaf.Good
variable {a : Leaf}

lemma sound_tone {J : Type} (h : a.Good) (T : TorSel J) :
    sound H a.p T a.clip =
      tone a.j (a.x • (T (a.z H) *ᵥ seed H (a.z H) a.n.2)) := by
  classical
  funext X
  rw [sound, Finset.sum_eq_single_of_mem a.n (show a.n ∈ notes a.p from h.mem)]
  · rw [clip, Pi.single_eq_same]
    rfl
  intro b _ hne
  simp only [clip, Pi.single_eq_of_ne hne, zero_smul, smul_zero]

lemma fast_tone (h : a.Good) :
    sound H a.p (fastSel a.p) a.clip = tone a.j (a.fast H • a.u H) := by
  rw [h.sound_tone, fastSel, stateSel]
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [smul_comm a.x]
  rfl

lemma k_tone (h : a.Good) :
    sound H a.p (kSel H a.p) a.clip = tone a.j (symK H.q H.e (a.z H) *ᵥ a.u H) := by
  rw [h.sound_tone, kSel]
  simp only [u, Matrix.smul_mulVec, Matrix.mulVec_smul]

lemma plain_tone (h : a.Good) :
    plain H a.p a.clip = tone a.j (gleam H a) := by
  rw [plain, h.sound_tone, h.sound_tone, stateSel, connSel]
  simp only [gleam, shine, u, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul]
  rw [smul_comm (bandFactor ..) a.p, smul_comm a.x a.p]
  funext X i
  cases i <;> rfl

end Leaf.Good

/-! ## The raw cubic row -/

/-- One leg at `ζ`. -/
def leg (ζ : V 4) (z u v : Body) :=
  legTest H.q H.e (symConn H.q H.e ζ *ᵥ z) u v

/-- Cubic coefficient as a row testing the state z at −ξ. -/
def row (ξ : V 4) (a b : Leaf) (z : Body) :=
  (leg H (-ξ) z (a.u H) (b.u H) +
    leg H (a.z H) (a.u H) (b.u H) z +
    leg H (b.z H) (b.u H) z (a.u H)) / 2

lemma turn_shine {p : ℝ} (hp : 0 < p) (ζ : V 4) (z : Body) (x y : Display) :
    turn H p (shine H p ζ z) x y = leg H ζ z (state x) (state y) := by
  rw [turn]
  change legTest _ _ (_ • p • _) _ _ = _
  rw [inv_smul_smul₀ hp.ne']
  rfl

lemma wheel_row {k : ℝ} (hk : 0 < k) (ξ : V 4)
    {a b : Leaf} (ha : a.Good) (hb : b.Good) (z : Body) :
    wheel H k a.p b.p (shine H k (-ξ) z) (gleam H a) (gleam H b) = row H ξ a b z := by
  rw [wheel, gleam, gleam, turn_shine H hk, turn_shine H ha.pos, turn_shine H hb.pos]
  rfl

lemma row_ne {H : Head} {ξ : V 4} {a b : Leaf} {z : Body}
    (h : row H ξ a b z ≠ 0) : z ≠ 0 ∧ a.u H ≠ 0 ∧ b.u H ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> intro hn <;> apply h <;> simp [row, leg, hn, legTest]

/-! ## The correction -/

variable [TieSym]

/-- High density, in one ordering. `fast` cutoffs included; high
wide-ring is redundant due to band support. -/
def density (a b : Leaf) : ℂ :=
  (b.fast H • b.u H) ⬝ᵥ (rayGram H.q H.e (a.z H) *ᵥ (a.fast H • a.u H))

def halfCorr (α : ℝ) (ξ : V 4) (a b : Leaf) : Body :=
  density H a b • response H.q H.e α ξ (a.z H)

def corr (α : ℝ) (ξ : V 4) (a b : Leaf) : Body :=
  (2 : ℂ)⁻¹ • (halfCorr H α ξ a b + halfCorr H α ξ b a)

lemma corr_ne {H : Head} {α : ℝ} {ξ : V 4} {a b : Leaf} (h : corr H α ξ a b ≠ 0) :
    a.u H ≠ 0 ∧ b.u H ≠ 0 := by
  constructor <;> intro hn <;> apply h <;> simp [corr, halfCorr, density, hn]

end

def aperture (e : Event) : ℝ := e.tile.aperture e.k

def exchange (l : Λ 4) (a b : Leaf) := l + a.j + b.j
def freqX (H : Head) (l : Λ 4) (a b : Leaf) := H.zeta (exchange l a b)

lemma exchange_comm (l : Λ 4) (a b : Leaf) : exchange l b a = exchange l a b :=
  add_right_comm ..

section
variable [Request] [Design] [Moment]

/-- Scalar switch in front of the correction in `pre`:
ties restriction and exchange wide-ring. -/
def gate (e : Event) (ξ : V 4) (a b : Leaf) : ℝ := by
  classical
  exact if e.tile.Ties e.k a.p b.p then wideRing (e.k⁻¹ • ξ) else 0

lemma gate_mem (e ξ a b) : gate e ξ a b ∈ Set.Icc (0 : ℝ) 1 := by
  rw [gate]
  split
  · exact wideRing_mem _
  · exact ⟨le_rfl, zero_le_one⟩

lemma gate_ties {e : Event} {ξ : V 4} {a b : Leaf} (h : gate e ξ a b ≠ 0) :
    e.tile.Ties e.k a.p b.p := by
  contrapose! h
  rw [gate, ite_eq_right h]

variable [KitSym] [TieSym] [CutAPI] {H : Head} {a b : Leaf}

omit [Request] [Design] [Moment] in
lemma pre_piece (hh : H.Spherical) {e : Event} (hk : 0 < e.k)
    (ha : a.Good) (hb : b.Good) (l : Λ 4) (X : V 4) :
    preTerm H e (osc l) a.p b.p a.clip b.clip X =
      osc (exchange l a b) X • wideRing (e.k⁻¹ • freqX H l a b) •
        halfCorr H (aperture e) (freqX H l a b) a b := by
  rw [hh.preTerm_tone hk ha.pos (l := l) (c := 1) (fun Y => (mul_one _).symm)
    (fun Z => congrFun (ha.fast_tone H) Z)
    (fun Y => congrFun (hb.fast_tone H) Y), one_smul, lowCoef]
  rw [smul_comm (_ ⬝ᵥ _) (wideRing _)]
  by_cases h : a.u H = 0
  · simp [h, halfCorr, density]
  · rw [band_wide ha.pos (Leaf.band_ne h), one_smul]
    rfl

lemma pre_tone (hh : H.Spherical) {e : Event} (hk : 0 < e.k)
    (ha : a.Good) (hb : b.Good) (l : Λ 4) :
    pre H e (osc l) a.p b.p a.clip b.clip = tone (exchange l a b)
      (gate e (freqX H l a b) a b • corr H (aperture e) (freqX H l a b) a b) := by
  funext X
  rw [pre, gate, tone]
  split
  · rw [Pi.smul_apply, Pi.add_apply, pre_piece hh hk ha hb, pre_piece hh hk hb ha, corr]
    simp only [freqX, exchange_comm l a b, ← smul_add]
    rw [smul_comm (2 : ℂ)⁻¹, smul_comm (2 : ℂ)⁻¹]
  · rw [zero_smul, smul_zero]
    rfl

def span (e : Event) (ξ : V 4) (a b : Leaf) : ℝ :=
  bandFactor e.k ξ * gate e ξ a b

def echo (H : Head) (e : Event) (ξ : V 4) (a b : Leaf) : Display :=
  span e ξ a b • shine H e.k ξ (corr H (aperture e) ξ a b)

lemma tied_tone (hh : H.Spherical) {e : Event} (hk : 0 < e.k)
    (ha : a.Good) (hb : b.Good) (l : Λ 4) :
    tied H e (osc l) a.p b.p a.clip b.clip =
      tone (exchange l a b) (echo H e (freqX H l a b) a b) := by
  have hz {j} (hj : j ∉ modes e.k) : bandFactor e.k (H.zeta j) = 0 :=
    by_contra fun h => hj (band_modes hk hh h)
  simp only [tied, pre_tone hh hk ha hb]
  rw [listen_tone, listen_tone, stateSel, connSel]
  · rw [Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.mulVec_smul, smul_comm e.k (gate ..)]
    simp only [echo, span, mul_smul]
    funext X i
    cases i <;> rfl
  · exact fun hj => by rw [connSel, hz hj, zero_smul]
  · exact fun hj => by rw [stateSel, hz hj, zero_smul]

structure Emitting (H : Head) (e : Event) (ξ : V 4) (a b : Leaf) : Prop where
  first : a.u H ≠ 0
  second : b.u H ≠ 0
  band : bandFactor e.k ξ ≠ 0
  ties : e.tile.Ties e.k a.p b.p

omit [CutAPI] in
lemma emitting {e : Event} {ξ : V 4} (hs : span e ξ a b ≠ 0)
    (h : corr H (aperture e) ξ a b ≠ 0) : Emitting H e ξ a b :=
  ⟨(corr_ne h).1, (corr_ne h).2, left_ne_zero_of_mul hs,
    gate_ties (right_ne_zero_of_mul hs)⟩

omit [CutAPI] in
lemma echo_ne {e : Event} {ξ : V 4} (h : echo H e ξ a b ≠ 0) : Emitting H e ξ a b :=
  emitting (fun hs => h (by rw [echo, hs, zero_smul]))
    (fun hn => h (by rw [echo, hn, shine_zero, smul_zero]))

/-! ## Monomial formulas -/

/-!
Here `noteA`, etc., are just the forms on our inputs.
We express them as `tri`, etc., under the relevant frequency conservation,
and zero otherwise. This simultaneously gives support (e.g. `tri_ne`).
-/

def noteA (H : Head) (e : Event) (l : Λ 4) (x a b : Leaf) :=
  formA H e (osc l) a.p b.p x.clip a.clip b.clip

def noteB (H : Head) (f : Event) (l n : Λ 4) (a b c d : Leaf) :=
  formB H (osc l) a.p b.p f (osc n) c.p d.p a.clip b.clip c.clip d.clip

def noteC (H : Head) (e f : Event) (l n : Λ 4) (a b c d : Leaf) :=
  formC H e (osc l) a.p b.p f (osc n) c.p d.p a.clip b.clip c.clip d.clip

def tri (H : Head) (e : Event) (ξ : V 4) (x a b : Leaf) : ℂ :=
  vote e.k a.p b.p • row H ξ a b (x.u H) +
    gate e ξ a b • (corr H (aperture e) ξ a b ⬝ᵥ (symK H.q H.e (-ξ) *ᵥ x.u H))

lemma noteA_eq (hh : H.Spherical) {e : Event} {x : Leaf} (he : x.p = e.k)
    (hx : x.Good) (ha : a.Good) (hb : b.Good) (l : Λ 4) :
    noteA H e l x a b =
      if x.j + exchange l a b = 0 then tri H e (freqX H l a b) x a b else 0 := by
  have hk : 0 < e.k := he ▸ hx.pos
  rw [noteA, formA, pre_tone hh hk ha hb, ha.plain_tone, hb.plain_tone]
  rw [← he, hx.plain_tone, hx.k_tone, cubic_tone, hears_tone,
    add_comm (exchange l a b) x.j, ← exchange]
  by_cases h : x.j + exchange l a b = 0
  · have hz : x.z H = -freqX H l a b := by
      rw [Leaf.z, eq_neg_of_add_eq_zero_left h, zeta_neg, freqX]
    rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, gleam, hz, wheel_row H hx.pos _ ha hb,
      smul_dotProduct, he, tri]
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, smul_zero, add_zero]

omit [CutAPI] in
lemma tri_ne {e : Event} {ξ : V 4} {x : Leaf}
    (h : tri H e ξ x a b ≠ 0) : x.u H ≠ 0 ∧ a.u H ≠ 0 ∧ b.u H ≠ 0 := by
  by_cases hr : row H ξ a b (x.u H) = 0
  · rw [tri, hr, smul_zero, zero_add] at h
    exact ⟨fun hz => h (by simp [hz]),
      corr_ne (α := aperture e) (ξ := ξ) (fun hz => h (by simp [hz]))⟩
  · exact row_ne hr

variable {c d : Leaf}

def quartB (H : Head) (f : Event) (ξ : V 4) (a b c d : Leaf) : ℂ :=
  span f (-ξ) c d • row H ξ a b (corr H (aperture f) (-ξ) c d)

def quartC (H : Head) (e f : Event) (ξ : V 4) (a b c d : Leaf) : ℂ :=
  span f (-ξ) c d • span e ξ a b •
  (corr H (aperture f) (-ξ) c d ⬝ᵥ (symK H.q H.e ξ *ᵥ corr H (aperture e) ξ a b))

omit [CutAPI] in
lemma quartB_ne {f : Event} {ξ : V 4} (h : quartB H f ξ a b c d ≠ 0) :
    (a.u H ≠ 0 ∧ b.u H ≠ 0) ∧ Emitting H f (-ξ) c d := by
  rw [quartB] at h
  obtain ⟨hs, hr⟩ := smul_ne_zero_iff.mp h
  exact ⟨(row_ne hr).2, emitting hs (row_ne hr).1⟩

omit [CutAPI] in
lemma quartC_ne {e f : Event} {ξ : V 4} (h : quartC H e f ξ a b c d ≠ 0) :
    Emitting H e ξ a b ∧ Emitting H f (-ξ) c d := by
  rw [quartC] at h
  obtain ⟨hs, h'⟩ := smul_ne_zero_iff.mp h
  obtain ⟨ht, hd⟩ := smul_ne_zero_iff.mp h'
  exact ⟨emitting ht (fun hz => hd (by simp [hz])), emitting hs (fun hz => hd (by simp [hz]))⟩

lemma noteB_eq (hh : H.Spherical) {f : Event} (hk : 0 < f.k)
    (ha : a.Good) (hb : b.Good) (hc : c.Good) (hd : d.Good) (l n : Λ 4) :
    noteB H f l n a b c d =
      if exchange l a b + exchange n c d = 0 then quartB H f (freqX H l a b) a b c d else 0 := by
  rw [noteB, formB, tied_tone hh hk hc hd, ha.plain_tone, hb.plain_tone, cubic_tone,
    ← exchange, add_comm (exchange n c d)]
  split
  · rename_i h
    have hz : freqX H n c d = -freqX H l a b := by
      rw [freqX, eq_neg_of_add_eq_zero_right h, zeta_neg, freqX]
    rw [hz, echo, quartB, ← wheel_row H hk _ ha hb,
      ← Complex.coe_smul, (wheel_lin₁ ..).map_smul, Complex.coe_smul]
  · rfl

lemma noteC_eq (hh : H.Spherical) {e f : Event} (he : 0 < e.k) (hf : 0 < f.k)
    (ha : a.Good) (hb : b.Good) (hc : c.Good) (hd : d.Good) (l n : Λ 4) :
    noteC H e f l n a b c d =
      if exchange l a b + exchange n c d = 0 then quartC H e f (freqX H l a b) a b c d else 0 := by
  rw [noteC, formC, pre_tone hh he ha hb, pre_tone hh hf hc hd]
  rw [listen_tone]
  swap
  · intro hj
    have hz : bandFactor e.k (freqX H l a b) = 0 := by
      by_contra h
      exact hj (band_modes he hh h)
    rw [bothSel, kSel, ← freqX, hz, zero_smul, smul_zero]
  rw [hears_tone, add_comm (exchange n c d), ← freqX]
  split
  · rename_i h
    have hz : freqX H n c d = -freqX H l a b := by
      rw [freqX, eq_neg_of_add_eq_zero_right h, zeta_neg, freqX]
    rw [hz, bothSel, kSel, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul,
      smul_dotProduct, dotProduct_smul, dotProduct_smul, dotProduct_smul,
      quartC, span, span, band_neg, mul_smul, mul_smul, smul_comm (gate f ..) (bandFactor f.k _)]
  · rfl

end

/-! ## Sum expansions -/

def trim (A : Ledger) := ∑ i ∈ A.page, Leaf.clip ⟨A, i⟩

lemma trim_apply (A : Ledger) (i : Note) (hi : i ∈ A.page) : trim A i = A.x i := by
  classical
  simp only [trim, Finset.sum_apply, Leaf.clip, Pi.single_apply, Leaf.x]
  simp [hi]

section
variable [KitSym] (H : Head)

lemma sound_trim (A : Ledger) {J : Type} (t : TorSel J) :
    sound H A.p t A.x = sound H A.p t (trim A) := by
  funext X
  rw [sound, sound]
  exact Finset.sum_congr rfl fun i h => by rw [trim_apply A i h]

lemma plain_trim (A : Ledger) : plain H A.p A.x = plain H A.p (trim A) := by
  simp only [plain, sound_trim H A]

lemma plain_expansion (A : Ledger) (ha : 0 < A.p) (X : V 4) :
    plain H A.p A.x X = ∑ i ∈ A.page, osc i.1 X • gleam H ⟨A, i⟩ := by
  rw [plain_trim, trim, (plain_lin ..).map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i hi => ?_
  exact congrFun (Leaf.Good.plain_tone H (a := ⟨A, i⟩) ⟨ha, hi⟩) X

variable [TieSym]

lemma preTerm_trim (e w) (A B : Ledger) :
    preTerm H e w A.p B.p A.x B.x = preTerm H e w A.p B.p (trim A) (trim B) := by
  funext X i
  simp only [preTerm, sound_trim H A, sound_trim H B]

variable [Request] [Design] [Moment]

lemma pre_trim (e w) (A B : Ledger) :
    pre H e w A.p B.p A.x B.x = pre H e w A.p B.p (trim A) (trim B) := by
  rw [pre, pre, preTerm_trim, preTerm_trim H e w B A]

lemma tied_trim (e w) (A B : Ledger) :
    tied H e w A.p B.p A.x B.x = tied H e w A.p B.p (trim A) (trim B) := by
  rw [tied, tied, pre_trim]

lemma tied_expansion [CutAPI] (hh : H.Spherical) {e : Event} (he : 0 < e.k)
    (A B : Ledger) (ha : 0 < A.p) (hb : 0 < B.p) (l : Λ 4) (X : V 4) :
    tied H e (osc l) A.p B.p A.x B.x X =
      ∑ i ∈ A.page, ∑ j ∈ B.page, osc (l + i.1 + j.1) X •
        echo H e (H.zeta (l + i.1 + j.1)) ⟨A, i⟩ ⟨B, j⟩ := by
  rw [tied_trim, trim, (tied_lin₁ ..).map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [trim, (tied_lin₂ ..).map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j hj => congrFun
    (tied_tone (a := ⟨A, i⟩) (b := ⟨B, j⟩) hh he ⟨ha, hi⟩ ⟨hb, hj⟩ l) X

lemma expansionA (e : Event) (X A B : Ledger) (he : X.p = e.k) (l : Λ 4) :
    formA H e (osc l) A.p B.p X.x A.x B.x =
      ∑ i ∈ X.page, ∑ j ∈ A.page, ∑ k ∈ B.page,
        noteA H e l ⟨X, i⟩ ⟨A, j⟩ ⟨B, k⟩ := by
  trans formA H e (osc l) A.p B.p (trim X) (trim A) (trim B)
  · rw [formA, formA, ← he, plain_trim H X, plain_trim H A, plain_trim H B, pre_trim, sound_trim]
  simp_rw [trim, (formA_lin₁ ..).map_sum, (formA_lin₂ ..).map_sum, (formA_lin₃ ..).map_sum]
  rfl

lemma expansionB (f : Event) (A B C D : Ledger) (l n : Λ 4) :
    formB H (osc l) A.p B.p f (osc n) C.p D.p A.x B.x C.x D.x =
      ∑ i ∈ A.page, ∑ j ∈ B.page, ∑ k ∈ C.page, ∑ m ∈ D.page,
        noteB H f l n ⟨A, i⟩ ⟨B, j⟩ ⟨C, k⟩ ⟨D, m⟩ := by
  trans formB H (osc l) A.p B.p f (osc n) C.p D.p (trim A) (trim B) (trim C) (trim D)
  · rw [formB, formB, tied_trim, plain_trim H A, plain_trim H B]
  simp_rw [trim, (formB_lin₁ ..).map_sum, (formB_lin₂ ..).map_sum,
    (formB_lin₃ ..).map_sum, (formB_lin₄ ..).map_sum]
  rfl

lemma expansionC (e f : Event) (A B C D : Ledger) (l n : Λ 4) :
    formC H e (osc l) A.p B.p f (osc n) C.p D.p A.x B.x C.x D.x =
      ∑ i ∈ A.page, ∑ j ∈ B.page, ∑ k ∈ C.page, ∑ m ∈ D.page,
        noteC H e f l n ⟨A, i⟩ ⟨B, j⟩ ⟨C, k⟩ ⟨D, m⟩ := by
  trans formC H e (osc l) A.p B.p f (osc n) C.p D.p (trim A) (trim B) (trim C) (trim D)
  · rw [formC, formC, pre_trim, pre_trim H e]
  simp_rw [trim, (formC_lin₁ ..).map_sum, (formC_lin₂ ..).map_sum,
    (formC_lin₃ ..).map_sum, (formC_lin₄ ..).map_sum]
  rfl

end

/-! ## Color -/

lemma color_of_sum {H : Head} {p : ℝ} {f : PaneView} {ι : Type} (s : Finset ι) (j : ι → Λ 4)
    (v : ι → Display) (hf : ∀ X, f X = ∑ i ∈ s, osc (j i) X • v i)
    (hs : ∀ i ∈ s, v i ≠ 0 → j i ∈ modes p ∧ rad (H.zeta (j i)) ∈ Set.Icc (p / 2) (2 * p)) :
    Color H p f := by
  refine ⟨fun k => ∑ i ∈ s, if j i = k then v i else 0, ?_, ?_⟩
  · intro X
    rw [hf]
    simp only [Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_eq_single (j i)]
    · rw [ite_eq_left rfl]
    · intro k _ hk
      rw [ite_eq_right (Ne.symm hk), smul_zero]
    · intro h
      rw [ite_eq_left rfl, show v i = 0 from by_contra fun hn => h (hs i hi hn).1, smul_zero]
  · intro k _ h
    obtain ⟨i, hi, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    split at hn
    · subst k
      exact (hs i hi hn).2
    · exact (hn rfl).elim

lemma plain_color [KitSym] [CutAPI] (H : Head) (A : Ledger) (ha : 0 < A.p) :
    Color H A.p (plain H A.p A.x) := by
  refine color_of_sum A.page Prod.fst (fun i => gleam H ⟨A, i⟩) (plain_expansion H A ha) ?_
  intro i hi hn
  have hu : Leaf.u ⟨A, i⟩ H ≠ 0 := fun h => hn (by rw [gleam, h, shine_zero])
  exact ⟨((mem_notes (p := A.p) (n := i)).mp hi).1,
    band_size (ξ := Leaf.z ⟨A, i⟩ H) ha (Leaf.band_ne (a := ⟨A, i⟩) (H := H) hu)⟩

lemma tied_color [KitSym] [TieSym] [CutAPI] [Request] [Design] [Moment]
    (H : Head) {e : Event} (he : 0 < e.k) (w p q x y) (b : ℝ) :
    Color H e.k (b • tied H e w p q x y) := by
  let a (j : Λ 4) (i) := analyze (fun X => pre H e w p q x y X i) j
  refine ⟨fun j => b • (Sum.elim (stateSel e.k (H.zeta j) *ᵥ a j)
    (connSel H e.k (H.zeta j) *ᵥ a j) : Display), ?_, ?_⟩
  · intro X
    simp_rw [smul_comm (osc _ X) b, ← Finset.smul_sum, Pi.smul_apply]
    refine congrArg (b • ·) ?_
    funext i
    cases i <;> simp only [tied, display, listen, Sum.elim_inl, Sum.elim_inr, Finset.sum_apply,
      Pi.smul_apply, a]
  · intro j _ h
    apply band_size he
    intro hz
    apply h
    dsimp only
    rw [stateSel, connSel, hz, zero_smul, zero_smul, Matrix.zero_mulVec, Matrix.zero_mulVec]
    funext i
    cases i <;> exact (smul_zero b : b • (0 : ℂ) = 0)

/-! ## Mismatch -/

lemma cubic_zero {H : Head} {p q r : ℝ} (l : Λ 4)
    (h : r / 2 > 2 * p + 2 * q + rad (H.zeta l))
    {x y z : PaneView} (hx : Color H p x) (hy : Color H q y) (hz : Color H r z) :
    cubic H (osc l) p q r x y z = 0 := by
  obtain ⟨a, ax, ah⟩ := hx
  obtain ⟨b, by', bh⟩ := hy
  obtain ⟨c, cz, ch⟩ := hz
  have cast {f : PaneView} {s : Finset (Λ 4)} {v : Λ 4 → Display}
      (hf : ∀ X, f X = ∑ i ∈ s, osc i X • v i) : f = ∑ i ∈ s, tone i (v i) :=
    funext fun X => by rw [hf, Finset.sum_apply]; rfl
  rw [cast ax, cast by', cast cz, (cubic_lin₁ ..).map_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [(cubic_lin₂ ..).map_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [(cubic_lin₃ ..).map_sum]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [cubic_tone]
  split
  swap; · rfl
  rename_i hc
  by_contra hn
  have h₁ := (ah i hi (fun hz => hn (by rw [hz]; exact (wheel_lin₁ ..).map_zero))).2
  have h₂ := (bh j hj (fun hz => hn (by rw [hz]; exact (wheel_lin₂ ..).map_zero))).2
  have h₃ := (ch k hk (fun hz => hn (by rw [hz]; exact (wheel_lin₃ ..).map_zero))).1
  rw [← add_assoc] at hc
  rw [eq_neg_of_add_eq_zero_right hc, zeta_neg, rad_neg, zeta_add, zeta_add] at h₃
  linarith [rad_add_le (H.zeta l) (H.zeta j), rad_add_le (H.zeta i) (H.zeta l + H.zeta j)]

/-! ## Geometry -/

lemma rad_price {n : ℕ} (x : V n) : ‖x‖ ≤ rad x ∧ rad x ≤ √n * ‖x‖ :=
  ⟨norm_le_rad _, rad_le _⟩

attribute [scoped price_rule rad] rad_price

lemma space_sub (x y : V 4) : space (x - y) = space x - space y := rfl
lemma space_add (x y : V 4) : space (x + y) = space x + space y := rfl
lemma space_smul (t : ℝ) (x : V 4) : space (t • x) = t • space x := rfl
lemma space_neg (x : V 4) : space (-x) = - space x := rfl
lemma split_dot (x y : V 4) : x ⬝ᵥ y = x 0 * y 0 + space x ⬝ᵥ space y := by
  rw [dotProduct, Fin.sum_univ_succ]; rfl

lemma rt_diff (x y : V 3) : rad (vecT (1 : ℝ) x - vecT 1 y) = rad (x - y) :=
  (sq_eq_sq₀ (rad_nonneg _) (rad_nonneg _)).mp (by
    rw [rad_split, space_sub, space_vecT, space_vecT, Pi.sub_apply, vecT_zero, vecT_zero]
    ring)

/-- Minkowski square. -/
def M2 (x : V 4) := x 0 ^ 2 - (space x ⬝ᵥ space x)

lemma m2_neg (x : V 4) : M2 (-x) = M2 x := by
  rw [M2, M2, Pi.neg_apply, space_neg, neg_dotProduct, dotProduct_neg]
  ring

lemma m2_size (x : Hy (V 4)) : M2 x ≲ ‖x‖ ^ 2 := by
  have h : Ev (‖space x‖ ≤ ‖x‖) := .of_forall (space_norm_le _)
  unfold M2
  avprice [h]

lemma m2_diff (x y : Hy (V 4)) : M2 x - M2 y ≲ (‖x‖ + ‖y‖) * ‖x - y‖ := by
  have h : Ev (M2 x - M2 y = (x + y) 0 * (x - y) 0 -
      space (x + y) ⬝ᵥ space (x - y)) := Ev.of_forall (by
    intro _
    rw [M2, M2, space_add, space_sub, add_dotProduct, dotProduct_sub, dotProduct_sub,
      dotProduct_comm (space y) (space x), Pi.add_apply, Pi.sub_apply]
    ring)
  have hs (z : Hy (V 4)) : Ev (‖space z‖ ≤ ‖z‖) := .of_forall (space_norm_le _)
  avprice [h, hs (x + y), hs (x - y)]

/-- A null covector with this velocity and signed spatial length. -/
structure NullVec (ξ : V 4) (r : ℝ) (u : V 3) : Prop where
  unit : rad u = 1
  t : ξ 0 = -r
  sp : space ξ = r • u

lemma err_cos {u v : V 3} (hu : rad u = 1) (hv : rad v = 1) :
    u ⬝ᵥ v = 1 - rad (u - v) ^ 2 / 2 := by
  rw [rad_sq, sub_dotProduct, dotProduct_sub, dotProduct_sub, ← rad_sq, ← rad_sq v,
    dotProduct_comm v u, hu, hv]
  ring

namespace NullVec
variable {u v : V 3} {r s : ℝ} {ξ η : V 4}

lemma null (h : NullVec ξ r u) : M2 ξ = 0 := by
  rw [M2, h.t, h.sp, smul_dotProduct, dotProduct_smul, ← rad_sq, h.unit]
  simp only [smul_eq_mul]
  ring

lemma identity (h : NullVec ξ r u) (g : NullVec η s v) :
    M2 (ξ + η) = r * s * rad (u - v) ^ 2 := by
  rw [M2, Pi.add_apply, h.t, g.t, space_add, h.sp, g.sp]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [← rad_sq, ← rad_sq v, h.unit, g.unit, dotProduct_comm v u, err_cos h.unit g.unit]
  ring

lemma pairRay (g : NullVec η s v) (hu : rad u = 1) :
    η ⬝ᵥ vecT 1 u = -s * rad (u - v) ^ 2 / 2 := by
  rw [split_dot, g.t, vecT_zero, space_vecT, g.sp, smul_dotProduct, dotProduct_comm v u,
    err_cos hu g.unit, smul_eq_mul]
  ring

lemma orth (g : NullVec η s v) : η ⬝ᵥ vecT 1 v = 0 := by
  rw [g.pairRay g.unit, sub_self, rad_zero]; ring

end NullVec

namespace Leaf

/-- Leaf costs. -/
def amp (a : Leaf) := √a.p * a.A.b a.n
def modn (a : Leaf) (C : Cell) := a.A.d C.R a.n
abbrev vel (a : Leaf) := v a.n

/-- Geometry of the corresponding wave at the root (used when a wave). -/
def index (a : Leaf) : WaveIx := Sum.elim id (fun _ => (.pos, 0, 0)) a.n.2
abbrev sign (a : Leaf) := a.index.1

def Wave (a : Leaf) := a.n.2 = .inl a.index

lemma Wave.of_witness {a : Leaf} {w : WaveIx} (he : a.n.2 = .inl w) : a.Wave := by
  rw [Wave, index, he]
  rfl

lemma Wave.waveSign {a : Leaf} (h : a.Wave) : waveSign a.n.2 = some a.sign := by
  rw [show a.n.2 = .inl a.index from h]
  rfl

lemma Wave.vel_eq {a : Leaf} (h : a.Wave) :
    a.vel = velocity a.sign (space (freq a.j)) := by
  rw [vel, v, h.waveSign]

lemma Wave.modn_eq {a : Leaf} (h : a.Wave) (C : Cell) :
    a.modn C = C.R⁻¹ + |defect a.sign (freq a.j)| := by
  simp only [modn, Ledger.d, massWeight, h.waveSign, j]

lemma Wave.amp_eq {a : Leaf} (h : a.Wave) : a.amp = √a.p * ‖a.x‖ := by
  simp only [amp, Ledger.b, h.waveSign, x]

lemma not_wave {a : Leaf} (h : ¬ a.Wave) : ∃ i, a.n.2 = .inr i :=
  match he : a.n.2 with
  | .inl _ => (h (.of_witness he)).elim
  | .inr i => ⟨i, rfl⟩

lemma modn_eq {a : Leaf} (h : ¬ a.Wave) (C : Cell) : a.modn C = a.p := by
  obtain ⟨i, he⟩ := not_wave h
  rw [modn, Ledger.d, he]
  rfl

lemma amp_eq {a : Leaf} (ha : 0 < a.p) (h : ¬ a.Wave) : a.amp = ‖a.x‖ := by
  obtain ⟨i, he⟩ := not_wave h
  rw [amp, Ledger.b, he]
  change √a.p * (‖a.x‖ / √a.p) = ‖a.x‖
  rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr ha).ne']

abbrev sp (a : Leaf) (H : Head) := space (a.z H)
def length (a : Leaf) (H : Head) := a.sign.val * rad (a.sp H)
def null (a : Leaf) (H : Head) := vecT (-a.length H) (a.sp H)
def dir (a : Leaf) (H : Head) := signedDir a.sign (a.sp H)
abbrev ray (a : Leaf) (H : Head) := vecT 1 (a.dir H)

lemma null_vec {a : Leaf} {H : Head} (hn : a.sp H ≠ 0) :
    NullVec (a.null H) (a.length H) (a.dir H) := by
  have hp := rad_pos_iff.mpr hn
  constructor
  · rw [dir, signedDir, rad_smul, abs_div, Sense.abs_val, abs_of_pos hp, div_mul_cancel₀ _ hp.ne']
  · exact vecT_zero ..
  · rw [null, space_vecT, length, dir, signedDir, smul_smul]
    have hs : a.sign.val ^ 2 = 1 := by rw [← sq_abs, Sense.abs_val, one_pow]
    rw [show a.sign.val * _ * _ = 1 by field_simp; exact hs, one_smul]

lemma dir_image {a : Leaf} (ha : a.Wave) {H : Head} (hh : H.Spherical) :
    a.dir H = (32 : ℝ) • (H.M *ᵥ a.vel) := by
  rw [dir, signedDir, sp, z, hh.rad_space, Head.zeta_space, ha.vel_eq, velocity,
    Matrix.mulVec_smul, smul_smul]
  congr 1
  ring

lemma dist_image {a b : Leaf} (ha : a.Wave) (hb : b.Wave) {H : Head} (hh : H.Spherical) :
    rad (a.dir H - b.dir H) = 2 * rad (a.vel - b.vel) := by
  rw [dir_image ha hh, dir_image hb hh, ← smul_sub, ← Matrix.mulVec_sub, rad_smul, hh.spatial]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 32)]; ring

lemma deflection {H : Head} (hh : H.Spherical) (a : Leaf) :
    rad (a.z H - a.null H) = |defect a.sign (freq a.j)| / 8 :=
  (sq_eq_sq₀ (rad_nonneg _) (by positivity)).mp (by
    rw [rad_split, null, space_sub, space_vecT, sp, sub_self, rad_zero, Pi.sub_apply, vecT_zero,
      length, sp, sub_neg_eq_add, z, hh.zeta_defect, div_pow, div_pow, sq_abs]
    ring)

end Leaf

/-! ## Active leaves -/

/-- Nonzero frequency on a given scale. -/
structure Scale (p : Hy ℝ) (ξ : Hy (V 4)) : Prop where
  pos : Ev (0 < p)
  size : ‖ξ‖ ≐ p

lemma Scale.radial {p : Hy ℝ} {ξ : Hy (V 4)} (h : Scale p ξ) : rad ξ ≐ p := by
  aprice [h.size]

lemma Scale.ne {p : Hy ℝ} {ξ : Hy (V 4)} (h : Scale p ξ) : Ev (ξ ≠ 0) :=
  (show Ev (rad ξ ≠ 0) from by aprice [h.pos, h.radial]).mono
    fun hr he => hr (by rw [he, rad_zero])

lemma Scale.neg {p : Hy ℝ} {ξ : Hy (V 4)} (h : Scale p ξ) : Scale p (-ξ) :=
  ⟨h.pos, by avprice [h.size]⟩

abbrev Annular (p : Hy ℝ) (ξ : Hy (V 4)) := Ev (p / 2 ≤ rad ξ ∧ rad ξ ≤ 2 * p)

lemma Annular.scale {p : Hy ℝ} {ξ : Hy (V 4)} (h : Annular p ξ) (hp : Ev (0 < p)) :
    Scale p ξ :=
  ⟨hp, by aprice [hp, h]⟩

variable [Request] [Design] [Scene] [KitSym]

structure Live (C : Hy Cell) (H : Hy Head) (a : Hy Leaf) : Prop where
  cell : BasicScale C
  head : Round H
  high : High C a.p
  good : Ev a.Good
  live : Ev (a.u H ≠ 0)
  ring : Annular a.p (a.z H)

structure Wave (C : Hy Cell) (H : Hy Head) (a : Hy Leaf) : Prop extends Live C H a where
  wave : Ev a.Wave

variable {C : Hy Cell} {H : Hy Head} {a b : Hy Leaf}

lemma live_of [CutAPI] (hc : BasicScale C) (hh : Round H) (ha : High C a.p)
    (hg : Ev a.Good) (hn : Ev (a.u H ≠ 0)) : Live C H a where
  cell := hc
  head := hh
  high := ha
  good := hg
  live := hn
  ring := (hg.and hn).mono fun h => band_size h.1.pos (Leaf.band_ne h.2)

namespace Live

lemma pos (ha : Live C H a) : Ev (0 < a.p) := ha.good.mono fun h => h.pos

lemma top (ha : Live C H a) : a.p ≲[faint] C.P := ha.high.fast.2.2

lemma scale (ha : Live C H a) : Scale a.p (a.z H) := ha.ring.scale ha.pos

lemma charges (ha : Live C H a) :
    Ev (0 < a.p ∧ 0 < a.modn C ∧ C.R⁻¹ ≤ a.modn C ∧ a.modn C ≤ 513 * a.p) := by
  have hr : Ev (C.R⁻¹ ≤ a.p) := by aprice [ha.high.fast, ha.cell.radius]
  filter_upwards [ha.good, ha.high.fast.1, ha.cell.radius, hr] with i hg h₁ hR h
  refine ⟨hg.pos, ?_⟩
  have ht := massWeight_le h h₁ hg.mem
  unfold Leaf.modn Ledger.d
  split
  · exact ⟨hg.pos, h, by change a.p ≤ _; linarith⟩
  · rename_i s hs
    refine ⟨?_, ?_, ht⟩ <;> simp only [massWeight, hs] <;>
      linarith [inv_pos_of_pos hR.1, abs_nonneg (defect s (freq a.n.1))]

lemma isWave (ha : Live C H a) (h : a.modn C ≺ a.p) : Wave C H a := by
  refine ⟨ha, ?_⟩
  have hn : Ev (a.modn C ≠ a.p) := by aprice [h]
  exact hn.mono fun hz => by_contra fun he => hz (Leaf.modn_eq he _)

end Live

/-! ## Wave geometry -/

namespace Wave

lemma spatial (ha : Wave C H a) : rad (a.sp H) ≐ a.p := by
  have h : Ev (a.p ≤ 16 * rad (a.sp H) ∧ rad (a.sp H) ≤ rad (a.z H)) := by
    filter_upwards [ha.good, ha.head.spherical, ha.wave] with i hg hh hw
    refine ⟨?_, space_rad_le _⟩
    have hm : a.n ∈ notes a.p := hg.mem
    have h : a.p ≤ rad (space (freq a.j)) :=
      (mem_notes.mp hm).2 (by rw [hw.waveSign]; rfl)
    rw [Leaf.sp, Leaf.z, hh.rad_space]
    linarith
  aprice [ha.ring, ha.pos, h]

lemma spatial_ne (ha : Wave C H a) : Ev (a.sp H ≠ 0) :=
  (show Ev (0 < rad (a.sp H)) from by aprice [ha.spatial, ha.pos]).mono fun h => rad_pos_iff.mp h

lemma length (ha : Wave C H a) : a.length H ≐ a.p :=
  have h : Ev (|a.length H| = rad (a.sp H)) := Ev.of_forall (by
    intro i
    rw [Leaf.length, abs_mul, Sense.abs_val, abs_of_nonneg (rad_nonneg _), one_mul])
  by aprice [ha.spatial, h]

lemma null_vec (ha : Wave C H a) : Ev (NullVec (a.null H) (a.length H) (a.dir H)) :=
  ha.spatial_ne.mono fun h => Leaf.null_vec h

lemma null_scale (ha : Wave C H a) : Scale a.p (a.null H) := by
  have h : Ev (rad (a.null H) ^ 2 = 2 * (a.length H) ^ 2) := ha.null_vec.mono fun h => by
    rw [rad_split, h.t, h.sp, rad_smul, h.unit, mul_one, sq_abs]; ring
  exact ⟨ha.pos, by aprice [ha.length, h]⟩

lemma err (ha : Wave C H a) : ‖a.z H - a.null H‖ ≲ a.modn C := by
  have h : Ev (rad (a.z H - a.null H) ≤ a.modn C) := by
    filter_upwards [ha.head.spherical, ha.wave, ha.cell.radius] with i hh hw hr
    rw [Leaf.deflection hh, hw.modn_eq]
    linarith [inv_pos_of_pos hr.1, abs_nonneg (defect a.sign (freq a.j))]
  aprice [h]

lemma dir_unit (ha : Wave C H a) : Ev (rad (a.dir H) = 1) :=
  ha.null_vec.mono fun h => h.unit

lemma ray_size (ha : Wave C H a) : ‖a.ray H‖ ≲ 1 := by
  have h : Ev (rad (a.ray H) ^ 2 = 2) := ha.dir_unit.mono fun h => by
    rw [rad_split, Leaf.ray, vecT_zero, space_vecT, h]; norm_num
  aprice [h]

lemma defect (ha : Wave C H a) : a.z H ⬝ᵥ a.ray H ≲ a.modn C := by
  have h : Ev (a.z H ⬝ᵥ a.ray H = (a.z H - a.null H) ⬝ᵥ a.ray H) :=
    ha.null_vec.mono fun h => by rw [sub_dotProduct, Leaf.ray, h.orth, sub_zero]
  avprice [h, ha.ray_size, ha.err]

lemma angle (ha : Wave C H a) (hb : Wave C H b) :
    ‖a.dir H - b.dir H‖ ≐ ‖a.vel - b.vel‖ := by
  have h : Ev (rad (a.dir H - b.dir H) = 2 * rad (a.vel - b.vel)) :=
    ((ha.wave.and hb.wave).and ha.head.spherical).mono fun h =>
      Leaf.dist_image h.1.1 h.1.2 h.2
  aprice [h]

lemma mink (ha : Wave C H a) (hb : Wave C H b) :
    M2 (a.null H + b.null H) ≐ a.p * b.p * ‖a.dir H - b.dir H‖ ^ 2 := by
  have h : Ev (M2 (a.null H + b.null H) =
      a.length H * b.length H * rad (a.dir H - b.dir H) ^ 2) :=
    (ha.null_vec.and hb.null_vec).mono fun h => h.1.identity h.2
  aprice [h, ha.length, hb.length]

lemma cross (ha : Wave C H a) (hb : Wave C H b) :
    (a.null H + b.null H) ⬝ᵥ a.ray H ≐ b.p * ‖a.dir H - b.dir H‖ ^ 2 := by
  have h : Ev ((a.null H + b.null H) ⬝ᵥ a.ray H =
      -b.length H * rad (a.dir H - b.dir H) ^ 2 / 2) :=
    (ha.null_vec.and hb.null_vec).mono fun h => by
      rw [add_dotProduct, Leaf.ray, h.1.orth, zero_add, h.2.pairRay h.1.unit]
  aprice [h, hb.length]

end Wave

/-! ## Exchange geometry -/

/-- Two active high-frequency leaves exchanging `ξ`, on scale k. -/
structure Duet (C : Hy Cell) (H : Hy Head) (k : Hy ℝ) (ξ : Hy (V 4)) (a b : Hy Leaf) : Prop where
  fst : Live C H a
  snd : Live C H b
  high : High C k
  le_fst : k ≲ a.p
  le_snd : k ≲ b.p
  scale : Scale k ξ
  gap : ‖a.z H + b.z H - ξ‖ ≲[faint] C.R⁻¹

namespace Duet
variable {k : Hy ℝ} {ξ : Hy (V 4)} (D : Duet C H k ξ a b)
include D

lemma swap : Duet C H k ξ b a := by
  refine ⟨D.snd, D.fst, D.high, D.le_snd, D.le_fst, D.scale, ?_⟩
  simpa only [add_comm] using D.gap

lemma sum : ‖a.z H + b.z H‖ ≲ k := by
  have h : Ev (‖a.z H + b.z H‖ ≤ ‖a.z H + b.z H - ξ‖ + ‖ξ‖) :=
    .of_forall (norm_le_norm_sub_add _ _)
  aprice [h, D.gap, D.high.fast, D.scale.size]

lemma sides :
    Ev (a.p / 2 ≤ rad (a.z H + b.z H) + 2 * b.p) := by
  filter_upwards [D.fst.ring, D.snd.ring] with i ha hb
  have h := rad_add_le (a.z H + b.z H) (- b.z H)
  rw [add_neg_cancel_right, rad_neg] at h
  exact ha.1.trans (h.trans (add_le_add_right hb.2 _))

lemma le : a.p ≲ b.p := by
  aprice [D.sides, D.sum, D.le_snd, D.fst.pos]

lemma comparable : a.p ≐ b.p := ⟨D.le, D.swap.le⟩

/-- The root pair sums almost to ξ. -/
lemma root_gap (ha : Wave C H a) (hb : Wave C H b) :
    ‖a.null H + b.null H - ξ‖ ≲[faint] a.modn C + b.modn C := by
  have h : Ev (‖a.null H + b.null H - ξ‖ ≤
      ‖a.z H + b.z H - ξ‖ + (‖a.z H - a.null H‖ + ‖b.z H - b.null H‖)) := by
    refine Ev.of_forall ?_
    intro i
    rw [show a.null H + b.null H - ξ =
      a.z H + b.z H - ξ - ((a.z H - a.null H) + (b.z H - b.null H)) by abel]
    exact (norm_sub_le ..).trans (by gcongr; exact norm_add_le ..)
  aprice [h, D.gap, ha.err, hb.err, ha.charges, hb.charges, ha.cell.radius]

lemma root_sum (ha : Wave C H a) (hb : Wave C H b) :
    ‖a.null H + b.null H‖ ≲[faint] k + (a.modn C + b.modn C) := by
  have h : Ev (‖a.null H + b.null H‖ ≤ ‖a.null H + b.null H - ξ‖ + ‖ξ‖) :=
    .of_forall (norm_le_norm_sub_add _ _)
  aprice [h, D.root_gap ha hb, D.scale.size, ha.charges, hb.charges, D.scale.pos]

/-- Direction gap. Instead of splitting into sign cases,
evaluate the Minkowski square of the sum of root frequencies. -/
lemma angle (ha : Wave C H a) (hb : Wave C H b) :
    ‖a.dir H - b.dir H‖ ≲[faint] (k + (a.modn C + b.modn C)) / a.p := by
  aprice [m2_size (a.null H + b.null H), ha.mink hb, D.root_sum ha hb, D.comparable, ha.pos]

/-- The beat defect at the exchange frequency.
The k²/p term pays for the **squared** angular error. -/
lemma beat (ha : Wave C H a) (hb : Wave C H b) :
    ξ ⬝ᵥ a.ray H ≲[faint] k ^ 2 / a.p + (a.modn C + b.modn C) := by
  have hc : (a.null H + b.null H) ⬝ᵥ a.ray H ≲[faint]
      k ^ 2 / a.p + (a.modn C + b.modn C) := by
    aprice [ha.cross hb, D.angle ha hb, D.comparable, ha.charges, hb.charges]
  have h : Ev ((a.null H + b.null H) ⬝ᵥ a.ray H - ξ ⬝ᵥ a.ray H =
      (a.null H + b.null H - ξ) ⬝ᵥ a.ray H) := .of_forall (sub_dotProduct ..).symm
  avprice [h, D.root_gap ha hb, ha.ray_size, ha.charges, hb.charges, hc]

end Duet

/-- Null triangle estimate.

Here Ω is a common bound for modulations. We count the mismatch
within this bound. Thus the three *roots* add to an error paid by Ω.
The Minkowski square gives control of any of the three angles.
-/
lemma triangle_angle {x : Hy Leaf} (ha : Wave C H a) (hb : Wave C H b) (hx : Wave C H x)
    {Ω : Hy ℝ}
    (hgap : ‖a.z H + b.z H + x.z H‖ ≲[faint] Ω)
    (ham : a.modn C ≲[faint] Ω) (hbm : b.modn C ≲[faint] Ω) (hxm : x.modn C ≲[faint] Ω) :
    ‖a.dir H - b.dir H‖ ^ 2 * a.p * b.p ≲[faint] (a.p + b.p + x.p) * Ω := by
  have hr : ‖a.null H + b.null H - -x.null H‖ ≲[faint] Ω := by
    have e : Ev (a.null H + b.null H - -x.null H = a.z H + b.z H + x.z H -
        ((a.z H - a.null H) + (b.z H - b.null H) + (x.z H - x.null H))) :=
      Ev.of_forall (by intro i; abel)
    avprice [e, ha.err, hb.err, hx.err, hgap, ham, hbm, hxm]
  have hz : Ev (M2 (-x.null H) = 0) := hx.null_vec.mono fun h => by rw [m2_neg, h.null]
  avprice [hz, m2_diff (a.null H + b.null H) (-x.null H), ha.mink hb, hr,
    ha.null_scale.size, hb.null_scale.size, hx.null_scale.size, ha.pos, hb.pos, hx.pos]

/-- Transfer of cap geometry from physical to chart coordinates.
If ξ is near the axis of a wave leaf, then so is the spatial part J
of its chart frequency (relative to the leaf velocity). We estimate
its component along any test direction η. -/
lemma Wave.axis (ha : Wave C H a) {k : Hy ℝ} {ξ : Hy (V 4)} (hs : Scale k ξ)
    {J : Hy (V 3)} (hJ : Ev (H.M *ᵥ J = space ξ))
    {η : Hy (V 3)} (hη : ‖η‖ ≲ 1) :
    η ⬝ᵥ J ≲ axisGap ξ (a.z H) + k * |η ⬝ᵥ a.vel| := by
  let t : Hy ℝ := (ξ ⬝ᵥ a.z H) / (a.z H ⬝ᵥ a.z H)
  let r : Hy ℝ := t * a.length H * 32
  have hr : r ≲ k := by
    have h : Ev (rad (a.z H) ^ 2 = a.z H ⬝ᵥ a.z H) := .of_forall (rad_sq _)
    unfold r t
    avprice [ha.length, ha.scale.size, ha.pos, h, hs.size]
  have h : Ev (rad (J - r • a.vel) / 16 ≤ rad (ξ - t • a.z H)) := by
    filter_upwards [ha.head.spherical, ha.wave, ha.null_vec, hJ] with i hh hw hn hj
    have hsp : space (a.z H) = a.length H • a.dir H := by
      simpa only [Leaf.null, space_vecT] using hn.sp
    rw [← hh.spatial, Matrix.mulVec_sub, hj, Matrix.mulVec_smul]
    convert space_rad_le (ξ - t • a.z H) using 1
    rw [space_sub, space_smul, hsp, Leaf.dir_image hw hh, smul_smul, smul_smul]
  have hd : Ev (η ⬝ᵥ (J - r • a.vel) = η ⬝ᵥ J - r * (η ⬝ᵥ a.vel)) :=
    Ev.of_forall (by intro i; rw [dotProduct_sub, dotProduct_smul, smul_eq_mul])
  change η ⬝ᵥ J ≲ ‖ξ - t • a.z H‖ + _
  avprice [hd, h, hη, hr, hs.pos]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core.Flat.One
