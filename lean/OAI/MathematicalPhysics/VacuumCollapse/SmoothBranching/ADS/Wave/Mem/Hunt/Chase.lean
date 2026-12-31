module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFHuntChase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hunt.Listen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.RaysAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APITube
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackAPITubeAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Pure-word exclusion by matching

The ordinary ordered interaction has an incidence condition, adequate
already at the tube resolution. Apply it on pure inputs: a positive
output implies at most two flags across the inputs; the matching forces
all flags equal or the last two words equal.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hunt.Chase

set_option autoImplicit false

noncomputable section

open Pack ZoomCalc

variable [Request] [Design] [Block] [Loom]
variable {primary : Bool} {C : Canopy} {i j k : Clr} {u v w : Word}

/-! ## Two flags -/

structure WordOn (C : Canopy) (w : Word) (i : Clr) : Prop where
  pos : C.Positive w
  hit : w i ≠ 0
  flag : ∀ j, w j ≠ 0 → C.flag j = C.flag i

namespace WordOn

lemma uses (h : WordOn C w i) : C.Uses w i := h.pos.1.uses h.hit

lemma active (h : WordOn C w i) : C.flag i ≠ 0 := h.uses.2.1

lemma vanish (h : WordOn C w i) (ne : C.flag j ≠ C.flag i) : w j = 0 :=
  Classical.byContradiction fun n => ne (h.flag j n)

/-- If all three flags are distinct, all three indices are in the
support of the output. But that is impossible in a chamber. -/
lemma two (hu : WordOn C u i) (hv : WordOn C v j) (hw : WordOn C w k)
    (out : C.Positive (u + v - w)) :
    C.flag i = C.flag j ∨ C.flag i = C.flag k ∨ C.flag j = C.flag k := by
  by_contra! ne
  obtain ⟨a, b, c⟩ := ne
  have hi : (u+v-w) i ≠ 0 := by simpa [hv.vanish a, hw.vanish b] using hu.hit
  have hj : (u+v-w) j ≠ 0 := by simpa [hu.vanish a.symm, hw.vanish c] using hv.hit
  have hk : (u+v-w) k ≠ 0 := by simpa [hu.vanish b.symm, hv.vanish c.symm] using hw.hit
  apply c
  have h := (out.1.uses hi).2.2
  exact ((abs_eq_abs.mp (h j hj)).resolve_left a.symm).trans
    ((abs_eq_abs.mp (h k hk)).resolve_left b.symm).symm

end WordOn

def line (C : Canopy) (i : Clr) : Line := ⟨C.frm, C.τ i, C.impact i⟩

section

variable (hc : C.Valid primary 1.1)
include hc

lemma WordOn.valid (hi : WordOn C u i) : (line C i).Valid :=
  ⟨hc.basic.τ_price hi.active, hc.basic.exact_impact hi.active⟩

lemma line_eq (hi : C.flag i ≠ 0) (e : C.flag i = C.flag j) :
    line C i = line C j := by
  obtain ⟨t, b⟩ := hc.basic.chamber hi (congrArg abs e)
  rw [line, line, Canopy.impact, Canopy.impact, t, b, e]

lemma apart (hi : C.flag i ≠ 0) (hj : C.flag j ≠ 0) (ne : C.flag i ≠ C.flag j) :
    Apart 0 (line C i) (line C j) := by
  change Low 0 (C.τ i-C.τ j, C.impact i-C.impact j)
  by_cases e : |C.flag i| = |C.flag j|
  · have b := (hc.basic.chamber hi e).2
    have neg := (abs_eq_abs.mp e).resolve_left ne
    have t : C.impact i - C.impact j = -2*C.impact j := by
      rw [Canopy.impact, Canopy.impact, b, neg]
      rcases lt_or_gt_of_ne hj with h|h
      · rw [ite_eq_right (not_lt.mpr (neg_pos.mpr h).le), ite_eq_left h]; ring
      · rw [ite_eq_left (neg_neg_of_pos h), ite_eq_right (not_lt.mpr h.le)]; ring
    rw [t]
    zprice [hc.basic.exact_impact hj]
  cases primary
  · exact (e (hc.basic.one_chamber rfl i j hi hj)).elim
  · zprice [hc.basic.τ_apart rfl i j hi hj e]

namespace WordOn

lemma fpos (h : WordOn C w i) (φ : K) : 0 < C.F w φ :=
  hc.basic.pos_row_F h.pos false φ

lemma ratio (h : WordOn C w i) (φ : K) : C.G w φ / C.F w φ = C.impact i := by
  rw [div_eq_iff (h.fpos hc φ).ne', Canopy.G, Canopy.F, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases e : w j = 0
  · simp [e]
  · have g : C.impact i = C.impact j :=
      congrArg Line.β (line_eq hc h.active (h.flag _ e).symm)
    rw [g]; ring

lemma ordinary (h : WordOn C w i) (e : Bool) :
    C.row e w = C.row false w := by
  have a : C.extRatio w = 1 := by
    rw [Canopy.extRatio, h.ratio hc, hc.basic.rad h.uses,
      show C.impact i ^ 2 = C.b i ^ 2 by rw [Canopy.impact]; split <;> simp]
    apply div_self
    have := hc.basic.b_pos h.active
    positivity
  cases e <;> simp [Canopy.row, a]

lemma good (h : WordOn C w i) : RowGood 1.1 (C.row false w) :=
  hc.basic.rowGood (by unfold Tier; norm_num) hc.fits h.pos false

lemma tube (h : WordOn C w i) {e a} (ha : C.Tube e 1.1 w a) :
    Tube 1.1 (C.row false w) a := by
  obtain ⟨_, _, hx, hy, rfl⟩ := ha
  rw [h.ordinary hc] at hy
  exact hx.add hy

lemma scale (h : WordOn C w i) :
    ∃ b : ℝ, 0.75 ≤ b ∧ b ≤ 1.1 ∧ ExactPrice (-2*b) (C.span w) := by
  obtain ⟨r, s⟩ := exists_exact (hc.basic.span_pos h.pos.1).ne'
  have lo := s.price.le (hc.basic.lower_span hc.fits h.pos.1)
  have hi := (hc.fits.upper_span h.pos.1).le s.low
  exact ⟨-r/2, by linarith only [lo], by linarith only [hi], by rwa [show -2*(-r/2)=r by ring]⟩

end WordOn
end

/-! ## Labels and tags -/

open KSpin

structure Label (C : Canopy) (w : Word) (i : Clr) (x : Head) : Prop extends WordOn C w i where
  L : x.post.L = line C i
  f : x.post.f = C.F w x.post.α

def Here (C : Canopy) (w : Word) (i : Clr) (z : Zond) : Prop :=
  ∃ x : Head, Label C w i x ∧ x.anchor = z

section

omit [Loom]

/-- The second longitude direction is the upright quarter-turn. -/
lemma rotate (p : Post) :
    uprightJ p.L.frm p.Z =
      (2 * K.sqrt p.f) • spin p.L.frm (lonSp (p.α + K.pi) 0) := by
  unfold uprightJ Post.Z Post.V
  rw [(kOrth_spin _).free.smul, spin_inv_spin, ← (kOrth_spin _).free.smul]
  dsimp only
  congr 1
  norm_num [lonSp]
  rw [show (p.α+K.pi)/2 = p.α/2 + K.pi/2 by ring]
  simp only [K.cos_add, K.sin_add]
  funext i
  fin_cases i <;> simp

lemma anchor_row (x : Head) :
    x.anchor =
      let p := x.post
      let v φ := phase x.θ (spin p.L.frm (lonSp φ 0))
      let r := K.sqrt p.f
      let z := (2*r) • v p.α
      (z, (p.L.τ/2) • z + (p.L.β*r) • v (p.α+K.pi)) := by
  simp only [Head.anchor, Post.ζ, Line.graph, rotate]
  simp only [Post.Z, Post.V, phase_eq_spC, spC_add, spC_smul, smul_smul]
  rw [show x.post.L.β/2 * (2 * x.post.f.sqrt) = x.post.L.β * x.post.f.sqrt by ring]

end

variable {x y z : Head} (hc : C.Valid primary 1.1)
include hc

lemma WordOn.tag [TubeTheory] (h : WordOn C w i) {a : Rad}
    (ha : Tube 1.1 (C.row false w) a) :
    Tagged 0.35 (Here C w i) a := by
  obtain ⟨b, lo, -, e⟩ := h.scale hc
  refine Tagged.mono (s := 1.1-b) ?_ (by linarith only [lo])
  intro y hy
  obtain ⟨φ, ψ, p, m⟩ := (TubeTheory.tubeRules (h.good hc)).local_momentum
    (hc.basic.exact_row_F h.pos.1 e false 0) ha hy
  let x : Head := ⟨⟨line C i, φ, C.F w φ⟩, ψ⟩
  refine ⟨x.anchor, ⟨x, ⟨h, rfl, rfl⟩, rfl⟩, ?_, ?_⟩
  · rw [anchor_row, neg_sub]; exact p
  · simp only [Canopy.row, Bool.false_eq_true, ↓reduceIte,
      hc.basic.time h.uses, h.ratio hc] at m
    rw [anchor_row]
    simp only [momentum, pairZ_spIP, spIP_re]
    exact m

namespace Label

omit hc in
lemma frame (h : Label C u i x) : x.post.L.frm = C.frm := by rw [h.L]; rfl

lemma line_valid (h : Label C u i x) : x.post.L.Valid := by
  rw [h.L]
  exact h.valid hc

lemma positive (h : Label C u i x) : 0 < x.post.f := h.f.symm ▸ h.fpos hc _

lemma exact_f (h : Label C u i x) {p} (e : ExactPrice p (C.span u)) :
    ExactPrice p x.post.f :=
  h.f.symm ▸ hc.basic.exact_F h.pos.1 e _

lemma price (h : Label C u i x) : Price (-2.2) x.post.f := by
  obtain ⟨b, -, hi, e⟩ := h.scale hc
  exact (h.exact_f hc e).price.mono (by linarith only [hi])

lemma low (h : Label C u i x) : Low (-0.75) (x.note false) := by
  obtain ⟨b, lo, -, e⟩ := h.scale hc
  exact (low_note (h.positive hc) (h.exact_f hc e).low false).mono (by linarith only [lo])

lemma move (h : Label C u i x) {φ p q} (e : Price p (C.span u))
    (a : Price q (wrapAngle (x.post.α - φ))) :
    Price (p+q) (x.post.f - C.F u φ) := by
  have per : PeriodicAngle (fun v => C.F u (v+φ)) := by
    intro v k hk
    dsimp only
    rw [show v + 2*K.pi*k + φ = v+φ + K.pi*(k+k) by ring]
    exact hc.basic.period_F h.pos.1 _ (hk.add hk)
  have eq := per.wrapAngle_eq (x.post.α-φ)
  rw [sub_add_cancel] at eq
  rw [h.f, ← eq]
  exact hc.basic.lip_F h.pos.1 e (by simpa using a)

/-- Two positions cannot agree to within the tube width on distinct words. -/
lemma distinguish [Echo.Rays.Theory] (hx : Label C u i x) (hy : Label C v j y)
    (close : ∀ l, Price (-0.35) (x.note l - y.note l)) : u = v := by
  have f := freq_close (hx.positive hc) (hy.positive hc) (hx.price hc) (hy.price hc) close
  obtain ⟨b, -, hi, e⟩ := hx.scale hc
  have move := hx.move hc e.price (angle_close (hx.positive hc) (hx.exact_f hc e).low close)
  have pay : Price (-1.45) (C.F u y.post.α - C.F v y.post.α) := by
    rw [← hy.f]
    simpa using (f.mono (by linarith only : (-1.45 : ℝ) ≤ -0.35 + -2.2/2)).sub
      (move.mono (by linarith only [hi]))
  by_contra ne
  exact Echo.Rays.Theory.row_freq (e₁ := false) (e₂ := false)
    hc hx.pos.1 hy.pos.1 ne (by simp) (by simp) y.post.α (pay.high (by norm_num))

lemma same (hx : Label C u i x) (hy : Label C v j y) (e : C.flag i = C.flag j) :
    x.post.L = y.post.L := by
  rw [hx.L, hy.L, line_eq hc hx.active e]

lemma apart (hx : Label C u i x) (hy : Label C v j y) (ne : C.flag i ≠ C.flag j) :
    Apart 0 x.post.L y.post.L := by
  rw [hx.L, hy.L]
  exact Chase.apart hc hx.active hy.active ne

end Label

variable [Echo.Rays.Theory]

lemma disjoint {a b : Rad} (ne : u ≠ v)
    (ta : Tagged 0.35 (Here C u i) a) (tb : Tagged 0.35 (Here C v j) b)
    (p : Sp) (ha : a p ≠ 0) : b p = 0 := by
  by_contra hb
  obtain ⟨_, ⟨x, hx, rfl⟩, px, -⟩ := ta p ha
  obtain ⟨_, ⟨y, hy, rfl⟩, py, -⟩ := tb p hb
  exact ne (hx.distinguish hc hy
    (listen_sub (hx.frame.trans hy.frame.symm) (by simpa using py.sub px)))

/-- Chord with real positive diagonal coefficient. -/
lemma flags (hx : Label C u i x) (hy : Label C v j y) (hz : Label C w k z)
    (out : C.Positive (u+v-w)) (ne : v ≠ w)
    {a : KC} {d : K} (low : Low 0 d) (pd : 0 ≤ d)
    (unit : d^2 + a.normSq = 1)
    (h : Chord (-0.35) a d x y z) :
    C.flag i = C.flag j ∧ C.flag j = C.flag k := by
  have yz : C.flag j = C.flag k := by
    by_contra n
    have g := hy.apart hc hz n
    rcases hx.two hy.toWordOn hz.toWordOn out with e | e | e
    · exact h.swap.clash (hy.line_valid hc) g.symm (hz.low hc) (by norm_num)
        (hx.same hc hy e)
    · have m := h.swap.dump g (hz.line_valid hc) (hx.same hc hz e) (hy.low hc)
      zprice [m, low]
    · exact n e
  refine ⟨?_, yz⟩
  by_contra n
  have g := hx.apart hc hz (fun e => n (e.trans yz.symm))
  obtain ⟨b, lo, -, e⟩ := hx.scale hc
  have m := h.dump g (hz.line_valid hc) (hy.same hc hz yz)
    (low_note (hx.positive hc) (hx.exact_f hc e).low false)
  have err : Price 0.8 (1-d) := by
    have e : (1-d)*(1+d) = a.normSq := by linear_combination -unit
    zprice +sign [e, m, pd, lo]
  apply ne
  apply hy.distinguish hc hz
  intro l
  rw [show y.note l - z.note l =
    a*x.note l + d*y.note l - z.note l - a*x.note l + ((1-d : K) : KC)*y.note l by
      rw [KC.ofK_sub, KC.ofK_one]; ring]
  zprice [m, price_note (hx.exact_f hc e).price l, h.pos l, err, price_note (hy.price hc) l]

variable [ElemTheory] [ArcTheory] [IntegrationTheory] [GenericTheory]
  [LinChangeTheory] [KIPTheory] [AFTheory] [RotateTheory] [FourierTheory] [TubeTheory]

lemma required (hu : WordOn C u i) (hv : WordOn C v j) (hw : WordOn C w k)
    (out : C.Positive (u+v-w)) (ne : v ≠ w) {e a b c L}
    (ha : C.Tube e 1.1 u a) (hb : C.Tube e 1.1 v b) (hd : C.Tube e 1.1 w c)
    (nz : afOrder L a b c ≠ 0) :
    C.flag i = C.flag j ∧ C.flag j = C.flag k := by
  have A := hu.tube hc ha
  have B := hv.tube hc hb
  have D := hw.tube hc hd
  have tb := hv.tag hc B
  have td := hw.tag hc D
  obtain ⟨θ, hθ, cut, φ, _, _, _, _, ⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, ⟨z, hz, rfl⟩, h⟩ :=
    ordered_gate (by norm_num) (by norm_num)
      ((TubeTheory.tubeRules (hu.good hc)).rad A)
      ((TubeTheory.tubeRules (hv.good hc)).rad B)
      ((TubeTheory.tubeRules (hw.good hc)).rad D).band
      (hu.tag hc A) tb td (disjoint hc ne tb td) nz
  rw [← tilt_mix] at h
  have e := h.chord (hx.frame.trans hz.frame.symm) (hy.frame.trans hz.frame.symm)
  rw [qa_mix] at e
  obtain ⟨pos, lo⟩ := cos_half hθ cut
  refine flags hc hx hy hz out ne lo pos ?_ e
  simpa [qa_mix, KC.normSq_ofK] using qa_qb (kHopf θ φ 0)

omit hc

public theorem assembled : ChaseTheory where
  chase := by
    intro C' _ hc' _ _ _ hu hv hw out pu pv pw _ _ _ _ _ hx hy hz _ nz
    refine or_iff_not_imp_left.mpr fun ne i j k hi hj hk => ?_
    exact required hc'
      ⟨hu, hi, fun _ h => pu _ _ h hi⟩
      ⟨hv, hj, fun _ h => pv _ _ h hj⟩
      ⟨hw, hk, fun _ h => pw _ _ h hk⟩
      out ne hx hy hz nz

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.Hunt.Chase.assembled

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hunt.Chase
