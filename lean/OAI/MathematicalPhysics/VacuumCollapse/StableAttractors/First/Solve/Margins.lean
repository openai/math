module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Peak
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Channel
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstSolvePulse
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Score
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Atom
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Cal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.StaffAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstSolveSharpBasics
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Coat
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev

/-!
# Symbol estimates and multiplier bounds

* From pointed probe hypotheses derive uniform upper bounds (by pulling back
  to compact phase using normalized coordinates), and uniform positivity margins.
* Quantize the high frequency prescription. Prove upper bounds for the complete
  route (high plus low) and for changes of route.
* Energy bookkeeping. We can often avoid normalizing test functions: if a
  coercive inequality with a large leakage cost fails, use the gap as a
  normalization *scale* for all estimates.
* Construct the auxiliary regularizer for test-space detection. Uses
  subprincipal form positivity and then boosts finitely many low modes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve

set_option autoImplicit false

-- Price notation: ¤ and ¤[hs] for price only (optional ¤{ids} to unfold).

open scoped Budget

@[expose] public section
noncomputable section

open scoped Dominance Price
open scoped FastGear

open Filter DSS
open scoped Topology Matrix.Norms.Elementwise
open Torus (br)

abbrev std := DSS.standard ordinary

variable {I : Set ℝ} {s : ℝ} {k : ℋ ℕ}
variable {b g : ℋ Met} {p p' : ℋ Coat}

/-! ## Normalized probes -/

section probe

variable {t : ℋ ℝ} {z : ℋ Loc}

def compress (t r : ℝ) (w : Loc) : Loc := (t⁻¹ • w.1, r⁻¹ • w.2)

lemma mem_high {z : Loc} (hx : z.1 ≠ 0) (hi : 1 ≤ len z.2) : z ∈ phase :=
  ⟨hx, len_pos.mp (one_pos.trans_le hi)⟩

lemma compressed (hi : Ev (1 ≤ len z.2)) {x} (ne : x ≠ 0) (c : Cv (t⁻¹ • z.1) x) :
    ∃ w ∈ phase, Cv (compress t (br z.2) z) w := by
  obtain ⟨K, hc, hn, hk⟩ := exists_compact_br 4
  have e : Ev ((br z.2)⁻¹ • z.2 ∈ K) := hi.mono fun h => hk _ h
  obtain ⟨ξ, q, c'⟩ := exists_cv_mem hc e
  exact ⟨(x, ξ), ⟨ne, hn q⟩, c.prodMk_nhds c'⟩

lemma compress_sym {x} (c : Cv (t⁻¹ • z.1) x)
    (ht : Ev (0 < t)) (hz : Ev (z.1 ≠ 0)) :
    ordinary.Sym ⊤ (compress t (br z.2)) z (std.cap z) 1 := by
  have h : ordinary.Dom (t⁻¹ * len z.1) 1 :=
    c.post continuous_len.continuousAt |>.dom |>.congr (by
      evt [ht]; rw [len_smul, abs_of_pos (inv_pos.mpr ht)])
  apply Gauge.Sym.prodMk
  · exact ((Gauge.Sym.const Gauge.Dom.refl).smul (std.sym_x hz)).mono h
  · refine ((Gauge.Sym.const Gauge.Dom.refl).smul (std.sym_k z)).mono ?_
    change ordinary.Dom _ _
    dominance only [Regime.br_facts z]

end probe

namespace Coat

lemma cut_std : std.S 0 1 cut := by
  have b := (std.low (d := 4) (p := 1) (Ev.all le_rfl) le_rfl).clm Complex.reCLM
  apply (Regime.S.fixed 1).sub
  simpa only [Real.one_rpow, lowSym, div_one] using! b

lemma cut_zero {z : Loc} (h : len z.2 ≤ 1) : cut z = 0 :=
  sub_eq_zero.mpr (Real.smoothTransition.one_of_one_le ¤[h]).symm

lemma cut_one {z : Loc} (h : 2 ≤ len z.2) : cut z = 1 := by
  rw [cut, bump, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h), sub_zero]

lemma cut_range (z : Loc) : cut z ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
    sub_le_self _ (Real.smoothTransition.nonneg _)⟩

end Coat

section light

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : ℋ (Loc → E)} {d : ℋ ℝ} {m : ℝ}

/-- In the open phase one can recover the original symbol from its
recentered version at a suitably rescaled point. -/
def Pull (m : ℝ) (q : Loc → E) :=
  ∀ {t r}, 0 < t → 0 < r → ∀ z ∈ phase,
    rebase t q (compress t r z) = (r ^ m)⁻¹ • q z

lemma Conic.pull {css k} {q : Loc → E} (h : Conic css k m q) : Pull m q := by
  intro t r tp rp z hz
  dsimp only [compress, rebase]
  rw [smul_inv_smul₀ tp.ne', h.homo z hz _ (inv_pos.mpr rp), Real.inv_rpow rp.le]

lemma Pull.sub {q q' : Loc → E} (h : Pull m q) (h' : Pull m q') : Pull m (q - q') :=
  fun tp rp z hz => (congrArg₂ (· - ·) (h tp rp z hz) (h' tp rp z hz)).trans
    (smul_sub ..).symm

/-- A bound in recentered coordinates gives a standard-class symbol
bound for the high-frequency-cut symbol. -/
lemma Light.clip (h : Light f d) (r : Ev (Pull m f)) :
    std.S m d (fun z => Coat.cut z • f z) := by
  intro z hz
  by_cases hi : Ev (1 ≤ len z.2)
  case neg =>
    refine (Gauge.Sym.const (a := (fun [Cur] => (0 : E))) ?_).congr ?_
    · exact Gauge.Dom.zero
    evt [Ev.not_iff.mpr hi] with l
    exact ((continuous_len.comp continuous_snd).continuousAt.eventually
      (ge_mem_nhds (not_le.mp l))).mono fun w hw =>
      show Coat.cut w • f w = 0 by rw [Coat.cut_zero hw, zero_smul]
  obtain ⟨t, x, tp, xn, c, a⟩ := h _ hz
  obtain ⟨w, u, v⟩ := compressed hi xn c
  have g : ordinary.Sym ⊤ f z (std.cap z) (br z.2 ^ m * d) := by
    have b := (a _ u _ v).comp (compress_sym c tp hz).drift.fits_one
    apply ((Gauge.Sym.const (a := br z.2 ^ m) Gauge.Dom.refl).smul b).congr
    evt [tp, r, hz, hi]
    refine Filter.eventually_of_mem (isOpen_phase.mem_nhds (mem_high hz hi)) fun y hy => ?_
    dsimp only [Pi.smul_apply, Function.comp_apply]
    rw [r tp (Torus.br_pos _) y hy,
      smul_inv_smul₀ (Real.rpow_pos_of_pos (Torus.br_pos _) _).ne']
  refine ((Coat.cut_std _ hz).smul g).mono ?_
  change ordinary.Dom _ _
  dominance only [Regime.br_facts z]

lemma PhaseCv.size {f₀ : Loc → E} (h : PhaseCv f f₀) : PhaseSize f 1 :=
  fun _ p _ c => (h _ p _ c).sym

end light

section

lemma Crest.pole (h : Crest I k b g p) : std.S (-1) 1 p.pole :=
  Light.clip (fun x hx => by
    obtain ⟨t, y, a, n, c, _, _, _, _, _, v, _⟩ := h.probe x hx
    exact ⟨t, y, a, n, c, v.pole.size⟩)
    (h.style.mono fun s => s.b_reg.pull)

lemma Crest.tail (h : Crest I k b g p) : std.S (-2) 1 p.tail :=
  Light.clip (fun x hx => by
    obtain ⟨t, y, a, n, c, _, _, _, _, _, v, _⟩ := h.probe x hx
    exact ⟨t, y, a, n, c, v.tail.size⟩)
    (h.style.mono fun s => s.lift_reg.pull)

lemma Crest.key (h : Crest I k b g p) (hs : s ∈ I) : std.S (2 * s) 1 (p.key s) :=
  (Light.clip (fun x hx => by
    obtain ⟨t, y, a, n, c, _, _, _, _, _, v, _⟩ := h.probe x hx
    exact ⟨t, y, a, n, c, (v.key s hs).size⟩)
    (h.style.mono fun u => (u.S_reg s hs).pull)).add
    (((Regime.S.fixed _).sub Coat.cut_std).mono ¤[h.nn hs] .refl)

lemma i_pole {d : ℋ ℝ} {q : ℋ (Loc → ℝ)} (h : std.S (-1) d q) :
    std.S (-1) d (fun z => Complex.I * ((z.1 0 / len z.1 * q z : ℝ) : ℂ)) :=
  ((Regime.S.fixed Complex.I).mul (((std.radial 0).mul h).clm Complex.ofRealCLM)).mono
    (by norm_num) (by change ordinary.Dom _ _; dominance only)

lemma Crest.ia (h : Crest I k b g p) : std.S (-1) 1 p.ia :=
  i_pole h.pole

lemma Shift.symbols {j} {b' g' : ℋ Met} {L L' : ℋ LiftOp} {d : ℋ ℝ}
    (l : Shift j k p L p' L' d) (h : Crest I k b g p) (h' : Crest I k b' g' p') :
    std.S (-1) d (p'.ia - p.ia) ∧ std.S (-2) d (p'.tail - p.tail) := by
  have r := h'.style.and h.style
  have a : std.S (-1) d (p'.pole - p.pole) :=
    (l.pole.clip (r.mono fun e => Pull.sub e.1.b_reg.pull e.2.b_reg.pull)).congr
      (Ev.all fun _ _ => mul_sub ..)
  refine ⟨(i_pole a).congr (Ev.all fun _ _ => ?_),
    (l.tail.clip (r.mono fun e => Pull.sub e.1.lift_reg.pull e.2.lift_reg.pull)).congr
      (Ev.all fun _ _ => smul_sub ..)⟩
  rw [Pi.sub_apply, mul_sub, Complex.ofReal_sub, mul_sub]; rfl

end

/-! ## Reality, parity and symmetry -/

namespace Coat

/-- For the final, coercive multiplier we'll add a constant to the key. -/
def bar (p : Coat) (s r : ℝ) (z : Loc) := p.key s z + r

lemma flip_cut (x ξ : X 4) : cut (x, -ξ) = cut (x, ξ) := by simp [cut]

lemma cut_origin (x : X 4) : cut (x, 0) = 0 := cut_zero (by simp)

open scoped ComplexConjugate in
lemma ia_imag (p : Coat) (z : Loc) : conj (p.ia z) = -p.ia z := by
  rw [Coat.ia, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]

variable {p : Coat} {z : Loc} {x ξ : X 4} {css : Bool} {k : ℕ}

namespace Style

lemma odd (h : Style css k I p) (hx : x ≠ 0) : p.pole (x, -ξ) = -p.pole (x, ξ) := by
  rcases eq_or_ne ξ 0 with rfl | n
  · simp [pole, cut_origin]
  · rw [pole, pole, flip_cut, h.b_odd (x, ξ) ⟨hx, n⟩, mul_neg]

lemma even (h : Style css k I p) (hs : s ∈ I) (hx : x ≠ 0) :
    p.key s (x, -ξ) = p.key s (x, ξ) := by
  rcases eq_or_ne ξ 0 with rfl | n
  · rw [neg_zero]
  · rw [key, key, flip_cut, h.S_even s hs (x, ξ) ⟨hx, n⟩]

lemma key_zero (h : Style css k I p) (hx : z.1 ≠ 0) : p.key 0 z = 1 := by
  rcases z with ⟨x, ξ⟩
  rcases eq_or_ne ξ 0 with rfl | n
  · simp [key, cut_origin]
  · rw [key, h.S_zero _ ⟨hx, n⟩, mul_one, add_sub_cancel]

lemma tail_comm (h : Style css k I p) (hx : x ≠ 0) : Commutes (p.tail (x, ξ)) := by
  rcases eq_or_ne ξ 0 with rfl | n
  · rw [tail, cut_origin, zero_smul]
    exact fun _ _ => rfl
  · exact fun i j => congrArg (cut (x, ξ) • ·) (h.sym (x, ξ) ⟨hx, n⟩ i j)

lemma pole_per (h : Style css k I p) (ξ) : Per k (fun x => p.pole (x, ξ)) := fun x =>
  congrArg (cut (x, ξ) * ·) (h.b_reg.per ξ x)

lemma bar_per (h : Style css k I p) (hs : s ∈ I) (r ξ) :
    Per k (fun x => p.bar s r (x, ξ)) := fun x =>
  congrArg (fun a => cut (x, ξ) * a + (1 - cut (x, ξ)) + r) ((h.S_reg s hs).per ξ x)

lemma tail_real (h : Style css k I p) : Reality k p.tail := by
  intro i j
  constructor
  · intro x hx ξ
    change p.tail (x, -ξ) i j = star (p.tail (x, ξ) i j)
    rcases eq_or_ne ξ 0 with rfl | n
    · simp [tail, cut_origin]
    · rw [tail, tail, flip_cut, Matrix.smul_apply, Matrix.smul_apply,
        h.flip (x, ξ) ⟨hx, n⟩, star_smul, star_trivial (cut (x, ξ))]
  · exact fun ξ x => congrArg (fun m => cut (x, ξ) • m i j) (h.lift_reg.per ξ x)

lemma ia_echo {t : ℝ} (ht : 0 < t) (b : p.b (t • x, ξ) = p.b (x, ξ)) :
    p.ia (t • x, ξ) = p.ia (x, ξ) := by
  simp only [ia, pole, b, len_smul, abs_of_pos ht, Pi.smul_apply, smul_eq_mul]
  rw [mul_div_mul_left _ _ ht.ne']; rfl

lemma ia_real (h : Style css k I p) : realSym p.ia ∧ echoSym k p.ia := by
  refine ⟨fun x hx ξ => ?_, fun ξ x => ia_echo (by positivity) (h.b_reg.per ξ x)⟩
  rw [ia_imag]
  simp only [ia, h.odd hx, mul_neg, Complex.ofReal_neg]

lemma bar_even (h : Style css k I p) (hs : s ∈ I) (r : ℝ) (hx : x ≠ 0) :
    p.bar s r (x, -ξ) = p.bar s r (x, ξ) := congrArg (· + r) (h.even hs hx)

lemma bar_real (h : Style css k I p) (hs : s ∈ I) (r : ℝ) :
    realSym (fun z => p.bar s r z) ∧ echoSym k (fun z => p.bar s r z) :=
  ⟨fun x hx ξ => by dsimp only; rw [h.bar_even hs r hx, Complex.conj_ofReal],
   fun ξ x => congrArg Complex.ofReal (h.bar_per hs r ξ x)⟩

lemma stat_high (h : Style true k I p) {t : ℝ} (ht : 0 < t) (x ξ : X 4) :
    p.ia (t • x, ξ) = p.ia (x, ξ) ∧ p.tail (t • x, ξ) = p.tail (x, ξ) :=
  ⟨ia_echo ht (h.b_reg.stat rfl t ht x ξ),
    congrArg (cut (x, ξ) • ·) (h.lift_reg.stat rfl t ht x ξ)⟩

end Style
end Coat

lemma Crest.bar (h : Crest I k b g p) (hs : s ∈ I) (r : ℝ) :
    std.S (2 * s) 1 (p.bar s r) :=
  (h.key hs).add ((Regime.S.fixed _).mono ¤[h.nn hs] .refl)

/-! ## Margins -/

open StaffForm

def quadG (g : Met) (z : Loc) := (g z.1).inv.bil z.2 z.2

lemma normalize {p : Coat} {k t r} {z : Loc}
    (h : Coat.Style false k I p) (hs : s ∈ I)
    (b g : Met) (tp : 0 < t) (rp : 0 < r) (hz : z ∈ phase) :
    let w := compress t r z
    let p' := Coat.scale t p
    (r ^ (2 * s))⁻¹ • p.target b g s z =
      p'.target (Gear.scale t b) (Gear.scale t g) s w ∧
    p.S s z / r ^ (2 * s) = p'.S s w ∧
    quadG g z / r ^ 2 = quadG (Gear.scale t g) w ∧
    r * p.b z = p'.b w := by
  have ip := inv_pos.mpr rp
  dsimp only [compress]
  rw [Coat.target_scale p b g s tp, smul_inv_smul₀ tp.ne',
    h.target_homo b g hs ip hz, Real.inv_rpow rp.le]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rw [div_eq_inv_mul]
    exact ((h.S_reg s hs).pull tp rp z hz).symm
  · change _ = (g (t • t⁻¹ • z.1)).inv.bil (r⁻¹ • z.2) _
    rw [smul_inv_smul₀ tp.ne', Mat.bil_smul_left, Mat.bil_smul_right]
    rw [div_eq_inv_mul, ← inv_pow, sq, mul_assoc]; rfl
  · have e := h.b_reg.pull tp rp z hz
    rwa [Real.rpow_neg rp.le, Real.rpow_one, inv_inv, smul_eq_mul, eq_comm] at e

/-- At any phase point sequence (frequencies of size ≥ 1),
limits for normalized matrices/scalars. Gives uniform positivity
for the target (`margin`) and for the key; also a uniform pole
nonvanishing estimate near the cone. -/
lemma Crest.limits (h : Crest I k b g p) (hs : s ∈ I)
    {z : ℋ Loc} (hz : Ev (z.1 ≠ 0)) (hi : Ev (1 ≤ len z.2)) :
    (∃ M, Cv ((br z.2 ^ (2 * s))⁻¹ • p.target b g s z) M ∧ ∀ v, v ≠ 0 → 0 < qeval v M) ∧
    (∃ a, Cv (p.S s z / br z.2 ^ (2 * s)) a ∧ 0 < a) ∧
    (∃ u v, Cv (quadG g z / br z.2 ^ 2) u ∧ Cv (br z.2 * p.b z) v ∧ (u = 0 → v ≠ 0)) := by
  obtain ⟨t, x, tp, xn, c, b₀, g₀, p₀, tb, tg, a, _, _, good⟩ := h.probe _ hz
  obtain ⟨w₀, u, l⟩ := compressed hi xn c
  have cx := l.post continuous_fst.continuousAt
  have cy := l.post continuous_snd.continuousAt
  have cb := a.bg _ u.1 _ cx
  have cg := a.met _ u.1 _ cx
  have cp := a.pole _ u _ l
  have cs := a.key s hs _ u _ l
  have A := Coat.target_cv (pb := Coat.scale t p) s l u.1 (tg _ u.1) (tb _ u.1)
    (cg.lower (by decide)) (cb.lower (by decide)) (cp.lower le_top)
    (a.tail _ u _ l).val (cs.lower le_top)
  have iv := cg.val.post (Mat.continuousAt_inv (tg _ u.1).lorentz.det)
  have Q := Cv.post (iv.prodMk_nhds (cy.prodMk_nhds cy)) Mat.smooth_bil.continuous.continuousAt
  have e := (((h.style.and tp).and hz).and hi).mono fun m =>
    normalize m.1.1.1 hs b g m.1.1.2 (Torus.br_pos z.2)
      (mem_high m.1.2 m.2)
  exact ⟨⟨_, A.congr' (e.mono fun r => r.1.symm), good.positive _ hs _ u⟩,
    ⟨_, cs.val.congr' (e.mono fun r => r.2.1.symm), good.pos _ hs _ u⟩,
    _, _, Q.congr' (e.mono fun r => r.2.2.1.symm),
      cp.val.congr' (e.mono fun r => r.2.2.2.symm), good.nonzero _ u⟩

lemma q_margin {M : ℋ Staff} {M₀ : Staff} (c : Cv M M₀)
    (p : ∀ v, v ≠ 0 → 0 < qeval v M₀) {d : ℋ ℝ} (hd : Cv d 0) :
    Ev (∀ v, d * size v ≤ qeval v M) := by
  refine Ev.forall_iff.mpr fun v => ?_
  by_cases h : Ev (v ≠ 0)
  case neg =>
    evt [Ev.not_iff.mpr h] with e
    rw [not_ne_iff.mp e, ← qeval_one, qeval_zero, mul_zero, qeval_zero]
  obtain ⟨w, m, l⟩ := exists_cv_mem (x := ‖v‖⁻¹ • v) (isCompact_sphere 0 1)
    (h.mono fun n => mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) n))
  have g : Cv (M - d • (1 : Staff)) M₀ := by
    simpa only [zero_smul, sub_zero] using c.sub (hd.smul cv_const)
  have a := Cv.post (l.prodMk_nhds g) continuous_qeval.continuousAt
  evt [a (lt_mem_nhds (p w (by rintro rfl; simp at m)))] with y
  change 0 < qeval (‖v‖⁻¹ • v) (M - d • 1) at y
  rw [qeval_smul, map_sub, map_smul, qeval_one] at y
  exact (sub_pos.mp (pos_of_mul_pos_right y (sq_nonneg _))).le

/-- Quantitative positivity of the subprincipal coefficient. -/
def Margin (p : Coat) (b g : Met) (s δ : ℝ) :=
  ∀ z : Loc, z.1 ≠ 0 → 1 ≤ len z.2 → ∀ v,
    δ * br z.2 ^ (2 * s) * size v ≤ qeval v (p.target b g s z)

lemma Crest.margin (h : Crest I k b g p) (hs : s ∈ I) {δ : ℋ ℝ} (l : Cv δ 0) :
    Ev (Margin p b g s δ) := by
  refine Ev.forall_imp.mpr fun z hz => Ev.imp_iff.mpr fun hi => ?_
  obtain ⟨_, c, a⟩ := (h.limits hs hz hi).1
  evt [q_margin c a l] with r
  intro v
  have b := r v
  rwa [map_smul, smul_eq_mul, le_inv_mul_iff₀ (Real.rpow_pos_of_pos (Torus.br_pos _) _),
    ← mul_assoc, mul_comm _ δ] at b

lemma Crest.key_cost (h : Crest I k b g p) (hs : s ∈ I) {c : ℋ ℝ} (d : Huge c) :
    Ev (∀ z : Loc, z.1 ≠ 0 → br z.2 ^ (2 * s) / c ≤ p.key s z) := by
  refine Ev.forall_imp.mpr fun z hz => ?_
  have lo : Ev (len z.2 ≤ 2 → br z.2 ^ (2 * s) / c ≤ 1) := by
    evt [d (3 ^ (2 * s)), d.pos] with a b
    intro l
    apply (div_le_one b).mpr
    exact (Real.rpow_le_rpow (Torus.br_pos _).le ¤[Torus.br_le z.2, l]
      ¤[h.nn hs]).trans a
  by_cases hi : Ev (1 ≤ len z.2)
  case neg =>
    evt [Ev.not_iff.mpr hi, lo] with l r
    rw [Coat.key, Coat.cut_zero (not_le.mp l).le, zero_mul, zero_add, sub_zero]
    exact r ¤[l]
  obtain ⟨_, a, n⟩ := (h.limits hs hz hi).2.1
  evt [d.inv_cv.eventually_lt a n, lo] with e l
  have s' : br z.2 ^ (2 * s) / c ≤ p.S s z := by
    rw [div_eq_inv_mul]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos (Torus.br_pos _) _)).mp e.le
  rcases le_total 2 (len z.2) with r | r
  · rwa [Coat.key, Coat.cut_one r, one_mul, sub_self, add_zero]
  · have t := Coat.cut_range z
    have g := add_le_add (mul_le_mul_of_nonneg_left s' t.1)
      (mul_le_mul_of_nonneg_left (l r) (sub_nonneg.mpr t.2))
    rw [mul_one, ← add_mul, add_sub_cancel, one_mul] at g
    exact g

lemma Crest.pole_cost (h : Crest I k b g p) {c : ℋ ℝ} (d : Huge c) :
    Ev (∀ z : Loc, z.1 ≠ 0 → c ≤ br z.2 → |quadG g z| ≤ br z.2 ^ 2 / c →
      (c * br z.2)⁻¹ ≤ |p.pole z|) := by
  refine Ev.forall_imp.mpr fun z hz => Ev.imp_iff.mpr fun l =>
    Ev.imp_iff.mpr fun q => ?_
  have i : Ev (2 ≤ len z.2) := by
    evt [d 3, l] with a l; price only [a, l, Torus.br_le z.2]
  obtain ⟨u, v, a, w, f⟩ := (h.limits h.zero hz (i.mono fun r => ¤[r])).2.2
  have e : |u| ≤ 0 := le_of_tendsto_of_tendsto a.abs d.inv_cv (by
    evt [q]
    have r := pow_pos (Torus.br_pos z.2) 2
    rw [abs_div, abs_of_pos r, div_le_iff₀ r, ← div_eq_inv_mul]
    exact q)
  evt [d.inv_cv.eventually_lt w.abs (abs_pos.mpr (f ¤[e])), i] with k r
  rw [abs_mul, abs_of_pos (Torus.br_pos _)] at k
  rw [mul_inv_rev, Coat.pole, Coat.cut_one r, one_mul, inv_mul_le_iff₀ (Torus.br_pos _)]
  exact k.le

lemma slow_cost {c : ℋ ℝ} {a : ℋ (Loc → ℝ)} {m : ℝ} (ha : std.S m 1 a)
    (per : Ev (∀ ξ, Per k (fun x => a (x, ξ))))
    (n : ℕ) (h : Huge c) :
    Ev (Slow n k m c a) := by
  have r : Ev (∀ z : Loc, z.1 ≠ 0 → CAt n a z) :=
    Ev.forall_imp.mpr fun z hz => (ha z hz).uc n le_top
  have b : Ev (∀ w : List (PDO.Letter 4), w.length ≤ n → ∀ z : Loc, z.1 ≠ 0 →
      ‖pds w a z‖ ≤ c * (br z.2 ^ m * (w.map (std.cap z)).prod)) := by
    refine Ev.forall_words fun w _ => Ev.forall_imp.mpr fun z hz =>
      h.bound ?_ ?_
    · simpa only [one_mul] using! (ha z hz).bound w le_top
    · evt []
      have p (a) := Real.rpow_nonneg (Torus.br_pos z.2).le a
      refine mul_nonneg (p m) (List.prod_nonneg fun _ hi => ?_)
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hi
      cases i with
      | inl _ => exact div_nonneg (p _) (len_nonneg _)
      | inr _ => exact p _
  evt [per, r, b]
  exact ⟨per, r, fun z hz w hw => b w hw z hz⟩

/-! ## Quantization -/

/-- Standard-class scalar symbol, order `m` with amplitude `d`;
reality/periodicity included for quantization. -/
structure Tone (k : ℋ ℕ) (m : ℝ) (d : ℋ ℝ) (a : ℋ (Loc → ℂ)) : Prop where
  sym : std.S m d a
  reality : Ev (realSym a ∧ echoSym k a)
  nn : Ev (0 ≤ d)

/-- Matrix symbol counterpart. -/
structure Chord (k : ℋ ℕ) (m : ℝ) (d : ℋ ℝ) (a : ℋ (Loc → Staff)) : Prop where
  sym : std.S m d a
  reality : Ev (Reality k a)
  nn : Ev (0 ≤ d)

variable {m t u : ℝ} {d r : ℋ ℝ}
variable {a : ℋ (Loc → ℂ)} {A : ℋ (Loc → Staff)} {f : ℋ Met} {big : Bool}

lemma thru_symbol {F : Type} [Gear F] [AddCommGroup F] [Module ℝ F] [Gear.Lawful F]
    {x y : ℋ F}
    (hx : Gear.O k s x r) (nn : Ev (0 ≤ d)) (hy : Ev (Gear.Has k u y))
    (h : ordinary.Dom (Gear.norm k u y) (d * Gear.norm k s x)) :
    Gear.O k u y (d * r) :=
  (Gear.big_norm hy).dom (h.trans (hx.norm_dom.mul_left _))
    (by evt [hx.nn, nn] with a nn; exact mul_nonneg nn a)

lemma ready {m : ℝ} (h : m ≤ 2) : Ready 4 m 20 := ¤{Ready}[h]

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {x : ℋ (X 4 → E)}

lemma Tone.cost (ha : Tone k m d a) (hs : Ready 4 m s)
    (h : Ev (Gear.Has k s x)) (ox : Gear.O k t x r) (l : u ≤ t - m) :
    Gear.O k u (DSS.op a x) (d * r) := by
  obtain ⟨g, c⟩ := ha.sym.bound (ha.reality.mono And.left) (ha.reality.mono And.right) hs
    (h.mono fun q => q.2) (ox.has.mono fun q => q.2)
  exact (thru_symbol ox ha.nn (g.mono fun q => ⟨DSS.op_zero .., q⟩) c).lower l

lemma Tone.bound (ha : Tone k m 1 a) (hs : Ready 4 m s)
    (h : Ev (Gear.Has k s x)) (ox : Gear.Pace true big k t x r) (l : u ≤ t - m) :
    Gear.Pace true big k u (DSS.op a x) r :=
  ox.upgrade fun _ g => (ha.cost hs h g l).rcongr (Ev.all (one_mul _))

end

lemma Chord.cost (ha : Chord k m d A) (hs : Ready 4 m s)
    (h : Ev (Gear.Has k s f)) (ox : Gear.O k t f r) (l : u ≤ t - m) :
    Gear.O k u (op A f) (d * r) :=
  let ⟨g, c⟩ := op_bound ha.sym ha.reality hs h ox.has
  (thru_symbol ox ha.nn g c).lower l

lemma Chord.bound (ha : Chord k m 1 A) (hs : Ready 4 m s)
    (h : Ev (Gear.Has k s f)) (ox : Gear.Pace true big k t f r) (l : u ≤ t - m) :
    Gear.Pace true big k u (op A f) r :=
  ox.upgrade fun _ g => (ha.cost hs h g l).rcongr (Ev.all (one_mul _))

lemma Tone.temp (ha : Tone k m d a) : Ev (∃ C, Temper m C a) :=
  let ⟨_, _, t⟩ := ha.sym.temper; t.mono fun h => ⟨_, h⟩

lemma Chord.temp (ha : Chord k m d A) : Ev (∃ C, GridBd m C A) :=
  let ⟨_, _, t⟩ := symbol_growth ha.sym; t.mono fun h => ⟨_, h⟩

namespace Coat

abbrev ink (p : Coat) (s r : ℝ) (z : Loc) : ℂ := p.bar s r z

/-- Energy test with boost `r`; on smooth tests this adds `r • id`
(`lab_add`). -/
abbrev lab (p : Coat) (s r : ℝ) (f : Met) : Met := DSS.op (p.ink s r) f

end Coat

namespace Crest

lemma melody (h : Crest I k b g p) : Tone k (-1) 1 p.ia :=
  ⟨h.ia, h.style.mono fun w => w.ia_real, Ev.all zero_le_one⟩
lemma harmony (h : Crest I k b g p) : Chord k (-2) 1 p.tail :=
  ⟨h.tail, h.style.mono fun w => w.tail_real, Ev.all zero_le_one⟩
lemma ink (h : Crest I k b g p) (hs : s ∈ I) (r : ℝ) :
    Tone k (2 * s) 1 (p.ink s r) :=
  ⟨(h.bar hs r).clm Complex.ofRealCLM,
    h.style.mono fun w => w.bar_real hs r, Ev.all zero_le_one⟩

end Crest

/-! ### The high multiplier -/

lemma Crest.spec (h : Crest I k b g p) : Ev (∀ x, Has k 20 x → High k p x = p.high x) := by
  evt [h.melody.temp, h.harmony.temp] with u v
  obtain ⟨_, u⟩ := u
  obtain ⟨_, v⟩ := v
  intro x hx
  refine Hamel.extend_eq _ _ has_zero Has.add (fun c {_} a => a.smul c) ?_ ?_ hx
  · intro y z a b
    unfold Coat.high
    rw [u.op_add (ready (by norm_num)) a.2.2 b.2.2,
      v.op_add (ready (by norm_num)) a.2 b.2, add_add_add_comm]
  · intro c y _
    unfold Coat.high
    rw [DSS.op_smul_right, op_smul, smul_add]

lemma Coat.Style.scale_high {k : ℕ} {p : Coat} (h : Style true k I p)
    {t : ℝ} (ht : 0 < t) (f : Met) :
    Gear.scale t (p.high f) = p.high (Gear.scale t f) := by
  funext x
  change DSS.op _ _ (t • x) + op _ _ (t • x) =
    DSS.op _ _ x + op _ _ x
  rw [DSS.op_dilate _ _ ht,
    show (fun z : Loc => p.ia (t • z.1, z.2)) = p.ia from funext fun _ => (h.stat_high ht _ _).1]
  apply congrArg
  unfold op
  funext i j
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [DSS.op_dilate _ _ ht]
  simp only [PDO.entry, (h.stat_high ht _ _).2]
  rfl

lemma Crest.high_eq (h : Crest I k b g p) (hf : Ev (Has k 20 f)) :
    Ev (High k p f = p.high f) := by
  evt [h.spec, hf] with e hf; exact e _ hf

lemma Crest.high_sym (h : Crest I k b g p) (hf : Ev (Has k 20 f)) :
    Ev ((High k p f).Symm) := by
  evt [h.high_eq hf, h.style, h.melody.temp, hf] with e s a hf
  rw [e]
  exact (scalar_symm a.choose_spec (ready (by norm_num)) hf).add
    (op_symm (fun _ z => s.tail_comm z) hf.1)

lemma Crest.high_bound (h : Crest I k b g p) (hf : Ev (Has k 20 f))
    (x : Gear.Pace true big k s f r) :
    Gear.Pace true big k (s + 1) (High k p f) r := by
  have g := hf.mono fun f => f.2
  apply Gear.Pace.congr _ ((h.high_eq hf).mono Eq.symm)
  exact (h.melody.bound (ready (by norm_num)) g x ¤).add
    (h.harmony.bound (ready (by norm_num)) g x ¤)

/-! ### Full right multiplier -/

variable {L L' : ℋ LiftOp} {n : ℕ} {v : Bool} {e : ℋ ℝ}

lemma Load.bound (l : Load n v k e L) (x : Gear.Pace true big k 0 f r) :
    Gear.Pace true big k n (L f) r :=
  x.upgrade fun _ g => (l f x.has).2.dom g.norm_dom g.nn

lemma route_valid (h : Crest I k b g p) (l : Load n v k e L)
    (hf : Ev (Has k 20 f)) : Ev ((route k p L f).Allowed v e) := by
  evt [h.high_sym hf, (l _ (hf.mono fun f => f.2.lower (by norm_num))).1] with a b
  rw [route_eq]
  exact Cell.Allowed.add ⟨a, Cmd.Allowed.zero⟩ b.1

lemma route_cmd (l : Load n v k e L) (x : Gear.Pace true big k 0 f r) :
    Gear.Pace true big k n (route k p L f).cmd r :=
  (l.bound x).fst.snd.congr (Ev.all (zero_add _).symm)

lemma route_bound (h : Crest I k b g p) (l : Load n v k e L) (hf : Ev (Has k 20 f))
    (x : Gear.Pace true big k s f r) (hs : 0 ≤ s) (hi : s + 1 ≤ n) :
    Gear.Pace true big k (s + 1) (route k p L f) r :=
  ((h.high_bound hf x).prod (Gear.pace_zero x.nn)).add ((l.bound (x.lower hs)).fst.lower hi)

lemma route_lead (h : Crest I k b g p) (l : Load n v k e L) (hf : Ev (Has k 20 f))
    (x : Gear.Pace true big k s f r) (hs : 0 ≤ s) (hi : s + 2 ≤ n) :
    Gear.Pace true big k (s + 2) ((route k p L f).g - DSS.op p.ia f) r := by
  apply ((h.harmony.bound (ready (by norm_num)) (hf.mono fun f => f.2) x ¤).add
    ((l.bound (x.lower hs)).fst.fst.lower hi)).congr
  evt [h.high_eq hf] with q
  change _ = High k p f + (L f).1.1 - _
  rw [q, Coat.high, add_assoc, add_sub_cancel_left]

lemma route_reg (h : Crest I k b g p) (l : Load n v k e L)
    (f' : Ev (Has k s f)) (lo : 20 ≤ s) (hi : s + 1 ≤ n) :
    Ev (Gear.Has k (s + 1) (route k p L f)) :=
  (route_bound h l (f'.mono fun f => f.lower lo)
    (Gear.big_norm (f'.mono fun f => f.2)) ¤[lo] hi).has

lemma route_scale {a : ℋ Red.Anchor} (h : Crest I k b g p)
    (e : Still I k a p L) :
    Ev (∀ f, Has k 20 f → ∀ t, 0 < t →
      route k p L (Gear.scale t f) = Gear.scale t (route k p L f)) := by
  evt [e.high, e.low, h.spec] with s l q
  intro f hf t ht
  have sf : Has k 20 (Gear.scale t f) := ⟨hf.1.scale t, hf.2.scale ht⟩
  rw [route_eq, route_eq, q _ hf, q _ sf, l _ (hf.2.lower (by norm_num)) _ ht,
    Gear.scale_add, ← s.scale_high ht]
  rfl

/-! ### Change of right multiplier -/

variable {b' g' : ℋ Met} {j : ℕ}

lemma Shift.high (l : Shift j k p L p' L' d)
    (h : Crest I k b g p) (h' : Crest I k b' g' p')
    (hf : Ev (Has k 20 f)) (x : Gear.O k s f r) :
    Gear.O k (s + 1) (High k p' f - High k p f) (d * r) := by
  obtain ⟨c, w⟩ := l.symbols h h'
  have a : Tone k (-1) d (p'.ia - p.ia) := ⟨c,
    (h'.melody.reality.and h.melody.reality).mono fun e => ⟨e.1.1.sub e.2.1, e.1.2.sub e.2.2⟩, l.nn⟩
  have b : Chord k (-2) d (p'.tail - p.tail) := ⟨w,
    (h'.harmony.reality.and h.harmony.reality).mono fun e => e.1.sub e.2, l.nn⟩
  have r := ready (m := -1) (by norm_num)
  have t := ready (m := -2) (by norm_num)
  have y := hf.mono fun f => f.2
  apply ((a.cost r y x ¤).add (b.cost t y x ¤)).congr
  evt [y, h.high_eq hf, h'.high_eq hf, h.melody.temp, h'.melody.temp,
    h.harmony.temp, h'.harmony.temp]
    with y q q' u u' v v'
  rw [u'.choose_spec.sub_op u.choose_spec r y.2,
    v'.choose_spec.sub_op v.choose_spec t y, q, q', sub_add_sub_comm]; rfl

lemma Shift.lift (l : Shift j k p L p' L' d) (x : Gear.O k 0 f r) :
    Gear.O k j (L' f - L f) (d * r) :=
  (l.low f x.has).dom (x.norm_dom.mul_left _) (by evt [l.nn, x.nn] with a b; exact mul_nonneg a b)

lemma Shift.flight (l : Shift j k p L p' L' d)
    (h : Crest I k b g p) (h' : Crest I k b' g' p') (hf : Ev (Has k 20 f))
    (x : Gear.O k s f r) (hs : 0 ≤ s) (ht : t ≤ s + 1) (hj : t ≤ j) :
    Gear.O k t (route k p' L' f - route k p L f) (d * r) := by
  have a := (l.high h h' hf x).lower ht
  have c : Gear.O k t (((High k p' f, 0) : Cell) - (High k p f, 0)) (d * r) :=
    a.prod (Gear.pace_refl a.nn)
  exact (c.add ((l.lift (x.lower hs)).fst.lower hj)).congr (Ev.all (sub_add_sub_comm ..))

lemma Shift.flight_tiny (l : Shift j k p L p' L' d)
    (h : Crest I k b g p) (h' : Crest I k b' g' p') (hf : Ev (Has k 20 f))
    (x : Gear.o k s f 1) (hs : 0 ≤ s) (ht : t ≤ s + 1) (hj : t ≤ j) :
    Gear.o k t (route k p' L' f - route k p L f) d := by
  obtain ⟨e, c, _, r⟩ := x.factor
  have a := l.flight h h' hf ((Gear.pace_big r).rcongr (Ev.all (mul_one _))) hs ht hj
  exact (a.rcongr (Ev.all (mul_comm ..))).tiny_mul c l.nn

/-! ## Energy bookkeeping -/

section
variable {x y z : ℋ ℝ}

/-- x ≤ y modulo little-oh. Used with positive scales. -/
def Below (x y d : ℋ ℝ) := ∃ e : ℋ ℝ, Soft e d ∧ Ev (x ≤ y + e)

lemma Below.of_le (hd : Ev (0 < d)) (h : Ev (x ≤ y)) : Below x y d :=
  ⟨_, soft_zero hd, h.mono fun a => a.trans_eq (add_zero _).symm⟩

lemma Below.adjust (a : Below x y d) (b : Soft (y - z) d) : Below x z d := by
  obtain ⟨_, s, a⟩ := a
  exact ⟨_, b.add s, a.mono fun h => by rwa [← add_assoc, add_sub_cancel]⟩

lemma Below.eps (a : Below x y d) (hd : Ev (0 ≤ d)) {C : ℝ} (c : 0 < C) :
    Ev (x ≤ y + C * d) := by
  obtain ⟨_, s, a⟩ := a
  evt [a, s.eps hd _ c] with h l
  exact h.trans (add_le_add le_rfl l)

lemma Below.penalty {C : ℝ} (b : Soft z d) (h : Ev (x - C * z ^ 2 ≤ y)) :
    Below x y (d ^ 2) :=
  ⟨_, by dominance only [b], h.mono fun l => sub_le_iff_le_add.mp l⟩

end

/-- Coercivity on defects: at level `s`, on tests whose level-`t` size
is negligible on the budget `r`. Gives coercivity with a lower-order
error (typically `t < s`). -/
def Leak (k : ℋ ℕ) (s t : ℝ) (Q : ℋ (Met → ℝ)) :=
  ∃ a > (0 : ℝ), ∀ (f : ℋ Met) (r : ℋ ℝ), Ev (Test k f) → Ev (0 < r) →
    Gear.O k s f r → Gear.o k t f r →
      Below (a * Mn k s f ^ 2) (Q f) (r ^ 2)

variable {Q : ℋ (Met → ℝ)}

lemma Leak.loss (l : Leak k s t Q) {C : ℋ ℝ} (hc : Huge C) :
    Ev (∀ f, Test k f → 1 / C * Mn k s f ^ 2 ≤ Q f + C * Mn k t f ^ 2) := by
  obtain ⟨a, ha, h⟩ := l
  refine Ev.forall_imp.mpr fun f hf => ?_
  by_contra n
  -- Normalize by the gap (so the higher norm is controlled and the lower negligible).
  let r : ℋ ℝ := √(a * Mn k s f ^ 2 - Q f)
  have b : Ev (0 < r ∧ a * Mn k s f ^ 2 - Q f = r ^ 2 ∧
      a / 2 * Mn k s f ^ 2 ≤ r ^ 2 ∧ C * Mn k t f ^ 2 ≤ r ^ 2) := by
    evt [Ev.not_iff.mpr n, hc.pos, hc.tiny (half_pos ha)] with l p half
    have l := (not_le.mp l).trans_le (mul_le_mul_of_nonneg_right half (sq_nonneg _))
    have u := mul_nonneg (half_pos ha).le (sq_nonneg (Mn k s f))
    have v := mul_nonneg p.le (sq_nonneg (Mn k t f))
    have w : 0 < a * Mn k s f ^ 2 - Q f := ¤[v, u, l]
    unfold r; rw [Real.sq_sqrt w.le]
    exact ⟨Real.sqrt_pos.mpr w, rfl, ¤[v, l], ¤[u, l]⟩
  have p := b.mono And.left
  have u : ordinary.Dom (Mn k s f) r := by
    dominance only [ha, b.mono (fun e => e.2.2.1), p]
  have v : Soft (Mn k t f) r := by
    dominance only [p, b.mono (fun e => e.2.2.2), hc.soft, hc.pos]
  have nn := p.mono fun h => h.le
  obtain ⟨_, w, d⟩ := h f r hf p ((Gear.big_norm (hf.mono fun f => (f _).2)).dom u nn)
    (Gear.little (hf.mono fun f => (f _).2) v nn)
  refine Ev.not_iff.mp ?_ (w.lt (Ev.all (sq_nonneg _)))
  evt [b, d]
  rw [← b.2.1]; exact not_lt_of_ge (sub_le_iff_le_add'.mpr d)

/-- Coercivity with a leakage cost. -/
lemma Leak.bound (l : Leak k s t Q) :
    ∃ C > (0 : ℝ), Ev (∀ f, Test k f → 1 / C * Mn k s f ^ 2 ≤ Q f + C * Mn k t f ^ 2) :=
  uniform_cost fun _ h => l.loss h

namespace Coat

abbrev hear (p : Coat) (k : ℕ) (s r : ℝ) (f : Met) : Met →ₗ[ℝ] ℝ :=
  pairLin k (p.lab s r f)

end Coat

lemma pair_dom {x : ℋ Met} (h : Gear.O k s f d) (l : Gear.O k t x r) (c : 0 ≤ s + t) :
    ordinary.Dom (pairLin k f x) (d * r) := by
  obtain ⟨C, p, b⟩ := pair_bound s
  have a := l.lower (show -s ≤ t from ¤[c])
  have e : Ev (|pairLin k f x| ≤ C * Mn k s f * Mn k (-s) x) := by
    evt [h.has, a.has] with g v
    rw [pairLin_eq g v]
    exact b g v
  have g : ordinary.Dom (Mn k s f * Mn k (-s) x) (d * r) :=
    h.norm_dom.mul_real a.norm_dom
  dominance only [e, g, p]

lemma pair_soft {x : ℋ Met} (h : Gear.O k s f d) (l : Gear.o k t x r) (c : 0 ≤ s + t)
    (p : Ev (0 < d * r)) :
    Soft (pairLin k f x) (d * r) := by
  obtain ⟨_, v, _, b⟩ := l.factor
  have a := pair_dom h (Gear.pace_big b) c
  dominance only [a, v.soft, p]

namespace Crest

variable {α : ℝ}

lemma lab_O (h : Crest I k b g p) (hs : s ∈ I)
    (hf : Ev (Test k f)) (x : Gear.Pace true big k t f r) (l : u ≤ t - 2 * s) :
    Gear.Pace true big k u (p.lab s α f) r :=
  (h.ink hs α).bound le_rfl (hf.mono fun f => (f _).2) x l

lemma hear_soft (h : Crest I k b g p) (hs : s ∈ I)
    (hf : Ev (Test k f)) (x : Gear.O k s f r) {y : ℋ Met}
    (z : Gear.o k s y r) (q : Ev (0 < r)) :
    Soft (p.hear k s α f y) (r ^ 2) := by
  simp only [sq]
  exact pair_soft (h.lab_O hs hf x (u := -s) ¤) z ¤ (q.mono fun a => mul_pos a a)

lemma lab_channel (h : Crest I k b g p) (hs : s ∈ I) (α : ℝ) :
    Ev (Channel k (p.lab s α)) :=
  op_channel (h.ink hs α).sym (h.ink hs α).reality

end Crest

lemma Crest.lab_zero (h : Crest I k b g p) : Ev (∀ f, Test k f → p.lab 0 0 f = f) := by
  evt [h.style] with a
  intro f hf
  exact (DSS.op_sym_congr f (a := p.ink 0 0) (b := 1) (fun z hz => by
    rw [Coat.ink, Coat.bar, a.key_zero hz, add_zero, Complex.ofReal_one]; rfl)).trans
      (DSS.op_id' le_rfl (hf _).2.2 (hf 0).2.1)

lemma Crest.lab_add (h : Crest I k b g p) (hs : s ∈ I) (α : ℝ) :
    Ev (∀ f, Test k f → p.lab s α f = p.lab s 0 f + α • f) := by
  evt [(h.ink hs α).temp, (h.ink hs 0).temp] with a b
  intro f hf
  unfold Coat.lab
  rw [← sub_eq_iff_eq_add', ← a.choose_spec.sub_op b.choose_spec le_rfl (hf _).2.2,
    show p.ink s α - p.ink s 0 = α • (1 : Loc → ℂ) by
      funext z
      rw [Pi.sub_apply, Coat.ink, Coat.ink, ← Complex.ofReal_sub, Coat.bar, Coat.bar, add_zero,
        add_sub_cancel_left, Pi.smul_apply, Complex.real_smul, Pi.one_apply, mul_one],
    DSS.op_smul_left, DSS.op_id' le_rfl (hf _).2.2 (hf 0).2.1]

lemma Crest.lab_clear (h : Crest I k b g p) (hs : s ∈ I) (α : ℝ)
    {C : ℋ ℝ} (d : Huge C) :
    Ev (Clear k s (p.lab s α) C) := by
  obtain ⟨A, c, l⟩ := op_clear (h.ink hs α).sym (h.ink hs α).reality
  change ordinary.Dom A 1 at c
  evt [l, (d.soft.left c).le (d.pos.mono fun p => p.le)] with l j
  exact l.mono j

/-! ## Separation

Construct `R` of order −2 such that ⟨B_s (R f), f⟩ controls level s−1,
for the test operators `B_s` (lab at level s with sufficiently large boost).
Choose `R` common across levels, to allow combining tests also.
-/

def weight (z : Loc) : ℂ := (br z.2 ^ (-2 : ℝ) : ℝ)
def rise (f : Met) := DSS.op weight f

lemma weight_tone : Tone k (-2) 1 weight :=
  ⟨(std.br_rpow _).clm Complex.ofRealCLM,
    Ev.all ⟨fun x _ ξ => by simp only [weight, Torus.br_neg, Complex.conj_ofReal], fun _ _ => rfl⟩,
    Ev.all zero_le_one⟩

lemma Test.rise_test {k : ℕ} {f : Met} (h : Test k f) : Test k (rise f) := by
  have w := weight_tone (k := k)
  have sy := scalar_symm (Ev.const_iff.mp w.temp).choose_spec le_rfl (h _)
  exact fun s => ⟨sy, Ev.const_iff.mp (w.bound le_rfl (Ev.all (h _).2) (h s).2.bounded ¤).has⟩

lemma one_tone : Tone k 0 1 (fun [Cur] => (1 : Loc → ℂ)) :=
  ⟨DSS.Regime.S.fixed _, Ev.all ⟨fun _ _ _ => (map_one _).symm, fun _ _ => rfl⟩, Ev.all zero_le_one⟩

lemma Tone.cal {a : ℋ (Loc → ℂ)} (h : Tone k s 1 a) :
    Cal std k 1 s 1 (DSS.op a) (scalar a) :=
  (Sharp.of_standard h.sym).cal h.reality

def pop (p : Coat) (s : ℝ) (z : Loc) : Sheet :=
  Sheet.test z.1 (scalar 1 z)
    (Sheet.hash (scalar (p.ink s 0) z) (Sheet.sub (weight z • 1)))

lemma pop_sub (p : Coat) (s : ℝ) (z : Loc) :
    pop p s z = Sheet.sub ((p.key s z * br z.2 ^ (-2 : ℝ)) • (1 : Staff)) := by
  rw [pop, Sheet.test, Sheet.hash_subSheet, Sheet.hash_subSheet, Sheet.hash_subSheet]
  change Sheet.sub (star ((1 : ℂ) • (1 : Staff)) *
    (1 * ((p.ink s 0 z • (1 : Staff)) * (weight z • 1)))) = _
  rw [one_smul, star_one, one_mul, one_mul, Coat.ink, Coat.bar, add_zero, weight,
    Complex.coe_smul, Complex.coe_smul, smul_mul_assoc, one_mul, smul_smul]

lemma pop_bound {p : Coat} {s c : ℝ} {z : Loc} (h : br z.2 ^ (2 * s) / c ≤ p.key s z) (v) :
    c⁻¹ * br z.2 ^ (2 * (s - 1)) * size v ≤ qeval v (pop p s z).q := by
  rw [pop_sub]; change _ ≤ qeval v (_ • (1 : Staff))
  rw [map_smul, smul_eq_mul, qeval_one, show 2 * (s - 1) = 2 * s + -2 by ring,
    Real.rpow_add (Torus.br_pos _),
    ← mul_assoc, ← div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (Torus.br_pos _).le _))
    (size_nonneg _)

/-- Pair the regularizer `rise` with the unboosted test. Positivity by
the calculus; use the slot of the subprincipal in the estimate, i.e.,
enter `rise` as pure subprincipal in the sheet calculation. -/
lemma Crest.rise_leak (h : Crest I k b g p) (hs : s ∈ I) (hk : Ev (0 < k)) (t : ℝ) :
    Leak k (s - 1) t (fun f => p.hear k s 0 (rise f) f) := by
  obtain ⟨c, n, a⟩ := uniform_cost
    (P := fun c => ∀ z : Loc, z.1 ≠ 0 → br z.2 ^ (2 * s) / c ≤ p.key s z)
    (fun _ d => h.key_cost hs d)
  let Q : ℋ (Met → ℝ) := fun f => pair k (DSS.op 1 f) (p.lab s 0 (rise f))
  have m := (h.ink hs 0).cal
  have v := (cal_sub_scalar (k := k) (m := -1)
    ((weight_tone (k := k)).sym.mono (by norm_num) .refl) weight_tone.reality)
  have F : Form std k (2 * (s - 1) + 1) 1 Q (pop p s) :=
    (one_tone.cal.form (m.comp v)).mono ¤ (by
      change ordinary.Dom _ _; dominance only)
  obtain ⟨η, e, j⟩ := form_positive (s - 1) c⁻¹ (inv_pos.mpr n)
  obtain ⟨C, u⟩ := j _ _ _ hk F
    (Ev.all fun z _ => by rw [pop_sub]; change star (0 : Staff) = -0; rw [star_zero, neg_zero])
    ⟨0, a.mono fun d z hz _ => pop_bound (d z hz)⟩
  refine ⟨η, e, fun f r hf pos x z => Below.penalty
    ((x.squeeze z (show s - 1 - 0.5 < s - 1 from ¤)).norm_soft pos) (C := C) ?_⟩
  evt [u, hf, h.lab_channel hs 0] with u hf ch
  unfold Coat.hear
  rw [pairLin_comm, pairLin_eq (hf 0).2 (ch.reg hf.rise_test)]
  have e := u f hf
  unfold Q at e
  rwa [DSS.op_id' le_rfl (hf _).2.2 (hf 0).2.1] at e

/-- Candidate for `R`. -/
def jump (A : Atom.Choir) (D : ℝ) (k : ℕ) (f : Met) := rise f + D • A.proj k f

lemma proj_O (A : Atom.Choir) (hk : Ev (0 < k)) {big} {f : ℋ Met} {r : ℋ ℝ}
    (h : Gear.Pace true big k s f r) (t : ℝ) :
    Gear.Pace true big k t (A.proj k f) r := by
  obtain ⟨C, c, u⟩ := A.proj_bound s t
  apply h.upgrade
  intro d v
  have w : Gear.O k t (A.proj k f) (Gear.norm k s f) :=
    ⟨C, c, (hk.and v.has).mono fun a => u a.1 a.2⟩
  exact w.dom v.norm_dom v.nn

lemma jump_reg (A : Atom.Choir) (D : ℝ) (hk : Ev (0 < k)) (s : ℝ)
    {C : ℋ ℝ} (c : Huge C) :
    Ev (Reg k s (jump A D k) C) := by
  refine Ev.forall_imp.mpr fun f hf => ?_
  have g t := hf.mono fun f => (f t).2
  have y := Gear.big_norm (g (s - 1))
  have e : Gear.O k (s + 1) (jump A D k f) (Mn k (s - 1) f) :=
    (weight_tone.bound le_rfl (g _) y ¤).add ((proj_O A hk y _).const_smul D)
  evt [hk, hf, c.bound e.norm_dom y.nn] with hk hf b
  exact ⟨hf.rise_test.add ((A.test_proj hk _).smul _), le_trans (le_abs_self _) b⟩

-- Adding a smoothing operator doesn't change coercivity on defects.

lemma Crest.jump_leak (h : Crest I k b g p) (A : Atom.Choir) (D : ℝ)
    (hk : Ev (0 < k)) (hs : s ∈ I) :
    Leak k (s - 1) (0 - 1) (fun f => p.hear k s 0 (jump A D k f) f) := by
  obtain ⟨η, n, l⟩ := h.rise_leak hs hk (0 - 1)
  refine ⟨η, n, fun f r hf c x z => (l f r hf c x z).adjust ?_⟩
  have u : Ev (Test k (D • A.proj k f)) := hk.mono fun a => (A.test_proj a _).smul _
  have y : Gear.o k (1 - s) (p.lab s 0 (D • A.proj k f)) r :=
    h.lab_O hs u ((proj_O A hk z (s + 1)).const_smul D) ¤
  simp only [sq]
  have v := pair_soft x y ¤ (c.mono fun p => mul_pos p p)
  apply v.neg.congr
  evt [h.lab_channel hs 0, hf, u] with a hf u
  unfold Coat.hear jump
  rw [a.add hf.rise_test u, map_add, LinearMap.add_apply, sub_add_cancel_left,
    pairLin_comm k f]

lemma absorb {a C : ℝ} (ha : 0 < a) (hc : 0 < C) (l : t < s) :
    ∃ (A : Atom.Choir) (D : ℝ), ∀ k, 0 < k → ∀ f, Test k f →
      C * Mn k t f ^ 2 ≤ a * Mn k s f ^ 2 + D * A.obs k f := by
  obtain ⟨A, K, _, u⟩ := Atom.detection l (div_pos ha hc)
  exact ⟨A, C * K, fun _ hk _ hf =>
    (mul_le_mul_of_nonneg_left (u hk (hf s)) hc.le).trans_eq (by
      rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hc.ne', mul_assoc C])⟩

-- Choose that smoothing term to get actual coercivity at the base.

lemma Crest.jump_base (h : Crest I k b g p) (hk : Ev (0 < k)) :
    ∃ A D, ∃ c > (0 : ℝ), Ev (Loud k (0 - 1) (jump A D k) id c) := by
  obtain ⟨C, c, u⟩ := (h.rise_leak h.zero hk (-2)).bound
  have m := half_pos (one_div_pos.mpr c)
  obtain ⟨A, D, w⟩ := absorb m c (show (-2 : ℝ) < 0 - 1 by norm_num)
  refine ⟨A, D, _, m, ?_⟩
  evt [hk, u, h.lab_zero] with hk u z
  intro f hf
  have t := u f hf
  unfold Coat.hear at t
  rw [z _ hf.rise_test] at t
  have v := (A.test_proj hk f)
  unfold jump
  rw [id_eq,
    map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    pairLin_comm _ (A.proj k f),
    pairLin_eq (hf 0).2 (v 0).2, A.pair_proj hk (hf 0).2]
  linarith only [t, w k hk f hf]

/-- Absorb the leakage cost by adding a multiple of a lower-level coercive
form. Used for separation here and for the linearized equation in Concert. -/
lemma Crest.climb (h : Crest I k b g p) (hs : s ∈ I) (x y : ℋ (Met → Met))
    {t u : ℝ}
    (reg : Ev (∀ f, Test k f → Test k (x f)))
    (l : Leak k u t (fun f => p.hear k s 0 (x f) (y f)))
    (base : ∃ c > (0 : ℝ), Ev (Loud k t x y c)) :
    ∀ᶠ α in atTop, ∀ D : ℋ ℝ, Huge D →
      Ev (Loud k u (p.lab s α ∘ x) y (1 / D)) := by
  obtain ⟨C, j, l⟩ := l.bound
  obtain ⟨c, d, v⟩ := base
  refine (eventually_ge_atTop (C / c)).mono fun α hα D hd => ?_
  evt [reg, l, v, h.lab_add hs α, hd.tiny (one_div_pos.mpr j)] with r l v e b
  refine Loud.less ?_ b
  intro f hf
  rw [Function.comp_apply, e _ (r f hf), map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul]
  exact (l f hf).trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_right
    ((div_le_iff₀ d).mp hα) (sq_nonneg _)).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (v f hf) ((div_pos j d).le.trans hα))))

/-- Cost and separation estimates for one test operator. -/
structure Tune (k : ℕ) (s : ℝ) (B R : Met → Met) (C : ℝ) : Prop where
  clear : Clear k s B C
  sep : Loud k (s - 1) (B ∘ R) id (1 / C)
  reg : Reg k s R C

lemma Tune.focus {k : ℕ} {B R : Met → Met} {C}
    (h : Tune k s B R C) (hk : 0 < k) : Focus k s B R :=
  h.clear.focus hk h.sep h.clear.pos h.reg

/-- Common regularizer: the tune conditions for every (standard) level,
sufficiently large standard boost. -/
lemma Crest.relay (h : Crest I k b g p) (hk : Ev (0 < k)) :
    ∃ R : ℋ (Met → Met), ∀ s ∈ I, ∀ᶠ α in atTop, ∀ C : ℋ ℝ, Huge C →
      Ev (Tune k s (p.lab s α) R C) := by
  obtain ⟨A, D, base⟩ := h.jump_base hk
  refine ⟨jump A D k, fun s hs => ?_⟩
  have r := jump_reg A D hk s huge_index
  have e := h.climb hs _ id (r.mono fun b f hf => (b f hf).1) (h.jump_leak A D hk hs) base
  refine e.mono fun α v C hc => ?_
  evt [h.lab_clear hs α hc, v C hc, jump_reg A D hk s hc] with u l a
  exact ⟨u, l, a⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve
