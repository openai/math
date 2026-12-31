module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Kick.Act.Single
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabGenericWavesFocusStationary
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc

/-!
# Mixed ray cost

Cd4–5. The drift, or corrected mixed-action term, can be evaluated using
the symmetric Hamiltonian identity (`Valid.mixed_formula` in `Ham`).
We compute the integrand, substituting the exact representations of
single variations from `Single`, and get two phases -- sum and
difference phase. We show that with carrier amplitudes as in `Waves.Signal`,
in resonant data the difference-phase cost amplitude leads with the complexified interaction
symbol (β) of those inputs.

Stationary phase then gives a localized spark, glowing in the sense
of our sampling API; we get a precise identification of its tag (from
the mixed symbol at the varying stationary point) and its launch
frequency covector (from the difference phase). We have an exact
spark description for the resonant part, and nonstationary waves
are negligible to all orders.

Putting everything together, we prove the two-probe slab action
theorems (`strike_zero`, `strike_accent`). The next stage is to
arrange a menu of probes in the geometry of a private passage and
apply these theorems to relevant pairs simultaneously.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Kick.Act

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions

section

open Bichar EAlg EAlg.Reduced EAlg.Reduced.Interaction Waves
open Ultra _root_.Filter _root_.Set
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

inductive Chord | plus | minus

variable {E F : Type}

def Chord.join [AddCommGroup E] (b : Chord) (x y : E) :=
  match b with | .plus => x + y | .minus => x - y

def Chord.tint [Neg E] (b : Chord) (x : E × E) :=
  match b with | .plus => x | .minus => flick x

def both (x : E × E) (y : F × F) : (E × F) × (E × F) :=
  ((x.1,y.1),(x.2,y.2))

lemma fly_add [UIdx] (x y : ℝ) : fly (x + y) = fly x * fly y := by
  rw [fly, Complex.ofReal_add, mul_add, Complex.exp_add]; rfl

lemma fly_sub [UIdx] (x y : ℝ) : fly (x - y) = fly x * conj (fly y) := by
  rw [sub_eq_add_neg, fly_add]
  simp [fly, ← Complex.exp_conj]

/-! ## Cost amplitude

We use the amplitude convention of `Single` (real and imaginary
parts in a pair). A single input to the interaction cost will consist
of the field variation and the ray variation (`Input`); packaged
as amplitudes in `wing`.

As a function of these inputs as well as the mixed-field amplitude,
the cost amplitude is `total`. This directly implements the integrand
of the symmetric Hamiltonian formula:

* the first stage-Hessian term gives the field-root Hessian (on paired
  field and momentum inputs) and a field-root first derivative term
  on the mixed field, via exact mixed variation of our field parametrization;
* the subtracted position-position Hessian is purely a background term;
* there's also the cutoff correction term.

`form` handles the terms bilinear in the single inputs, so we can use
`duet` (complexification of a real bilinear form) directly for those.
-/

abbrev Air (E : Type) := E × E
abbrev Input := Ten ℝ × Phase
abbrev Args := TPair × Air Input × Air Input

def changeState : Input →ₗ[ℝ] State :=
  (LinearMap.fst ..).prod ((LinearMap.snd ..).comp (LinearMap.snd ..))

namespace Rig

variable (r : Rig)

def seat (x : Scan) : Inputs ℝ × Phase :=
  ((x.1.1,x.1.2,x.2),r.roll x)

def offs : Input →ₗ[ℝ] (Inputs ℝ × Phase) :=
  (0 : Input →ₗ[ℝ] Inputs ℝ).prod (((LinearMap.fst ..).comp (LinearMap.snd ..)).prod 0)

def bend (x : Scan) := Hess (stage r.slow) (r.seat x)

def form (x : Scan) : Input →ₗ[ℝ] Input →ₗ[ℝ] ℝ :=
  r.χ x.2 •
    ((ddroot (r.state x)).toLinearMap₁₂.compl₁₂ changeState changeState -
      (r.bend x).toLinearMap₁₂.compl₁₂ offs offs)
  + deriv r.χ x.2 • tautB.toLinearMap₁₂.compl₁₂ (LinearMap.snd ..) (LinearMap.snd ..)

lemma form_apply (x : Scan) (a b : Input) :
    r.form x a b = r.χ x.2 *
      (ddroot (r.state x) (changeState a) (changeState b) - r.bend x (offs a) (offs b))
      + deriv r.χ x.2 * tautB a.2 b.2 :=
  rfl

def part (x : Scan) := duet (fun a b => r.form x a b)

def total (s : Chord) (x : Scan) (z : Args) :=
  r.χ x.2 • sound (r.state x) z.1 + r.part x z.2.1 (s.tint z.2.2)

lemma total_zero (s : Chord) {x : Scan} (h : r.χ =ᶠ[𝓝 x.2] 0) (z : Args) :
    r.total s x z = 0 := by
  apply Complex.ext <;>
  simp [total,part,duet,form_apply,h.self_of_nhds,h.deriv_eq]

variable {r}

private lemma stage_cd (g : ℝ → Met) (z : Inputs ℝ × Phase)
    (h : FamilyAt ∞ g (z.1.1,tx z.1.2.2 z.2.1)) (n : z.2.2 ≠ 0) :
    ContDiffAt ℝ ∞ (stage g) z :=
  (cd_ham h.sliced_near.self_of_nhds n).comp z
    (f := fun y => (g y.1.1 (tx y.1.2.2 y.2.1),y.2.2))
    ((h.cd.comp z (f := fun y => (y.1.1,tx y.1.2.2 y.2.1))
      (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.snd.tx contDiffAt_snd.fst))).prodMk
        contDiffAt_snd.snd)

lemma Fit.bend_cd {x : Scan} (h : r.Fit x) : ContDiffAt ℝ ∞ r.bend x := by
  have d := stage_cd r.slow (r.seat x) h.family h.lives.finish.2
  exact ((d.fderiv_right (by simp : ∞ + 1 ≤ (∞ : ℕ∞ω))).fderiv_right (by simp)).comp (f := r.seat) x
    ((contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.prodMk contDiffAt_snd)).prodMk h.roll_cd)

lemma Ready.form_cd [NormedAddCommGroup E] [NormedSpace ℝ E] (h : r.Ready)
    {x : E → Scan} {y : E} {a b : E → Input} (d : ContDiffAt ℝ ∞ x y)
    (da : ContDiffAt ℝ ∞ a y) (db : ContDiffAt ℝ ∞ b y) (f : r.Fit (x y)) :
    ContDiffAt ℝ ∞ (fun z => r.form (x z) (a z) (b z)) y := by
  have p := ((ddroot_cd f.test).comp _ f.state_cd).comp _ d
  have m := (p.clm_apply (da.fst.prodMk da.snd.snd)).clm_apply (db.fst.prodMk db.snd.snd)
  have e := offs.toContinuousLinearMap.contDiff (n := ∞)
  have n := ((f.bend_cd.comp _ d).clm_apply (e.comp_contDiffAt _ da)).clm_apply
    (e.comp_contDiffAt _ db)
  simp only [form_apply]
  exact ((h.window.cd.comp_contDiffAt _ d.snd).mul (m.sub n)).add
    (((ContDiff.deriv' (by simpa using h.window.cd) : ContDiff ℝ ∞ (deriv r.χ)).comp_contDiffAt _ d.snd).mul
      ((tautB.contDiff.comp_contDiffAt _ da.snd).clm_apply db.snd))

lemma Ready.total_cd (h : r.Ready) (s : Chord) {x : Scan} (f : r.Fit x) (z : Args) :
    ContDiffAt ℝ ∞ (Function.uncurry (r.total s)) (x,z) := by
  have d : ContDiffAt ℝ ∞ Prod.fst (x,z) := contDiffAt_fst
  have a : ContDiffAt ℝ ∞ (fun v => v.2.2.1) (x,z) := contDiffAt_snd.snd.fst
  have b : ContDiffAt ℝ ∞ (fun v => s.tint v.2.2.2) (x,z) := by
    have p : ContDiffAt ℝ ∞ (fun v => v.2.2.2) (x,z) := contDiffAt_snd.snd.snd
    cases s
    · exact p
    · exact p.fst.prodMk p.snd.neg
  have q := (h.form_cd d a.fst b.fst f).sub (h.form_cd d a.snd b.snd f)
  have u := (h.form_cd d a.fst b.snd f).add (h.form_cd d a.snd b.fst f)
  exact ((h.window.cd.comp_contDiffAt _ d.snd).smul
    (sound_cd (f.state_cd.comp (f := Prod.fst) (x,z) d) contDiffAt_snd.fst f.test)).add
      (Complex.equivRealProdCLM.symm.contDiff.comp_contDiffAt _ (q.prodMk u))

variable (r)

def tuneCross (s : Chord) (i : Color) : Hy (Sample → Ten ℂ) := match s with
  | .plus => r.p.plus i.1 i.2
  | .minus => r.p.minus i.1 i.2

def wing (i : Color) (b : Bool) : Hy (Scan → Air Input) :=
  fun x => both (r.painting b i x) (r.beat b i x)

/-- Amplitude of one of the two mixed-cost phases -- the sum
(`s = .plus`) or the difference (`s = .minus`). -/
def filterAmp (s : Chord) (i : Color) : Hy (Scan → ℂ) :=
  fun x => r.total s (r.down x)
    (r.pack (r.tuneCross s i) x, r.wing i false x, r.wing i true x)

def pairNote (s : Chord) (x : Scan) :=
  s.join (r.note false x) (r.note true x)

def pairRate (s : Chord) (x : Scan) :=
  s.join (r.rate false x) (r.rate true x)

def output (s : Chord) (i : Color) : Hy (Scan → ℂ) :=
  fun x => fly (r.pairNote s (r.down x)) * r.filterAmp s i x

def record (s : Chord) (i : Color) : Hy (Beam → ℂ) :=
  fun y => ∫ t in r.c..r.d, r.output s i (y,t)

namespace Ready
variable {r} (h : r.Ready) (ha : r.Audible) {t : ℝ}
include h

lemma cross_active (ht : t ∈ r.span) (s : Chord) (i : Color) :
    ActiveAmp (r.tuneCross s i) (r.event t) := by
  have a := (h.active ht).2.2 i.1 i.2
  cases s
  · exact a.1
  · exact a.2

lemma pair_cd (ht : t ∈ r.span) (s : Chord) :
    ContDiffAt ℝ ∞ (r.pairRate s) (r.shell t) := by
  cases s
  · exact (h.rate_cd ht false).add (h.rate_cd ht true)
  · exact (h.rate_cd ht false).sub (h.rate_cd ht true)

lemma pair_notes (ht : t ∈ r.span) (s : Chord) :
    ∀ᶠ x in 𝓝 (r.shell t), ContDiffAt ℝ ∞ (r.pairNote s) x ∧
      HasDerivAt (fun u => r.pairNote s (x.1,u)) (r.pairRate s x) x.2 := by
  filter_upwards [h.notes ht false,h.notes ht true] with x a b
  cases s
  · exact ⟨a.1.add b.1, a.2.add b.2⟩
  · exact ⟨a.1.sub b.1, a.2.sub b.2⟩

omit h in
lemma blank (s : Chord) (i : Color) (ht : r.χ =ᶠ[𝓝 t] 0) :
    Endpoint.Away r.base t (r.filterAmp s i) := by
  intro x hx
  filter_upwards [hx.snd (eventually_eventually_nhds.mpr ht)]
  intro _ e
  unfold filterAmp
  exact r.total_zero s (x := r.down x) e _

lemma tail (s : Chord) (i : Color) :
    Endpoint.Away r.base r.d (r.filterAmp s i) :=
  blank s i (h.window.late left_mem_uIcc)

include ha

lemma filter_valid (s : Chord) (i : Color) : Endpoint.Valid r.base r.c r.d (r.filterAmp s i) where
  amp t ht x hx := by
    have w b : AllJetAt .base 1 (r.wing i b) x :=
      let p := h.paint_bound b i ht hx
      let q := h.beat_bound ha b i ht hx
      (p.fst.prodMk q.fst).prodMk (p.snd.prodMk q.snd)
    have p := h.amp_pack (h.sub ht) hx (h.cross_active ht s i)
    exact compose (f := r.total s) hx (p.prodMk ((w false).prodMk (w true)))
      (h.total_cd s (h.fit (h.sub ht)))
  away := blank s i (h.window.early right_mem_uIcc)

lemma record_small (s : Chord) (i : Color)
    (hv : ∀ t ∈ r.span, r.pairRate s (r.shell t) ≠ 0) (n : ℕ) :
    JSmall n (r.record s i) r.base := by
  have m := opened (f := r.pairNote s) (v := r.pairRate s)
    (fun t ht => ⟨(h.pair_notes ht s).self_of_nhds.1, h.pair_cd ht s, hv t ht,
      (h.pair_notes ht s).mono fun _ => And.right⟩)
  exact m.exit (h.filter_valid ha s i) (h.tail _ _) n

lemma output_cont (s : Chord) (i : Color) {x : Hy Scan}
    (ht : t ∈ r.span) (hx : Near (𝓝 (r.shell t)) x) :
    Ev (ContinuousAt (fun u => r.output s i (x.1,u)) x.2) := by
  filter_upwards [near_down hx (h.pair_notes ht s), ((h.filter_valid ha s i).amp ht hx 0).cd]
    with _ d a
  exact ((fly_deriv _).continuousAt.comp d.2.continuousAt).mul
    (a.continuousAt.comp (f := fun u => (x.1,u)) (continuousAt_const.prodMk continuousAt_id))

end Ready

/-! ## Real cost from the two phases -/

lemma rejoin (x : Scan) (z w : ℂ) (l o : Air Input) (m p : TPair) :
    r.χ x.2 * fieldD (r.state x) ((2 : ℝ)⁻¹ • (Act.play (z*conj w) m + Act.play (z*w) p))
        + r.form x (Act.play z l) (Act.play w o) =
      2⁻¹ * ((z * conj w * r.total .minus x (m,l,o)).re + (z * w * r.total .plus x (p,l,o)).re) := by
  rw [duet_play, map_smul, map_add, smul_eq_mul, ← solo_play, ← solo_play]
  simp only [total, mul_add, mul_smul_comm, Complex.add_re, Complex.smul_re, part, sound,
    smul_eq_mul, Chord.tint]
  ring

section
variable [UIdx]

lemma litPair_play (i : Color) (x : Scan) :
    let z := fly (r.tune false x)
    let w := fly (r.tune true x)
    let m := r.pack (r.tuneCross .minus i) x
    let p := r.pack (r.tuneCross .plus i) x
    r.litPair i x = (2 : ℝ)⁻¹ • (Act.play (z*conj w) m + Act.play (z*w) p) := by
  unfold litPair PairSignal.signal
  dsimp only
  rw [Pi.smul_apply, Pi.add_apply, signal_wave, signal_wave, Pi.add_apply, Pi.sub_apply, fly_sub, fly_add]
  rfl

namespace Run
variable {r} {i : Color} {y : Beam} (e : r.Run i y) (h : r.Ready) {t : ℝ}
include e h

lemma bending (ht : t ∈ r.span) (a b : Input) :
    Hess (stage (r.G i)) (line t 0 y,r.roll (r.down (y,t))) (0,a.2.1,0) (0,b.2.1,0) =
      r.bend (r.down (y,t)) (offs a) (offs b) := by
  have d : ContDiffAt ℝ 2 (stage r.slow) (r.seat (r.down (y,t))) :=
    (e.snap ht).fit.valid.stage_cd
  refine (Hess_compare (e.stage_cd h ht) d (c := 0) (a' := offs a) (b' := offs b)
    (.of_forall fun u => .of_forall fun v => ?_)).trans (by rw [δ,map_zero,zero_add]; rfl)
  have z (c : Input) : offs c = (0,c.2.1,0) := rfl
  simp only [stage, z, smul_zero, add_zero, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, line, seat, r.G_zero]
  rfl

lemma focus (ht : t ∈ r.span) (a b : V 3) :
    let x := (y,t)
    let s := r.state (r.down x)
    Hess (stage (r.G i)) (line t 0 y,r.roll (r.down x)) (axis (lever false),0,a)
        (axis (lever true),0,b) =
      fieldD s (r.litPair i x) + ddroot s (r.lit false i x,a) (r.lit true i x,b) := by
  intro x s
  refine Hess_compare (e.stage_cd h ht) (root_cd (e.snap ht).fit.test)
    (c := (r.litPair i x,0)) (a' := (r.lit false i x,a)) (b' := (r.lit true i x,b))
    (.of_forall fun u => .of_forall fun v => ?_)
  let Y := r.roll (r.down x)
  have q : (line t 0 y, Y) + u • (axis (lever false),0,a) + v • (axis (lever true),0,b) =
      (line t (u,v) y,Y.1, Y.2 + u • a + v • b) := by
    apply Prod.ext
    · simp [line,axis,lever,knob]
    · exact Prod.ext (by simp) rfl
  rw [q]
  refine ((e.snap ht).ham_shift u v _).trans (congrArg Interaction.root ?_)
  apply Prod.ext
  · simp [smul_add, smul_smul, x, mul_comm v u, add_assoc]
  · simp [Y,x,state]

end Run

def bill (i : Color) (y : Beam) (t : ℝ) :=
  r.χ t * sym (orbit (r.G i) r.A) (stage (r.G i)) (axis (lever false)) (axis (lever true))
    (line t 0 y) + deriv r.χ t * tautB (r.one i false t y) (r.one i true t y)

lemma Run.bill_eq {r : Rig} {i : Color} {y : Beam} (e : r.Run i y) (h : r.Ready)
    {t : ℝ} (ht : t ∈ r.span) :
    let z := r.down (y,t)
    let a b := (r.lit b i (y,t), r.one i b t y)
    r.bill i y t = r.χ t * fieldD (r.state z) (r.litPair i (y,t)) + r.form z (a false) (a true) := by
  intro z a
  rw [bill,sym,r.orbit_line i (y,t), e.focus h ht, form_apply, ← e.bending h ht (a false) (a true),
    add_sub_assoc, mul_add, add_assoc]
  rfl

structure Paid (i : Color) (x : Scan) : Prop where
  bill : r.bill i x.1 x.2 = 2⁻¹ * ((r.output .minus i x).re + (r.output .plus i x).re)
  cont (s : Chord) : ContinuousAt (fun t => r.output s i (x.1,t)) x.2

lemma Run.pay {r : Rig} {i : Color} {x : Scan} (e : r.Run i x.1) (h : r.Ready)
    (ht : x.2 ∈ r.span)
    (ho : ∀ b, r.one i b x.2 x.1 = Act.play (fly (r.tune b x)) (r.beat b i x)) :
    r.bill i x.1 x.2 = 2⁻¹ * ((r.output .minus i x).re + (r.output .plus i x).re) := by
  rw [e.bill_eq h ht, litPair_play, Prod.mk.eta]
  beta_reduce
  rw [lit_play, lit_play, ho, ho]
  simp only [output,pairNote,Chord.join,fly_add,fly_sub]
  exact r.rejoin (r.down x) (fly (r.tune false x)) (fly (r.tune true x))
    (r.wing i false x) (r.wing i true x)
    (r.pack (r.tuneCross .minus i) x) (r.pack (r.tuneCross .plus i) x)

lemma Run.collect {r : Rig} {i : Color} {y : Beam} (e : r.Run i y) (h : r.Ready)
    (m : ∀ t ∈ r.span, r.Paid i (y,t)) :
    r.drift i y = 2⁻¹ * ((r.record .minus i y).re + (r.record .plus i y).re) := by
  let f s t := r.output s i (y,t)
  have d s : ContinuousOn (f s) (uIcc r.c r.d) :=
    fun t ht => ((m t ht).cont s).continuousWithinAt
  have d' s : ContinuousOn (fun t => (f s t).re) (uIcc r.c r.d) :=
    Complex.continuous_re.comp_continuousOn (d s)
  have v : vertex ∅ (r.play i) y = orbit (r.G i) r.A (line r.B 0 y) := by
    rw [r.play_root,r.orbit_line i (y,r.B)]
    rfl
  rw [drift,v]
  refine (e.valid.mixed_formula h.window (e.window false) (lever true)
    (fun t => 2⁻¹ * ((f .minus t).re + (f .plus t).re)) (fun t ht => (m t ht).bill)).trans ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    (d' _).intervalIntegrable (d' _).intervalIntegrable]
  have n s : (∫ t in r.c..r.d, (f s t).re) = (r.record s i y).re :=
    Complex.reCLM.intervalIntegral_comp_comm (d s).intervalIntegrable
  rw [n,n]

end

namespace Ready
variable {r} (h : r.Ready) (ha : r.Audible)
include h ha

lemma paid (i : Color) {t : ℝ} (ht : t ∈ r.span) {x : Hy Scan}
    (hx : Near (𝓝 (r.shell t)) x) (m : Ev (x.2 ∈ r.span)) :
    Ev (r.Paid i x) := by
  have a := h.output_cont ha (t := t)
  filter_upwards [h.run i hx.fst, h.one_eq ha false i ht hx m, h.one_eq ha true i ht hx m,
    m, a .plus i ht hx, a .minus i ht hx] with _ e l p t f g
  exact ⟨e.self_of_nhds.pay h t (by rintro (_|_); exact l; exact p),
    by rintro (_|_); exact f; exact g⟩

lemma drift_eq (i : Color) :
    Ev (r.drift i =ᶠ[𝓝 r.base] fun y =>
      2⁻¹ * ((r.record .minus i y).re + (r.record .plus i y).re)) := by
  refine germ (p := fun y => r.drift i y = 2⁻¹ * ((r.record .minus i y).re +
    (r.record .plus i y).re)) (fun y hy => ?_) (.const _)
  have m := through (p := fun t => r.Paid i (y,t)) (a := r.c) (b := r.d)
    (fun _ ht _ hx => h.paid ha i ht (hy.prodMk hx))
  filter_upwards [m,h.run i hy]
  exact fun _ m e => e.self_of_nhds.collect h m

end Ready
end Rig

/-! ## The lead

In the lead, for each single the momentum amplitude is the
"corrected" one and the position amplitude vanishes. Moreover,
at a resonant event the cutoff is set to one and the mixed amplitude
leads with the algebraic field cross. These statements extend to
slopes, using the appropriate freezing of slow motion.

Here is the resulting cost amplitude in these leading inputs
(`total_hop`). In a real single, extending the field input
to the whole `Input` is `kick`; then `hop` does this directly on
amplitudes; and `skip` forms the field cross in our amplitude
convention.
-/

def kick (s : State) (ξ : V 4) (a : Ten ℝ) : Input :=
  (a, 0, (corrected s ξ a).2)

def hop (s : State) (ξ : V 4) (a : TPair) : Air Input :=
  (kick s ξ a.1, kick s ξ a.2)

lemma hop_recoil (s ξ a) : hop s ξ a = both a (recoil s ξ a) := rfl

lemma flick_hop (s ξ a) : flick (hop s ξ a) = hop s (-ξ) (flick a) := by
  have n : corrected s ξ (-a.2) = -corrected s ξ a.2 :=
    map_neg (correctedL s ξ) a.2
  simp [hop,flick,kick,corrected_neg,n]

lemma halves_star (a : Ten ℂ) : halves (star a) = flick (halves a) :=
  Prod.ext (funext fun j => Complex.conj_re (a j)) (funext fun j => Complex.conj_im (a j))

def skip (s : State) (ξ η : V 4) (a b : TPair) : TPair :=
  (cross s.1 ξ η a.1 b.1 - cross s.1 ξ η a.2 b.2,
   cross s.1 ξ η a.1 b.2 + cross s.1 ξ η a.2 b.1)

lemma halves_cross (s : State) (ξ η) (a b : Ten ℂ) :
    halves (crossC s.1 ξ η a b) = skip s ξ η (halves a) (halves b) :=
  Prod.ext (reV_crossC _ _ _ _ _) (imV_crossC _ _ _ _ _)

lemma halves_lead (r : ℕ) (c : Carrier) (i : Fin 2) (y : Sample) :
    halves (c.lead r i y) =
      hue (y.1 * Complex.I ^ r) c.B (c.L (freeze r y)).col i := by
  let L := c.L (freeze r y)
  let w := y.1 * Complex.I ^ r
  have e : ∑ j, c.B j i • L.col j = (L * c.B).col i := by
    funext k
    simp [Matrix.mul_apply, mul_comm]
  rw [hue,e]
  apply Prod.ext
  · funext k
    change ((L k i : ℂ) + w * ((L*c.B) k i : ℝ)).re = L k i + w.re * ((L*c.B) k i)
    simp
  · funext k
    change ((L k i : ℂ) + w * ((L*c.B) k i : ℝ)).im = w.im * ((L*c.B) k i)
    simp

namespace Rig

variable {r : Rig}

lemma form_kick {x : Scan} (e : r.test x.2) (ξ η : V 4) (a b : Ten ℝ) :
    r.form x (kick (r.state x) ξ a) (kick (r.state x) η b)
      = ddroot (r.state x) (correctedL (r.state x) ξ a) (correctedL (r.state x) η b) := by
  change r.χ =ᶠ[𝓝 x.2] fun _ => 1 at e
  have z : offs (kick (r.state x) η b) = 0 := rfl
  rw [form_apply,e.self_of_nhds,e.deriv_eq,deriv_const,zero_mul,add_zero,one_mul,z,map_zero,sub_zero]
  rfl

lemma total_hop {x : Scan} (e : r.test x.2) (ξ η : V 4) (a b : TPair) :
    let s := r.state x
    r.total .minus x (skip s ξ (-η) a (flick b), hop s ξ a, hop s η b)
      = duet (beta s ξ (-η)) a (flick b) := by
  have q : r.χ x.2 = 1 := Filter.EventuallyEq.eq_of_nhds e
  intro s
  rw [total,q,one_smul,Chord.tint,flick_hop]
  apply Complex.ext <;>
    simp only [s, skip, sound, solo, part, duet, hop, Complex.add_re, Complex.add_im,
      map_sub, map_add, form_kick e, beta]
  · rw [sub_add_sub_comm]
    rfl
  · rw [add_add_add_comm]
    rfl

variable (r)

/-! ## Resonant data

The two incident waves come with untagged polarization columns
and tags in their normalized basis. We use a common screen based
on the test ray; the normalization for each wave is on the slid
screen. Its `leg` keeps track of its covector and untagged columns,
and `east` is for the second wave at negative frequency.

In `filter_tip`, we identify the lead through first order:
a real prefactor `mass`, times the matrix `bell` of normalized
untagged interactions with a coating for the tags on both sides.

These descriptions apply in *all variables* through first order:
after fixing a resonant event, in taking derivatives we can use
bootleg interactions even as we leave stationarity. The cross-Gram
interpretation giving slope cleanliness, on the other hand, only
needs derivatives *along* the stationary family. This is dealt with
in `clean`.
-/

def leg (b : Bool) (x : Scan) : Leg :=
  (r.key b x, (r.side b).L (r.view x))

def east (x : Scan) : Leg :=
  (- (r.leg true x).1, (r.leg true x).2)

def curtain (b : Bool) (e : FramePair) : FramePair :=
  slide (r.state (r.shell r.t)) (r.key b (r.shell r.t)) e

def mass (x : Scan) := weight (r.state x) (r.leg false x) (r.east x)

def bell (x : Scan) := echo (r.state x) (r.leg false x) (r.east x)

structure Clash (e : FramePair) : Prop extends r.Ready where
  audible : r.Audible
  time : r.t ∈ r.span
  test : r.test r.t
  resonance : Interaction.Resonance (r.state (r.shell r.t))
    (r.key false (r.shell r.t)) (- r.key true (r.shell r.t))
  screen : IsScreen (body (r.state (r.shell r.t)).1) (testCov (r.state (r.shell r.t))) e
  flash (b : Bool) : (r.side b).Flash r.r r.g r.m (r.event r.t) (r.curtain b e)
  cross : r.p.Flash r.r r.l r.h r.g r.m (r.event r.t)

lemma freeze_pane (x : Scan) :
    freeze r.r (r.paneIce x) = r.view (r.iceScan x) := by
  simp only [freeze,paneIce,iceScan,ice,view]
  split <;> rfl

lemma paneIce_shell (t : ℝ) : r.paneIce (r.shell t) = (0, r.event t) := by
  rw [paneIce,iceScan_shell,view_here]; rfl

lemma ice_cd {n : ℕ∞ω} : ContDiff ℝ n r.iceScan :=
  ((cd_ice r.r).comp contDiff_fst).prodMk contDiff_snd

lemma cd_frozen [NormedAddCommGroup E] [NormedSpace ℝ E] {g : Sample → E} {z : V 4}
    (r : ℕ) (d : ContDiffAt ℝ 1 g (0,z)) :
    ContDiffAt ℝ 1 (g ∘ freeze r) (0,z) :=
  ContDiffAt.comp _ (by simpa using d) ((cd_ice r).contDiffAt (x := (0,z)))

namespace Clash

variable {r} {e : FramePair} (h : r.Clash e)
include h

lemma fit : r.Fit (r.shell r.t) := h.toReady.fit (h.toReady.sub h.time)

lemma state_cd : ContDiffAt ℝ 1 r.state (r.shell r.t) :=
  h.fit.state_cd.of_le (by decide)

lemma leg_cd (b : Bool) : ContDiffAt ℝ 1 (r.leg b) (r.shell r.t) :=
  ((h.toReady.key_cd h.time b).of_le (by decide)).prodMk
    (ContDiffAt.comp _ (by simpa using (h.flash b).cd) (h.fit.view_cd.of_le (by decide)))

lemma mass_cd : ContDiffAt ℝ 1 r.mass (r.shell r.t) :=
  weight_cd h.state_cd (h.leg_cd false)
    ((h.leg_cd true).fst.neg.prodMk (h.leg_cd true).snd) h.resonance

lemma mass_ne : r.mass (r.shell r.t) ≠ 0 := factor_ne h.resonance

lemma bg_cd : ContDiffAt ℝ 1 (background r.g r.m) (0,r.event r.t) := by
  rw [← view_here]
  exact encode_cd (h.fit.family.cd.of_le (by decide)) (sliced_entry h.fit.sliced).ne'

lemma good : Good (background r.g r.m (0,r.event r.t)) := by
  rw [← view_here]
  exact h.resonance.good

lemma k_cd' (b : Bool) : ContDiffAt ℝ 1 (r.side b).k (0,r.event r.t) :=
  (k_cd (h.toReady.active_side h.time b).phase.self_of_nhds).of_le (by decide)

lemma pane : Tip (r.shell r.t) r.pane r.paneIce :=
  h.toReady.tip_pane (h.toReady.sub h.time)

lemma zero_pull [NormedAddCommGroup E] [NormedSpace ℝ E] {g : Sample → E}
    (d : ContDiffAt ℝ 1 g (0,r.event r.t))
    (z : FirstZero (r.event r.t) (g ∘ freeze r.r)) :
    Tip (r.shell r.t) (fun x => g (r.view (r.iceScan x))) (fun _ => 0) := by
  have n := (Tip.zero ((cd_frozen r.r d).differentiableAt one_ne_zero) z).comp
    (Tip.fixed h.pane.diff) (.of_forall (fun [_] => r.paneIce_shell _))
  simp only [Function.comp_apply,freeze_pane] at n
  exact n

lemma shine (b : Bool) :
    Shine (r.shell r.t) (r.state ∘ r.iceScan) e (r.leg b ∘ r.iceScan) where
  cd := ContDiffAt.comp _ (by simpa using h.leg_cd b) r.ice_cd.contDiffAt
  mark := h.zero_pull (quadChar_cd (body_cd h.bg_cd) (h.k_cd' b) h.good.det_ne) (h.flash b).null
  clamp := h.zero_pull ((sC_cd h.bg_cd (h.k_cd' b) h.good).matrix_mul (h.flash b).cd) (h.flash b).lorenz
  gram := h.zero_pull ((stf ℝ).toContinuousLinearMap.contDiff.comp_contDiffAt _
    (((h.flash b).cd.matrix_transpose.matrix_mul (tt_cd h.bg_cd h.good)).matrix_mul
      (h.flash b).cd)) (h.flash b).gram
  frame := by
    have q := (h.flash b).normalize
    simp only [Function.comp_apply,iceScan_shell,frame,leg]
    have g : (r.state (r.shell r.t)).1 = encode (r.g (r.event r.t)) := by
      simp [state,background]
    rw [← curtain,g,view_here]
    exact q

lemma lead_cd (b : Bool) (i : Fin 2) :
    ContDiffAt ℝ 1 ((r.side b).lead r.r i) (0,r.event r.t) := by
  have d := cd_frozen r.r (h.flash b).cd
  have m := d.matrix_mul (contDiffAt_const (c := (r.side b).B))
  have f := Complex.ofRealCLM.contDiff (n := 1)
  exact contDiffAt_pi.mpr fun k => (f.comp_contDiffAt _ (contDiffAt_matrix.mp d k i)).add
    (((f.comp_contDiffAt _ contDiffAt_fst).mul contDiffAt_const).mul
      (f.comp_contDiffAt _ (contDiffAt_matrix.mp m k i)))

lemma duet_cd (i : Color) :
    ContDiffAt ℝ 1 (PairSignal.lead r.r r.l r.h r.g r.m i.1 i.2) (0,r.event r.t) := by
  have s : ContDiffAt ℝ 1 (fun y => star (r.h.lead r.r i.2 y)) (0,r.event r.t) :=
    contDiffAt_pi.mpr fun k => Complex.conjCLE.contDiff.comp_contDiffAt _
      (contDiffAt_pi.mp (h.lead_cd true i.2) k)
  refine crossC_cd (cd_frozen r.r h.bg_cd) (cd_frozen r.r (h.k_cd' false))
    (cd_frozen r.r (h.k_cd' true)).neg (h.lead_cd false i.1) s
    (by simpa using h.good) ?_
  simp only [freeze_here]
  rw [← view_here]
  exact (bil_psym_zero h.resonance.good).not.mpr h.resonance.off

lemma pack_tip {a : Hy (Sample → Ten ℂ)} {f : Sample → Ten ℂ}
    (p : ActiveAmp a (r.event r.t)) (d : ContDiffAt ℝ 1 f (0,r.event r.t))
    (m : jnorm 1 (a - f) (0,r.event r.t) ≺ 1) :
    Tip (r.shell r.t) (r.pack a) (fun x => halves (f (r.paneIce x))) := by
  obtain ⟨_,w,p⟩ := p
  have q := (p _ (Near.const _ w) 1).cd
  exact (((Tip.fixed (d.differentiableAt one_ne_zero)).of_sub
    (q.mono fun c => c.differentiableAt (by simp)) m).comp h.pane
      (.of_forall (r.pane_shell _))).map halves

end Clash

def dye (b : Bool) (i : Color) (x : Scan) : TPair :=
  halves ((r.side b).lead r.r (readColor b i) (r.paneIce x))

lemma dye_eq (b : Bool) (i : Color) (x : Scan) :
    r.dye b i x = hue (x.1.1 * Complex.I ^ r.r) (r.side b).B
      (r.leg b (r.iceScan x)).2.col (readColor b i) := by
  rw [dye,halves_lead,freeze_pane]
  rfl

namespace Clash

variable {r} {e : FramePair} (h : r.Clash e)
include h

lemma painting_tip (b : Bool) (i : Color) :
    Tip (r.shell r.t) (r.painting b i) (r.dye b i) :=
  h.pack_tip ((h.toReady.active_side h.time b).amp _) (h.lead_cd b _) ((h.flash b).lead _)

lemma wing_tip (b : Bool) (i : Color) :
    Tip (r.shell r.t) (r.wing i b) (fun x =>
      hop (r.state (r.iceScan x)) (r.key b (r.iceScan x)) (r.dye b i x)) :=
  let p := h.painting_tip b i
  let q := h.toReady.beat_tip h.audible h.time p
  (p.fst.prodMk q.fst).prodMk (p.snd.prodMk q.snd)

lemma minus_tip (i : Color) :
    Tip (r.shell r.t) (r.pack (r.tuneCross .minus i)) (fun x =>
      skip (r.state (r.iceScan x)) (r.key false (r.iceScan x)) (-r.key true (r.iceScan x))
        (r.dye false i x) (flick (r.dye true i x))) := by
  refine (h.pack_tip (h.toReady.cross_active h.time .minus i) (h.duet_cd i) (h.cross _ _)).change
    (.of_forall fun x => ?_)
  simp only [PairSignal.lead, freeze_pane]
  exact (halves_cross (r.state (r.iceScan x)) _ _ _ _).trans (by rw [halves_star]; rfl)

theorem filter_tip (i : Color) :
    Tip (r.shell r.t) (r.filterAmp .minus i) (fun x =>
      r.mass (r.iceScan x) * coat r.r r.l.B r.h.B x.1.1 (r.bell (r.iceScan x)) i.1 i.2) := by
  have d (z) : ContDiffAt ℝ 1 (Function.uncurry (r.total .minus)) (r.iceScan (r.shell r.t),z) := by
    rw [iceScan_shell]
    exact (h.toReady.total_cd .minus h.fit z).of_le (by decide)
  have p := (h.minus_tip i).prodMk ((h.wing_tip false i).prodMk (h.wing_tip true i))
  refine (((r.tip_down _).prodMk p).post (d _)).change ?_
  have e : ∀ᶠ t in 𝓝 r.t, r.test t := eventually_eventually_nhds.mpr h.test
  have c : Tendsto r.iceScan (𝓝 (r.shell r.t)) (𝓝 (r.shell r.t)) := by
    have m := (r.ice_cd (n := 1)).continuous.continuousAt (x := r.shell r.t)
    simpa only [ContinuousAt,iceScan_shell] using m
  filter_upwards [c.eventually (continuousAt_snd.eventually e), c.eventually
    (h.mass_cd.continuousAt.eventually_ne h.mass_ne)] with x hx m
  dsimp only [Function.uncurry]
  rw [total_hop hx,dye_eq,dye_eq]
  exact duet_beta _ _ _ _ _ (r.leg false _) (r.east _) m i.1 i.2

end Clash
end Rig

section
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma Shine.comp {x : E} {s : F → State} {a : F → Leg} {e : FramePair} {f : E → F}
    (h : Shine (f x) s e a) (d : ContDiffAt ℝ 1 f x) :
    Shine x (s ∘ f) e (a ∘ f) :=
  let p := Tip.fixed (d.differentiableAt one_ne_zero)
  ⟨h.cd.comp _ d, h.mark.comp p (.of_forall rfl), h.clamp.comp p (.of_forall rfl),
    h.gram.comp p (.of_forall rfl), h.frame⟩

/-- Along an incident family with the difference phase stationary
(on frozen data), the cross Gram has no trace-free symmetric slope.
Applied after stationary phase, with `f` using the stationary time. -/
lemma Rig.Clash.clean [Cd4API] {r : Rig} {e : FramePair} (h : r.Clash e)
    {f : E → Scan} {x : E} (d : ContDiffAt ℝ 1 f x) (v : f x = r.shell r.t)
    (z : ∀ᶠ y in 𝓝 x, r.pairRate .minus (r.iceScan (f y)) = 0) :
    Clean x (fun y => r.bell (r.iceScan (f y))) := by
  have p (b) := Shine.comp (a := r.leg b ∘ r.iceScan) (s := r.state ∘ r.iceScan) (e := e)
    (by rw [v]; exact h.shine b) d
  refine echo_clean ?_ ?_ (p false) (p true).neg ?_ ?_
  · exact ContDiffAt.comp (g := r.state) _ (by simpa [v] using h.state_cd)
      (r.ice_cd.comp_contDiffAt _ d)
  · rw [v,Rig.iceScan_shell]
    exact h.screen
  · rw [v,Rig.iceScan_shell]
    exact h.resonance
  · filter_upwards [z] with y hy
    simp only [Rig.east,freq_neg, ← sub_eq_add_neg]
    exact hy

end

end

open Bichar EAlg EAlg.Reduced EAlg.Reduced.Interaction Waves
open Ultra _root_.Filter _root_.Set
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

/-! ## One-dimensional stationary phase

We use `Station.stationary` from `Waves.Focus.Stationary` to handle a
critical point interior to an interval. In this application the
phase, though built from ordinary geometry, contains a frequency-dependent
rescaling of the slow variable. So we double the parameters: one
(`y`) for the amplitude, one (`z`) for the phase. We'll ultimately
substitute the rescaled `y` for `z`.
-/

namespace Peak

open MeasureTheory

abbrev Line := Unit → ℝ

structure Chart (X : Type) where
  c : ℝ
  d : ℝ
  f : X × ℝ → ℝ
  v : X × ℝ → ℝ
  σ : X → ℝ

namespace Chart

variable {X : Type} (p : Chart X)

def span := uIcc p.c p.d
def top (x : X) := p.f (x,p.σ x)

def lift (w : (X × X) × Line) :=
  p.f (w.1.2, w.2 ()) - p.top w.1.2

def apex (y : X × X) : Line := fun _ => p.σ y.2
def area := {u : Line | u () ∈ p.span}

def crest (z : X) : ℂ :=
  SP.fre (SP.hess p.lift ((z,z),p.apex (z,z)))

def cup [UIdx] (a : X × ℝ → ℂ) (y : X × X) :=
  √K • (fly (-p.top y.2) *
    ∫ t in p.c..p.d, fly (p.f (y.2,t)) * a (y.1,t))

def tilt : ℝ := if p.c ≤ p.d then 1 else -1

def radius : ℝ := √(2 * Real.pi) * p.tilt

def rim (z : X) := p.radius • p.crest z

def cut (a : X × ℝ → ℂ) (w : (X × X) × Line) :=
  p.span.indicator (fun t => a (w.1.1,t)) (w.2 ())

def o [UIdx] (a : X × ℝ → ℂ) (y : X × X) :=
  SP.osci K (fun u => p.lift (y,u)) (fun u => p.cut a (y,u))

lemma interval (g : ℝ → ℂ) :
    ∫ t in p.c..p.d, g t = p.tilt • ∫ t, p.span.indicator g t := by
  rw [span, integral_indicator measurableSet_uIcc]
  by_cases h : p.c ≤ p.d
  · rw [uIcc_of_le h, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le h,
      tilt, ite_eq_left h, one_smul]
  · have k := le_of_not_ge h
    rw [uIcc_of_ge k, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_ge k,
      tilt, ite_eq_right h, neg_smul, one_smul]

lemma cup_eq [UIdx] (a : X × ℝ → ℂ) (y : X × X) :
    p.cup a y = p.radius • p.o a y := by
  rw [cup, ← intervalIntegral.integral_const_mul, interval, o, SP.osci, smul_smul, smul_smul]
  have k : √K * p.tilt = p.radius * SP.weight Unit K := by
    simp only [SP.weight, radius, Fintype.card_unit, pow_one, Real.sqrt_div k_pos.le]
    rw [mul_comm _ p.tilt, mul_assoc, mul_left_comm _ p.tilt,
      mul_div_cancel₀ _ (by positivity : √(2 * Real.pi) ≠ 0)]
  rw [k, ← (volume_preserving_funUnique Unit ℝ).integral_comp']
  congr 1
  apply integral_congr_ae
  refine .of_forall fun u => ?_
  have e : (MeasurableEquiv.funUnique Unit ℝ) u = u () := rfl
  beta_reduce
  rw [e,cut,lift]
  dsimp only
  by_cases h : u () ∈ p.span
  · rw [indicator_of_mem h,indicator_of_mem h, ← mul_assoc, ← fly_add, smul_eq_mul,
      add_comm, ← sub_eq_add_neg, fly, Micro.cis, Complex.ofReal_mul, mul_assoc Complex.I]
  · rw [indicator_of_notMem h, indicator_of_notMem h, smul_zero]

variable [NormedAddCommGroup X] [NormedSpace ℝ X]

structure Sharp (x : X) : Prop where
  center : p.span ∈ 𝓝 (p.σ x)
  smooth {t} : t ∈ p.span → ContDiffAt ℝ ∞ p.f (x,t)
  graph : ContDiffAt ℝ ∞ p.σ x
  rule {t} : t ∈ p.span → ∀ᶠ z in 𝓝 (x,t), HasDerivAt (fun u => p.f (z.1,u)) (p.v z) z.2
  critical : ∀ᶠ y in 𝓝 x, p.v (y,p.σ y) = 0
  simple : deriv (fun t => p.v (x,t)) (p.σ x) ≠ 0
  unique {t} : t ∈ p.span → p.v (x,t) = 0 → t = p.σ x

abbrev val := ContinuousLinearEquiv.funUnique Unit ℝ ℝ

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
lemma grad_eq (y : X × X) (u : Line)
    (d : HasDerivAt (fun t => p.f (y.2,t)) (p.v (y.2,u ())) (val u)) :
    SP.wgrad p.lift (y,u) = val.symm (p.v (y.2,u ())) := by
  funext i
  have h := ((d.sub_const (p.top y.2)).hasFDerivAt.comp u val.hasFDerivAt).fderiv
  change fderiv ℝ (fun z => p.f (y.2,val z) - p.top y.2) u (Pi.single i 1) = _
  simp only [Function.comp_def] at h
  rw [h]
  change ((Pi.single i 1 : Line) ()) * p.v (y.2,u ()) = p.v (y.2,u ())
  rw [show Unit.unit = i from rfl, Pi.single_eq_same, one_mul]

namespace Sharp
variable {p} {x : X} (h : p.Sharp x)
include h

lemma mem : p.σ x ∈ p.span := mem_of_mem_nhds h.center

lemma top_cd : ContDiffAt ℝ ∞ p.top x :=
  (h.smooth h.mem).comp (f := fun y => (y,p.σ y)) x (contDiffAt_id.prodMk h.graph)

lemma surj :
    Function.Surjective (fderiv ℝ (fun u => SP.wgrad p.lift ((x,x),u)) (p.apex (x,x))) := by
  let b := p.apex (x,x)
  have c : Tendsto (fun u => (x,val u)) (𝓝 b) (𝓝 (x,p.σ x)) :=
    continuousAt_const.prodMk val.continuous.continuousAt
  let v t := p.v (x,t)
  have w : HasDerivAt v (deriv v (val b)) (val b) :=
    (differentiableAt_of_deriv_ne_zero h.simple).hasDerivAt
  have d := (val.symm.hasFDerivAt.comp b (w.hasFDerivAt.comp b val.hasFDerivAt)).congr_of_eventuallyEq
    (f₁ := fun u => SP.wgrad p.lift ((x,x),u))
    ((c.eventually (h.rule h.mem)).mono fun u => p.grad_eq (x,x) u)
  rw [d.fderiv]
  intro u
  refine ⟨val.symm (val u / deriv v (val b)), ?_⟩
  change val.symm ((val (val.symm _)) * deriv v (val b)) = u
  rw [val.apply_symm_apply, div_mul_cancel₀, val.symm_apply_apply]
  exact h.simple

lemma station : SP.Station p.lift p.apex (x,x) p.area where
  compact := val.toHomeomorph.isCompact_preimage.mpr isCompact_uIcc
  nhds := val.continuous.continuousAt h.center
  smooth u hu := ((h.smooth hu).comp (f := fun z => (z.1.2,val z.2)) ((x,x),u)
    (contDiffAt_fst.snd.prodMk (val.contDiff.comp_contDiffAt _ contDiffAt_snd))).sub
      (h.top_cd.comp (f := fun z => z.1.2) ((x,x),u) contDiffAt_fst.snd)
  graph := val.symm.contDiff.comp_contDiffAt _ (h.graph.comp (f := Prod.snd) (x,x) contDiffAt_snd)
  critical := by
    have c : Tendsto (fun y => (y.2,p.σ y.2)) (𝓝 (x,x)) (𝓝 (x,p.σ x)) :=
      continuousAt_snd.prodMk (h.graph.continuousAt.comp continuousAt_snd)
    filter_upwards [c.eventually (h.rule h.mem), continuousAt_snd.eventually h.critical] with y d q
    refine ⟨sub_self _, ?_⟩
    rw [p.grad_eq _ _ d]
    exact (congrArg val.symm q).trans (map_zero _)
  nondeg := h.surj
  unique u hu g := by
    rw [p.grad_eq _ _ (h.rule hu).self_of_nhds, map_eq_zero_iff _ val.symm.injective] at g
    exact val.injective (h.unique hu g)

lemma rim_cd : ContDiffAt ℝ ∞ p.rim x :=
  contDiffAt_const.smul (h.station.fre_cd.comp (f := fun y => (y,y)) x
    (contDiffAt_id.prodMk contDiffAt_id))

lemma rim_ne : (p.rim x).re ≠ 0 ∧ (p.rim x).im ≠ 0 := by
  have r : p.radius ≠ 0 :=
    mul_ne_zero (by positivity) (by unfold tilt; split <;> simp)
  rw [rim,Complex.smul_re,Complex.smul_im]
  obtain ⟨u,v⟩ := h.station.good.fre_re_im_ne_zero Fintype.card_unit
  exact ⟨mul_ne_zero r u, mul_ne_zero r v⟩

variable {a : Hy (X × ℝ → ℂ)} (ha : Endpoint.Valid x p.c p.d a) (hb : Endpoint.Away x p.d a)
include ha hb

omit h in
lemma uncut (t : ℝ) (ht : t ∈ p.span) (z : Hy (X × ℝ)) (hz : Near (𝓝 (x,t)) z) :
    Ev (p.span.indicator (fun u => a (z.1,u)) z.2 = a z) := by
  by_cases e : t = p.c ∨ t = p.d
  · have w : Endpoint.Away x t a := by rcases e with rfl|rfl; exact ha.away; exact hb
    filter_upwards [w z hz] with _ q
    by_cases m : z.2 ∈ p.span
    · rw [indicator_of_mem m]
    · rw [indicator_of_notMem m,q]
  have i : p.span ∈ 𝓝 t := by
    apply Icc_mem_nhds
    · exact lt_of_le_of_ne ht.1 fun h => e (h ▸ min_choice p.c p.d)
    · exact lt_of_le_of_ne ht.2 fun h => e (h.symm ▸ max_choice _ _)
  filter_upwards [hz.snd i] with _ hz
  rw [indicator_of_mem (show z.2 ∈ p.span from hz)]

omit h in
lemma cut_bound (u : Line) (hu : u ∈ p.area) (w : Hy ((X × X) × Line))
    (hw : Near (𝓝 ((x,x),u)) w) :
    AllJetAt .base 1 (p.cut a) w := by
  let f (v : (X × X) × Line) := (v.1.1,val v.2)
  have df : ContDiffAt ℝ ∞ f ((x,x),u) :=
    contDiffAt_fst.fst.prodMk (val.contDiff.comp_contDiffAt _ contDiffAt_snd)
  exact ((AllJetAt.of_near df hw).comp_left (ha.amp hu (hw.map df.continuousAt))).congr
    (germ (p := fun v => p.cut a v = a (f v))
      (fun _ hz => uncut ha hb _ hu _ (hz.map df.continuousAt)) hw)

omit h ha hb [NormedAddCommGroup X] [NormedSpace ℝ X] in
lemma cut_support (y : Hy (X × X)) :
    Ev (∀ u, p.cut a (y,u) ≠ 0 → u ∈ p.area) :=
  .of_forall (fun u hz => not_not.mp fun e => hz (indicator_of_notMem (show u () ∉ p.span from e)
    (fun t => a (y.1,t))))

lemma o_bound : AllJetAt .base 1 (p.o a) (x,x) :=
  h.station.bound (.of_forall k_one) (fun y _ => cut_support y) (cut_bound ha hb) (.const _)

lemma cup_bound : AllJetAt .base 1 (p.cup a) (x,x) := by
  have g := (h.o_bound ha hb).const_smul (c := p.radius) (B := 1) (.const _)
  simp only [mul_one] at g
  exact g.congr (.of_forall (.of_forall fun _ => cup_eq ..))

lemma o_tip {g : X × ℝ → ℂ} (m : Tip (x,p.σ x) a g) :
    Tip (x,x) (p.o a) (fun y => p.crest y.2 * g (y.1,p.σ y.2)) := by
  have d : Tip (x,x) (fun y => p.cut a (y,p.apex y)) (fun y => g (y.1,p.σ y.2)) := by
    let f (y : X × X) := (y.1,p.σ y.2)
    have q : DifferentiableAt ℝ f (x,x) :=
      differentiableAt_fst.prodMk ((h.graph.differentiableAt (by simp)).comp _ differentiableAt_snd)
    refine (m.comp (Tip.fixed q) (.of_forall rfl)).congr ?_
    exact germ (p := fun y => p.cut a (y,p.apex y) = a (f y))
      (fun _ hy => uncut ha hb _ h.mem _ (hy.map q.continuousAt)) (.const _)
  have e := h.station.stationary (.of_forall k_one) (fun y _ => cut_support y)
    (cut_bound ha hb) (.const _) 1
  have t := (Tip.fixed (h.station.fre_cd.differentiableAt (by simp))).mul d
  have s : Limit (1 / √K) 0 := by
    simpa [Limit,Near,one_div,Real.sqrt_inv] using k_large.sqrt
  have b := (Budget.bound_base.mp e.bound).trans_strict ((abs_same _).2.trans_strict s.tiny)
  have cd := (h.o_bound ha hb 1).cd.mono fun d => d.differentiableAt (by simp)
  exact t.of_sub cd b

lemma cup_tip {g : X × ℝ → ℂ} (m : Tip (x,p.σ x) a g) :
    Tip (x,x) (p.cup a) (fun y => p.rim y.2 * g (y.1,p.σ y.2)) := by
  simp only [rim, smul_mul_assoc]
  exact ((Tip.const _).smul (h.o_tip ha hb m)).congr (.of_forall (.of_forall fun _ => cup_eq ..))

end Sharp
end Chart
end Peak

/-! ## Use at a single resonant strike -/

namespace Rig

variable (r : Rig)

def chart (σ : Beam → ℝ) : Peak.Chart Beam :=
  ⟨r.c, r.d, r.pairNote .minus, r.pairRate .minus, σ⟩

def Clear (s : Chord) : Prop :=
  ∀ t ∈ r.span, r.pairRate s (r.shell t) ≠ 0

structure Accent (e : FramePair) : Prop extends r.Clash e where
  clear : r.Clear .plus
  phase : r.pairNote .minus (r.shell r.t) = 0
  simple : deriv (fun t => r.pairRate .minus (r.shell t)) r.t ≠ 0
  unique : ∀ t ∈ r.span, r.pairRate .minus (r.shell t) = 0 → t = r.t

structure Cue (σ : Beam → ℝ) : Prop where
  eq : σ r.base = r.t
  cd : ContDiffAt ℝ ∞ σ r.base
  station : ∀ᶠ y in 𝓝 r.base, r.pairRate .minus (y,σ y) = 0

lemma Accent.station {r : Rig} {e : FramePair} (h : r.Accent e) :
    r.pairRate .minus (r.shell r.t) = 0 := by
  have q := h.resonance.stationary
  rw [freq_neg, ← sub_eq_add_neg] at q
  exact q

namespace Accent

variable {r} {e : FramePair} (h : r.Accent e)
include h

omit h in
private lemma invert {L : ℝ →L[ℝ] ℝ} (h : L 1 ≠ 0) : L.IsInvertible := by
  refine ⟨Units.mk0 _ h • ContinuousLinearEquiv.refl ℝ ℝ, ContinuousLinearMap.ext_ring ?_⟩
  exact mul_one _

lemma cue : ∃ σ, r.Cue σ := by
  have d := h.toReady.pair_cd h.time .minus
  unfold shell at d
  obtain ⟨_,σ,g,v,_,m,_⟩ := d.tendsCAt.exists_implicit (l := (⊥ : Filter Unit))
    (by decide) h.station (invert h.simple)
  exact ⟨σ,v,g.contDiffAt,m⟩

lemma sharp {σ : Beam → ℝ} (m : r.Cue σ) : (r.chart σ).Sharp r.base where
  center := by
    change r.span ∈ 𝓝 (σ _)
    rw [m.eq]
    exact h.toReady.active_inside h.time h.test
  smooth ht := (h.toReady.pair_notes ht .minus).self_of_nhds.1
  graph := m.cd
  rule ht := (h.toReady.pair_notes ht .minus).mono fun _ => And.right
  critical := m.station
  simple := by
    have v : (r.chart σ).σ r.base = r.t := m.eq
    rw [v]; exact h.simple
  unique ht g := (h.unique _ ht g).trans m.eq.symm

end Accent

def stepIn (σ : Beam → ℝ) (y : Beam) : Scan :=
  (y, σ (ice r.r y))

/-- Midpoint Fresnel response after the interaction and dual frequency
factors. (We evaluate it on frozen variables for the leading jet.) -/
def gleam (σ : Beam → ℝ) (y : Beam) : ℂ :=
  - (2 : ℂ)⁻¹ * (r.chart σ).rim y * r.mass (y,σ y)

def crestAmp (σ : Beam → ℝ) (i : Color) : Hy (Beam → ℂ) :=
  fun y => - (2 : ℂ)⁻¹ * (r.chart σ).cup (r.filterAmp .minus i) (y,resize r.r y)

def burst (σ : Beam → ℝ) : Spark Phase where
  phase := (r.chart σ).top
  amp i j := r.crestAmp σ (i,j)
  c := r.gleam σ r.base

lemma freeze_base : ice r.r r.base = r.base := base_ice ..

lemma step_here {σ : Beam → ℝ} (m : r.Cue σ) :
    r.stepIn σ r.base = r.shell r.t := by rw [stepIn,freeze_base,m.eq]; rfl

lemma cup_record [UIdx] (σ : Beam → ℝ) (y : Beam) (i : Color) :
    (r.chart σ).cup (r.filterAmp .minus i) (y,resize r.r y) =
      √K • (fly (- (r.burst σ).phase (resize r.r y)) * r.record .minus i y) :=
  rfl

lemma drive [UIdx] (σ : Beam → ℝ) (y : Beam) (i : Color) :
    (√K)⁻¹ * (r.burst σ).drive r.r i.1 i.2 y =
      -2⁻¹ * (r.record .minus i y).re := by
  change _ * (fly ((r.burst σ).phase (resize r.r y)) * r.crestAmp σ i y).re = _
  rw [crestAmp,cup_record,mul_left_comm, mul_smul_comm, ← mul_assoc (fly _),
    mul_comm (fly _) (fly _),fly_cancel,one_mul,mul_smul_comm,Complex.smul_re,smul_eq_mul,
    inv_mul_cancel_left₀ (Real.sqrt_pos.mpr k_pos).ne']
  rw [show -(2:ℂ)⁻¹ = ((-2⁻¹:ℝ) : ℂ) by simp, Complex.re_ofReal_mul]

namespace Accent

variable {r} {e : FramePair} (h : r.Accent e) {σ : Beam → ℝ} (m : r.Cue σ)
include h m

lemma crest_tip (i : Color) :
    Tip r.base (r.crestAmp σ i) (fun y => r.gleam σ (ice r.r y) *
      coat r.r r.l.B r.h.B y.1 (r.bell (r.iceScan (r.stepIn σ y))) i.1 i.2) := by
  have t := h.toClash.filter_tip i
  rw [shell, show r.t = (r.chart σ).σ r.base from m.eq.symm] at t
  have p := (h.sharp m).cup_tip (h.toReady.filter_valid h.audible .minus i)
    (h.toReady.tail _ _) t
  have d := (Tip.id' r.base).prodMk (tip_resize r.r r.base)
  refine ((Tip.const (-(2:ℂ)⁻¹)).mul (p.comp d
    (.of_forall (Prod.ext rfl (base_resize _ _))))).change (.of_forall fun y => ?_)
  simp only [gleam,mul_assoc]
  rfl

lemma crest_bound (i : Color) : AllJetAt .base 1 (r.crestAmp σ i) r.base := by
  have p := (h.sharp m).cup_bound (h.toReady.filter_valid h.audible .minus i) (h.toReady.tail _ _)
  have d := (AllJetAt.of_near contDiffAt_id (.const r.base)).prodMk
    (amp_resize r.r (.const r.base))
  have q : AllJetAt .base 1
      (fun y => (r.chart σ).cup (r.filterAmp .minus i) (y,resize r.r y)) r.base :=
    d.comp_left (by simpa only [base,base_resize,id_eq] using p)
  exact q.map (ContinuousLinearMap.mul ℝ ℂ (-(2:ℂ)⁻¹))

lemma gleam_diff : DifferentiableAt ℝ (r.gleam σ) r.base :=
  ((differentiableAt_const _).mul ((h.sharp m).rim_cd.differentiableAt (by simp))).mul
    (Complex.ofRealCLM.differentiableAt.comp _ (DifferentiableAt.comp
      (g := r.mass) _ (by simpa [m.eq,shell] using h.toClash.mass_cd.differentiableAt one_ne_zero)
      (differentiableAt_id.prodMk (m.cd.differentiableAt (by simp)))))

lemma gleam_ne : (r.burst σ).c.re ≠ 0 ∧ (r.burst σ).c.im ≠ 0 := by
  change (r.gleam σ _).re ≠ 0 ∧ (r.gleam σ _).im ≠ 0
  have q : r.mass (r.base,r.t) ≠ 0 := h.toClash.mass_ne
  simpa [gleam,m.eq,q] using (h.sharp m).rim_ne

lemma glow [Cd4API] (n : ℕ) :
    (r.burst σ).Glow n r.r r.z (r.l.Bᵀ + (-1:ℝ)^r.r • r.h.B) := by
  let f := r.stepIn σ
  have c : ContDiffAt ℝ 1 f r.base := contDiffAt_id.prodMk
    (ContDiffAt.comp (g := σ) _ (by simpa [freeze_base] using m.cd.of_le (by decide))
      (cd_ice _).contDiffAt)
  have d : Clean r.base (fun y => r.bell (r.iceScan (f y))) := by
    apply h.toClash.clean c (r.step_here m)
    have t := (cd_ice (n := 1) r.r).continuous.continuousAt (x := r.base)
    rw [ContinuousAt,freeze_base] at t
    exact t.eventually m.station
  have g : DifferentiableAt ℝ ((r.gleam σ) ∘ ice r.r) r.base :=
    DifferentiableAt.comp _ (by simpa [freeze_base] using h.gleam_diff m)
      (((cd_ice (n := 1) _).differentiable one_ne_zero) _)
  have v : (r.gleam σ ∘ ice r.r) r.base = (r.burst σ).c := by
    rw [Function.comp_apply,freeze_base]
    rfl
  refine Act.glow g v (h.gleam_ne m).1 (h.gleam_ne m).2 d ?_
    (fun i j => h.crest_tip m (i,j)) (fun i j => h.crest_bound m (i,j))
    (h.sharp m).top_cd ?_ n
  · intro hr s
    simp [f,iceScan,stepIn,ice,hr.ne']
  · change r.pairNote .minus (r.base, σ r.base) = 0
    rw [m.eq]
    exact h.phase

end Accent

def sky (b : Bool) := sp (r.key b (r.shell r.t))

namespace Accent

variable {r} {e : FramePair} (h : r.Accent e)
include h

lemma note_slope (b : Bool) (v : Phase) :
    δ ((0,v),0) (r.note b) (r.shell r.t) = r.toPassage.slope (r.sky b) v := by
  let f (x : V 4) := (r.side b).phase (0,x)
  let q (z : Phase) := tx r.t (ray r.g r.A z r.t).1
  let s (z : Phase) := (((0:ℝ),z),r.t)
  have d := ((h.toReady.notes h.time b).self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt
  have m := d.comp (f := s) r.z (((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)).prodMk
    (hasFDerivAt_const _ _))
  have p := (h.toReady.active_side h.time b).phase.self_of_nhds
  have a : DifferentiableAt ℝ f (q r.z) :=
    (p.differentiableAt (by simp)).comp (f := fun x => (0,x)) (q r.z)
      ((differentiableAt_const _).prodMk differentiableAt_id)
  have g := phaseD_deriv (h.lives.sub (h.toReady.sub h.time)).cd1
  have n := a.hasFDerivAt.comp (f := q) r.z ((txCLE 3).hasFDerivAt.comp _
    ((hasFDerivAt_const _ _).prodMk g.fst))
  have eq : r.note b ∘ s = f ∘ q := by
    funext z
    simp [note,s,view,roll,f,q]
  rw [eq] at m
  let u := phaseD (ray r.g) r.A r.z r.t v
  calc
    _ = fderiv ℝ f (q r.z) (tx 0 u.1) := DFunLike.congr_fun (m.unique n) v
    _ = _ := by
      rw [← grad_dot, dot_tx, mul_zero, zero_add, Passage.slope, sky, key,
        Function.comp_apply, view_here]
      rfl

lemma slope {σ : Beam → ℝ} (m : r.Cue σ) (v : Phase) :
    δ (0,v) (r.burst σ).phase r.base = r.toPassage.slope (r.sky false - r.sky true) v := by
  let f := r.pairNote .minus
  obtain ⟨p,t⟩ := (h.toReady.pair_notes h.time .minus).self_of_nhds
  have d : HasFDerivAt f (fderiv ℝ f (r.shell r.t)) (r.shell r.t) :=
    (p.differentiableAt (by simp)).hasFDerivAt
  have q := (d.comp_hasDerivAt (f := fun u => (r.base,u)) r.t
    ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))).unique t
  rw [h.station] at q
  have d' : HasFDerivAt f (fderiv ℝ f (r.shell r.t)) (r.base,σ r.base) := by rw [m.eq]; exact d
  have c := d'.comp (f := fun y => (y,σ y)) _ ((hasFDerivAt_id _).prodMk
    (m.cd.differentiableAt (by simp)).hasFDerivAt)
  let b := fderiv ℝ σ r.base (0,v)
  let a : Beam := (0,v)
  have n s := ((h.toReady.notes h.time s).self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt
  calc
    _ = fderiv ℝ f (r.shell r.t) (a,b) := DFunLike.congr_fun c.fderiv a
    _ = fderiv ℝ f (r.shell r.t) (a,0) := by
      rw [show (a,b) = (a,0) + b • (0,(1:ℝ)) by simp, map_add, map_smul, q, smul_zero, add_zero]
    _ = δ (a,0) (r.note false) (r.shell r.t) - δ (a,0) (r.note true) (r.shell r.t) :=
      DFunLike.congr_fun ((n false).sub (n true)).fderiv _
    _ = _ := by
      unfold a
      rw [h.note_slope,h.note_slope]
      exact (sub_dotProduct ..).symm

end Accent

/-- When neither phase has a stationary point, there's no interaction
through the examined mixed order. -/
theorem strike_zero {r : Rig} (h : r.Ready) (ha : r.Audible) (hc : ∀ s, r.Clear s)
    {i : Color} {g m : HC Met} (hf : r.Traces i g m) :
    Strike r.toPassage r.r g m (r.play i) 0 := by
  refine h.strike hf (fun s => h.single_exit i ha s) (fun n => ?_)
  have q := (h.record_small ha _ i (hc .minus) n).add (h.record_small ha _ i (hc .plus) n)
  simpa only [smul_zero, add_zero] using
    ((q.map ((2:ℝ)⁻¹ • Complex.reCLM)).congr (g := r.drift i) (h.drift_eq ha i))

/-- On resonance, the interaction is encoded by a spark. -/
theorem strike_accent [Cd4API] {r : Rig} {e : FramePair} (h : r.Accent e) :
    ∃ l : Spark Phase,
      (∀ n, l.Glow n r.r r.z (r.l.Bᵀ + (-1:ℝ)^r.r • r.h.B)) ∧
      (∀ v : Phase, fderiv ℝ l.phase (0,r.z) (0,v) =
        r.toPassage.slope (r.sky false - r.sky true) v) ∧
      ∀ (i : Color) (g m : HC Met), r.Traces i g m →
        Strike r.toPassage r.r g m (r.play i) (l.drive r.r i.1 i.2) := by
  obtain ⟨σ,m⟩ := h.cue
  refine ⟨r.burst σ, h.glow m, h.slope m, fun i _ _ hf =>
    h.toReady.strike hf (fun s => h.toReady.single_exit i h.audible s) (fun n => ?_)⟩
  have q := h.toReady.record_small h.audible .plus i h.clear n
  refine (q.map ((2:ℝ)⁻¹ • Complex.reCLM)).congr ?_
  filter_upwards [h.toReady.drift_eq h.audible i] with _ t
  filter_upwards [t] with y hy
  rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,r.drive σ y i,hy,mul_add,neg_mul,
    add_right_comm,add_neg_cancel,zero_add]
  rfl

end Rig

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Kick.Act
