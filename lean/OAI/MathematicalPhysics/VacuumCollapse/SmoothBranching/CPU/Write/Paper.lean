module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.Brushwork
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.Vat
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.PacketJets
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecElementary
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CkSpots
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPURibbonJac

/-!
# The payloads and pure fields

Cr3–4, replay Ck9.

One temporal row per harmonic and (in the first slot) page. We prove
the bounds and the full feasibility for sending these through the
computer; the next question will be *what arrives*.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Ultra.Grow Ultra.UPar

section
namespace Paper

open Ultra Param Cal Feas Low Stab Code Bridge
open Spec Stroke Quill Nib Vat
open Micro (cis)
open scoped ContDiff Topology ComplexConjugate

/-! ## The ridge of each temporal row -/

section

lemma rim {E F : Type} [NormedAddCommGroup E] [Zero F] [Scale]
    {f : Hy (E → F)} {x : Hy E} (live : Ev (¬f =ᶠ[𝓝 x] fun _ => 0))
    (ok : Scale.Ok) :
    ∃ y : Hy E, Ev (f y ≠ 0) ∧ Cost 1 (x-y) := by
  have p := ok.rpow_pos 1
  have h : Ev (∃ y, f y ≠ 0 ∧ dist y x < hh ^ (1:ℝ)) := by
    filter_upwards [live, p] with _ l r
    exact (Filter.Frequently.and_eventually (Filter.not_eventually.mp l)
      (Metric.ball_mem_nhds x r)).exists
  obtain ⟨y, hy⟩ := ev_exists.mp h
  exact ⟨y, hy.left, .of_bound (.of_le (.of_forall (norm_nonneg _))
    (hy.right.mono fun e => by rw [← dist_eq_norm, dist_comm]; exact e.le))⟩

lemma deriv_type [Scale] [Fact Scale.Ok] {p a : Hy ℝ} {f : Hy Spec1} {x : Hy ℝ}
    (smooth : Ev (ContDiff ℝ ∞ f)) (h : Typed p a f x) {n : Hy ℕ} (hn : Std YY n) :
    Typed p (a-n*p) (iteratedDeriv n f) x := by
  intro k sk
  refine ⟨smooth.mono fun c => ?_, fun j e => ?_⟩
  · have c' (j : ℕ) : ContDiff ℝ ∞ (iteratedDeriv j f) := by
      induction j with
      | zero => simpa only [iteratedDeriv_zero]
      | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv'
    exact ((c' n).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  · have u := (h _ ((sk.of_le e).map₂ hn (· + ·))).2 _ (.of_forall le_rfl)
    simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at u ⊢
    simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply] at u ⊢
    exact u.trans (.of_ev_eq (.of_forall (by intro; rw [Nat.cast_add, add_mul, add_comm (↑j*p), sub_add_eq_sub_sub])))

lemma typed_power [Scale] [Fact Scale.Ok] {a : Hy ℝ} (ha : Ev (0 ≤ a))
    {n : Hy ℕ} (sn : Std YY n) {x : Hy ℝ} (h : Cost a x) :
    Typed a (a * n) (fun y => y ^ n) x := by
  intro k sk
  refine ⟨.of_forall ((contDiff_id.pow n).contDiffAt), fun j e => ?_⟩
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_pow]
  have sj := sk.of_le e
  refine ((Cost.std (sn.map₂ sj (fun n j => (n.descFactorial j : ℝ)))).mul_left
    (h.pow (sn.map₂ sj (· - ·)))).mono ?_
  exact ha.mono fun z => by
    rw [mul_comm (j : ℝ), ← mul_sub]
    apply mul_le_mul_of_nonneg_left _ z
    exact sub_le_iff_le_add.mpr (by exact_mod_cast show n ≤ n - j + j by omega)

end

variable [Device]

def stripe : Hy (ℤ → Fin 4 → Spec1) :=
  fun k i u => wheel (u / span k i)

lemma lens_stripe [UIdx] (k i u n) :
    lens k i (stripe k i) u n = iteratedDeriv n wheel (u / span k i) := by
  unfold lens Stroke.D stripe
  simp only [div_eq_inv_mul]
  rw [iteratedDeriv_comp_const_smul (wheel_smooth.of_le (WithTop.coe_le_coe.mpr le_top))]
  simp [Complex.real_smul, (span_pos k i).ne']

lemma lens_stripe_real [UIdx] (k i u n) :
    conj (lens k i (stripe k i) u n) = lens k i (stripe k i) u n := by
  rw [lens_stripe]
  have e : Complex.conjCLE ∘ wheel = wheel := funext fun _ => Complex.conj_ofReal _
  refine Eq.trans (b := iteratedDeriv n (Complex.conjCLE ∘ wheel) (u / span k i)) ?_ (by rw [e])
  rw [iteratedDeriv, iteratedDeriv, Complex.conjCLE.iteratedFDeriv_comp_left]
  rfl

section
variable [Scale] [Fact Scale.Ok] {k : Hy ℤ} {l : Hy Lane}

lemma stripe_type (J : Job k l) (i : Fin 4) (u : Hy ℝ) :
    Typed (speed i) 0 (stripe k i) u := by
  refine (win_typed _).comp_centered (f := fun v => v / span k i) ?_
  refine (((Typed.id_sub (p := speed i)).mul
    (.const (span_size J i).inv.cost)).mono_cost (.of_forall (add_neg_cancel _).ge)).congr
    (.of_forall (Filter.Eventually.of_forall fun _ => ?_))
  dsimp only; rw [← sub_div, div_eq_mul_inv]

lemma stripe_width (J : Job k l) (i : Fin 4) {u : Hy ℝ}
    (live : Ev (¬stripe k i =ᶠ[𝓝 u] fun _ => 0)) :
    Cost (speed i) u := by
  obtain ⟨y, ny, c⟩ := rim live J.year.ok
  refine (((Cost.const 2).mul_left (span_size J i).cost).of_le ?_).of_diff
    (c.mono (by upar [speed_low i]))
  filter_upwards [ny] with _ ny
  have h := lt_of_not_ge (mt wheel_zero ny)
  rw [abs_div, abs_of_pos (span_pos ..), div_lt_iff₀ (span_pos ..)] at h
  exact h.le

end

variable [WriterMap] [Ribbons] [Playback]

def amount : Hy (ℤ → Lane → Fin 4 → ℤ → ℝ) :=
  fun k l i p => if i = 0 then coat k l p else h k ^ 4

def pool : Hy (ℤ → Fin 4 → Finset (ℤ × Harm)) :=
  fun k i => (if i = 0 then pages (dest k) else {0}) ×ˢ harmonics k

omit [WriterMap] [Ribbons] [Playback] in
lemma pool_card [DatesOk] [Scale] {k : Hy ℤ} {l : Hy Lane} (J : Job k l) (i : Fin 4) :
    Cost (E := ℝ) (-1) (pool k i).card := by
  have : Fact Scale.Ok := ⟨J.year.ok⟩
  simp only [pool, Finset.card_product, Nat.cast_mul]
  refine Cost.mul_left ?_ ((Cost.of_real ((harmonics_size J.year).1.mono level_le_sub)).mono (by upar))
  split
  · exact .of_real_one (DatesOk.span (DatesOk.dates J.year).dest_alive).card
  · exact .const _

structure Ridge [Scale] (k : Hy ℤ) (l : Hy Lane) (i : Fin 4) (p : Hy ℤ)
    (n : Hy Harm) : Prop where
  job : Job k l
  page : i = 0 → Ev (p ∈ pages (dest k))
  harm : Ev (n ∈ harmonics k)

omit [WriterMap] [Ribbons] [Playback] in
lemma of_pool [Scale] {k : Hy ℤ} {l : Hy Lane} (J : Job k l) {i : Fin 4} {r : Hy (ℤ × Harm)}
    (hr : Ev (r ∈ pool k i)) : Ridge k l i r.1 r.2 := by
  simp only [pool, Finset.mem_product] at hr
  exact ⟨J, fun e => by simpa only [ite_eq_left e] using hr.left, hr.right⟩

variable [Palette]

def dyeLine : Hy (ℤ → Lane → Fin 4 → ℤ → Harm → Spec1) :=
  fun k l i p n => if i = 0 then tint k l p n else stripe k i

omit [WriterMap] [Ribbons] [Playback] in
lemma turn_lens [UIdx] (k l i p n u j) :
    turn i (lens k i (dyeLine k l i p n) u j) = lens k i (dyeLine k l i p n) u j := by
  unfold dyeLine
  split
  · subst i; rfl
  · unfold turn; split
    · rfl
    · exact lens_stripe_real ..

def dyeCost (i : Fin 4) : ℝ := if i = 0 then -18 else 0

namespace Ridge

variable [Bench] [Stock] [Annual] [Colors] [Low.Program] [Angular] [PaletteOK]
variable [Scale] {k : Hy ℤ} {l : Hy Lane} {i : Fin 4} {p : Hy ℤ} {n : Hy Harm}
variable (r : Ridge k l i p n)
include r

lemma smooth : Ev (ContDiff ℝ ∞ (dyeLine k l i p n)) := by
  unfold dyeLine
  split
  · exact (PaletteOK.tag r.job (r.page ‹_›) r.harm).1
  · exact .of_forall (wheel_smooth.comp (contDiff_id.div_const _))

variable [Fact Scale.Ok]

lemma typed (u : Hy ℝ) : Typed (speed i) (dyeCost i) (dyeLine k l i p n) u := by
  by_cases e : i = 0
  · subst i
    exact ((PaletteOK.tag r.job (r.page rfl) r.harm).2.2 u).mono_p
      (show Ev (_ ≤ 3*α) by upar)
  · simpa only [dyeLine, dyeCost, ite_eq_right e] using stripe_type r.job i u

lemma lens_type (u : Hy ℝ) {j : Hy ℕ} (sj : Std YY j) :
    Typed (speed i) (-18) (fun t => lens k i (dyeLine k l i p n) t j) u := by
  refine ((Typed.const ((span_size r.job i).cost.ofReal.pow sj)).mul
    (deriv_type r.smooth (r.typed u) sj)).mono_cost ?_
  exact .of_forall (by intro; unfold dyeCost; split <;> linarith)

lemma tag : Brushwork.TagOK k i (dyeLine k l i p n) :=
  ⟨r.smooth, fun u _ sj => (r.lens_type u (sj.mono levels)).val⟩

variable {u : Hy ℝ} (live : Ev (¬dyeLine k l i p n =ᶠ[𝓝 u] fun _ => 0))
include live

omit [Bench] [Stock] [Annual] [Colors] [Low.Program] [Angular] [PaletteOK]
  [WriterMap] [Ribbons] [Playback] in
lemma width (e : i ≠ 0) : Cost (0.9*δ) u := by
  simp only [dyeLine, ite_eq_right e] at live
  simpa only [speed, ite_eq_right e] using stripe_width r.job i live

lemma gap (e : i = 0) {q : Hy ℝ} (sh : Sheet k l p q) :
    u ≐[sub] Vat.gap k l p := by
  obtain ⟨y, ny, c⟩ := rim live r.job.year.ok
  simp only [dyeLine, ite_eq_left e] at ny
  have d : y ≐[sub] Vat.gap k l p :=
    (PaletteOK.tag r.job (r.page e) r.harm).2.1 ny
  have a := c.strict sh.gap_cost (by upar [sh.bounds]) (.const _) ((Std.const _).map₂ sh.pitch.1 (·-·))
  ugrow [a, d]

lemma rate (e : i = 0) {q : Hy ℝ} (sh : Sheet k l p q) : ExactCost (1-q) |u| := by
  have d := (r.gap live e sh)
  refine sh.gap_cost.of_same ((d.2.nz (sh.gap_cost.pos.mono fun h => h.ne')).mono abs_pos.mpr) ?_
  ugrow [d]

variable [MarkReady] [Pitch]

omit [Palette] [Low.Program] [Angular] [PaletteOK] [Fact Scale.Ok] live in
lemma sheet (e : i = 0) : ∃ q : Hy ℝ, Sheet k l p q :=
  Sheet.find r.job (r.page e)

lemma region : Region i u := by
  by_cases e : i = 0
  · obtain ⟨q, sh⟩ := r.sheet e
    have h := r.rate live e sh
    exact ⟨(Cost.of_norm h.cost).mono (by upar [sh.bounds]),
      h.pos.mono fun z _ => abs_pos.mp z,
      (h.inv.cost.mono (by upar [sh.bounds])).of_norm_eq (.of_forall
        (by intro; simp [reciprocal, e]))⟩
  · exact ⟨(r.width live e).mono (by upar), .of_forall fun h => (e h).elim,
      .of_zero (.of_forall (ite_eq_right e))⟩

variable [DeviceOK] [Built] [WriterOK] [StampOK]

lemma size {b : Hy ℝ} (env : EnvTag i u b) : Cost b (amount k l i p) := by
  by_cases e : i = 0
  · obtain ⟨q, sh⟩ := r.sheet e
    simp only [amount, ite_eq_left e]
    refine (Cost.of_real (r.job.coat sh.mem sh.pitch)).mono ?_
    rcases env with h | ⟨-, c, sc, -, le, h⟩
    · upar [h, sh.bounds]
    · have w := (r.job.year.ok.rpow_le_rpow sc
        ((Std.const _).map₂ sh.pitch.1 (·-·))).mp (le.trans (r.rate live e sh).upper)
      upar [h, w]
  · have h := env.resolve_right (fun g => e g.1)
    simp only [amount, ite_eq_right e]
    exact ((wave r.job).cost.pow (.const 4)).mono (by upar [h])

end Ridge

/-! ## Sending level balance

The free temporal waveform has the potentially largest coefficients:
the payload has still to attenuate down all the terminal wiring masks.
The pole for exit of those masks can be shared back along this early
waveform. Thus the large powers balance on the ridge itself.
-/

def balance : Hy (ℤ → Lane → Fin 4 → ℤ → ℝ → ℝ) :=
  fun k l i p u => amount k l i p * Nib.spike k i * u ^ Nib.weight i

namespace Ridge

omit [Device] [WriterMap] [Ribbons] [Playback] [Palette] in
lemma budget {q : Hy ℝ} (b : Ev (0.97 * δ ≤ 1-q ∧ 1-q ≤ 1.03 * δ)) :
    Ev (4 - dyeCost 0 ≤
      ((σE - (1-q)) * S + 160 + (-σE) * depth 0) + (1-q) * Nib.weight 0) := by
  change Ev (4 - (-18) ≤
    ((σE - (1-q)) * S + 160 + (-σE) * ↑(2*mE*nE)) + (1-q) * ↑(2*mE*nE+2))
  upar [b]

variable [Bench] [Stock] [Annual] [Colors] [Low.Program] [Angular] [PaletteOK]
variable [MarkReady] [Pitch] [DeviceOK] [Built] [WriterOK] [StampOK]
variable [Scale] [Fact Scale.Ok] {k : Hy ℤ} {l : Hy Lane} {i : Fin 4} {p : Hy ℤ} {n : Hy Harm}
variable (r : Ridge k l i p n) {u : Hy ℝ}
include r

/-- Even in the first slot we are small on the ridge, in a symbol norm. -/
lemma balanced (live : Ev (¬dyeLine k l i p n =ᶠ[𝓝 u] fun _ => 0)) :
    Typed 0.99 (4-dyeCost i) (balance k l i p) u := by
  by_cases e : i = 0
  · subst i
    obtain ⟨q, sh⟩ := r.sheet rfl
    have d : Std YY (depth 0) := show Std YY (2*mE*nE) by upar
    have h := typed_power (by upar [sh.bounds]) (weightStd 0)
      (Cost.of_norm (r.rate live rfl sh).cost)
    have c := Cost.of_real (r.job.coat sh.mem sh.pitch)
    exact ((Typed.const (c.mul ((power r.job (a := σE) (by upar)).inv.cost.pow d))).mul h).mono
      (by upar [sh.bounds]) (budget sh.bounds)
  · unfold balance
    simp only [Nib.spike, Nib.weight, amount, dyeCost, ite_eq_right e, pow_zero, mul_one]
    exact Typed.const (((wave r.job).cost.pow (.const 4)).mono (by upar))

end Ridge

variable [Angular] [Ink] [Shapes]

/-- Temporal waveform for a single page-harmonic row. -/
def lace : Hy (ℤ → Lane → Fin 4 → ℤ → Harm → Spec1) :=
  fun k l i p n =>
    Nib.line k l i (ell k l n) (amount k l i p) (dyeLine k l i p n)

lemma lace_eq [UIdx] (k l i p n u) :
    lace k l i p n u =
      (balance k l i p u : ℂ) * ratioA k l i *
        rhythm k l i (ell k l n) u * dyeLine k l i p n u := by
  rw [lace, Nib.line, Stroke.row, balance, rhythm]
  push_cast
  ac_rfl

def harp : Hy (ℤ → Lane → Fin 4 → Spec1) :=
  fun k l i u => ∑ r ∈ pool k i, lace k l i r.1 r.2 u

@[instance_reducible] def makeMailbox : Mailbox :=
  ⟨fun k l i => paper k (harp k l i)⟩

section
variable [Bench] [Stock] [Annual] [Colors] [Low.Program] [PaletteOK]
variable [MarkReady] [Pitch] [DeviceOK] [Built] [WriterOK] [StampOK]
variable [AngularOK] [InkOK] [ShapesOK]
variable [Scale] [Fact Scale.Ok] {k : Hy ℤ} {l : Hy Lane}

lemma Ridge.fan {i : Fin 4} {p : Hy ℤ} {n : Hy Harm} (r : Ridge k l i p n) :
    Fan k 4 (lace k l i p n) where
  smooth := r.smooth.mono (line_smooth _ _ _ _ _)
  loc nz := (r.region (nz.mono fun w e => w (by rw [lace_eq, e.self_of_nhds, mul_zero]))).radius
  typed u := by
    by_cases d : Ev (dyeLine k l i p n =ᶠ[𝓝 u] fun _ => 0)
    · refine Typed.zero.congr (d.mono fun e => e.mono fun v ev => ?_)
      simp only [Vat.back, lace_eq, ev, mul_zero]
    have m : Typed 0.99 0 (fun v => cis ((tone k l i (ell k l n) - 1)/h k * v)) u := by
      apply Typed.cis
      have c := (tone_cost r.job i (ell_cost r.job r.harm)).div (wave r.job)
      refine (((Typed.const c).mul Typed.id_sub).mono_cost (by upar)).congr ?_
      exact .of_forall (Filter.Eventually.of_forall fun _ => (mul_sub ..).symm)
    have t := ((r.balanced (ev_not.mpr d)).map Complex.ofRealCLM).mul
      (.const (ratioA_cost r.job i))
    refine (((t.mul m).mul ((r.typed u).mono_p (by upar [speed_low i]))).mono_cost
      (by upar)).congr (.of_forall (Filter.Eventually.of_forall fun _ => ?_))
    dsimp only
    rw [Vat.back, lace_eq, ← mul_assoc, mul_left_comm _ (_ * ratioA ..), rhythm, ← Micro.cis_add]
    rw [show ∀ a x h : ℝ, -(x/h) + a*x/h = (a-1)/h*x by intros; ring]
    rfl

variable [DatesOk]

lemma harp_fan (J : Job k l) (i : Hy (Fin 4)) : Fan k 2 (harp k l i) := by
  obtain ⟨j, e⟩ := Tagged.finite_eq i
  have f : Fan k 2 (harp k l j) := by
    unfold harp
    exact (Fan.sum (f := fun r : ℤ × Harm => lace k l j r.1 r.2)
      (fun _ hr => (of_pool J hr).fan) (pool_card J j)).mono (by upar)
  refine ⟨?_, fun nz => f.loc ?_, fun u => (f.typed u).congr ?_⟩
  · filter_upwards [f.smooth, e] with _ h g; rwa [g]
  · filter_upwards [nz, e] with _ h g; rwa [← g]
  · exact e.mono fun g => by rw [g]

attribute [local instance] makeMailbox

omit [Scale] [Fact Scale.Ok] in
theorem makeMailOK : MailOK where
  request J i j := by
    have : Fact Scale.Ok := ⟨J.year.ok⟩
    exact (harp_fan J i).request J j

end
end Paper
end

/-! ## Execution -/

section
namespace Paper
open scoped FilterAll

open Ultra Param Cal Feas Low Stab Code Bridge
open Spec Stroke Quill Nib Vat
open Micro (cis)
open scoped ContDiff Topology ComplexConjugate

variable [Device] [WriterMap] [Ribbons] [Playback]

def shade : Hy (Lane → ℝ) := fun l => if l.2 = none then 0 else 1-ι

/-- Work in logarithms up to the point of clipping; we never need
a large positive exponential. -/
def fieldLog : Hy (ℤ → Lane → ℤ → ℝ → ℝ) :=
  fun k l p u =>
    let lh := Real.log (h k)
    let cap := -(rates (cal.labelStack k)).m * Real.log (K k l p) + shade l * lh + lh
    let ext := (4*aW + 12) * lh
    cap - ext + depth 0 * (-(σE * lh)) +
      Nib.weight 0 * Real.log (max (h k) |u|)

def clipped : Hy (ℤ → Lane → Fin 4 → ℤ → ℝ → ℝ) :=
  fun k l i p u => if i = 0 then Real.exp (min (fieldLog k l p u) 0) else h k ^ 4

lemma exp_field [UIdx] (k : ℤ) (l : Lane) (p : ℤ) {u : ℝ} (hu : h k ≤ |u|) :
    Real.exp (fieldLog k l p u) = balance k l 0 p u := by
  have pow {a : ℝ} (h : 0 < a) (b : ℝ) :
      Real.exp (b * Real.log a) = a ^ b := by rw [mul_comm, Real.rpow_def_of_pos h]
  have w := h_pos k
  have d : h k ^ shade l = darkScale k l := by
    unfold shade darkScale; split
    · rw [Real.rpow_zero]
    · rfl
  have even : Even (Nib.weight 0) :=
    show Even (2*mE*nE+2) from ((even_two_mul _).mul_right _).add (by decide)

  simp only [fieldLog, max_eq_right hu, Real.exp_add, Real.exp_sub, Real.exp_nat_mul,
    Real.exp_neg, pow w, pow (K_pos ..), Real.exp_log w, d,
    Real.exp_log (w.trans_le hu), even.pow_abs]
  rfl

section
variable [Palette] [Bench] [Stock] [Annual] [Colors] [Low.Program] [Angular] [PaletteOK]
variable [MarkReady] [Pitch] [DeviceOK] [Built] [WriterOK] [StampOK]
variable [Scale] {k : Hy ℤ} {l : Hy Lane} {i : Fin 4} {p : Hy ℤ} {n : Hy Harm}

lemma Ridge.clip (r : Ridge k l i p n) {u : Hy ℝ}
    (nz : Ev (dyeLine k l i p n u ≠ 0)) :
    Ev (clipped k l i p u = balance k l i p u) := by
  have : Fact Scale.Ok := ⟨r.job.year.ok⟩
  by_cases e : i = 0
  · subst i
    have live : Ev (¬dyeLine k l 0 p n =ᶠ[𝓝 u] fun _ => 0) :=
      nz.mono fun h e => h e.self_of_nhds
    obtain ⟨q, sh⟩ := r.sheet rfl
    have a := (wave r.job).cost.lt (r.rate live rfl sh) (by upar [sh.bounds]) (.const _)
      ((Std.const _).map₂ sh.pitch.1 (·-·))
    have b := (Cost.of_bound (r.balanced live).val).lt (.const one_pos)
      (.of_forall (show 0 < (4 : ℝ) - -18 by norm_num)) (.const _) (.const _)
    filter_upwards [a, b] with _ x y
    rw [clipped, ite_eq_left rfl, ← exp_field k l p x.le] at *
    rw [min_eq_left (Real.exp_le_one_iff.mp y.le)]
  · exact .of_forall (by intro; simp [balance, clipped, amount, Nib.spike, Nib.weight, e])

end

section
omit [WriterMap] [Ribbons]
variable [Session] {W : Work}

omit [Device] [Playback] in
lemma aW_comp : Comp (plan .low) W aW :=
  ((((Comp.one.sub Power.sigE.comp).mul
    ((Comp.nat_std (show Std TicketLvl S by upar)).sub .decimal)).sub .ofNat).div .ofNat
      (fun _ => .of_le (.of_forall zero_le_one) (by upar)))

omit [Device] [Playback] in
lemma shade_comp (l : Hy Lane) : Comp (plan .low) W (shade l) := by
  by_cases e : Ev (l.2 = none)
  · exact Comp.zero.congr (here_all (ite_eq_left ¡e).symm)
  · exact (Comp.one.sub iota_comp).congr (here_all (ite_eq_right ¡(ev_not.mpr e)).symm)

lemma m_comp [RatesOk] [RatesExec] {k : Var ℤ} (hk : PrintHere W k) :
    Comp (plan .low) W ((rates (cal.labelStack k)).m) := by
  have h := RatesExec.run hk.plate
  have sep [Point] (a : Active W) : 1 ≲[(plan .low).poly] (rates (cal.labelStack k)).κ := by
    have hz := AliveStack.plate (hk.alive a)
    have d := RatesOk.speed hz
    have e := (RatesOk.valid hz).mono fun g => g.κ_pos
    apply Budget.Bound.mono _ Precision.low.sub_le
    have c : Cost 0 (rates (cal.labelStack k)).κ⁻¹ :=
      (Cost.std (show Std YY (id (S : ℝ)) by upar)).of_diff ((Cost.const 10).of_le d)
    ugrow [c.real_one, e]
  exact (((h.fst.inv sep).add (.div_two .one)).sub (.div_two .one)).sub
    ((((h.snd.fst.app 0).div h.fst sep).add ((h.snd.fst.app 1).div h.fst sep)).div_two)
end

section
variable [Bench] [Stock] [Annual] [Colors]
variable [Session] [DeviceOK] [RatesOk] [RatesExec] [MarkReady] [Pitch] [PitchExec]
variable {W : Work} {k : Var ℤ} {b : Hy Bool} {s : Hy ℕ} (hk : WriteHere W k b s)
variable {l : Hy Lane} {i : Fin 4} {p : Var ℤ} (hp : i = 0 → OpenPage W k l p b s)
variable {u : Var ℝ} (hu : Comp (plan .low) W u)
include hk hp hu

lemma clipped_comp : Comp (plan .low) W (clipped k l i p u) := by
  have hc := h_comp (p := .low) hk.toPrintHere
  by_cases e : i = 0
  swap
  · simpa only [clipped, ite_eq_right e] using hc.pow 4
  have o := hp e
  have hw [Point] (a : Active W) : 1 ≲[(plan .low).poly] h k :=
    Precision.low.hh_same.2.trans
      ((h_same (o.job a).year).2.mono (level_le_sub.trans Precision.low.sub_le))
  have lk := o.K.log fun a => by
    have : Fact Scale.Ok := ⟨(o.job a).year.ok⟩
    obtain ⟨q, sh⟩ := o.sheet a
    exact .of_le (.of_forall zero_le_one) sh.large
  have lu := (hc.max hu.abs).log fun a => (hw a).trans
    (.of_le (.of_forall (h_pos k).le) (.of_forall (le_max_left ..)))
  have lh := hc.log hw
  have d : Std TicketLvl (depth 0) := show Std TicketLvl (2*mE*nE) by upar
  have w : Std TicketLvl (Nib.weight 0) := d.map (·+2)

  have g : Comp (plan .low) W (fieldLog k l p u) :=
    let c := (((m_comp hk.toPrintHere).neg.mul lk).add ((shade_comp l).mul lh)).add lh
    ((c.sub (((Comp.ofNat.mul aW_comp).add .ofNat).mul lh)).add
      ((Comp.nat_std d).mul (Power.sigE.comp.mul lh).neg)).add
        ((Comp.nat_std w).mul lu)
  subst i
  exact (g.min .zero).exp fun _ => .of_le (.of_forall (Real.exp_pos _).le)
    (.of_forall (Real.exp_le_one_iff.mpr (min_le_right _ _)))

variable [Low.Program] [Angular] [AngularExec] [PayloadOk] [PayloadExec] [RpowAPI]
attribute [local instance] makePalette

variable {n : Var Harm} (hn : Comp (plan .low) W (freq n)) (mn : Here W (n ∈ harmonics k))
include hn mn

omit [RatesExec] in
lemma dye_comp : Comp (plan .low) W (dyeLine k l i p n u) := by
  by_cases e : i = 0
  · subst i
    exact (hp rfl).tint_comp hn mn hu
  · simp only [dyeLine, ite_eq_right e]
    exact win_comp ((speed_power i).divide hk.toPrintHere hu)

variable [PaletteOK] [Built] [WriterOK] [StampOK]
variable [Ink] [InkOK] [Shapes] [ShapesOK] [ShapesExec] [AngularOK]
variable (hl : Ev (l ∈ active))
include hl

lemma lace_comp : Comp (plan .low) W (lace k l i p n u) := by
  have t := tone_comp hk hl i (ell_comp hk hl hn)
  have g : Comp (plan .low) W (gain k l i) := by
    unfold gain; split
    · exact InkOK.comp hk hl
    · exact .one_complex
  refine ((((clipped_comp hk hp hu).ofReal.mul_complex
    (g.mul_complex (comp_inv_anchor i))).mul_complex
      (cis_comp (divide_wave hk.toPrintHere (t.mul hu)))).mul_complex
        (dye_comp hk hp hu hn mn)).congr ?_
  simp only [lace_eq]
  change Here W ((clipped k l i p u : ℂ) * ratioA k l i * rhythm k l i _ u * _ = _)
  refine Here.of fun a => ?_
  by_cases d : Ev (dyeLine k l i p n u = 0)
  · filter_upwards [d] with _ z; rw [z, mul_zero, mul_zero]
  have r : Ridge k l i p n :=
    ⟨hk.job hl a, fun e => (hp e).page.ev a, mn.ev a⟩
  filter_upwards [r.clip (ev_not.mpr d)] with _ g; rw [g]

omit hp hn mn
lemma harp_comp [DatesExec] (j : Hy (Fin 4)) : Comp (plan .low) W (harp k l j u) := by
  obtain ⟨i, e⟩ := Tagged.finite_eq j
  suffices Comp (plan .low) W (harp k l i u) from
    this.congr (here_all congrArg (fun s => harp k l s u) (¡e).symm)
  simp only [harp, pool, Finset.sum_product]
  split
  · refine pages_sum hk.toPrintHere _ fun {U} d p m c => ?_
    have o : OpenPage U k l p b s := ⟨hk.mono d, hl, m, c⟩
    exact sum_harmonics (hk.mono d).toPrintHere _ fun _ d' _ hn mn =>
      lace_comp (hk.mono (d'.trans d)) (fun _ => o.mono d') (hu.mono (d'.trans d)) hn mn hl
  · rename_i ne
    simp only [Finset.sum_singleton]
    exact sum_harmonics hk.toPrintHere _ fun _ d _ hn mn =>
      lace_comp (hk.mono d) (fun h => (ne h).elim) (hu.mono d) hn mn hl

attribute [local instance] makeMailbox

omit hk hu hl [Session] in
theorem makeMailExec [DatesOk] [DatesExec] : MailExec where
  comp hk _ hl i j _ hq := by
    refine paper_comp hk hl ?_ (fun d _ h => harp_comp (hk.mono d) h hl i) j hq
    intro _ a
    have J := hk.job hl a
    have : Fact Scale.Ok := ⟨J.year.ok⟩
    exact harp_fan J i

end
end Paper
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Write.Paper.makeMailbox
  SmoothBranching.CPU.Write.Paper.makeMailOK SmoothBranching.CPU.Write.Paper.makeMailExec

/-!
# What arrives at the terminal

Signed fields with almost pure carrier, normalized separately from
the amplitude paid by the system. We check global field properties
and the local match with the brushes. We will then verify against
the spectral rendering.
-/

section
namespace Panel

open Ultra Param Cal Low Stab Code Bridge Spec Tagged
open Nib Brushwork Paper
open Micro (cis)
open scoped ContDiff Topology ComplexConjugate

open EAlg

lemma pulse_center [Scale] [Fact Scale.Ok] {f : Hy Face} (s : SoftFace f)
    {x : Hy (V 4)} (m : Mic σ0 f.center x) {b : Hy ℝ} (hb : Ev (0.8 ≤ b)) :
    Typed b b (fun y => f.phase y - f.phase x) x :=
  (s.phase.halo m.tiny).2.push_center
    ((((s.sharp.phase.halo m.tiny).of_le (j := 0+1) (by upar)).fderiv.val).mono level_le_sub)
    (by upar [hb]) (by upar [hb])

lemma pole_type [Scale] [Fact Scale.Ok] (i : Fin 4) {x : Hy (V 4)} {u : Hy (V 4 → ℝ)}
    (r : Region i (u x)) (t : Typed 0.8 0.8 (fun y => u y - u x) x) :
    Typed 0.8 poleCost (fun y => reciprocal i (u y)) x := by
  by_cases e : i = 0
  swap
  · simp only [reciprocal, ite_eq_right e]; exact .zero
  subst i
  have q : Cost poleCost (u x)⁻¹ := r.inv
  let w : Hy (V 4 → ℝ) := fun y => (u x)⁻¹ * u y
  have h : Ev (w x = 1) := r.safe.mono fun n => inv_mul_cancel₀ (n rfl)
  have a : Typed 0 0 (fun z => z⁻¹) (w x) :=
    ((Warm.of_std (P := (· ≠ 0)) (.const _) (.of_forall one_ne_zero)).typed
      (.const (fun z : ℝ => z⁻¹)) (.of_forall (fun _ nz => contDiffAt_id.inv nz))).congr_point
        (h.mono Eq.symm)

  have t' : Typed 0.8 0 (fun y => w y - w x) x := by
    simp only [w, ← mul_sub]
    exact ((Typed.const q).mul t).mono_cost (by upar)
  refine (((Typed.const q).mul (a.comp_centered t')).mono_cost (by upar)).congr ?_
  exact r.safe.mono fun n => Filter.Eventually.of_forall fun y => by
    change (u y)⁻¹ = (u x)⁻¹ * ((u x)⁻¹ * u y)⁻¹
    rw [mul_inv, inv_inv, ← mul_assoc, inv_mul_cancel₀ (n rfl), one_mul]

variable [Device]

lemma read [Meter] [ListenAPI] [Scale] {k : Hy ℤ} {l : Hy Lane} (J : Job k l)
    {m : Hy Fld} (hm : ValidN m) : ReadCost 0 (rd k l m) :=
  (ListenAPI.rd_cost J (ListenAPI.valid_reads hm)).mono J.year.ok (by upar)

variable [WriterMap] [Ribbons]

def ray : Hy (ℤ → Lane → Fin 4 → V 4 → ℝ) := fun k l i => (socket k l i).phase

variable [Annual]

def mat : Hy (ℤ → Lane → V 4 → ℝ) :=
  fun k l => stampCut σ0 (jobGate k l) (cal.write k)

variable [Built] [Cal.Program] [Bench] [Stock] [Colors]

section
variable [WriterOK] [RibbonsOK] [Scale] {k : Hy ℤ} {l : Hy Lane}

lemma soft (J : Job k l) (i : Fin 4) : SoftFace (socket k l i) :=
  RibbonsOK.soft J.write ((in_mem J i).mono fun h => by simpa [Circuit.sockets] using h)
end

variable [ColorsOK]

def yoke : Hy (ℤ → Lane → Fin 4 → V 4 → V 3) :=
  fun k l i x => transverse k l i (x - gateMark k l)

variable [Angular]

def packer : Hy (ℤ → Lane → Fin 4 → Harm → V 4 → Args) :=
  fun k l i n x => exactArgs k l i (ell k l n) (yoke k l i x) (ray k l i x)

omit [Annual] in
lemma packer_cd [UIdx] (k l i n x) (h : ContDiffAt ℝ ∞ (ray k l i) x)
    (safe : i = 0 → ray k l i x ≠ 0) :
    ContDiffAt ℝ ∞ (packer k l i n) x := by
  have r : ContDiffAt ℝ ∞ (fun y => reciprocal i (ray k l i y)) x := by
    unfold reciprocal; split
    · exact h.inv (safe ‹_›)
    · exact contDiffAt_const
  refine contDiffAt_pi.mpr ?_
  intro a
  cases a <;> simp only [packer, exactArgs, Nib.pack]
  case side =>
    simp only [yoke, transverse, Pi.sub_apply]
    fun_prop
  case lag => exact contDiffAt_const.mul h
  case pole => exact contDiffAt_const.mul r
  case chart =>
    split
    · exact contDiffAt_const.mul r
    · exact contDiffAt_const.mul h
  all_goals exact contDiffAt_const

section
variable [Scale] [Fact Scale.Ok] {k : Hy ℤ} {l : Hy Lane} (J : Job k l)
include J

omit [Annual] [Angular] in
lemma yoke_typed (i : Fin 4) {x : Hy (V 4)} (hx : Mic σ0 (gateMark k l) x) :
    Typed 0.8 0 (yoke k l i) x := by
  refine ((transverse_typed J i hx.bound).comp_centered (f := fun z => z-gateMark k l) ?_).mono_p
    (show Ev (σ0 ≤ _) by upar)

  simp only [sub_sub_sub_cancel_right]
  exact .id_sub

end

variable [Palette]

def pouch : Hy (ℤ → Lane → Fin 4 → ℤ → Harm → V 4 → Tags) :=
  fun k l i p n x _ => lens k i (dyeLine k l i p n) (ray k l i x)

variable [Codec] [Cabinet] [Ink] [Shapes]

/-- One normalized field. -/
def sheetlet : Hy (ℤ → Lane → Fld → Fin 4 → ℤ → Harm → CFld) :=
  fun k l m i p n x =>
    mat k l x • pane k l i (ell k l n) (rd k l m) (dyeLine k l i p n)
      (yoke k l i x) (ray k l i x)

@[instance_reducible] def makeGlow : Glow :=
  ⟨fun k l m => sheetlet k l m 0, fun k l m i => sheetlet k l m i 0⟩

attribute [local instance] makeGlow

lemma other [UIdx] (k l m i p n) (e : i ≠ 0) :
    sheetlet k l m i p n = Glow.rest k l m i n := by
  change _ = sheetlet k l m i 0 n
  unfold sheetlet dyeLine
  simp only [ite_eq_right e]

lemma by_leaf [UIdx] (k l m i p n) :
    leaf k l m p (fun _ => n) i = sheetlet k l m i p n := by
  rw [leaf]; split
  · subst i; rfl
  · exact (other _ _ _ _ _ _ ‹_›).symm

lemma supported [UIdx] (k l m i p n x) (nz : sheetlet k l m i p n x ≠ 0) :
    mat k l x ≠ 0 ∧ ¬dyeLine k l i p n =ᶠ[𝓝 (ray k l i x)] fun _ => 0 := by
  refine ⟨fun z => nz ?_, fun e => nz ?_⟩
  · rw [sheetlet, z, zero_smul]
  · funext c; rw [sheetlet, Pi.smul_apply, pane_zero _ _ _ _ _ _ _ e, smul_zero]; rfl

def fringe : Hy (ℤ → Lane → Fin 4 → Harm → ℝ) :=
  fun k l i n => Hb.sign i * (tone k l i (ell k l n) / h k)

def motif : Hy (ℤ → Lane → Fld → Fin 4 → ℤ → Harm → SymIx → V 4 → ℂ) :=
  fun k l m i p n c x =>
    (mat k l x : ℂ) * hem i (ray k l i x) *
      marking k l i (rd k l m) c (packer k l i n x) (pouch k l i p n x)

lemma sheetlet_apply [UIdx] (k l m i p n x c) :
    sheetlet k l m i p n x c =
      cis (fringe k l i n * ray k l i x) * motif k l m i p n c x := by
  rw [sheetlet, Pi.smul_apply, Complex.real_smul, pane, rhythm, turn_cis, motif, fringe,
    mul_div_right_comm, ← mul_assoc (Hb.sign ..)]
  unfold packer pouch
  ac_rfl

lemma motif_cd [UIdx] (k l m i p n c x) (h : ContDiffAt ℝ ∞ (ray k l i) x)
    (safe : i = 0 → ray k l i x ≠ 0)
    (ht : ContDiff ℝ ∞ (dyeLine k l i p n))
    {d : ℕ} (s : Tagged.Shape d {i} (marking k l i (rd k l m) c)) :
    ContDiffAt ℝ ∞ (motif k l m i p n c) x := by
  have dt (j : ℕ) : ContDiff ℝ ∞ (iteratedDeriv j (dyeLine k l i p n)) := by
    induction j with
    | zero => rwa [iteratedDeriv_zero]
    | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv'
  have a : ContDiffAt ℝ ∞ (mat k l) x := (chi_smooth ..).contDiffAt
  refine ((Complex.ofRealCLM.contDiff.contDiffAt.comp _ a).mul ?_).mul (s.contDiffAt (packer_cd _ _ _ _ _ h safe) ?_)
  · unfold hem; split
    · exact (Complex.ofRealCLM.contDiff.contDiffAt.comp _ h).pow _
    · exact contDiffAt_const
  · exact fun _ _ j _ => contDiffAt_const.mul ((dt j).contDiffAt.comp _ h)

variable [WriterOK] [AnnualOK]

section
variable [Scale] {k : Hy ℤ} {l : Hy Lane} {m : Hy Fld} {i : Fin 4} {p : Hy ℤ} {n : Hy Harm}
variable (J : Job k l) {x : Hy (V 4)}
include J

lemma patch (nz : Ev (sheetlet k l m i p n x ≠ 0)) : Mic σ0 (gateMark k l) x :=
  J.stamp.cut_mic (by upar) (by upar)
    (nz.mono fun h => (supported _ _ _ _ _ _ _ h).1)

variable (live : Ev (¬sheetlet k l m i p n =ᶠ[𝓝 x] fun _ => 0))
include live

lemma thick : Mic σ0 (gateMark k l) x := by
  have : Fact Scale.Ok := ⟨J.year.ok⟩
  obtain ⟨y, ny, c⟩ := rim live J.year.ok
  exact (patch J ny).trans (.of_pos (by upar) (by upar) (c.mono (by upar)))

variable [RibbonsOK]

lemma full : Ev (¬dyeLine k l i p n =ᶠ[𝓝 (ray k l i x)] fun _ => 0) := by
  have h := (Mic.of_eq (center J i)).trans (thick J live)
  have a := ((soft J i).phase.halo h.tiny).1
  filter_upwards [live, a] with _ lx g e
  apply lx
  have c : ContinuousAt (ray k l i) x := g.continuousAt
  exact (c.eventually e.eventuallyEq_nhds).mono fun y ey => not_ne_iff.mp fun nz =>
    (supported _ _ _ _ _ _ _ nz).2 ey

end

def peel : Hy (ℤ → Lane → Fld → Fin 4 → ℤ → Harm → CFld) :=
  fun k l m i p n x =>
    cis (-(Hb.sign i * Q k n * ray k l i x / h k)) • sheetlet k l m i p n x

omit [WriterOK] [AnnualOK] in
lemma peel_eq [UIdx] (k l m i p n x c)
    (e : Q k n = 1 + tilt k l ⬝ᵥ ell k l n) :
    peel k l m i p n x c =
      cis ((Hb.sign i * overtone k i (ell k l n)) * ray k l i x) *
        motif k l m i p n c x := by
  rw [peel, Pi.smul_apply, smul_eq_mul, sheetlet_apply, ← mul_assoc, ← Micro.cis_add, fringe, tone, e]
  congr 2
  have w := (h_pos k).ne'
  field_simp; ring

variable [Playback] [Low.Program] [PaletteOK] [MarkReady] [Pitch] [RibbonsOK] [AngularOK]
variable [Schedule] [Pass.Paint] [Meter] [Pilot] [DeviceOK] [ScheduleOK]
variable [DialAPI] [CabinetOK] [CodecOK] [BuiltOK] [ShapesOK] [InkOK] [SpecTheory] [ListenAPI]

section
variable [Scale] {k : Hy ℤ} {l : Hy Lane} {m : Hy Fld} {i : Fin 4} {p : Hy ℤ} {n : Hy Harm}
variable (r : Ridge k l i p n) (hm : ValidN m)
include r hm

lemma motif_quality {x : Hy (V 4)} (live : Ev (¬sheetlet k l m i p n =ᶠ[𝓝 x] fun _ => 0))
    (c : SymIx) :
    Ev (ContDiffAt ℝ ∞ (motif k l m i p n c) x) ∧ Typed 0.8 (-20) (motif k l m i p n c) x := by
  have : Fact Scale.Ok := ⟨r.job.year.ok⟩
  have hx := thick r.job live
  have hw := (Mic.of_eq (center r.job i)).trans hx
  have reg := r.region (full r.job live)
  have sf := soft r.job i
  have q := marking_quality r.job i (read r.job hm) c
  constructor
  · obtain ⟨d, -, s⟩ := q.1
    filter_upwards [(sf.phase.halo hw.tiny).1, reg.safe, r.smooth, s]
      with _ h nz ht s using motif_cd _ _ _ _ _ _ _ _ h nz ht s
  have t : Typed 0.8 0.8 (fun y => ray k l i y - ray k l i x) x :=
    pulse_center sf hw (.of_forall le_rfl)
  have v : Typed 0.8 radiusCost (ray k l i) x :=
    ((t.mono_cost (by upar)).add (.const reg.radius)).congr
      (.of_forall (Filter.Eventually.of_forall fun _ => (sub_add_cancel ..).symm))
  have b : Typed 0.8 0 (packer k l i n) x :=
    typed_pack r.job i (ell_cost r.job r.harm) (by upar) (yoke_typed r.job i hx)
      v (pole_type i reg t) Cost.zero Cost.zero
  have u := q.typed (t := pouch k l i p n) levels b (fun _ => -18) fun _ _ _ sj =>
    (r.lens_type _ (sj.mono levels)).comp_centered (t.mono_cost (by upar [speed_low i]))
  simp only [Finset.sum_singleton] at u
  have a : Typed 0.8 0 (mat k l) x :=
    (r.job.stamp.cut (by upar) x).mono_p (by upar)
  have g : Typed 0.8 0 (fun y => hem i (ray k l i y)) x := by
    unfold hem; split
    · simp only [sq]
      have z := v.map Complex.ofRealCLM
      exact (z.mul z).mono_cost (by upar)
    · exact .const (Cost.const 1)
  exact (((a.map Complex.ofRealCLM).mul g).mul u).mono_cost (by upar)

/-- Physical row is smooth, with bounds at carrier scale and slower
once the carrier is removed. The stamp ensures everything happens
inside a good chart. -/
lemma quality (x : Hy (V 4)) :
    Ev (ContDiffAt ℝ ∞ (sheetlet k l m i p n) x) ∧
      Typed 1 (-20) (sheetlet k l m i p n) x ∧ Typed 0.8 (-20) (peel k l m i p n) x := by
  have : Fact Scale.Ok := ⟨r.job.year.ok⟩
  by_cases d : Ev (sheetlet k l m i p n =ᶠ[𝓝 x] fun _ => 0)
  · exact ⟨d.mono fun e => contDiffAt_const.congr_of_eventuallyEq e, Typed.zero.congr d,
      Typed.zero.congr (d.mono fun e => e.mono fun y ey => by simp only [peel, ey, smul_zero])⟩
  have hx := (Mic.of_eq (center r.job i)).trans (thick r.job (ev_not.mpr d))
  have sf := soft r.job i
  have q := motif_quality r hm (ev_not.mpr d)
  have hℓ := ell_cost r.job r.harm
  have c (j : SymIx) (w b : Hy ℝ) (hb : Ev (0.8 ≤ b)) (hw : Cost (-b) w) :
      Typed b (-20) (fun y => cis (w * ray k l i y) * motif k l m i p n j y) x := by
    have z : Typed b 0 (fun y => cis (w * ray k l i y)) x := by
      apply Typed.cis; simp only [← mul_sub]
      exact ((Typed.const hw).mul (pulse_center sf hx hb)).mono_cost (.of_forall (neg_add_cancel _).ge)
    exact (z.mul ((q j).2.mono_p hb)).mono_cost (by upar)
  refine ⟨?_, Typed.pi fun j => ?_, Typed.pi fun j => ?_⟩
  · simp only [contDiffAt_pi, sheetlet_apply]
    refine ev_forall.mpr fun j => ?_
    obtain ⟨a, g⟩ := finite_eq j
    filter_upwards [g, (q a).1, (sf.phase.halo hx.tiny).1] with _ e u v
    rw [e]
    exact (Micro.contDiff_cis.contDiffAt.comp _ (contDiffAt_const.mul v)).mul u
  · simp only [sheetlet_apply]
    exact c j _ _ (by upar) ((Cost.const _).mul_left
      (((tone_unit r.job i hℓ).div (Quill.wave r.job)).mono (by upar)))
  · refine (c j _ _ (by upar) ((Cost.const (Hb.sign i)).mul_left
      ((overtone_cost r.job i hℓ).mono (by upar)))).congr ?_
    exact (Q_eq r.job).mono fun e => Filter.Eventually.of_forall fun y => peel_eq _ _ _ _ _ _ _ _ (e _)

lemma swatch [StampOK] : Swatch k l n i (sheetlet k l m i p n) where
  patch := patch r.job
  typed x := (quality r hm x).2.1
  demod x := (quality r hm x).2.2
  ch := by
    constructor
    · simp only [contDiff_iff_contDiffAt]
      exact ev_forall.mpr fun x => (quality r hm x).1
    intro s x hx
    by_cases d : Ev (sheetlet k l m i p n =ᶠ[𝓝 x] fun _ => 0)
    · let : Scale := ⟨s⟩
      have : Fact Scale.Ok := ⟨hx.1.1⟩
      exact Typed.zero.congr d
    have e := r.job.stamp.here (thick r.job (ev_not.mpr d)).zero.time
    obtain ⟨⟨-, b⟩, page, harm⟩ := r
    let : Scale := ⟨s⟩
    have j : Job k l :=
      ⟨hx.1.year.congr (e.mono fun g => (congrArg cal.yearOfCycle g).trans (cal.year_write _)),
        b⟩
    exact (quality (show Ridge k l i p n from ⟨j, page, harm⟩) hm x).2.1

end

theorem makeGlowOK [StampOK] : GlowOK where
  first J _ hm p hp n hn := by
    have : Fact Scale.Ok := ⟨J.year.ok⟩
    have r := Ridge.mk (p := p) (i := 0) J (fun _ => hp) hn
    refine ⟨swatch r hm, fun nz => ?_⟩
    obtain ⟨q, sh⟩ := r.sheet rfl
    exact r.gap (nz.mono fun g => (supported _ _ _ _ _ _ _ g).2) rfl sh
  rest J _ hm i e n hn := by
    have : Fact Scale.Ok := ⟨J.year.ok⟩
    have r := Ridge.mk (p := 0) (i := i) J (fun h => (e h).elim) hn
    refine ⟨swatch r hm, fun nz => ?_⟩
    exact ((r.width (nz.mono fun g => (supported _ _ _ _ _ _ _ g).2) e).mono (by upar)).real

attribute [local instance] makeBrushes

omit [MarkReady] [Pitch] in
theorem makeTraceOK [Quad.CanvasOK] : TraceOK where
  approx := by
    intro _ k l J m hm p hp n hn i c X w hx hv ht
    have : Fact Scale.Ok := ⟨J.year.ok⟩

    have r := Ridge.mk (p := p) (i := i) J (fun _ => hp) hn
    have one : Ev (mat k l (gateMark k l + X) = 1) := by
      refine J.stamp.cut_one (by upar) (show Std YY radiusCost by upar) (by upar)
        (.of_pos (by upar) (by upar) ?_)
      simpa only [gateMark, add_sub_cancel_left]
    have e : Ev (paintTags k l p n X i =
        lens k i (dyeLine k l i p n) (if i = 0 then w.T X else w.U i X)) := by
      refine .of_forall (funext fun j => ?_)
      simp only [paintTags, dyeLine, w]
      split
      · subst i
        rw [lens, Stroke.D, Complex.ofReal_pow]; rfl
      · rw [lens_stripe]
        simp only [Nib.span, Nib.speed, ite_eq_right ‹i ≠ 0›]
    refine ((pane_draft J i (ell_cost J hn) (read J hm) r.tag hx (.of_real hv) ht e c).of_eq ?_).bound
    filter_upwards [one] with _ g
    rw [by_leaf, sheetlet, g, one_smul, yoke, add_sub_cancel_left]
    rfl

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Write.Panel.makeGlow
  SmoothBranching.CPU.Write.Panel.makeGlowOK SmoothBranching.CPU.Write.Panel.makeTraceOK

end Panel
end

/-!
# Write agreement

Compare actual synthesis at a writing terminal. Even with the
envelope penalty this picks out exactly the sum of the pure waves.
-/

namespace Panel

open Ultra Param Cal Low Stab Code Bridge Spec EAlg
open Stroke Quill Nib Brushwork Paper
open scoped ContDiff

attribute [local instance] makeGlow makeMailbox

lemma env_std [Scale] {i : Fin 4} {u b : Hy ℝ} (e : EnvTag i u b) : Std YY b := by
  rcases e with d | ⟨-, c, s, -, -, d⟩
  · exact (Std.const _).congr (d.mono Eq.symm)
  exact (((show Std YY σE by upar).map₂ s (· - ·)).map₂
    (show Std YY (id (S:ℝ)) by upar) (· * ·)).congr (d.mono Eq.symm)

lemma side_cost [Scale] {x : Hy (V 3)} (hx : Cost 0 x) {s : Hy (Multiset (Fin 3))}
    (hs : Std YY s) : Cost 0 (Taylor.powMon s x) := by
  simp only [Taylor.powMon_eq_prod]
  exact Cost.prod_unit (.const _) fun i _ => (cost_fn hx i).pow_zero_cost
    (hs.map₂ (Std.of_mem_finite (.const Set.univ) (.of_forall Set.finite_univ)
      (.of_forall (Set.mem_univ i))) (fun s i => s.count i))

lemma orient_eq (f : Terms) (i : Fin 4) (x : V 4) (c : SymIx) :
    orient f i x c = turn i (f i x c) := by
  fin_cases i <;> rfl

variable [Device] [WriterMap] [Ribbons] [Palette] [Playback]
variable [Codec] [Cabinet] [Angular] [Ink] [Shapes]

def trellis : Hy (ℤ → Lane → Fin 4 → Fld → Chan → Spec1) :=
  fun k l i m w u => ∑ r ∈ pool k i, amount k l i r.1 *
    bandRow k l i (ell k l r.2) (rd k l m) w (dyeLine k l i r.1 r.2) u

lemma strike_cast [UIdx] (k l i m w u)
    (h : ∀ r ∈ pool k i, ContDiff ℝ ∞ (lace k l i r.1 r.2)) :
    strike k l i m w (harp k l i) u =
      ∑ r ∈ pool k i, strike k l i m w (lace k l i r.1 r.2) u := by
  unfold strike harp
  simp_rw [demod_sum (T := fun r : ℤ × Harm => lace k l i r.1 r.2) _ _ _ _ h, Finset.mul_sum]
  rw [Finset.sum_comm]

variable [Annual] [Built] [Cal.Program] [Bench] [Stock] [Colors]

section
variable [ColorsOK]

lemma cast_pool [UIdx] (k l m i) :
    castLight k l m i = ∑ r ∈ pool k i, amount k l i r.1 • sheetlet k l m i r.1 r.2 := by
  rw [castLight, pool, Finset.sum_product]
  split
  · subst i
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.smul_sum]
    rfl
  · rw [Finset.sum_singleton, Finset.smul_sum]
    simp only [amount, ite_eq_right ‹_›]
    rfl

lemma cast_eq [UIdx] (k l m i x c) :
    castLight k l m i x c =
      turn i (mat k l x * ∑ s ∈ Taylor.through (Fin 3) order,
        Taylor.powMon s (yoke k l i x) * trellis k l i m (c, s) (ray k l i x)) := by
  simp only [cast_pool, Finset.sum_apply, Pi.smul_apply, sheetlet, Complex.real_smul, trellis,
    Finset.mul_sum]

  rw [Finset.sum_comm, turn_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [pane_eq _ _ _ _ _ _ _ _ _ (turn_lens _ _ _ _ _ _)]
  simp only [turn_sum, turn_mul, turn_ofReal, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ac_rfl
end

def postal : Hy (ℤ → Lane → Fin 4 → Fld → Signal) :=
  fun k l i m => post k l i m (Vat.paper k (harp k l i))

variable [WriterOK] [StampOK] [DatesOk]
variable [Low.Program] [PaletteOK] [MarkReady] [Pitch] [AngularOK]
variable [Schedule] [Pass.Paint] [Meter] [Pilot] [DeviceOK] [ScheduleOK]
variable [DialAPI] [CabinetOK] [CodecOK] [BuiltOK] [ShapesOK] [InkOK] [SpecTheory] [ListenAPI]

section
variable [Scale] [Fact Scale.Ok] {k : Hy ℤ} {l : Hy Lane} (J : Job k l) (i : Fin 4)
variable {m : Hy Fld} (hm : ValidN m) {b : Hy ℝ}
include J hm

omit [Cal.Program] in
/-- One Taylor coefficient: spectral prediction vs trellis
(unsigned pure sum in label coordinates). -/
lemma delivered {c : Hy Chan} (hc : Ev (c ∈ channels))
    {u : Hy ℝ} (hu : Cost 0 u) (env : EnvTag i u b) :
    Cost (2*(A:ℝ)+b) (syn (h k) (postal k l i m c) u - trellis k l i m c u) := by
  have f := harp_fan J i
  refine (strike_wave J i (f.tight J) (.of_forall (Vat.plateau _ _)) hu (f.quiet J _)
    (read J hm) hc ((show Std YY (2*(A:ℝ)) by upar).map₂ (env_std env) (·+·))).tri ?_
  have eq := (ev_forall.mpr fun r => ev_imp.mpr fun hr => (of_pool (i := i) J hr).fan.smooth).mono
    (fun g => strike_cast k l i (rd k l m) c u g)
  unfold trellis
  refine (Cost.diff_of_eq eq).tri ((Cost.sum_big_diff (a := 10 * (A:ℝ) + b) (pool_card J i)
    ?_).mono (by upar))
  intro j hj
  have r := of_pool J hj
  exact strike_line J i (ell_cost J r.harm) (read J hm) hc r.smooth (r.tag.cost u)
    (fun a => ⟨r.region a, r.size a env⟩)
variable [AnnualOK] [RibbonsOK] [ColorsOK] {x : Hy (V 4)} (hx : Mic σ0 (gateMark k l) x)
include hx

lemma postmark (env : EnvTag i (ray k l i x) b) (c : SymIx) :
    Cost (2*(A:ℝ)+b)
      (turn i (port (jobGate k l) (cal.write k) i (postal k l i m) x c) -
        castLight k l m i x c) := by
  have y := Cost.of_bound (yoke_typed J i hx).val
  have mic := (Mic.of_eq (center J i)).trans hx
  have u : Cost 0 (ray k l i x) := .of_bound ((soft J i).phase.halo mic.tiny).2.val
  have a : Cost 0 (mat k l x) := .of_bound (J.stamp.cut (by upar) x).val
  have e : Ev (port (jobGate k l) (cal.write k) i (postal k l i m) x c =
      mat k l x * ∑ s ∈ Taylor.through (Fin 3) order,
        Taylor.powMon s (yoke k l i x) * syn (h k) (postal k l i m (c, s)) (ray k l i x)) := by
    filter_upwards [side_eq J i, J.wave_eq, J.stamp.shelf] with _ s w g
    have yoke_eq := s (x-gateMark k l)
    rw [add_sub_cancel, socket] at yoke_eq
    rw [port_apply, Pi.smul_apply, corePort_apply, lip, g, ite_eq_right (by decide), one_mul, w, yoke_eq]
    simp only [Complex.real_smul]
    rfl

  simp only [cast_eq]
  refine turn_diff ((Cost.diff_of_eq e).tri ?_) i
  simp only [← mul_sub]
  refine a.ofReal.mul_left (Cost.sum_diff (throughStd.mono levels) fun s hs => ?_)
  have hc : Ev ((c, s) ∈ channels) :=
    hs.mono fun z => Finset.mem_product.mpr ⟨Finset.mem_univ _, z⟩
  simp only [← mul_sub]
  exact (side_cost y ((Tagged.std_mem throughStd hs).mono levels)).ofReal.mul_left
    (delivered J i hm hc u env)

end

variable [AnnualOK] [RibbonsOK] [ColorsOK]
variable [RunsModel] [RunsCodec] [TerminalPrecision]

theorem makeGlowMid : GlowMid where
  mid := by
    intro _ k l J m hm x hx i b env
    have : Fact Scale.Ok := ⟨J.year.ok⟩
    have h : Cost (2*(A:ℝ)+b)
        (mid (jobGate k l) (cal.write k) m i x -
          port (jobGate k l) (cal.write k) i (postal k l i m) x) :=
      .of_bound (TerminalPrecision.render_ideal J hm i _ (RunsCodec.agrees hm J i) hx env)
    refine (cost_pi (r := 2*(A:ℝ)+b) (fun c => ?_)).mono (by upar)
    simp only [Pi.sub_apply, orient_eq]
    exact (turn_diff (cost_fn h c) i).tri (postmark J i hm hx env c)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Write.Panel.makeGlowMid

end Panel

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write
