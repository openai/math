module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cusp.Build.Ward
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.FloquetAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Reduced.ReducedAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced

/-!
# Hidden directions

Each clear component of low gain has a match among the kinematic
frame modes or density changes. We realize it as a symmetry in
Eulerian variables near the tip. Include the density changes from
renormalizing the frame; thus a neutral frame dilation producing a
pure spatial derivative may need an accompanying change of field scale.

Use the triangular frame Floquet theory, then solve for the remaining
slots with that twist. For edge matching, the triangularity gives
agreement at the relevant gain, except possibly a constant term at
neutral weight: there we invoke the density/spin law, giving agreement
modulo gauge.

This constructs the data for the matched Ward identity and elevation.
Below, even if the assigned field scale variation is nonzero it need
only be so near the tip; this locality will be useful to the caller.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cusp.Build

set_option autoImplicit false
@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix Ultra.UPar

section

open SmoothBranching.Frame Weyl EAlg _root_.Set _root_.Filter WJ Ultra
open Ground (Span)
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed Cusp.Fast Weyl.Fast
sb_fix_matrix

open scoped Weyl.Fast Quick
open Indicial hiding base
open Ultra.Budget (base)

variable {θ : Turf} (hθ : θ.Valid)

open EAlg.Reduced
variable {i v : Input θ} {P c t : ℝ}

/-! ## Scale change does not force -/

structure ScaleChange (i v : Input θ) (c : ℝ) : Prop where
  zero : v.s = 0
  germ (t : ℝ) : v.u.uncurry =ᶠ[𝓝 (i.tip t)] (fun _ => c • Reduced.scale)

lemma j1_zero {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (x) :
    j1 (fun _ => (0 : F)) x = 0 := by
  exact Prod.ext rfl (funext fun i => by simp [j1, grad, pd])

lemma silent_here {x} (h : v.u.uncurry =ᶠ[𝓝 x] (fun _ => c • scale)) (z : v.s = 0)
    (g : Reduced.Good (i.u.uncurry x)) :
    i.dlc v x = 0 := by
  have d := fderiv_lin_shift (z := (i.env x, j2 i.u.uncurry x)) g rfl (j2 (fun _ => c) x)
  have e : grad (fun _ : V 4 => c) = fun _ => 0 := by funext _ i; simp [grad, pd]
  rw [shift_j2 contDiffAt_const, e, j1_zero, smul_zero] at d
  have a : j1 v.s.uncurry x = 0 := by rw [z]; exact j1_zero x
  rw [Input.dlc, j2_congr h, a]; exact d

lemma ScaleChange.silent (h : ScaleChange i v c) (hi : i.Base univ) (t) :
    i.matchAt t (i.dlc v) 0 := by
  have g : ∀ᶠ x in 𝓝 (i.tip t), Reduced.Good (i.u.uncurry x) :=
    (at_tip le_rfl hi.reg i (mem_univ t)).snd.continuousAt.eventually
      (isOpen_good.mem_nhds (hi.good _ trivial))
  have p : Tendsto (tx t) (𝓝 (sp (i.tip t))) (𝓝 (i.tip t)) := by
     unfold Input.tip Slot.pt
     rw [sp_tx]
     exact (continuous_const.tx continuous_id).continuousAt
  exact p.eventually (((eventually_eventually_nhds.mpr (h.germ t)).and g).mono (fun _ a => silent_here a.1 h.zero a.2))

lemma ScaleChange.dmet (h : ScaleChange i v c) (t) :
    i.dmet v =ᶠ[𝓝 (i.tip t)] fun z => (2 * c) • (i.met z) := by
  filter_upwards [h.germ t] with z hz
  rw [Input.dmet, hz, fderiv_decode, Matrix.mulVec_smul, lift_scale, map_smul, map_smul, Input.met, decode]
  simp only [smul_smul]; congr 1; ring

open Bichar
lemma good_scale {a : ℕ} {f g : Met} {s : Slot a} (hg : Frame.Good g t s)
    {c : ℝ} (hc : 0 < c) (h : f =ᶠ[𝓝 (s.pt t)] fun z => c • g z) :
    Frame.Good f t s := by
  refine ⟨hg.ok, ⟨((contDiffAt_const (c := c)).smul hg.reg.cd).congr_of_eventuallyEq h, ?_⟩,
     ((contDiffAt_const (c := c)).smul hg.cd).congr_of_eventuallyEq h⟩
  filter_upwards [h, hg.reg.sliced_near] with _ e hs
  rw [e, sliced_smul_iff hc]; exact hs

lemma lin_conformal [InstantAPI] {a : ℕ} {k g : Met} {s : Slot a} (ha : 2 ≤ a) (hg : Frame.Good g t s)
    (h : k =ᶠ[𝓝 (s.pt t)] fun z => c • g z) (r w) :
    Frame.lin g r t s k 0 w = Frame.lin g r t s 0 0 w := by
  have ev : ∀ᶠ x : ℝ in 𝓝 0, 0 < 1 + x * c :=
    (continuous_const.add (continuous_id.mul continuous_const)).continuousAt.eventually (lt_mem_nhds (by simp))
  have e : (fun x : ℝ => Frame.field (g + x • k) (r + x • 0) t (s + x • 0)) =ᶠ[𝓝 0] (fun _ => Frame.field g r t s) := by
     filter_upwards [ev] with x hpos
     simp only [smul_zero, add_zero]
     have d : g + x • k =ᶠ[𝓝 (s.pt t)] fun z => (1 + x * c) • g z := by
       filter_upwards [h] with z hz
       rw [Pi.add_apply, Pi.smul_apply, hz, add_smul, one_smul, mul_smul]
     exact field_conformal ha hg (good_scale hg hpos d) (d.mono (fun _ h => ⟨_, hpos, h⟩)) r
  have eq : Frame.lin g r t s k 0 0 = 0 := e.deriv_eq.trans (deriv_const ..)
  have cd := (((contDiffAt_const (c := c)).smul hg.cd).congr_of_eventuallyEq h)
  simpa only [eq, zero_add, add_zero] using
     lin_add ha hg (cd.of_le (by norm_cast; omega)) (k' := 0) contDiffAt_const r 0 0 0 w

/-! ## Regular frame variations -/

lemma aligned [AlignAPI] (hp : i.Prepared P) (hθ : θ.Valid) :
    Frame.Aligned P i.met i.r i.frame :=
  ⟨hp.pos, fun z => by
    simp [show sp (z + tx P 0) = sp z by funext; simp [sp], Input.met, Ground.uncurry, hp.periodic.u _],
    hp.bright.valid,
    fun t => congrArg Prod.fst (hp.periodic.q t),
    fun t => (AlignAPI.good_met hθ hp.toBase (mem_univ t)).1, fun t => hp.framed _ (mem_univ t)⟩

structure Float (i : Input θ) (P g : ℝ) (w : ℝ → Slot θ.a) : Prop where
  cd : ContDiff ℝ 1 w
  hdr (t : ℝ) : HasDerivAt w (Frame.lin i.met i.r t (i.frame t) 0 0 (w t)) t
  twist (t : ℝ) : w (t + P) = tone i.r g P • w t

lemma big_a (hθ : θ.Valid) : 2 ≤ θ.a := by upar at hθ.tower

variable {w : ℝ → Slot θ.a} {g : ℝ}

lemma Float.cd2 [AlignAPI] [InstantAPI] (hp : i.Prepared P) (h : Float i P g w) (hθ : θ.Valid) : ContDiff ℝ 2 w := by
  refine (contDiff_succ_iff_deriv (n := 1)).mpr ⟨fun t => (h.hdr t).differentiableAt,
    fun e => (by decide : (1 : ℕ∞ω) ≠ ω) e |>.elim, ?_⟩
  rw [show deriv w = _ from funext fun t => (h.hdr t).deriv]
  refine contDiff_iff_contDiffAt.mpr (fun t => ?_)
  have d := (aligned hp hθ).good t
  have hf : ContDiffAt ℝ (1 : ℕ) i.frame t := (hp.fclass t trivial).of_le (by decide)
  exact (tendsCAt_lin (n := 1) (l := (⊥ : Filter ℝ))
    (gi := fun _ _ => i.met) (g := fun _ => i.met) (ki := fun _ _ => 0) (k := fun _ => 0)
    (big_a hθ) tendsCAt_id contDiffAt_const.tendsCAt hf.tendsCAt
    ((d.cd.of_le (m := ↑(1 + θ.a + 1)) (by norm_cast; omega)).comp (f := Prod.snd) (t, _) contDiffAt_snd).tendsCAt
    d.reg.sliced_near.self_of_nhds d.ok
    contDiffAt_const.tendsCAt contDiffAt_const.tendsCAt h.cd.contDiffAt.tendsCAt).contDiffAt

def variance (f : Ground (Ten ℝ)) (w : ℝ → Slot θ.a) (q : ℝ → WaveSlots θ) : Input θ := (0, 0, f, fun t => (w t, q t))

structure Wash (i : Input θ) (P g c : ℝ) (f : Ground (Ten ℝ)) : Prop where
  reg : f.Class (buffer θ) univ
  twist (t : ℝ) : f (t + P) = tone i.r g P • f t
  germ (t : ℝ) : f.uncurry =ᶠ[𝓝 (i.tip t)] (fun _ => c • scale)

variable {f : Ground (Ten ℝ)} {q : ℝ → WaveSlots θ}

lemma Wash.scale (h : Wash i P g c f) : ScaleChange i (variance f w q) c := ⟨rfl, h.germ⟩

lemma Wash.shift (h : Wash i P g c f) (d : Float i P g w)
    (hq : ∀ t, q (t + P) = tone i.r g P • q t) :
    (variance f w q).shift P = tone i.r g P • (variance f w q : Input θ) :=
  Prod.ext (smul_zero _).symm (Prod.ext (smul_zero _).symm
   (Prod.ext (funext h.twist) (funext (fun t => Prod.ext (d.twist t) (hq t)))))

lemma Wash.dlamp [AlignAPI] [InstantAPI] (hp : i.Prepared P)
    (h : Wash i P g c f) (d : Float i P g w) (hθ : θ.Valid) :
    i.DLamp (variance f w q) univ := by
  refine ⟨⟨Ground.Class.zero, h.reg⟩, fun _ _ => (d.cd2 hp hθ).contDiffAt, fun t _ => ?_⟩
  change HasDerivAt w (Frame.lin _ _ _ _ _ 0 (w t)) t
  rw [lin_conformal (big_a hθ) ((aligned hp hθ).good t) (h.scale.dmet t)]
  exact d.hdr t

lemma margin_le (hp : i.Prepared P) (hg : g ≤ 0) : Real.exp (-i.margin * P) ≤ |tone i.r g P| := by
  rw [abs_of_pos (tone_pos ..), tone, Real.exp_le_exp]
  have hk := hp.bright.valid.κ_pos
  apply mul_le_mul_of_nonneg_right _ hp.pos.le
  exact le_trans (neg_nonpos.mpr (by unfold Input.margin Turf.α; positivity)) (mul_nonneg (neg_nonneg.mpr hg) hk.le)

lemma wash_cast [AlignAPI] [InstantAPI] [Engine] [FlowAPI] [CastAPI] (hθ : θ.Valid)
    (hp : i.Prepared P) (hi : i.Motion univ) (hg : g ≤ 0)
    (h : Wash i P g c f) (d : Float i P g w) :
    ∃ q, i.DMotion (variance f w q) univ ∧
    (variance f w q).shift P = tone i.r g P • (variance f w q : Input θ) := by
  obtain ⟨q, tq, l⟩ := (CastAPI.dcast hθ hp hi.law (margin_le hp hg) (h.dlamp hp d hθ (q := 0))
    (h.shift d (fun _ => (smul_zero _).symm))).exists
  have reg := (h.dlamp hp d hθ (q := q)).reg
  refine ⟨q, ⟨reg, l, ?_⟩, h.shift d tq⟩
  have := cover hθ
  simpa only [interior_univ] using (FlowAPI.dregular (k := 1) hθ hi.toFine
    (hi.reg.of_le (by omega)) (hi.qclass.of_le (by decide)) (reg.of_le (by omega)) l)

/-! ## Slot seeds -/

variable {a : ℕ} {j : Mode θ.a} {b : ℝ} {Z : Token}

lemma weight_opMode (r : Rates) (k : Mode a) :
    (opMode k).gain r.weight = k.weight r := by
  cases k with
  | ang s =>
    have e (s : Multiset (Fin 2)) :
      ∑i, (s.count i : ℝ) * r.α i = (s.map r.α).sum := by
        induction s using Multiset.induction with
        | empty => simp
        | cons i s ih =>
          simp [← ih, Multiset.count_cons, add_mul, Finset.sum_add_distrib, add_comm]
    rw [opMode, Mono.gain_add, Mono.gain_D, Mode.weight, Mono.gain]
    simp [Fin.sum_univ_succ, e, sub_eq_add_neg]
  | _ => simp [opMode, Mode.weight, sub_eq_add_neg]

def peg (j : Mode a) (b : ℝ) : Slot a := Pi.single j b

lemma op_peg (X : Type) [DecidableEq X] (j : Mode a) (b : ℝ) :
    opSlot X (peg j b) = (b * opWeight j) • WOp.letter X (opMode j) := by
  simp [opSlot, peg, Pi.single_apply, ite_mul]

lemma drift_mode {m : Mono} (h : m.Drift a) : ∃ j : Mode a, opMode j = m ∧ j ≠ .spin := by
  cases h with
  | slide i => exact ⟨.move i, rfl, by simp⟩
  | dil => exact ⟨.scale, rfl, by simp⟩
  | tri i j _ => exact ⟨.mat j i, rfl, by simp⟩
  | bend u hu hs =>
     let s : Multiset (Fin 2) := Multiset.replicate (u 1) 0 + Multiset.replicate (u 2) 1
     have e : (Fin.cons 0 s.count : Multi) = u := by
      funext i; refine Fin.cases hu.symm (fun j => ?_) i; rw [Fin.cons_succ]
      fin_cases j <;> simp [s, Multiset.count_replicate]
     have ha : s ∈ Taylor.through _ a := by simpa [Multi.size, s, Fin.sum_univ_three, hu] using hs
     exact ⟨.ang ⟨s, ha⟩, by rw [opMode, e], by simp⟩

variable {m : Mono} {d : Fin 4}

def click (m : Mono) (d : Fin 4) : Token := WOp.single m (Hue.color d)

lemma chime (hr : i.r.Valid θ.a) (ha : 1 ≤ θ.a) (h : Hue.Clear θ.a m d) :
    Chime i (click m d) (m.gain i.r.weight) := by
  have em : m = 0 ∨ m.Drift θ.a := by rcases h with h | h; exact h.2; left; exact h.2
  have g : m.gain i.r.weight ∈ Icc (-1) 0 := by rcases em with rfl | e; simp; exact e.gain hr
  have dep : m.depth ≤ θ.a + 1 := by rcases em with rfl | e; simp; exact e.depth_le ha
  refine ⟨?_, g.1, g.2, WOp.on_single (by exact le_rfl), WOp.depth_le.mpr (WOp.on_single dep)⟩
  intro t
  refine WOp.ext (fun k => ?_)
  rw [Rates.coeff_move, WOp.coeff_smul, click, WOp.coeff_single]
  split
  · rename_i eq; subst k
    rw [hr.moveFactor_eq, tone, show - (t * i.r.κ) * m.gain i.r.weight = -m.gain i.r.weight * i.r.κ * t by ring]
    rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · rw [Hue.color_zero, Matrix.mul_one, Rates.rot_mul_neg]
    · rw [Hue.color_one, Rates.rot_mul_J, Matrix.mul_assoc, Rates.rot_mul_neg, Matrix.mul_one]
  · simp

def debt (c : ℝ) (y : Slot a) := View.change c y.norms
def rebate (y : Slot a) := -((y.norms.b 0 + y.norms.b 1) / 2)

structure Seed (i : Input θ) (Z : Token) (g c : ℝ) (j : Mode θ.a) (b : ℝ) : Prop where
  weight : j.weight i.r = g
  free : g ≠ 0 → c = 0
  bill : Z = opSlot (Fin 2) (peg j b) + WOp.C (debt c (peg j b))

lemma peg_eq_zero {j k : Mode a} (b) (h : k ≠ j) : peg j b k = 0 := Pi.single_eq_of_ne h _

lemma peg_norms {j : Mode a} (b) (h : ¬j.neutral) : (peg j b).norms = 0 :=
  let e (k : Mode a) (hk : k.neutral) := peg_eq_zero b (show k ≠ j by rintro rfl; contradiction)
  Prod.ext (e .scale trivial) (Prod.ext (funext (fun i => e (.mat i i) rfl)) (e .spin trivial))

lemma clear_seed (hr : i.r.Valid θ.a) (h : Hue.Clear θ.a m d) :
    ∃ c j b, Seed i (click m d) (m.gain i.r.weight) c j b := by
  rcases h with ⟨rfl, rfl | h⟩ | ⟨rfl, rfl⟩
  · refine ⟨1, .spin, 0, by simp [Mode.weight], by simp, ?_⟩
    rw [op_peg, zero_mul, zero_smul, zero_add, click, Hue.color_zero]
    have d : debt 1 (peg (.spin : Mode θ.a) 0) = 1 := by
      simp [debt, View.change, Slot.norms, Rates.ω, Rates.b, Slot.spin, Slot.A, peg]
    rw [d]; rfl
  · obtain ⟨j, rfl, n⟩ := drift_mode h
    let y := peg j (opWeight j)⁻¹
    refine ⟨rebate y, j, (opWeight j)⁻¹, (weight_opMode ..).symm, ?_, ?_⟩
    · intro g
      have e : y.norms = 0 := peg_norms _ (by rwa [← hr.weight_zero_iff, ← weight_opMode])
      simp [rebate, e, Rates.b]
    · have w : y.norms.ω = 0 := peg_eq_zero _ (Ne.symm n)
      have z : debt (rebate y) y = 0 := by simp [debt, View.change, rebate, w]
      have p : opWeight j ≠ 0 := by cases j <;> simp [opWeight, (Taylor.fact_pos _).ne'] ; contradiction
      rw [z, map_zero, add_zero, op_peg, inv_mul_cancel₀ p, one_smul]; rfl
  · refine ⟨0, .spin, -1 / 2, by simp [Mode.weight], fun _ => rfl, ?_⟩
    rw [op_peg, opWeight, mul_zero, zero_smul, zero_add, click, Hue.color_one]
    have d : debt 0 (peg (.spin : Mode θ.a) (-1 / 2)) = Rotate.J := by
      norm_num [debt, View.change, Slot.norms, Rates.ω, Rates.b, Slot.spin, Slot.A, peg, Pi.single_apply]
    rw [d]; rfl

/-! ## Frame Floquet realization -/

variable {F : Floquet θ.a}
 (hF : F.Valid P i.met i.r i.frame)

/-- Frame variation carrying the seed in Floquet coordinates. -/
def peal (i : Input θ) (F : Floquet θ.a) (g : ℝ) (y : Slot θ.a) (t : ℝ) := tone i.r g t • F.put t y

lemma tone_deriv (r g t) :
    HasDerivAt (tone r g) (-g * r.κ * tone r g t) t := by
  rw [mul_comm]
  simpa only [mul_one] using! ((hasDerivAt_id' t).const_mul (-g * r.κ)).exp

include hF

lemma get_peal (g y t) :
    F.get t (peal i F g y t) = tone i.r g t • y := by rw [peal, map_smul, hF.get_put]

lemma Seed.float (h : Seed i Z g c j b) :
    Float i P g (peal i F g (peg j b)) := by
  refine ⟨((contDiff_const.mul contDiff_id).exp).smul (hF.cd_put.clm_apply contDiff_const), ?_, ?_⟩
  · intro t
    rw [← add_zero (Frame.lin _ _ _ _ _ _ _), hF.diag]
    have k0 : knob θ.a 0 = 0 := by
      rw [show (0 : Rates) = (0 : Slot θ.a).norms from rfl, knob_norms_of_neutral 0 (by simp)]
    intro k
    simp only [k0, map_zero, Pi.zero_apply, sub_zero, add_zero, get_peal hF, Pi.smul_apply, smul_eq_mul]
    by_cases eq : k = j
    · subst k; rw [Mode.rate, h.weight, ← mul_assoc]
      exact (tone_deriv ..).mul_const _
    · simp only [peg_eq_zero _ eq, mul_zero]; exact hasDerivAt_const ..
  · intro t
    rw [peal, peal, tone_add, hF.periodic_put, mul_comm, mul_smul]

lemma Seed.dial (hr : i.r.Valid θ.a) (h : Seed i Z g c j b) (hg : g = 0) (t) :
    peal i F g (peg j b) t = (i.frame t).dial (peg j b).norms := by
  have n := hr.weight_zero_iff.mp (h.weight.trans hg)
  rw [← hF.put_knob, knob_norms_of_neutral, peal, hg]; simp [tone]
  exact fun k nk => peg_eq_zero _ (by rintro rfl; contradiction)

omit hF in
lemma peg_smul (j : Mode a) (b : ℝ) : peg j b = b • Pi.single j 1 := by
  funext k; by_cases e : k = j <;> simp [peg, e]

variable (hp : i.Prepared P)
include hθ hp

lemma pre_peal (g j b t k) (l : j.level ≤ k.level) :
    (i.frame t).pre (peal i F g (peg j b) t) k = (tone i.r g t • peg j b) k := by
  have lin := (hp.ok t trivial).lin_pre (q_sizes hθ).1
  rw [peal, peg_smul, map_smul, lin.map_smul, lin.map_smul]
  simp only [Pi.smul_apply, hF.triangular t j k l, Pi.single_apply]
  simp only [eq_comm]

omit hθ hp hF

/-! ## Edge cancellation -/

def Above (r : Rates) (g : ℝ) (m : Mono) : Prop := g < m.gain r.weight

lemma op_above {r : Rates} {y : Slot a}
    (h : ∀ k, y k ≠ 0 → g < k.weight r) :
    (opSlot SymIx y).On (Above r g) := by
  apply WOp.on_sum
  intro k _
  by_cases e : y k = 0
  · rw [e, zero_mul, zero_smul]; exact WOp.on_zero
  · exact (WOp.on_letter (by rw [Above, weight_opMode]; exact h k e)).smul _

lemma Seed.peg_height (h : Seed i Z g c j b) :
    (opSlot SymIx (peg j b)).On (Height i.r g) := by
  rw [op_peg]; exact (WOp.on_letter (by rw [Height, weight_opMode, h.weight])).smul _

variable (hframe : v.frame = peal i F g (peg j b))

include hθ hp hF hframe in
lemma Seed.above (h : Seed i Z g c j b) (t) :
    (opSlot SymIx (i.pre v t) - tone i.r g t • opSlot SymIx (peg j b)).On (Above i.r g) := by
  change (opSlotL SymIx (i.pre v t) - tone i.r g t • opSlotL SymIx (peg j b)).On _
  rw [← map_smul, ← map_sub]
  refine op_above (fun k ne => ?_); rw [← h.weight]
  apply hp.bright.valid.weight_lt
  by_contra! e
  exact ne (by rw [Pi.sub_apply, Input.pre, hframe, pre_peal hθ hF hp _ _ _ _ _ e, sub_self])

lemma comm_peg (M : Mat 10 2) (j : Mode a) (b) :
    opSlot SymIx (peg j b) * WOp.C M = WOp.C M * opSlot (Fin 2) (peg j b) := by
  rw [op_peg, op_peg, WOp.smul_mul, WOp.mul_smul, WOp.letter_mul_C, WOp.C_mul_letter]

/-- Leading constant remainder. -/
def echo (i v : Input θ) (g c : ℝ) (y : Slot θ.a) (t : ℝ) :=
  i.dJ v t + tone i.r g t • (i.J t * debt c y)

lemma unfold_edge (h : Seed i Z g c j b) (z : Chime i Z g) (v : Input θ) (t) :
    let H := tone i.r g t • opSlot SymIx (peg j b)
    let E := i.center t - WOp.C (i.J t)
    duet i v Z t - WOp.C (echo i v g c (peg j b) t) =
     (v.wave t).amend - (opSlot SymIx (i.pre v t) - H) * i.center t -
       H * E + E * i.r.move t Z := by
  dsimp only
  have e : WOp.C (i.J t) * i.r.move t Z = (tone i.r g t • opSlot SymIx (peg j b)) * WOp.C (i.J t) +
     WOp.C (tone i.r g t • (i.J t * debt c (peg j b))) := by
    rw [z.move, h.bill, WOp.mul_smul, WOp.mul_add, ← comm_peg, map_smul, WOp.C_mul, WOp.smul_mul, smul_add]
  rw [WOp.sub_mul (_ : Word), e, WOp.mul_sub, WOp.sub_mul, duet, Pi.add_apply, escort, Input.dcenter_eq,
    echo, map_add]; abel

lemma amend_above (hr : i.r.Valid θ.a) (q : WaveSlots θ) :
    q.amend.On (Above i.r 0) :=
  q.gain_amend.mono (fun _ u => lt_of_lt_of_le (by unfold Turf.α; positivity) (u _ hr).1)

include hθ hp hF hframe in
lemma off_edge (h : Seed i Z g c j b) (z : Chime i Z g) (t) :
    (duet i v Z t - WOp.C (echo i v g c (peg j b) t)).On (Above i.r g) := by
  have e : (i.center t - WOp.C (i.J t)).On (Above i.r 0) := by
    change (_ + (i.wave t).amend - _).On _
    rw [Input.J, add_sub_cancel_left]
    exact amend_above hp.bright.valid _
  rw [unfold_edge h z]
  refine WOp.On.add (.sub (.sub ?_ ?_) ?_) ?_
  · exact (amend_above hp.bright.valid _).mono (fun _ u => lt_of_le_of_lt z.upper u)
  · exact (h.above hθ hF hp hframe t).mul (height_center hp.bright.valid t)
       (fun _ _ _ p q e => by rw [Above, e.gain_eq]; exact lt_add_of_lt_of_nonneg p q)
  · exact (h.peg_height.smul _).mul e (fun _ _ _ p q e => by
      rw [Above, e.gain_eq]; exact lt_add_of_le_of_pos p q)
  · exact e.mul (z.height t) (fun _ _ _ p q e => by rw [Above, e.gain_eq, add_comm]; exact lt_add_of_le_of_pos q p)

/-! ## Neutral matching -/

lemma gray_of (t) (facts : (i.view t).LiftFacts) {a : Mat 10 2}
    (l : i.lor t * a = 0) (p : i.π t * a = 0) :
    Gray i t a := by
  refine ⟨i.back t * a, ?_⟩
  refine Matrix.ext_of_mulVec_single (fun j => ?_)
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact (facts.gauge_of _ (by rw [Matrix.mulVec_mulVec]; change (i.lor t * a) *ᵥ _ = 0; rw [l, Matrix.zero_mulVec])
    (by rw [Matrix.mulVec_mulVec]; change (i.π t * a) *ᵥ _ = 0; rw [p, Matrix.zero_mulVec])).symm

variable [TransportAPI]
include hθ hp

lemma gray_echo (h : ScaleChange i v c) (y : Slot θ.a)
    (hd : v.frame t = (i.frame t).dial y.norms) :
    Gray i t (echo i v 0 c y t) := by
  have hf := (hp.view (mem_univ t))
  have d : (i.view t).DialFacts (i.dview v t) c y.norms := by
    apply TransportAPI.dial hθ hf
    · have e : (v.frame t).pt 0 = 0 := by rw [hd, Slot.pt, Slot.dial_X]; simp
      change v.u.uncurry _ + fderiv ℝ _ _ ((v.frame t).pt 0) = _
      rw [e, map_zero, add_zero]; exact (h.germ t).self_of_nhds
    · intro x
      change ((i.frame t).pre (v.frame t)).X _ = _
      rw [hd, (hp.ok t trivial).pre_dial (q_sizes hθ).1, knob_X]
    · change (v.frame t).spin = _; rw [hd, Slot.dial_spin]
  have facts := TransportAPI.facts hθ hf
  rw [echo, debt, show tone i.r 0 t = 1 by simp [tone], one_smul]
  apply gray_of _ facts
  · rw [Matrix.mul_add, ← Matrix.mul_assoc, Input.dJ, Input.J, Input.lor, d.J_lor,
      facts.lor_J, Matrix.zero_mul, add_zero]
  · rw [Matrix.mul_add, ← Matrix.mul_assoc, Input.dJ, Input.J, Input.π, d.π_J,
      facts.π_J, Matrix.one_mul, neg_add_cancel]

include hF hframe in
lemma matched (h : Seed i Z g c j b) (z : Chime i Z g) (s : ScaleChange i v c) :
    Edge i (duet i v Z) g := by
  have e := off_edge hθ hF hp hframe h z
  have ce (A : Mat 10 2) : WOp.C A = WOp.single 0 A := rfl
  constructor
  · intro t
    have d : Height i.r g 0 := by simpa [Height] using z.upper
    simpa only [ce, sub_add_cancel] using
      ((e t).mono (Q := Height i.r g) (fun _ hm => le_of_lt hm)).add
        (WOp.on_single (A := echo i v g c (peg j b) t) d)
  · intro t m hm
    have eq : (duet i v Z t - WOp.C (echo i v g c (peg j b) t)).coeff m = 0 := by
      by_contra ne; exact (not_lt_of_ge hm.le) (e t m ne)
    rw [WOp.coeff_sub, sub_eq_zero] at eq
    rw [eq, ce, WOp.coeff_single]
    split
    · next eq =>
        subst m; rw [Mono.gain_zero] at hm; subst g
        apply gray_echo hθ hp s
        rw [hframe, h.dial hF hp.bright.valid rfl]
    · exact gray_zero _ _

lemma carillon [Engine] [FlowAPI] [CastAPI] [AlignAPI] [InstantAPI] [FloquetAPI]
    (hi : i.Motion univ) (h : Hue.Clear θ.a m d) :
    let Z := click m d
    let g := m.gain i.r.weight
    ∃ c, (c ≠ 0 → tone i.r g P = 1) ∧
       ∀ f, Wash i P g c f → ∃ q, Bell i (0, 0, f, q) P Z g := by
  intro Z g
  have hr := hp.bright.valid
  have z := chime hr (q_sizes hθ).1 h
  obtain ⟨c, j, b, s⟩ := clear_seed hr h
  refine ⟨c, fun hc => ?_, fun f w => ?_⟩
  · have : g = 0 := Classical.byContradiction fun ne => hc (s.free ne)
    simp [this, tone]
  · have hF := floquet_valid (aligned hp hθ)
    obtain ⟨q, dm, shift⟩ := wash_cast hθ hp hi z.upper w (s.float hF)
    refine ⟨_, z, dm, rfl, shift, w.scale.silent hi.toBase, matched hθ hF hp rfl s z w.scale⟩

end

/-!
# Smoothness of the compensated play

We use a fixed-time spatial kernel, applying a word bounded below
in gain. Its joint smoothness near zero follows from a geometric
series; in the word variable one need only consider a bounded box and
use linearity. Since its parameters in playback are spatially smooth
with spatially smooth time derivatives, we get the conclusion for
both slices. Meanwhile, away from the tip we may even take the time
derivative including all cutoff errors, using off-tip smoothness.
-/

section
open SmoothBranching.Frame Weyl EAlg _root_.Set _root_.Filter WJ Ultra
open Ground (Span)
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed Cusp.Fast Weyl.Fast
sb_fix_matrix

open scoped Weyl.Fast Quick
open Indicial hiding base
open Ultra.Budget (base)

variable {θ : Turf} (hθ : θ.Valid)

def chord (θ : Turf) := θ.S + 10 ^ 6 * θ.B

def band (θ : Turf) (r : Rates) := High θ r (N θ)
def height (θ : Turf) := Cusp.reserve θ (N θ)
def spanLen (θ : Turf) := width θ + θ.a + 2

lemma tuning (hθ : θ.Valid) :
    spanLen θ ≤ θ.L ∧ θ.a + 1 ≤ θ.B ∧ chord θ + 4 ≤ θ.S ^ 2 := by
  unfold spanLen width N chord
  constructor; · upar at hθ.tower
  constructor <;> upar at hθ.tower

variable {r : Rates} {P R : ℝ} {w : Word} {p : Page}

def string (θ : Turf) (r : Rates) (p : Page) (t : ℝ) (w : Word) (x : V 3) : Ten ℝ :=
  r.vol t • (r.moveIn t w).act (Dv θ.L p) (r.dil t * x)

lemma high_move (hr : r.Valid θ.a) (hw : w.On (band θ r)) {t} (ht : 0 ≤ t) :
    ‖r.moveIn t w‖ ≤ 2 * (Real.exp (-(t * r.κ) * height θ) * ‖w‖) := by
  refine r.norm_moveIn_le _ _ (fun m => ?_)
  by_cases e : w.coeff m = 0
  · rw [e, norm_zero, mul_zero]; positivity
  rw [hr.moveFactor_eq]
  exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hw m e)
     (neg_nonpos.mpr (mul_nonneg ht hr.κ_pos.le)))) (w.norm_coeff_le _) (norm_nonneg _) (by positivity)

lemma dil_hi (hr : r.Valid θ.a) {t} (ht : 0 ≤ t) : ‖r.dil t‖ ≤ Real.exp (t * r.κ) := by
  refine (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr (fun j => ?_)
  rw [Real.norm_of_nonneg (r.dil_pos ..).le, Rates.dil, Real.exp_le_exp, ← hr.κ_mul_weight]
  gcongr; exact mul_le_of_le_one_right hr.κ_pos.le (hr.weight_le_one _)

lemma string_zero (hr : Bright θ r) (hp : Page.In R p) (hd : w.depth ≤ θ.L)
    {t} (ht : t ≤ 0) {x} (hx : ‖x‖ < R⁻¹) :
    string θ r p t w =ᶠ[𝓝 x] 0 := by
  have d : ‖r.dil t‖ ≤ 1 := (hr.slow ht).trans (Real.exp_le_one_iff.mpr
   (mul_nonpos_of_nonneg_of_nonpos (by unfold Turf.α; positivity)
    (mul_nonpos_of_nonpos_of_nonneg ht hr.valid.κ_pos.le)))
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx)] with y hy
  refine (congrArg (fun z => r.vol t • z) (image_eq_zero_of_notMem_tsupport ?_)).trans (smul_zero ..)
  intro h
  have e := hp.tsupp (WOp.tsupport_act_Dv_subset (by rwa [Rates.depth_moveIn]) _ h)
  exact not_le_of_gt hy (((e.1.trans (norm_sp_le _)).trans (norm_mul_le ..)).trans
    (mul_le_of_le_one_left (norm_nonneg _) d))

def leftL (a : V 3) : V 3 →L[ℝ] V 3 := ContinuousLinearMap.mul ℝ _ a

lemma stretch {k j : ℕ} (h : j ≤ k) (q : Profile SymIx) (a x : V 3) :
    ‖iteratedFDeriv ℝ j (fun y => q (a * y)) x‖ ≤ size k q * ‖a‖ ^ j := by
  change ‖iteratedFDeriv ℝ j (q ∘ leftL a) x‖ ≤ _
  rw [ContinuousLinearMap.iteratedFDeriv_comp_right _ (q.smooth _) _ le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le ..).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  gcongr
  · simpa using le_size (Nat.zero_le k) h q (leftL a x)
  · exact (leftL a).opNorm_le_bound (norm_nonneg _) (norm_mul_le a)

lemma cd_string (t : ℝ) {k : ℕ∞ω} (hk : k ≤ ∞) : ContDiff ℝ k (string θ r p t w) :=
  (contDiff_const (c := r.vol t)).smul
    (((SchwartzMap.smooth ((r.moveIn t w).act (Dv θ.L p)) _).of_le hk).comp ((leftL (r.dil t)).contDiff))

include hθ

lemma exp_tail (hr : Bright θ r) {j : ℕ} (h : j ≤ chord θ + 1) {t : ℝ} (ht : 0 ≤ t) :
    r.vol t * Real.exp (-(t * r.κ) * height θ) * Real.exp (t * r.κ) ^ j ≤ Real.exp (-(θ.S : ℝ)⁻¹ * t) := by
  have hs : 0 < (θ.S : ℝ) := by upar at hθ.tower
  have hj : (j : ℝ) ≤ r.m + height θ - 1 := by
    refine (Nat.cast_le.mpr h).trans ?_
    unfold height Cusp.reserve chord N
    upar at hθ.tower [hr.m_bounds.1]
  have hk : (θ.S : ℝ)⁻¹ ≤ r.κ := (inv_le_iff_one_le_mul₀ hs).mpr (by rw [mul_comm]; exact hr.κ_lower)
  rw [vol_eq, ← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  have := mul_nonneg ht hr.valid.κ_pos.le
  linarith only [mul_le_mul_of_nonneg_right hj this, mul_le_mul_of_nonneg_right hk ht]

lemma tail (hr : Bright θ r) (hp : Page.In R p) (hw : w.On (band θ r)) (hd : w.depth ≤ θ.L) :
    ∃ C, ∀ j ≤ chord θ + 1, ∀ t x, ‖x‖ < R⁻¹ →
     ‖iteratedFDeriv ℝ j (string θ r p t w) x‖ ≤ C * Real.exp (-(θ.S : ℝ)⁻¹ * |t|) := by
  let k := chord θ + 1
  let f := Dv θ.L p
  obtain ⟨C, hC, s⟩ := WOp.size_act SymIx (Fin 2) k θ.L
  let D := size (k + 2 * θ.L) f
  have hD : 0 ≤ D := size_nonneg ..
  have cost : 0 ≤ 2 * C * ‖w‖ * D := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC) (norm_nonneg _)) hD
  refine ⟨2 * C * ‖w‖ * D, fun j hj t x hx => ?_⟩
  rcases le_total t 0 with ht | ht
  · rw [((string_zero hr hp hd ht hx).iteratedFDeriv ℝ j).self_of_nhds, iteratedFDeriv_zero, Pi.zero_apply,
      norm_zero]
    exact mul_nonneg cost (by positivity)
  let q := (r.moveIn t w).act f
  let u := r.dil t
  have hh : ContDiffAt ℝ j (fun y => q (u * y)) x :=
    ((q.smooth _).comp (leftL _).contDiff).contDiffAt
  change ‖iteratedFDeriv ℝ j (r.vol t • (fun y => q (u * y))) x‖ ≤ _
  have hv := vol_pos r t
  rw [iteratedFDeriv_const_smul_apply hh, norm_smul, Real.norm_of_nonneg hv.le, abs_of_nonneg ht]
  have dp : (r.moveIn t w).depth ≤ θ.L := by rwa [Rates.depth_moveIn]
  have h := s _ f dp ((mom_Dv ..).mono dp)
  calc
    _ ≤ r.vol t * (size k q * ‖u‖ ^ j) := mul_le_mul_of_nonneg_left (stretch hj ..) hv.le
    _ ≤ r.vol t * (C * (2 * (Real.exp (-(t * r.κ) * height θ) * ‖w‖)) * D * Real.exp (t * r.κ) ^ j) := by
      have s := h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (high_move hr.valid hw ht) hC) hD)
      have d := dil_hi hr.valid ht
      exact mul_le_mul_of_nonneg_left (mul_le_mul s (pow_le_pow_left₀ (norm_nonneg _) d _)
        (pow_nonneg (norm_nonneg _) _) (le_trans (size_nonneg ..) s)) hv.le
    _ = (2 * C * ‖w‖ * D) * (r.vol t * Real.exp (-(t * r.κ) * height θ) * Real.exp (t * r.κ) ^ j) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_tail hθ hr hj ht) cost

def kernel (θ : Turf) (r : Rates) (P : ℝ) (p : Page) (x : V 3) (w : Word) :=
  Total (fun j : ℤ => string θ r p (j * P) w x)

omit hθ in
lemma lin_kernel (θ r P p x) : IsLinearMap ℝ (kernel θ r P p x) where
  map_add a b := by
    rw [kernel, kernel, kernel, ← map_add]
    congr 1
    funext _; simp [string, WOp.act_add, smul_add]
  map_smul c a := by
    rw [kernel, kernel, ← map_smul]
    congr 1
    funext _; simp [string, WOp.act_smul, smul_comm c]

lemma kernel_one (hr : Bright θ r) (hP : 0 < P) (hp : Page.In R p) (hR : 0 < R)
    (hw : w.On (band θ r)) (hd : w.depth ≤ θ.L) :
    ContDiffAt ℝ (chord θ + 1 : ℕ) (fun x => kernel θ r P p x w) 0 := by
  obtain ⟨C, t⟩ := tail hθ hr hp hw hd
  refine (tracks Metric.isOpen_ball (convex_ball (0 : V 3) R⁻¹).isPreconnected
    (fun j => (cd_string (j * P) (le_smooth _)).contDiffOn)
    ((summable_deck hθ hP 0).mul_left C)
    ?_ (fun _ _ => rfl) 0 (Metric.mem_ball_self (by positivity))).cd
  intro k hk j x hx
  simpa only [deck, sub_zero] using t k hk (j * P) x (by simpa using hx)

abbrev CaseWord (θ : Turf) := WOp.box SymIx (Fin 2) θ.L

def core (θ : Turf) (r : Rates) (P : ℝ) (p : Page) (x : V 3) (w : CaseWord θ) :=
  kernel θ r P p x (WOp.cut (band θ r) w.val)

omit hθ in
lemma jointly {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {k : ℕ∞ω}
    (f : E → F → G) (h : ∀ x, IsLinearMap ℝ (f x))
    (c : ∀ w, ContDiffAt ℝ k (fun x => f x w) 0) (w) :
    ContDiffAt ℝ k (Function.uncurry f) (0, w) := by
  let b := Module.finBasis ℝ F
  let l i := (b.coord i).toContinuousLinearMap
  have e : Function.uncurry f = fun z => ∑i, l i z.2 • f z.1 (b i) := by
    funext ⟨x, w⟩
    have t := congrArg ((h x).mk' _) (b.sum_repr w)
    rw [map_sum] at t; simp only [map_smul] at t; exact t.symm
  rw [e]
  exact ContDiffAt.sum (fun i _ => ((l i).contDiff.comp_contDiffAt _ contDiffAt_snd).smul
    ((c (b i)).comp (f := Prod.fst) (0, w) contDiffAt_fst))

lemma kernel_cd (hr : Bright θ r) (hP : 0 < P) (hp : Page.In R p) (hR : 0 < R) (w) :
    ContDiffAt ℝ (chord θ + 1 : ℕ) (Function.uncurry (core θ r P p)) (0, w) :=
  jointly _ (fun x => (((lin_kernel θ r P p x).mk' _).comp
   ((WOp.cut (band θ r)).comp (CaseWord θ).subtype)).isLinear)
   (fun w => kernel_one hθ hr hP hp hR (WOp.on_cut _ w.val)
     ((WOp.depth_cut ..).trans (WOp.mem_box.mp w.property))) w

omit hθ

lemma core_eq (hw : w.On (band θ r)) (hd : w.depth ≤ θ.L) (x P p) :
    core θ r P p x (WOp.boxProj θ.L w) = kernel θ r P p x w := by
  rw [core, WOp.boxProj_eq hd, hw.cut_eq]

/-! ## Companion playback -/

variable {i v : Input θ} {Z : Token} {g cut : ℝ}

def rotatePage (i : Input θ) (Z : Token) (p : Page) (o : ℝ) := (i.r.move o Z).turn θ.L p
def retape (i : Input θ) (Z : Token) (P : ℝ) (p : Page) (j : ℤ) := rotatePage i Z p (j * P)

include hθ

lemma retape_fed (hr : Bright θ i.r) (z : Chime i Z g)
    (hR : 0 < R) (hp : Page.In R p) (hm : Mom θ.B p) :
    Fed θ P (retape i Z P p) := by
  have hh : Z.depth ≤ θ.B := z.shallow.trans (tuning hθ).2.1
  have thick : Thick (Page.ann R) := Thick.angular {x | R⁻¹ ≤ ‖x‖ ∧ ‖x‖ ≤ R}
  let s := size (θ.S ^ 4) (Z.turn θ.L p)
  have hs : 0 ≤ s := size_nonneg ..
  refine ⟨R, hR, s, fun j => ⟨WOp.support_turn _ _ (Page.isClosed_ann _) thick
     (hm.mono ((i.r.depth_move ..).le.trans hh)) hp, ?_⟩⟩
  have tiny : i.r.κ ≤ 0.001 := by
    rw [← inv_inv i.r.κ]
    apply (inv_le_comm₀ (inv_pos.mpr hr.valid.κ_pos) (by norm_num)).mpr
    exact le_trans (by upar at hθ.tower) hr.κ_bounds_inv.1.le
  rw [retape, rotatePage, z.move, WOp.turn_smul, LinearMap.smul_apply,
    map_smul_eq_mul, Real.norm_of_nonneg (tone_pos ..).le]
  rw [mul_comm s]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hs
  calc
    _ ≤ -g * i.r.κ * (|↑j * P|) := mul_le_mul_of_nonneg_left (le_abs_self _)
        (mul_nonneg (neg_nonneg.mpr z.upper) hr.valid.κ_pos.le)
    _ ≤ _ := mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_left hr.valid.κ_pos.le (by linarith [z.lower])).trans tiny) (abs_nonneg _)

lemma duet_depth (z : Chime i Z g) (t) : (duet i v Z t).depth ≤ θ.L := by
  refine le_trans (WOp.depth_add_le (View.depth_dcenter ..) ?_) (tuning hθ).1
  exact (WOp.depth_mul_le ..).trans ((Nat.add_le_add (View.depth_center _)
    ((i.r.depth_move ..).le.trans z.shallow)).trans (by omega))

lemma escort_act (z : Chime i Z g) (hm : Mom θ.B p) (t o) :
    (i.cam o i.center t).act (Dv θ.L (rotatePage i Z p o)) =
    (i.cam o (escort i Z i.center) t).act (Dv θ.L p) := by
  let W := i.cam o i.center t
  have d : (i.r.move o Z).depth ≤ θ.a + 1 := (i.r.depth_move ..).le.trans z.shallow
  rw [cam_escort, rotatePage, WOp.Dv_turn _ _ (hm.mono (d.trans (tuning hθ).2.1)),
    WOp.act_mul ((mom_Dv ..).mono _)]
  have c : W.depth ≤ width θ := (i.r.depth_moveIn ..).le.trans (View.depth_center _)
  exact (Nat.add_le_add c d).trans ((show _ ≤ spanLen θ by unfold spanLen; omega).trans (tuning hθ).1)

omit hθ

lemma duet_act (t o p) :
    (i.cam o (duet i v Z) t).act p =
    (i.cam o (i.dcenter v) t).act p + (i.cam o (escort i Z i.center) t).act p := by
  rw [Input.cam, duet, Pi.add_apply, map_add, WOp.act_add]; rfl

lemma cam_home (i : Input θ) (o A t) :
    i.cam o A t = i.r.moveIn o (i.cam 0 A t) := by
  rw [Input.cam, Input.cam, ← Rates.moveIn_add]; simp [sub_eq_add_neg]

lemma chord_page (z : Chime i Z g) (hm : Mom θ.B p) {t x}
    (hc : 0 < cut) (hx : ‖(i.frame t).inv x‖ < cut / 2) (o) (hθ : θ.Valid) :
    i.packet cut o (i.cam o (i.dcenter v)) (Dv θ.L p) (tx t x) +
     i.edge v cut o p (tx t x) +
      i.packet cut o (i.cam o i.center) (Dv θ.L (rotatePage i Z p o)) (tx t x) =
    i.r.vol (-t) • string θ i.r p o (i.cam 0 (duet i v Z) t) (i.r.dil (-t) * (i.frame t).inv x) := by
  have m : mask cut =ᶠ[𝓝 ((i.frame t).inv x)] (fun _ => 1) :=
   (continuous_norm.continuousAt.eventually (ge_mem_nhds hx)).mono (fun _ h => mask_one hc h)
  have d (s : Slot θ.a) : dmask cut s ((i.view t).frame.inv x) = 0 := by
    change dmask _ _ ((i.frame t).inv x) = 0
    rw [dmask, m.fderiv_eq]; simp
  have e : i.edge v cut o p (tx t x) = 0 := by
    rw [Input.edge, View.spot, hit, tx_zero, sp_tx, d, zero_mul, zero_smul]
  simp only [e, add_zero, Input.packet, hit, tx_zero, unchart, sp_tx, m.self_of_nhds, one_mul]
  rw [escort_act hθ z hm, string, ← cam_home, duet_act, _root_.add_apply,
       ← mul_assoc, ← Rates.dil_add, ← sub_eq_add_neg, smul_smul, ← smul_add]
  have ev : i.r.vol (-t) * i.r.vol o = i.r.vol (o - t) := by
    rw [vol_eq, vol_eq, vol_eq, ← Real.exp_add]; ring_nf
  rw [ev]

def Twin (k : ℕ) (u : Ground (Ten ℝ)) (t : ℝ) (x : V 3) : Prop :=
  ContDiffAt ℝ k (u t) x ∧ ContDiffAt ℝ k (u.dt t) x

lemma twin_of {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {u : Ground (Ten ℝ)} {t x}
    (f : E × V 3 → Ten ℝ) (a : ℝ → E)
    (ha : DifferentiableAt ℝ a t)
    (hf : ContDiffAt ℝ (k + 1 : ℕ) f (a t, x))
    (eq : ∀ᶠ z : ℝ × V 3 in 𝓝 (t, x), u z.1 z.2 = f (a z.1, z.2)) :
    Twin k u t x := by
  have cd : ContDiffAt ℝ k (fun y => (a t, y)) x := contDiffAt_const.prodMk contDiffAt_id
  have c : Tendsto (fun y => (t, y)) (𝓝 x) (𝓝 (t, x)) := continuousAt_const.prodMk continuousAt_id
  refine ⟨((hf.of_le (by norm_cast; omega)).comp x cd).congr_of_eventuallyEq (c.eventually eq), ?_⟩
  let d := (deriv a t, (0 : V 3))
  have fd := hf.fderiv_right (m := k) (by simp)
  refine ((fd.comp x cd).clm_apply (contDiffAt_const (c := d))).congr_of_eventuallyEq ?_
  filter_upwards [cd.continuousAt.eventually (hf.eventually (by simp)),
    c.eventually (eventually_eventually_nhds.mpr eq)] with y h e
  have p : Tendsto (fun s => (s, y)) (𝓝 t) (𝓝 (t, y)) := continuousAt_id.prodMk continuousAt_const
  exact (((h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    (ha.hasDerivAt.prodMk (hasDerivAt_const t y))).congr_of_eventuallyEq (p.eventually e)).deriv

lemma twin_per {u : Ground (Ten ℝ)} (h : u.Per univ) {t k}
    (hc : ∀ x, ‖x‖ < 0.6 → Twin k u t x) :
    ContDiff ℝ k (u t) ∧ ContDiff ℝ k (u.dt t) := by
  rw [contDiff_iff_contDiffAt, contDiff_iff_contDiffAt, ← forall_and]
  intro x
  obtain ⟨n, e⟩ := PDE.exists_reduce x
  obtain ⟨a, b⟩ := hc (x + PDE.latt n) (by rw [← e]; exact (PDE.norm_reduce_le x).trans_lt (by norm_num))
  have c : ContDiffAt ℝ k (fun y => y + PDE.latt n) x := contDiffAt_id.add contDiffAt_const
  refine ⟨(a.comp x c).congr_of_eventuallyEq (.of_forall fun y => (h _ trivial y n).symm),
    (b.comp x c).congr_of_eventuallyEq (.of_forall fun y => ?_)⟩
  exact congrArg (fun f => deriv f t) (funext (fun s => (h s trivial y n).symm))

/-! ## Smoothness of slices -/

variable [Engine] [EmitAPI] (hi : i.Motion univ) (hw : i.Well cut univ)

lemma off_emit (hθ : θ.Valid) (hP : 0 < P) (hw : i.Well cut univ) {p}
    (f : Fed θ P p) {t x} (hx : ‖x‖ ≤ 0.6) (hd : x ≠ (i.frame t).X 0) :
    ContDiffAt ℝ ((chord θ + 1 : ℕ) + 1 : ℕ) (emit θ cut P p) (tx t x, i.view t) := by
  obtain ⟨R, hR, c, hc⟩ := f
  let w := i.view t
  let δ := dist x (w.frame.X 0)
  obtain ⟨_, h⟩ := EmitAPI.off hθ hP hR (isCompact_singleton (x := w))
    (fun y hy => by rw [mem_singleton_iff.mp hy]; exact hw.view trivial)
    (show 0 < δ from dist_pos.mpr hd) (by norm_num) le_rfl
  have := tuning hθ
  exact (h _ (mem_singleton _) _ (by simpa) (by rw [sp_tx]) _ _ hc _ (by omega)).1

include hθ hi hw

lemma off_chord (hP : 0 < P) (hv : i.DMotion v univ)
    {p dp} (f : Fed θ P p) (d : Fed θ P dp)
    {t x} (hx : ‖x‖ ≤ 0.6) (hd : x ≠ (i.frame t).X 0) :
    Twin (chord θ) (i.dplay v cut P p dp) t x := by
  let a s := (s, i.view s, i.dview v s)
  have ca : ContDiffAt ℝ 2 a t := contDiffAt_id.prodMk
    ((view_valid hθ hi trivial).prodMk (dview_valid hθ hi hv trivial))
  let point := fun z : (ℝ × View θ × View θ) × V 3 => (tx z.1.1 z.2, z.1.2.1)
  refine twin_of (fun z => fderiv ℝ (emit θ cut P p) (point z) (0, z.1.2.2) + emit θ cut P dp (point z)) a
    (ca.differentiableAt (by decide)) ?_
    (.of_forall fun z => EmitAPI.dplay hθ hP p dp (hw.view trivial) _)
  have cp : ContDiffAt ℝ (chord θ + 1 : ℕ) point (a t, x) :=
    (contDiffAt_fst.fst.tx contDiffAt_snd).prodMk contDiffAt_fst.snd.fst
  exact ((((off_emit hθ hP hw f hx hd).fderiv_right (by simp)).comp (f := point) (a t, x) cp).clm_apply
    (contDiffAt_const.prodMk contDiffAt_fst.snd.snd)).add
     (((off_emit hθ hP hw d hx hd).of_le (by norm_cast; omega)).comp (f := point) _ cp)

variable [TransportAPI] [SupportAPI] [AlignAPI] [LocatorAPI] [LiftAPI] [RowAPI] [FlashAPI] [FlowAPI]
 (hp : i.Prepared P) (h : Bell i v P Z g)
 (hR : 0 < R) (hf : Page.In R p) (hm : Mom θ.B p)

include hp h hR hf hm

lemma chord_here (t x) (hx : ‖x‖ ≤ 0.6) (hd : ‖(i.frame t).inv x‖ < cut / 2) :
    i.dplay v cut P (fun _ => p) (retape i Z P p) t x =
    i.r.vol (-t) • core θ i.r P p (i.r.dil (-t) * (i.frame t).inv x)
      (WOp.boxProj θ.L (i.cam 0 (duet i v Z) t)) := by
  rw [core_eq (by rw [Input.cam, Rates.on_moveIn]; exact h.high_duet hθ hi hp t)
      (by rw [Input.cam, Rates.depth_moveIn]; exact duet_depth hθ h.toChime t)]
  have f := retape_fed (P := P) hθ hp.bright h.toChime hR hf hm
  have s := Input.sum_dplay (z := tx t x) hθ hp.pos (fed_const hR hf) f h.rates
    (hw.view trivial) (by rwa [sp_tx])
  simp only [retape, chord_page h.toChime hm hw.pos hd _ hθ, Ground.uncurry_apply, tx_zero, sp_tx] at s
  rw [kernel, ← Total.map_smul]
  exact (s.tsum_eq).symm.trans (Total_eq s.summable).symm

lemma near_chord {t x} (hx : ‖x‖ < 0.6) (hd : x = (i.frame t).X 0) :
    Twin (chord θ) (i.dplay v cut P (fun _ => p) (retape i Z P p)) t x := by
  let a s := (s, i.frame s, WOp.boxProj θ.L (i.cam 0 (duet i v Z) s))
  have cf : ContDiffAt ℝ 2 i.frame t := hi.qclass.fclass _ (mem_univ t)
  have cw := ((h.clean_duet hθ hi t).cam i 0).cd
  have ca : ContDiffAt ℝ 2 a t := contDiffAt_id.prodMk
    (cf.prodMk ((WOp.boxProj θ.L (m := SymIx) (n := Fin 2)).contDiff.comp_contDiffAt t cw))
  let point := fun z : (ℝ × Slot θ.a × CaseWord θ) × V 3 =>
    (i.r.dil (-z.1.1) * z.1.2.1.inv z.2, z.1.2.2)
  have ok := (hw.ok t trivial)
  have e : (i.frame t).inv x = 0 := by rw [hd, ok.inv_X]
  refine twin_of (fun z => i.r.vol (-z.1.1) • Function.uncurry (core θ i.r P p) (point z)) a
    (ca.differentiableAt (by decide)) ?_ ?_
  · refine (cd_vol contDiffAt_const contDiffAt_fst.fst.neg hp.bright.valid.κ_pos.ne').smul
      (ContDiffAt.comp (f := point) (g := Function.uncurry (core θ i.r P p)) _ ?_ ?_)
    · rw [show point (a t, x) = (0, (a t).2.2) by simp [point, a, e]]
      exact kernel_cd hθ hp.bright hp.pos hf hR _
    · exact ((cd_dil contDiffAt_const contDiffAt_fst.fst.neg).mul
        (Slot.cd_inv contDiffAt_fst.snd.fst contDiffAt_snd ok)).prodMk contDiffAt_fst.snd.snd
  · have c : ContDiffAt ℝ 2 (fun z : ℝ × V 3 => (i.frame z.1).inv z.2) (t, x) :=
       Slot.cd_inv (cf.comp (f := Prod.fst) (t, x) contDiffAt_fst) contDiffAt_snd ok
    have d : ‖(i.frame t).inv x‖ < cut / 2 := by rw [e, norm_zero]; exact half_pos hw.pos
    filter_upwards [continuousAt_snd.norm.eventually (ge_mem_nhds hx), c.continuousAt.norm.eventually (gt_mem_nhds d)]
      with z hz dh
    exact chord_here hθ hi hw hp h hR hf hm _ _ hz dh

lemma smooth_chord (t) :
    let u := i.dplay v cut P (fun _ => p) (retape i Z P p)
    ContDiff ℝ (chord θ) (u t) ∧ ContDiff ℝ (chord θ) (u.dt t) := by
  refine twin_per (EmitAPI.foot hθ hp.pos hw v _ _).2.per (fun x hx => ?_)
  rcases eq_or_ne x ((i.frame t).X 0) with hd | hd
  · exact near_chord hθ hi hw hp h hR hf hm hx hd
  · exact off_chord hθ hi hw hp.pos h.dm (fed_const hR hf) (retape_fed hθ hp.bright h.toChime hR hf hm) hx.le hd

omit hθ hi hw hp h hR hf hm

theorem make_pure [CastAPI] [InstantAPI] [FloquetAPI] : PureAPI where
  pure hθ _ hi _ hp _ hw _ _ clear := by
     intro Z z
     obtain ⟨c, hc, k⟩ := carillon hθ hp hi clear
     refine ⟨c, hc, fun f a b e => ?_⟩
     obtain ⟨q, d⟩ := k f ⟨a, b, e⟩
     exact ⟨q, d.dm, d.shift, d.clip hθ hi hp, fun _ hR _ hf hm => smooth_chord hθ hi hw hp d hR hf hm⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Cusp.Build.make_pure

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cusp.Build
