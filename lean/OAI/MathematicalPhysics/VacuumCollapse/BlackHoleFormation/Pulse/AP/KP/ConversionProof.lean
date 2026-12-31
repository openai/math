module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.HandoffConversion
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.PhysicalAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.KP.ModelProof
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Seam.Track
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff.Unit
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.PolarVec
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.AuxJet
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.BnormTools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SpinAngle
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.CR
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManHessian
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastCLM
import all Mathlib.Basic.Complex.Basic

/-!
# Conversion to metric estimates

* Input: two AP states with conormal estimates (`APClose`) relative
  to a common linear Kerr reference. Output: the corresponding metrics
  (in a Kerr-slab chart) satisfy the same comparison, even on including one
  ordinary derivative and a weighted ordinary Hessian (`Conversion.transfer`).
* Compare either one solution to the model or two solutions. Use `PairAt`:
  bounds on a pair of jets and a small bound on their difference.
* On the AP side, weight the curvature by c·w with c the weight on the Hessian.
  Then the motion formula gives good estimates on the first normal derivative
  of the coframe and on c times the second. Reconstruct the full jet.
* Pass from coframes to metric using a lift of the chart transition.
  It preserves depth, so conormal jets on the AP side suffice to control
  the corresponding jets on the Kerr side.
* Finally `bil_model` gives the comparison metric explicitly.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.KP

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open scoped CR Extensions.Matrix

open Handoff Kerr Set Filter SmoothBranching.Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastCLM
sb_fix_matrix
open Pt (wL)
open Spatial (Twin)
open Spatial.AuxJet (near_param)
open Spatial.Seam (extractNear)

namespace Transfer
open SmoothBranching SmoothBranching.Extensions
open scoped AP.Reg

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {k : ℕ} {δ : Hy ℝ}

lemma two_le : (2 : ℕ∞ω) ≤ ↑(k + 2) := by exact_mod_cast Nat.le_add_left 2 k

abbrev Jet2 (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F)

/-- Value, derivative, and weighted Hessian. -/
def J (c : ℝ) (f : E → F) (z : E) : Jet2 E F :=
  (f z, fderiv ℝ f z, c • fderiv ℝ (fderiv ℝ f) z)

/-! ### Two normal derivatives of the coframe -/

section AP
open AP.Extensions

def coframe (s : Pt → State) (p : Pt) : Row × Row :=
  ((s p).x p.w, (s p).z p.w)

def normal (f : Pt → E) (p : Pt) : E := fderiv ℝ f p dw

lemma normal_prodMk {f : Pt → E} {g : Pt → F} {p : Pt}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    normal (fun z => (f z, g z)) p = (normal f p, normal g p) :=
  DFunLike.congr_fun (hf.hasFDerivAt.prodMk hg.hasFDerivAt).fderiv dw

lemma normal_step {f g : Pt → E} {p : Pt}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    normal (fun z => f z + z.w • g z) p = normal f p + p.w • normal g p + g p := by
  have h := hf.hasFDerivAt.add (wL.hasFDerivAt.smul hg.hasFDerivAt)
  exact (DFunLike.congr_fun h.fderiv dw).trans <| show
    normal f p + (p.w • normal g p + (1 : ℝ) • g p) = _ from
    by rw [one_smul, ← add_assoc]

def speed (s : Pt → State) (p : Pt) : Row × Row :=
  ((s p).k p.w + p.w • (s p).q, (s p).t)

def euler (f : Pt → E) (p : Pt) := p.w • normal f p

def weyl (c : ℝ) (s : Pt → State) (q : Pt) : Fin 5 → ℂ :=
  (c * q.w) • (s q).psi

/-- Weighted acceleration. Supply a state whose curvature slot contains
`weyl` rather than unweighted ψ; b is a conormal derivative of q. -/
def force (c w : ℝ) (s : State) (b : Row) : Row × Row :=
  (c • (s.q + b + s.q), s.L w 1 3)

def weighted (c : ℝ) (s : Pt → State) (q : Pt) : Row × Row :=
  force c q.w ((s q).conn, weyl c s q) (euler (fun r => (s r).q) q)

section
variable {s : Pt → State} {p : Pt} (hs : DifferentiableAt ℝ s p)
include hs

/-- The coframe laws common to model and solutions imply these formulas
for the first two ordinary derivatives along the depth rays. -/
lemma motion (h : CoframeLaw s p) (c : ℝ) :
    normal (coframe s) p = speed s p ∧ c • normal (speed s) p = weighted c s p := by
  have hw : DifferentiableAt ℝ Pt.w p := wL.differentiableAt
  have hn (π : State →L[ℝ] Row) : normal (fun z => π (s z)) p = π (fderiv ℝ s p dw) :=
    fderiv_afterL hs π _
  have rule (A B : State →L[ℝ] Row)
      (e : A (fderiv ℝ s p dw) + p.w • B (fderiv ℝ s p dw) = 0) :
      normal (fun z => A (s z) + z.w • B (s z)) p = B (s p) := by
    have hd (π : State →L[ℝ] Row) : DifferentiableAt ℝ (fun z => π (s z)) p :=
      π.differentiableAt.comp p hs
    rw [normal_step (hd A) (hd B), hn, hn, e, zero_add]
  have hk : normal (fun z => (s z).k z.w) p = (s p).q :=
    rule (State.aL + rcL.comp State.aL) State.qL h.k
  constructor
  · refine (normal_prodMk (hs.state_x hw) (hs.state_z hw)).trans (Prod.ext ?_ ?_)
    · refine (normal_step (differentiableAt_const X) (hs.state_k hw)).trans ?_
      rw [hk]
      simp [normal, speed, add_comm]
    · exact rule (-State.bL) State.tL h.z
  · have ht : normal (fun z => (s z).t) p = (fderiv ℝ s p dw).t := hn State.tL
    unfold speed
    rw [normal_prodMk ((hs.state_k hw).fun_add (hw.fun_smul hs.state_q)) hs.state_t,
      normal_step (hs.state_k hw) hs.state_q, hk, ht, h.t]
    refine Prod.ext rfl ?_
    apring

end

/-! ### Reconstruction from pure radial derivatives -/

section
open ContinuousLinearMap

def dil (r : ℝ) : Pt →L[ℝ] Pt :=
  (((fst ..).comp (fst ..)).prod (r • wL)).prod (snd ..)

lemma has_lens (p z : Pt) : HasFDerivAt p.lens (dil p.w) z :=
  (((fst ..).comp (fst ..)).hasFDerivAt.prodMk
    (((wL.hasFDerivAt.const_add 1).sub_const p.w).const_smul p.w)).prodMk
      (snd ℝ (ℝ × ℝ) Q).hasFDerivAt

lemma lens_self (p : Pt) : p.lens p = p := by
  simp [Pt.lens, Pt.v, Pt.w, Pt.u]

lemma lens_lim (p : Pt) : Tendsto p.lens (𝓝 p) (𝓝 p) := by
  simpa only [lens_self] using (has_lens p p).continuousAt.tendsto

lemma dil_add (r : ℝ) (v : Pt) : dil r (dil 0 v) + wL v • dw = v := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · change v.1.1 + v.w * 0 = _; rw [mul_zero, add_zero]
  · change r * (0 * v.w) + v.w * 1 = _; rw [zero_mul, mul_zero, zero_add, mul_one]
  · change v.2 + v.w • (0 : Q) = _; rw [smul_zero, add_zero]

variable {f : Pt → E} {p z : Pt}

lemma reconstruct (hf : DifferentiableAt ℝ f (p.lens z)) :
    fderiv ℝ f (p.lens z) =
      (fderiv ℝ (f ∘ p.lens) z).comp (dil 0) + wL.smulRight (normal f (p.lens z)) := by
  rw [(hf.hasFDerivAt.comp z (has_lens ..)).fderiv]
  refine DFunLike.ext _ _ fun v => ?_
  simp only [normal, add_apply, comp_apply, smulRight_apply, ← map_smul, ← map_add, dil_add]

lemma normal_comm (hf : ContDiffAt ℝ 2 f p) :
    normal (fderiv ℝ f) p = fderiv ℝ (normal f) p := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ f) p := hf.fderiv_right le_rfl
  refine DFunLike.ext _ _ fun v => ?_
  exact ((hf.isSymmSndFDerivAt (by simp)).eq _ _).trans
    (fderiv_afterL (hd.differentiableAt one_ne_zero) (apply ℝ E dw) v).symm
end

/-- Matched conormal jets of a pair. -/
abbrev View (p : Hy Pt) (k : ℕ) (δ : Hy ℝ) (f g : Hy (Pt → E)) :=
  PairAt .base k δ (f ∘ p.lens) (g ∘ p.lens) p p

variable {p : Hy Pt} {c : Hy ℝ}

section
open ContinuousLinearMap
variable {f g : Hy (Pt → E)}

lemma formula (hf : Ev (ContDiffAt ℝ 1 f p)) (c : Hy ℝ) :
    Ev ((c • fderiv ℝ f) ∘ p.lens =ᶠ[𝓝 p] fun q =>
      c • (fderiv ℝ (f ∘ p.lens) q).comp (dil 0) +
        wL.smulRight (c • normal f (p.lens q))) := by
  filter_upwards [hf] with _ hf
  filter_upwards [(lens_lim p).eventually (hf.eventually (by decide))] with q h
  change c • fderiv ℝ f (p.lens q) = _
  rw [reconstruct (h.differentiableAt one_ne_zero), smul_add]
  exact congrArg (_ + ·) (map_smul (smulRightL ℝ Pt E wL) c _).symm

/-- To get the (possibly weighted) derivative, split vectors into
tangential and normal. Tangential differentiation costs just one view
order. -/
lemma first (hc : c ≲ 1)
    (hf : Ev (ContDiffAt ℝ 1 f p)) (hg : Ev (ContDiffAt ℝ 1 g p))
    (h : View p (k + 1) δ f g) (hn : View p k δ (c • normal f) (c • normal g)) :
    View p k δ (c • fderiv ℝ f) (c • fderiv ℝ g) :=
  let ht := h.fderiv.map ((compL ℝ Pt Pt E).flip (dil 0))
  let hs := (PairAt.refl (.const (Budget.bound_base.mpr hc.abs))).smul ht
  (hs.add (hn.map (smulRightL ℝ Pt E wL))).congr (formula hf c) (formula hg c)

lemma cd_derivs (hf : Ev (ContDiffAt ℝ 2 f p)) :
    Ev (ContDiffAt ℝ 1 f p) ∧ Ev (ContDiffAt ℝ 1 (fderiv ℝ f) p) ∧
    Ev (ContDiffAt ℝ 1 (normal f) p) :=
  let hd : Ev (ContDiffAt ℝ 1 (fderiv ℝ f) p) := hf.mono fun a => a.fderiv_right le_rfl
  ⟨hf.mono (fun a => a.of_le (by decide)), hd, hd.mono fun a => a.clm_apply contDiffAt_const⟩

lemma swap (hf : Ev (ContDiffAt ℝ 2 f p)) (c : Hy ℝ) :
    Ev ((c • normal (fderiv ℝ f)) ∘ p.lens =ᶠ[𝓝 p]
        (c • fderiv ℝ (normal f)) ∘ p.lens) := by
  filter_upwards [hf] with _ h
  filter_upwards [(lens_lim p).eventually (h.eventually (by decide))] with q hq
  exact congrArg (c • ·) (normal_comm hq)
end

/-- Recover all ordinary derivatives from the normal ones, given conormal jets. -/
lemma second {f g : Hy (Pt → E)} (hc : c ≲ 1)
    (hf : Ev (ContDiffAt ℝ 2 f p)) (hg : Ev (ContDiffAt ℝ 2 g p))
    (h : View p (k + 2) δ f g)
    (hn : View p (k + 1) δ (normal f) (normal g))
    (hnn : View p k δ (c • normal (normal f)) (c • normal (normal g))) :
    View p k δ (J c f) (J c g) := by
  obtain ⟨f0, f1, f2⟩ := cd_derivs hf
  obtain ⟨g0, g1, g2⟩ := cd_derivs hg
  have h1 := first (.refl 1) f0 g0 h (by simpa only [one_smul])
  simp only [one_smul] at h1
  have h2 := first hc f1 g1 h1 ((first hc f2 g2 hn hnn).congr (swap hf c) (swap hg c))
  exact (h.of_le (Nat.le_add_right ..)).prodMk ((h1.of_le (Nat.le_succ _)).prodMk h2)

def factor (p q : Pt) := 1 + q.w - p.w

lemma lens_jet {p₀ : Pt} (hp : Near (𝓝 p₀) p) :
    JetAt .base k 1 p.lens p ∧ JetAt .base k 1 (factor p) p := by
  exact ⟨near_param (f := Function.uncurry Pt.lens) hp hp (by
      unfold Function.uncurry Pt.lens
      ap_reg),
    near_param (f := Function.uncurry factor) hp hp (by
      unfold Function.uncurry factor
      ap_reg)⟩

lemma euler_eq {f : Pt → E} {p : Pt} (hf : ContDiffAt ℝ 1 f p) :
    euler f ∘ p.lens =ᶠ[𝓝 p] fun q => factor p q • normal (f ∘ p.lens) q := by
  filter_upwards [(lens_lim p).eventually (hf.eventually (by decide))] with q h
  have hd := (h.differentiableAt one_ne_zero).hasFDerivAt
  have e : dil p.w dw = p.w • dw := Prod.ext (Prod.ext (mul_zero _).symm rfl)
    (smul_zero p.w).symm
  change (p.w * factor p q) • fderiv ℝ f (p.lens q) dw = _
  rw [normal, (hd.comp q (has_lens p q)).fderiv, ContinuousLinearMap.comp_apply,
    e, map_smul, ← mul_smul, mul_comm]

/-- The Euler derivative is conormal as well. -/
lemma euler_view {p₀ : Pt} (hp : Near (𝓝 p₀) p) {f g : Hy (Pt → E)}
    (hf : Ev (ContDiffAt ℝ 1 f p)) (hg : Ev (ContDiffAt ℝ 1 g p))
    (h : View p (k + 1) δ f g) :
    View p k δ (euler f) (euler g) :=
  let d := h.fderiv.map (ContinuousLinearMap.apply ℝ E dw)
  ((PairAt.refl (lens_jet hp).2).smul d).congr
    (hf.mono fun a => euler_eq a) (hg.mono fun a => euler_eq a)

/-! ### Pair estimate from the motion formula -/

structure Side (p : Hy Pt) (k : ℕ) (s : Hy (Pt → State)) : Prop where
  equiv : Ev (IsEquiv s)
  cd : Ev (ContDiffAt ℝ ↑(k + 2) s p)
  law : Ev (∀ᶠ q in 𝓝 p, DifferentiableAt ℝ s q → CoframeLaw s q)

variable {s t : Hy (Pt → State)}

lemma Side.read (h : Side p k s) (c : Hy ℝ) :
    Ev (normal (coframe s) ∘ p.lens =ᶠ[𝓝 p] speed s ∘ p.lens) ∧
    Ev ((c • normal (normal (coframe s))) ∘ p.lens =ᶠ[𝓝 p] weighted c s ∘ p.lens) := by
  rw [← ev_and]
  filter_upwards [h.cd, h.law] with _ cd law
  have m := (cd.of_le two_le).eventually (by decide)
  have a := (m.and law).mono fun q h =>
    let d := h.1.differentiableAt (by decide)
    motion d (h.2 d) c
  have he : normal (coframe s) =ᶠ[𝓝 p] speed s := a.mono fun _ h => h.1
  refine ⟨he.comp_tendsto (lens_lim p), EventuallyEq.comp_tendsto ?_ (lens_lim p)⟩
  filter_upwards [a, he.fderiv (𝕜 := ℝ)] with q h h'
  exact (congrArg (c • ·) (DFunLike.congr_fun h' dw)).trans h.2

/-- Matched coframe jets over the lift. -/
structure Match (p : Hy Pt) (k : ℕ) (c δ : Hy ℝ) (s t : Hy (Pt → State)) : Prop where
  lequiv : Ev (IsEquiv s)
  requiv : Ev (IsEquiv t)
  left : Ev (ContDiffAt ℝ ↑(k + 2) (coframe s) p)
  right : Ev (ContDiffAt ℝ ↑(k + 2) (coframe t) p)
  lens : View p k δ (J c (coframe s)) (J c (coframe t))

lemma Side.frame_cd (h : Side p k s) :
    Ev (ContDiffAt ℝ ↑(k + 2) (coframe s) p) :=
  h.cd.mono fun d => (d.state_x contDiffAt_fst.snd).prodMk (d.state_z contDiffAt_fst.snd)

def pair01 (w : ℝ) (C : Conn) :=
  let s := State.ofConn C 0
  ((s.x w, s.z w), (s.k w + w • s.q, s.t))

attribute [local irreducible] force

/-- If two movers match in connection and weighted curvature,
their coframe jets also match. -/
lemma compare (hc : c ≲ 1) {p₀ : Pt} (hp : Near (𝓝 p₀) p)
    (hs : Side p k s) (ht : Side p k t)
    (hc0 : View p (k + 2) δ (fun q => (s q).conn) (fun q => (t q).conn))
    (hweyl : View p k δ (weyl c s) (weyl c t)) : Match p k c δ s t := by
  have pw := PairAt.refl (A := δ) (lens_jet (k := k + 2) hp).1.fst.snd
  have H := (pw.prodMk hc0).map_smooth (q := fun x => pair01 x.1 x.2) (by
    unfold pair01
    dsimp only
    exact contDiff_iff_contDiffAt.mpr fun _ => by ap_reg)
  have pv : View p k δ (weighted c s) (weighted c t) := by
    have hk := Nat.le_add_right k 2
    have hk1 : (1 : ℕ∞ω) ≤ ↑(k + 2) := le_trans (by decide) two_le
    have hb := euler_view hp (hs.cd.mono fun c => c.state_q.of_le hk1)
      (ht.cd.mono fun c => c.state_q.of_le hk1)
      ((hc0.map Conn.qL).of_le (Nat.le_succ (k + 1)))
    have p1 := ((hc0.of_le hk).prodMk hweyl).prodMk hb
    have j : View p k δ (fun _ => c) (fun _ => c) :=
      .refl (.const (Budget.bound_base.mpr hc.abs))
    have p2 := j.prodMk (pw.of_le hk)
    exact (p2.prodMk p1).map_smooth (q := fun x => force x.1.1 x.1.2
      (.ofConn x.2.1.1 x.2.1.2) x.2.2) (by
        unfold force
        exact contDiff_iff_contDiffAt.mpr fun _ => by ap_reg)
  obtain ⟨s1, s2⟩ := hs.read c
  obtain ⟨t1, t2⟩ := ht.read c
  exact ⟨hs.equiv, ht.equiv, hs.frame_cd, ht.frame_cd, second hc
    (hs.frame_cd.mono fun a => a.of_le two_le) (ht.frame_cd.mono fun a => a.of_le two_le)
    H.fst ((H.snd.of_le (Nat.le_succ _)).congr s1 t1) (pv.congr s2 t2)⟩

/-! ### Obtaining the pair bounds -/

variable {α : Hy ℝ}

lemma pairs {d : Hy ℝ} (hα : α ≺ 1) (f : Hy (Bool → Pt → E)) (g : Hy (Pt → E))
    (j : JetAt .base k 1 (g ∘ p.lens) p)
    (h : LensTwin d k α (fun i y => f i y - g y) p) :
    (∀ i : Bool, View p k α (f i) g) ∧ View p k (α * d) (f false) (f true) := by
  have r (i : Bool) : View p k α (f i) g :=
    .of_right j (Budget.bound_base.mpr hα.bound) (h.member i)
  exact ⟨r, .mk_same (r _).left (r _).left
    (by simpa only [Function.comp, sub_sub_sub_cancel_right] using h.diff)⟩

/-- Applying `compare` to each relevant pair. For the curvature term
we pay for the losses in the input by the weight c·w. -/
lemma matches_model [ModelTheory] {m d : Hy ℝ} {a : Hy (V 3)}
    {s : Hy (Bool → Pt → State)}
    {p₀ : Pt} (lp : Near (𝓝 p₀) p) (hu : p₀.u ≠ 0)
    (hc : c ≲ 1) (hα : α ≺ 1) (hm : m ≲ 1) (ha : ‖a‖ ≲ 1)
    (fee : c * p.w * (α * p.w ^ (-(5 / 4) : ℝ)) ≲ α)
    (h : APClose d k α m a s p) :
    (∀ i : Bool, Match p k c α (s i) (model m a)) ∧
    Match p k c (α * d) (s false) (s true) := by
  obtain ⟨m₀, lm⟩ := extractNear (x := m) hm.abs
  obtain ⟨a₀, la⟩ := extractNear ha
  open Spatial.Seam in
  have j : JetAt .base (k + 2) 1 (model m a) p :=
    ((Visible.prod ((Center.const m).visible lm)
      (((Center.const a).visible la).prod (Center.id.visible lp))).map
      _ (ModelTheory.smooth m₀ a₀ p₀ hu)).jet
  have j' := (lens_jet lp).1.comp_left
    (j.congr_point (.of_forall (lens_self p).symm)) (.const (k + 2))
  have l (i) : Side p k (s i) :=
    ⟨h.regular.mono (fun e => (e i).1), h.regular.mono (fun e =>
      (e i).2.self_of_nhds.1.of_le (WithTop.coe_le_coe.mpr le_top)),
      h.regular.mono fun e => (e i).2.mono fun _ eq ds => law_full ds eq.2⟩
  have r : Side p k (model m a) := by
    refine ⟨.of_forall (ModelTheory.equiv m a), j.cd, ?_⟩
    have ne : ∀ᶠ q in 𝓝 p₀, q.u ≠ 0 := continuous_snd.continuousAt.eventually_ne hu
    exact (lp.ev (eventually_eventually_nhds.mpr ne)).mono fun e =>
      e.mono fun _ eq _ => law_model eq

  have conn := pairs hα (fun i q => (s i q).conn) (fun q => (model m a q).conn)
    j'.fst h.conn

  obtain ⟨w, f⟩ := lens_jet (k := k) lp
  have g := f.const_smul (c := p.w) (.refl _)
  simp only [mul_one] at g
  have wg := g.const_smul (c := c) (.refl _)
  have curve := pairs hα (fun i => weyl c (s i)) (weyl c (model m a)) (by
    have w' := w.fst.snd.const_smul (c := c) (Budget.bound_base.mpr hc)
    have je := w'.smul (j'.snd.of_le (.of_forall (Nat.le_add_right ..))) (.const _)
    simpa only [mul_one] using! je)
    ((((Twin.single wg).smul h.weyl).mono fee).congr fun _ =>
      .of_forall (.of_forall fun _ => (smul_sub ..).symm))

  exact ⟨fun i => compare hc lp (l i) r (conn.1 i) (curve.1 i),
    compare hc lp (l _) (l _) conn.2 curve.2⟩

end AP

/-! ### Composition with weighted Hessian

Store the weighted ordinary derivatives in a triple `J`. The weight on
second derivatives is frozen (at the jet center), including when taking
conormal jets. Bounds, including bounds on differences, now descend through
the ordinary chain rule via `PairAt`.
-/

section
open ContinuousLinearMap

def chain (a : Jet2 E F) (b : Jet2 F G) : Jet2 E G :=
  (b.1, b.2.1 ∘L a.2.1, compL ℝ E F G b.2.1 ∘L a.2.2 +
    (compL ℝ E F G).flip a.2.1 ∘L (b.2.2 ∘L a.2.1))

lemma J_congr {f g : E → F} {z : E} (h : f =ᶠ[𝓝 z] g) (c : ℝ) :
    J c f =ᶠ[𝓝 z] J c g := by
  filter_upwards [h, h.fderiv (𝕜 := ℝ), (h.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)] with y a b d
  rw [J, J, a, b, d]

lemma J_comp {f : E → F} {g : F → G} {z : E}
    (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g (f z)) (c : ℝ) :
    J c (g ∘ f) =ᶠ[𝓝 z] fun y => chain (J c f y) (J c g (f y)) := by
  filter_upwards [hf.eventually (by decide),
    hf.continuousAt.eventually (hg.eventually (by decide))] with y a b
  refine Prod.ext rfl (Prod.ext (fderiv_comp y (b.differentiableAt (by decide))
    (a.differentiableAt (by decide))) (DFunLike.ext _ _ fun v => DFunLike.ext _ _ fun w => ?_))
  change c • fderiv ℝ (fderiv ℝ (g ∘ f)) y v w = _
  rw [fderiv_fderiv_comp b a, smul_add, ← map_smul]
  rfl

lemma J_sub {f g : E → F} {z : E}
    (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) (c : ℝ) :
    J c (f - g) =ᶠ[𝓝 z] fun y => J c f y - J c g y := by
  filter_upwards [hf.eventually (by decide), hg.eventually (by decide)] with y a b
  refine Prod.ext rfl (Prod.ext (fderiv_sub (a.differentiableAt (by decide))
    (b.differentiableAt (by decide))) (DFunLike.ext _ _ fun v => DFunLike.ext _ _ fun w => ?_))
  have e := DFunLike.congr_fun (iteratedFDeriv_sub_apply (i := 2) a b) ![v, w]
  simp only [sub_apply, iteratedFDeriv_two_apply] at e
  exact (congrArg (c • ·) e).trans (smul_sub ..)
end

lemma pair_J {z y : Hy E} {f g : Hy (E → F)} {c : Hy ℝ} (hc : c ≲ 1)
    (h : PairAt .base (k + 2) δ f g z y) :
    PairAt .base k δ (J c f) (J c g) z y := by
  have h0 : PairAt .base k δ (fun _ => c) (fun _ => c) z y :=
    .const (Budget.bound_base.mpr hc.abs) (Budget.bound_base.mpr hc.abs)
      (by simp only [sub_self, norm_zero]; exact Budget.bound_base.mpr .zero)
  exact (h.of_le (Nat.le_add_right ..)).prodMk
    ((h.fderiv.of_le (Nat.le_succ _)).prodMk (h0.smul h.fderiv.fderiv))

def scale (z : V 4) := x z ^ (0.5 : ℝ)
def test (z : V 4) (f : V 4 → E) := J (scale z) f ∘ recenter z

/-- bnorm2 bounded pair with comparison price. -/
structure Rich (k : ℕ) (δ : Hy ℝ) (f g : Hy (V 4 → E)) (z : Hy (V 4)) : Prop where
  left : Ev (ContDiffAt ℝ ↑(k + 2) f z)
  right : Ev (ContDiffAt ℝ ↑(k + 2) g z)
  pair : PairAt .base k δ (test z f) (test z g) 0 0

variable {z : Hy (V 4)}

lemma test_sub {f g : Hy (V 4 → E)}
    (hf : Ev (ContDiffAt ℝ ↑(k + 2) f z)) (hg : Ev (ContDiffAt ℝ ↑(k + 2) g z)) :
    Ev (test z (f - g) =ᶠ[𝓝 0] fun v => test z f v - test z g v) := by
  filter_upwards [hf, hg] with _ a b
  exact (tendsto_recenter z).eventually
    (J_sub (a.of_le two_le) (b.of_le two_le) (scale z))

namespace Rich

variable {f g : Hy (V 4 → E)}

lemma sub {r s : Hy (V 4 → E)} (h : Rich k δ f g z) (hrs : Rich k δ r s z) :
    Rich k δ (f - r) (g - s) z where
  left := by filter_upwards [h.left, hrs.left] with _ a b using a.sub b
  right := by filter_upwards [h.right, hrs.right] with _ a b using a.sub b
  pair := (h.pair.sub hrs.pair).congr (test_sub h.left hrs.left) (test_sub h.right hrs.right)

lemma congr {r s : Hy (V 4 → E)} (h : Rich k δ f g z)
    (hr : Ev (r =ᶠ[𝓝 z] f)) (hs : Ev (s =ᶠ[𝓝 z] g)) : Rich k δ r s z where
  left := by filter_upwards [h.left, hr] with _ a b using a.congr_of_eventuallyEq b
  right := by filter_upwards [h.right, hs] with _ a b using a.congr_of_eventuallyEq b
  pair := h.pair.congr (hr.mono fun a => (J_congr a _).comp_tendsto (tendsto_recenter z))
    (hs.mono fun a => (J_congr a _).comp_tendsto (tendsto_recenter z))

/-- Composition rule: to control the result in the recentered chart,
it suffices to control the outer jet `J` evaluated on the chart image. -/
lemma via {r s : Hy (E → F)} (h : Rich k δ f g z)
    (hr : Ev (ContDiffAt ℝ ↑(k + 2) r (f z))) (hs : Ev (ContDiffAt ℝ ↑(k + 2) s (g z)))
    (hp : PairAt .base k δ
      (J (scale z) r ∘ f ∘ recenter z) (J (scale z) s ∘ g ∘ recenter z) 0 0) :
    Rich k δ (r ∘ f) (s ∘ g) z where
  left := by filter_upwards [h.left, hr] with _ a b using b.comp z a
  right := by filter_upwards [h.right, hs] with _ a b using b.comp z a
  pair := by
    have f' := h.pair.snd.fst
    have r' := hp.snd.fst
    let m := ContinuousLinearMap.compL ℝ (V 4) E F
    have h1 := (r'.map m).clm_comp h.pair.snd.snd
    have h2 := (f'.map m.flip).clm_comp (hp.snd.snd.clm_comp f')
    refine (hp.fst.prodMk ((r'.clm_comp f').prodMk (h1.add h2))).congr ?_ ?_
    · filter_upwards [h.left, hr] with _ a b
      exact (tendsto_recenter z).eventually (J_comp (a.of_le two_le) (b.of_le two_le) (scale z))
    · filter_upwards [h.right, hs] with _ a b
      exact (tendsto_recenter z).eventually (J_comp (a.of_le two_le) (b.of_le two_le) (scale z))

lemma post {r s : Hy (E → F)} (h : Rich k δ f g z) (hc : scale z ≲ 1)
    (h' : PairAt .base (k + 2) δ r s (f z) (g z)) :
    Rich k δ (r ∘ f) (s ∘ g) z :=
  h.via h'.left.cd h'.right.cd
    (h.pair.fst.comp_left <| (pair_J hc h').congr_point
      (.of_forall (congrArg f (recenter_zero z).symm))
      (.of_forall (congrArg g (recenter_zero z).symm)))

lemma value (h : Rich k δ f g z) :
    ‖f z‖ ≲ 1 ∧ ‖g z‖ ≲ 1 ∧ ‖f z - g z‖ ≲ δ := by
  have a := Budget.bound_base.mp h.pair.fst.left.val
  have b := Budget.bound_base.mp h.pair.fst.right.val
  have c := Budget.bound_base.mp h.pair.fst.val
  simp only [test, Function.comp, J, recenter_zero] at a b c
  exact ⟨a, b, c⟩

lemma map (h : Rich k δ f g z) (hc : scale z ≲ 1) (L : E →L[ℝ] F) :
    Rich k δ (L ∘ f) (L ∘ g) z :=
  h.post hc <| PairAt.map L (.id (Budget.bound_base.mpr h.value.1)
    (Budget.bound_base.mpr h.value.2.1) (Budget.bound_base.mpr h.value.2.2))

lemma prodMk {r s : Hy (V 4 → F)} (h : Rich k δ f g z) (hrs : Rich k δ r s z)
    (hc : scale z ≲ 1) :
    Rich k δ (fun y => (f y, r y)) (fun y => (g y, s y)) z := by
  refine ((h.map hc (.inl ℝ E F)).sub (hrs.map hc (-ContinuousLinearMap.inr ℝ E F))).congr
    (.of_forall (.of_forall fun y => ?_)) (.of_forall (.of_forall fun y => ?_)) <;> simp

lemma post_near (h : Rich k δ f g z) (hc : scale z ≲ 1) (hδ : δ ≺ 1)
    {φ : E → F} {y : E} (hf : Near (𝓝 y) (f z)) (hφ : ContDiffAt ℝ ∞ φ y) :
    Rich k δ (φ ∘ f) (φ ∘ g) z := by
  have hd : Near (𝓝 0) (dist (f z) (g z)) :=
    near_zero_iff.mpr (by simp only [dist_eq_norm_sub]; exact h.value.2.2.trans_strict hδ)
  have hk : (↑(k + 2) + 1 : ℕ∞ω) ≤ ∞ := by
    rw [← Nat.cast_add_one]; exact WithTop.coe_le_coe.mpr le_top
  exact h.post hc (.of_near (hφ.of_le hk) hf (hf.trans_dist hd)
    (Budget.bound_base.mpr h.value.2.2))

lemma plain (hc : scale z ≲ 1) (hr : JetAt .base k 1 (recenter z) 0)
    (hf : JetAt .base (k + 2) 1 f z) : Rich k δ f f z where
  left := hf.cd
  right := hf.cd
  pair := (pair_J hc (.refl (hf.congr_point (.of_forall (recenter_zero z).symm)))).comp (.refl hr)

end Rich

lemma Rich.bound {f g : Hy (V 4 → E)} (h : Rich k δ f g z)
    (hx : Ev (x z ∈ Ioo (0 : ℝ) 2)) :
    bnorm2 k 0.5 (f - g) z ≲ δ := by
  have j := h.pair.sub_jet.congr (test_sub h.left h.right)
  refine Budget.bound_base.mp (j.fst.bound.max (j.snd.fst.bound.max (Budget.bound_base.mpr ?_)))
  refine Bound.trans (.of_ev_eq ?_) (Budget.bound_base.mp j.snd.snd.bound)
  filter_upwards [h.left, h.right, hx] with _ a b hz
  have j1 : ContDiffAt ℝ ↑(k + 1) (fderiv ℝ (f - g)) z :=
    (a.sub b).fderiv_right (by rw [← Nat.cast_add_one])
  have j2 : ContDiffAt ℝ k (fderiv ℝ (fderiv ℝ (f - g))) z :=
    j1.fderiv_right (by rw [← Nat.cast_add_one])
  refine Eq.trans ?_ (jnorm_const_smul (scale z) (contDiffAt_comp_recenter hz.2 j2)).symm
  rw [Real.norm_of_nonneg (show 0 ≤ scale z from Real.rpow_nonneg hz.1.le _)]
  rfl

lemma pack {α d : Hy ℝ} {f : Hy (Bool → V 4 → Mat 4 4)} {g : Hy (V 4 → Mat 4 4)}
    (hx : Ev (x z ∈ Ioo (0 : ℝ) 2))
    (hi : ∀ i : Bool, Rich k α (f i) g z)
    (hb : Rich k (α * d) (f false) (f true) z) :
    BTwin d k α (fun i => f i - g) z where
  cd := by
    filter_upwards [(hi false).left, (hi true).left, (hi false).right] with _ a b c
    rintro (_ | _)
    · exact a.sub c
    · exact b.sub c
  size i := (hi i).bound hx
  diff := by simp only [sub_sub_sub_cancel_right]; exact hb.bound hx

/-! ### Input from coframe estimates -/

lemma weight (hx : Ev (x z ∈ Ioo (0 : ℝ) 2)) {r : ℝ} (hr : 0 ≤ r) :
    x z ^ r ≲ 1 :=
  bound_one_iff.mpr ⟨2 ^ r, hx.mono fun h =>
    (abs_of_nonneg (Real.rpow_nonneg h.1.le _)).le.trans
      (Real.rpow_le_rpow h.1.le h.2.le hr)⟩

lemma scale_bound (hx : Ev (x z ∈ Ioo (0 : ℝ) 2)) : scale z ≲ 1 :=
  weight hx (by norm_num)

lemma pay (hx : Ev (x z ∈ Ioo (0 : ℝ) 2))
    {p : Hy Pt} (he : Ev (p.w = x z)) (α : Hy ℝ) :
    scale z * p.w * (α * p.w ^ (-(5 / 4) : ℝ)) ≲ α := by
  have h := (Bound.refl α).mul (weight hx (show 0 ≤ (1 / 4 : ℝ) by norm_num))
  simp only [mul_one] at h
  refine Bound.trans (.of_ev_eq ?_) h
  filter_upwards [hx, he] with _ hz e
  rw [mul_left_comm, e, scale, ← Real.rpow_add_one hz.1.ne', ← Real.rpow_add hz.1]
  norm_num

/-! ### Lifting the recenter chart -/

variable {Y : Hy (V 4 → V 4)} {P : Hy (V 4 → Pt)}

lemma one_lt : (1.5 : ℝ) < 2 := by norm_num

lemma x_near {y : V 4} (h : Near (𝓝 y) z) (hx : Ev (x z ≤ 1.5)) : x y < 2 :=
  ((h.map_nhds continuous_x.continuousAt).le (.const _) hx).trans_lt one_lt

lemma recenter_jet (hz : ‖z‖ ≲ 1) (hx : Ev (x z ≤ 1.5)) :
    JetAt .base k 1 (recenter z) 0 := by
  obtain ⟨z₀, h₀⟩ := extractNear hz
  exact near_param h₀ (.const _) (contDiffAt_uncurry_recenter (x_near h₀ hx))

/-- Lift of the chart transition. `z` is the center in Kerr coordinates
and `P z` is the corresponding AP point (the choice of spin frame is
irrelevant as we'll apply this to equivariant fields). -/
structure LiftOK (k : ℕ) (Y : Hy (V 4 → V 4)) (P : Hy (V 4 → Pt)) (z : Hy (V 4)) :
    Prop where
  recenter : JetAt .base k 1 (Kerr.recenter z) 0
  src : JetAt .base (k + 2) 1 P z
  jac : JetAt .base (k + 2) 1 (fderiv ℝ Y) z
  hx : Ev (x z ∈ Ioo (0 : ℝ) 2)
  unit : ∃ p : Pt, Near (𝓝 p) (P z) ∧ qsq p.u = 1 ∧ p.w < 2
  good : Ev (∀ᶠ v in 𝓝 z, event (P v) = Y v ∧
    (P v).w = x v ∧ qsq (P v).u = 1 ∧ (P v).w < 2)

lemma lift [PhysicalAPI] (hz : ‖z‖ ≲ 1) (hx : Ev (x z ∈ Ioo (0 : ℝ) 1.5))
    (hj : JetAt .base (k + 3) 1 Y z) (he : Ev (x ∘ Y =ᶠ[𝓝 z] x)) :
    ∃ P, LiftOK k Y P z := by
  have hx' : Ev (x z ≤ 1.5) := hx.mono fun h => h.2.le
  obtain ⟨y, hy⟩ := extractNear (Budget.bound_base.mp hj.val)
  obtain ⟨S, hs, H⟩ := unit_section (x_near hy (by
    filter_upwards [he, hx'] with _ e h using e.eq_of_nhds.le.trans h))
  have hk : (↑(k + 2) : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  refine ⟨S ∘ Y, recenter_jet hz hx',
    (hj.of_le (.of_forall (Nat.le_succ _))).comp_left (.of_near (hs.of_le hk) hy) (.const _),
    hj.fderiv, hx.mono (fun h => ⟨h.1, h.2.trans one_lt⟩),
    ⟨_, hy.map_nhds hs.continuousAt, H.self_of_nhds.1, H.self_of_nhds.2.1⟩, ?_⟩
  filter_upwards [hy.ev (eventually_eventually_nhds.mpr H), hj.cd, he] with _ h c e
  filter_upwards [c.continuousAt.eventually h, e] with v hv ev
  have hx := x_event (ne_zero_of_qsq hv.1) hv.2.1
  exact ⟨hv.2.2, hx.symm.trans ((congrArg x hv.2.2).trans ev), hv.1, hv.2.1⟩

lemma LiftOK.depth (h : LiftOK k Y P z) : Ev ((P z).w = x z) :=
  h.good.mono fun e => e.self_of_nhds.2.1

/-- P ∘ recenter lifts through lens with bounded conormal derivatives. -/
lemma through_lens (h : LiftOK k Y P z) :
    ∃ L : Hy (BCoord → Pt), JetAt .base k 1 L 0 ∧ Ev (L 0 = P z) ∧
      Ev (P ∘ recenter z =ᶠ[𝓝 0] (P z).lens ∘ L) := by
  have j := h.recenter.comp_left
    ((h.src.of_le (.of_forall (Nat.le_add_right ..))).congr_point
      (.of_forall (recenter_zero z).symm)) (.const k)
  have v : JetAt .base k 1 (fun v : BCoord => v) 0 :=
    .id (Budget.bound_base.mpr (.const _))
  refine ⟨fun v =>
      (((P (recenter z v)).v, v.2.1 + (P z).w), (P (recenter z v)).u),
    .prodMk (.prodMk j.fst.fst (v.snd.fst.add (.const h.src.fst.snd.val))) j.snd,
    .of_forall ?_, ?_⟩
  · intro
    simp [Pt.v, Pt.w, Pt.u, recenter_zero]
  filter_upwards [h.good, h.hx] with _ hp hx
  filter_upwards [(tendsto_recenter z).eventually hp, recenter_x hx.2] with v hv e
  refine Prod.ext (Prod.ext rfl ?_) rfl
  change (P (recenter z v)).w = (P z).w * (1 + (v.2.1 + (P z).w) - (P z).w)
  rw [hv.2.1, e, ← add_assoc, add_sub_cancel_right, hp.self_of_nhds.2.1]

lemma rich_input (h : LiftOK k Y P z) {f g : Hy (Pt → State)}
    (m : Match (P z) k (scale z) δ f g) :
    Rich k δ (coframe f ∘ P) (coframe g ∘ P) z := by
  refine (Rich.plain (scale_bound h.hx) h.recenter h.src).via m.left m.right ?_
  obtain ⟨L, j, e, hL⟩ := through_lens h
  have e' : Ev (P z = L 0) := e.mono Eq.symm
  refine ((m.lens.congr_point e' e').comp (.refl j)).congr ?_ ?_
  · exact hL.mono fun a => a.fun_comp (J (scale z) (coframe f))
  · exact hL.mono fun a => a.fun_comp (J (scale z) (coframe g))

/-! ### Forming the metric -/

abbrev Input := Pt × (V 4 →L[ℝ] V 4) × Row × Row

/-- `gval`, as a function of the coframe. -/
def form (d : Input) (ξ η : V 4) : ℝ :=
  let x := fun v => (pair d.2.2.1 (vrow d.1 v)).re
  let z := fun v => pair d.2.2.2 (vrow d.1 v);
  -(yval 1 ξ * x η + x ξ * yval 1 η) +
    2 * (z ξ * conj (z η)).re

def assemble (d : Input) : Mat 4 4 :=
  pull (Matrix.of fun i j => form d (Pi.single i 1) (Pi.single j 1))
    ((matCL 4 4).symm d.2.1)

lemma smooth [PhysicalAPI] {d : Input} (hu : d.1.u ≠ 0) (hw : d.1.w < 2) :
    ContDiffAt ℝ ∞ assemble d := by
  have hj : ContDiffAt ℝ ∞ (fun z : Input => (matCL 4 4).symm z.2.1) d :=
    (matCL 4 4).symm.contDiff.comp_contDiffAt _ contDiffAt_snd.fst
  have hv (v) : ContDiffAt ℝ ∞ (fun z : Input => vrow z.1 v) d :=
    (PhysicalAPI.cd_vrow hu hw v).comp d contDiffAt_fst
  have hg (ξ η) : ContDiffAt ℝ ∞ (fun z : Input => form z ξ η) d := by
    unfold form
    dsimp only
    ap_reg
  unfold assemble pull
  refine (hj.matrix_transpose.matrix_mul ?_).matrix_mul hj
  exact contDiffAt_matrix.mpr fun _ _ => hg _ _

def input (P : V 4 → Pt) (Y : V 4 → V 4) (f : Pt → State) (v : V 4) : Input :=
  (P v, fderiv ℝ Y v, coframe f (P v))

lemma assemble_eq [PhysicalAPI] {P : V 4 → Pt} {Y : V 4 → V 4} {f : Pt → State}
    {v : V 4} (hf : IsEquiv f) (he : event (P v) = Y v)
    (hu : (P v).u ≠ 0) (hw : (P v).w < 2) :
    Coord.pullback Y (cg 1 f) v = assemble (input P Y f v) := by
  rw [Coord.pullback, ← he, cg_event hu hw (l := 1) (fun _ _ => rfl) (hf _ hu)]
  rfl

lemma rich_metric [PhysicalAPI] (h : LiftOK k Y P z)
    (hδ : δ ≺ 1) {f g : Hy (Pt → State)} (m : Match (P z) k (scale z) δ f g) :
    Rich k δ (Coord.pullback Y (cg 1 f)) (Coord.pullback Y (cg 1 g)) z := by
  have c := scale_bound h.hx
  have i : Rich k δ (input P Y f) (input P Y g) z :=
    (Rich.plain c h.recenter h.src).prodMk
      ((Rich.plain c h.recenter h.jac).prodMk (rich_input h m) c) c
  obtain ⟨d, l⟩ := extractNear i.value.1
  obtain ⟨p, lp, hn, hw⟩ := h.unit
  obtain rfl := lp.unique l.fst
  refine (i.post_near c hδ l (smooth (ne_zero_of_qsq hn) hw)).congr ?_ ?_
  · filter_upwards [h.good, m.lequiv] with _ a b
    exact a.mono fun _ e => assemble_eq b e.1 (ne_zero_of_qsq e.2.2.1) e.2.2.2
  · filter_upwards [h.good, m.requiv] with _ a b
    exact a.mono fun _ e => assemble_eq b e.1 (ne_zero_of_qsq e.2.2.1) e.2.2.2

end Transfer

open Transfer

public theorem conversion [ModelTheory] [PhysicalAPI] : Handoff.Conversion where
  transfer {d} {k} {α} {m} {a} {s} {Y} {z} hd hα hm ha hz hx hj he ap := by
    obtain ⟨P, hp⟩ := Transfer.lift hz hx hj he
    obtain ⟨p, h, hn, _⟩ := hp.unit
    have hu : Ev (‖(P z).u‖ ∈ Icc (1 / 2 : ℝ) 2) :=
      hp.good.mono fun a => Ioo_subset_Icc_self (norm_qsq_one a.self_of_nhds.2.2.1)
    have nz := ne_zero_of_qsq hn
    have hv : Ev ((P z).v = Y z 0) :=
      hp.good.mono fun hq => congrFun hq.self_of_nhds.1 0
    have hw : Ev ((P z).w = x (Y z)) := by
      filter_upwards [hp.depth, he] with _ eq h using eq.trans h.eq_of_nhds.symm
    obtain ⟨hi, hb⟩ := matches_model h nz (scale_bound hp.hx) hα hm ha
      (pay hp.hx hp.depth _) (ap _ hv hw hu)
    have hd' : d ≲ 1 := .of_le (hd.mono fun h => h.1.le) (hd.mono fun h => h.2)
    have hδ : α * d ≺ 1 := by
      simpa only [mul_one] using hα.mul_bound hd' (.of_forall one_ne_zero)
    exact pack hp.hx (fun i => rich_metric hp hα (hi i)) (rich_metric hp hδ hb)
  bil_model m a {z} hz ξ η := by
    dsimp only
    let p := liftPt z
    have hu := liftPt_ne hz
    have he := event_liftPt hz
    have hw : p.w = x z := rfl
    have hn : n p.u = ang z := (ang_event hu hz).symm.trans (congrArg ang he)
    have hv (v) : vrow p v =
        quad (v 0 : ℂ) (dyad p.u (fderiv ℝ ang z v)) (conj (dyad p.u (fderiv ℝ ang z v)))
          (fderiv ℝ x z v) := by
      simpa only [he] using vrow_polar hu hz v
    have hd {r} (h : ang z ⬝ᵥ r = 0) (s) : r ⬝ᵥ s =
        (dyad p.u r * conj (dyad p.u s) + conj (dyad p.u r) * dyad p.u s).re := by
      rw [dyad_metric hu, hn, h, Complex.ofReal_zero, zero_mul, sub_zero, Complex.ofReal_re]
    have hJ := dot_cross_self a (ang z)
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [hd (ang_dot_fderiv hz ξ), hd (ang_dot_fderiv hz ξ), hd hJ, hd hJ]

    unfold cg
    rw [bil_gmat]
    unfold gval xval zval yval
    rw [hv, hv, model_x, model_z, axial_eq hu, hn, hw]
    rw [map_smul, LinearMap.smul_apply, dyad_smul]
    generalize dyad p.u (a ⨯₃ ang z) = j,
      dyad p.u (fderiv ℝ ang z ξ) = b, dyad p.u (fderiv ℝ ang z η) = c,
      fderiv ℝ x z ξ = w₁, fderiv ℝ x z η = w₂, x z = w, ξ 0 = t₁, η 0 = t₂
    apring

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.KP
