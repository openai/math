module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Beam.Lift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.Complex
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.Gaussian.Carrier
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Beam

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# The demodulated operator

Separate the double carrier derivative, the transport jet, and
the ordinary amplitude jet. After multiplying the operator by r
and using eikonal, the leading operator is transport plus the zeroth
order contribution of the shift in the principal part.

We want to use this to build the forced right inverse of `scaled`
on decaying amplitude jets. We will need two additional pieces
of information: labels for the phase, moving along characteristics
to first order, and a solver for the leading operator restricted to
the central ray. Here we check the lifting criterion from `Beam.Lift`,
assuming this information. `Spot.leading` prepares to give such
a solver by writing the exact form of that restricted operator,
including the divergence term responsible for half-density transport.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix Stabilization.Branching.Rig.Probe.Gaussian.BJ
open Stabilization.Branching

open _root_.Set _root_.Filter SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.WJ SmoothBranching.EAlg Stabilization.Branching.EAlg Stabilization.Branching.EAlg.Reduced
open SmoothBranching.Cyl SmoothBranching.Ultra SmoothBranching.Rig Stabilization.Branching.Rig SmoothBranching.Rig.Zoom Stabilization.Branching.Rig.Probe Stabilization.Branching.Rig.Probe.Gaussian
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open scoped SmoothBranching.FastInstances.Normed
open _root_.Matrix
open Complex (I)

variable {ι : Type} [Fintype ι]
local notation "H" => ι → ℂ
abbrev Op (ι : Type) := V 4 → LC ι ℝ

namespace Wave

-- As in Stab.Generic.Waves.March

private def evalL : LC ι ℝ →L[ℝ] Jet2 H →L[ℝ] H :=
  (LC.residL ι ℂ).comp (LinearMap.toContinuousLinearMap {
    toFun := LC.toComplex
    map_add' _ _ := Prod.ext rfl (Prod.ext
      (funext fun _ => Matrix.ext fun _ _ => Complex.ofReal_add ..)
      (Matrix.ext fun _ _ => Complex.ofReal_add ..))
    map_smul' _ _ := Prod.ext rfl (Prod.ext
      (funext fun _ => Matrix.ext fun _ _ => map_smul Complex.ofRealCLM ..)
      (Matrix.ext fun _ _ => map_smul Complex.ofRealCLM ..)) })

def eval (L : LC ι ℝ) (z : Jet2 H) : H := L.toComplex.resid z

theorem eval_zero (L : LC ι ℝ) : eval L 0 = 0 := map_zero (evalL L)

theorem eval_add (L : LC ι ℝ) (z w) : eval L (z+w) = eval L z + eval L w :=
  map_add (evalL L) z w

theorem eval_sub (L : LC ι ℝ) (z w) : eval L (z-w) = eval L z - eval L w :=
  map_sub (evalL L) z w

theorem eval_real (L : LC ι ℝ) (r : ℝ) (z) : eval L (r • z) = r • eval L z :=
  map_smul (evalL L) r z

theorem eval_sub_left (L N : LC ι ℝ) (z) : eval (L-N) z = eval L z - eval N z :=
  DFunLike.congr_fun (map_sub evalL L N) z

theorem eval_eq (L : LC ι ℝ) (z) : eval L z = L.toComplex.resid z := rfl

theorem eval_smul (L : LC ι ℝ) (c : ℂ) (z) :
    eval L (c • z) = c • eval L z :=
  LC.resid_smul ..

open SmoothBranching.Generic.Waves in
theorem run_eq (L : Op ι) {A : CF ι} {x : V 4} (ha : ContDiffAt ℝ 2 A x) :
    runC L A x = eval (L x) (j2 A x) := by
  funext i
  exact Complex.ext (congrFun (reV_emit L ha) i).symm (congrFun (imV_emit L ha) i).symm

theorem conj_eq (r : ℝ) (L : Op ι) {φ : V 4 → ℂ} {A : CF ι} {x : V 4}
    (h : ContDiffAt ℝ 2 φ x) (ha : ContDiffAt ℝ 2 A x) :
    conjugated r φ L A x = eval (L x) (diffJet r φ A x) := by
  have cd : ContDiffAt ℝ 2 (osc r φ A) x := (carrier_cd r h).smul ha
  change carrier _ _ _ • runC _ _ _ = _
  rw [run_eq _ cd, ← eval_smul]
  rfl

def grad (φ : V 4 → ℂ) (x : V 4) := (j1 φ x).2

def eik (a : Mat 4 4) (φ : V 4 → ℂ) (x : V 4) :=
  grad φ x ⬝ᵥ cx a *ᵥ grad φ x

theorem eik_sub (a b : Mat 4 4) (φ : V 4 → ℂ) (x : V 4) :
    eik (a - b) φ x = eik a φ x - eik b φ x := by
  have e : cx (a - b) = cx a - cx b := Matrix.ext fun _ _ => Complex.ofReal_sub ..
  unfold eik
  rw [e, sub_mulVec, dotProduct_sub]

theorem eik_smul (a : Mat 4 4) (φ : V 4 → ℂ) (c : ℝ) (x : V 4) :
    eik (c • a) φ x = c • eik a φ x := by
  have e : cx (c • a) = c • cx a := Matrix.ext fun _ _ => map_smul Complex.ofRealCLM ..
  rw [eik, e, smul_mulVec, dotProduct_smul]
  rfl

def transJet (φ : V 4 → ℂ) (A : CF ι) (x : V 4) : Jet2 H :=
  ((0, fun i => pd i φ x • A x), fun i j => nextHess φ A i j x)

def highJet (φ : V 4 → ℂ) (A : CF ι) (x : V 4) : Jet2 H :=
  (0, fun i j => pd i φ x • pd j φ x • A x)

theorem eval_high (L : LC ι ℝ) (φ : V 4 → ℂ) (A : CF ι) (x : V 4) :
    eval L (highJet φ A x) = -(eik L.a φ x • A x) := by
  simp only [eval_eq, LC.resid, highJet, LC.lower, Prod.snd_zero, Pi.zero_apply,
    Prod.fst_zero, mulVec_zero, Finset.sum_const_zero, add_zero, eik, mulVec, dotProduct,
    Finset.mul_sum, Finset.sum_smul]
  unfold boxJet
  simp only [← Complex.coe_smul, smul_smul]
  simp_rw [mul_left_comm (_ : ℂ) (pd _ φ x)]
  rfl

def scaled (r : ℝ) (φ : V 4 → ℂ) (L : Op ι) (A : CF ι) : CF ι :=
  r • conjugated r φ L A

section
variable {φ : V 4 → ℂ} {A B : CF ι} {x : V 4}

theorem diffJet_eq {r : ℝ} (hr : r ≠ 0) (h : ContDiffAt ℝ 2 φ x)
    (ha : ContDiffAt ℝ 2 A x) :
    r • diffJet r φ A x =
      I • transJet φ A x + r • j2 A x - r⁻¹ • highJet φ A x := by
  refine Prod.ext (Prod.ext ?_ (funext fun i => ?_)) (funext fun i => funext fun j => ?_)
  · simp [diffJet_zero, transJet, highJet, j2, j1]
  · change r • (diffJet r φ A x).1.2 i =
      I • pd i φ x • A x + r • pd i A x - r⁻¹ • 0
    rw [diffJet_first _ (h.differentiableAt (by decide)) (ha.differentiableAt (by decide)),
      smul_zero, sub_zero, smul_add, cancelI _ hr]
  · exact diffJet_second _ hr h ha i j

theorem split {r : ℝ} (hr : r ≠ 0) (L : Op ι) (h : ContDiffAt ℝ 2 φ x)
    (ha : ContDiffAt ℝ 2 A x) :
    scaled r φ L A x =
      I • eval (L x) (transJet φ A x) + r • eval (L x) (j2 A x) +
        r⁻¹ • eik (L x).a φ x • A x := by
  rw [scaled, Pi.smul_apply, conj_eq _ _ h ha, ← eval_real, diffJet_eq hr h ha,
    eval_sub, eval_add, eval_smul, eval_real, eval_real, eval_high, smul_neg, sub_neg_eq_add]

theorem trans_add (ha : DifferentiableAt ℝ A x) (hb : DifferentiableAt ℝ B x) :
    transJet φ (fun y => A y + B y) x = transJet φ A x + transJet φ B x := by
  simp only [transJet, nextHess, pd_fun_add ha hb, smul_add]
  refine Prod.ext (Prod.ext (zero_add _).symm rfl) (funext fun i => funext fun j => ?_)
  simp only [Prod.snd_add, Pi.add_apply]
  abel

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem j2_add {f g : V 4 → E} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    j2 (f + g) x = j2 f x + j2 g x :=
  Prod.ext (Prod.ext rfl (funext fun i =>
    pd_add (hf.differentiableAt (by decide)) (hg.differentiableAt (by decide))))
    (funext fun i => funext fun j => pds_add (l := [i,j]) hf hg)

theorem j2_smul (c : ℝ) (f : V 4 → E) : j2 (c • f) x = c • j2 f x :=
  Prod.ext (Prod.ext rfl (funext fun _ => pd_const_smul _))
    (funext fun i => funext fun j => pds_const_smul (l := [i,j]) _)

end

theorem scaled_add (r : ℝ) (L : Op ι) (h : ContDiffAt ℝ 2 φ x)
    (ha : ContDiffAt ℝ 2 A x) (hb : ContDiffAt ℝ 2 B x) :
    scaled r φ L (fun y => A y + B y) x = scaled r φ L A x + scaled r φ L B x := by
  have he := carrier_cd r h
  simp only [scaled, Pi.smul_apply]
  rw [conj_eq _ _ h (ha.add hb), conj_eq _ _ h ha, conj_eq _ _ h hb]
  simp only [diffJet, smul_add]
  erw [j2_add (he.smul ha) (he.smul hb), smul_add, eval_add, smul_add]
  rfl

theorem scaled_smul (r : ℝ) (L : Op ι) (h : ContDiffAt ℝ 2 φ x)
    (ha : ContDiffAt ℝ 2 A x) (c : ℝ) :
    scaled r φ L (fun y => c • A y) x = c • scaled r φ L A x := by
  have hc : ContDiffAt ℝ 2 (fun y => c • A y) x := ha.const_smul c
  simp only [scaled, Pi.smul_apply, conj_eq _ _ h hc, conj_eq _ _ h ha, diffJet,
    smul_comm _ c]
  erw [j2_smul c, smul_comm _ c, eval_real, smul_comm _ c]

end

/-! ### Leading operator -/

section

def lead (φ : V 4 → ℂ) (N : Op ι) (Δ : V 4 → Mat 4 4) (A : CF ι) (x : V 4) : H :=
  I • eval (N x) (transJet φ A x) + eik (Δ x) φ x • A x

def adv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    (v : Ix → ℂ) (A : V 4 → E) (x : V 4) : E :=
  ∑ i, v i • pd i A x

def lower (n : LC ι ℝ) (φ : V 4 → ℂ) (x : V 4) (u : H) : H :=
  boxJet n.a (hess φ x) • u + ∑ i, pd i φ x • ((cx (n.b i)) *ᵥ u)

variable (φ : V 4 → ℂ) (Δ : V 4 → Mat 4 4)

theorem eval_trans (n : LC ι ℝ) (hs : n.a.IsSymm) (A : CF ι) (x : V 4) :
    eval n (transJet φ A x) =
      -((2 : ℂ) • adv (cx n.a *ᵥ grad φ x) A x + lower n φ x (A x)) := by
  let g i j := (n.a i j : ℂ) • pd j φ x • pd i A x
  have e : adv (cx n.a *ᵥ grad φ x) A x = ∑ i, ∑ j, g i j := by
    simp only [adv, mulVec, dotProduct, Finset.sum_smul, mul_smul]
    rfl
  simp only [eval_eq, LC.resid, LC.lower, LC.toComplex, transJet, LC.a, LC.b,
    mulVec_zero, add_zero, mulVec_smul, lower, e, boxJet,
    nextHess, smul_add, Finset.sum_add_distrib, Finset.sum_smul]
  have e' : (∑ i, ∑ j, n.1 i j • pd i φ x • pd j A x) = ∑ i, ∑ j, g i j := by
    rw [Finset.sum_comm]
    simp only [g, Complex.coe_smul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      congrArg (· • _) (hs.apply i j)
  rw [e', two_smul ℂ]
  simp only [g, Complex.coe_smul, LC.a, smul_assoc, hess, cx]
  abel

theorem lower_smul (n : LC ι ℝ) (x) (c : ℂ) (u) :
    lower n φ x (c • u) = c • lower n φ x u := by
  simp only [lower, mulVec_smul, smul_comm _ c, ← Finset.smul_sum, smul_add]

variable {A B : CF ι} {w : V 4 → ℂ} {x : V 4}

theorem adv_product (v) (hw : DifferentiableAt ℝ w x) (ha : DifferentiableAt ℝ A x) :
    adv v (fun y => w y • A y) x =
      adv v w x • A x + w x • adv v A x := by
  simp only [adv, pd_csmul hw ha, smul_add, Finset.sum_add_distrib, Finset.smul_sum,
    Finset.sum_smul, smul_comm (w x), smul_assoc]

theorem lead_product (N : Op ι) (hs : (N x).a.IsSymm)
    (hw : DifferentiableAt ℝ w x) (ha : DifferentiableAt ℝ A x) :
    lead φ N Δ (fun y => w y • A y) x =
      w x • lead φ N Δ A x +
      (-2 * I * adv (cx (N x).a *ᵥ grad φ x) w x) • A x := by
  simp only [lead, eval_trans φ _ hs, lower_smul, adv_product _ hw ha]
  module

theorem lead_add (N : Op ι) (ha : DifferentiableAt ℝ A x) (hb : DifferentiableAt ℝ B x) :
    lead φ N Δ (fun y => A y + B y) x = lead φ N Δ A x + lead φ N Δ B x := by
  simp only [lead, trans_add ha hb, eval_add, smul_add]
  exact add_add_add_comm ..

theorem close_eq {r : ℝ} (hr : r ≠ 0) (N L : Op ι) (hp : ContDiffAt ℝ 2 φ x)
    (ha : ContDiffAt ℝ 2 A x) :
    r⁻¹ • (scaled r φ L A x - lead φ N Δ A x) =
      I • (r⁻¹ • eval (L x - N x) (transJet φ A x)) +
      eval (L x) (j2 A x) +
      r⁻¹ ^ 2 • ((eik (N x).a φ x +
        eik ((L x).a - (N x).a - r • Δ x) φ x) • A x) := by
  rw [split hr L hp ha, lead, eval_sub_left,
    eik_sub, eik_sub, eik_smul]
  have hc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  simp only [← Complex.coe_smul, Complex.ofReal_inv, Complex.ofReal_pow]
  match_scalars <;> field_simp
  ring

end
end Wave

/-! ### Model hypotheses -/

section
variable [Zoom] [Depth]

def advected (b : BackgroundE) (φ w : V 4 → ℂ) (x : V 4) : ℂ :=
  Wave.adv (b.velocity φ x) w x

def Along (l : Hy Lane) (f : Hy (V 4 → ℂ)) : Prop :=
  Ev (∀ t ∈ l.interval,
    f (l.z t) = 0 ∧ ∀ i : Fin 3, pd i.succ f (l.z t) = 0)

structure Labeled (b : Hy BackgroundE) (l : Hy Lane) (φ : Hy (V 4 → ℂ)) (w : Hy Labels) : Prop
    extends Phase b l φ where
  eik {x : Hy (V 4)} : Ev (x ∈ l.tube r) → NullJet (fun y => Wave.eik (b.a y) φ y) x
  labels : Regular l w
  moving (j) : Along l (advected b φ (w j))

/-- Reference N, actual L. L has leading operator `lead φ N Δ`. -/
structure Model (b : Hy BackgroundE) (l : Hy Lane) (N L : Hy (Op ι)) (Δ : Hy (V 4 → Mat 4 4)) :
    Prop where
  ref_eq : Ev (∀ x ∈ l.tube r, (N x).a = b.a x)
  base : OnTube l 1 N
  close : OnTube l r (L - N)
  principal : OnTube l (r^2) (fun x => (L x).a - b.a x - r • Δ x)
  leading : OnTube l 1 Δ

end

/-! ### Jet estimates -/

namespace Wave

variable [Zoom]

variable {φ : Hy (V 4 → ℂ)} {x : Hy (V 4)} {u v : Hy ℝ}

lemma grad_jet (hp : AllJetAt subp 1 φ x) : AllJetAt subp 1 (grad φ) x :=
  .pi fun i => hp.pd i

lemma eik_jet (hp : AllJetAt subp 1 φ x) {a : Hy (V 4 → Mat 4 4)}
    (ha : AllJetAt subp u a x) : AllJetAt subp u (fun y => eik (a y) φ y) x := by
  unfold eik
  bjet [ha, grad_jet hp]

lemma trans_jet (hp : AllJetAt subp 1 φ x) {A : Hy (CF ι)}
    (ha : AllJetAt subp u A x) : AllJetAt subp u (transJet φ A) x := by
  refine .prodMk (.prodMk .zero (.pi fun i => ?_))
    (.pi fun i => .pi fun j => nextHess_jet hp ha i j)
  bjet [hp.pd i, ha]

lemma eval_jet {N : Hy (Op ι)} {z : Hy (V 4 → Jet2 H)}
    (hn : AllJetAt subp u N x) (hz : AllJetAt subp v z x) :
    AllJetAt subp (u*v) (fun y => eval (N y) (z y)) x :=
  AllJetAt.bilinear (F := LC ι ℝ) (G := Jet2 H) («H» := H) (f := N) (g := z)
    (evalL (ι := ι)) hn hz

lemma j2_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Hy (V 4 → E)}
    (hf : AllJetAt subp u f x) : AllJetAt subp u (j2 f) x :=
  .prodMk (.prodMk hf (.pi fun i => hf.pd i)) (.pi fun i => .pi fun j => (hf.pd j).pd i)

end Wave

namespace Wave

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : V 4 → E} {x : V 4}

lemma j2_congr (h : f =ᶠ[𝓝 x] g) : j2 f x = j2 g x :=
  Prod.ext (Prod.ext h.eq_of_nhds (funext fun _ => h.pd_eq))
    (funext fun _ => funext fun j => (h.pd j).pd_eq)

lemma j2_zero : j2 (fun _ => (0 : E)) x = 0 := by
  simpa using! j2_smul (x := x) (0:ℝ) (fun _ => (0 : E))

end
lemma trans_zero {A : CF ι} {x : V 4} (h : A =ᶠ[𝓝 x] fun _ => 0) (φ : V 4 → ℂ) :
    transJet φ A x = 0 := by
  simp only [transJet, nextHess, h.eq_of_nhds, h.pd_eq, pd_const, smul_zero, add_zero]
  rfl

lemma lead_zero {A : CF ι} {x : V 4} (h : A =ᶠ[𝓝 x] fun _ => 0)
    (φ : V 4 → ℂ) (N : Op ι) (Δ : V 4 → Mat 4 4) : lead φ N Δ A x = 0 := by
  rw [lead, trans_zero h, h.eq_of_nhds, eval_zero, smul_zero, smul_zero, zero_add]

lemma scaled_zero (r : ℝ) {φ : V 4 → ℂ} {A : CF ι} {x : V 4}
    (hp : ContDiffAt ℝ 2 φ x) (ha : A =ᶠ[𝓝 x] fun _ => 0) (L : Op ι) :
    scaled r φ L A x = 0 := by
  have h : (fun y => carrier r φ y • A y) =ᶠ[𝓝 x] fun _ => 0 :=
    ha.mono fun _ e => by simp [e]
  rw [scaled, Pi.smul_apply, conj_eq _ _ hp (contDiffAt_const.congr_of_eventuallyEq ha)]
  have e : diffJet r φ A x = 0 := by
    rw [diffJet, j2_congr h, j2_zero, smul_zero]
  rw [e, eval_zero, smul_zero]

end Wave

open Wave

section
variable [Zoom] [Depth] [Early] [Slow]
  {b : Hy BackgroundE} {l : Hy Lane} {φ : Hy (V 4 → ℂ)} {w : Hy Labels}
  {N L : Hy (Op ι)} {Δ : Hy (V 4 → Mat 4 4)}

namespace Model

variable (h : Base b l) (p : Labeled b l φ w) (m : Model b l N L Δ)
  {A : Hy (CF ι)} {x : Hy (V 4)} {u : Hy ℝ}
include m

lemma slow : OnTube l 1 L := by
  intro x hx
  simpa using ((m.close hx).mono (by tempoR [])).add (m.base hx)

include p

omit [Zoom.Early] [Zoom.Slow] in
lemma lead_jet (hx : Ev (x ∈ l.tube r)) (ha : AllJetAt subp u A x) :
    AllJetAt subp u (lead φ N Δ A) x := by
  unfold lead
  bjet [eval_jet (m.base hx) (trans_jet (p.slow hx) ha),
    eik_jet (p.slow hx) (m.leading hx), ha]

include h

lemma error (hx : Ev (x ∈ l.tube r)) (ha : AllJetAt subp u A x) :
    AllJetAt subp u (fun x => r⁻¹ • (scaled r φ L A x - lead φ N Δ A x)) x := by
  have j := p.slow hx
  have e := (p.eik hx 2).add (eik_jet j (m.principal hx))
  have v : AllJetAt subp u (fun x =>
      I • (r⁻¹ • eval (L x - N x) (transJet φ A x)) +
      eval (L x) (j2 A x) +
      r⁻¹ ^ 2 • ((Wave.eik (b.a x) φ x +
        Wave.eik ((L x).a - b.a x - r • Δ x) φ x) • A x)) x := by
    have c : AllJetAt subp r (fun y => L y - N y) x := m.close hx
    bjet [eval_jet c (trans_jet j ha), eval_jet (m.slow hx) (j2_jet ha), e, ha, r_pos]
  refine v.congr ?_
  filter_upwards [hx, h.isOpen, m.ref_eq, r_pos, (ha 2).cd, (j 2).cd] with i hx op eq rp ha hp
  norm_cast at ha hp
  filter_upwards [op.mem_nhds hx, ha.eventually (by decide), hp.eventually (by decide)]
    with y hy ha hp
  rw [close_eq _ _ rp.ne' _ _ hp ha, eq y hy]

lemma difference (hx : Ev (x ∈ l.tube r)) (ha : AllJetAt subp u A x) :
    AllJetAt subp (r*u) (fun x => scaled r φ L A x - lead φ N Δ A x) x := by
  refine ((m.error h p hx ha).const_smul (Budget.Bound.refl r)).congr ?_
  filter_upwards [r_pos] with i rp using .of_forall fun _ => (smul_inv_smul₀ rp.ne' _).symm

lemma scaled_jet (hx : Ev (x ∈ l.tube r)) (ha : AllJetAt subp u A x) :
    AllJetAt subp u (scaled r φ L A) x := by
  simpa only [sub_add_cancel] using
    ((m.difference h p hx ha).mono (by tempoR [])).add (m.lead_jet p hx ha)

lemma perturbs (s : Hy Mute) :
    Lift.Perturbs l s (lead φ N Δ) (scaled r φ L) where
  add hf hg := by
    filter_upwards [hf.cd 2, hg.cd 2, p.slow.cd 2] with i f g hp x hx
    norm_cast at f g hp
    rw [scaled_add _ _ (hp _ hx) (f _ hx) ((g _ hx).const_smul r),
      scaled_smul _ _ (hp _ hx) (g _ hx)]
  close hf := by
    refine ⟨fun _ hx => m.error h p hx (hf.decay hx), ?_⟩
    filter_upwards [hf.germ h.isOpen, p.slow.cd 2] with i germ hp x hx hs
    norm_cast at hp
    rw [scaled_zero _ (hp _ hx) (germ _ hx hs), lead_zero (germ _ hx hs), sub_zero, smul_zero]

end Model

omit [Zoom.Slow] in
lemma Along.const_mul {f : Hy (V 4 → ℂ)} (ha : Along l f) (c : ℂ) (h : Base b l)
    (hf : OnTube l 1 f) : Along l (fun x => c * f x) := by
  filter_upwards [ha, hf.cd 1, h.center] with i along hf cen t ht
  refine ⟨by rw [(along t ht).1, mul_zero], fun j => ?_⟩
  have d := (hf _ (cen t ht)).differentiableAt (by simp)
  rw [pd, fderiv_const_mul d]
  change c * pd j.succ f _ = _
  rw [(along t ht).2, mul_zero]

omit [Zoom.Slow] in
lemma Phase.advected_jet (p : Phase b l φ) (h : Base b l) {f : Hy (V 4 → ℂ)}
    (hf : OnTube l 1 f) :
    OnTube l 1 (advected b φ f) := by
  intro x hx
  unfold advected adv
  refine .sum fun i _ => ?_
  bjet [h.velocity p hx, (hf hx).pd i]

namespace Model

def Center (l : Hy Lane) (φ : Hy (V 4 → ℂ)) (N : Hy (Op ι)) (Δ : Hy (V 4 → Mat 4 4))
    (s : Hy Mute) : Prop :=
  ∀ ⦃f : Hy (CF ι)⦄, Fades l s f →
    ∃ A : Hy (CF ι), Fades l s A ∧ Ev (∀ t ∈ l.interval, lead φ N Δ A (l.z t) = f (l.z t))

variable (h : Base b l) (p : Labeled b l φ w) (m : Model b l N L Δ)
  {s : Hy Mute}
include h p m

omit [Zoom.Slow] in
lemma ready (hcen : Center l φ N Δ s) :
    Lift.Ready l s w (fun j x => -2 * I * advected b φ (w j) x) (lead φ N Δ) where
  labels := p.labels
  maps hf :=
    ⟨fun _ hx => m.lead_jet p hx (hf.decay hx),
      (hf.germ h.isOpen).mono fun g x hx hs => lead_zero (g _ hx hs) ..⟩
  add hf hg := by
    filter_upwards [hf.cd 1, hg.cd 1] with i f g x hx using lead_add _ _ _
      ((f _ hx).differentiableAt (by simp)) ((g _ hx).differentiableAt (by simp))
  comm hf j := by
    filter_upwards [hf.cd 1, (p.labels.slow j).cd 1, m.ref_eq] with i f hw eq x hx
    rw [lead_product _ _ _ (by rw [eq _ hx]; exact psym_sym _)
      ((hw _ hx).differentiableAt (by simp)) ((f _ hx).differentiableAt (by simp)),
      eq _ hx]
    rfl
  slow j x hx := by bjet [p.advected_jet h (p.labels.slow j) hx]
  moving j := (p.moving j).const_mul _ h (p.advected_jet h (p.labels.slow j))
  center hf := hcen hf

/-- For the model inversion it suffices to invert leading transport
on the central ray. -/
lemma solve (hcen : Center l φ N Δ s) {f : Hy (CF ι)} (hf : Fades l s f) :
    ∃ A : Hy (CF ι), Fades l s A ∧ ∀ x : Hy (V 4), Ev (x ∈ l.tube r) →
      NullJet (fun y => scaled r φ L A y - f y) x :=
  Lift.solve h (m.ready h p hcen) (m.perturbs h p s) hf

end Model

end

/-! ### On the ray -/

def BackgroundE.rate [DecidableEq ι] (b : BackgroundE) (l : Lane)
    (N : Op ι) (t : ℝ) : Matrix ι ι ℝ :=
  LC.rate (b.a (l.z t)) (rayDiv (b.jet (l.z t))) (N (l.z t)).b (l.ξ t)

def BackgroundE.drive (b : BackgroundE) (l : Lane) (t : ℝ) : ℂ :=
  I / (2 * b.q l t)

structure Spot (b : BackgroundE) (l : Lane) (φ : V 4 → ℂ) (t : ℝ) : Prop
    extends BackgroundE.Ray b l t where
  cd : ContDiffAt ℝ 2 φ (l.z t)
  ud : DifferentiableAt ℝ b.u (l.z t)
  grad (i) : pd i φ (l.z t) = l.ξ t i

namespace Spot

variable {b : BackgroundE} {l : Lane} {φ : V 4 → ℂ} {t : ℝ}
  (s : Spot b l φ t)
include s

local notation "x" => l.z t
local notation "ξ" => l.ξ t
local notation "q" => b.q l t

lemma ne : q ≠ 0 := s.null.time

lemma neC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr s.ne

lemma velocity (i) : b.velocity φ x i = (b.a x *ᵥ ξ) i := by
  change (cx _ *ᵥ (fun j => pd j φ x)) i = _
  simp only [cx, mulVec, dotProduct, Matrix.map_apply, s.grad, Complex.ofReal_sum,
    Complex.ofReal_mul]

lemma q_eq : b.velocity φ x 0 = q := s.velocity 0

lemma path : b.a x *ᵥ ξ = q • deriv l.z t := by
  rw [s.pos.deriv, BackgroundE.q, BackgroundE.a, psym_mulVec, Pi.smul_apply,
    smul_eq_mul, mul_smul, rayVel, smul_inv_smul₀ s.null.q]

lemma adv_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] {f : V 4 → E} (hf : DifferentiableAt ℝ f x) :
    adv (b.velocity φ x) f x = q • deriv (f ∘ l.z) t := by
  have d := (hf.hasFDerivAt.comp_hasDerivAt t s.pos.differentiableAt.hasDerivAt).deriv
  rw [d, ← map_smul, ← s.path, fderiv_apply_eq_sum_pd]
  apply Finset.sum_congr rfl
  intro i _
  rw [s.velocity]
  exact IsScalarTower.algebraMap_smul ℂ ((b.a x *ᵥ ξ) i) (pd i f x)

lemma pd_a (i) : pd i b.a x = rayDA (b.jet x) i :=
  pd_fun_comp ((psym_cd contDiffAt_id s.null.good).differentiableAt one_ne_zero) s.ud

lemma daR : DifferentiableAt ℝ b.a x :=
  ((psym_cd contDiffAt_id s.null.good).differentiableAt one_ne_zero).comp x s.ud

lemma da : DifferentiableAt ℝ (fun y => cx (b.a y)) x :=
  cxL.differentiableAt.comp x s.daR

lemma dg : DifferentiableAt ℝ (Wave.grad φ) x :=
  differentiableAt_pi.mpr fun i => (s.cd.pd i (m := 1) le_rfl).differentiableAt one_ne_zero

lemma dv : DifferentiableAt ℝ (b.velocity φ) x :=
  (Micro.cmatVecL.differentiableAt.comp x s.da).clm_apply s.dg

lemma div :
    b.divergence φ x =
      ((rayDiv (b.jet x) ⬝ᵥ ξ : ℝ) : ℂ) + boxJet (b.a x) (hess φ x) := by
  have dv (i) :
      pd i (b.velocity φ) x =
        cx (rayDA (b.jet x) i) *ᵥ Wave.grad φ x + cx (b.a x) *ᵥ hess φ x i := by
    have j : pd i (Wave.grad φ) x = hess φ x i := funext fun k => (pd_apply s.dg k).symm
    have a : pd i (fun y => cx (b.a y)) x = cx (rayDA (b.jet x) i) :=
      (pd_clm_comp cxL s.daR).trans (congrArg cx (s.pd_a i))
    rw [← j, ← a]
    exact pd_bilinear Micro.cmatVecL s.da s.dg
  have g (i) : Wave.grad φ x i = ξ i := s.grad i
  simp only [BackgroundE.divergence, dv, mulVec, dotProduct, cx, Matrix.map_apply, Pi.add_apply,
    g, Finset.sum_add_distrib, rayDiv, Finset.sum_mul, Complex.ofReal_sum, Complex.ofReal_mul,
    boxJet, Complex.real_smul]
  rw [Finset.sum_comm]

lemma eik_ray (a : Mat 4 4) : Wave.eik a φ x = bil a ξ ξ := by
  have g (i) : Wave.grad φ x i = ξ i := s.grad i
  simp only [Wave.eik, cx, bil, mulVec, dotProduct, Matrix.map_apply,
    Complex.ofReal_sum, Complex.ofReal_mul, g]

variable [DecidableEq ι]

lemma drift (N : Op ι) (href : (N x).a = b.a x) (u : H) :
    lower (N x) φ x u =
      b.divergence φ x • u - (2 * (q : ℂ)) • (cx (b.rate l N t) *ᵥ u) := by
  have e : cx (b.rate l N t) = ((2 * (q : ℂ))⁻¹) •
      (((rayDiv (b.jet x) ⬝ᵥ ξ : ℝ) : ℂ) • 1 - ∑ i, (ξ i : ℂ) • cx ((N x).b i)) := by
    simp only [BackgroundE.rate, LC.rate, cx_smul, cx_sub, cx_one, cx_sum,
      Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]; rfl
  rw [e, smul_mulVec, smul_inv_smul₀ (mul_ne_zero two_ne_zero s.neC), sub_mulVec,
    smul_mulVec, one_mulVec, sum_mulVec, s.div, add_smul, add_sub_sub_cancel]
  simp only [smul_mulVec, lower, s.grad, href]

theorem leading {A : CF ι} (ha : DifferentiableAt ℝ A x)
    (N : Op ι) (href : (N x).a = b.a x) (Δ : V 4 → Mat 4 4) :
    b.drive l t • lead φ N Δ A x =
      deriv (A ∘ l.z) t - (cx (b.rate l N t) *ᵥ A x + b.scalar l φ Δ t • A x) := by
  have hs : (N x).a.IsSymm := href.symm ▸ psym_sym _
  have ev : cx (b.a x) *ᵥ Wave.grad φ x = b.velocity φ x := rfl
  rw [lead, eval_trans _ _ hs, s.drift _ href, href, ev, s.adv_eq ha, s.eik_ray,
    BackgroundE.scalar, BackgroundE.divRate, BackgroundE.drive, BackgroundE.Y]
  rw [smul_add, smul_smul, div_mul_eq_mul_div, Complex.I_mul_I, smul_neg]
  push_cast
  simp only [← Complex.coe_smul]
  have hn := s.neC
  match_scalars <;> field_simp
  ring

lemma drive_ne : b.drive l t ≠ 0 :=
  div_ne_zero Complex.I_ne_zero (mul_ne_zero two_ne_zero s.neC)

end Spot

lemma Phase.spot [Zoom] [Depth] [Early] [Slow] {b : Hy BackgroundE} {l : Hy Lane}
    {φ : Hy (V 4 → ℂ)} (p : Phase b l φ) (h : Base b l) :
    Ev (∀ t ∈ l.interval, Spot b l φ t) := by
  filter_upwards [p.ray, h.ray, h.center, p.slow.cd 2, h.u.cd 1] with i g ray cen hp hu t ht
  exact ⟨ray t ht, hp _ (cen _ ht), (hu _ (cen _ ht)).differentiableAt (by simp), (g t ht).2⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Beam
