module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Factory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.FloquetAPI

/-!
# Linear response of alignment, in precomposition coordinates

We follow the precomposition calculation V.F1; here it is useful
to organize it using **relative** position and momentum, comparing
the perturbed chart with the unperturbed one.

At a slot s with velocity u, for variation w with velocity v:

* The spatial chart variation in precomposition coordinates is
  z = pre s w. Its derivative along the slot motion will be called
  `preDot`. We can compute its spatial vector field from the change
  in slot velocity compared to that incurred by moving in direction z
  in the unperturbed chart (`Slot.OK.DX_mul_preDot`).
* On the profile, write this vector field as (R,Y). The variation
  of the profile's conormal, *relative to the unperturbed chart*,
  has angular slope variation −grad R.

We then feed this variation through the two alignment observables:
scalar Hamiltonian and angular velocity. We also allow varying the
metric g itself by k. `Test` collects data for such a variation.

* Look at a fixed time. `response θ` is the derivative of the
  observables in the fixed chart as the metric and the phase are varied
  (as above) at angular coordinate θ.
* Since the field arranges alignment, this is related to the variation
  of chart velocity, up to errors of high angular order:
  see `Test.response_jet`.

The next file uses weights/vanishing orders to read off explicit
triangular row laws.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame

set_option autoImplicit false

@[expose] public section

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter Bichar
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed
sb_fix_matrix

variable {a : ℕ}

def line {E : Type*} [Add E] [SMul ℝ E] (x v : E) (s : ℝ) := x + s • v

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x v : E)

@[simp] lemma line_zero : line x v 0 = x := by simp [line]
lemma hd_line : HasDerivAt (line x v) v 0 := by
  simpa only [one_smul] using! ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x

lemma cd_line {k : ℕ∞ω} : ContDiff ℝ k (line x v) :=
  contDiff_const.add (contDiff_id.smul contDiff_const)

end

namespace Slot

def preDot (s w u v : Slot a) : Slot a :=
  fderiv ℝ (fun p => p.1.pre p.2) (s, w) (u, v)

lemma hd_pre {s w : ℝ → Slot a} {u v : Slot a} {t : ℝ}
    (ho : (s t).OK) (ha : 1 ≤ a) (hs : HasDerivAt s u t) (hw : HasDerivAt w v t) :
    HasDerivAt (fun x => (s x).pre (w x)) ((s t).preDot (w t) u v) t := by
  have h : DifferentiableAt ℝ (fun p => p.1.pre p.2) (s t, w t) :=
    cdDiff (cd_pre (b := Prod.fst) (v := Prod.snd) (z := (s t, w t)) ha
      contDiffAt_fst contDiffAt_snd ho)
  have d := along h (hs.prodMk hw) rfl
  exact d

lemma lin_DX (x : V 3) : IsLinearMap ℝ (fun s : Slot a => s.DX x) := by
  constructor
  · intro s u
    have h : (s + u).X = s.X + u.X := funext fun y => (lin_X y).map_add ..
    rw [DX, h]
    ext i j
    rw [jacmat, Matrix.of_apply, pd_add (s.diff_X x) (u.diff_X x)]
    rfl
  · intro c s
    have h : (c • s).X = c • s.X := funext fun y => (lin_X y).map_smul ..
    rw [DX, h]
    ext i j
    rw [jacmat, Matrix.of_apply, pd_const_smul]
    rfl

variable {s : Slot a}

lemma OK.DX_mul_preDot (hs : s.OK) (ha : 1 ≤ a) (w u v : Slot a) (x : V 3) :
    s.DX x *ᵥ (s.preDot w u v).X x = v.X x - u.DX x *ᵥ (s.pre w).X x := by
  have ho : (line s u 0).OK := by rw [line_zero]; exact hs
  have hz := hd_pre ho ha (hd_line s u) (hd_line w v)
  have hd := (lin_hasDerivAt (lin_DX x) (hd_line s u)).matrix_mulVec
    (lin_hasDerivAt (lin_X x) hz)
  rw [line_zero, line_zero] at hd
  rw [eq_sub_iff_add_eq, add_comm]
  apply hd.unique
  apply (lin_hasDerivAt (lin_X x) (hd_line w v)).congr_of_eventuallyEq
  filter_upwards [(hd_line s u).continuousAt.eventually ho.eventually] with y hy
  exact hy.DX_mul_pre ha _ x

/-! ## Relative chart and slope derivative -/

/-- Profile of another slot in our coordinates. -/
def rel (s b : Slot a) (θ : V 2) : V 3 := s.inv (b.profile θ)

/-- Profile conormal in our coordinates, normalized. -/
def relP (s b : Slot a) (θ : V 2) : V 3 :=
  s.c⁻¹ • ((s.DX (s.rel b θ))ᵀ *ᵥ b.conormal θ)

namespace OK
variable (hs : s.OK) (b : Slot a)
include hs

lemma X_rel (θ : V 2) : s.X (s.rel b θ) = b.profile θ :=
  hs.X_inv _

lemma rel_self (θ : V 2) : s.rel s θ = tx 0 θ := by
  rw [rel, profile_eq, hs.inv_X]

lemma relP_v (θ : V 2) : s.relP b θ 0 = 1 := by
  rw [← dotProduct_single_one (v := s.relP b θ), relP, smul_dotProduct, dot_move,
    ← tx_single_zero, DX_mulVec]
  simp [dot_tx, conormal, hs.c_pos.ne']

lemma relP_ne (θ : V 2) : s.relP b θ ≠ 0 :=
  fun e => one_ne_zero ((hs.relP_v b θ).symm.trans (congrFun e 0))

lemma relP_self (θ : V 2) : s.relP s θ = tx 1 0 := by
  rw [relP, hs.rel_self, ← Matrix.mulVec_smul]
  have h := hs.mulVec_normal (tx 0 θ)
  rw [sp_tx, ← tx_single_zero] at h
  exact h

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : E} {c : E → Slot a} {θ : E → V 2} {n : ℕ∞ω}
  (hc : ContDiffAt ℝ n c p) (ht : ContDiffAt ℝ n θ p)
include hc ht

lemma cd_rel : ContDiffAt ℝ n (fun x => s.rel (c x) (θ x)) p :=
  hs.contDiff_inv.contDiffAt.comp p (cd_profile hc ht)

lemma cd_relP (ho : (c p).OK) : ContDiffAt ℝ n (fun x => s.relP (c x) (θ x)) p :=
  (contDiffAt_const (c := s.c⁻¹)).smul
    ((cd_DX (contDiffAt_const (c := s)) (hs.cd_rel hc ht)).matrix_transpose.matrix_mulVec
      ((contDiffAt_const (c := 1)).tx (cd_q hc ht ho)))

end

lemma relP_tangent (ho : b.OK) (θ : V 2) (i : Fin 2) :
    s.relP b θ ⬝ᵥ pd i (s.rel b) θ = 0 := by
  have hd : DifferentiableAt ℝ (s.rel b) θ := cdDiff (hs.cd_rel contDiffAt_const contDiffAt_id)
  have e : s.X ∘ s.rel b = b.profile := funext (hs.X_rel b)
  rw [relP, smul_dotProduct, dot_move, DX, jacmat_mulVec,
    ← pd_comp (s.diff_X _) hd, e, pd, fderiv_profile, ho.fderiv_P,
    dot_tx, conormal, tx_zero, sp_tx, one_mul, neg_add_cancel, smul_zero]

variable (ha : 1 ≤ a) (w : Slot a)
include ha

lemma hd_rel (θ : V 2) :
    HasDerivAt (fun x => s.rel (line s w x) θ) ((s.pre w).profile θ) 0 := by
  have hd := lin_hasDerivAt (lin_profile θ) (hd_line s w)
  have ht := along (hs.diff_inv _) hd rfl
  rw [line_zero, profile_eq, ← jacmat_mulVec, hs.jac_inv, profile_eq, ← hs.pre_X ha] at ht
  rw [profile_eq]
  exact ht

lemma hd_relP (θ : V 2) :
    HasDerivAt (fun x => s.relP (line s w x) θ)
      (tx 0 (-grad (s.pre w).P θ)) 0 := by
  have hv : Vary 1 (fun p => s.rel p.1 p.2) (line s w) 0 (s.pre w).profile θ :=
    ⟨hs.cd_rel contDiffAt_fst contDiffAt_snd, (hd_line s w).differentiableAt,
      .of_forall (hs.hd_rel ha w)⟩
  have ho : (line s w 0).OK := by rw [line_zero]; exact hs
  let v := deriv (fun x => s.relP (line s w x) θ) 0
  have hd : HasDerivAt (fun x => s.relP (line s w x) θ) v 0 :=
    (cdDiff (hs.cd_relP (cd_line s w).contDiffAt contDiffAt_const ho)).hasDerivAt
  suffices v = tx 0 (-grad (s.pre w).P θ) from this ▸ hd
  funext i; cases i using Fin.cases with
  | zero =>
      exact (hasDerivAt_pi.mp hd 0).unique ((hasDerivAt_const ..).congr_of_eventuallyEq
        (.of_forall fun _ => hs.relP_v _ θ))
  | succ i =>
      have h := (hd.dotProduct (hv.hd_pd i)).unique ((hasDerivAt_const _ 0).congr_of_eventuallyEq
        (((hd_line s w).continuousAt.eventually ho.eventually).mono
          fun _ hx => hs.relP_tangent _ hx θ i))
      have he : pd i (s.rel s) θ = Pi.single i.succ 1 := by
        rw [funext hs.rel_self]
        change pd i (fun y => tx 0 (id y)) θ = _
        rw [pd_tx (differentiableAt_const _) differentiableAt_id,
          pd_const, pd_id, tx_single_succ]
      rw [line_zero, hs.relP_self, he, dotProduct_single_one,
        tx_single_zero, single_one_dotProduct, pd, fderiv_profile, tx_zero] at h
      exact eq_neg_of_add_eq_zero_left h

end OK
end Slot

/-- Hamiltonian and angular velocity at momentum p. -/
def observe (G : Mat 4 4) (p : V 3) := (ham G p, sp (Bichar.vel G p))

namespace Slot.OK

variable {s : Slot a} (hs : s.OK) (u : Slot a) {b : Slot a}
  (d : Slot a) {g : Met} {t : ℝ} (θ : V 2)
include hs

/-- Observable in the fixed chart equals profile residual plus chart
velocity difference, in relative coordinates. -/
lemma relative (hb : b.OK) (hg : Sliced (g (b.site t θ))) :
    let x := s.rel b θ
    let e := d.profile θ - u.X x
    observe (s.metric u g t x) (s.relP b θ) =
      (s.c⁻¹ * (b.err d g t θ + b.conormal θ ⬝ᵥ e),
       s.A⁻¹ *ᵥ (b.A *ᵥ b.drift d g t θ + sp e)) := by
  intro x e
  have ez : tx t (s.X x) = b.site t θ := by rw [hs.X_rel]; rfl
  have hz : Sliced (g (tx t (s.X x))) := by rwa [ez]
  have ep : b.err d g t θ =
      ham (g (b.site t θ)) (b.conormal θ) - b.conormal θ ⬝ᵥ d.profile θ := by
    rw [profile, dot_tx, conormal, tx_zero, sp_tx, one_mul, add_comm, ← sub_sub]
    rfl
  have hc := inv_pos.mpr hs.c_pos
  rw [observe, relP, ham_smul _ _ hc.le, vel_smul _ _ hc]
  congr 1
  · rw [hs.ham_map _ hz, ez, ep]
    dsimp only [e]
    rw [dotProduct_sub, ← add_sub_assoc, sub_add_cancel]
  · have hn : (s.DX x)ᵀ *ᵥ b.conormal θ ≠ 0 := by
      intro hf
      apply hs.relP_ne b θ
      rw [relP, hf, smul_zero]
    have h := congrArg sp (hs.tang_map u hz (b.conormal_ne θ) hn)
    rw [Xjet_mulVec, sp_tx, tang_time, one_smul, sp_tang, sp_tang, ez, DX_mulVec] at h
    have eq : b.G g t θ = sp (Bichar.vel (g (b.site t θ)) (b.conormal θ)) := rfl
    dsimp only [e]
    rw [hb.mul_drift, sp_sub, profile, sp_tx, ← add_sub_assoc, sub_add_cancel, eq, ← h,
      sp_add, sp_tx, add_sub_cancel_left, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hs.unit_det, Matrix.one_mulVec]

end Slot.OK

section
variable {E F B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  {p : ℝ → E} {t : ℝ} {n m : ℕ}

lemma Vary.jet {φ ψ : E × V m → F} {v w : V m → F}
    (hv : Vary n φ p t v 0) (hw : Vary n ψ p t w 0)
    (he : ∀ᶠ x in 𝓝 t, EqJet n (fun y => φ (p x, y)) (fun y => ψ (p x, y)) 0) :
    EqJet n v w 0 := by
  refine EqJet.of_coeff_eq hv.cd_velocity hw.cd_velocity fun s hs => ?_
  exact (hv.hd_coeff hs).unique ((hw.hd_coeff hs).congr_of_eventuallyEq
    (he.mono fun _ h => h.coeff_eq hs))

lemma Vary.fst {φ : E × V m → F × B} {v : V m → F × B}
    (h : Vary n φ p t v 0) :
    Vary n (fun x => (φ x).1) p t (fun y => (v y).1) 0 :=
  ⟨h.cd.fst, h.path, h.deriv.mono fun _ hy => d_fst hy⟩

lemma Vary.snd {φ : E × V m → F × B} {v : V m → F × B}
    (h : Vary n φ p t v 0) :
    Vary n (fun x => (φ x).2) p t (fun y => (v y).2) 0 :=
  ⟨h.cd.snd, h.path, h.deriv.mono fun _ hy => d_snd hy⟩
end

lemma finite_order (n : ℕ) : (n : ℕ∞ω) ≠ ∞ := by simp

lemma Rates.Valid.one_le {r : Rates} (h : r.Valid a) : 1 ≤ a := le_trans (by decide) h.large
lemma Rates.Valid.two_le {r : Rates} (h : r.Valid a) : 2 ≤ a := le_trans (by decide) h.large

/-- Test data. Variation of a regular frame input at fixed rates. -/
structure Test (a : ℕ) where
  r : Rates
  t : ℝ
  s : Slot a
  g : Met
  w : Slot a
  k : Met
  valid : r.Valid a
  good : Good g t s
  ck : ContDiffAt ℝ (a + 2 : ℕ) k (s.pt t)
  symm : ∀ᶠ x in 𝓝 (s.pt t), (k x).IsSymm

namespace Test

open Slot
variable (b : Test a)

def u := field b.g b.r b.t b.s
def v := lin b.g b.r b.t b.s b.k 0 b.w
def z := b.s.pre b.w
def row := b.s.preDot b.w b.u b.v

def S (x : ℝ) := line b.s b.w x
def gLine (x : ℝ) : Met := b.g + x • b.k
def U (x : ℝ) := field (b.gLine x) b.r b.t (b.S x)

@[simp] lemma S_zero : b.S 0 = b.s := line_zero ..
@[simp] lemma gLine_zero : b.gLine 0 = b.g := by simp [gLine]
@[simp] lemma U_zero : b.U 0 = b.u := by rw [U, S_zero, gLine_zero]; rfl

lemma ok : b.s.OK := b.good.ok
lemma ok₀ : (b.S 0).OK := by rw [S_zero]; exact b.ok

lemma cd_S {n : ℕ∞ω} : ContDiff ℝ n b.S := cd_line ..
lemma hd_S : HasDerivAt b.S b.w 0 := hd_line ..

lemma hd_U : HasDerivAt b.U b.v 0 := by
  have ha := b.valid.one_le
  have hk := b.ck.of_le (Nat.cast_le.mpr (Nat.le_add_right a 2))
  rw [v, b.good.lin_eq ha hk]
  have h := (b.good.active b.r).line ha b.good.cd1 hk 0 b.w
  simp only [smul_zero, add_zero] at h
  exact h

lemma law : SheetLaw b.s b.u b.g b.r b.t := b.good.law b.valid.one_le rfl

lemma cd_gLine : ContDiffAt ℝ (a + 2 : ℕ) (Function.uncurry b.gLine) (0, b.s.pt b.t) :=
  (b.good.cd.comp (0, b.s.pt b.t) contDiffAt_snd).add
    (contDiffAt_fst.smul (b.ck.comp (0, b.s.pt b.t) contDiffAt_snd))

lemma near_good : ∀ᶠ x in 𝓝 0, Good (b.gLine x) b.t (b.S x) := by
  let p := b.s.pt b.t
  have hg : Tendsto (Function.uncurry b.gLine) (𝓝 (0, p)) (𝓝 (b.g p)) := by
    simpa only [ContinuousAt, Function.uncurry, gLine_zero] using b.cd_gLine.continuousAt
  have hl : ∀ᶠ z in 𝓝 (0, p), Sliced (b.gLine z.1 z.2) := by
    filter_upwards [hg.eventually b.good.reg.sliced.eventually_symm,
      continuousAt_snd.eventually b.good.reg.sliced_near, continuousAt_snd.eventually b.symm]
      with z hi h₁ h₂
    exact hi (h₁.isSymm.add (h₂.smul z.1))
  have ht : Tendsto (fun x => (x, (b.S x).pt b.t)) (𝓝 0) (𝓝 (0, p)) := by
    simpa only [S_zero, p] using! tendsto_id.prodMk_nhds (deriv_pt b.hd_S b.t).continuousAt
  filter_upwards [b.hd_S.continuousAt.eventually b.ok₀.eventually,
    ht.eventually (b.cd_gLine.eventually (finite_order _)), ht.eventually hl.eventually_nhds]
    with x ho hc hl
  have hd := cd_slice₂ hc
  refine ⟨ho, ⟨hd.of_le ?_, ?_⟩, hd⟩
  · exact_mod_cast Nat.le_add_left 2 a
  · exact (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hl

/-- Fixed chart metric. -/
def M (z : ℝ × V 3) := b.s.metric b.u (b.gLine z.1) b.t z.2
def obs (z : ℝ × V 3 × V 3) := observe (b.M (z.1, z.2.1)) z.2.2

/-- Value of the response in terms of the phase variation and metric variation. -/
def response (θ : V 2) := fderiv ℝ b.obs (0, tx 0 θ, tx 1 0)
  (1, b.z.profile θ, tx 0 (-grad b.z.P θ))

lemma M_sliced : Sliced (b.M (0, 0)) := by
  rw [M, gLine_zero]; exact b.good.sliced_metric _

lemma cd_M : ContDiffAt ℝ (a + 2 : ℕ) b.M (0, 0) := by
  have hc : ContDiffAt ℝ (a + 2 : ℕ)
      (fun z => (z.1, tx b.t (b.s.X z.2))) ((0 : ℝ), 0) :=
    contDiffAt_fst.prodMk (contDiffAt_const.tx (cd_X contDiffAt_const contDiffAt_snd))
  have hg := b.cd_gLine.comp (0, 0) (g := Function.uncurry b.gLine) hc
  exact hg.pull (cd_Xjet contDiffAt_const contDiffAt_const contDiffAt_snd)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.cd_observe {G : Mat 4 4} {p : V 3} {n : ℕ∞ω}
    (hg : Sliced G) (hp : p ≠ 0) :
    ContDiffAt ℝ n (fun x => observe x.1 x.2) (G, p) :=
  (cd_ham hg hp).prodMk (cd_vel hg hp).sp

lemma cd_obs : ContDiffAt ℝ (a + 2 : ℕ) b.obs (0, 0, tx 1 0) := by
  have h := cd_observe (n := (a + 2 : ℕ)) b.M_sliced radial_ne
  exact h.comp (0, 0, tx 1 0) ((b.cd_M.comp (0, 0, tx 1 0)
    (contDiffAt_fst.prodMk contDiffAt_snd.fst)).prodMk contDiffAt_snd.snd)

def path (x : ℝ) := (x, b.U x)
lemma hd_path : HasDerivAt b.path (1, b.v) 0 := (hasDerivAt_id' _).prodMk b.hd_U

/-- Observations on the perturbed sheet. -/
def sample (z : (ℝ × Slot a) × V 2) :=
  b.obs (z.1.1, b.s.rel (b.S z.1.1) z.2, b.s.relP (b.S z.1.1) z.2)

lemma vary_sample : Vary a b.sample b.path 0 b.response 0 := by
  let i (x : ℝ) (θ : V 2) := (x, b.s.rel (b.S x) θ, b.s.relP (b.S x) θ)
  have e (θ : V 2) : i 0 θ = (0, tx 0 θ, tx 1 0) := by
    simp only [i, S_zero, b.ok.rel_self, b.ok.relP_self]
  have h : ContDiffAt ℝ (a + 1 : ℕ) b.obs (i 0 0) := by
    rw [e, tx_zero_zero]; exact b.cd_obs.of_le (Nat.cast_le.mpr (by omega))
  refine ⟨?_, b.hd_path.differentiableAt, ?_⟩
  · have hs : ContDiffAt ℝ (a + 1 : ℕ) (fun z => b.S z.1.1) (b.path 0, (0 : V 2)) :=
      b.cd_S.contDiffAt.comp _ contDiffAt_fst.fst
    have hc : ContDiffAt ℝ (a + 1 : ℕ) (fun z => i z.1.1 z.2) (b.path 0, 0) :=
      contDiffAt_fst.fst.prodMk ((b.ok.cd_rel hs contDiffAt_snd).prodMk
        (b.ok.cd_relP hs contDiffAt_snd b.ok₀))
    exact h.comp (b.path 0, 0) (f := fun z => i z.1.1 z.2) hc
  · rw [e] at h
    have hc : ContDiffAt ℝ 0 (fun θ : V 2 => ((0 : ℝ), tx 0 θ, (tx 1 0 : V 3))) 0 :=
      contDiffAt_const.prodMk ((contDiffAt_const.tx contDiffAt_id).prodMk contDiffAt_const)
    filter_upwards [hc.continuousAt.eventually (h.eventually (finite_order _))] with θ hθ
    have hd : HasDerivAt (fun x => i x θ) (1, b.z.profile θ, tx 0 (-grad b.z.P θ)) 0 :=
      (hasDerivAt_id' _).prodMk ((b.ok.hd_rel b.valid.one_le b.w θ).prodMk
        (b.ok.hd_relP b.valid.one_le b.w θ))
    have hh := along (hθ.differentiableAt (by simp)) hd (e θ)
    exact hh

/-- Velocity increment in chart. -/
def delta (z : (ℝ × Slot a) × V 2) :=
  z.1.2.profile z.2 - b.u.X (b.s.rel (b.S z.1.1) z.2)

def nrm (z : (ℝ × Slot a) × V 2) := (b.S z.1.1).conormal z.2

def scalar (z : (ℝ × Slot a) × V 2) := b.s.c⁻¹ * (b.nrm z ⬝ᵥ b.delta z)
def angularObs (z : (ℝ × Slot a) × V 2) :=
  b.s.A⁻¹ *ᵥ ((b.S z.1.1).A *ᵥ (b.r.b * z.2) + sp (b.delta z))

section
variable {m : ℕ∞ω} {z : (ℝ × Slot a) × V 2}

lemma cd_in : ContDiffAt ℝ m (fun z => b.S z.1.1) z :=
  b.cd_S.contDiffAt.comp _ contDiffAt_fst.fst

lemma cd_delta : ContDiffAt ℝ m b.delta z :=
  (cd_profile contDiffAt_fst.snd contDiffAt_snd).sub
    (cd_X contDiffAt_const (b.ok.cd_rel b.cd_in contDiffAt_snd))

lemma cd_nrm (ho : (b.S z.1.1).OK) : ContDiffAt ℝ m b.nrm z :=
  contDiffAt_const.tx (cd_q b.cd_in contDiffAt_snd ho)

lemma cd_scalar (ho : (b.S z.1.1).OK) : ContDiffAt ℝ m b.scalar z :=
  contDiffAt_const.mul ((b.cd_nrm ho).dotProduct b.cd_delta)

lemma cd_angular : ContDiffAt ℝ m b.angularObs z :=
  contDiffAt_const.matrix_mulVec (((contDiff_A.contDiffAt.comp z b.cd_in).matrix_mulVec
    (contDiffAt_const.mul contDiffAt_snd)).add b.cd_delta.sp)
end

lemma delta_zero (θ : V 2) : b.delta (b.path 0, θ) = 0 := by
  simp only [delta, path, U_zero, S_zero, b.ok.rel_self, profile_eq, sub_self]

lemma hd_delta (θ : V 2) :
    HasDerivAt (fun x => b.delta (b.path x, θ))
      (b.s.DX (tx 0 θ) *ᵥ b.row.X (tx 0 θ)) 0 := by
  have hl : HasDerivAt (fun x => b.s.rel (b.S x) θ) (b.z.X (tx 0 θ)) 0 := by
    rw [← profile_eq]
    exact b.ok.hd_rel b.valid.one_le b.w θ
  have hd := along (b.u.diff_X (tx 0 θ)) hl (by rw [S_zero, b.ok.rel_self])
  rw [row, b.ok.DX_mul_preDot b.valid.one_le, DX, jacmat_mulVec, ← profile_eq b.v]
  exact (lin_hasDerivAt (lin_profile θ) b.hd_U).sub hd

lemma vary_scalar : Vary a b.scalar b.path 0 b.row.P 0 := by
  refine ⟨b.cd_scalar b.ok₀, b.hd_path.differentiableAt, .of_forall fun θ => ?_⟩
  have hn := along (cdDiff (b.cd_nrm (z := (b.path 0, θ)) b.ok₀))
    (b.hd_path.prodMk (hasDerivAt_const _ θ)) rfl
  have hd := (hn.dotProduct (b.hd_delta θ)).const_mul b.s.c⁻¹
  have e : b.s.normal (sp (tx 0 θ)) = b.s.c⁻¹ • b.nrm (b.path 0, θ) := by
    simp only [normal, sp_tx, nrm, path, S_zero, conormal]
  have nd := b.ok.normal_dot (tx 0 θ) (b.row.X (tx 0 θ))
  rw [e, smul_dotProduct, smul_eq_mul, X_v, sp_tx, tx_zero, mul_zero, add_zero] at nd
  rw [b.delta_zero, dotProduct_zero, zero_add, nd] at hd
  exact hd

lemma vary_angular :
    Vary 1 b.angularObs b.path 0 (fun θ => b.z.A *ᵥ (b.r.b * θ) + b.row.y θ) 0 := by
  refine ⟨b.cd_angular, b.hd_path.differentiableAt, .of_forall fun θ => ?_⟩
  have hm := (lin_hasDerivAt lin_A b.hd_S).matrix_mulVec (hasDerivAt_const 0 (b.r.b * θ))
  rw [Matrix.mulVec_zero, add_zero] at hm
  have hd := hd_mat b.s.A⁻¹ (hm.add (b.hd_delta θ).sp)
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, DX_mulVec, sp_tx, sp_X, sp_tx,
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ b.ok.unit_det, Matrix.one_mulVec] at hd
  exact hd

/-- The frame equation in linear response form. -/
lemma response_jet :
    EqJet a (fun θ => (b.response θ).1) b.row.P 0 ∧
    EqJet 1 (fun θ => (b.response θ).2)
      (fun θ => b.z.A *ᵥ (b.r.b * θ) + b.row.y θ) 0 := by
  suffices h : ∀ᶠ x in 𝓝 0,
      EqJet a (fun θ => (b.sample (b.path x, θ)).1)
        (fun θ => b.scalar (b.path x, θ)) 0 ∧
      EqJet 1 (fun θ => (b.sample (b.path x, θ)).2)
        (fun θ => b.angularObs (b.path x, θ)) 0 from
    ⟨b.vary_sample.fst.jet b.vary_scalar (h.mono fun _ hx => hx.1),
     (b.vary_sample.snd.mono b.valid.one_le).jet b.vary_angular (h.mono fun _ hx => hx.2)⟩
  filter_upwards [b.near_good] with x hg
  have law : SheetLaw (b.S x) (b.U x) (b.gLine x) b.r b.t :=
    hg.law b.valid.one_le rfl
  have ht : ∀ᶠ θ in 𝓝 0, Sliced (b.gLine x ((b.S x).site b.t θ)) := by
    filter_upwards [tendsto_section.eventually hg.sliced_near] with θ h
    rw [site, profile_eq]; exact h
  have e := ht.mono fun θ h => b.ok.relative b.u (b.U x) θ hg.ok h
  constructor
  · have hc : ContDiffAt ℝ a (fun θ => b.scalar (b.path x, θ)) 0 :=
      (b.cd_scalar (z := (b.path x, 0)) hg.ok).comp 0 (contDiffAt_const.prodMk contDiffAt_id)
    refine (((EqJet.const b.s.c⁻¹).mul law.scalar).add (.refl hc)).congr ?_
      (.of_forall fun _ => by simp)
    filter_upwards [e] with θ he
    dsimp only at he ⊢
    rw [mul_add] at he
    exact congrArg Prod.fst he
  · have hc : ContDiffAt ℝ (1 : ℕ) (fun θ => sp (b.delta (b.path x, θ))) 0 :=
      (b.cd_delta.comp 0 (contDiffAt_const.prodMk contDiffAt_id)).sp
    have hj := jet_mat b.s.A⁻¹ ((jet_mat (b.S x).A law.motion).add (.refl hc))
    exact hj.congr_left (e.mono fun _ he => congrArg Prod.snd he)

end Test

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame
