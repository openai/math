module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Linear.Half
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Linear.Cell
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Linear.VaryAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.GasAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.GasCoeff

/-!
# Signed transport for one mode

The radial solver evolves a signed *root* perturbation at the
collocation nodes, to be multiplied by twice the root when computing
moments. Here we derive the corresponding brightness system for
comparison.

* In Cartesian velocity direction we use half-rate for the signed
  root, and the metric drive is obtained by varying the root
  transport operator in the metric.
* In a panel frame take the infinitesimal ray motion at unit similarity
  time speed. This brings in the factor `eta` converting transport
  vector fields, the temporal frequency and the angular derivative in
  the rotating great-circle frame.
* Sample in angle at a fixed finite set of rows (scalar polynomial
  grid). No polynomial closure hypothesis on the metric drive is
  needed: we use the brightness transport equation only at those rows.
* The error between sampled brightness and the radial prediction now
  solves a homogeneous regular system along energy arcs. Launch
  compatibility implies vanishing, using vacancy beyond
  the double (`Trial.comparison`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Linear

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section

open SmoothBranching.Extensions

open _root_.Filter _root_.Set
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

open _root_.Matrix Bichar Cyl Render Half
open scoped PipeFast RowFast

variable {n k m : ℕ} {S : Stage} {d : Half} {w y z : ℝ} {x : V 4} {p : V 3}

abbrev CPos := V 4 × V 3
abbrev CJet := M × (Ix → M)

def mjet (h : Tensor) (x : V 4) : CJet := (met h x, Gas.jet (met h) x)

def vel (u : CPos) (j : CJet) : CPos :=
  (rad u.1 • tang j.1 u.2, Gas.turn j.1 j.2 u.2)

def halfRate (u : CPos) (j : CJet) :=
  Gas.rate j.1 j.2 (dir u.1) u.2 / 2

def rootDrive (S : Stage) (u : CPos) (j : CJet) :=
  halfRate u j * S.root u.1 u.2 - fderiv ℝ (Function.uncurry S.root) u (vel u j)

def drive (S : Stage) (u : CPos) : CJet →L[ℝ] ℝ :=
  fderiv ℝ (rootDrive S u) (mjet S.g u.1)

variable {F : ℝ → Stage} {a : ℝ}
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {l : ℕ∞ω}

section
variable {u : P → CPos} {j : P → CJet} {v : P} (hu : ContDiffAt ℝ l u v)
  (hj : ContDiffAt ℝ l j v) (hx : (u v).1 ≠ 0) (hp : (u v).2 ≠ 0) (hg : Sliced (j v).1)
include hu hj hx hp hg

lemma cd_vel : ContDiffAt ℝ l (fun v => vel (u v) (j v)) v :=
  (((contDiffAt_rad hx).comp v hu.fst).smul (Gas.contDiffAt_tang hj.fst hu.snd hg hp)).prodMk
    (Gas.cd_turn hj.fst hj.snd hu.snd hg hp)

lemma cd_halfRate : ContDiffAt ℝ l (fun v => halfRate (u v) (j v)) v :=
  (Gas.cd_rate hj.fst hj.snd ((contDiffAt_dir hx).comp v hu.fst) hu.snd hg hp).div_const _

end

namespace Family
variable (h : Family n F)
include h

lemma mjet (hl : l + 1 ≤ n) (hx : x ≠ 0) :
    ContDiffAt ℝ l (fun z => mjet (F z.1).g z.2) (a,x) := by
  have hb := EAlg.mat.contDiff.contDiffAt.comp _ ((h.smooth a).g hx)
  exact (hb.of_le (le_trans le_self_add hl)).prodMk (contDiffAt_pi.mpr fun i =>
    ((contDiffAt_rad hx).comp _ contDiffAt_snd).smul
      (cd_pd_uncurry (f := fun p => met (F p).g) i (hb.of_le hl)))

lemma fd_root (hl : l + 1 ≤ n) (hx : x ≠ 0) :
    ContDiffAt ℝ l (fun z => fderiv ℝ (Function.uncurry (F z.1).root) z.2) (a,x,p) :=
  ContDiffAt.fderiv (f := fun z => Function.uncurry (F z.1).root)
    (cda ((h.smooth a).root hx p) (contDiffAt_fst.fst.prodMk contDiffAt_snd) rfl)
    contDiffAt_snd hl

lemma rootDrive (hl : l + 1 ≤ n) (hx : x ≠ 0) (hp : p ≠ 0) {j : CJet} (hg : Sliced j.1) :
    ContDiffAt ℝ l (fun z => rootDrive (F z.1.1) z.1.2 z.2) ((a,x,p),j) := by
  have r := ((h.smooth a).root hx p).of_le (le_trans le_self_add hl)
  have f := cda (x := ((a,x,p),j)) (h.fd_root hl hx) contDiffAt_fst rfl
  have r' := cda (x := ((a,x,p),j)) r contDiffAt_fst rfl
  exact ((cd_halfRate contDiffAt_fst.snd contDiffAt_snd hx hp hg).mul r').sub
    (f.clm_apply (cd_vel contDiffAt_fst.snd contDiffAt_snd hx hp hg))

lemma drive (hl : l+1+1 ≤ n) (hx : x ≠ 0) (hp : p ≠ 0) :
    ContDiffAt ℝ l (fun z => drive (F z.1) z.2) (a,x,p) := by
  have m := cda (x := (a,x,p)) (h.mjet (le_trans le_self_add hl) hx)
    (contDiffAt_fst.prodMk contDiffAt_snd.fst) rfl
  have r := h.rootDrive (a := a) (j := Linear.mjet (F a).g x) hl hx hp ((h.base a).good x hx)
  have e := ContDiffAt.fderiv (x₀ := (a,x,p)) (g := fun z => Linear.mjet (F z.1).g z.2.1)
      (f := fun z => Linear.rootDrive (F z.1) z.2)
    (hg := m) r le_rfl
  exact e

end Family

lemma lease_more : lease ⊆ region (cut 0.210) :=
  region_mono (cut_strictMonoOn (by norm_num) (by norm_num) (by norm_num)).le

lemma mjet_line {g h : Tensor} (hg : IsCd 1 g) (hh : IsCd 1 h) (hx : x ≠ 0) (t : ℝ) :
    mjet (g + t • h) x = mjet g x + t • mjet h x := by
  have e : met (g + t • h) = met g + t • met h := funext fun x => by
    simp [met]
  rw [mjet, e]
  refine Prod.ext rfl (funext fun i => ?_)
  have dg : DifferentiableAt ℝ (met g) x :=
    EAlg.mat.differentiableAt.comp x (hg.contDiffAt hx).differentiableAt_one
  have dh : DifferentiableAt ℝ (met h) x :=
    EAlg.mat.differentiableAt.comp x (hh.contDiffAt hx).differentiableAt_one
  change rad x • pd i (met g + t • met h) x = _
  rw [pd_add dg (dh.const_smul _), pd_const_smul, smul_add, smul_comm _ t]
  rfl

namespace BaseShot
variable (b : BaseShot n S)
include b

lemma one_le : 1 ≤ (n : ℕ∞ω) := by exact_mod_cast le_trans (by decide) b.order

lemma diff_root (hx : x ≠ 0) (p) : DifferentiableAt ℝ (Function.uncurry S.root) (x,p) :=
  ((b.valid.root_cd hx p).of_le b.one_le).differentiableAt_one

lemma offDrive (hz : S.root x p = 0) : rootDrive S (x,p) = 0 := by
  have m : IsLocalMin (Function.uncurry S.root) (x,p) :=
    Eventually.of_forall fun _ => hz.trans_le (b.valid.root_nonneg ..)
  funext j
  simp [rootDrive, hz, m.fderiv_eq_zero]

lemma drive_zero (hz : S.root x p = 0) : drive S (x,p) = 0 := by
  simp [drive, b.offDrive hz]

lemma transport_sq (hx : x ≠ 0) (g : Tensor) (p) :
    Gas.transport (met g) (S.root ^ 2) x p =
    -(2 * S.root x p) * rootDrive S (x,p) (mjet g x) := by
  rw [Gas.transport, show Function.uncurry (S.root ^ 2) = (Function.uncurry S.root)^2 from rfl,
    fderiv_pow 2 (b.diff_root hx p)]
  simp [rootDrive, vel, mjet, halfRate, Function.uncurry]
  ring

lemma rootDrive_zero (hx : x ∈ lease) (hp : p ≠ 0) :
    rootDrive S (x,p) (mjet S.g x) = 0 := by
  by_cases hz : S.root x p = 0
  · rw [b.offDrive hz]; rfl
  have e := b.valid.transport hx.1 (Stage.Matched.below (lease_more hx)) hp
  rw [b.transport_sq hx.1] at e
  exact (mul_eq_zero.mp e).resolve_left (by simpa)

lemma transport_light (hx : x ∈ lease) (g : Tensor) (p) :
    Gas.transport (met g) (Gas.light S.g (S.launch ^ 2)) x p =
      -(2 * S.root x p) * rootDrive S (x,p) (mjet g x) := by
  have e : Function.uncurry (Gas.light S.g (S.launch ^ 2)) =ᶠ[𝓝 (x,p)]
      Function.uncurry (S.root ^ 2) := by
    filter_upwards [continuousAt_fst (isOpen_region.mem_nhds (lease_more hx))] with u hu
    exact congrFun (b.matched _ hu) _
  rw [← b.transport_sq hx.1, Gas.transport, Gas.transport, e.fderiv_eq,
    b.matched _ (lease_more hx)]; rfl

lemma drive_eq (hx : x ∈ lease) (hp : p ≠ 0) {h : Tensor} (hh : IsCd 1 h) :
    Gas.dForceLight S.g (Gas.light S.g (S.launch ^ 2)) h x p =
      2 * S.root x p * drive S (x,p) (mjet h x) := by
  have r := b.const.rootDrive (l := 1) (a := 0) (j := mjet S.g x)
    (by exact_mod_cast le_trans (by decide) b.order) hx.1 hp (b.good x hx.1)
  have d := (cda (x := mjet S.g x) r (contDiffAt_const.prodMk contDiffAt_id)
    (show ((0,x,p),mjet S.g x) = _ from rfl)).differentiableAt_one
  change DifferentiableAt ℝ (rootDrive S (x,p)) (mjet S.g x) at d
  rw [Gas.dForceLight_apply _ _ _ hx.1 hp]
  simp_rw [b.transport_light hx, mjet_line (b.isCd.of_le b.one_le) hh hx.1]
  rw [deriv_const_mul_field, ← lineDeriv, d.lineDeriv_eq_fderiv, neg_mul, neg_neg]; rfl

end BaseShot

/-! ## Panel positions -/

namespace Half
variable (d : Half) (S : Stage)

abbrev q := (d.model S).q
abbrev point (y : ℝ) (g : SO) := (d.panel S).atFrame (0,y) g
abbrev frame (y : ℝ) (g : SO) := (d.panel S).frame (0,y) g

def mom (r : ℝ × ℝ) (g : SO) :=
  momentum (d.frame S r.1 g) (d.q S r.1) d.sign (ax r.2)

def pos (r : ℝ × ℝ) (g : SO) : CPos :=
  (d.point S r.1 g, dir (d.mom S r g))

def eta (r : ℝ × ℝ) (g : SO) :=
  (d.panel S).speed (d.q S) (0,r.1) g r.2

/-- Twice the background root. -/
def twice (r : ℝ × ℝ) :=
  2 * Function.uncurry S.root (d.pos S r 1)

def rate (r : ℝ × ℝ) (g : SO) :=
  d.eta S r g * halfRate (d.pos S r g) (mjet S.g (d.point S r.1 g))

end Half

variable {r : ℝ × ℝ}

namespace BaseShot
variable (b : BaseShot n S)
include b

lemma station (hy : y ∈ d.span S) :
    (d.panel S).Station (d.q S) d.sign (met S.g) y := by
  cases d
  · exact b.valid.stationI hy
  · exact b.valid.stationE hy.2

lemma mom_ne (hy : r.1 ∈ d.span S) (g) : d.mom S r g ≠ 0 :=
  (b.view hy 0 g).momentum_ne _

lemma dir_ne (hy : r.1 ∈ d.span S) (g) : (d.pos S r g).2 ≠ 0 :=
  dir_eq_zero.not.mpr (b.mom_ne hy g)

lemma pos_rot (hy : r.1 ∈ d.span S) (g : SO) :
    d.pos S r g =
      (SO.spin g *ᵥ d.point S r.1 1, g.1 *ᵥ (d.pos S r 1).2) := by
  conv => lhs; rw [← mul_one g]
  simp only [pos, point, Half.mom, Half.frame, b.radial hy, b.radial_frame hy, momentum_spin]
  rw [dir, dir, SO.rad_mulVec, mulVec_smul]

lemma twice (hy : r.1 ∈ d.span S) (g : SO) :
    d.twice S r = 2 * Function.uncurry S.root (d.pos S r g) := by
  rw [b.pos_rot hy g, Function.uncurry_apply_pair, b.valid.root_spin]
  rfl

lemma horizonRate [PlayAPI] (hy : y ∈ d.span S) (hz : d.q S y = 0) (g) :
    d.rate S (y,0) g = 1 - 2 * deriv (d.q S) y := by
  rw [rate, halfRate, ← mul_div_assoc]
  exact PlayAPI.rate_zero (t := (0,y)) (b.station hy) hz g

end BaseShot

lemma cd_ax {u : P → ℝ} {v : P} (h : ContDiffAt ℝ l u v) :
    ContDiffAt ℝ l (fun z => ax (u z)) v := by
  apply contDiffAt_pi.mpr
  intro i
  by_cases hi : i = 0
  · simpa [ax, hi]
  · simp [ax, hi, contDiffAt_const]

/-- Smooth family with smooth choice of radial label and frame. -/
structure Selection (l : ℕ∞ω) (d : Half) (F : ℝ → Stage)
    (A : P → ℝ) (R : P → ℝ × ℝ) (g : P → SO) (v : P) : Prop where
  mem : (R v).1 ∈ d.span (F (A v))
  a : ContDiffAt ℝ l A v
  r : ContDiffAt ℝ l R v
  g : ContDiffAt ℝ l (fun u => (g u).1) v

namespace Selection
variable {A : P → ℝ} {R : P → ℝ × ℝ} {G : P → SO} {v : P}
  (s : Selection l d F A R G v) (h : Family n F)
include s

section
variable (hl : l ≤ n)
include h hl

lemma point : ContDiffAt ℝ l (fun v => d.point (F (A v)) (R v).1 (G v)) v :=
  h.point (by exact s.mem) s.a (contDiffAt_const.prodMk s.r.fst) s.g
    (hl.trans (by simp))

lemma frame : ContDiffAt ℝ l (fun v => d.frame (F (A v)) (R v).1 (G v)) v :=
  h.frame (by exact s.mem) s.a (contDiffAt_const.prodMk s.r.fst) s.g
    ((add_le_add_left hl 1).trans (by exact_mod_cast Nat.le_succ (n+1)))

lemma q : ContDiffAt ℝ l (fun v => d.q (F (A v)) (R v).1) v :=
  cda ((h.model s.mem).q.of_le (hl.trans (by simp))) (s.a.prodMk s.r.fst) rfl

lemma mom : ContDiffAt ℝ l (fun v => d.mom (F (A v)) (R v) (G v)) v :=
  cd_momentum (s.frame h hl) ((h.base _).view s.mem 0 _).det (s.q h hl)
    contDiffAt_const (cd_ax s.r.snd)

lemma eta : ContDiffAt ℝ l (fun v => d.eta (F (A v)) (R v) (G v)) v :=
  (contDiffAt_pi.mp ((s.frame h hl).matrix_mulVec (cd_arcVel (s.q h hl) (cd_ax s.r.snd))) 0).div
    (cda (contDiffAt_rad (d.nonzero _ _ _)) (s.point h hl) rfl)
    (rad_eq_zero.not.mpr (d.nonzero _ _ _))

lemma pos : ContDiffAt ℝ l (fun v => d.pos (F (A v)) (R v) (G v)) v :=
  (s.point h hl).prodMk
    (cda (contDiffAt_dir ((h.base _).mom_ne (r := R v) s.mem _)) (s.mom h hl) rfl)

lemma twice : ContDiffAt ℝ l (fun v => d.twice (F (A v)) (R v)) v := by
  have so : Selection l d F A R (fun _ => 1) v := ⟨s.mem,s.a,s.r,contDiffAt_const⟩
  have c := cda (((h.smooth _).root (d.nonzero _ _ _) _).of_le hl)
    (s.a.prodMk (so.pos h hl)) rfl
  exact contDiffAt_const.mul c

end

include h in
lemma rate (hl : l+1 ≤ n) :
    ContDiffAt ℝ l (fun v => d.rate (F (A v)) (R v) (G v)) v := by
  have hn : l ≤ n := le_trans le_self_add hl
  have hs := s.pos h hn
  have hc := cda (h.mjet hl (d.nonzero _ _ _)) (s.a.prodMk hs.fst) rfl
  let b := h.base (A v)
  exact (s.eta h hn).mul (cd_halfRate hs hc (d.nonzero _ _ _) (b.dir_ne s.mem _)
    (b.good _ (d.nonzero _ _ _)))

end Selection

lemma basicSelection (l) (hy : r.1 ∈ d.span (F a)) (g) :
    Selection l d F Prod.fst Prod.snd (fun _ => g) (a,r) :=
  ⟨hy,contDiffAt_fst,contDiffAt_snd,contDiffAt_const⟩

/-! ## Grid equation -/

abbrev Channel (m) := Fin (FG m).size
abbrev row {m} (j : Channel m) := (FG m).atRow j

def angularD (j : Channel m) : (FG m).Rows →L[ℝ] ℝ :=
  deriv (fun t => (FG m).val (row j * SO.arc t)) 0

lemma deriv_spin_curve {f : ℝ → Duo P} {v : Duo P} (hf : HasDerivAt f v 0) (w : ℝ) :
    HasDerivAt (fun t => spin (w*t) (f t)) (w • J (f 0) + v) 0 := by
  let c := fun t => spinL (E := P) (w*t)
  have h : ContDiff ℝ 1 c := cd_spinL.comp (contDiff_const.mul contDiff_id)
  have hd := (h.differentiable_one 0).hasDerivAt
  have hc := hd.clm_apply (hasDerivAt_const 0 (f 0))
  rw [map_zero, add_zero] at hc
  rw [← hc.unique (deriv_spin_zero w (f 0))]
  have e : c 0 v = v := by simp [c,spinL_apply,spin_zero]
  exact e ▸ (hd.clm_apply hf)

lemma deriv_channel (j : Channel m) {f : ℝ → Fv m} {v : Fv m} (hf : HasDerivAt f v 0) (i z w) :
    HasDerivAt (fun t => (FG m).dval (row j * SO.arc (z*t)) (spin (w*t) (f t)) i)
      (z * angularD j (f 0 i) + (w * J (f 0) i j + v i j)) 0 := by
  let c := fun t => (FG m).val (row j * SO.arc t)
  have h : ContDiffAt ℝ 1 c 0 :=
    (FG m).cd_val (contDiffAt_const.matrix_mul SO.contDiff_arc.contDiffAt)
  have dc : HasDerivAt (fun t => c (z*t)) (z • angularD j) 0 :=
    HasDerivAt.scomp_of_eq _ h.differentiableAt_one.hasDerivAt
      (by simpa using (hasDerivAt_id' (0 : ℝ)).const_mul z) (mul_zero z).symm
  have d := dc.clm_apply (hasDerivAt_pi.mp (deriv_spin_curve hf w) i)
  have e (u : Fv m) : c 0 (u i) = u i j := by
    unfold c; rw [SO.arc_zero, mul_one]
    exact FG_row u i j
  rw [mul_zero, mul_zero, spin_zero, e] at d
  exact d

namespace Half

variable (d : Half) (S : Stage)

@[no_expose] def adv (w β : ℝ) (r : ℝ × ℝ) : Fv m →L[ℝ] Fv m :=
  w • JL + ContinuousLinearMap.pi fun i => (ContinuousLinearMap.pi fun j =>
    (β * d.rate S r (row j)) • ContinuousLinearMap.proj j - r.2 • angularD j).comp
      (ContinuousLinearMap.proj i)

lemma adv_row (w β r) (v : Fv m) (i j) :
    d.adv S w β r v i j = w * J v i j +
      (β * d.rate S r (row j) * v i j - r.2 * angularD j (v i)) := by rfl

lemma adv_twin (β r) (v : Fv m) (i) :
    d.adv S 0 β r (twin i v) = twin i (d.adv S 0 β r v) := by
  funext k j
  simp [adv_row,twin_apply]

@[no_expose] def stim (w : ℝ) (r : ℝ × ℝ) : Mv m × Mv m →L[ℝ] Fv m :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
    d.eta S r (row j) • (drive S (d.pos S r (row j))).comp
      (d.jet S w i (d.point S r.1 (row j)))

lemma stim_row (w r) (v : Mv m × Mv m) (i j) :
    d.stim S w r v i j =
      d.eta S r (row j) * drive S (d.pos S r (row j)) (d.jet S w i (d.point S r.1 (row j)) v) := by
  rfl

end Half

namespace Family
variable (h : Family n F)
include h

lemma adv (hl : l+1 ≤ n) (hy : r.1 ∈ d.span (F a)) (w β) :
    ContDiffAt ℝ l (fun z => d.adv (m := m) (F z.1) w β z.2) (a,r) := by
  refine cd_clm fun v => contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
  simp_rw [adv_row]
  have c := (basicSelection l hy (row j)).rate h hl
  exact contDiffAt_const.add
    (((contDiffAt_const.mul c).mul contDiffAt_const).sub (contDiffAt_snd.snd.mul contDiffAt_const))

lemma stim (hl : l+1+1 ≤ n) (hy : r.1 ∈ d.span (F a)) (w) :
    ContDiffAt ℝ l (fun z => d.stim (m := m) (F z.1) w z.2) (a,r) := by
  refine cd_clm fun v => contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
  simp_rw [stim_row]
  have hn : l ≤ n := le_trans le_self_add (le_trans le_self_add hl)
  have s := basicSelection l hy (row j)
  have j' := cda ((h.jet (m := m) (d.mem_image _ hy 0 (row j)) w i).of_le hn)
    (contDiffAt_fst.prodMk (s.point h hn)) rfl
  have f := cda (h.drive hl (d.nonzero _ _ _) ((h.base _).dir_ne hy _))
    (contDiffAt_fst.prodMk (s.pos h hn)) rfl
  exact (s.eta h hn).mul (f.clm_apply (j'.clm_apply contDiffAt_const))

end Family

namespace BaseShot
variable (b : BaseShot n S)
include b

lemma adv_root [PlayAPI] (hy : y ∈ d.span S) (hz : d.q S y = 0) (w) (v : Fv m) :
    d.adv S w 1 (y,0) v =
      (1 - 2 * deriv (d.q S) y) • v + w • J v := by
  funext i j
  simp [adv_row,b.horizonRate hy hz,add_comm]

lemma stim_vanish (hy : r.1 ∈ d.span S) (hz : d.twice S r = 0) (w) :
    d.stim (m := m) S w r = 0 := by
  refine ContinuousLinearMap.ext fun v => ?_
  funext i j
  rw [b.twice hy (row j)] at hz
  have e := (mul_eq_zero.mp hz).resolve_left (by norm_num)
  rw [stim_row, show drive S (d.pos S r (row j)) = 0 from b.drive_zero e]
  simp

variable {u : ℝ → Mv m} {v : Mv m} {i : Fin 2} {h : Tensor}

lemma stim_twins (hy : r.1 ∈ d.span S) (dv : HasDerivAt u v r.1)
    (e : ∀ᶠ t in 𝓝 r.1, Seen d S 0 i h t (u t)) :
    d.stim S 0 r (twins i (u r.1), twins i v) = twin i (d.stim S 0 r (u r.1,v)) := by
  funext k j
  rw [twin_apply,stim_row,stim_row,b.jet hy 0 _ e dv]
  rw [b.jet hy 0 _ (e.mono fun _ h => h.twins k) ((twins i).hasFDerivAt.comp_hasDerivAt _ dv)]

lemma adv_cont (hy : r.1 ∈ d.span S) (w β) :
    ContinuousAt (d.adv (m := m) S w β) r :=
  (cda (b.const.adv (l := 0) (a := 0) (by simpa using b.one_le) hy w β)
    (contDiffAt_const.prodMk contDiffAt_id) rfl).continuousAt

lemma pos_cd (hy : r.1 ∈ d.span S) (g) :
    ContDiffAt ℝ 1 (fun r => d.pos S r g) r :=
  cda ((basicSelection 1 (F := fun _ => S) (a := 0) hy g).pos b.const b.one_le)
    (contDiffAt_const.prodMk contDiffAt_id) rfl

lemma twice_cd (hy : r.1 ∈ d.span S) : ContDiffAt ℝ 1 (d.twice S) r :=
  cda ((basicSelection 1 (F := fun _ => S) (a := 0) hy 1).twice b.const b.one_le)
    (contDiffAt_const.prodMk contDiffAt_id) rfl

end BaseShot

/-! ## Transport along the row -/

namespace Half
variable (d : Half) (S : Stage)

def line (r : ℝ × ℝ) (t : ℝ) := r + t • Ray.vector (d.q S) r.1 r.2

lemma line_zero (r) : d.line S r 0 = r := by simp [line]

lemma line_deriv (r) : HasDerivAt (d.line S r) (Ray.vector (d.q S) r.1 r.2) 0 := by
  simpa only [one_smul] using!
    ((hasDerivAt_id' (0 : ℝ)).smul_const (Ray.vector (d.q S) r.1 r.2)).const_add r

lemma along {f : ℝ × ℝ → P} (hf : DifferentiableAt ℝ f r) :
    HasDerivAt (fun t => f (d.line S r t)) (Ray.sweep (d.q S) f r.1 r.2) 0 :=
  hf.hasFDerivAt.comp_hasDerivAt_of_eq _ (d.line_deriv S r) (d.line_zero S r).symm

lemma line_span (hy : r.1 ∈ d.span S) : ∀ᶠ t in 𝓝 0, (d.line S r t).1 ∈ d.span S :=
  (d.line_deriv S r).continuousAt.fst ((d.open_span S).mem_nhds (by simpa [line_zero]))

def redshift (t : ℝ) (p : CPos) := (Real.exp (-t) • p.1, p.2)

def path (r : ℝ × ℝ) (g : SO) (t : ℝ) : CPos :=
  redshift t (d.pos S (d.line S r t) (g * SO.arc (r.2*t)))

lemma path_zero (r g) : d.path S r g 0 = d.pos S r g := by
  simp [path, redshift, SO.arc_zero, line_zero]

end Half

namespace BaseShot
variable (b : BaseShot n S)
include b

lemma redshift (hy : r.1 ∈ d.span S) (g t) :
    redshift t (d.pos S r g) =
      ((d.panel S).atFrame (t,r.1) g,
        (d.panel S).rayDir (d.q S) d.sign (t,r.1) g r.2) := by
  have p := (d.similar S).rayDir (b.reg hy 0 g) (d.q S) d.sign r.2 t
  have x := d.shift S (0,r.1) g (-t)
  simp only [zero_add,sub_neg_eq_add] at p x
  rw [x,p]; rfl

variable [PlayAPI]

lemma path (hy : r.1 ∈ d.span S) (g) :
    HasDerivAt (d.path S r g)
      (d.eta S r g • vel (d.pos S r g) (mjet S.g (d.point S r.1 g))) 0 := by
  have a : Panel.Advects (d.q S) (fun t => (d.line S r t).1) (r.2 * ·)
      (fun t => (d.line S r t).2) 0 1 := by
    constructor
    · rw [line_zero, one_mul, add_comm]
      exact (d.line_deriv S r).fst
    · simpa [line_zero] using (hasDerivAt_id' (0 : ℝ)).const_mul r.2
    · rw [line_zero, one_mul]
      exact (d.line_deriv S r).snd
  have t := a.path (b.station (by simpa [line_zero])) (hasDerivAt_id' 0) g
  simp only [line_zero,mul_zero,SO.arc_zero,mul_one,one_mul] at t
  exact t.congr_of_eventuallyEq ((d.line_span S hy).mono fun _ h => b.redshift h _ _)

lemma along (hy : r.1 ∈ d.span S) (g) {f : CPos → ℝ}
    (hf : DifferentiableAt ℝ f (d.pos S r g)) :
    HasDerivAt (fun t => f (d.path S r g t))
      (d.eta S r g * fderiv ℝ f (d.pos S r g)
        (vel (d.pos S r g) (mjet S.g (d.point S r.1 g)))) 0 := by
  have t := hf.hasFDerivAt.comp_hasDerivAt_of_eq _ (b.path hy g) (d.path_zero S r g).symm
  rw [map_smul] at t
  exact t

lemma sweep_twice (hy : r.1 ∈ d.span S) (g) :
    Ray.sweep (d.q S) (d.twice S) r.1 r.2 = d.rate S r g * d.twice S r := by
  have hr : DifferentiableAt ℝ (Function.uncurry S.root) (d.pos S r g) :=
    b.diff_root (d.nonzero _ _ _) _
  have t := b.along hy g hr
  have eq : rootDrive S (d.pos S r g) (mjet S.g (d.point S r.1 g)) = 0 :=
    b.rootDrive_zero (b.leased hy 0 g) (b.dir_ne hy g)
  rw [rootDrive,sub_eq_zero] at eq
  rw [← eq, ← mul_assoc] at t
  have f := t.const_mul 2
  rw [mul_left_comm] at f
  rw [b.twice hy g]
  refine (d.along S (b.twice_cd hy).differentiableAt_one).unique
    (f.congr_of_eventuallyEq ?_)
  filter_upwards [d.line_span S hy] with u hu
  simp [b.twice hu (g * SO.arc (r.2*u)), Half.path, Half.redshift,
    Function.uncurry, b.valid.root_css (Real.exp_pos _)]

end BaseShot

/-! ## Sampled response -/

structure Trial (n m : ℕ) (S : Stage) (w : ℝ) (H : Duo Seed) : Prop where
  base : BaseShot n S
  high : 101 ≤ n
  seed : PolySeed 101 m w H

def Half.sample (d : Half) (m : ℕ) (S : Stage) (H : Duo Seed) (r : ℝ × ℝ) : Fv m :=
  (FG m).scan fun g i => Function.uncurry (deltaU S (H i)) (d.pos S r g)

lemma Half.sample_row (d : Half) (m S H r i j) :
    d.sample m S H r i j = Function.uncurry (deltaU S (H i)) (d.pos S r (row j)) := FG_scan ..

namespace Trial

variable {H : Duo Seed} (t : Trial n m S w H)
include t

lemma high8 : 8 ≤ n := le_trans (by decide) t.high
lemma high100 : 100 ≤ n := le_trans (by decide) t.high
lemma seed100 : PolySeed 100 m w H := t.seed.of_le (by decide)

variable [Gas.CoreAPI]

lemma sol (i) : Gas.SolWith S.g ((2 : ℝ) • (S.launch * (H i).2))
    (Gas.dForceLight S.g (Gas.light S.g (S.launch ^ 2)) (H i).1) (deltaU S (H i)) :=
  t.base.deltaU_sol t.high8 (src_lower (t.seed.toModeSeed.src i) (by decide))

lemma diff (_hy : r.1 ∈ d.span S) (g i) :
    DifferentiableAt ℝ (Function.uncurry (deltaU S (H i))) (d.pos S r g) :=
  ((t.sol i).phase.contDiffAt (d.nonzero _ _ _)).differentiableAt_one

lemma diff_sample (hy : r.1 ∈ d.span S) :
    DifferentiableAt ℝ (d.sample m S H) r := by
  refine differentiableAt_pi.mpr fun i => differentiableAt_pi.mpr fun j => ?_
  simp_rw [sample_row]
  exact (t.diff hy (row j) i).comp r (t.base.pos_cd hy _).differentiableAt_one

variable [VaryAPI]

omit [Gas.CoreAPI] in
lemma recover (hy : r.1 ∈ d.span S) (g) :
    (FG m).dval g (d.sample m S H r) =
      fun i => Function.uncurry (deltaU S (H i)) (d.pos S r g) := by
  apply Grid.dval_scan
  intro i
  rw [FG_iff]
  conv => arg 2; ext g; rw [t.base.pos_rot hy g]
  exact (VaryAPI.response_poly t.base t.high100 t.seed100 i _ (t.base.leased hy 0 1)).2 _

lemma recover_shift (hy : r.1 ∈ d.span S) (g i s) :
    (FG m).dval g (spin (-w*s) (d.sample m S H r)) i =
      Function.uncurry (deltaU S (H i)) (redshift s (d.pos S r g)) := by
  rw [Grid.dval_spin, t.recover hy, redshift, Function.uncurry_apply_pair,
    ← dilate_apply _ (deltaU S (H i)),
    t.seed.toModeSeed.deltaU_wave (by decide) t.base t.high8, spin_eval, spin_eval,
    neg_mul, mul_neg]; rfl

lemma deriv_row (hy : r.1 ∈ d.span S) (i j) :
    let f := d.sample m S H
    HasDerivAt (fun s => Function.uncurry (deltaU S (H i)) (d.path S r (row j) s))
      (r.2 * angularD j (f r i) + (-w * J (f r) i j + Ray.sweep (d.q S) f r.1 r.2 i j)) 0 := by
  have l := deriv_channel j (d.along S (t.diff_sample hy)) i r.2 (-w)
  rw [line_zero] at l
  exact l.congr_of_eventuallyEq ((d.line_span S hy).mono fun _ h =>
    (t.recover_shift h _ _ _).symm)

omit [VaryAPI] in
lemma deriv_cart (hx : x ∈ lease) (hp : p ≠ 0) (i) :
    fderiv ℝ (Function.uncurry (deltaU S (H i))) (x,p) (vel (x,p) (mjet S.g x)) =
      2 * halfRate (x,p) (mjet S.g x) * deltaU S (H i) x p +
        2 * S.root x p * drive S (x,p) (mjet (H i).1 x) := by
  have hc := (t.seed.cd i).of_le (show (1 : ℕ∞ω) ≤ (101 : ℕ) by norm_num)
  have e := (t.sol i).forced x p hx.1 hp
  rw [t.base.drive_eq hx hp hc, Gas.transport, sub_eq_iff_eq_add'] at e
  rw [halfRate, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact e

variable [PlayAPI]

omit [VaryAPI] in
lemma deriv_cart_frame (hy : r.1 ∈ d.span S) (i j) :
    HasDerivAt (fun s => Function.uncurry (deltaU S (H i)) (d.path S r (row j) s))
      (2 * d.rate S r (row j) * d.sample m S H r i j +
        d.twice S r * (d.eta S r (row j) *
          drive S (d.pos S r (row j)) (mjet (H i).1 (d.point S r.1 (row j))))) 0 := by
  have e := t.base.along hy (row j) (t.diff hy (row j) i)
  have a : _ = 2 * halfRate (d.pos S r (row j)) (mjet S.g (d.point S r.1 (row j))) *
      Function.uncurry (deltaU S (H i)) (d.pos S r (row j)) +
      2 * Function.uncurry S.root (d.pos S r (row j)) *
        drive S (d.pos S r (row j)) (mjet (H i).1 (d.point S r.1 (row j))) :=
    t.deriv_cart (t.base.leased hy 0 (row j)) (t.base.dir_ne hy (row j)) i
  rw [sample_row,t.base.twice hy (row j),rate]
  rw [mul_left_comm, mul_assoc, mul_left_comm (2 * _), ← mul_add, ← a]
  exact e

variable {u : ℝ → Mv m} {v : Mv m}

lemma sweep_sample (hy : r.1 ∈ d.span S) (dv : HasDerivAt u v r.1)
    (e : ∀ i, ∀ᶠ t in 𝓝 r.1, Seen d S w i (H i).1 t (u t)) :
    Ray.sweep (d.q S) (d.sample m S H) r.1 r.2 =
    d.twice S r • d.stim S w r (u r.1,v) + d.adv S w 2 r (d.sample m S H r) := by
  funext i j
  have a := (t.deriv_row hy i j).unique (t.deriv_cart_frame hy i j)
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,adv_row,stim_row]
  rw [t.base.jet hy 0 _ (e i) dv]
  change _ = _ * (_ * drive _ _ (mjet (H i).1 (d.point S r.1 (row j)))) + _
  linear_combination a

end Trial

namespace Half

def error (d : Half) (S : Stage) (H : Duo Seed) (f : ℝ × ℝ → Fv m) (r : ℝ × ℝ) :=
  d.sample m S H r - d.twice S r • f r

end Half

namespace BaseShot

variable [PlayAPI]

lemma sweep_product (b : BaseShot n S) (hy : r.1 ∈ d.span S)
    {f : ℝ × ℝ → Fv m} (hf : DifferentiableAt ℝ f r) {v : Fv m}
    (eq : Ray.sweep (d.q S) f r.1 r.2 = v + d.adv S w 1 r (f r)) :
    Ray.sweep (d.q S) (fun r => d.twice S r • f r) r.1 r.2 =
    d.twice S r • v + d.adv S w 2 r (d.twice S r • f r) := by
  rw [Ray.sweep_smul _ (b.twice_cd hy).differentiableAt_one hf, eq,map_smul]
  funext i j
  rw [b.sweep_twice hy (row j)]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,adv_row,Prod.mk.eta]
  ring

end BaseShot

/-! ## Occupancy and comparison

A ray is called live if its signed energy is in the band. If there is
background matter in its direction, at least one of the two signed
representations is live. (At most one is, by symmetry of energy.) The
minus branch on E at or beyond the double horizon need not be
propagated: there is no matter there.
-/

def Half.shotF (d : Half) (S : Stage) := match d with
| past => S.shot.I.f
| late => S.shot.E.f

namespace BaseShot

variable (b : BaseShot n S)
include b

lemma frozen : S.shot.Frozen (-(2*S.b)) := b.dry.double.toFrozen

lemma rising : Ray.Rising (n+2 : ℕ) (past.q S) S.c :=
  Ray.rising_of_shot b.frozen (by simp) (fun _ => b.valid.qI_cd)

lemma horizon_zero (d : Half) : d.q S (d.horizon S) = 0 := by
  cases d
  · exact b.frozen.qI_c
  · exact b.dry.qE_zero.trans b.m

lemma h_zero : S.h = 0 := b.dry.double.h_zero b.m.ge

lemma positive_late (hy : y ∈ late.span S) (hne : y ≠ 0) : 0 < late.q S y :=
  b.dry.qE_pos_double b.m
    (by linarith only [b.true_late hy,b.dry.b_lt]) hy.2 hne

lemma nonneg_late (hy : y ∈ late.span S) : 0 ≤ late.q S y := by
  by_cases h : y = 0
  · subst y; exact (b.horizon_zero late).ge
  exact (b.positive_late hy h).le

lemma positive (hy : y ∈ d.span S) (ha : d.horizon S < y) : 0 < d.q S y := by
  cases d
  · exact b.frozen.qI_pos y ha hy
  · exact b.positive_late hy ha.ne'

lemma occupied (hy : y ∈ d.span S) (ht : d.twice S (y,z) ≠ 0) :
    z ≠ 0 ∧ d.shotF S y |z| ≠ 0 := by
  have a : ArcRoot (d.frame S y 1) (d.q S y) d.sign (S.B (d.point S y 1))
      (fun z => Real.exp (-0) * d.shotF S y z) := by
    cases d
    · exact b.valid.arcI (t := (0,y)) hy 1
    · exact b.valid.arcE (t := (0,y)) (b.true_late hy) hy.2 1
  have e := a.arc zero_lt_one (ax z)
  have hn : S.B (d.point S y 1) (d.mom S (y,z) 1) ≠ 0 :=
    div_ne_zero (right_ne_zero_of_mul ht)
      (mul_ne_zero (pow_ne_zero _ (rad_eq_zero.not.mpr (d.nonzero _ _ _)))
        (pow_ne_zero _ (rad_eq_zero.not.mpr (b.mom_ne hy 1))))
  have r : rad (ax z) = |z| := by
    simpa only [polarW_pi,neg_neg,abs_neg] using rad_polarW Real.pi (-z)
  rw [one_smul,r] at e
  refine ⟨fun hz => hn (e.trans ?_),fun hf => hn (e.trans ?_)⟩
  · simp [hz]
  · simp [hf]

lemma twice_zero (hy : y ∈ d.span S) : d.twice S (y,0) = 0 := by
  by_contra hn
  exact (b.occupied hy hn).1 rfl

lemma occupied_late (hy : y ∈ late.span S) (ht : late.twice S (y,z) ≠ 0) :
    Ray.Peak (late.q S y) |z| ∨ (Ray.Peak (late.q S y) (-|z|) ∧ 0 < y) := by
  have yl := b.true_late hy
  have occ := b.occupied hy ht
  change Ray.Peak (S.qE y) _ ∨ (Ray.Peak (S.qE y) _ ∧ _)
  rw [b.dry.qE_eq yl hy.2, ← b.h_zero]
  exact Ray.peak_E b.frozen (by linarith only [yl,b.dry.b_pos]) hy.2
    (by rw [show S.shot.h = 0 from b.h_zero, b.dry.double.value,b.m])
    (abs_pos.mpr occ.1) occ.2

lemma peak (hy : y ∈ d.span S) (ht : d.twice S (y,z) ≠ 0) :
    Ray.Peak (d.q S y) z ∨ Ray.Peak (d.q S y) (-z) := by
  have occ := b.occupied hy ht
  suffices Ray.Peak (d.q S y) |z| ∨ Ray.Peak (d.q S y) (-|z|) by
    rcases occ.1.lt_or_gt with hz|hz
    · rw [abs_of_neg hz,neg_neg] at this
      exact this.symm
    · rwa [abs_of_pos hz] at this
  cases d
  · exact Ray.peak_I b.frozen hy (abs_pos.mpr occ.1) occ.2
  · exact (b.occupied_late hy ht).imp_right And.left

lemma live_peak (hy : y ∈ d.span S) (hz : Ray.Live (d.q S y) z) (ht : d.twice S (y,z) ≠ 0) :
    Ray.Peak (d.q S y) z :=
  (b.peak hy ht).resolve_right (fun h => hz.opp h.live)

lemma vacant (hy : y ∈ d.span S) (hz : ¬Ray.Live (d.q S y) z)
    (hn : ¬Ray.Live (d.q S y) (-z)) : d.twice S (y,z) = 0 := by
  by_contra ht
  exact (b.peak hy ht).elim (fun h => hz h.live) (fun h => hn h.live)

lemma vacant_tail (hy : y ∈ late.span S) (hy0 : y ≤ 0) (hz : z < 0)
    (hl : Ray.Live (late.q S y) z) : late.twice S (y,z) = 0 := by
  by_contra ht
  have e := b.occupied_late hy ht
  rw [abs_of_neg hz] at e
  exact e.elim (fun h => hl.opp h.live) (fun h => hy0.not_gt h.2)

end BaseShot

/-! ## Comparison on an interval -/

/-- Domain for launch uniqueness. On I, must include the past. -/
structure Segment (d : Half) (S : Stage) (A : Set ℝ) : Prop where
  subset : A ⊆ d.span S
  connected : OrdConnected A
  launch : d.launch S ∈ A
  past : d = past → Iic S.c ⊆ A

variable {H : Duo Seed} {f : ℝ × ℝ → Fv m} {A : Set ℝ}

/-- Hypotheses at one radial level for comparison. -/
structure Tracing (d : Half) (S : Stage) (w : ℝ) (H : Duo Seed) (t : ℝ → Tv m)
    (f : ℝ × ℝ → Fv m) (y : ℝ) : Prop where
  seen : ∀ i, ∀ᶠ x in 𝓝 y, Seen d S w i (H i).1 x (Cell.value t x)
  dv : HasDerivAt (Cell.value t) (Cell.velocity t y) y
  diff : ∀ z, Ray.Live (d.q S y) z → DifferentiableAt ℝ f (y,z)
  sweep : ∀ z, Ray.Live (d.q S y) z →
    Ray.sweep (d.q S) f y z = d.stim S w (y,z) (Cell.value t y,Cell.velocity t y)
      + d.adv S w 1 (y,z) (f (y,z))

def Traced (d : Half) (S : Stage) (H : Duo Seed) (f : ℝ × ℝ → Fv m) (y : ℝ) : Prop :=
  ∀ z, Ray.Live (d.q S y) z → d.sample m S H (y,z) = d.twice S (y,z) • f (y,z)

namespace Trial
variable (h : Trial n m S w H)
include h

lemma dark [VaryAPI] (hy : r.1 ∈ d.span S) (hz : d.twice S r = 0) (i g) :
    Function.uncurry (deltaU S (H i)) (d.pos S r g) = 0 := by
  rw [h.base.twice hy g] at hz
  exact VaryAPI.deltaU_zero h.base h.high100 (h.seed100.toModeSeed.src i)
    _ _ (h.base.leased hy 0 g) ((mul_eq_zero.mp hz).resolve_left (by norm_num))

lemma sample_zero [VaryAPI] (hy : r.1 ∈ d.span S) (hz : d.twice S r = 0) :
    d.sample m S H r = 0 := by
  funext i j
  rw [sample_row,h.dark hy hz]
  rfl

lemma error_zero [VaryAPI] (hy : r.1 ∈ d.span S) (hz : d.twice S r = 0) :
    d.error S H f r = 0 := by rw [error,h.sample_zero hy hz,hz,zero_smul,sub_self]

lemma luminous [VaryAPI] (hy : y ∈ d.span S) (ht : Traced d S H f y)
    (hz : Ray.Live (d.q S y) z) (i g) :
    Function.uncurry (deltaU S (H i)) (d.pos S (y,z) g) =
      d.twice S (y,z) * (FG m).dval g (f (y,z)) i := by
  have e := h.recover (r := (y,z)) hy g
  rw [ht z hz,map_smul] at e
  exact congrFun e.symm i

variable [PlayAPI] [Gas.CoreAPI] [VaryAPI] {t : ℝ → Tv m}

lemma homogeneous (hA : A ⊆ d.span S) (ht : ∀ y ∈ A, Tracing d S w H t f y) :
    Ray.Homog (d.q S) A (d.adv S w 2) (d.error S H f) where
  dq hy := (h.base.station (hA hy)).cd_q.differentiableAt_one
  cont hy _ := h.base.adv_cont (hA hy) w 2
  diff hy hz := (h.diff_sample (hA hy)).sub
    (((h.base.twice_cd (hA hy)).differentiableAt_one).smul ((ht _ hy).diff _ hz))
  eqn {y z} hy hz := by
    have ym := hA hy
    let tr := ht y hy
    have df := tr.diff z hz
    unfold error
    rw [Ray.sweep_sub (g := fun r => d.twice S r • f r) _ (h.diff_sample ym)
      ((h.base.twice_cd ym).differentiableAt_one.smul df),
      h.sweep_sample (r := (y,z)) ym tr.dv tr.seen,
      h.base.sweep_product ym df (tr.sweep z hz),
      add_sub_add_left_eq_sub, map_sub]

theorem comparison (seg : Segment d S A) (ht : ∀ y ∈ A, Tracing d S w H t f y)
    (hl : Traced d S H f (d.launch S)) (hy : y ∈ A) :
    Traced d S H f y := by
  intro z hz
  have hm := h.homogeneous seg.subset ht
  have hc := h.base.launch_order d
  have hp x (hx : x ∈ A) := h.base.positive (seg.subset hx)
  suffices d.error S H f (y,z) = 0 from sub_eq_zero.mp this
  cases d
  · exact Ray.uniqueI hm seg.connected seg.launch hc (seg.past rfl)
      (fun _ hz => sub_eq_zero.mpr (hl _ hz)) h.base.rising hp hy hz
  · exact Ray.uniqueE hm seg.connected seg.launch hc
      (fun _ hz => sub_eq_zero.mpr (hl _ hz))
      (fun _ hx => h.base.nonneg_late (seg.subset hx)) hp
      (fun _ hy ha _ hz hl =>
        h.error_zero (seg.subset hy) (h.base.vacant_tail (seg.subset hy) ha hz hl))
      hy hz

end Trial

/-! ## Launch test -/

lemma launch_flip (S : Stage) : late.launch S = S.Y - S.mid := by
  rw [launch,Stage.mid]; ring

lemma BaseShot.flip (b : BaseShot n S) {x : ℝ} (hx : 0 < x) (hu : x < S.Y - S.c) (s g) :
    S.E.atFrame (s,x) g =
      S.I.atFrame (s + S.shot.w (S.Y-x), S.Y-x) g := by
  have yl : S.c < S.Y-x := by linarith only [hu]
  have yu : S.Y-x < S.Y-S.h := by rw [b.h_zero]; linarith only [hx]
  rw [b.dry.atFrame_match (by exact yl) (by exact yu)]
  simp

lemma BaseShot.tx_launch (b : BaseShot n S) (d : Half) (g) :
    tx 0 (sp (d.point S (d.launch S) g)) = d.point S (d.launch S) g := by
  cases d
  · exact b.dry.tx_labX 0 g
  · change tx 0 (sp (S.E.atFrame _ _)) = S.E.atFrame _ _
    rw [b.flip (b.launch_order late) (b.launch_mem late).2,launch_flip,sub_sub_cancel]
    exact b.dry.tx_labX _ g

namespace Trial

variable [Gas.CoreAPI] (t : Trial n m S w H)
include t

lemma sample_launch (d : Half) (z i j) :
    d.sample m S H (d.launch S,z) i j =
      d.twice S (d.launch S,z) *
        (H i).2 (sp (d.point S (d.launch S) (row j))) (d.pos S (d.launch S,z) (row j)).2 := by
  let x := d.point S (d.launch S) (row j)
  let p := (d.pos S (d.launch S,z) (row j)).2
  have e : deltaU S (H i) (tx 0 (sp x)) p =
      2 * (S.root (tx 0 (sp x)) p * (H i).2 (sp x) p) :=
    congrFun ((t.sol i).trace _) p
  rw [show tx 0 (sp x) = x from t.base.tx_launch d (row j), ← mul_assoc] at e
  rw [sample_row,t.base.twice (t.base.launch_mem d) (row j)]
  exact e

lemma launch_test
    (hf : ∀ z, Ray.Peak (d.q S (d.launch S)) z → ∀ i j,
      (H i).2 (sp (d.point S (d.launch S) (row j))) (d.pos S (d.launch S,z) (row j)).2 =
        f (d.launch S,z) i j) :
    Traced d S H f (d.launch S) := by
  intro z hz
  funext i j
  rw [t.sample_launch]
  change _ = _ * f _ i j
  by_cases h : d.twice S (d.launch S,z) = 0
  · simp [h]
  · rw [hf z (t.base.live_peak (t.base.launch_mem d) hz h)]

lemma launch_nil (hh : ∀ i, (H i).2 = 0)
    (hf : ∀ z, Ray.Live (d.q S (d.launch S)) z → f (d.launch S,z) = 0) :
    Traced d S H f (d.launch S) :=
  t.launch_test (fun z hz i j => by rw [hh,hf z hz.live]; rfl)

end Trial

/-! ## Duplication at zero temporal frequency -/

namespace Cell

def bothSheets (i : Fin 2) : Tv m →L[ℝ] Tv m :=
  ((twins i).prodMap (twin i)).prodMap (twin i)

lemma val_both (i) (v : Tv m) : val (bothSheets i v) = twins i (val v) := rfl
lemma slope_both (i) (v : Tv m) : slope (bothSheets i v) = twins i (slope v) := rfl

lemma norm_bothSheets (i) (v : Tv m) : ‖bothSheets i v‖ ≤ ‖v‖ := by
  have h (u : Tv m) : ‖u‖ = max ‖val u‖ ‖slope u‖ := norm_put (val u) (slope u)
  rw [h, h v,val_both,slope_both]
  exact max_le_max (norm_twins ..) (norm_twins ..)

end Cell

lemma Traced.repeat (tr : Traced d S H f y) (i) :
    Traced d S (fun _ => H i) (fun r => twin i (f r)) y := by
  intro z hz
  funext k j
  have e := congrFun (congrFun (tr z hz) i) j
  rw [sample_row] at e ⊢
  exact e

lemma Tracing.repeat {t : ℝ → Tv m} (tr : Tracing d S 0 H t f y)
    (b : BaseShot n S) (hy : y ∈ d.span S) (i) :
    Tracing d S 0 (fun _ => H i) (fun x => Cell.bothSheets i (t x))
      (fun r => twin i (f r)) y where
  seen k := (tr.seen i).mono fun _ e => e.twins k
  dv := (twins i).hasFDerivAt.comp_hasDerivAt _ tr.dv
  diff z hz := (twin i).differentiableAt.comp _ (tr.diff z hz)
  sweep z hz := by
    rw [Ray.sweep_clm _ _ (tr.diff z hz), tr.sweep z hz, map_add,
      ← b.stim_twins hy tr.dv (tr.seen i), adv_twin]
    rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Linear
