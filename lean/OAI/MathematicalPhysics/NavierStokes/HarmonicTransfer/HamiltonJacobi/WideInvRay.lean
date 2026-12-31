module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.HamiltonJacobiMotion
import OAI.Analysis.AsymptoticField.AnalyticDisc.Family
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Recover
import OAI.Analysis.AsymptoticField.OpenImage
import OAI.Analysis.AsymptoticField.CIWidth
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.Ultrametric
import OAI.Analysis.AsymptoticField.MVT
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.RestoringAngularDependence


open OAI.Analysis AsymptoticField.AnalyticDisc
open AsymptoticField.SmoothRepresentative
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.HamiltonJacobi

open AsymptoticField HarmonicTransfer.Frame Packet Set Filter Function
open scoped FastPack Topology

variable [Scale]

@[expose] public section

/-- Velocity admits near-translation coordinates. -/
def Charted (v : V) : Prop :=
  star v = v ∧ ∃ δ, star δ = δ ∧ Material v δ ∧ ‖Jac δ - idMat‖ < 1

/-- Retarded transports solvable in the symbol class. -/
def Onto (w : Width) (v : V) : Prop :=
  ∀ f, Good w f → ∃ g, Good w g ∧ along v g = f

/-- Solutions preserve analytic discs. For constant charted family this factors
through a single inverse (bounded linear). -/
def Stable (w : Width) (v : 𝓡 → V) : Prop :=
  ∀ g : 𝓡 → Qpkt, (∀ x, ‖x‖ < 1 → Good w (g x)) →
    Disc (fun x => along (v x) (g x)) → Disc g

/-- Earlier points in same lane. -/
structure Behind (x y : StripPoint) : Prop where
  mem : y ∈ qSlab.dom
  y_same : y.1.2 = x.1.2
  q_same : y.2 = x.2
  time : t y ≤ t x

/-- A backward region suitable for lanes with axial speed near c > 0. -/
structure Reaches (c : 𝓡) (x y : StripPoint) : Prop extends Behind x y where
  left : z y ≤ z x
  dist : ‖z x - z y‖ ≤ ‖emissionTimescale‖ * ‖c‖

/-- A neighborhood where solvability transfers by small perturbations,
absolute or relative to axial speed. -/
structure SweepChange (w : Width) (v u : V) : Prop where
  base : VMacro w v
  new : VMacro w u
  small :
    ‖u - v‖ ≤ Real.exp (-2) ∨
    ∀ x ∈ qSlab.dom, ∃ c : 𝓡, 0 < c ∧ ‖c‖ ≤ ‖P‖ ∧
      ∀ y, Behind x y →
        ‖ev y (v.1 - c • 1)‖ < ‖c‖ ∧
        ‖(ev y (u.1 - v.1), ev y (u.2 - v.2))‖ ≤ Real.exp (-20) * ‖c‖ ∧
        (‖B‖ < ‖z y‖ → ‖ev y (u.2 - v.2)‖ ≤ Real.exp (-2))

end

/-!
## Sweeping bounds along charted lanes

Evaluate on all sectors (arbitrary constant carrier phases), construct the
actual particle paths by inverting the material coordinates there, and
apply FTC; in the fast case use an integral weight centered at a time
of closest approach to zero.
-/

namespace Ray

abbrev R := 𝓡 × 𝓡
abbrev Z := 𝓡 × R

/-- Data for constructing one path. `x` is the endpoint, `χ` the sector;
the time interval `a` through now is buffered in an `OpenRep`
(so we can use a regular inverse there). -/
structure Lane where
  x : StripPoint
  hx : x ∈ qSlab.dom
  χ : Label →+ 𝓡
  U : Set 𝓡
  op : OpenRep U
  sub : U ⊆ timeTile.dom
  a : 𝓡
  ha : a ≤ t x
  early : a ≤ Time.start
  hI : Icc a (t x) ⊆ U
  v : V
  δ : V
  real : star v = v
  material : Material v δ
  small : ‖(grad δ.1, grad δ.2)‖ < 1

namespace Lane
variable (l : Lane) {s : 𝓡}

def y (p : Z) : StripPoint := (((p.1, p.2.1), l.x.1.2), l.x.2)
def phase (p : Z) := Label.angles p.2.2 0 + l.χ

/-- Arbitrary sectors at the target, rotating with the angle elsewhere. -/
def read (p : Z) : Qpkt →+* 𝓒 :=
  (Pack.sector (l.phase p)).toRingHom.comp (ev (l.y p))

theorem norm_read (p f) : ‖l.read p f‖ ≤ ‖f‖ :=
  (Pack.norm_sector_le ..).trans (norm_ev_le ..)

theorem mem {p} (h : p.1 ∈ l.U) : l.y p ∈ qSlab.dom :=
  ⟨⟨⟨l.sub h, trivial⟩, l.hx.1.2⟩, l.hx.2⟩

def spin (f : Qpkt) : Qpkt :=
  Pack.scale (fun i => wave (l.χ i)) (fun _ => (norm_wave _).le) f

theorem eq (p f) : l.read p f = eval (l.y p) p.2.2 (l.spin f) := by
  apply (Pack.hasSum_sector ..).unique
  simpa only [phase, spin, Pack.scale_apply, TrigonometricField.smul_apply, AddMonoidHom.add_apply,
    wave_add, smul_eq_mul, mul_assoc, Label.angles_apply, ev_apply, mul_zero, add_zero]
    using hasSum_eval (l.y p) p.2.2 (l.spin f)

theorem reg (f) : RegularOn (fun p => l.read p f) (l.U ×ˢ univ) := by
  have r : RegularOn (fun p => (l.y p, p.2.2)) (l.U ×ˢ univ) :=
    by unfold y; fun_prop
  exact ((reg_eval _).comp r (fun _ hp => ⟨l.mem hp.1, trivial⟩)).congr fun _ _ => l.eq ..

theorem pdspin (f) (r) : l.spin (pd r f) = pd r (l.spin f) :=
  (pd_scale _ _ _).symm

theorem daspin (f) : l.spin (da f) = da (l.spin f) :=
  Pack.ext fun i => smul_comm (wave (l.χ i)) (Label.im i) (f i)

def diff (f : Qpkt) (p : Z) (r : 𝓡) (u : R) : 𝓒 :=
  r • l.read p (dt f) + (u.1 • l.read p (dz f) + u.2 • l.read p (da f))

theorem deriv (f) {p : Z} (h : p.1 ∈ l.U) (r u) :
    HasRegularDerivAlongAt p (r, u) (fun q => l.read q f) (l.diff f p r u) := by
  have d : HasRegularDerivAlongAt p (r, u) (fun q => (l.y q, q.2.2)) (r • et + u.1 • ez, u.2) := by
    unfold y
    jets
    change ((((r, u.1), 0), 0), _) = (r • (((1, 0), 0), 0) + _ • (((0, 1), 0), 0), _)
    simp [Prod.smul_mk, Prod.mk_add_mk]
  simp only [diff, l.eq, dt, dz, l.pdspin, l.daspin]
  refine (HasRegularDerivAlongAt.comp (f := fun q => (l.y q, q.2.2))
    (diff_eval _ (l.mem h) _) d).of_eq ?_
  simp only [pd_add_dir, pd_smul_dir, algebraMap_smul, map_add, AlgHom.map_smul_of_tower, add_assoc]

/-! Sectorwise coordinate change on the transverse plane. -/

def offset (p : Z) : R := (cre (l.read p l.δ.1), cre (l.read p l.δ.2))
def slope (p : Z) (r : 𝓡) (u : R) : R :=
  (cre (l.diff l.δ.1 p r u), cre (l.diff l.δ.2 p r u))

theorem regular : RegularOn l.offset (l.U ×ˢ univ) :=
  (l.reg _).cre.prod (l.reg _).cre

theorem offset_deriv {p : Z} (h : p.1 ∈ l.U) (r u) :
    HasRegularDerivAlongAt p (r, u) l.offset (l.slope p r u) :=
  ((l.deriv _ h _ _).clm cre).prod ((l.deriv _ h _ _).clm cre)

def k := ‖(grad l.δ.1, grad l.δ.2)‖

theorem norm_diff (p u f) :
    ‖cre (l.diff f p 0 u)‖ ≤ ‖u‖ * ‖grad f‖ := by
  apply (norm_cre_le _).trans
  simp only [diff, zero_smul, zero_add]
  exact um_add
    (norm_smul_le_of_le (norm_fst_le _) ((l.norm_read ..).trans (norm_fst_le (grad f))))
    (norm_smul_le_of_le (norm_snd_le _) ((l.norm_read ..).trans (norm_snd_le (grad f))))

theorem norm_slope (p u) : ‖l.slope p 0 u‖ ≤ l.k * ‖u‖ := by
  rw [mul_comm]
  exact max_le
    ((l.norm_diff ..).trans (mul_le_mul_of_nonneg_left (norm_fst_le (vgrad l.δ)) (norm_nonneg _)))
    ((l.norm_diff ..).trans (mul_le_mul_of_nonneg_left (norm_snd_le (vgrad l.δ)) (norm_nonneg _)))

theorem slope_lip (p r u v) :
    ‖l.slope p r u - l.slope p r v‖ ≤ l.k * ‖u - v‖ := by
  have e (f) : l.diff f p r u - l.diff f p r v = l.diff f p 0 (u - v) := by
    simp [diff, sub_smul, add_sub_add_comm]
  simpa only [slope, ← e, map_sub] using! l.norm_slope p (u - v)

theorem slope_bij (p r) : Bijective (fun u => u + l.slope p r u) :=
  (um_perturb l.small (l.slope_lip p r)).2

theorem offset_lip (h : s ∈ l.U) (u v : R) :
    ‖l.offset (s, u) - l.offset (s, v)‖ ≤ l.k * ‖u - v‖ := by
  have q : NearlyInternalOn (fun c => l.offset (s, v + c • (u - v))) (uIcc (0 : 𝓡) 1) :=
    l.regular.ni.comp (.prod (.const s) (.add (.const v) (.smul .id (.const _))))
      (fun _ _ => ⟨h, trivial⟩)
  simpa using q.norm_sub_le' (fun _ _ =>
    ((l.offset_deriv h _ _).comp_hasDerivAt ((hasDerivAt_const _ s).prodMk
      (dc_affine v (u - v) _))).hasDerivWithinAt) (fun _ _ => l.norm_slope ..)

def fix (s : 𝓡) (u : R) := u + l.offset (s, u)

theorem fix_regular : RegularOn (uncurry l.fix) (l.U ×ˢ univ) :=
  RegularOn.id.snd.add l.regular

theorem bij (h : s ∈ l.U) : Bijective (l.fix s) :=
  (um_perturb l.small (l.offset_lip h)).2

theorem nonsingular (h : s ∈ l.U) (u : R) :
    Bijective (fderiv 𝓡 (l.fix s) u) := by
  have e (w : R) : fderiv 𝓡 (l.fix s) u w = w + l.slope (s, u) 0 w := by
    rw [← dirDerivWithin_univ]
    exact (HasRegularDerivAlongAt.id.add ((l.offset_deriv h _ _).comp
      ((HasRegularDerivAlongAt.const s).prod HasRegularDerivAlongAt.id))).eqn
  rw [funext e]; exact l.slope_bij ..

/-! The path and motion. -/

def target := l.fix (t l.x) (z l.x, 0)

def path (s : 𝓡) : R := invFun (l.fix s) l.target
def pt (s : 𝓡) : Z := (s, l.path s)
def value (f) (s) := l.read (l.pt s) f
def vel (s : 𝓡) : R := (cre (l.value l.v.1 s), cre (l.value l.v.2 s))

theorem path_now : l.path (t l.x) = (z l.x, 0) :=
  leftInverse_invFun (l.bij (l.hI ⟨l.ha, le_rfl⟩)).1 _

theorem path_fix (h : s ∈ l.U) : l.path s + l.offset (l.pt s) = l.target :=
  rightInverse_invFun (l.bij h).2 _

theorem value_now (f) : l.value f (t l.x) = Pack.sector l.χ (ev l.x f) := by
  simp only [value, read, pt, phase, l.path_now, Label.angles_zero, zero_add]
  rfl

theorem path_reg : RegularOn l.path l.U := by
  unfold path
  -- Elaborate the composition first (avoid expensive backward unification).
  have h := (l.fix_regular.invFun_fiber l.op (fun _ => l.bij) (fun _ => l.nonsingular)).comp
    (.prod (S := l.U) .id (.const l.target)) (fun _ h => ⟨h, trivial⟩)
  exact h

theorem value_reg (f) : RegularOn (l.value f) l.U :=
  (l.reg _).comp (.prod .id l.path_reg) (fun _ h => ⟨h, trivial⟩)

theorem real_read {f} (hf : star f = f) (p) :
    (cre (l.read p f) : 𝓒) = l.read p f := by
  apply ofReal_cre
  change star (Pack.sector (l.phase p) (ev (l.y p) f)) = Pack.sector _ _
  simp only [← Pack.sector_star, ← ev_star, hf]

theorem flow (f) :
    l.diff f (l.pt s) 1 (l.vel s) = l.value (along l.v f) s := by
  simp only [diff, map_one, one_mul, vel, value, along_formula,
    map_add, map_mul, Algebra.smul_def,
    l.real_read (f := l.v.1) (congrArg Prod.fst l.real),
    l.real_read (f := l.v.2) (congrArg Prod.snd l.real)]

theorem slope_vel :
    l.slope (l.pt s) 1 (l.vel s) = -l.vel s := by
  simp only [slope, l.flow, l.material.fst, l.material.snd]
  simp only [vel, value, map_neg]; rfl

theorem path_deriv (h : s ∈ l.U) : HasDerivAt l.path (l.vel s) s := by
  obtain ⟨w, hw⟩ : ∃ w, HasDerivAt l.path w s :=
    ⟨_, (l.path_reg.diff.differentiableAt (l.op.isOpen.mem_nhds h)).hasDerivAt⟩
  have hp : HasDerivAt l.pt (1, w) s := (hasDerivAt_id' s).prodMk hw
  have e : w + l.slope (l.pt s) 1 w = 0 :=
    (hw.add ((l.offset_deriv h _ _).comp_hasDerivAt hp)).unique
      ((hasDerivAt_const s l.target).congr_of_eventuallyEq
        ((l.op.isOpen.eventually_mem h).mono fun _ ha => l.path_fix ha))
  have hwv : w = l.vel s :=
    (l.slope_bij (l.pt s) 1).1 (by dsimp only; rw [e, l.slope_vel, add_neg_cancel])
  rwa [← hwv]

theorem value_deriv (f) (h : s ∈ l.U) :
    HasDerivAt (l.value f) (l.value (along l.v f) s) s := by
  rw [← l.flow]
  exact (l.deriv _ h _ _).comp_hasDerivAt (p := l.pt) ((hasDerivAt_id' s).prodMk (l.path_deriv h))

def pos (s) := l.y (l.pt s)
def zz (s) := z (l.pos s)

theorem zz_reg : RegularOn l.zz l.U := l.path_reg.fst

theorem zz_deriv (h : s ∈ l.U) : HasDerivAt l.zz (l.vel s).1 s :=
  (ContinuousLinearMap.fst 𝓡 𝓡 𝓡).hasFDerivAt.comp_hasDerivAt _ (l.path_deriv h)

theorem zz_now : l.zz (t l.x) = z l.x := congrArg Prod.fst l.path_now

theorem read_smul (p) (c : 𝓡) (f) : l.read p (c • f) = c • l.read p f :=
  (Pack.sector (l.phase p)).map_smul_of_tower c (ev (l.y p) f)

/-! Ray bounds, from an initial time `a`. -/

theorem norm_value_le (f s) : ‖l.value f s‖ ≤ ‖ev (l.pos s) f‖ :=
  Pack.norm_sector_le ..

theorem behind (hs : s ∈ Icc l.a (t l.x)) : Behind l.x (l.pos s) :=
  ⟨l.mem (l.hI hs), rfl, rfl, hs.2⟩

variable {g : Qpkt} {M : ℝ}

theorem estimate (h₀ : ‖ev (l.pos l.a) g‖ ≤ M) (p : 𝓡)
    (h : ∀ s ∈ Icc l.a (t l.x), ‖s - p‖ * ‖ev (l.pos s) (along l.v g)‖ ≤ M) :
    ‖Pack.sector l.χ (ev l.x g)‖ ≤ M := by
  rw [← l.value_now]
  refine um_pass ?_ ((l.norm_value_le ..).trans h₀)
  have hs := show uIcc l.a (t l.x) ⊆ l.U by simpa only [uIcc_of_le l.ha] using l.hI
  rw [← intervalIntegral_eq_sub ((l.value_reg g).ni.mono hs)
    (fun _ hr => (l.value_deriv g (hs hr)).hasDerivWithinAt)]
  refine norm_intervalIntegral_le_of_centers ((l.value_reg _).ni.mono hs) {p} ?_
  rw [uIcc_of_le l.ha]
  exact fun s hs => ⟨p, by simp, by trop [h s hs, l.norm_value_le (along l.v g) s]⟩

variable {c : 𝓡} (hc : 0 < c)
  (hvel : ∀ y, Behind l.x y → ‖ev y (l.v.1 - c • 1)‖ < ‖c‖)
include hc hvel

omit hc in
theorem close (hs : s ∈ Icc l.a (t l.x)) : ‖(l.vel s).1 - c‖ < ‖c‖ := by
  have h := (norm_cre_le _).trans_lt ((l.norm_value_le ..).trans_lt
    (hvel _ (l.behind hs)))
  simpa only [vel, value, map_sub, read_smul, map_one, map_smul, cre_one, smul_eq_mul, mul_one]
    using h

theorem ray {r} (hs : s ∈ Icc l.a (t l.x)) (hr : r ∈ Icc l.a (t l.x)) :
    ‖l.zz r - l.zz s‖ = ‖r - s‖ * ‖c‖ ∧ (s ≤ r → l.zz s ≤ l.zz r) := by
  have hi := uIcc_subset_Icc hs hr
  obtain ⟨x, hx, e⟩ := (l.zz_reg.ni.mono (hi.trans l.hI)).mvt
    (fun _ hy => l.zz_deriv (l.hI (hi hy)))
  have h := l.close hvel (hi hx)
  constructor
  · rw [e, norm_mul, um_eq_of_near h, mul_comm]
  intro hsr
  rw [← sub_nonneg, e]
  refine mul_nonneg ?_ (sub_nonneg.mpr hsr)
  rw [norm_sub_rev] at h
  exact le_of_not_gt fun lt => h.not_ge (AsymptoticField.norm_mono hc.le
    (le_sub_iff_add_le.mpr (add_le_of_nonpos_right lt.le)))

theorem reach (hs : s ∈ Icc l.a (t l.x)) : Reaches c l.x (l.pos s) := by
  have ht : t l.x ∈ Icc l.a (t l.x) := ⟨l.ha, le_rfl⟩
  have r := l.ray hc hvel hs ht
  refine ⟨l.behind hs, (r.2 hs.2).trans_eq l.zz_now, ?_⟩
  change ‖_ - l.zz s‖ ≤ _
  rw [← l.zz_now, r.1]
  gcongr
  exact um_sub (Time.norm_le (l.sub (l.hI ht))) (Time.norm_le (l.sub (l.hI hs)))

end Lane

theorem exists_lane {v} (hv : Charted v) {x} (hx : x ∈ qSlab.dom) (χ) :
    ∃ l : Lane, x = l.x ∧ χ = l.χ ∧ v = l.v := by
  obtain ⟨hr, δ, _, hm, hj⟩ := hv
  rw [Jac, add_sub_cancel_left] at hj
  have ht := Panel.t_dom hx
  let a := min (t x) Time.start
  have ha : a ∈ timeTile.dom := min_rec (fun _ => ht) (fun _ => Time.start_mem)
  have atx : a ≤ t x := min_le_left ..
  obtain ⟨d, hlt, hd⟩ := (timeTile.isOpen.eventually_mem ha).exists_lt
  obtain ⟨e, hgt, he⟩ := (timeTile.isOpen.eventually_mem ht).exists_gt
  have sub := Icc_subset_Ioo hlt hgt
  have hu := Ioo_subset_Icc_self.trans (Time.ordConnected.out hd he)
  exact ⟨⟨x, hx, χ, _, .Ioo _ _, hu, a, atx, min_le_right .., sub, v, δ, hr, hm, hj⟩,
    rfl, rfl, rfl⟩

end Ray

/-! ### Main estimates -/

@[expose] public section

open Ray

theorem Charted.back {v} (hv : Charted v) {x} (hx : x ∈ qSlab.dom)
    {g : Qpkt} {M : ℝ}
    (h₀ : ∀ y, Behind x y → t y ≤ Time.start → ‖ev y g‖ ≤ M)
    (h : ∀ y, Behind x y → ‖emissionTimescale‖ * ‖ev y (along v g)‖ ≤ M) :
    ‖ev x g‖ ≤ M := by
  refine Pack.norm_le_sector fun χ => ?_
  obtain ⟨l, rfl, rfl, rfl⟩ := exists_lane hv hx χ
  exact l.estimate (h₀ _ (l.behind ⟨le_rfl, l.ha⟩) l.early) 0 fun _ hs => by
    rw [sub_zero]
    trop [Time.norm_le (l.sub (l.hI hs)), h _ (l.behind hs)]

theorem Charted.sweep {v} (hv : Charted v) {x} (hx : x ∈ qSlab.dom)
    {c : 𝓡} (hc : 0 < c)
    (hvel : ∀ y, Behind x y → ‖ev y (v.1 - c • 1)‖ < ‖c‖)
    {g : Qpkt} {M : ℝ} (hM : 0 ≤ M)
    (h₀ : ∀ y, Reaches c x y → t y ≤ Time.start → ‖ev y g‖ ≤ M)
    (h : ∀ y, Reaches c x y →
      min (‖emissionTimescale‖ * ‖c‖) ‖z y‖ * ‖ev y (along v g)‖ ≤ M * ‖c‖) :
    ‖ev x g‖ ≤ M := by
  refine Pack.norm_le_sector fun χ => ?_
  obtain ⟨l, rfl, rfl, rfl⟩ := exists_lane hv hx χ
  obtain ⟨p, hp, hm⟩ := kSet_Icc.exists_min_norm (nonempty_Icc.mpr l.ha)
    (l.zz_reg.ni.mono l.hI)
  refine l.estimate (h₀ _ (l.reach hc hvel ⟨le_rfl, l.ha⟩) l.early) p fun s hs => ?_
  have e := h _ (l.reach hc hvel hs)
  change min _ ‖l.zz s‖ * _ ≤ _ at e
  trop [hM, norm_pos_iff.mpr hc.ne', hm s hs, e, (l.ray hc hvel hp hs).1,
    Time.norm_le (l.sub (l.hI hs)), Time.norm_le (l.sub (l.hI hp))]

theorem Charted.bound {v} (hv : Charted v) {g : Qpkt} (hg : Silent g) :
    ‖g‖ ≤ ‖emissionTimescale‖ * ‖along v g‖ := by
  refine norm_le_ev fun x hx => hv.back hx (fun y hy he => Pack.norm_le fun i => ?_)
    (fun _ _ => mul_le_mul_of_nonneg_left (norm_ev_le ..) (norm_nonneg _))
  rw [ev_apply, hg _ _ hy.mem (early_start.mono he), norm_zero]
  positivity

theorem Charted.stable {v} : Charted v → ∀ w, Stable w (fun _ => v) := by
  intro hv w g hg hd
  let S : Submodule 𝓡 Qpkt :=
    { carrier := {f | Silent f}
      zero_mem' := Silent.zero
      add_mem' := Silent.add
      smul_mem' := fun a _ h => Silent.smul h a }
  obtain ⟨f, df, e⟩ := Disc.lift_of_detect (f := g) S (fun _ h => (hg _ h).silent)
    ((along v).restrictScalars 𝓡) (C := ‖emissionTimescale‖) (by trop)
    (fun _ hy => (hv.bound hy).trans_eq (mul_comm ..)) hd
  exact (df.map S.subtypeL).congr e

variable {v δ : V} {w : Width} {f g : Qpkt}

theorem Material.charted (h : Material v δ) (hv : VMacro w v)
    (hd : VMacro w δ) (hj : ‖Jac δ - idMat‖ < 1) : Charted v :=
  ⟨hv.star_eq, δ, hd.star_eq, h, hj⟩

/-- The unique early-zero solution, if it exists. -/
def ret (v : V) (f : Qpkt) : Qpkt :=
  Classical.epsilon fun g => Silent g ∧ along v g = f

namespace Charted
variable (h : Charted v)
include h

theorem uniqueness (hf : Silent f) (hg : Silent g) (e : along v f = along v g) : f = g :=
  sub_eq_zero.mp (norm_le_zero_iff.mp <| by simpa [e] using h.bound (hf.sub hg))

theorem left (hf : Silent f) : ret v (along v f) = f :=
  let h' := Classical.epsilon_spec
    (show ∃ g, Silent g ∧ along v g = along v f from ⟨_, hf, rfl⟩)
  h.uniqueness h'.1 hf h'.2

theorem ret_spec (ho : Onto w v) (hf : Good w f) :
    Good w (ret v f) ∧ along v (ret v f) = f := by
  obtain ⟨g, hg, rfl⟩ := ho f hf
  rw [h.left hg.silent]
  exact ⟨hg, rfl⟩

end Charted

theorem Stable.ret {u : 𝓡 → V} {j : 𝓡 → Qpkt}
    (h : Stable w u)
    (hc : ∀ x, ‖x‖ < 1 → Charted (u x))
    (ho : ∀ x, ‖x‖ < 1 → Onto w (u x))
    (hj : ∀ x, ‖x‖ < 1 → Good w (j x)) (hd : Disc j) :
    Disc (fun x => ret (u x) (j x)) :=
  have eq := fun x hx => (hc x hx).ret_spec (ho x hx) (hj x hx)
  h _ (fun x hx => (eq x hx).1) (hd.congr fun x hx => (eq x hx).2.symm)

end

/-!
## Passage to nearby sweeps

Perturbative sweeping is again a contraction; in fast lanes, use
one-sided weighted ray bounds and exterior decay to pay for speed.
-/

variable {w : Width} {v u : V}

namespace Change

variable {f g : Qpkt}

theorem rate_bound (w : Width) (z : 𝓡) {c : 𝓡} (hc : ‖c‖ ≤ ‖P‖) :
    min (‖emissionTimescale‖ * ‖c‖) ‖z‖ * zRate w z ≤ ‖emissionTimescale‖ ^ 2 := by
  cases w <;> simp only [zRate, Width.zNum, Width.zMax, Width.zFar]
  · trop [hc]
  · split <;> trop [hc]

theorem dz_far (hf : Good w f) {y} (hy : y ∈ qSlab.dom) (hz : ‖B‖ < ‖z y‖) :
    ‖ev y (dz f)‖ ≤ zRate w (z y) * ‖f‖ := by
  refine Pack.norm_le fun i => ?_
  change ‖TrigonometricField.dz (f i) y‖ ≤ _
  by_cases e : TrigonometricField.dz (f i) y = 0
  · rw [e, norm_zero]; exact mul_nonneg (zRate_pos ..).le (norm_nonneg _)
  have h := (hf.macro.z i).dz_sub hy (fun _ _ => Packet.norm_at_le ..)
  rw [hf.dz.macro.core.κ_far (i := i) hy hz e] at h
  simpa using h

abbrev k : ℝ := Real.exp (-0.5)

omit [Scale] in
lemma klt : k < 1 := Real.exp_lt_one_iff.mpr (by norm_num)

variable (ho : Onto w v) (hv : Charted v) (h : SweepChange w v u)

include hv h in
theorem bound (hf : Good w f) (hg : Silent g) (e : along v g = dot (v - u) (grad f)) :
    ‖g‖ ≤ k * ‖f‖ := by
  rcases h.small with hd | hd
  · apply (hv.bound hg).trans
    rw [norm_sub_rev] at hd
    rw [e]
    trop [norm_dot_le hd (gradCost (le_refl ‖f‖))]
  refine Packet.norm_le_ev fun x hx => ?_
  obtain ⟨c, hc, hb, a⟩ := hd x hx
  refine hv.sweep hx hc (fun y hy => (a y hy).1) (by positivity) ?_ ?_
  · intro y hy ht
    exact Pack.norm_le fun i => by
      rw [ev_apply, hg i y hy.mem (early_start.mono ht), norm_zero]; positivity
  intro y hy
  obtain ⟨h₁, h₂⟩ := (a y hy.toBehind).2
  -- Inside the core use relative smallness. Outside:
  -- axial derivative rate times effective sweep length takes care
  -- of the axial component; angular perturbation is absolutely small.
  rw [← neg_sub, neg_dot] at e
  simp only [e, dot, Prod.fst_sub, Prod.snd_sub, grad_fst, grad_snd,
    RingHom.map_neg, RingHom.map_add, RingHom.map_mul, norm_neg]
  simp only [Prod.norm_def] at h₁
  have ha : ‖ev y (da f)‖ ≤ ‖f‖ := (norm_ev_le ..).trans (da_bound _)
  rcases lt_or_ge ‖B‖ ‖z y‖ with hz | hz
  · trop [h₁, h₂ hz, dz_far hf hy.mem hz, ha, rate_bound w (z y) hb, zRate_pos w (z y)]
  · trop [h₁, hz, (norm_ev_le y _).trans (Packet.dz_bound f), ha]

def step (v u : V) (f g : Qpkt) := ret v (f + dot (v - u) (grad g))

variable (hf : Good w f)

include ho hv h hf

theorem spec (hg : Good w g) :
    Good w (step v u f g) ∧ along v (step v u f g) = f + dot (v - u) (grad g) :=
  hv.ret_spec ho (hf.add ((h.base.sub h.new).dot_good hg.grad))

omit ho hv h hf in
theorem diff : along v g = along u g + dot (v - u) (grad g) := by
  simp only [along_apply, sub_dot, add_assoc, add_sub_cancel]

theorem solve : (∃ g, Good w g ∧ along u g = f) ∧
    ∀ g, Good w g → along u g = f →
      Tendsto (fun n => (step v u f)^[n] 0) atTop (𝓝 g) := by
  have ctr (a) (ha : Good w a) (b) (hb : Good w b) :
      ‖step v u f a - step v u f b‖ ≤ k * ‖a - b‖ := by
    obtain ⟨ga, ea⟩ := spec ho hv h hf ha
    obtain ⟨gb, eb⟩ := spec ho hv h hf hb
    refine bound hv h (ha.sub hb) (ga.sub gb).silent ?_
    simp only [map_sub, ea, eb, dot_sub, add_sub_add_left_eq_sub]
  obtain ⟨g, hg, e, ht⟩ := exists_fix_norm isClosed_good.isComplete Good.zero
    (fun _ hg => (spec ho hv h hf hg).1) klt ctr
  have d := (spec ho hv h hf hg).2
  rw [e, diff (u := u), add_left_inj] at d
  refine ⟨⟨g, hg, d⟩, fun z hz ez => ?_⟩
  suffices g = z by rwa [← this]
  have cost := bound hv h (hg.sub hz) (hg.sub hz).silent (by
    rw [diff (u := u), map_sub, d, ez, sub_self, zero_add])
  by_contra n
  exact cost.not_gt (mul_lt_of_lt_one_left
    (norm_pos_iff.mpr (sub_ne_zero.mpr n)) klt)

end Change

open Change

public theorem Stable.transfer {v u : 𝓡 → V} (st : Stable w v)
    (ho : ∀ x, ‖x‖ < 1 → Onto w (v x)) (hv : ∀ x, ‖x‖ < 1 → Charted (v x))
    (dv : Disc v) (du : Disc u)
    (h : ∀ x, ‖x‖ < 1 → SweepChange w (v x) (u x)) : Stable w u := by
  intro g hg dg
  let f x := along (u x) (g x)
  have hf (x) (hx : ‖x‖ < 1) : Good w (f x) := by
    simp only [f, along_apply]
    exact (hg x hx).dt.add ((h x hx).new.dot_good (hg x hx).grad)
  refine disc_iter
    (fun x hx => (solve (ho x hx) (hv x hx) (h x hx) (hf x hx)).2 _ (hg x hx) rfl)
    (Good w) .zero fun j d e => ?_
  have hj := fun x hx => spec (ho x hx) (hv x hx) (h x hx) (hf x hx) (e x hx)
  exact ⟨st _ (fun x hx => (hj x hx).1)
      ((dg.add (Asymptotic.Disc.dot_pair (dv.sub du)
        (d.cmap grad))).congr fun x hx => (hj x hx).2.symm),
    fun x hx => (hj x hx).1⟩

public theorem Onto.transfer : Onto w v → Charted v → SweepChange w v u → Onto w u :=
  fun ho hv h _ hf => (solve ho hv h hf).1

public theorem Onto.stable {u : 𝓡 → V} : Onto w v → Charted v → Disc u →
    (∀ x, ‖x‖ < 1 → SweepChange w v (u x)) → Stable w u :=
  fun ho hv => (hv.stable _).transfer (fun _ _ => ho) (fun _ _ => hv) (.const _)

end HarmonicTransfer.HamiltonJacobi

end

end OAI.MathematicalPhysics.NavierStokes
