module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KV.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Screen
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManInverse
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphere

/-!
# Cylinder conformal Killing fields

Check on completeness of the list of generators for the boundary charges
of the reflecting version: all conformal Killing fields on the marked
cylinder are given by `ckv`.

We give the elementary maximal-dimension argument. On any connected open
set in a conformally flat chart, a solution is determined by ten numbers
at any one point: the field, its dilation (common diagonal derivative),
three cyclic off-diagonal derivatives, and the gradient of its dilation.
Hence global unique continuation just by connectedness. The ten explicit
fields are independent, so that's all.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

noncomputable section

open Set Filter ChargeVec
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology

@[expose] public def IsCKV (Y : cyl → V 3) : Prop :=
  ∃ w, KV.IsCK cyl cylMetric Y w

namespace CKV

local notation "E" => V 3
local notation "I" => Fin 3
local notation "sg" => Record.sign

lemma sg_ne (i : I) : sg i ≠ 0 := by
  rw [Record.sign, eta, Matrix.diagonal_apply_eq]
  split <;> simp

lemma sg_one : sg 1 = 1 := by simp [Record.sign, eta]

section Flat
open Extensions

-- Components with index lowered by eta

abbrev Forms := I → E → ℝ

def J (f : Forms) (i j : I) := pd j (f i)
def d (f : Forms) := J f 1 1
def read (f : Forms) (x : E) : ChargeVec :=
  (d f x, (fun i => f i x), (fun i => J f i (i + 1) x), (fun i => pd i (d f) x))

structure Sol (U : Set E) (f : Forms) : Prop where
  op : IsOpen U
  pc : IsPreconnected U
  cd (i) : ContDiffOn ℝ ∞ (f i) U
  diag (i) : EqOn (J f i i) (fun x => sg i * d f x) U
  off {i j} : i ≠ j → EqOn (J f i j) (-(J f j i)) U

namespace Sol

variable {U : Set E} {f g : Forms} (h : Sol U f) {i j k : I} {x : E}
include h

lemma cdJ (i j : I) : ContDiffOn ℝ ∞ (J f i j) U :=
  (h.cd i).pd h.op j (by simp)

lemma cdd : ContDiffOn ℝ ∞ (d f) U := h.cdJ 1 1

lemma comm (hx : x ∈ U) (i j k : I) : pd k (J f i j) x = pd j (J f i k) x :=
  pd_comm (((h.cd i).contDiffAt (h.op.mem_nhds hx)).of_le (by decide)) k j

lemma flip (hx : x ∈ U) (hij : i ≠ j) (k : I) : pd k (J f i j) x = -pd k (J f j i) x :=
  ((h.off hij).pd h.op k hx).trans pd_neg

lemma first (i j : I) : EqOn (pd i (J f i j)) (fun x => sg i * pd j (d f) x) U := by
  intro x hx
  rw [h.comm hx, (h.diag i).pd h.op j hx, pd_const_mul]

lemma second (hij : i ≠ j) :
    EqOn (pd j (J f i j)) (fun x => -sg j * pd i (d f) x) U := by
  intro x hx
  rw [h.flip hx hij, h.first j i hx]
  exact (neg_mul ..).symm

lemma third (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : EqOn (pd k (J f i j)) 0 U := by
  intro x hx
  have e : pd k (J f i j) x = -pd k (J f i j) x := calc
    _ = -pd i (J f j k) x := (h.flip hx hij _).trans (congrArg Neg.neg (h.comm hx ..))
    _ = pd j (J f k i) x := by rw [h.flip hx hjk, neg_neg, h.comm hx]
    _ = _ := (h.flip hx hik.symm _).trans (congrArg Neg.neg (h.comm hx ..))
  exact neg_eq_self.mp e.symm

lemma twice (hx : x ∈ U) (i j k : I) :
    sg i * pd k (pd j (d f)) x = pd i (pd k (J f i j)) x := by
  have cd := (h.cdJ i j).contDiffAt (h.op.mem_nhds hx)
  rw [pd_comm (cd.of_le (by decide)) i k, (h.first i j).pd h.op k hx, pd_const_mul]

lemma vanished (hx : x ∈ U) (j k : I) : pd k (pd j (d f)) x = 0 := by
  by_cases hjk : j = k
  · subst k
    let a (i : I) := pd i (pd i (d f)) x / sg i
    have flip (i j : I) (hij : i ≠ j) : a i = -a j := by
      have e := h.twice hx i j j
      rw [(h.second hij).pd h.op i hx, pd_const_mul] at e
      unfold a
      rw [← neg_div, div_eq_div_iff (sg_ne _) (sg_ne _)]
      linear_combination e
    obtain ⟨i, k, hji, hik, hkj⟩ :
        ∃ i k, j ≠ i ∧ i ≠ k ∧ k ≠ j := by revert j; decide
    have e : a j = 0 := by
      linarith only [flip j i hji, flip i k hik, flip k j hkj]
    exact (div_eq_zero_iff.mp e).resolve_right (sg_ne _)
  · obtain ⟨i, hij, hik⟩ : ∃ i, i ≠ j ∧ i ≠ k := by revert j k; decide
    have e := h.twice hx i j k
    rw [(h.third hij hik hjk).pd h.op i hx, pd_zero] at e
    exact (mul_eq_zero.mp e).resolve_left (sg_ne _)

lemma same (hg : Sol U g) (hx : x ∈ U) (he : read f x = read g x) :
    ∀ i, EqOn (f i) (g i) U := by
  have step {a b : E → ℝ} (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U)
      (e : a x = b x) (e' : ∀ i, EqOn (pd i a) (pd i b) U) : EqOn a b U := by
    apply h.op.eqOn_of_fderiv_eq h.pc (ha.differentiableOn (by decide))
      (hb.differentiableOn (by decide)) _ hx e
    intro y hy
    refine ContinuousLinearMap.ext fun v => ?_
    rw [fderiv_apply_eq_sum_pd, fderiv_apply_eq_sum_pd]
    exact Finset.sum_congr rfl fun i _ => by rw [e' i hy]
  have ed' (i : I) : EqOn (pd i (d f)) (pd i (d g)) U :=
    step (h.cdd.pd h.op i (by simp)) (hg.cdd.pd h.op i (by simp))
      (congrArg (fun v => v.2.2.2 i) he) fun j _ hy => by rw [h.vanished hy, hg.vanished hy]
  have ed := step h.cdd hg.cdd (congrArg Prod.fst he) ed'
  have ej (i j : I) : EqOn (J f i j) (J g i j) U := by
    by_cases hij : i = j
    · subst j
      intro y hy
      rw [h.diag i hy, hg.diag i hy]
      exact congrArg _ (ed hy)
    refine step (h.cdJ i j) (hg.cdJ i j) ?_ ?_
    · have init (k : I) : J f k (k + 1) x = J g k (k + 1) x :=
        congrArg (fun v => v.2.2.1 k) he
      have : j = i + 1 ∨ i = j + 1 := by revert i j; decide
      rcases this with rfl | rfl
      · exact init i
      · rw [h.off hij hx, hg.off hij hx, Pi.neg_apply, Pi.neg_apply, init]
    · intro k y hy
      by_cases hik : i = k
      · subst k
        rw [h.first i j hy, hg.first i j hy]
        exact congrArg _ (ed' j hy)
      by_cases hjk : j = k
      · subst k
        rw [h.second hij hy, hg.second hij hy]
        exact congrArg _ (ed' i hy)
      rw [h.third hij hik hjk hy, hg.third hij hik hjk hy]
  intro i
  exact step (h.cd i) (hg.cd i) (congrArg (fun v => v.2.1 i) he) (ej i)

end Sol

variable {U : Set E} {f g : Forms} {x : E}

lemma read_congr (h : ∀ i, f i =ᶠ[𝓝 x] g i) : read f x = read g x :=
  Prod.ext ((h _).pd _).self_of_nhds (Prod.ext (funext fun i => (h i).self_of_nhds)
    (Prod.ext (funext fun i => ((h i).pd _).self_of_nhds)
      (funext fun i => (((h _).pd _).pd i).self_of_nhds)))

lemma read_add (h : Sol U f) (hg : Sol U g) (hx : x ∈ U) :
    read (f+g) x = read f x + read g x := by
  have dd {a : E → ℝ} (ha : ContDiffOn ℝ ∞ a U) {y} (hy : y ∈ U) :
      DifferentiableAt ℝ a y :=
    (ha.contDiffAt (h.op.mem_nhds hy)).differentiableAt (by decide)
  have e (i j : I) : EqOn (J (f+g) i j) (J f i j + J g i j) U :=
    fun _ hy => pd_add (dd (h.cd i) hy) (dd (hg.cd i) hy)
  refine Prod.ext (e 1 1 hx) (Prod.ext rfl
    (Prod.ext (funext fun i => e i (i + 1) hx) (funext fun i => ?_)))
  exact ((e 1 1).pd h.op i hx).trans (pd_add (dd h.cdd hx) (dd hg.cdd hx))

lemma read_smul (r : ℝ) : read (r • f) x = r • read f x := by
  have e (i j : I) (y) : J (r • f) i j y = r • J f i j y :=
    pd_const_smul _
  refine Prod.ext (e 1 1 x) (Prod.ext rfl
    (Prod.ext (funext fun i => e i (i + 1) x) (funext fun i => ?_)))
  have ed : d (r • f) = r • d f := funext (e 1 1)
  change pd i (d (r • f)) x = _
  rw [ed]
  exact pd_const_smul _

end Flat

structure Patch where
  e : OpenPartialHomeomorph cyl E
  chart : IsChart cyl ∞ e
  pc : IsPreconnected e.target
  a : E → ℝ
  cd : ContDiffOn ℝ ∞ a e.target
  nz : ∀ x ∈ e.target, a x ≠ 0
  metric : EqOn (cyl.inChart cylMetric e) (fun x => a x • eta 3) e.target

namespace Patch

lemma cover [Record.AtlasAPI] (q : cyl) : ∃ P : Patch, q ∈ P.e.source := by
  obtain ⟨S, hs, x, hx, rfl⟩ := Record.AtlasAPI.atlas q
  have cd := hs.cd.cdAt (hs.isOpen.mem_nhds hx)
  obtain ⟨e, xe, se, _⟩ := cd.local_inverse' (by decide) (hs.det x hx)
  obtain ⟨r, hr, sub⟩ := Metric.isOpen_iff.mp (hs.isOpen.inter e.open_source) x ⟨hx, xe⟩
  have top := sub.trans inter_subset_left
  have inj : InjOn S.e (Metric.ball x r) :=
    se ▸ e.injOn.mono (sub.trans inter_subset_right)
  obtain ⟨f, sf, df, cf⟩ := (hs.cd.mono top).inverse (by decide) Metric.isOpen_ball
    (fun y hy => hs.det y (top hy)) inj
  rw [df] at top
  have also := hs.cd.mono top
  rw [sf] at also
  have pc : IsPreconnected f.source := df ▸ (convex_ball x r).isPreconnected
  refine ⟨⟨f.symm, ⟨cf, also⟩, pc, _, (hs.cd_factor.mono top).pow 2,
    fun y hy => (pow_pos (hs.positive y (top hy)) _).ne', ?_⟩, ?_⟩
  · intro y hy
    have h := hs.conformal y (top hy)
    rw [sf] at h
    exact h
  · change S.e x ∈ f.target
    rw [sf]
    exact f.map_source (df ▸ Metric.mem_ball_self hr)

variable (P : Patch) {Y Y' : cyl → E} {x : E}

def lower (Y : cyl → E) : Forms := fun i x => sg i * KV.vector cyl P.e Y x i

lemma sym (h : IsCKV Y) (hx : x ∈ P.e.target) :
    ∃ b : ℝ, ∀ i j, P.a x * (J (P.lower Y) i j x + J (P.lower Y) j i x) =
      b * eta 3 i j := by
  obtain ⟨w, h⟩ := h
  obtain ⟨cd, lie⟩ := h P.chart x hx
  let F := KV.vector cyl P.e Y
  have nh := P.e.open_target.mem_nhds hx
  have met := P.metric.eventuallyEq_of_mem nh
  have da := (P.cd.contDiffAt nh).differentiableAt (by decide)
  erw [KV.lie, met.fderiv_eq, met.eq_of_nhds, fderiv_smul_const da (eta 3),
      ContinuousLinearMap.smulRight_apply, Matrix.mul_smul, Matrix.smul_mul] at lie
  have Je (i j) : J (P.lower Y) i j x = sg i * jacmat F x i j := by
    unfold J lower
    rw [pd_const_mul, pd_apply (cd.differentiableAt (by decide))]
    rfl
  have mat : eta 3 = Matrix.diagonal sg := by
    unfold Record.sign eta
    congr; funext; rw [Matrix.diagonal_apply_eq]
  refine ⟨2 * w (P.e.symm x) * P.a x - fderiv ℝ P.a x (F x), fun i j => ?_⟩
  have h := congrFun (congrFun lie i) j
  simp only [mat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply] at h
  rw [Je, Je, mat]
  dsimp [F]
  linear_combination h

lemma sol (h : IsCKV Y) : Sol P.e.target (P.lower Y) where
  op := P.e.open_target
  pc := P.pc
  cd i := by
    obtain ⟨w, h⟩ := h
    intro x hx
    have cd := (h P.chart x hx).1
    exact (contDiffAt_const.mul ((contDiffAt_pi.mp cd) i)).contDiffWithinAt
  diag i x hx := by
    obtain ⟨b, h⟩ := P.sym h hx
    have e (k) : P.a x * (J (P.lower Y) k k x + J (P.lower Y) k k x) = b * sg k :=
      h k k
    have e1 := e 1
    rw [sg_one] at e1
    dsimp only [d]
    apply mul_left_cancel₀ (P.nz x hx)
    linear_combination e i / 2 - sg i * e1 / 2
  off {i j} hij x hx := by
    obtain ⟨b, h⟩ := P.sym h hx
    have e := h i j
    rw [eta, Matrix.diagonal_apply_ne _ hij, mul_zero] at e
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp e).resolve_left (P.nz x hx))

lemma branch (h : IsCKV Y) (h' : IsCKV Y') (hx : x ∈ P.e.target)
    (he : read (P.lower Y) x = read (P.lower Y') x) :
    EqOn Y Y' P.e.source := by
  intro q hq
  have e := (P.sol h).same (P.sol h') hx he
  have det := (P.chart.of_le (by decide)).det_jac_ne hq
  apply Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr det))
  funext i
  have ei := e i (P.e.map_source hq)
  unfold lower KV.vector at ei
  rw [P.e.left_inv hq] at ei
  exact mul_left_cancel₀ (sg_ne i) ei

lemma uniq [Record.AtlasAPI] (h : IsCKV Y) (h' : IsCKV Y') (hx : x ∈ P.e.target)
    (he : read (P.lower Y) x = read (P.lower Y') x) :
    Y = Y' := by
  let s := {q | Y =ᶠ[𝓝 q] Y'}
  have op : IsOpen s := isOpen_iff_mem_nhds.mpr fun _ hq => eventually_eventually_nhds.mpr hq
  have ne : s.Nonempty := ⟨_, (P.branch h h' hx he).eventuallyEq_of_mem
    (P.e.open_source.mem_nhds (P.e.map_target hx))⟩
  have closed : IsClosed s := by
    refine isClosed_of_closure_subset (fun q hq => ?_)
    obtain ⟨P, hp⟩ := cover q
    obtain ⟨r, hr, hyr⟩ := mem_closure_iff.mp hq _ P.e.open_source hp
    refine (P.branch h h' (P.e.map_source hr) ?_).eventuallyEq_of_mem
      (P.e.open_source.mem_nhds hp)
    have ct := (P.e.symm.continuousAt (P.e.map_source hr)).tendsto
    rw [P.e.left_inv hr] at ct
    change Y =ᶠ[𝓝 r] Y' at hyr
    apply read_congr
    intro i
    filter_upwards [ct.eventually hyr] with y ey
    unfold lower KV.vector
    rw [ey]
  funext q
  have eq := IsClopen.eq_univ ⟨closed, op⟩ ne
  have hy : Y =ᶠ[𝓝 q] Y' := show q ∈ s from eq ▸ mem_univ q
  exact hy.eq_of_nhds

end Patch

public lemma ckv_add (x y : ChargeVec) : ckv (x+y) = ckv x + ckv y := by
  funext q
  simp only [Pi.add_apply, ckv, coeff', coeff, Prod.fst_add, Prod.snd_add,
    map_add, LinearMap.add_apply, smul_add, add_dotProduct, Matrix.mulVec_add]
  rw [← tx_add]
  congr 1 <;> ac_rfl

public lemma ckv_smul (r : ℝ) (x : ChargeVec) : ckv (r • x) = r • ckv x := by
  funext q
  simp only [Pi.smul_apply, ckv, coeff', coeff, Prod.smul_fst, Prod.smul_snd,
    map_smul, LinearMap.smul_apply, smul_comm _ r, ← smul_add,
    smul_dotProduct, Matrix.mulVec_smul]
  exact tx_smul ..

lemma noTime {x : ChargeVec} (h : ckv x = 0) : x.1 = 0 ∧ x.2.2 = 0 := by
  have a (t : ℝ) (n : E) (hn : n ⬝ᵥ n = 1) : x.1 + x.coeff' t ⬝ᵥ n = 0 :=
    congrFun (congrFun h (t, ⟨n, hn⟩)) 0
  have b (t : ℝ) (i : I) : x.1 + x.coeff' t i = 0 := by
    simpa using a t (Pi.single i 1) (by simp)
  have z : x.1 = 0 := by
    have c := a 0 (-Pi.single 0 1) (by simp)
    simp at c
    linarith only [b 0 0, c]
  have v (t) : x.coeff' t = 0 := funext fun i => by simpa [z] using b t i
  refine ⟨z, Prod.ext ?_ ?_⟩
  · simpa [coeff'] using v (Real.pi / 2)
  · simpa [coeff'] using v 0

lemma noTime_drag [KV.API] {x : ChargeVec} (h : ckv x = 0) (y : ChargeVec) :
    (KV.drag y x).2.2 = 0 := by
  apply And.right ∘ noTime
  funext q
  have e := KV.API.flow_ckv y x (KV.flow (-y) q)
  have ee := KV.API.flow_neg_flow (-y) q
  rw [neg_neg] at ee
  rw [ee, h, Pi.zero_apply, Matrix.mulVec_zero] at e
  exact e.symm

lemma faithful [KV.API] {x : ChargeVec} (h : ckv x = 0) : x = 0 := by
  -- Boost components vanish even after adjoint action, hence on brackets.
  have vanished (y) : (KV.bracket y x).2.2 = 0 := by
    let p : ChargeVec →L[ℝ] (E × E) :=
      (ContinuousLinearMap.snd ..).comp (ContinuousLinearMap.snd ..)
    have d : HasDerivAt (fun s : ℝ => (KV.drag (s • y) x).2.2) (KV.bracket y x).2.2 0 :=
      p.hasFDerivAt.comp_hasDerivAt _ (KV.API.hasDerivAt_drag y x)
    simp only [noTime_drag h] at d
    exact d.unique (hasDerivAt_const _ _)
  have rot (u : E) : crossProduct u x.2.1 = 0 := by
    simpa [KV.bracket] using congrArg Prod.fst (vanished (0, 0, u, 0))
  refine Prod.ext (noTime h).1 (Prod.ext ?_ (noTime h).2)
  change x.2.1 = 0
  have a := rot ![1, 0, 0]
  have b := rot ![0, 1, 0]
  funext i
  fin_cases i
  · simpa [cross_apply] using congrFun b 2
  · simpa [cross_apply] using congrFun a 2
  · simpa [cross_apply] using congrFun a 1

lemma injective [KV.API] : Function.Injective ckv := by
  let L : ChargeVec →ₗ[ℝ] (cyl → E) :=
    { toFun := ckv, map_add' := ckv_add, map_smul' := ckv_smul }
  intro x y h
  apply sub_eq_zero.mp
  apply faithful
  rw [show ckv (x-y) = ckv x - ckv y from map_sub L x y, h, sub_self]

lemma sol [KV.API] (x) : IsCKV (ckv x) :=
  ⟨_, KV.API.isCK_ckv x⟩

def restriction [KV.API] (P : Patch) {x : E} (hx : x ∈ P.e.target) :
    ChargeVec →ₗ[ℝ] ChargeVec where
  toFun v := read (P.lower (ckv v)) x
  map_add' u v := by
    rw [← read_add (P.sol (sol u)) (P.sol (sol v)) hx, ckv_add]
    congr 1
    funext i y
    simp only [Patch.lower, KV.vector, Pi.add_apply, Matrix.mulVec_add, mul_add]
  map_smul' r v := by
    dsimp only [RingHom.id_apply]
    rw [← read_smul, ckv_smul]
    congr 1
    funext i y
    simp only [Patch.lower, KV.vector, Pi.smul_apply, Matrix.mulVec_smul, smul_eq_mul]
    exact mul_left_comm _ _ _

public theorem classification [Record.AtlasAPI] [KV.API] (Y) :
    IsCKV Y ↔ ∃! x, Y = ckv x := by
  constructor
  · intro h
    obtain ⟨P, hp⟩ := Patch.cover (Classical.ofNonempty : cyl)
    have hx := P.e.map_source hp
    have inj : Function.Injective (restriction P hx) :=
      fun {u v} e => injective (P.uniq (sol u) (sol v) hx e)
    obtain ⟨v, hv⟩ := LinearMap.surjective_of_injective inj (read (P.lower Y) _)
    have e := P.uniq h (sol v) hx hv.symm
    exact ⟨v, e, fun _ e' => injective (e'.symm.trans e)⟩
  · rintro ⟨v, (rfl : Y = _), _⟩
    exact sol v

end CKV

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
