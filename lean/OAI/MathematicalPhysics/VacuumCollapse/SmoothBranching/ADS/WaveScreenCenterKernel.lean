module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyKmanBridge
public import Mathlib.Tactic.Module

/-!
# The truncated retarded fundamental solution

Smooth packet-level alternative to the frequency construction in
ADS (e.g. around lines 820ff).
The convolution uses spheres centered at the observation point;
we prove the fundamental identity by the divergence theorem.
All over the zoom field; no cutoff limit in the wave identity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Internal use in a single solver; keep a uniform environment through
-- calculations using the same set of APIs.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

namespace Screen.Pulse.Center

open ZoomCalc

variable [Zoom]

def unit {n : ℕ} (i : Fin n) : KV n := Pi.single i 1

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  {S : Type} [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
variable {X Y : Type} [Reps X Y]

def ddir (v : A) (f : A → B) (x : A) := difZ f x v

def pd {n : ℕ} (i : Fin n) := ddir (B := B) (unit i)

def lap (f : KV 4 → B) (x : KV 4) : B := ∑ i : Fin 3, pd i.succ (pd i.succ f) x

/-- Minus the flat d'Alembertian. -/
def dal (f : KV 4 → B) (x : KV 4) : B := pd 0 (pd 0 f) x - lap f x

def apex (z : KV 4) (r : K) (n : KS2) : KV 4 := z + r • ktx (-1) n.val

def normRet : K := (4 * K.pi)⁻¹

def ret (U : K) (f : KV 4 → B) (z : KV 4) : B :=
  normRet • ∫ᶻ r in 0..U, ∫ᶻ n, r • f (apex z r n) ∂kArea2

variable [ArcTheory] [GenericTheory] [KCartDiff] [IntegrationTheory]
  [KAreaRender] [KAnnulus]

/-! ## Some helper combinators -/

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.LiftsOn.callC {α β R₁ S₁ : Type} [Reps α R₁] [Reps β S₁]
    {f : X → α} {g : α → β} {s} (h : Lifts g) (k : LiftsOn f s) :
    LiftsOn (fun x => g (f x)) s :=
  h.comp k (Set.mapsTo_univ ..)

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.LiftsOn.ktxC {n : ℕ} {t : X → K} {f : X → KV n}
    {s} (h : LiftsOn t s) (k : LiftsOn f s) :
    LiftsOn (fun x => ktx (t x) (f x)) s :=
  LiftsOn.pi fun i => by
    cases i using Fin.cases with
    | zero => exact h
    | succ i => simp only [ktx_succ]; exact k.apply i

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.LiftsOn.apexC {z : X → KV 4} {r : X → K} {n : X → KS2}
    {s} (h : LiftsOn z s) (k : LiftsOn r s) (a : LiftsOn n s) :
    LiftsOn (fun x => apex (z x) (r x) (n x)) s :=
  h.add (k.smul (.ktxC (.const _) a.ksph_val))

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.SmoothZ.atC {f : A → B} (h : SmoothZ f Set.univ) (x : A) :
    HolAt f x :=
  let ⟨_, k⟩ := h
  Hol.at_disc (k.hol x trivial) mem_disc_self

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.SmoothZ.ddirC {f : A → B} (h : SmoothZ f Set.univ) (v : A) :
    SmoothZ (ddir v f) Set.univ :=
  h.difZ_self (.const v)

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.SmoothZ.pdC {n : ℕ} {f : KV n → B} (h : SmoothZ f Set.univ) (i : Fin n) :
    SmoothZ (pd i f) Set.univ :=
  h.ddirC _

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.SmoothZ.lapC {f : KV 4 → B} (h : SmoothZ f Set.univ) :
    SmoothZ (lap f) Set.univ :=
  SmoothZ.sum (fun _ _ => (h.pdC _).pdC _)

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.SmoothZ.dalC {f : KV 4 → B} (h : SmoothZ f Set.univ) :
    SmoothZ (dal f) Set.univ :=
  ((h.pdC _).pdC _).sub h.lapC

theorem sum_unit {n : ℕ} (v : KV n) : ∑ i, v i • unit i = v := by
  ext i
  simp [Finset.sum_apply, unit, Pi.single_apply]

theorem sum_pd {n : ℕ} {f : KV n → B} {z} (h : HolAt f z) (v) :
    ∑ i, v i • pd i f z = ddir v f z := by
  conv => rhs; rw [← sum_unit v, ddir, h.difZ_dir_sum]
  simp only [h.difZ_dir_smul]; rfl

theorem ddir_comm {f : A → B} {z} (h : HolAt f z) (u v) :
    ddir u (ddir v f) z = ddir v (ddir u f) z :=
  h.difZ_comm u v

theorem lifts_d {n : ℕ} {f : KV n → B} (h : SmoothZ f Set.univ)
    {v z : X → KV n} (hv : Lifts v) (hz : Lifts z) :
    Lifts (fun x => ddir (v x) f (z x)) := by
  simp only [← sum_pd (h.atC _)]
  exact .sum fun i _ => (hv.apply _).smul ((h.pdC i).liftsOn.callC hz)

theorem lifts_dd {n : ℕ} {f : KV n → B} (h : SmoothZ f Set.univ)
    {u v z : X → KV n} (hu : Lifts u) (hv : Lifts v) (hz : Lifts z) :
    Lifts (fun x => ddir (u x) (ddir (v x) f) (z x)) := by
  simp only [← sum_pd ((h.ddirC _).atC _)]
  unfold pd
  simp only [ddir_comm (h.atC _) (unit _)]
  exact .sum fun i _ => (hu.apply _).smul (lifts_d (h.pdC i) hv hz)

/-- The null factorization of the 1+1 wave operator. -/
theorem ddir_diag {f : A → B} (h : SmoothZ f Set.univ) (u v z : A) :
    ddir (u - v) (ddir (u + v) f) z = ddir u (ddir u f) z - ddir v (ddir v f) z := by
  have add (w) : ddir w (ddir (u + v) f) z =
      ddir u (ddir w f) z + ddir v (ddir w f) z := by
    rw [ddir_comm (h.atC _)]
    exact ((h.ddirC _).atC _).difZ_dir_add ..
  trans ddir u (ddir (u + v) f) z - ddir v (ddir (u + v) f) z
  · exact ((h.ddirC _).atC _).difZ_dir_sub ..
  rw [add, add, ddir_comm (h.atC _) v u]
  abel

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.LiftsOn.intC
    {D E : Type} [Reps D E] {μ : MeasureZ X} [μ.Finite] {f : D → X → B}
    (h : Lifts (Function.uncurry f)) : Lifts (fun a => integralZ μ (f a)) :=
  .integralZ_finite (h.mono (Set.subset_univ _))

theorem has_int {μ : MeasureZ X} [μ.Finite] {f g : K → X → B}
    (hf : Lifts (Function.uncurry f)) (hg : Lifts (Function.uncurry g))
    (h : ∀ t x, HasDifZ (fun u => f u x) t 1 (g t x)) (t) :
    HasDifZ (fun u => integralZ μ (f u)) t 1 (integralZ μ (g t)) :=
  hasDifZ_integralZ .univ (hf.mono (Set.subset_univ _)) (hg.mono (Set.subset_univ _))
    (fun _ _ _ _ => h _ _)

theorem has_ray (v z : A) (t : K) : HasDifZ (fun t => z + t • v) t 1 v := by
  simpa only [one_smul, smul_zero, add_zero, zero_add] using
    (HasDifZ.const z).add ((HasDifZ.id (x := t) (v := 1)).smul (.const v))

/-! ## Differentiation of the retarded potential -/

theorem lifts_ret {f : KV 4 → B} (hf : Lifts f) (U : K) : Lifts (ret U f) := by
  unfold ret
  exact .smul (.const _) (.intC (.intC (.smul LiftsOn.id.fst.snd
    (hf.callC (.apexC LiftsOn.id.fst.fst LiftsOn.id.fst.snd LiftsOn.id.snd)))))

theorem ddir_ret {f : KV 4 → B} (hf : SmoothZ f Set.univ) (U : K) (v : KV 4) :
    ddir v (ret U f) = ret U (ddir v f) := by
  funext z
  let G (g : KV 4 → B) (t r : K) (n : KS2) := r • g (apex (z + t • v) r n)
  have ll {g} (h : Lifts g) : Lifts (fun x : (K × K) × KS2 => G g x.1.1 x.1.2 x.2) :=
    LiftsOn.id.fst.snd.smul (h.callC (.apexC
      (.add (.const _) (LiftsOn.id.fst.fst.smul (.const _))) LiftsOn.id.fst.snd LiftsOn.id.snd))
  have l {g} (h : Lifts g) (r : K) : Lifts (fun x : K × KS2 => G g x.1 r x.2) :=
    (ll h).callC (.pair (.pair LiftsOn.id.fst (.const _)) LiftsOn.id.snd)
  have m (t : K) : HasDifZ (fun u => ret U f (z + u • v)) t 1
      (ret U (ddir v f) (z + t • v)) := by
    unfold ret
    refine .const_smul (has_int (g := fun u r => integralZ kArea2 (G (ddir v f) u r))
      (.intC (ll hf.liftsOn)) (.intC (ll (hf.ddirC v).liftsOn)) ?_ t) _
    intro u r
    refine has_int (f := fun s => G f s r) (g := fun s => G (ddir v f) s r)
      (l hf.liftsOn r) (l (hf.ddirC v).liftsOn r) ?_ u
    intro s n
    have ha := (has_ray v z s).add (.const (r • ktx (-1) n.val))
    rw [add_zero] at ha
    exact (ha.comp (hf.atC _)).const_smul r
  exact (hasDifZ_line_iff.mp (by simpa only [zero_smul, add_zero] using m 0)).difZ

theorem pd_ret {f : KV 4 → B} (hf : SmoothZ f Set.univ) (U : K) (i) :
    pd i (ret U f) = ret U (pd i f) :=
  ddir_ret hf U _

/-! ## Spherical averages of the Laplacian -/

def side : KV 3 →ₗ[K] KV 4 where
  toFun y := ktx 0 y
  map_add' := fun x y => by simpa only [add_zero] using ktx_add 0 0 x y
  map_smul' := fun c y => by simpa only [RingHom.id_apply, mul_zero] using ktx_smul c 0 y

theorem side_unit (i) : side (unit i) = unit i.succ := by
  change ktx 0 (unit i) = _
  ext j
  cases j using Fin.cases <;> simp [unit, Pi.single_apply]

theorem sum_side {f : KV 4 → B} {z} (h : HolAt f z) (v) :
    ∑ i : Fin 3, v i • pd i.succ f z = ddir (side v) f z := by
  conv => rhs; rw [← sum_unit v, map_sum, ddir, h.difZ_dir_sum]
  simp only [map_smul, side_unit, h.difZ_dir_smul]; rfl

private def orb (z : KV 4) (r : K) (n : KS2) : KV 4 := z + r • side n.val

private theorem smooth_side {f : KV 4 → B} (h : SmoothZ f Set.univ) (z : KV 4) :
    SmoothZ (fun y => f (z + side y)) Set.univ := by
  obtain ⟨p, h⟩ := h
  refine ⟨p, h.liftsOn.callC (.add (.const _) (LiftsOn.id.linear _)), ?_⟩
  intro y _
  refine (h.hol (z + side y) trivial).comp (.add (.const _) (Hol.id.linear _)) ?_
  intro y' hy
  change High p (z + side y' - (z + side y))
  rw [add_sub_add_left_eq_sub, ← map_sub]
  exact High.ktx .zero hy

private theorem radial_flux {f : KV 4 → B} (h : SmoothZ f Set.univ) (z : KV 4)
    {r} (hr : 0 ≤ r) :
    (∫ᶻ t in 0..r, t ^ 2 • ∫ᶻ n, lap f (orb z t n) ∂kArea2) =
    ∫ᶻ n, r ^ 2 • ddir (side n.val) f (orb z r n) ∂kArea2 := by
  let F (y) (i : Fin 3) := pd i.succ f (z + side y)
  have s : SmoothZ F Set.univ := SmoothZ.pi (fun i => smooth_side (h.pdC _) z)
  have e (y) (i : Fin 3) :
      difZ F y (Pi.single i 1) i = pd i.succ (pd i.succ f) (z + side y) := by
    rw [← (s.atC y).difZ_apply]
    have hy := (HasDifZ.const z).add ((HasDifZ.id (x := y) (v := unit i)).linear side)
    rw [zero_add, side_unit] at hy
    exact (hy.comp ((h.pdC i.succ).atC _)).difZ
  have eq := kAnnulus_div (n := 2) (s.mono (Set.subset_univ _)) le_rfl hr
  simp only [e, F, map_smul, sum_side (h.atC _), sq, mul_zero, zero_smul, sub_zero] at eq
  simp only [integralZ_smul (c := r*r), sq]
  exact eq

theorem eventually_pos {r : K} (hr : 0 < r) : ∀ᶠ x in nhdsZ r, 0 < x := by
  obtain ⟨p, hp⟩ := exists_low hr.ne'
  refine ⟨p, fun x (hx : High p (x - r)) => ?_⟩
  have e := hx.abs_lt hp
  rw [abs_of_pos hr] at e
  change 0 < x
  linarith only [(abs_lt.mp e).1]

private def spr (f : KV 4 → B) (r : K) (n : KS2) (w : KV 4) : B :=
  (2 : K) • ddir (side n.val) f w + r • ddir (side n.val) (ddir (side n.val) f) w

private theorem lifts_spr {f : KV 4 → B} (h : SmoothZ f Set.univ)
    {w : K × KS2 → KV 4} (hw : Lifts w) :
    Lifts (fun x => spr f x.1 x.2 (w x)) :=
  let l : Lifts (fun x : K × KS2 => side x.2.val) := LiftsOn.id.snd.ksph_val.linear _
  LiftsOn.add (.smul (.const _) (lifts_d h l hw)) (LiftsOn.id.fst.smul (lifts_dd h l l hw))

private theorem radial_lap {f : KV 4 → B} (h : SmoothZ f Set.univ)
    (z : KV 4) {r} (hr : 0 < r) :
    (∫ᶻ n, r • lap f (orb z r n) ∂kArea2) =
    ∫ᶻ n, spr f r n (orb z r n) ∂kArea2 := by
  let F (t : K) (n : KS2) := t ^ 2 • ddir (side n.val) f (orb z t n)
  let G (t : K) (n : KS2) := t • spr f t n (orb z t n)
  have l : Lifts (fun x : K × KS2 => side x.2.val) := LiftsOn.id.snd.ksph_val.linear _
  have o : Lifts (Function.uncurry (orb z)) := .add (.const _) (LiftsOn.id.fst.smul l)
  have d t n : HasDifZ (fun y => F y n) t 1 (G t n) := by
    have m : HasDifZ (fun y => ddir (side n.val) f (orb z y n)) t 1
        (ddir (side n.val) (ddir (side n.val) f) (orb z t n)) :=
      (has_ray _ _ _).comp ((h.ddirC _).atC _)
    unfold F G spr
    simp only [sq]
    convert (HasDifZ.id.mul .id).smul m using 1
    module
  have a := has_int (μ := kArea2) (f := F) (g := G)
    (.smul (LiftsOn.id.fst.pow _) (lifts_d h l o))
    (LiftsOn.id.fst.smul (lifts_spr h o)) d r
  have g : Lifts (fun t : K => t ^ 2 • ∫ᶻ n, lap f (orb z t n) ∂kArea2) :=
    .smul (LiftsOn.id.pow _) (.intC (h.lapC.liftsOn.callC o))
  have b := hasDifZ_primitive (a := 0) (b := r) g (Set.subset_univ _) .univ
  have e := (b.congr ((eventually_pos hr).mono fun _ hy => radial_flux h z hy.le)).difZ.symm.trans a.difZ
  unfold G at e
  rw [integralZ_smul, sq, ← smul_smul, smul_right_inj hr.ne'] at e
  rw [integralZ_smul]
  exact e

/-! ## Cone flux -/

theorem unit_time : unit (0 : Fin 4) = ktx 1 (0 : KV 3) := by
  ext i
  cases i using Fin.cases <;> simp [unit]

theorem ray_sub (n : KS2) : ktx (-1) n.val = side n.val - unit 0 := by
  rw [unit_time]
  change _ = ktx 0 _ - _
  rw [← ktx_sub, sub_zero, zero_sub]

private def flux (f : KV 4 → B) (z : KV 4) (r : K) (n : KS2) : B :=
  f (apex z r n) + r • ddir (side n.val + unit 0) f (apex z r n)

private theorem flux_d {f : KV 4 → B} (h : SmoothZ f Set.univ)
    (z : KV 4) (r : K) (n : KS2) :
    HasDifZ (fun t => flux f z t n) r 1
      (spr f r n (apex z r n) - r • pd 0 (pd 0 f) (apex z r n)) := by
  have a : HasDifZ (fun t => apex z t n) r 1 (side n.val - unit 0) :=
    ray_sub n ▸ has_ray _ _ _
  let w := side n.val + unit 0
  have b : HasDifZ (fun t => ddir w f (apex z t n)) r 1
      (ddir (side n.val - unit 0) (ddir w f) (apex z r n)) :=
    a.comp ((h.ddirC _).atC _)
  unfold w at b
  rw [ddir_diag h] at b
  unfold flux
  convert (a.comp (h.atC _)).add (HasDifZ.id.smul b) using 1
  simp only [spr, pd, ddir, one_smul, two_smul, (h.atC _).difZ_dir_sub,
    (h.atC _).difZ_dir_add, smul_sub]
  abel

theorem ret_dal {f : KV 4 → B} (h : SmoothZ f Set.univ)
    (z : KV 4) {U} (hu : 0 ≤ U)
    (hf : ∀ n, NearZ (apex z U n) {w | f w = 0}) :
    ret U (dal f) z = f z := by
  have a : Lifts (Function.uncurry (apex z)) := .apexC (.const _) LiftsOn.id.fst LiftsOn.id.snd
  have l : Lifts (Function.uncurry (flux f z)) :=
    .add (h.liftsOn.callC a) (LiftsOn.id.fst.smul
      (lifts_d h ((LiftsOn.id.snd.ksph_val.linear _).add (.const _)) a))
  have b : Lifts (fun r : K => ∫ᶻ n, r • dal f (apex z r n) ∂kArea2) :=
    .intC (LiftsOn.id.fst.smul (h.dalC.liftsOn.callC a))
  unfold ret
  rw [integralZ_eq_sub ((l.intC (μ := kArea2)).neg.mono (Set.subset_univ _))
    (b.mono (Set.subset_univ _))]
  · have top (n) : flux f z U n = 0 := by
      have d (v) : ddir v f (apex z U n) = 0 :=
        ((HasDifZ.const 0).congr (Filter.EventuallyEq.symm (hf n))).difZ
      rw [flux, d, smul_zero, add_zero]
      exact (hf n).mem
    have bot (n) : flux f z 0 n = f z := by simp [flux, apex]
    have ne : (4 * K.pi) ≠ 0 := mul_ne_zero (by norm_num) K.pi_pos.ne'
    rw [funext top, funext bot, integralZ_zero, neg_zero, zero_sub, neg_neg,
      integralZ_const, kArea2_mass, normRet, smul_smul, inv_mul_cancel₀ ne, one_smul]
  · rw [Set.uIoo_of_le hu]
    intro r hr
    have e := radial_lap h (z - r • unit 0) hr.1
    have change_base (n) : orb (z - r • unit 0) r n = apex z r n := by
      rw [orb, apex, ray_sub, smul_sub]; abel
    simp only [change_base] at e
    let G (t : K) n := spr f t n (apex z t n) - t • pd 0 (pd 0 f) (apex z t n)
    have d := (has_int (μ := kArea2) (g := G) l
      ((lifts_spr h a).sub (LiftsOn.id.fst.smul (((h.pdC 0).pdC 0).liftsOn.callC a)))
      (flux_d h z) r).neg
    unfold G at d
    rw [integralZ_sub, ← e, neg_sub] at d
    simp only [dal, smul_sub, integralZ_sub]
    exact d

/-! ## Spatial width via near/far split -/

variable [KGeom] [ElemTheory]

/-- Support condition, spatial only. -/
def Stores (m : ℝ) (f : KV 4 → B) : Prop :=
  ∀ z, ¬Price m (ksp z) → f z = 0

theorem Stores.weaken {m m'} {f : KV 4 → B} (h : Stores m f) (e : m' ≤ m) :
    Stores m' f :=
  fun z hz => h z (fun hp => hz (hp.mono e))

theorem Stores.near {m} {f : KV 4 → B} (h : Stores m f)
    {z} (hz : ¬Price m (ksp z)) : NearZ z {w | f w = 0} :=
  ⟨m, fun w (hw : High m (w-z)) =>
    h w fun hp => hz (by simpa only [ksp_sub, sub_sub_cancel] using hp.sub hw.price.ksp)⟩

theorem Stores.pd {m} {f : KV 4 → B} (h : Stores m f) (i : Fin 4) : Stores m (pd i f) :=
  fun _ hz => ((HasDifZ.const 0).congr (Filter.EventuallyEq.symm (h.near hz))).difZ

def Beyond (m : ℝ) (U : K) : Prop := 0 ≤ U ∧ ¬Price m U

theorem Beyond.out {m U} (h : Beyond m U) {y : KV 3} (hy : U ≤ krad y) :
    ¬Price m y :=
  fun hp => h.2 ((price_krad_iff.mpr hp).of_abs_le (by rwa [abs_of_nonneg h.1,
    abs_of_nonneg (krad_nonneg _)]))

theorem apex_ktx (t : K) (x : KV 3) (r : K) (n : KS2) :
    apex (ktx t x) r n = ktx (t-r) (x + r • n.val) := by
  rw [apex, ← ktx_smul, ← ktx_add, mul_neg_one, sub_eq_add_neg]

theorem ret_dal_of_stores {f : KV 4 → B} (h : SmoothZ f Set.univ) {m}
    (hs : Stores m f) {z U} (hz : Price m (ksp z)) (hu : Beyond m U) :
    ret U (dal f) z = f z := by
  refine ret_dal h z hu.1 fun n => hs.near ?_
  rw [apex, ksp_add, ksp_smul, ksp_ktx]
  intro hp
  have hw : Price m (U • n.val) := by simpa only [add_sub_cancel_left] using hp.sub hz
  apply hu.out _ hw
  simp [KSph.krad_val, krad_smul, abs_of_nonneg hu.1]

def outer (w : ℝ) (r : K) := K.smoothTransition (r / mon w - 1)

theorem outer_zero {w r} (h : r ≤ mon w) : outer w r = 0 :=
  K.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((div_le_one (mon_pos w)).mpr h))

theorem lifts_outer (w) : Lifts (outer w) :=
  ((LiftsOn.id.div (.const _) (fun _ _ => (mon_pos w).ne')).sub (.const _)).smoothTransition

theorem outer_one {w r} (hr : 0 ≤ r) (hp : ¬Price w r) : outer w r = 1 := by
  apply K.smoothTransition.one_of_one_le
  rw [le_sub_iff_add_le, le_div_iff₀ (mon_pos w), add_mul, one_mul]
  exact le_of_not_gt fun h => hp (((Price.mon w).add (.mon w)).of_le hr h.le)

/-- The outer part in cartesian integration variables. -/
def outerK (w : ℝ) (f : KV 4 → B) (t : K) (x y : KV 3) :=
  let r := krad (y - x)
  (outer w r / r) • f (ktx (t-r) y)

def innerK (w : ℝ) (f : KV 4 → B) (z : KV 4) (r : K) (n : KS2) :=
  (r - r * outer w r) • f (apex z r n)

theorem lifts_innerK (w : ℝ) {f : KV 4 → B} (h : Lifts f) (z : KV 4) :
    Lifts (Function.uncurry (innerK w f z)) :=
  (LiftsOn.id.fst.sub (LiftsOn.id.fst.mul ((lifts_outer _).callC LiftsOn.id.fst))).smul
    (h.callC (.apexC (.const _) LiftsOn.id.fst LiftsOn.id.snd))

theorem lifts_outerK (w : ℝ) {f : KV 4 → B} (h : Lifts f) (t x) :
    Lifts (outerK w f t x) := by
  have g : Lifts (fun r => outer w r / max (mon w) r) :=
    (lifts_outer _).div (.max (.const _) .id) (fun _ _ => (lt_max_of_lt_left (mon_pos w)).ne')
  have g' : Lifts (fun r => outer w r / r) := by
    refine g.congr fun r _ => ?_
    dsimp only
    rcases le_total (mon w) r with h|h
    · rw [max_eq_right h]
    · rw [outer_zero h, zero_div, zero_div]
  have k := (lifts_krad 3).callC (s := Set.univ) (LiftsOn.id.sub (.const x))
  exact .smul (g'.callC k) (h.callC (.ktxC (.sub (.const _) k) .id))

theorem outerK_zero (w : ℝ) {f : KV 4 → B} {m} (hs : Stores m f) (t x)
    {y} (hy : ¬Price m y) : outerK w f t x y = 0 := by
  simp only [outerK]
  rw [hs _ (by rwa [ksp_ktx]), smul_zero]

theorem int_outerK (w : ℝ) {f : KV 4 → B} (h : Lifts f) {m} (hs : Stores m f) (t x) :
    IntegrableZ (outerK w f t x) volumeZ :=
  integrableZ_volumeZ.mpr ⟨lifts_outerK w h .., m, fun _ e =>
    of_not_not (fun hy => e (outerK_zero _ hs _ _ hy))⟩

theorem ret_split (w : ℝ) {f : KV 4 → B} (h : Lifts f) {m} (hs : Stores m f)
    (t : K) {x U} (hx : Price m x) (hu : Beyond m U) :
    ret U f (ktx t x) = normRet •
      (integralZ volumeZ (outerK w f t x) +
      ∫ᶻ r in 0..U, ∫ᶻ n, innerK w f (ktx t x) r n ∂kArea2) := by
  rw [← volumeZ_translate x (int_outerK _ h hs _ _), volumeZ_polar (n := 2) _ hu.1,
    ← integralZ_add, ret]
  · refine congrArg _ (integralZ_congr ?_)
    intro r hr
    dsimp only
    rw [← integralZ_smul, ← integralZ_add]
    refine integralZ_congr fun n _ => ?_
    rw [boxZ_set_k, Set.uIcc_of_le hu.1] at hr
    simp only [innerK, outerK, apex_ktx, add_sub_cancel_right, krad_smul, abs_of_nonneg hr.1,
      KSph.krad_val, mul_one]
    have e : r ^ 2 * (outer w r / r) = r * outer w r := by
      rcases eq_or_ne r 0 with rfl|ne
      · simp
      · field_simp
    rw [smul_smul, e, add_comm x, sub_smul]
    abel
  · intro y hy
    exact outerK_zero _ hs _ _ (fun hp => hu.out hy (by simpa using hp.sub hx))
  · exact (lifts_outerK _ h t x).callC (LiftsOn.id.add (.const _))

private theorem high_krad {w} {x y : KV 3} (h : High w (x - y)) :
    High w (krad x - krad y) :=
  let ⟨q, hq, hp⟩ := h
  ⟨q, hq, price_krad_sub hp⟩

theorem hol_outerK {f : KV 4 → B}
    (ht : ∀ (t : K) y, Hol (fun u => f (ktx u y)) (disc 0 t))
    {w} (hw : 0 ≤ w) (t : K) (x y : KV 3) :
    Hol (fun z => outerK w f t z y) (disc w x) := by
  intro z hz hm
  let r u := krad (y - z u)
  have d u (hu : u ∈ delta) : High w (r u - krad (y-x)) :=
    high_krad (by rw [sub_sub_sub_cancel_left]; exact High.sub_symm (hm hu))
  by_cases hy : High w (krad (y-x))
  · refine (Arc.const 0).congr fun u hu => ?_
    have hr : High w (r u) := by simpa only [sub_add_cancel] using (d u hu).add hy
    have le : r u ≤ mon w := by
      have g := hr.abs_lt (ExactPrice.mon w).low
      rw [abs_of_pos (mon_pos w)] at g
      exact le_of_lt (lt_of_le_of_lt (le_abs_self _) g)
    dsimp only [outerK]
    simp [outer_zero (show krad (y - z u) ≤ _ from le)]
  have ar : Arc r :=
    (regularZ_krad 3 w).hol _ (low_krad_iff.mp hy) ((Arc.const y).sub hz) (by
      intro u hu
      change High w (y-z u - (y-x))
      rw [sub_sub_sub_cancel_left]
      exact High.sub_symm (hm hu))
  have dr u (hu : u ∈ delta) : Price w (r u - r 0) :=
    ((d _ hu).sub_trans (d _ zero_mem_delta).sub_symm).price
  have o : Arc (fun u => outer w (r u)) := by
    unfold outer
    refine Arc.smoothTransition (.sub ?_ (.const _)) (fun u hu => ?_)
    · simp only [div_eq_mul_inv]; exact ar.mul (.const _)
    · rw [sub_sub_sub_cancel_right, ← sub_div]
      simpa using (dr u hu).div (ExactPrice.mon w).low
  have lo : Low w (r 0) := fun hp => hy (by
    simpa only [sub_add_cancel] using (d _ zero_mem_delta).sub_symm.add hp)
  change Arc (fun u => (outer w (r u) / r u) • f (ktx (t - r u) y))
  simp only [div_eq_mul_inv]
  refine (o.mul (ar.inv_of_price_sub dr lo)).smul
    (ht (t - krad (y-x)) _ (.sub (.const _) ar) ?_)
  intro u hu
  change High 0 (t - r u - (t - krad (y - x)))
  rw [sub_sub_sub_cancel_left]
  exact (d _ hu).sub_symm.mono hw

theorem hol_space_ret {f : KV 4 → B} (h : Lifts f) {m} (hs : Stores m f) (hm : m ≤ 0)
    (ht : ∀ (t : K) y, Hol (fun u => f (ktx u y)) (disc 0 t))
    {w} (hw : 0 ≤ w) (t : K) {x U} (hx : Price m x) (hu : Beyond m U)
    (hloc : ∀ s y, Price w (y-x) → Hol (fun z => f (ktx s z)) (disc w y)) :
    Hol (fun z => ret U f (ktx t z)) (disc w x) := by
  intro z hz he
  have a : Arc (fun u => integralZ volumeZ (outerK w f t (z u))) :=
    arc_integralZ (fun y _ => hol_outerK ht hw t x y hz he) (fun _ _ => int_outerK _ h hs _ _)
  have i : Arc (fun u => ∫ᶻ r in 0..U, ∫ᶻ n, innerK w f (ktx t (z u)) r n ∂kArea2) := by
    refine arc_integralZ_finite ?_ (fun _ _ => (lifts_innerK w h _).intC.restrict _)
    intro r hr
    rw [boxZ_set_k, Set.uIcc_of_le hu.1] at hr
    refine arc_integralZ_finite ?_ (fun _ _ =>
      (lifts_innerK w h _).callC (.pair (.const _) .id))
    intro n _
    by_cases hp : Price w r
    · simp only [innerK, apex_ktx]
      refine (Arc.const _).smul (hloc (t-r) (x + r • n.val) ?_
        (hz.add (.const _)) ?_)
      · rw [add_sub_cancel_left]
        simpa using hp.smul (KSph.price_iff.mp n.price_zero)
      · intro u hu
        change High w (z u + _ - _)
        rw [add_sub_add_right_eq_sub]
        exact he hu
    · simp only [innerK, outer_one hr.1 hp, mul_one, sub_self, zero_smul]
      exact .const _
  refine ((Arc.const normRet).smul (a.add i)).congr fun u eu => ?_
  have hx' : Price m (z u) := by
    simpa using ((High.price (he eu)).mono (hm.trans hw)).add hx
  exact (ret_split w h hs t hx' hu).symm

/-- Normalized polar integration; no hypotheses needed for linearity. -/
def disk (M : K) (g : KV 3 → B) :=
  normRet • ∫ᶻ r in 0..M, r ^ 2 • ∫ᶻ n, g (r • n.val) ∂kArea2

def farG (f : KV 4 → B) (t : K) (x y : KV 3) :=
  let r := krad (y-x)
  r⁻¹ • f (ktx (t-r) y)

theorem outer_far {m} {f : KV 4 → B} (hs : Stores m f) (t : K) {x} (hx : ¬Price m x) :
    outerK m f t x = farG f t x := by
  funext y
  dsimp only [outerK, farG]
  by_cases hy : Price m y
  · have hi : ¬Price m (krad (y-x)) :=
      fun hp => hx (by simpa using hy.sub (price_krad_iff.mp hp))
    rw [outer_one (krad_nonneg _) hi, one_div]
  · rw [hs _ (by rwa [ksp_ktx]), smul_zero, smul_zero]

theorem int_zero {μ : MeasureZ X} {f : X → B} (h : ∀ x ∈ μ.set, f x = 0) :
    integralZ μ f = 0 :=
  (integralZ_congr (fun x => h x)).trans (integralZ_zero μ)

theorem ret_far {f : KV 4 → B} (h : Lifts f) {m} (hs : Stores m f)
    (t : K) {x} (hx : ¬Price m x) {q} (hq : Price q x) {M U}
    (hm : Beyond m M) (hu : Beyond q U) :
    ret U f (ktx t x) = disk M (farG f t x) := by
  have le : q ≤ m := le_of_not_ge fun he => hx (hq.mono he)
  rw [ret_split m h (hs.weaken le) t hq hu, ← outer_far hs t hx]
  rw [volumeZ_polar (n := 2) (lifts_outerK _ h ..) hm.1
    (fun _ hy => outerK_zero _ hs _ _ (hm.out hy))]
  refine congrArg _ (add_eq_left.mpr (int_zero fun r hr => int_zero fun n _ => ?_))
  rw [boxZ_set_k, Set.uIcc_of_le hu.1] at hr
  rw [innerK, apex_ktx]
  by_cases hp : Price m r
  · have p : Price m (r • n.val) := by simpa using hp.smul (KSph.price_iff.mp n.price_zero)
    have np : ¬Price m (x + r • n.val) := fun h' => hx (by simpa using h'.sub p)
    rw [hs _ (by rwa [ksp_ktx]), smul_zero]
  · rw [outer_one hr.1 hp, mul_one, sub_self, zero_smul]

/-! ## Null-plane radon transform -/

def plane (t : K) (n : KS2) (y : KV 3) : KV 4 := ktx (t + n.val ⬝ᵥ y) y

def radon (M : K) (f : KV 4 → B) (t : K) (n : KS2) :=
  disk M (fun y => f (plane t n y))

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.LiftsOn.dotC {n : ℕ} {u v : X → KV n} {s}
    (h : LiftsOn u s) (k : LiftsOn v s) :
    LiftsOn (fun x => u x ⬝ᵥ v x) s :=
  .sum fun _ _ => (h.apply _).mul (k.apply _)

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.LiftsOn.planeC {t : X → K} {n : X → KS2} {y : X → KV 3} {s}
    (h : LiftsOn t s) (k : LiftsOn n s) (l : LiftsOn y s) :
    LiftsOn (fun x => plane (t x) (n x) (y x)) s :=
  (h.add (k.ksph_val.dotC l)).ktxC l

theorem radon_vol {m M} (hm : Beyond m M) {f : KV 4 → B}
    (h : Lifts f) (hs : Stores m f) (t : K) (n : KS2) :
    radon M f t n = normRet • ∫ᶻ y, f (plane t n y) := by
  rw [volumeZ_polar (n := 2) (h.callC (.planeC (.const t) (.const n) .id)) hm.1]
  · rfl
  · exact fun _ hy => hs _ (by rw [plane, ksp_ktx]; exact hm.out hy)

theorem int_plane {m} {f : KV 4 → B} (h : Lifts f) (hs : Stores m f) (t : K) (n : KS2) :
    IntegrableZ (fun y => f (plane t n y)) volumeZ :=
  integrableZ_volumeZ.mpr ⟨h.callC (.planeC (.const _) (.const _) .id), m, fun _ he =>
    of_not_not fun hp => he (hs _ (by rwa [plane, ksp_ktx]))⟩

private theorem has_plane (t : K) (n : KS2) (y : KV 3) (i : Fin 3) :
    HasDifZ (plane t n) y (unit i) (unit i.succ + n.val i • unit 0) := by
  let L : KV 3 →ₗ[K] KV 4 :=
    { toFun := fun y => ktx (n.val ⬝ᵥ y) y
      map_add' := by intros; rw [dotProduct_add, ktx_add]
      map_smul' := by intros; rw [dotProduct_smul, smul_eq_mul, ktx_smul]; rfl }
  have e : plane t n = fun y => ktx t 0 + L y := by
    funext y
    change ktx (t + n.val ⬝ᵥ y) y = ktx t 0 + ktx _ _
    rw [← ktx_add, zero_add]
  have u : L (unit i) = unit i.succ + n.val i • unit 0 := by
    rw [← side_unit, unit_time, ← ktx_smul, smul_zero, mul_one]
    change ktx (n.val ⬝ᵥ unit i) _ = ktx 0 _ + _
    rw [← ktx_add]
    simp [unit]
  rw [e, ← u]
  simpa using (HasDifZ.const (ktx t 0)).add ((HasDifZ.id (x := y) (v := unit i)).linear L)

theorem radon_pd {m M} (hm : Beyond m M) {f : KV 4 → B}
    (h : SmoothZ f Set.univ) (hs : Stores m f) (t : K) (n : KS2) (i : Fin 4) :
    radon M (pd i f) t n = ktx 1 (-n.val) i • radon M (pd 0 f) t n := by
  cases i using Fin.cases with
  | zero => rw [ktx_zero, one_smul]
  | succ i =>
    have a (j) := int_plane (h.pdC j).liftsOn (hs.pd j) t n
    have e := volumeZ_dif (v := unit i) (int_plane h.liftsOn hs t n)
      ((a i.succ).add ((a 0).const_smul (n.val i))) (fun y => by
        have d := (has_plane t n y i).comp (h.atC _)
        rw [(h.atC _).difZ_dir_add, (h.atC _).difZ_dir_smul] at d
        exact d)
    rw [integralZ_add, integralZ_smul, add_eq_zero_iff_eq_neg] at e
    rw [radon_vol hm (h.pdC _).liftsOn (hs.pd _),
      radon_vol hm (h.pdC _).liftsOn (hs.pd _), e]
    rw [ktx_succ, Pi.neg_apply, neg_smul, smul_neg, smul_comm normRet]

theorem lifts_radon {f : KV 4 → B} (h : Lifts f) (M : K) :
    Lifts (Function.uncurry (radon M f)) :=
  .smul (.const _) (.intC (.smul (LiftsOn.id.snd.pow _)
    (.intC (h.callC (.planeC LiftsOn.id.fst.fst.fst LiftsOn.id.fst.fst.snd
      (LiftsOn.id.fst.snd.smul LiftsOn.id.snd.ksph_val))))))

/-! ## Angular width via simultaneous rotation -/

namespace Swing

/-- Negative of reflection in the plane perpendicular to v;
`-I` for v zero. -/
def turn (v : KV 3) : KV 3 →ₗ[K] KV 3 where
  toFun x := (2 * (x ⬝ᵥ v) / (v ⬝ᵥ v)) • v - x
  map_add' := by
    intros
    rw [add_dotProduct, mul_add, add_div, add_smul]
    abel
  map_smul' := by
    intros
    rw [smul_dotProduct, smul_eq_mul, RingHom.id_apply, smul_sub, smul_smul]
    congr 2
    ring

theorem spec (v x : KV 3) :
    turn v x = (2 * (x ⬝ᵥ v) / (v ⬝ᵥ v)) • v - x := rfl

theorem dot (v x y : KV 3) : turn v x ⬝ᵥ turn v y = x ⬝ᵥ y := by
  simp only [spec, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, dotProduct_comm v y]
  by_cases h : v ⬝ᵥ v = 0
  · simp [h]
  · field_simp
    ring

theorem rad (v x : KV 3) : krad (turn v x) = krad x :=
  (sq_eq_sq₀ (krad_nonneg _) (krad_nonneg _)).mp (by rw [krad_sq, krad_sq, dot])

def send (a b : KS2) := turn (a.val + b.val)

theorem send_self (a b : KS2) : send a b a.val = b.val := by
  let v := a.val + b.val
  change turn v _ = _
  have e : 2 * (a.val ⬝ᵥ v) = v ⬝ᵥ v := by
    simp only [v, add_dotProduct, dotProduct_add, a.property, b.property,
      dotProduct_comm b.val a.val]; ring
  rw [spec, e]
  by_cases h : v ⬝ᵥ v = 0
  · rw [← krad_sq] at h
    have hv := KSph.krad_smul_toSph v
    rw [sq_eq_zero_iff.mp h, zero_smul] at hv
    rw [← hv, smul_zero, hv]
    exact add_sub_cancel_left ..
  · rw [div_self h, one_smul]
    exact add_sub_cancel_left ..

def act (a b x : KS2) : KS2 := ⟨send a b x.val, (dot ..).trans x.property⟩

theorem arc_act (a b : KS2) {x} (h : Arc x) : Arc (fun t => act a b (x t)) :=
  KSph.arc_iff.mpr (h.ksph_val.linear _)

theorem mem_act {p : ℝ} (a b : KS2) {x y} (h : x ∈ kBall p y) :
    act a b x ∈ kBall p (act a b y) := by
  change High p (turn _ x.val - turn _ y.val)
  rw [← map_sub, ← high_krad_iff, rad, high_krad_iff]
  exact h

theorem lifts_act (a b : KS2) : Lifts (act a b) :=
  liftsOn_ksph_iff.mpr (LiftsOn.id.ksph_val.linear _)

theorem avg [KAreaSym] (a b : KS2) {f : KS2 → B} (hf : Lifts f) :
    (∫ᶻ x, f (act a b x) ∂kArea2) = integralZ kArea2 f :=
  kArea_comp_matrix (LinearMap.toMatrix' (send a b)) _ hf fun x => by
    rw [LinearMap.toMatrix'_mulVec]; rfl

theorem two : ExactPrice 0 (2 : K) := by
  refine ⟨.ofNat _, fun h => ?_⟩
  have e := h.abs_lt (ExactPrice.one (A := K)).low
  norm_num at e

private theorem hol_turn (a : KS2) (x : KV 3) :
    Hol (fun y => turn (a.val + y) x) (disc 0 a.val) := by
  simp only [spec]
  have h : Hol (fun y => a.val + y) (disc 0 a.val) := .add (.const _) .id
  refine .sub (.smul (.div (p := 0) (.mul (.const _) ?_) ?_ ?_) h) (.const _)
  · exact fun _ e m => (.const _ : Arc _).kdot (h e m)
  · exact fun _ e m => (h e m).kdot (h e m)
  · intro y hy
    have ha : ExactPrice 0 a.val := by
      rw [← exactPrice_krad_iff, KSph.krad_val]
      exact .one
    have ht : ExactPrice 0 (a.val + a.val) := by simpa [two_smul] using two.smul ha
    have hi : ExactPrice 0 (a.val + y) := by
      rw [show a.val + y = a.val + a.val + (y - a.val) by abel]
      exact ht.add hy
    rw [← krad_sq]
    simpa using (exactPrice_krad_iff.mpr hi).pow 2

theorem pull {f : KS2 → B} {p} (hp : 0 ≤ p) (hf : ∀ x, Hol f (kBall p x))
    (a x : KS2) : Hol (fun b => f (act a b x)) (kBall p a) := by
  refine (hf (act a a x)).comp ?_ ?_
  · intro b eb m
    exact KSph.arc_iff.mpr ((hol_turn a x.val) eb.ksph_val (fun _ hu => High.mono (m hu) hp))
  · intro b hb
    have pr (y : KV 3) : Price 0 (turn y x.val) := by
      rw [← price_krad_iff, rad, KSph.krad_val]; exact .one
    change High p (turn _ _ - turn _ _)
    simpa only [zero_add, sub_zero] using
      (hol_turn a x.val).high_sub_disc (fun _ _ => pr _) (y := b.val) (z := a.val)
        (High.mono hb hp) mem_disc_self (show High p _ from hb)

theorem pull_space {f : KV 3 → B} {p} (hp : 0 ≤ p)
    (hf : ∀ s : K, ∀ x : KS2, Hol (fun n : KS2 => f (s • n.val)) (kBall p x))
    (a : KS2) (y : KV 3) : Hol (fun b => f (send a b y)) (kBall p a) := by
  rw [← KSph.krad_smul_toSph y]
  simp only [map_smul]
  exact pull hp (hf _) a _

end Swing

variable [KAreaSym]

theorem hol_avg {p : ℝ} {a : KS2} {f : KS2 → KS2 → B}
    (hl : ∀ b, Lifts (f b))
    (hh : ∀ x, Hol (fun b => f b (Swing.act a b x)) (kBall p a)) :
    Hol (fun b => integralZ kArea2 (f b)) (kBall p a) := by
  suffices Hol (fun b => ∫ᶻ x, f b (Swing.act a b x) ∂kArea2) (kBall p a) from
    this.congr fun b _ => Swing.avg a b (hl b)
  intro c ec m
  exact arc_integralZ_finite (fun x _ => hh x ec m)
    (fun _ _ => ((hl _).callC (Swing.lifts_act _ _)).restrict _)

private theorem hol_int {p : ℝ} {a : KS2} {f : KS2 → K → B}
    (hl : ∀ b, Lifts (f b))
    (hh : ∀ x, Hol (fun b => f b x) (kBall p a))
    (U : K) : Hol (fun b => integralZ (boxZ 0 U) (f b)) (kBall p a) :=
  fun _ e m => arc_integralZ_finite (fun x _ => hh x e m) (fun _ _ => (hl _).restrict _)

theorem hol_ang_ret {f : KV 4 → B} (h : Lifts f) {p} (hp : 0 ≤ p)
    (ha : ∀ t (s : K) (a : KS2), Hol (fun b : KS2 => f (ktx t (s • b.val))) (kBall p a))
    (U t s : K) (a : KS2) :
    Hol (fun b : KS2 => ret U f (ktx t (s • b.val))) (kBall p a) := by
  unfold ret
  refine Hol.smul (.const _) (hol_int ?_ (fun r => hol_avg ?_ (fun x => ?_)) _)
  · exact fun _ => .intC (LiftsOn.id.fst.smul (h.callC (.apexC (.const _)
      LiftsOn.id.fst LiftsOn.id.snd)))
  · exact fun _ => .smul (.const _) (h.callC (.apexC (.const _) (.const _) .id))
  · refine Hol.smul (.const r) ?_
    refine (Swing.pull_space (f := fun y => f (ktx (t-r) y)) hp (ha _) a
      (s • a.val + r • x.val)).congr ?_
    intro b _
    dsimp only
    rw [map_add, map_smul, map_smul, Swing.send_self, apex_ktx]
    rfl

theorem Swing.dot_act (a b x : KS2) :
    b.val ⬝ᵥ (act a b x).val = a.val ⬝ᵥ x.val :=
  calc
    _ = send a b a.val ⬝ᵥ (act a b x).val := by rw [send_self]
    _ = _ := dot ..

theorem hol_ang_radon {f : KV 4 → B} (h : Lifts f) {p} (hp : 0 ≤ p)
    (ha : ∀ t (s : K) (a : KS2), Hol (fun b : KS2 => f (ktx t (s • b.val))) (kBall p a))
    (M t : K) (a : KS2) : Hol (radon M f t) (kBall p a) := by
  unfold radon disk
  refine Hol.smul (.const _) (hol_int ?_
    (fun r => Hol.smul (.const _) (hol_avg ?_ (fun x => ?_))) _)
  · exact fun _ => (LiftsOn.id.pow _).smul (.intC (h.callC (.planeC (.const _) (.const _)
      (LiftsOn.id.fst.smul LiftsOn.id.snd.ksph_val))))
  · exact fun _ => h.callC (.planeC (.const _) (.const _) (.smul (.const _) LiftsOn.id.ksph_val))
  · simp only [plane, dotProduct_smul, Swing.dot_act]
    exact Swing.pull (f := fun x => f (ktx _ (r • x.val))) hp (ha _ _) a x

/-! ## Size -/

theorem exact_four_pi : ExactPrice 0 (4 * K.pi) := by
  rw [show (4 : K) = 2 * 2 by norm_num]
  simpa using (Swing.two.mul Swing.two).mul ExactPrice.pi_const

theorem normRet_price : Price 0 normRet := by
  simpa [normRet] using exact_four_pi.inv.price

theorem price_avg {p} {f : KS2 → B} (h : Lifts f) (hp : ∀ n, Price p (f n)) :
    Price p (integralZ kArea2 f) := by
  rw [← zero_add p]
  exact price_integralZ_finite (by rw [kArea2_mass]; exact exact_four_pi.price)
    (h.restrict _) (fun _ _ => hp _)

theorem price_int {p q} {f : K → B} {a b} (h : LiftsOn f (Set.uIcc a b))
    (hm : Price q (b-a)) (hp : ∀ x ∈ Set.uIcc a b, Price p (f x)) :
    Price (q+p) (integralZ (boxZ a b) f) :=
  price_integralZ_finite (by rwa [boxZ_mass_k]) (by rwa [boxZ_set_k]) (by rwa [boxZ_set_k])

theorem price_int0 {p} {f : K → B} {a b} (h : LiftsOn f (Set.uIcc a b))
    (hm : Price 0 (b-a)) (hp : ∀ x ∈ Set.uIcc a b, Price p (f x)) :
    Price p (integralZ (boxZ a b) f) := by
  simpa using price_int h hm hp

theorem price_ret {p q} {f : KV 4 → B} (h : Lifts f)
    (hp : ∀ z, Price p (f z)) {U} (hu : 0 ≤ U) (hq : Price q U) (z) :
    Price (q+(q+p)) (ret U f z) := by
  rw [← zero_add (q + _)]
  unfold ret
  refine normRet_price.smul (price_int ?_ (by rwa [sub_zero]) (fun r hr => price_avg ?_ ?_))
  · exact .integralZ_finite (LiftsOn.id.fst.smul
      (h.callC (.apexC (.const _) LiftsOn.id.fst LiftsOn.id.snd)))
  · exact .smul (.const _) (h.callC (.apexC (.const _) (.const _) .id))
  · rw [Set.uIcc_of_le hu] at hr
    exact fun _ => (hq.of_le hr.1 hr.2).smul (hp _)

theorem map_ret (L : A →ₗ[K] B) (U) (f : KV 4 → A) (z) :
    L (ret U f z) = ret U (fun w => L (f w)) z := by
  simp only [ret, map_smul, map_integralZ]

theorem map_radon (L : A →ₗ[K] B) (M) (f : KV 4 → A) (t n) :
    L (radon M f t n) = radon M (fun w => L (f w)) t n := by
  simp only [radon, disk, map_smul, map_integralZ]

end Screen.Pulse.Center

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
