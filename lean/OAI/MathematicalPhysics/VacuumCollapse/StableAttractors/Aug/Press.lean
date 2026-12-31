module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.State
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Decode
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugParameter
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Para
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Phys
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionDomain
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.WaveEvolutionTimeAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.LinearEq.EvolutionClosed
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionCoeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Mode
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionGenerator
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveEvolutionState
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.StateAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.HCones
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobProductsPara
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierSupport
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierSobolev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EpochCarrierDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.Fld.SobPeriodicFldParam
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcElementaryODE

/-!
# Wave families on a stage

`Press`: Cauchy inputs into a para-wave equation. In `Press.Family`:

* `mild`, `ply_view`: polynomial control with losses for the projected
  solution (`view` at the chosen level, with value given by
  `restrict`); assume control of projected propagators.
* `script`: printing criterion into Slate (hence poly smoothness with
  compact derivative). Involves recovery of time derivatives.

Method:

* Duhamel at projected level. Only after projection are bounds required.
* Equal-step finite differences. At difference order r, use r levels of
  spatial regularity; commute the generator past differencing, replacing
  lower-order states in the commutator by projected states.
* Time regularity near each observation. Use a fixed (frozen slice)
  projection; locality gives a closed equation for this observation.
* Spacetime jets on the stage fed to the Script criterion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug

set_option autoImplicit false
set_option synthInstance.maxSize 512
open scoped Accelerate FastAdditive
@[expose] public section
noncomputable section

open Filter Topology Set Torus Wave Scale Slate ER

-- Raw wave data and force, then their scales.

abbrev Rush := Wave.State ER.IdS
abbrev Drop := ER.IdS → D 3

abbrev Wv := Y ER.IdS
abbrev Ac := Acc ER.IdS

/-- Inputs for a para-wave solve; cover and interval specified by the stage,
para parameter `b` and time origin `a`. -/
structure Press where
  eqn : LinearEq IdS
  init : Rush
  force : ℝ → Drop

namespace Press

abbrev para (s : Stage) (b : ℕ) := Mode.para s.cover b
abbrev S (k : ℕ) := Wv.Space k
abbrev H (k : ℕ) := Ac.Space k
abbrev Co := Fld 3 5 (Coeff IdS)

section
variable (p : Press) (s : Stage) (a : ℝ) (b : ℕ)

def out : ℝ → Rush :=
  p.eqn.run (para s b) a p.init (fun t => (0, p.force t))

def field : Tensor ℝ :=
  fun x => (p.out s a b (x 0)).phys.1 (X.tail x)

/-- Data after projection. -/
def restrict (t : ℝ) : Rush :=
  Wave.Boundary.out.proj s.cover (s.slice t) (p.out s a b t)

/-- Coefficient bundle. -/
def coeff (t : ℝ) : Co :=
  Fld.bundle 5 (slice p.eqn t)

end

/-- Qualitative coefficient regularity. We sometimes need this on a
slightly wider time interval `J`. -/
structure Trackable (s : Stage) (a : ℝ) (A : LinearEq IdS) (J : Set ℝ := I s a) : Prop where
  valid : s.Valid
  interval : OrdConnected J
  compact : IsCompact J
  span : I s a ⊆ J
  good (x : X 4) : (A.wp x).Good
  per (t : ℝ) : Per (slice A t)
  joint : ∀ t ∈ J, ∀ᶠ r in 𝓝 t, ∀ x, CAt 6 A (X.cons r x)

/-- Source continuous at level `k` through a neighborhood. -/
def Pour (J : Set ℝ) (k : ℕ) (f : ℝ → Drop) :=
  ∀ t ∈ J, ∀ᶠ r in 𝓝 t, Ac.Lim k f (𝓝 r) (f r)

/-- Regularity for solving on the stage. -/
structure Ready (s : Stage) (a : ℝ) (k : ℕ) (p : Press) (J : Set ℝ := I s a) : Prop where
  env : Trackable s a p.eqn J
  init : Wv.Has k p.init
  pour : Pour J k p.force

/-- Estimates for propagators on a single slab. -/
structure Quiet (K : Scale) (s : Stage) (a : ℋ ℝ) (b : ℋ ℕ)
    (c : ℋ (LinearEq IdS)) : Prop where
  out : Ev (Outflow c.wp (I s a) s.slice)
  poly (k : ℕ) : 2 ≤ k → Robust.Poly K s.slice (I s a) s.cover c (para s b) k

/-- Smoothly dependent families. -/
structure Family (K : Scale) (s : Stage) (a : ℋ ℝ) (b : ℋ ℕ)
    (k d : ℕ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℋ (E → Press)) (x : ℋ E) : Prop where
  cost : K.Modt ((2:ℝ) ^ b)
  ready (y : ℋ E) : K.Negl (y-x) → Ev (Ready s a k (p y))
  quiet (y : ℋ E) : K.Negl (y-x) → Quiet K s a b (p y).eqn
  coeff (t : ℋ ℝ) : Ev (t ∈ I s a) → K.PolyAt d (fun y => (p y).coeff t) x
  init : K.PolyAt d (fun y => Wv.pack k (p y).init) x
  force (t : ℋ ℝ) : Ev (t ∈ I s a) →
    K.PolyAt d (fun y => Ac.pack k ((p y).force t)) x

/-- Time regularity for printing to Slate at order `j`. -/
structure Timed (K : Scale) (s : Stage) (a : ℋ ℝ)
    (k d j : ℕ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℋ (E → Press)) (x : ℋ E) : Prop where
  coeff (t : ℋ ℝ) : Ev (t ∈ I s a) →
    TimeAt K d (j-1) (fun y => (p y).coeff) x t
  force (t : ℋ ℝ) : Ev (t ∈ I s a) →
    TimeAt K d (j-1) (fun y t => Ac.pack k ((p y).force t)) x t

end Press

variable {K : Scale} {d l j k n m : ℕ}
    {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x : ℋ E} {s : Stage}

namespace Press
open scoped Sat.Tactic
variable {a t : ℋ ℝ} {b : ℋ ℕ}

/-! ## Projection and generator -/

def down (h : m ≤ k) : S k →L[ℝ] S m := (Wv.incl (by exact_mod_cast h)).restrictScalars ℝ

/-- Inserting forcing as velocity component. -/
def inject (h : m ≤ k) : H k →L[ℝ] S m :=
  (Y.inVel ((sub_le_self _ zero_le_one).trans (by exact_mod_cast h))).restrictScalars ℝ

def posn (m : ℕ) : S m →L[ℝ] H m := Y.fst.restrictScalars ℝ
def vel (m : ℕ) : S (m+1) →L[ℝ] H m :=
  ((Ac.incl (by simp)).comp Y.snd).restrictScalars ℝ

abbrev cutRaw (s : Stage) (t : ℝ) := Boundary.out.proj (ι := IdS) s.cover (s.slice t)

section
variable (hs : s.Valid)
include hs

lemma cut_bd (k : ℕ) : ∃ C, ∀ t, Wv.Op k Wv k (cutRaw s t) C := by
  obtain ⟨_, _, _, h⟩ := Boundary.op_proj IdS k
  exact ⟨_, fun t => h _ (hs.cover t)⟩

/-- Observation at a fixed slice, on bundled states. -/
def P (k : ℕ) (t : ℝ) : S k →L[ℝ] S k :=
  ((cut_bd hs k).choose_spec t).clm.restrictScalars ℝ

lemma mP : K.Modt (P hs k t) :=
  (const_m _).mono_norm (Ev.all (((cut_bd hs k).choose_spec t).norm_clm_le))

lemma local_para (b : ℕ) (t) : (para s b).Local (s.slice t) :=
  (hs.cover t).samples_self

end

abbrev GType (m : ℕ) := S (m+1) →L[ℝ] S m
abbrev Output (m : ℕ) := Ac.Space (↑(m+1 : ℕ)-2)

/-- Pick moderate acceleration operators depending on frequency. -/
lemma accelerations (s : Stage) (m : ℕ) :
    ∃ A : ℕ → Co →L[ℝ] S (m+1) →L[ℝ] Output m,
      (∀ b c u, (A b c u).val = (para s b).acc c.val u.val) ∧
      ∀ (K : Scale) (b : ℋ ℕ), K.Modt ((2:ℝ)^b) → K.Modt (A b) := by
  obtain ⟨n, C, _, h⟩ := Mode.clm_para IdS (m+1 : ℕ)
  choose A hbound heq using h s.cover
  exact ⟨A, heq, fun _ b hb =>
    ((const_m C).mul (((const_m (s.cover.cost n)).mul hb).pow n)).mono_norm
      (Ev.all (hbound b))⟩

def pushV (m : ℕ) : (S (m+1) →L[ℝ] Output m) →L[ℝ] GType m :=
  ContinuousLinearMap.compL ℝ _ _ _ ((Y.inVel (by push_cast; linarith)).restrictScalars ℝ)

def slide (m : ℕ) : GType m :=
  ((Y.pair le_rfl).restrictScalars ℝ).comp ((vel m).prod 0)

/-- Generator, as an affine function of the coefficient. -/
def gen (s : Stage) (b m : ℕ) (c : Co) : GType m :=
  slide m + pushV m ((accelerations s m).choose b c)

lemma gen_val {b : ℕ} (c : Co) (u : S (m+1)) :
    (gen s b m c u).val = (u.val.2, (para s b).acc c.val u.val) := by
  rw [← (accelerations s m).choose_spec.1 b c u]
  exact Prod.ext (add_zero _) (zero_add _)

lemma gen_diff {b : ℕ} {d : WithTop ℕ∞} : ContDiff ℝ d (gen s b m) :=
  contDiff_const.add (pushV m ∘L (accelerations s m).choose b).contDiff

lemma gen_poly {c : ℋ (E → Co)} (hb : K.Modt ((2:ℝ)^b)) {d : ℕ∞}
    (hc : K.PolyAt d c x) :
    K.PolyAt d (fun y => gen s b m (c y)) x :=
  (PolyAt.const (const_m (slide m))).add
    ((hc.clm ((accelerations s m).choose_spec.2 K b hb)).fixL (pushV m))

/-- Slice locality in the form `P G P = P G`. -/
lemma gen_P (hs : s.Valid) {b : ℕ} (t : ℝ) (c : Co) (u : S (m+1)) :
    P hs m t (gen s b m c (P hs (m+1) t u)) = P hs m t (gen s b m c u) := by
  let eq : LinearEq IdS := fun x => c.val (X.tail x)
  have e : slice eq 0 = c.val := by funext x; simp [slice, eq]
  have hc : Has 5 (slice eq 0) := e ▸ c.has
  have q := LinearEq.local_gen (m := para s b) (by simp [para]) hc hc (fun _ _ => rfl)
    (P hs (m+1) t u).property u.property
    (Boundary.eqIn_out (hs.cover _) u.property.reg) (local_para hs b _)
  unfold LinearEq.gen at q; rw [e] at q
  apply HScale.Space.ext
  refine (Boundary.out_eq_iff (hs.cover _) (gen s b m c (P hs (m+1) t u)).property.reg
    (gen s b m c u).property.reg).mpr ?_
  rw [gen_val, gen_val]
  exact q

/-! ## Ordinary equations -/

open MeasureTheory

lemma start (hs : s.Valid) (a : ℝ) : a ∈ I s a :=
  left_mem_Icc.mpr (le_add_of_nonneg_right hs.pos.le)

section
variable {a : ℝ} {J : Set ℝ} {A : LinearEq IdS} {p : Press}

lemma Trackable.reg (h : Trackable s a A J) : COn 6 A (slab J) := by
  intro x hx
  simpa using (h.joint (x 0) hx).self_of_nhds (X.tail x)

lemma Trackable.eq_valid (h : Trackable s a A J) : A.Valid .raw J 1 := by
  have e : a < a+s.L := lt_add_of_pos_right a h.valid.pos
  have full : J.Nontrivial :=
    ⟨_, h.span (left_mem_Icc.mpr e.le), _, h.span (right_mem_Icc.mpr e.le), e.ne⟩
  exact LinearEq.valid_of_COn h.interval h.compact full (by decide : 5 ≤ 6)
    h.reg (fun t _ => h.per t) (fun x _ => h.good x) (by norm_num) (by norm_num)

lemma Pour.lower {f} (h : Pour J k f) (le : m ≤ k) : Pour J m f :=
  fun t ht => (h t ht).mono fun _ r => r.lower (by exact_mod_cast le)

lemma Pour.has {f t} (h : Pour J k f) (ht : t ∈ J) : Ac.Has k (f t) :=
  (h t ht).self_of_nhds.has

lemma Ready.lower (h : Ready s a k p J) (le : m ≤ k) : Ready s a m p J :=
  ⟨h.env, h.init.lower (by exact_mod_cast le), h.pour.lower le⟩

open Metric in
lemma widen {a b : ℝ} {P : ℝ → Prop} (h : ∀ t ∈ Icc a b, ∀ᶠ r in 𝓝 t, P r) :
    ∃ J, Icc a b ⊆ interior J ∧ OrdConnected J ∧ IsCompact J ∧ ∀ r ∈ J, P r := by
  have i : Icc a b ⊆ interior {r | P r} :=
    fun t ht => mem_interior_iff_mem_nhds.mpr (h t ht)
  obtain ⟨δ, hd, q⟩ := isCompact_Icc.exists_cthickening_subset_open isOpen_interior i
  exact ⟨_, (self_subset_thickening hd _).trans (thickening_subset_interior_cthickening δ _),
    ((convex_Icc a b).cthickening δ).ordConnected, isCompact_Icc.cthickening,
    fun _ hr => interior_subset (q hr)⟩

lemma Ready.wide (h : Ready s a k p) :
    ∃ J, I s a ⊆ interior J ∧ Ready s a k p J := by
  obtain ⟨_, e, c, m, q⟩ := widen
    (fun t ht => (h.env.joint t ht).eventually_nhds.and (h.pour t ht).eventually_nhds)
  exact ⟨_, e, ⟨h.env.valid, c, m, e.trans interior_subset,
    h.env.good, h.env.per, fun _ ht => (q _ ht).1⟩, h.init, fun _ ht => (q _ ht).2⟩

end

-- Our bundled expressions at lower levels compatible with the raw solve.

abbrev track (s : Stage) (a : ℝ) (b m : ℕ) (p : Press) (t : ℝ) : S m :=
  Wv.pack m (p.out s a b t)
abbrev source (k) (p : Press) (t : ℝ) : H k :=
  Ac.pack k (p.force t)
abbrev feed (hm : m ≤ k) (p : Press) (t : ℝ) : S m :=
  inject hm (source k p t)
def RHS (s : Stage) (a : ℝ) (b : ℕ) (hm : m ≤ k) (p : Press) (t : ℝ) :=
  gen s b m (p.coeff t) (track s a b (m+1) p t) + feed hm p t

/-- Solution in the sense of the evolution theory; continuous data
and forcing at one level. -/
structure Path (s : Stage) (b : ℕ) (p : Press) (J : Set ℝ) (u f : ℝ → S m) : Prop where
  uc : ContinuousOn u J
  fc : ContinuousOn f J
  solves : p.eqn.Solves (para s b) J (fun t => (u t).val) (fun t => (f t).val)

/-- A trajectory `u` along with its copy `u'` one level up, and its speed.
Keeps track of the equations under finite differences. -/
structure Trend (J : Set ℝ) (u : ℝ → S m) (u' : ℝ → S (m+1)) (v : ℝ → S m) : Prop where
  up : ContinuousOn u' J
  speed : ContinuousOn v J
  agrees (t : ℝ) : t ∈ J → (u' t).val = (u t).val
  prim : Wv.Prim (fun t => (u t).val) (fun t => (v t).val) J

namespace Trend
variable {J : Set ℝ} {u v f g : ℝ → S m} {u' f' : ℝ → S (m+1)}

lemma slope (h : Trend J u u' v) (q : Trend J f f' g) (r : ℝ) :
    Trend J (fun t => r • (u t - f t)) (fun t => r • (u' t - f' t)) (fun t => r • (v t - g t)) :=
  ⟨continuousOn_const.smul (h.up.sub q.up), continuousOn_const.smul (h.speed.sub q.speed),
    fun t ht => congrArg₂ (fun a b => (r:ℂ) • (a - b)) (h.agrees t ht) (q.agrees t ht),
    (h.prim.sub q.prim).smul (r:ℂ)⟩

lemma cont (h : Trend J u u' v) : ContinuousOn u J :=
  ((down (Nat.le_succ m)).continuous.comp_continuousOn h.up).congr
    fun t ht => HScale.Space.ext (h.agrees t ht).symm

end Trend

namespace Ready
variable {a : ℝ} {p : Press} {J : Set ℝ} (h : Ready s a k p J) (b : ℕ) {t : ℝ}
include h

lemma first : a ∈ J := h.env.span (start h.env.valid a)
lemma valid (m : ℕ) : p.eqn.Valid (para s b) J m := h.env.eq_valid.para ..

lemma coeff_c : ContinuousOn p.coeff J := by
  intro t ht
  have hc (x : X 3) : CAt 6 (fun z : ℝ × X 3 => p.eqn (X.cons z.1 z.2)) (t, x) :=
    (h.env.reg (X.cons t x) ht).comp (f := X.consEquiv 3) (t, x) (X.consEquiv 3).contDiff.contDiffAt
  exact (Fld.cAt_bundle (l := 5) (k := 1) (by norm_num) (by norm_num) hc
    (Eventually.of_forall h.env.per)).continuousAt.continuousWithinAt

lemma coeff_val (ht : t ∈ J) : (p.coeff t).val = slice p.eqn t :=
  let ⟨_, q⟩ := h.env.eq_valid.low
  Fld.val_bundle (q.bd t ht).has

lemma gen_eq (u : S (m+1)) (ht : t ∈ J) :
    (gen s b m (p.coeff t) u).val = p.eqn.gen (para s b) t u.val := by
  rw [gen_val, h.coeff_val ht]; rfl

lemma gen_c (m) : ContinuousOn (fun t => gen s b m (p.coeff t)) J :=
  (gen_diff (d := 1)).continuous.comp_continuousOn h.coeff_c

lemma pours : Ac.ContOn k p.force J :=
  fun t ht => (h.pour t ht).self_of_nhds.mono nhdsWithin_le_nhds

lemma feed_c (hm : m ≤ k) : ContinuousOn (feed hm p) J :=
  (inject hm).continuous.comp_continuousOn h.pours.pack

lemma feed_val (hm : m ≤ k) (ht : t ∈ J) : (feed hm p t).val = (0, p.force t) :=
  Prod.ext rfl (h.pours.has ht).pack_val

lemma feed_cont : Wv.ContOn k (fun t => (0, p.force t)) J :=
  (HScale.contOn_val_iff.mpr (h.feed_c le_rfl)).congr fun _ ht => (h.feed_val le_rfl ht).symm

lemma force_i : Wv.Intble k (fun t => (0, p.force t)) (volume.restrict J) :=
  h.feed_cont.intble h.env.compact

lemma cont (hm : m ≤ k) : Wv.ContOn m (p.out s a b) J :=
  ((h.valid b k).cont_run h.first h.init h.force_i).lower (by exact_mod_cast hm)

lemma val (hm : m ≤ k) (ht : t ∈ J) : (track s a b m p t).val = p.out s a b t :=
  ((h.cont b hm).has ht).pack_val

lemma initial : p.out s a b a = p.init :=
  (h.valid b k).run_initial h.first h.init _

lemma has (ht : t ∈ J) : Wv.Has k (p.out s a b t) := (h.cont b le_rfl).has ht

lemma restrict_has (ht : t ∈ J) : Wv.Has k (p.restrict s a b t) :=
  let ⟨_, op⟩ := cut_bd h.env.valid k
  (op t).has (h.has b ht)

lemma start_track (hm : m ≤ k) : track s a b m p a = down hm (Wv.pack k p.init) :=
  HScale.Space.ext ((h.val b hm h.first).trans ((h.initial b).trans h.init.pack_val.symm))

lemma prim : Wv.Prim (p.out s a b) (fun t =>
    p.eqn.gen (para s b) t (p.out s a b t) + (0, p.force t)) J :=
  (h.valid b k).solves_run h.first h.init h.force_i

lemma route (hm : m ≤ k) : Path s b p J (track s a b m p) (feed hm p) where
  uc := (h.cont b hm).pack
  fc := h.feed_c hm
  solves := by
    refine (h.prim b).congr h.env.interval (fun _ ht => h.val b hm ht) ?_
    filter_upwards [ae_restrict_mem h.env.compact.measurableSet] with t ht
    rw [h.val b hm ht, h.feed_val hm ht]

lemma trend (hm : m < k) :
    Trend J (track s a b m p) (track s a b (m+1) p) (RHS s a b hm.le p) where
  up := (h.cont b hm).pack
  speed := ((h.gen_c b m).clm_apply (h.cont b hm).pack).add (h.feed_c hm.le)
  agrees _ ht := (h.val b hm ht).trans (h.val b hm.le ht).symm
  prim := by
    refine (h.prim b).congr h.env.interval (fun _ ht => h.val b hm.le ht) ?_
    filter_upwards [ae_restrict_mem h.env.compact.measurableSet] with t ht
    rw [RHS, HScale.Space.val_add, h.gen_eq b _ ht, h.val b hm ht, h.feed_val _ ht]

/-- Pass back from a trend to a solution, with residual forcing. -/
lemma path {u v : ℝ → S m} {u' : ℝ → S (m+1)} (q : Trend J u u' v) :
    Path s b p J u (fun t => v t - gen s b m (p.coeff t) (u' t)) where
  uc := q.cont
  fc := q.speed.sub ((h.gen_c b m).clm_apply q.up)
  solves := by
    refine q.prim.congr h.env.interval (fun _ _ => rfl) ?_
    filter_upwards [ae_restrict_mem h.env.compact.measurableSet] with t ht
    rw [HScale.Space.val_sub, h.gen_eq b _ ht, q.agrees _ ht]
    exact add_sub_cancel ..

end Ready

/-! ## Duhamel in projection -/

section
variable {a : ℝ} {b : ℕ} {p : Press} {t : ℝ}

def send (s : Stage) (b : ℕ) (p : Press) (t r : ℝ) (v : S m) : S m :=
  Wv.pack m (p.eqn.U (para s b) t r v.val)

variable (hs : s.Valid)
    (hv : p.eqn.Valid (para s b) (I s a) m)
    (ht : t ∈ I s a)
include hv ht

lemma sent {r} (hr : r ∈ I s a) (v : S m) :
    (send s b p t r v).val = p.eqn.U (para s b) t r v.val :=
  ((hv.op_U.choose_spec t ht r hr).has v.property).pack_val

/-- For outflow, the bound on projected transport can be used on an
already projected input. -/
lemma sent_bound (ho : Outflow p.eqn.wp (I s a) s.slice)
    {r} (hr : r ∈ I s a) (hle : r ≤ t)
    {C} (h : Wv.Op m Wv m (cutRaw s t ∘ p.eqn.U (para s b) t r) C)
    (v : S m) :
    ‖P hs m t (send s b p t r v)‖ ≤ C * ‖P hs m r v‖ := by
  let w := P hs m r v
  have eq : v.val.EqIn w.val (s.slice r) :=
    (Boundary.eqIn_out (hs.cover _) v.property.reg).symm
  let u := hv.op_U.choose_spec _ ht _ hr
  have q := hv.U_out ho (fun _ _ => local_para hs b _) (fun _ _ => ⟨_, hs.cover _⟩)
    hr ht hle v.property w.property eq
  have e := (Boundary.out_eq_iff (hs.cover _) (u.has v.property).reg
    (u.has w.property).reg).mpr q
  rw [← sent hv ht hr v] at e
  have f : P hs m t (send s b p t r v) = h.clm w := HScale.Space.ext e
  rw [f]
  exact ContinuousLinearMap.le_of_opNorm_le _ h.norm_clm_le w

lemma duhamel {u f : ℝ → S m} (path : Path s b p (I s a) u f) :
    P hs m t (u t) = P hs m t (send s b p t a (u a)) +
      ∫ r in a..t, P hs m t (send s b p t r (f r)) := by
  let g := fun r => send s b p t r (f r)
  have ha := start hs a
  have hi := (HScale.contOn_val_iff.mpr path.fc).intble (μ := volume) hv.compact
  have sub := hv.interval.uIcc_subset ha ht
  have q := (hv.intble_U ht hi).subset sub
  have e : u t = send s b p t a (u a) + ∫ r in a..t, g r := by
    apply HScale.Space.ext
    rw [HScale.Space.val_add, sent hv ht ha]
    exact (hv.duhamel (HScale.contOn_val_iff.mpr path.uc) path.solves hi ha ht).trans
      (congrArg (_ + ·) q.val_intervalIntegral_pack.symm)
  have int : IntervalIntegrable g volume a t := q.intervalIntegrable
  rw [e, map_add, ← (P hs m t).intervalIntegral_comp_comm int]

end

lemma integral_m {f : ℋ (ℝ → E)} (ht : Ev (t ∈ I s a))
    (h : ∀ r : ℋ ℝ, Ev (r ∈ Icc a t) → K.Modt (f r)) :
    K.Modt (∫ r in a..t, f r) := by
  obtain ⟨b, hb⟩ := Modt.uniform (f := f) (P := fun r => Ev (r ∈ Icc a t)) (by sati) h
  have v : Ev (∀ r ∈ Icc a t, ‖f r‖ ≤ K.val^b) :=
    Ev.forall_iff.mpr fun r => Ev.imp_iff.mpr (hb r)
  refine ((K.pow_mag b).bd.modt.mul (const_m s.L)).mono_norm ?_
  evt [ht, v]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K.val^b)
    (fun r hr => v r (by simpa [ht.1] using uIoc_subset_uIcc hr))).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (zero_le_one.trans K.one_lt.le) _)
  rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
  linarith only [ht.2]

namespace Family

variable {p : ℋ (E → Press)}
    (h : Family K s a b k d p x)
include h

lemma valid : s.Valid :=
  Ev.const_iff.mp ((h.ready _ .refl).mono fun r => r.env.valid)

lemma sent_m (hm : 2 ≤ m) {y : ℋ E} (hy : K.Negl (y-x)) (ht : Ev (t ∈ I s a))
    {r : ℋ ℝ} (hr : Ev (r ∈ I s a)) (le : Ev (r ≤ t)) {v : ℋ (S m)}
    (hv : K.Modt (P h.valid m r v)) :
    K.Modt (P h.valid m t (send s b (p y) t r v)) := by
  obtain ⟨C, hc, q⟩ := (h.quiet _ hy).poly m hm
  refine (hc.mul hv.norm).mono_norm ?_
  evt [ht, hr, le, h.ready _ hy, (h.quiet _ hy).out, q] with ht hr le ready out q
  exact sent_bound h.valid (ready.valid b m) ht out hr le (q _ hr _ ht le) _

/-- Estimate for a general solution by initial data and projected forcing. -/
lemma bound (hm : 2 ≤ m) {y : ℋ E} (hy : K.Negl (y-x)) {u f : ℋ (ℝ → S m)}
    (path : Ev (Path s b (p y) (I s a) u f)) (init : K.Modt (u a))
    (force : ∀ r : ℋ ℝ, Ev (r ∈ I s a) → K.Modt (P h.valid m r (f r)))
    (ht : Ev (t ∈ I s a)) :
    K.Modt (P h.valid m t (u t)) := by
  have i := h.sent_m hm hy ht (Ev.all (start h.valid a)) (ht.mono fun q => q.1)
    ((mP h.valid).at_modt init)
  have j : K.Modt (∫ r in a..t, P h.valid m t (send s b (p y) t r (f r))) := by
    apply integral_m ht
    intro r hr
    have d : Ev (r ∈ I s a) := by
      evt [ht, hr]
      exact ⟨hr.1, hr.2.trans ht.2⟩
    exact h.sent_m hm hy ht d (hr.mono fun q => q.2) (force _ d)
  refine (i.add j).congr ?_
  evt [ht, path, h.ready _ hy] with ht path v
  exact (duhamel h.valid (v.valid b m) ht path).symm

/-! ## Finite differences -/

lemma born (hm : m ≤ k) :
    K.PolyAt d (fun y => track s a b m (p y) a) x :=
  (h.init.fixL (down hm)).congr fun _ hy =>
    (h.ready _ hy).mono fun c => (c.start_track b hm).symm

lemma fuel (hm : m ≤ k) (ht : Ev (t ∈ I s a)) :
    K.PolyAt d (fun y => feed hm (p y) t) x :=
  (h.force _ ht).fixL (inject hm)

/-- Projected solution (`restrict`) bundled at level `m`. -/
abbrev view (hs : s.Valid) (a : ℝ) (b m : ℕ) (p : Press) (t : ℝ) :=
  P hs m t (track s a b m p t)

/-- Moderation (up to full regularity). -/
lemma mild (hm : 2 ≤ m) (hk : m ≤ k) {y : ℋ E} (hy : K.Negl (y-x))
    (ht : Ev (t ∈ I s a)) :
    K.Modt (view h.valid a b m (p y) t) :=
  bound h hm hy ((h.ready _ hy).mono fun c => c.route b hk) ((born h hk).transfer hy).val
    (fun _ hr => Modt.at_modt (mP _) ((fuel h hk hr).transfer hy).val) ht

variable (L : FStride K E)

/-- The trend relation is linear. -/
lemma qtrend (hm : m < k) (n) {y : ℋ E} (hy : K.Negl (y-x)) :
    Ev (Trend (I s a)
      (fun r => L.Q n (fun z => track s a b m (p z) r) y)
      (fun r => L.Q n (fun z => track s a b (m+1) (p z) r) y)
      (fun r => L.Q n (fun z => RHS s a b hm.le (p z) r) y)) := by
  induction n generalizing y with
  | zero => exact (h.ready _ hy).mono fun c => c.trend b hm
  | succ n ih =>
    evt [ih (L.move hy), ih hy] with u v
    simp_rw [L.step]
    exact u.slope v _

omit h in
/-- Residual forcing of the differenced path, after projection. Abstractly:
commute through `M`, which is local (in the sense that when projecting
its output we may project the input as well). In the commutator we need
only **lower** differences of projected inputs. -/
lemma qforce {y : ℋ E} (hy : K.Negl (y-x)) {u : ℋ (E → F)} {M : ℋ (E → F →L[ℝ] G)}
    {f : ℋ (E → G)} {T : ℋ (F →L[ℝ] F)} {P : ℋ (G →L[ℝ] G)}
    (mP : K.Modt P) (loc : Ev (∀ z v, P (M z (T v)) = P (M z v)))
    (hn : n ≤ d) (pm : K.PolyAt d M x) (pf : K.PolyAt d f x)
    (mu : ∀ r < n, ∀ z : ℋ E, K.Negl (z-x) →
      K.Modt (L.Q r (fun w => T (u w)) z)) :
    K.Modt (P (L.Q n (fun z => M z (u z) + f z) y - M y (L.Q n u y))) := by
  have c := L.commutator (f := M)
    (fun r hr z hz => pm.stride L (by exact_mod_cast hr.trans hn) hz) mu hy
  refine (mP.at_modt (c.add (pf.stride L (by exact_mod_cast hn) hy))).congr ?_
  evt [loc]
  have e : (fun z => P (M z (T (u z)))) = (fun z => P (M z (u z))) :=
    funext fun _ => loc _ _
  rw [L.add, sub_add_eq_add_sub, map_sub, map_sub, L.clm T, loc,
    map_add, map_add, ← L.clm P, e, L.clm P]

/-- Difference estimate: by Duhamel, `qforce`, then lower-order estimates. -/
lemma qbound (hd : n ≤ d) (hm : 2 ≤ m) (hk : m+n ≤ k)
    {y : ℋ E} (hy : K.Negl (y-x)) (ht : Ev (t ∈ I s a)) :
    K.Modt (L.Q n (fun z => view h.valid a b m (p z) t) y) := by
  induction n using Nat.strong_induction_on generalizing m y t with
  | h n ih =>
    by_cases hz : n = 0
    · subst n; exact mild h hm (by omega) hy ht
    have r : m < k := by omega
    let U : ℋ (ℝ → S m) := fun t => L.Q n (fun z => track s a b m (p z) t) y
    have mv : K.Modt (P h.valid m t (U t)) := by
      refine h.bound hm hy (u := U)
        (((h.ready _ hy).and (h.qtrend L r n hy)).mono (fun ⟨c, q⟩ => c.path b q))
        ((h.born r.le).stride L (by exact_mod_cast hd) hy) ?_ ht
      intro t ht
      exact qforce L (u := fun z => track s a b _ (p z) t)
        (M := fun z => gen s b m ((p z).coeff t)) (f := fun z => feed r.le (p z) t)
        hy (mP h.valid (k := m) (t := t)) (Ev.all fun _ v => gen_P h.valid t _ v)
        hd (gen_poly h.cost (h.coeff t ht)) (fuel h r.le ht)
        (fun i hi z hz => ih i hi (by omega) (by omega) (by omega) hz ht)
    exact mv.congr (Ev.all (L.clm _ _ _).symm)

/-- Smoothness, losing one level for each difference. -/
lemma ply_view (ht : Ev (t ∈ I s a)) (hd : n+1 ≤ d) (hm : 2 ≤ m) (hk : m+n+1 ≤ k) :
    K.PolyAt n (fun y => view h.valid a b m (p y) t) x := by
  apply poly_stride
  intro L r hr y hy
  norm_cast at hr
  exact qbound h L (hr.trans hd) hm (by omega) hy ht

lemma projected (ht : Ev (t ∈ I s a)) (hm : m ≤ k)
    {y : ℋ E} (hy : K.Negl (y-x)) :
    Ev ((view h.valid a b m (p y) t).val = (p y).restrict s a b t) := by
  evt [h.ready _ hy, ht] with c ht
  rw [Press.restrict, ← c.val b hm ht]
  rfl

end Family

/-! ## Higher time regularity -/

namespace Ready
variable {a : ℝ} {p : Press} {J : Set ℝ} (h : Ready s a k p J) (b : ℕ) {t : ℝ}
include h

lemma deriv (hm : m < k) (ht : t ∈ interior J) :
    HasDerivAt (track s a b m p) (RHS s a b hm.le p t) t := by
  obtain ⟨_, c, _, q⟩ := h.trend b hm
  have d := q.deriv (HScale.contOn_val_iff.mpr c) h.env.interval
    (interior_subset ht) (track s a b m p t).property
  simp_rw [HScale.pack_of_val] at d
  exact d.hasDerivAt (mem_interior_iff_mem_nhds.mp ht)

omit h in
lemma pos_eq {b : ℕ} (hm : m ≤ k) (t : ℝ) :
    posn m (RHS s a b hm p t) = vel m (track s a b (m+1) p t) := by
  apply HScale.Space.ext
  change (RHS s a b hm p t).val.1 = _
  rw [RHS, HScale.Space.val_add, gen_val]
  exact add_zero _

/-- The observed path, with slice frozen at time `z`, solves a closed equation. -/
lemma projected_deriv (hm : m < k) (ht : t ∈ interior J) (z : ℝ) :
    HasDerivAt (fun r => P h.env.valid m z (track s a b m p r))
      (P h.env.valid m z (gen s b m (p.coeff t) (P h.env.valid (m+1) z (track s a b _ p t)) +
        feed hm.le p t)) t := by
  rw [map_add, gen_P, ← map_add]
  exact (P h.env.valid m z).hasFDerivAt.comp_hasDerivAt t (h.deriv b hm ht)

omit h in
lemma P_pos (hs : s.Valid) {m} (u : S m) (v : S (m+1))
    (e : posn m u = vel m v) (z : ℝ) :
    posn m (P hs m z u) = vel m (P hs (m+1) z v) := by
  have e' : u.val.1 = v.val.2 := congrArg HScale.Space.val e
  let M (f : Drop) := fun i => s.cover.extend (s.slice z) (f i)
  apply HScale.Space.ext
  change M u.val.1 = M v.val.2
  rw [e']

lemma pos_deriv (hm : m < k) (ht : t ∈ interior J) (z : ℝ) :
    HasDerivAt (fun r => posn m (P h.env.valid m z (track s a b _ p r)))
      (vel m (P h.env.valid (m+1) z (track s a b _ p t))) t := by
  rw [← P_pos h.env.valid _ _ (pos_eq hm.le t)]
  exact (posn m).hasFDerivAt.comp_hasDerivAt t ((P h.env.valid m z).hasFDerivAt.comp_hasDerivAt t
    (h.deriv b hm ht))

lemma reg_zero (hm : m ≤ k) (ht : t ∈ interior J) : CAt 0 (track s a b m p) t :=
  contDiffAt_zero.mpr ⟨_, mem_interior_iff_mem_nhds.mp ht, (h.cont b hm).pack⟩

variable (ht : t ∈ interior J) (c : CAt (j-1 : ℕ) p.coeff t)
    (cf : CAt (j-1 : ℕ) (Press.source k p) t)
include ht c cf

/-- Qualitative time regularity, even for the unprojected solution.
This gives classical spacetime differentiability up to (and across)
the spatial boundary. -/
lemma reg (hm : m+n ≤ k) (hn : n ≤ j) : CAt n (track s a b m p) t := by
  induction n generalizing m with
  | zero => exact h.reg_zero b (by omega) ht
  | succ n ih =>
    have u : m < k := by omega
    have g : CAt n (fun r => gen s b m (p.coeff r)) t :=
      gen_diff.contDiffAt.comp t (c.lower (by exact_mod_cast show n ≤ j-1 by omega))
    have q : CAt n (RHS s a b u.le p) t :=
      (g.clm_apply (ih (by omega) (by omega))).add (CAt.clm
        (cf.lower (by exact_mod_cast show n ≤ j-1 by omega)) (inject u.le))
    rw [Nat.cast_succ]
    exact q.succ_of_hasDerivAt ((isOpen_interior.eventually_mem ht).mono fun _ => h.deriv b u)

lemma reg_pos (hm : m+j+1 ≤ k) : CAt (j+1 : ℕ) (fun r => posn m (track s a b m p r)) t := by
  rw [Nat.cast_add, Nat.cast_one]
  refine CAt.succ_of_hasDerivAt ?_ (CAt.clm (h.reg b ht c cf (by omega) le_rfl) (vel m))
  filter_upwards [isOpen_interior.eventually_mem ht] with r hr
  have u : m < k := by omega
  rw [← pos_eq u.le r]
  exact (posn m).hasFDerivAt.comp_hasDerivAt r (h.deriv b u hr)

end Ready

lemma timed_rhs {c : ℋ (E → ℝ → Co)} {u : ℋ (E → ℝ → S (m+1))}
    {f : ℋ (E → ℝ → S m)}
    (hb : K.Modt ((2:ℝ)^b))
    (cc : TimeAt K d j c x t) (cu : TimeAt K d j u x t) (cf : TimeAt K d j f x t)
    (hd : 1 ≤ d) :
    TimeAt K d j (fun y r => gen s b m (c y r) (u y r) + f y r) x t := by
  have p := cc.prodMk (cu.prodMk cf)
  have q : K.PolyAt (d+j:ℕ) (fun z => z) (c x t, u x t, f x t) := .id p.p0.val
  exact p.post (((gen_poly hb q.fst).clm_apply q.snd.fst).add q.snd.snd) hd

namespace Family

variable {p : ℋ (E → Press)}
    (h : Family K s a b k d p x)
    (u : Timed K s a k d j p x)
    (ht : Ev (t ∈ I s a))
    {r : ℕ} (hr : 1 ≤ r) (hd : r+1 ≤ d)
include h u ht hr hd

omit u hr hd in
lemma window {y : ℋ E} (hy : K.Negl (y-x)) :
    Ev (∃ J, t ∈ interior J ∧ Ready s a k (p y) J) := by
  evt [ht, h.ready _ hy] with ht c
  obtain ⟨_, q, g⟩ := c.wide
  exact ⟨_, q ht, g⟩

/-- Parameter-dependent time derivatives. Freeze projection at the
observation time. This gives the stronger (polynomial) version of
`Ready.reg`, for that projected curve. -/
lemma clock (hm : 2 ≤ m) (hn : n ≤ j) (hk : m+n+r+1 ≤ k) :
    TimeAt K r n (fun y z => P h.valid m t (track s a b m (p y) z)) x t := by
  induction n generalizing m with
  | zero =>
    refine .zero ?_ (ply_view h ht hd hm (by omega))
    intro y hy
    refine (h.window ht hy).mono fun ⟨_, ht, g⟩ => ?_
    exact ((g.reg_zero b (by omega) ht).clm _).ev (by simp)
  | succ n ih =>
    have w : m < k := by omega
    have i := ih (m := m+1) (by omega) (by omega) (by omega)
    have c := (u.coeff t ht).lower (show r ≤ d by omega) (show n ≤ j-1 by omega)
    have f := (u.force t ht).lower (show r ≤ d by omega) (show n ≤ j-1 by omega)
    have rhs := timed_rhs (s := s) h.cost c i (f.clm (const_m (inject w.le)) hr) hr
    refine (rhs.clm (mP h.valid (k := m) (t := t)) hr).primitive
      (h.ply_view ht hd hm (by omega)) ?_
    intro y hy
    refine (h.window ht hy).mono fun ⟨_, ht, g⟩ => ?_
    exact (isOpen_interior.eventually_mem ht).mono fun _ ht => g.projected_deriv b w ht t

/-- One additional derivative for position. -/
lemma clock_pos (hm : 2 ≤ m) (hk : m+j+r+2 ≤ k) :
    TimeAt K r (j+1) (fun y z => posn m (P h.valid m t (track s a b m (p y) z))) x t := by
  have q := clock h u ht hr hd (show 2 ≤ m+1 by omega) le_rfl (by omega)
  refine (q.clm (const_m (vel m)) hr).primitive
    ((h.ply_view ht hd hm (by omega)).fixL (posn m)) ?_
  intro y hy
  refine (h.window ht hy).mono fun ⟨_, ht, g⟩ => ?_
  exact (isOpen_interior.eventually_mem ht).mono fun _ ht => g.pos_deriv b (by omega) ht t

end Family
end Press

/-! ## Fields supplied as curves in spatial spaces -/

abbrev LineField (r : ℝ) := ℝ → Fld 3 r (ER.Ten ℝ)

namespace LineField

abbrev R (s : ℝ) := Fld 3 s (Ten ℝ)
variable {b t : ℝ} {u : LineField b}

def field (u : LineField b) : Tensor ℝ :=
  fun x => (u (x 0)).val (X.tail x)

lemma slice_field : slice u.field t = (u t).val := by funext x; simp [slice, field]

/-- A time curve in a high spatial norm produces a regular field. -/
lemma climb (hb : 3 + j ≤ b) {x : X 4} (h : CAt j u (x 0)) : CAt j u.field x := by
  let L := Fld.eval (E := Ten ℝ) (show (3:ℕ)/2 < b by push_cast; linarith)
  have he : CAt j L (X.tail x) := Ev.const_iff.mp
    ((poly_fld_eval (K := Ep.K) (by push_cast; linarith) _).reg _ le_rfl)
  exact (he.chain (X.tailL 3).contDiff.contDiffAt).clm_apply
    (h.comp (f := fun z : X 4 => z 0) x (contDiff_apply ℝ ℝ (0:Fin 4)).contDiffAt)

lemma field_diff (hb : 4 ≤ b) (h : CAt 1 u t) (x : X 3) :
    DifferentiableAt ℝ u.field (X.cons t x) :=
  (climb (j := 1) (x := X.cons t x) (by push_cast; linarith) h).diff1

lemma pd_time (hb : 4 ≤ b) (h : CAt 1 u t) (x : X 3) :
    pd 0 u.field (X.cons t x) = (deriv u t).val x := by
  apply (hasDerivAt_slice (field_diff hb h x)).unique
  simp_rw [slice_field]
  exact (Fld.eval (by push_cast; linarith) x).hasFDerivAt.comp_hasDerivAt _ h.diff1.hasDerivAt

lemma dt_germ (hb : 4 ≤ b) {z : X 4} (h : CAt 1 u (z 0)) :
    pd 0 u.field =ᶠ[𝓝 z] field (deriv u) := by
  filter_upwards [((continuous_apply 0).tendsto z).eventually
    (CAt.ev_nat (n := 1) h)] with y hy
  simpa [field] using pd_time hb hy (X.tail y)

lemma horizontal (hb : 4 ≤ b) (i) {z : X 4} (h : CAt 1 u (z 0)) :
    pd (Fin.succ i) u.field =ᶠ[𝓝 z]
      field (fun r => Fld.partialOp (by push_cast; linarith) le_rfl i (u r)) := by
  filter_upwards [((continuous_apply 0).tendsto z).eventually
    (CAt.ev_nat (n := 1) h)] with y hy
  have h' := pd_slice i (field_diff hb hy (X.tail y))
  rw [X.cons_tail, slice_field] at h'
  exact h'.symm

/-- `TimeAt` gives poly dependence of spacetime derivatives of the field. -/
lemma out_poly (hb : 3+j ≤ b) {u : ℋ (E → LineField b)} {z : ℋ (X 4)}
    (c : TimeAt K d j u x (z 0)) (hd : 1 ≤ d)
    (v : List (Fin 4)) (hv : v.length ≤ j) {f : ℋ (E → Tensor ℝ)}
    (e : ∀ y : ℋ E, K.Negl (y-x) → Ev (f y =ᶠ[𝓝 z] (u y).field)) :
    K.PolyAt d (fun y => pds v (f y) z) x := by
  induction v using List.reverseRecOn generalizing j b f with
  | nil =>
    have p : (↑(3:ℕ):ℝ) / 2 < b := by push_cast; linarith
    have m : K.Modt (Fld.eval (E := Ten ℝ) p (X.tail z)) :=
      (const_m _).mono_norm (Ev.all (Fld.norm_eval_le ..))
    exact (c.p0.clm m).congr fun _ hy => (e _ hy).mono fun q => q.self_of_nhds.symm
  | append_singleton v i ih =>
    cases j with
    | zero => simp at hv
    | succ j =>
      simp_rw [pds_append]
      have hv' : v.length ≤ j := by simpa using hv
      push_cast at hb
      have p : 4 ≤ b := by linarith
      have pd (y : ℋ E) (hy : K.Negl (y-x)) :
          Ev (CAt 1 (u y) (z 0) ∧ pd i (f y) =ᶠ[𝓝 z] pd i (u y).field) := by
        evt [c.reg y hy, e y hy] with r e
        exact ⟨r.self_of_nhds.lower (by simp), e.eventually_nhds.mono fun _ => pd_congr _⟩
      cases i using Fin.cases with
      | zero =>
        exact ih (by linarith) (c.dt le_rfl) hv' fun y hy =>
          (pd y hy).mono fun ⟨c, e⟩ => e.trans (dt_germ p c)
      | succ i =>
        let L : R b →L[ℝ] R (b-1) := Fld.partialOp (by push_cast; linarith) le_rfl i
        exact ih (by linarith) ((c.lower le_rfl (by omega)).clm (const_m L) hd) hv' fun y hy =>
          (pd y hy).mono fun ⟨c, e⟩ => e.trans (horizontal p i c)

/-- Can first take a spatial word, for the layers in the printing criterion. -/
lemma buttons (w : List (Fin 3)) (hb : 3 + j + w.length ≤ b) :
    ∃ q : ℝ, 3 + j ≤ q ∧ ∃ M : R b →L[ℝ] R q,
      ∀ v, (M v).val = pds w v.val := by
  induction w generalizing j with
  | nil => exact ⟨_, by simpa using hb, ContinuousLinearMap.id ℝ _, fun _ => rfl⟩
  | cons i w ih =>
    obtain ⟨q, hq, M, e⟩ := ih (j := j+1) (by
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hb
      push_cast; linarith)
    push_cast at hq
    refine ⟨q-1, by linarith, (Fld.partialOp (by push_cast; linarith) le_rfl i).comp M, fun v => ?_⟩
    rw [ContinuousLinearMap.comp_apply, Fld.val_partialOp, e]; rfl

lemma button {q : ℝ} {M : R b →L[ℝ] R q} {w}
    (m : ∀ v, (M v).val = pds w v.val)
    {f : Tensor ℝ} {u : ℝ → R b} {z} (e : f =ᶠ[𝓝 z] field u) :
    layer f w =ᶠ[𝓝 z] field (M ∘ u) := by
  refine (layer_congr e w).trans (Eventually.of_forall fun x => ?_)
  change pds w (slice (field u) (x 0)) _ = (M (u _)).val _
  rw [m, slice_field]

lemma out_print {a : ℝ} {f : Tensor ℝ} (hb : 3 + j + l ≤ b)
    (h : ∀ z ∈ sheet s a, ∃ u : ℝ → R b, CAt j u (z 0) ∧ f =ᶠ[𝓝 z] field u) :
    Printable s l j a f := by
  rintro ⟨w, hw⟩ z hz
  obtain ⟨u, c, e⟩ := h _ hz
  obtain ⟨_, p, M, m⟩ := buttons w (le_trans (by gcongr) hb)
  exact CAt.congr (climb p (c.clm M)) (button m e)

lemma out_layer {f : ℋ (E → Tensor ℝ)} {u : ℋ (E → ℝ → R b)} {z : ℋ (X 4)}
    (c : TimeAt K d j u x (z 0)) (hd : 1 ≤ d)
    (e : ∀ y : ℋ E, K.Negl (y-x) → Ev (f y =ᶠ[𝓝 z] field (u y)))
    (w : List (Fin 3)) (hb : 3 + j + w.length ≤ b)
    (v : List (Fin 4)) (hv : v.length ≤ j) :
    K.PolyAt d (fun y => pds v (layer (f y) w) z) x := by
  obtain ⟨_, p, M, m⟩ := buttons w hb
  exact out_poly p (c.clm (const_m M) hd) hd v hv fun y hy =>
    (e y hy).mono fun e => button m e

end LineField

namespace Press
open LineField
variable {a t : ℋ ℝ} {b : ℋ ℕ}

/-! ## Printing the solution -/

abbrev Top (m : ℕ) := (↑(3:ℕ):ℝ)/2 < m

def pen (h : Top m) : H m →L[ℝ] R m := synrPiCLM h
def look (h : Top m) : S m →L[ℝ] R m := (pen h).comp (posn m)

lemma look_eq (hs : s.Valid) (t : ℝ) (hi : Top m) (v : S m) :
    EqOn (look hi v).val (look hi (P hs m t v)).val (interior (s.slice t)) := by
  intro x hx
  funext i
  have e := Boundary.eqIn_out (hs.cover t) v.property.reg
  exact congrArg Complex.re ((eqIn_syn_iff ((v.property.y1 i).tor_summable hi)
    (((P hs m t v).property.y1 i).tor_summable hi)).mp (e.1 i).symm hx)

namespace Ready
variable {a : ℝ} {p : Press} {J : Set ℝ}
    (h : Ready s a k p J) (b : ℕ) (hi : Top m) (hm : m ≤ k) {z : X 4} (hz : z 0 ∈ interior J)
include h hm hz

lemma field : p.field s a b =ᶠ[𝓝 z] LineField.field (fun r => look hi (track s a b m p r)) := by
  filter_upwards [((continuous_apply 0).tendsto z) (mem_interior_iff_mem_nhds.mp hz)] with y hy
  rw [Press.field, ← h.val b hm hy]; rfl

lemma focus (inD : z ∈ interior (sheet s a)) :
    p.field s a b =ᶠ[𝓝 z]
      LineField.field (fun r => look hi (P h.env.valid m (z 0) (track s a b m p r))) := by
  have t : X.tail z ∈ interior (s.slice (z 0)) := by
    rw [h.env.valid.interior_slice, mem_preimage, X.cons_tail]
    exact interior_mono (show sheet s a ⊆ s.D from fun _ hx => hx.1) inD
  refine (h.field b hi hm hz).trans ?_
  filter_upwards [((show Continuous X.tail by fun_prop).tendsto z).eventually
    (isOpen_interior.eventually_mem t)] with y hy
  exact look_eq h.env.valid _ hi _ hy
end Ready

namespace Family
variable {p : ℋ (E → Press)}
    (h : Family K s a b k d p x)
    (u : Timed K s a k d j p x)
include h u

lemma printable (hi : Top m) (hm : 3+(j+1)+l ≤ m) (hk : m+j+1 ≤ k)
    {y : ℋ E} (hy : K.Negl (y-x)) :
    Ev (Printable s l (j+1) a ((p y).field s a b)) := by
  have e : Ev (∀ z ∈ sheet s a, ∃ v : ℝ → R m, CAt (j+1 : ℕ) v (z 0) ∧
      (p y).field s a b =ᶠ[𝓝 z] LineField.field v) := by
    refine Ev.forall_iff.mpr fun z => Ev.imp_iff.mpr fun hz => ?_
    have ht := hz.mono fun m => m.2
    evt [h.window ht hy, (u.coeff _ ht).reg y hy, (u.force _ ht).reg y hy] with w c f
    obtain ⟨_, ht, g⟩ := w
    have c' := g.reg_pos b ht c.self_of_nhds f.self_of_nhds hk
    exact ⟨_, CAt.clm c' (pen hi), g.field b hi (by omega) ht⟩
  exact e.mono fun e => out_print (by exact_mod_cast hm) e

/-- Printing criterion for the output field.

For a spacetime point in the interior, the germ can equally be read
from the curve with projection frozen at the given time. This yields
the desired dependence on parameters (`clock_pos`). -/
theorem script (hj : 2 ≤ j) (hl : 20 ≤ l)
    (hn : 1 ≤ n) (hd : n+2 ≤ d) (hk : l+2*j+n+7 ≤ k) :
    Script K s l j n a (fun y => (p y).field s a b) x := by
  let m := 3+(j+1)+l
  have hi : Top m := by unfold Top m; push_cast; linarith
  refine ⟨h.valid, hl, hj, by exact_mod_cast hn,
    fun _ hy => h.printable u hi le_rfl (by omega) hy, ?_⟩
  intro ⟨w, hw⟩ z hz v hv
  have ht := hz.mono fun q => (interior_subset q).2
  have r : 1 ≤ n+1 := by omega
  have pos := h.clock_pos u ht r hd (m := m) (by omega) (by omega)
  have q := pos.clm (const_m (pen hi)) r
  rw [← Nat.cast_succ]
  refine out_layer q r ?_ w (by exact_mod_cast show 3+(j+1)+w.length ≤ m by omega) v hv
  intro y hy
  evt [h.window ht hy, hz] with v hz
  obtain ⟨_, ht, g⟩ := v
  exact g.focus b hi (by omega) ht hz

end Press.Family

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug
