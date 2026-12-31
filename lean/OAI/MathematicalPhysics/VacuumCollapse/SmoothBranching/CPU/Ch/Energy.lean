module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Hinge.Light
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumCoreAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumLease
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.LinearPhysicalAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DecArith

/-!
# Long energy and the Green operator

Here we construct a choice of exact Green operator in the chamber and
obtain energy bounds in calendar time (Ch4.2, Ch5.2).

* First, `finish` records an elementary property of the purely algebraic
  choice of solution operator of `Tree`: by disk uniqueness it agrees with a
  periodic-extension solution.
* Translate to the hall; in particular the solution is exact there,
  with no approximation of coefficients.
* Then we bound the output by the input using the commuted energies.
  For this we do *not* need to periodize. This gives coarse frequency
  estimates only; sharper ones will come from other methods.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Energy

set_option autoImplicit false

noncomputable section
section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix DecArith FilterAll RealArith Ultra.Grow

open WJ Param EAlg Ultra _root_.Filter _root_.Set Ch.Tree Hinge
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed Tree.Fast

sb_fix_matrix

local notation "X" => V 4
local notation "W" => List (Fin 4)

/-- Zero start jet. -/
lemma blank {u : CFld} {z : X} (hu : ContDiffAt ℝ ∞ u z)
    (h : ∀ᶠ x in 𝓝 z, x 0 ≤ z 0 → u x = 0) (v : W) : j1 (pds v u) z = 0 := by
  suffices ha : ∀ l, pds l u z = 0 from Prod.ext (ha v) (funext fun i => ha (i::_))
  intro l
  have ht : Tendsto (fun t => tx t (sp z)) (𝓝[<] (z 0)) (𝓝 z) := by
    simpa using ((continuous_id'.tx (continuous_const (y := sp z))).tendsto (z 0)).mono_left
      (nhdsWithin_le_nhds (s := Iio (z 0)))
  have hc : ContDiffAt ℝ 0 (pds l u) z :=
    hu.pds l (by simp)
  refine tendsto_nhds_unique (hc.continuousAt.tendsto.comp ht) (tendsto_const_nhds.congr' ?_)
  filter_upwards [ht.eventually h.eventually_nhds, self_mem_nhdsWithin] with t h lt
  have he : u =ᶠ[𝓝 (tx t (sp z))] 0 := by
    filter_upwards [h, (continuous_apply 0).continuousAt.eventually
      (gt_mem_nhds (show tx t (sp z) 0 < z 0 from lt))] with y h hy
    exact h hy.le
  simp only [Function.comp_apply, he.pds_eq, pds_zero]

/-! ## Periodization -/

section
open Micro

variable {c : Coeff} {l A B : ℝ} {f : CFld}

def bump (A B : ℝ) (z : X) : X := tx (z 0) (PDE.clipRad A B (sp z))

lemma per (A B : ℝ) {E : Type} (g : X → E) (T : Set ℝ) :
    (Ground.curry (g ∘ bump A B)).Per T := by
  intro t _ x k
  have e : PDE.clipRad A B (x + grid k) = _ := PDE.isPeriodic_clipRad A B x k
  simp only [Ground.curry, Function.comp_apply, bump, sp_tx, tx_zero, e]

lemma smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : X → E}
    (hA : 0 ≤ A) (hAB : A < B) (hB : B < 1/2)
    {T : Set ℝ} (hg : ∀ z, z 0 ∈ T → rad (sp z) ≤ B → ContDiffAt ℝ ∞ g z) (k : ℕ) :
    (Ground.curry (g ∘ bump A B)).Class k T := by
  intro t ht x
  have cd : ContDiff ℝ ∞ (bump A B) :=
    (contDiff_apply ℝ ℝ 0).tx ((PDE.contDiff_clipRad hA hAB hB).comp contDiff_sp)
  rw [Ground.uncurry_curry]
  exact ((hg _ ht (by rw [bump, sp_tx]; exact (PDE.clipRad_lt hA hAB _).le)).comp _
    cd.contDiffAt).of_le (WithTop.coe_le_coe.mpr le_top)

/-- Reaching any strict interior point. We already know vanishing at
and before `l` from `Response.zero`, so need only the local equation. -/
lemma finish [TorAPI] [Gate.StressAPI] {α β : ℝ} {z : X}
    (hA : 0 ≤ A) (hAB : A < B) (hB : B < 1/2)
    (hl : l ∈ Ioo α β) (hz : z 0 ∈ Ioo α β) (hx : rad (sp z) < A)
    (data : ∀ y : X, y 0 ∈ Icc α β → rad (sp y) ≤ B →
      ContDiffAt ℝ ∞ c y ∧ GoodA (c y).a ∧ ContDiffAt ℝ ∞ f y ∧ (y 0 ≤ l → f y = 0))
    {R : KitRig} (disk : FairDisk R c l β 0.112 A)
    {g : CFld →ₗ[ℂ] CFld} (hg : Response c l g) :
    ContDiffAt ℝ ∞ (g f) z ∧ slate c (g f) z = f z := by
  obtain ⟨a, hα, ha⟩ := exists_between (lt_min hl.1 hz.1)
  obtain ⟨b, hb, hβ⟩ := exists_between (max_lt hl.2 hz.2)
  obtain ⟨hal, haz⟩ := lt_min_iff.mp ha
  obtain ⟨hlb, hzb⟩ := max_lt_iff.mp hb

  -- Solve on the torus.
  let C := Ground.curry (c ∘ bump A B)
  let D : Ground (LC SymIx ℂ) := fun t x => (C t x).toComplex
  let F := Ground.curry (f ∘ bump A B)
  have nice (k : ℕ) : NiceLC k (Icc α β) D :=
    NiceLC.complex (l := C)
      ⟨smooth hA hAB hB (fun y ht hy => (data y ht hy).1) k, per A B _ _,
        fun t ht x => (data (bump A B (tx t x)) ht
          (by rw [bump, sp_tx]; exact (PDE.clipRad_lt hA hAB _).le)).2.1⟩
  obtain ⟨u, hu, hinit, -, hcd⟩ := TorAPI.solve_top nice (hal.trans hlb) hα hβ
    (left_mem_Icc.mpr (hal.trans hlb).le)
    (x := 0) (fun k => Ground.Phase.gauge_valid.zero_mem)
    (f := F) (smooth hA hAB hB (fun y ht hy => (data y ht hy).2.2.1)) (per A B _ _)

  -- Torus uniqueness: zero up to l.
  have sub : Icc a l ⊆ Icc α β := Icc_subset_Icc hα.le hl.2.le
  have zero : EqOn F 0 (Icc a l) := by
    refine fun t ht => funext fun x => (data (bump A B (tx t x)) (sub ht) ?_).2.2.2 ht.2
    rw [bump, sp_tx]; exact (PDE.clipRad_lt hA hAB _).le
  have past : EqOn u 0 (Icc a l) :=
    TorAPI.unique ((nice 51000).mono sub) hal le_rfl (left_mem_Icc.mpr hal.le)
      ((hu.mono (Icc_subset_Icc le_rfl hlb.le)).congr_rhs zero) .zero
      (by rw [Ground.pair_zero, hinit])
  have early (y : X) (ht : y 0 ∈ Icc a l) : u.uncurry y = 0 :=
    congrFun (past ht) (sp y)

  -- Reading on the disk of agreement between extensions.
  have pde (y : X) (ht : y 0 ∈ Icc a b) (hy : rad (sp y) ≤ A) :
      slate c u.uncurry y = f y := by
    have e : bump A B y = y := by rw [bump, PDE.clipRad_eq hA hAB hB hy, tx_sp]
    have h := hu.eqn (y 0) ht (sp y)
    change (c (bump A B (tx (y 0) (sp y)))).toComplex.resid (u.j2.uncurry y) =
      f (bump A B (tx (y 0) (sp y))) at h
    rw [Ground.uncurry_j2, tx_sp, e] at h
    exact h

  have sol : Sol c l b A f u.uncurry := by
    intro t ht x hx
    refine ⟨(hcd.of_le (by decide)).contDiffAt, pde _ ⟨hal.le.trans ht.1, ht.2⟩
      (by rwa [sp_tx]), ?_⟩
    rintro rfl
    change j1 (pds [] u.uncurry) _ = 0
    apply blank hcd.contDiffAt
    filter_upwards [(continuous_apply 0).continuousAt.eventually
      (lt_mem_nhds (show a < tx t x 0 from hal))] with y hy
    exact fun h => early y ⟨hy.le, h⟩
  have disk' : FairDisk R c l b 0.112 A := by
    have sub : Icc l b ⊆ Icc l β := Icc_subset_Icc le_rfl hβ.le
    exact ⟨disk.pos, disk.small, disk.large, fun t ht => disk.fair t (sub ht),
      fun t ht => disk.out t (sub ht)⟩

  have eq : g f =ᶠ[𝓝 z] u.uncurry := by
    filter_upwards [(continuous_apply 0).continuousAt.eventually (Ioo_mem_nhds haz hzb),
      (continuous_rad.comp continuous_sp).continuousAt.eventually (gt_mem_nhds hx)]
      with y ht hy
    rcases le_total (y 0) l with h|h
    · rw [hg.zero _ _ h, early y ⟨ht.1.le, h⟩]
    exact hg.agree disk' sol ⟨h, ht.2.le⟩ hy.le
  exact ⟨hcd.contDiffAt.congr_of_eventuallyEq eq,
    (slate_congr c eq).trans (pde _ ⟨haz.le, hzb.le⟩ hx.le)⟩

end

/-! ## The calendar -/

variable {n : Hy Fld} {l r t : Hy ℝ} {z : Hy X} {p d : Hy ℝ}
  {f u : Hy CFld} {R : Hy KitRig}

lemma move [Scale] (hz : InHall l r z) {y : Hy X} (m : Mic p z y) :
    InHall l r y :=
  ⟨hz.1.mic m.sp, hz.2.move (by ugrow [m.time.tiny])⟩

lemma start [Scale] [Fact Scale.Ok] (hu : Src l r u) (hz : InHall l r z) (v : Hy W) :
    Ev (z 0 ≤ l → j1 (pds v u) z = 0) := by
  have h : Ev (∀ᶠ y in 𝓝 z, y 0 ≤ l → u y = 0) :=
    Mic.eventually (p := 0) fun _ m => (hu (move hz m)).mono (·.2)
  filter_upwards [h, hu hz] with i h hc
  exact fun ht => blank hc.1 (h.mono fun _ e hy => e (hy.trans ht)) _

structure Aperture (a : Hy ℝ) : Prop where
  std : Std YY a
  limits : Ev (0.12 ≤ a ∧ a < Rcpu)

lemma apertures (hz : Inner z) :
    ∃ a b δ : Hy ℝ, Aperture a ∧ Aperture b ∧ Std YY δ ∧
      Ev (0 < δ ∧ rad (sp z) + 2*δ ≤ a ∧ a < b) := by
  obtain ⟨c, s, h⟩ := hz
  let δ : Hy ℝ := min ((Rcpu - c)/4) 0.001
  have sδ : Std YY δ := s.map (fun r => min ((Rcpu-r)/4) 0.001)
  have e : Ev (0 < δ ∧ δ ≤ (Rcpu - c)/4 ∧ δ ≤ 0.001) :=
    h.mono fun h => ⟨lt_min (by linarith only [h.1]) (by norm_num), min_le_left .., min_le_right ..⟩
  refine ⟨Rcpu - 2*δ, Rcpu - δ, δ, ⟨sδ.map (fun r => Rcpu-2*r), ?_⟩,
    ⟨sδ.map (fun r => Rcpu-r), ?_⟩, sδ, ?_⟩
  · exact e.mono fun e => by constructor <;> darith [e.1, e.2.2, show Rcpu = 0.1326 from rfl]
  · exact e.mono fun e => by constructor <;> darith [e.1, e.2.2, show Rcpu = 0.1326 from rfl]
  · filter_upwards [h, e] with i h e
    exact ⟨e.1, by rarith [h.2, e.1, e.2.1], by rarith [e.1]⟩

lemma Aperture.hall {a s : Hy ℝ} (h : Aperture a) (hs : Halo l r s) (ht : Halo l r t)
    (hz : Ev (z 0 ∈ Icc s t ∧ rad (sp z) ≤ a)) : InHall l r z :=
  ⟨⟨a, h.std, filter_all _ => ⟨(¡h.limits).2, (¡hz).2⟩⟩,
    (Halo.of_mem (hz.mono (·.1))).trans hs ht⟩

lemma wings [Scale] [Fact Scale.Ok] (hl : Halo l r l) (ht : Halo l r t) :
    ∃ α β : Hy ℝ, Halo l r α ∧ Halo l r β ∧ Ev (l ∈ Ioo α β ∧ t ∈ Ioo α β) := by
  have lo {x : Hy ℝ} (hx : Halo l r x) : Halo l r (x - hh) := by
    apply hx.move
    simp
    ugrow [scaleOk.strict, level_le_sub]
  have hi {x : Hy ℝ} (hx : Halo l r x) : Halo l r (x + hh) := by
    apply hx.move
    simp
    ugrow [scaleOk.strict, level_le_sub]
  rcases ev_or.mp (.of_forall (le_total l t)) with h|h
  · refine ⟨_, _, lo hl, hi ht, ?_⟩
    filter_upwards [scaleOk.pos, h] with i p h using by grind
  · refine ⟨_, _, lo ht, hi hl, ?_⟩
    filter_upwards [scaleOk.pos, h] with i p h using by grind

section
variable [Clock] [Drum]

structure Script [Scale] (R : Hy KitRig) (n : Hy Fld) (l r : Hy ℝ) : Prop where
  frame : Showing n l r
  std : Std YY R
  lower : Ev (1 ≤ R.B)
  smooth {z : Hy X} : InHall l r z → Ev (ContDiffAt ℝ ∞ (lc n) z ∧ GoodA (lc n z).a)
  fair {z : Hy X} : InHall l r z → Ev (Fair R (lc n) z) ∧ Typed b0 0 (lc n) z
  exit {z : Hy X} : InHall l r z →
    Ev (0.112 ≤ rad (sp z) → ∀ v, (Gate.waveCone (lc n z).a).causal v → 0 ≤ sp z ⬝ᵥ sp v)

/-- Hamel choice of Green operator. -/
@[instance_reducible, expose] public def makeGreen : Green where
  w := fun n l => (exists_response (lc n) l).choose

namespace Script

section

attribute [local instance] makeGreen

lemma green : Ev (∀ n l, Response (lc n) l (w n l)) :=
  .of_forall (fun _ _ => (exists_response _ _).choose_spec)

variable [Scale] {a : Hy ℝ} (H : Script R n l r)
include H

lemma safe (ha : Aperture a) (ht : Halo l r t) : Ev (FairDisk R (lc n) l t 0.112 a) := by
  have e : Ev (∀ z : X, z 0 ∈ Icc l t → rad (sp z) ≤ a →
      Fair R (lc n) z ∧ (0.112 ≤ rad (sp z) →
      ∀ v, (Gate.waveCone (lc n z).a).causal v → 0 ≤ sp z ⬝ᵥ sp v)) := by
    refine ev_forall.mpr fun z => ev_imp.mpr fun ht' => ev_imp.mpr fun hz => ?_
    have h := ha.hall H.frame.halo_left ht (ht'.and hz)
    exact (H.fair h).1.and (H.exit h)
  filter_upwards [e, ha.limits] with i e ha
  refine ⟨by norm_num, by norm_num, ha.1, fun t ht x hx => (e _ ht (by rwa [sp_tx])).1,
    fun t ht x hx => ?_⟩
  have g := e (tx t x) ht
  rw [sp_tx] at g
  exact (g hx.2).2 hx.1

variable [Gate.StressAPI]

lemma solve [Micro.TorAPI] (hf : Src l r f) (hz : InHall l r z) :
    Ev (ContDiffAt ℝ ∞ (w n l f) z ∧ linWave n (w n l f) z = f z) := by
  obtain ⟨a, b, δ, ha, hb, _, p⟩ := apertures hz.1
  let := H.frame.ok.fact
  obtain ⟨α, β, hα, hβ, q⟩ := wings H.frame.halo_left hz.2
  have e : Ev (∀ y : X, y 0 ∈ Icc α β → rad (sp y) ≤ b →
      ContDiffAt ℝ ∞ (lc n) y ∧ GoodA (lc n y).a ∧ ContDiffAt ℝ ∞ f y ∧ (y 0 ≤ l → f y = 0)) := by
    refine ev_forall.mpr fun y => ev_imp.mpr fun ht => ev_imp.mpr fun hx => ?_
    have hy := hb.hall hα hβ (ht.and hx)
    exact filter_all _ => ⟨(¡(H.smooth hy)).1, (¡(H.smooth hy)).2, ¡(hf hy)⟩
  filter_upwards [p, q, ha.limits, hb.limits, e, H.safe ha hβ, green]
    with i p q ha hb e safe resp
  exact finish (by darith [ha.1]) p.2.2 (hb.2.trans (by unfold Rcpu; norm_num)) q.1 q.2
    (by rarith [p.1, p.2.1]) e safe (resp _ _)

lemma unique (ha : Aperture a) (ht : Halo l r t) (hu : Src l r u)
    (eqn : ∀ y : Hy X, Ev (y 0 ∈ Icc l t ∧ rad (sp y) ≤ a) → Ev (linWave n u y = f y))
    (hz : Ev (z 0 ∈ Icc l t ∧ rad (sp z) ≤ a)) :
    Ev (w n l f z = u z) := by
  let := H.frame.ok.fact
  have sol : Ev (Sol (lc n) l t a f u) := by
    refine ev_forall.mpr fun s => ev_imp.mpr fun hs =>
      ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    have e : Ev (tx s x 0 ∈ Icc l t ∧ rad (sp (tx s x)) ≤ a) := by
      simpa using hs.and hx
    have h := ha.hall H.frame.halo_left ht e
    filter_upwards [hu h, eqn _ e, start hu h []] with i hu g h
    exact ⟨hu.1.of_le (by decide), g, fun h' => h h'.le⟩
  exact filter_all _ => ((¡green) n l).agree ¡(H.safe ha ht) ¡sol (¡hz).1 (¡hz).2

lemma apply (hu : Src l r u) (hz : InHall l r z) :
    Ev (w n l (linWave n u) z = u z) := by
  obtain ⟨a, _, _, ha, _, _, p⟩ := apertures hz.1
  rcases ev_or.mp (.of_forall (le_total (z 0) l)) with h|h
  · exact filter_all _ =>
      (((¡green) n l).zero _ _ ¡h).trans ((¡(hu hz)).2 ¡h).symm
  refine H.unique ha hz.2 hu (fun _ _ => .of_forall rfl) ?_
  filter_upwards [h, p] with i h p
  exact ⟨⟨h, le_rfl⟩, by rarith [p.1, p.2.1]⟩

end

/-! ## Estimates -/

section
variable [Scale] [Gate.StressAPI] [Green] [Act1]
  (H : Script R n l r)
include H

/-- Fixed scaling exponent 2, allowing the exponential growth also
on the source. We only need `Disk.read` forward. Section assumptions
include the exact Green operator properties. -/
lemma read (src : Src l r f) (hz : InHall l r z)
    {v : Hy W} (sv : Std YY v.length)
    (hf : ∀ y : Hy X, InHall l r y → Ev (l ≤ y 0) →
      ∀ w : Hy W, Std YY w.length →
        ‖pds w f y‖ ≲[sub] hh ^ (d - w.length*2) * toll R v.length l (y 0)) :
    ‖pds v (w n l f) z‖ ≲[sub]
      hh ^ (d-1-(v.length+3:ℝ)*2) * toll R v.length l (z 0) := by
  let := H.frame.ok.fact
  let u : Hy CFld := w n l f
  have hu : Src l r u := src_w H.frame src
  let t : Hy ℝ := z 0
  refine Budget.Bound.trans (y := ‖j1 (pds v u) z‖)
    (.of_le (.of_forall (norm_nonneg _)) (.of_forall (le_max_left _ _))) ?_
  rcases ev_or.mp (.of_forall (le_total (z 0) l)) with h|h
  · have e : Ev (‖j1 (pds v u) z‖ = 0) := by
      filter_upwards [h, start hu hz v] with i h k
      rw [k h, norm_zero]
    ugrow [e]
  obtain ⟨a, b, δ, ha, hb, sd, hx⟩ := apertures hz.1

  have hall {y : Hy X} (hy : Ev (y 0 ∈ uIcc l t ∧ rad (sp y) ≤ b)) :
      InHall l r y := by
    apply hb.hall H.frame.halo_left hz.2
    filter_upwards [h, hy] with i h hy
    simpa only [t, uIcc_of_le h] using hy
  have apos : Ev (0 < a ∧ a < b ∧ 0.112 ≤ a) := by
    filter_upwards [ha.limits, hx] with i ha hx
    exact ⟨by darith [ha.1], hx.2.2, by darith [ha.1]⟩
  have dsk : Disk R (lc n) u l t a b := by
    refine ⟨H.std, H.lower, hb.std, apos.mono (fun e => ⟨e.1, e.2.1⟩), fun hy => H.fair (hall hy),
      fun _ hy => (hu (hall hy)).mono (fun e => e.1.of_le (WithTop.coe_le_coe.mpr le_top)), ?_⟩
    intro s x hx
    have he := H.exit (z := tx s x) (hall (hx.mono fun e => ⟨e.1, by rw [sp_tx]; exact e.2.2⟩))
    filter_upwards [h, hx, he, apos] with i h hx he ha
    rw [sp_tx] at he
    exact .inl ⟨h, he (ha.2.2.trans hx.2.1)⟩
  suffices ‖j1 (pds v u) (tx t (sp z))‖ ≲[sub]
      hh ^ (d-1-(v.length+3:ℝ)*2) * toll R v.length l t by
    simpa only [t, tx_sp] using this
  refine dsk.read sv (.of_forall (by norm_num [floorRate, Param.b]))
    (fun i _ => Finset.mem_univ i) ?_ ?_ sd (hx.mono (·.1)) (hx.mono (·.2.1))
    (.of_forall (mem_words.mpr ⟨le_rfl, fun _ _ => Finset.mem_univ _⟩))
  · intro y hy w _
    have hg := hall (y := tx l y) (hy.mono fun h => ⟨left_mem_uIcc, by rwa [sp_tx]⟩)
    have e : Ev (‖j1 (pds w u) (tx l y)‖ = 0) :=
      (start hu hg w).mono fun g => norm_eq_zero.mpr (g le_rfl)
    ugrow [e]
  · intro y hy w hw
    have eq : Ev (slate (lc n) u =ᶠ[𝓝 y] f) :=
      Mic.eventuallyEq (p := 0) fun _ m => linWave_w H.frame src (move (hall hy) m)
    have sw := (sv.map (·+3)).of_le (hw.mono fun e => (mem_words.mp e).1)
    refine Budget.Bound.trans (.of_ev_eq (eq.mono fun e => congrArg _ e.pds_eq))
      (hf y (hall hy) ?_ w sw)
    filter_upwards [h, hy] with i h hy
    have g := hy.1
    change l ≤ t at h
    rw [uIcc_of_le h] at g
    exact g.1

/-- Coarse estimate. If the source has derivatives through all orders
("orders" here means as measured on the calendar), so does the output;
importantly, we can absorb the energy growth into a fixed increase in
frequency exponent as we have a linear-in-order bound. -/
lemma coarse :
    ∃ P : Hy ℝ, Std YY P ∧ Ev (2 ≤ P) ∧
      ∀ ⦃d : Hy ℝ⦄ ⦃f : Hy CFld⦄, Std YY d → Src l r f → Cost l r 2 d f →
        ∃ d' : Hy ℝ, Std YY d' ∧ Cost l r P d' (w n l f) := by
  let := H.frame.ok.fact
  obtain ⟨C, sC, pC, hC⟩ := Budget.bound_level_iff.mp H.frame.right
  let D : Hy ℝ := R.rate * (C+1)
  have sD : Std YY D := H.std.map₂ sC (fun R c => R.rate * (c+1))
  have pos : Ev (2 ≤ 2 + D) := pC.mono fun h => le_add_of_nonneg_right
    (mul_nonneg (zero_le_one.trans R.one_le_rate) (by positivity))
  refine ⟨_, sD.map (2+·), pos, fun d f sd hf cf =>
    ⟨d-7-4*D, sd.map₂ sD (fun d D => d-7-4*D), ?_⟩⟩
  intro z hz k sk
  refine Jet.of_pds sk ((src_w H.frame hf hz).mono fun g =>
    g.1.of_le (WithTop.coe_le_coe.mpr le_top)) ?_
  intro v hv
  refine (H.read (d := d) hf hz (sk.of_le hv) ?_).trans ?_

  · intro y hy _ w sw
    have q := (cf hy).pds sw
    refine q.val.trans (.of_le ((scaleOk.rpow_pos _).mono le_of_lt)
      ((scaleOk.rpow_pos _).mono fun h => le_mul_of_one_le_right h.le (one_le_toll ..)))

  · have gap : Ev (|z 0-l| ≤ (C+1) * L) := by
      filter_upwards [pC, hC, scaleOk.hugeL.one_lt, Budget.infinitesimal_level_iff.mp hz.2.1
        1 (.const _) (.of_forall one_pos), Budget.infinitesimal_level_iff.mp hz.2.2
        1 (.const _) (.of_forall one_pos)] with i p h L left right
      rw [abs_of_pos (zero_lt_one.trans L)] at h
      have pl : 0 ≤ C * CPU.L := mul_nonneg p.le (zero_le_one.trans L.le)
      rw [add_mul, one_mul]
      refine abs_le.mpr ⟨?_, ?_⟩
      · rarith [L, pl, (lt_of_le_of_lt (le_max_left ..) (abs_lt.mp left).2)]
      · rarith [L, (abs_le.mp h).2, (lt_of_le_of_lt (le_max_left ..) (abs_lt.mp right).2)]
    have toll_bound : Ev (toll R v.length l (z 0) ≤ hh ^ (-(v.length+4:ℝ) * D)) := by
      filter_upwards [gap, scaleOk.pos] with i q h
      rw [Real.rpow_def_of_pos h, toll, Real.exp_le_exp]
      refine (mul_le_mul_of_nonneg_left q
        (mul_nonneg (zero_le_one.trans R.one_le_rate) (by positivity))).trans_eq ?_
      unfold D L
      rw [Real.log_inv]
      ring
    refine .of_le ?_ ?_
    · exact scaleOk.pos.mono fun h => mul_nonneg (Real.rpow_nonneg h.le _) (Real.exp_pos _).le
    · filter_upwards [toll_bound, scaleOk.pos] with i h hp
      refine (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hp.le _)).trans_eq ?_
      rw [← Real.rpow_add hp]; congr 1; ring

/-- Weighted estimate. Only the empty target word is needed; we can
absorb the growth into a fixed time-exponential and pay a fixed power
of the scale. -/
lemma weighted [Volume] (ge : Ev (gain = R.rate * 4)) (src : Src l r f)
    (cf : Cost l r 2 d f) (sd : Std YY d) {a : Hy ℝ} (sa : Std YY a)
    (wf : Weighted l r a f) :
    Weighted l r (a-10) (w n l f) := by
  let := H.frame.ok.fact
  have sg : Std YY (Real.exp (R.rate * 4)) := H.std.map (fun R => Real.exp (R.rate*4))
  have pg : Ev (0 ≤ gain) := ge.mono fun e =>
    e.symm ▸ mul_nonneg (zero_le_one.trans R.one_le_rate) (by norm_num)
  let fee : Hy (ℝ → ℝ) := fun t => Real.exp (-gain * (t-l))
  have cancel (t : Hy ℝ) (ht : Ev (l ≤ t)) : Ev (fee t * toll R 0 l t = 1) := by
    filter_upwards [ht, ge] with i ht ge
    simp [fee, toll, ← Real.exp_add, ge, abs_of_nonneg (sub_nonneg.mpr ht)]

  -- Recover derivative costs by sharpening locally with fee frozen.
  have force (y : Hy X) (hy : InHall l r y) (ht : Ev (l ≤ y 0)) (w : Hy W)
      (sw : Std YY w.length) :
      ‖pds w f y‖ ≲[sub] hh ^ (a - w.length*2) * toll R 0 l (y 0) := by
    have fc : fee (y 0) ≲[sub] 1 := by
      refine .of_le (.of_forall (Real.exp_pos _).le) ?_
      exact filter_all _ => Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ¡pg) (sub_nonneg.mpr ¡ht))
    have sh : Typed 2 a (fee (y 0) • f) y := by
      refine typed_sharpen sd sa (.of_forall (by norm_num))
        (fun _ m => (cf (move hy m)).const_smul fc) ?_
      intro x m
      refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_)
        ((sg.level_bound.mono level_le_sub).mul_left (wf (move hy m)))
      filter_upwards [pg, ge, Budget.infinitesimal_level_iff.mp m.time.tiny 1
        (.const _) (.of_forall one_pos)] with i pg ge tiny
      rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        ← mul_assoc, ← Real.exp_add, ← ge]
      have delta : x 0 - y 0 < 1 := by
        simpa using (lt_of_le_of_lt (le_abs_self (x 0 - y 0))
          (by simpa using tiny : |x 0 - y 0| < 1))
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by rarith [pg*delta]))
        (norm_nonneg _)
    refine Budget.Bound.trans (.of_ev_eq ?_) ((sh.pds sw).val.mul .rfl)
    filter_upwards [cancel _ ht] with i e
    rw [pds_const_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [mul_right_comm, e, one_mul]
  intro z hz
  rcases ev_or.mp (.of_forall (le_total (z 0) l)) with h|h
  · have e : Ev (‖w n l f z‖ = 0) :=
      filter_all _ => norm_eq_zero.mpr ((¡(src_w H.frame src hz)).2 ¡h)
    ugrow [e]
  have q := H.read src hz (v := []) (.const 0) force
  refine (Budget.Bound.rfl.mul q).trans ((Budget.Bound.of_ev_eq ?_).trans
    (scaleOk.rpow_le (a := a-7) (.of_forall (by intro; rarith))))
  filter_upwards [cancel _ h] with i e
  change fee (z 0) * (hh ^ _ * toll R 0 l (z 0)) = _
  rw [mul_left_comm, e, mul_one]
  congr 1; simp; ring

end
end Script
end

/-! ## Using the drum -/

lemma leave_disk {x : X} {a : Mat 4 4} (hx : 0 < rad (sp x))
    (temporal : (Gate.waveCone a).temporal (grad (fun y => rad (sp y)) x))
    (v : X) (hv : (Gate.waveCone a).causal v) : 0 ≤ sp x ⬝ᵥ sp v := by
  by_cases h : v = 0
  · rw [h, sp_zero, dotProduct_zero]
  have pos := temporal v hv h
  rw [grad_dot] at pos
  have hsp : sp x ≠ 0 := rad_eq_zero.not.mp hx.ne'
  change 0 < fderiv ℝ (rad ∘ spCLM 3) x v at pos
  rw [fderiv_comp _ (differentiableAt_rad (x := spCLM 3 x) hsp) (spCLM 3).differentiableAt,
    (spCLM 3).fderiv, ContinuousLinearMap.comp_apply, spCLM_apply, spCLM_apply,
    fderiv_rad hsp, dir, smul_dotProduct, smul_eq_mul] at pos
  exact (pos_of_mul_pos_right pos (inv_pos.mpr hx).le).le

lemma slower [Scale] (ok : Scale.Ok) (hp : Ev (1 ≤ p ∧ p ≤ 1.1))
    (cf : Cost l r p d f) : Cost l r 2 d f :=
  letI := ok.fact
  fun _ h => (cf h).mono_p (hp.mono fun h => h.2.trans (by norm_num))

variable [Attic] [VaultOK] [Gate.StressAPI]

lemma pickRig :
    ∃ R : Hy KitRig, Std YY R ∧ Ev (R.G = vault.symbols ∧ 1 ≤ R.B ∧ vault.bound ≤ R.B) :=
  kitRig (VaultOK.std.map Vault.symbols)
    (VaultOK.secure.mono fun h => ⟨h.symbols, h.good⟩) (VaultOK.std.map Vault.bound)

public def rig : Hy KitRig := pickRig.choose

@[instance_reducible, expose] public def makeVolume : Volume :=
  ⟨rig.rate * 4⟩

lemma sr : Std YY rig := pickRig.choose_spec.1

variable [Clock] [Drum] [ClockOK] [DrumOK] [CbLow] [ActualLease]

lemma play [Scale] (showing : Showing n l r) : Script rig n l r := by
  let := showing.ok.fact
  have stored {z : Hy X} (hz : InHall l r z) :=
    ActualLease.stored showing.valid (showing.alive hz.2)
      (hz.1.lt.mono fun h => h.le.trans (by unfold Rcpu; norm_num)) (.inl (showing.inCh hz))
  have good {z : Hy X} (hz : InHall l r z) : Ev (GoodA (lc n z).a) :=
    filter_all _ => (¡VaultOK.secure).good _ (¡(stored hz)).symbol
  have ch := showing.valid.ch_lc
  have cd := ch.cd
  have spec : Ev (rig.G = vault.symbols ∧ 1 ≤ rig.B ∧ vault.bound ≤ rig.B) :=
    pickRig.choose_spec.2
  refine ⟨showing, sr, spec.mono (·.2.1),
    fun hz => (cd.mono (·.contDiffAt)).and (good hz), ?_, ?_⟩
  · intro z hz
    refine ⟨?_, ch.typed (showing.inCh hz)⟩
    have eq : Ev (∀ᶠ y in 𝓝 z, (lc n y).a 0 0 = -1) :=
      Mic.eventually (p := 0) fun _ m => (good (move hz m)).mono (·.2)
    filter_upwards [spec, stored hz, cd, eq] with i s e hc he
    exact fair_of_jet (by rw [s.1]; exact e.symbol)
      ((hc.of_le (by decide)).contDiffAt) he
      ((jnorm_mono (by decide : 1 ≤ 11)).trans (e.bound.trans s.2.2))
  · intro z hz
    filter_upwards [stored hz, VaultOK.secure] with i h s
    exact fun e => leave_disk (lt_of_lt_of_le (by norm_num) e) (s.outflow _ _ (h.rim e)).2

section
attribute [local instance] makeGreen

public theorem makeAct1 [Micro.TorAPI] : Act1 where
  star_w := Script.green.mono fun g n l => (g n l).conj
  src_w h hf _ hz := filter_all _ =>
    ⟨(¡((play h).solve hf hz)).1, ((¡Script.green) _ _).zero _ _⟩
  linWave_w h hf hz := ((play h).solve hf hz).mono (·.2)
  w_linWave h := (play h).apply
  eq_w h hu _ sb hb eqn _ hz :=
    ((play h).unique ⟨sb, hb⟩ h.halo_right hu eqn hz).mono (·.symm)

end

attribute [local instance] makeVolume

public theorem makeAct2 [Green] [Act1] : Act2 where
  gain_std := sr.map (fun R => R.rate * 4)
  gain_ge := .of_forall (one_le_mul_of_one_le_of_one_le rig.one_le_rate (by norm_num))
  weighted_w h src cost _ hp sd sa wf :=
    (play h).weighted (.of_forall rfl) src (slower h.ok hp cost) sd sa wf
  coarse_w h := by
    obtain ⟨P, sP, pP, g⟩ := (play h).coarse
    exact ⟨P, sP, pP, fun _ _ _ src cost _ hp sd => g sd src (slower h.ok hp cost)⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.CPU.Ch.Energy.makeGreen SmoothBranching.CPU.Ch.Energy.makeVolume
  SmoothBranching.CPU.Ch.Energy.makeAct1 SmoothBranching.CPU.Ch.Energy.makeAct2

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Energy
