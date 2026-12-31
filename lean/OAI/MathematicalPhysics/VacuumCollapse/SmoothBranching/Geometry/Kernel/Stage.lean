module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel.Chart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel.Remainder

/-!
# Stage for kernel estimates

Input at a point plus a collection of samples at which to perform
the calculation simultaneously. A palette (`Color`) will track
moment estimates through it. The non-statistical case is included
by taking all samples to coincide.

Here we estimate the slow quantities on the stage and check
qualitative regularity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open Bichar Ultra Filter
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise
sb_fix_matrix
open scoped ChartNotation

open Hue

/-- Radius for slow estimates. -/
def reach (ε : Hy ℝ) : Hy ℝ := ε ^ (0.1 : ℝ)

/-- Test hypotheses. Short-range continued sampling by translations;
long-range stability of averages over a straight segment of length η.
In `long` the compatibility condition (equal samples still giving
equal positions) is just to include single-point applications. -/
structure Tested (P : Palette) (q₀ : Hy Q) (test : Hy (Ω → Q))
    (ε η : Hy ℝ) (c : Hue) (a : Hy ℝ) (f : Hy Met) : Prop where
  short (w : Hy X) : ‖w‖ ≲[P.B] η →
    Color P c a (fun j => f ((test j).1 + w))
  long (i j : Hy Ω) (y z v : Hy X) : ‖y-q₀.1‖ ≲[P.B] reach ε → ‖z-q₀.1‖ ≲[P.B] reach ε →
    Ev (test i = test j → y = z) → Ev (‖v‖ = 1) →
    ‖average f y v η - average f z v η‖ ≺[P.B] a

structure Stage where
  P : Palette
  s : Hy Scene
  q₀ : Hy Q
  k : ℕ
  ε : Hy ℝ
  A : Hy ℝ
  τ : Hy ℝ
  input : Input P.B k ε A τ s.refg s.newg s.width s.wave q₀.1
  momentum : ‖q₀.2‖ ≐[P.B] 1
  test : Hy (Ω → Q)
  spread (i : Hy Ω) : ‖test i - q₀‖ ≲[P.B] reach ε
  η : Hy ℝ
  η_pos : Ev (0 < η)
  seed : ε ≲[P.B] η
  cap : η ≲[P.B] ε ^ (0.99 : ℝ)
  test_h : Tested P q₀ test ε η linear (A*ε) s.h
  test_T : Tested P q₀ test ε η weak (A*τ^2/ε) s.T

open ContinuousLinearMap
open Function (uncurry)

lemma sub_norms {B : Budget} {E : Type} [NormedAddCommGroup E] (x y : Hy E) :
    ‖x‖ - ‖y‖ ≲[B] ‖x-y‖ := by
  have h : Ev (|‖x‖ - ‖y‖| ≤ ‖x-y‖) := .of_forall (abs_norm_sub_norm_le x y)
  ugrow [h]

namespace Slow

variable {B : Budget} {R : Rad B} {n : ℕ} {a : Hy ℝ}
  {E F G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {x : Hy E}

lemma fixed (c : F) : Slow R n 1 (fun _ => c) x := const (.const _)

lemma pi {ι : Type} [Fintype ι] {f : Hy (E → ι → F)}
    (h : ∀ i, Slow R n a (fun z => f z i) x) :
    Slow R n a f x :=
  ⟨fun hx => .pi fun i => (h i).jet hx⟩

lemma left {f : Hy (E → F)} {g : Hy (E → G)} (L : F →L[ℝ] G →L[ℝ] H)
    (hf : Slow R n 1 f x) (hg : Slow R n a g x) :
    Slow R n a (fun z => L (f z) (g z)) x :=
  (hf.bilin L hg).mono (by ugrow [])

lemma compCLM {f : Hy (E → G →L[ℝ] H)} {g : Hy (E → F →L[ℝ] G)}
    (hf : Slow R n 1 f x) (hg : Slow R n a g x) :
    Slow R n a (fun z => (f z).comp (g z)) x :=
  hf.left (compL ℝ F G H) hg

lemma scale {f : Hy (E → ℝ)} {g : Hy (E → G)}
    (hf : Slow R n 1 f x) (hg : Slow R n a g x) :
    Slow R n a (fun z => f z • g z) x :=
  (hf.smul hg).mono (by ugrow [])

lemma minv {f : Hy (E → M)} (hf : Slow R n 1 f x) (hn : 1 ≤ n) (hd : 1 ≲[B] (f x).det) :
    Slow R n 1 (fun z => (f z)⁻¹) x :=
  hf.post ((Tame.id hf.val).minv hd) hn

lemma deriv' {f : Hy (E → F)} {c : Hy F} (hf : Slow R (n+1) a (fun z => f z - c) x) :
    Slow R n a (fderiv ℝ f) x :=
  hf.deriv.congr fun _ _ => .of_forall ((fderiv_sub_const c).symm)

lemma cd' {f : Hy (E → F)} {c : Hy F} (hf : Slow R n a (fun z => f z - c) x) :
    Ev (ContDiffAt ℝ n f x) := by
  filter_upwards [hf.cd] with i h
  simpa only [sub_add_cancel] using h.add (contDiffAt_const (c := c))

variable {z : Hy (E × X)} {f : Hy (E → X → F)}

lemma joint {m : ℕ} (h : Slow R n a (uncurry f) z) {q : Hy E} {y : Hy X}
    (hzy : R.Close (q,y) z) (hm : m ≤ n) :
    Ev (Flat.Joint m f q y) :=
  ((h.cut hm).jet hzy).cd.mono fun h => ⟨h⟩

lemma pd (h : Slow R (n+1) a (uncurry f) z) (i : I) :
    Slow R n a (uncurry fun q => pd i (f q)) z :=
  (h.deriv.apply (.fixed (0, Flat.axis i))).congr fun _ he =>
    (h.joint he (m := 1) (by omega)).mono fun h => h.deriv_eq _

end Slow

namespace Stage

variable (S : Stage)

local notation "P" => S.P
local notation "B" => S.P.B
local notation "q₀" => S.q₀
local notation "k" => S.k
local notation "ε" => S.ε
local notation "A" => S.A
local notation "τ" => S.τ
local notation "η" => S.η

structure Enhanced : Prop where
  amp : Ev (A = 1)
  time : Ev (τ = Real.sqrt ε)
  grazing : Grazing B ε S.s.refg S.s.newg q₀.1 q₀.2

lemma pos : Ev (0 < ε) := S.input.ε_pos

lemma ne : Ev (ε ≠ 0) := S.pos.mono fun h => h.ne'

lemma small : ε ≺[B] 1 := S.input.small

lemma wave : Wavelength B ε := ⟨S.pos,S.small,S.input.log⟩

def R : Rad B where
  r := reach ε
  pos := by unfold reach; ugrow [S.pos]
  small := by unfold reach; ugrow [S.pos,S.small]

lemma sample (i : Hy Ω) : S.R.Close (S.test i) q₀ := ⟨S.spread i⟩

lemma η_reach : η ≲[B] S.R.r :=
  S.cap.trans (show _ ≲[B] ε ^ (0.1 : ℝ) by ugrow [S.pos,S.small])

lemma reaches : ε ≲[B] S.R.r := S.seed.trans S.η_reach

lemma blur : ε ^ (0.99 : ℝ) * S.R.r ≺[B] ε := by
  change _ * (ε ^ (0.1 : ℝ)) ≺[B] _
  ugrow [S.pos,S.small]

lemma A_pos : Ev (0 < A) := S.input.A_pos

lemma τ_pos : Ev (0 < τ) := S.input.τ_pos

lemma amp : A * ε ^ (0.2 : ℝ) ≺[B] 1 := S.input.amp

lemma lo : ε ^ (0.8 : ℝ) ≲[B] τ := S.input.lo

lemma hi : τ ≲[B] Real.sqrt ε := S.input.hi

lemma root_small : Real.sqrt ε ≺[B] 1 := by ugrow [S.pos,S.small]

lemma vert_small : A * Real.sqrt ε ≺[B] 1 := by ugrow [S.pos,S.small,S.amp]

lemma h_small : A*ε ≺[B] 1 := by ugrow [S.pos,S.small,S.amp]

lemma h_pos : Ev (0 < A*ε) := by ugrow [S.pos,S.A_pos]

lemma T_pos : Ev (0 < A*τ^2/ε) := by ugrow [S.pos,S.A_pos,S.τ_pos]

lemma T_weight : A*τ^2/ε ≲[B] A := by ugrow [S.pos,S.hi]

lemma τ_small : τ ≺[B] 1 := by ugrow [S.hi,S.root_small]

lemma time_gap : ε ≺[B] τ := by ugrow [S.pos,S.small,S.lo]

lemma amp_gap : A*ε ≺[B] τ := by ugrow [S.pos,S.lo,S.amp]

lemma value_small : A*τ ≺[B] 1 := by ugrow [S.vert_small,S.hi]

variable {x : Hy X} {q : Hy Q} {i : Fin 3}

lemma within (hx : S.R.Close x q₀.1) : Within ε q₀.1 x := by
  have h : ‖x-q₀.1‖ ≲[B] ε ^ (0.1 : ℝ) := hx.bound
  unfold Within
  ugrow [h,S.small,S.pos]

lemma data (hx : S.R.Close x q₀.1) :
    Data B (k+32) ε A τ S.s.refg S.s.newg S.s.width S.s.wave x :=
  S.input.data _ (S.within hx)

lemma moment (hq : S.R.Close q q₀) : ‖q.2‖ ≐[B] 1 :=
  hq.snd.touch.order S.momentum

lemma nonzero (hq : S.R.Close q q₀) : Ev (q.2 ≠ 0) :=
  norm_span (S.moment hq)

/-- An active chart. -/
def Active (i : Fin 3) : Prop := 1 ≲[B] q₀.2 i

lemma part_gap (hq : S.R.Close q q₀) (i : Fin 3) : q.2 i - q₀.2 i ≺[B] 1 := by
  change (q.2 - q₀.2) i ≺[B] 1
  vgrow [hq.snd.touch.small]

lemma on (hi : S.Active i) (hq : S.R.Close q q₀) : Ev (q.2 i ≠ 0) := by
  unfold Active at hi
  ugrow [hi,S.part_gap hq i]

lemma dormant (hi : ¬ S.Active i) (hq : S.R.Close q q₀) : Ev (cut i q.2 = 0) := by
  unfold Active at hi
  exact (cut_dead (S.moment hq) (by ugrow [hi,S.part_gap hq i])).mono fun h => h.self_of_nhds

/-! ## Metric data -/

lemma h_jet (hx : S.R.Close x q₀.1) : BoostJet B (k+32) ε (A*ε) S.s.h x :=
  (S.data hx).incr

lemma T_jet (hx : S.R.Close x q₀.1) : BoostJet B (k+32) ε (A*τ^2/ε) S.s.T x :=
  (S.data hx).src

lemma sound (hx : S.R.Close x q₀.1) : Sound B (S.s.refg x) where
  sliced := (S.data hx).sliced₀
  bound := (S.data hx).reg.val
  det := (S.data hx).det
  time := (S.data hx).inv

lemma slicing (hx : S.R.Close x q₀.1) :
    Ev (∀ᶠ y in 𝓝 x, Sliced (S.s.refg y)) :=
  hx.nhds _ fun _ hy => (S.data hy).sliced₀

lemma slicing₁ (hx : S.R.Close x q₀.1) :
    Ev (∀ᶠ y in 𝓝 x, Sliced (S.s.newg y)) :=
  hx.nhds _ fun _ hy => (S.data hy).sliced₁

lemma duo (hx : S.R.Close x q₀.1) : Duo B (k+30) ε A S.s.refg S.s.newg x where
  nonzero := S.ne
  small := S.h_small
  sym₀ := (S.slicing hx).mono fun h => h.mono fun _ hy => hy.isSymm
  sym₁ := (S.slicing₁ hx).mono fun h => h.mono fun _ hy => hy.isSymm
  det := (S.data hx).det.2
  reg := .of_jet (S.data hx).reg (by ugrow [S.small])
  diff := S.h_jet hx

lemma sound₁ (hx : S.R.Close x q₀.1) : Sound B (S.s.newg x) :=
  (S.sound hx).transfer (S.duo hx).touch (S.data hx).sliced₁

lemma metric (hx : S.R.Close x q₀.1) : Ev (Coord.IsMetricAt 2 S.s.refg x) :=
  (S.duo hx).metrics_two.mono And.left

lemma regular (hx : S.R.Close x q₀.1) : Ev (Regular S.s.refg x) :=
  ((S.metric hx).and (S.slicing hx)).mono fun ⟨a,b⟩ => ⟨a.contDiffAt,b⟩

lemma regular₁ (hx : S.R.Close x q₀.1) : Ev (Regular S.s.newg x) :=
  ((S.duo hx).metrics_two.and (S.slicing₁ hx)).mono fun ⟨a,b⟩ => ⟨a.2.contDiffAt,b⟩

lemma h_symm (hx : S.R.Close x q₀.1) : Ev (∀ᶠ y in 𝓝 x, (S.s.h y).IsSymm) :=
  (S.duo hx).metrics_two.mono fun ⟨a,b⟩ => symm_sub a b

lemma h_cd (hx : S.R.Close x q₀.1) : Ev (ContDiffAt ℝ (k+32 : ℕ) S.s.h x) :=
  (S.h_jet hx).cd S.ne

lemma h_two (hx : S.R.Close x q₀.1) : Ev (ContDiffAt ℝ 2 S.s.h x) :=
  (S.h_cd hx).mono fun h => h.of_le (by exact_mod_cast (show 2 ≤ k+32 by omega))

lemma h_diff (hx : S.R.Close x q₀.1) : Ev (DifferentiableAt ℝ S.s.h x) :=
  (S.h_two hx).mono fun h => h.differentiableAt (by decide)

/-! ## Slow quantities on phase space -/

lemma width : Mellow S.R (k+32) 1 S.s.width q₀.1 :=
  ⟨⟨fun h => (S.data h).D_jet⟩, fun h => (S.data h).D_pos, fun h => (S.data h).D_size⟩

lemma wavelength : Mellow S.R (k+32) ε S.s.wave q₀.1 :=
  ⟨⟨fun h => (S.data h).e_jet⟩, fun h => (S.data h).e_pos, fun h => (S.data h).e_size⟩

lemma e : Mellow S.R (k+32) ε S.s.e q₀ := S.wavelength.fst_pre

lemma D : Slow S.R (k+32) 1 S.s.D q₀ := S.width.slow.fst_pre

lemma D_inv : Slow S.R (k+32) 1 (fun z => (S.s.D z)⁻¹) q₀ :=
  S.width.inv.slow.fst_pre.mono (by ugrow [])

lemma D_ne (hq : S.R.Close q q₀) : Ev (S.s.D q ≠ 0) :=
  (S.width.pos hq.fst).mono fun h => h.ne'

lemma p {n : ℕ} : Slow S.R n 1 (fun z => z.2) q₀ :=
  (Slow.id S.momentum.1).snd_pre

lemma cut_slow (i : Fin 3) {n : ℕ} : Slow S.R n 1 (fun z => cut i z.2) q₀ :=
  (cut_tame i S.momentum).slow.snd_pre

lemma g : Slow S.R (k+32) 1 S.s.refg q₀.1 :=
  ⟨fun h => (S.data h).reg⟩

def args : Hy (Q → M × V₃) := fun z => (S.s.refg z.1,z.2)

lemma state : Slow S.R (k+32) 1 S.args q₀ :=
  S.g.fst_pre.prod S.p

lemma fst : Tame B Prod.fst (S.args q₀) :=
  (Tame.id S.state.val).fst

lemma snd : Tame B Prod.snd (S.args q₀) :=
  (Tame.id S.state.val).snd

lemma sound_fst : Sound B (S.args q₀).1 := S.sound .rfl

lemma aff_tame : Tame B (uncurry aff) (S.args q₀) :=
  S.sound_fst.aff_tame S.fst S.snd S.momentum

lemma tang_tame : Tame B (uncurry tang) (S.args q₀) :=
  S.sound_fst.tang_tame S.fst S.snd S.momentum

lemma a : Slow S.R (k+32) 1 S.s.a q₀ :=
  S.state.post S.aff_tame (by omega)

lemma a_size : S.s.a q₀ ≐[B] 1 := by
  have := S.sound_fst.aff_size S.fst S.snd S.momentum
  exact this

lemma L : Slow S.R (k+32) 1 S.s.L q₀ :=
  S.state.post S.tang_tame (by omega)

lemma wav_slow : Slow S.R (k+32) 1 S.s.k q₀ :=
  S.state.post (S.sound_fst.wav_tame S.fst S.snd S.momentum) (by omega)

lemma premul (i : Fin 3) : Slow S.R (k+32) 1 (S.s.premul i) q₀ := by
  unfold Scene.premul
  simp only [div_eq_mul_inv]
  exact (S.cut_slow i).scale (S.a.scale (.fixed _))

lemma E_det (hi : S.Active i) (hq : S.R.Close q q₀) :
    (S.s.E i q).det ≐[B] 1 :=
  (S.sound hq.fst).det_frame (S.on hi hq)

lemma E_ne (hi : S.Active i) (hq : S.R.Close q q₀) :
    Ev ((S.s.E i q).det ≠ 0) := by
  ugrow [S.E_det hi hq]

lemma frame_tame (hi : S.Active i) :
    Tame B (uncurry (frame i)) (S.args q₀) :=
  S.sound_fst.frame_tame S.fst S.snd S.momentum hi

lemma E (hi : S.Active i) : Slow S.R (k+32) 1 (S.s.E i) q₀ :=
  S.state.post (S.frame_tame hi) (by omega)

lemma E_inv (hi : S.Active i) : Slow S.R (k+32) 1 (fun z => (S.s.E i z)⁻¹) q₀ :=
  (S.E hi).minv (by omega) (S.E_det hi .rfl).2

lemma ham_slow :
    Slow S.R (k+32) 1 (fun z => ham (S.s.refg z.1) z.2) q₀ :=
  S.state.post (S.sound_fst.ham_tame S.fst S.snd S.momentum) (by omega)

lemma force_slow :
    Slow S.R (k+31) 1 (fun z => force S.s.refg z.1 z.2) q₀ := by
  unfold force
  refine .neg (.pi fun j => ?_)
  let v := Flat.axis j.succ
  refine (S.ham_slow.deriv.apply (.fixed (v,0))).congr fun z hz => ?_
  filter_upwards [(S.ham_slow.move hz).diff (by omega)] with _ h
  exact DFunLike.congr_fun (h.hasFDerivAt.comp (f := fun y => (y,z.2)) z.1
    ((hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1))).fderiv v

lemma pathV : Slow S.R (k+31) 1 S.s.pathV q₀ :=
  (S.L.cut (by omega)).prod S.force_slow

lemma d : Slow S.R (k+31) 1 S.s.d q₀ :=
  (S.D.cut (by omega)).scale S.pathV

lemma christ_ref : Slow S.R (k+31) 1 (Coord.christ S.s.refg) q₀.1 := by
  have hm := S.g.minv (by omega) (S.sound .rfl).det.2
  have hd : Slow S.R (k+31) 1 (grad S.s.refg) q₀.1 :=
    .pi fun i => S.g.deriv.apply (.fixed (Flat.axis i))
  exact ((hm.cut (by omega)).left Coord.christL hd).congr fun _ _ =>
    .of_forall (Coord.christ_eq_expr ..)

lemma christ : Slow S.R (k+31) 1 S.s.christ q₀ :=
  (S.D.cut (by omega)).scale S.christ_ref.fst_pre

lemma bend (hi : S.Active i) :
    Slow S.R (k+31) 1 (S.s.bend i) q₀ := by
  have e := (S.E hi).cut (show k+31 ≤ k+32 by omega)
  have hm := (S.christ.map bridge).compCLM (e.map mulVecB)
  have := ((e.map matrixMulB.flip).compCLM hm).neg
  exact this

/-! ## Normal chart -/

def base : Hy (Q × X) := (q₀,0)

lemma base_snd {n : ℕ} : Slow S.R n 1 (fun z => z.2) S.base :=
  (Slow.id (show ‖S.base.2‖ ≲[B] 1 from .const ‖(0 : X)‖)).snd_pre

section

variable (hi : S.Active i) {y : Hy X}

include hi

lemma curv : Slow S.R (k+31) 1 (fun z => S.s.bend i z.1 z.2) S.base :=
  (S.bend hi).fst_pre.apply S.base_snd

lemma J : Slow S.R (k+31) 1 (uncurry (S.s.J i)) S.base :=
  ((S.E hi).cut (by omega)).fst_pre.add (S.curv hi)

lemma coat : Slow S.R (k+31) 1 (uncurry (S.s.coat i)) S.base :=
  (S.J hi).left sand (S.J hi)

lemma step : Slow S.R (k+31) 1 (uncurry (S.s.step i)) S.base := by
  have e := (S.E hi).cut (show k+31 ≤ k+32 by omega)
  have a := e.fst_pre.left mulVecB S.base_snd
  have b := (S.curv hi).left mulVecB S.base_snd
  exact a.add ((Slow.fixed _).scale b)

lemma Y : Slow S.R (k+31) 1 (fun z => uncurry (S.s.Y i) z - q₀.1) S.base := by
  simp only [Function.uncurry, Scene.Y,
    add_sub_right_comm]
  exact (Slow.offset (x := S.base)).fst.fst.add
    ((S.D.cut (by omega)).fst_pre.scale (S.step hi))

lemma Y_joint (h : S.R.Close (q,y) S.base) :
    Ev (Flat.Joint (k+31) (S.s.Y i) q y) :=
  ((S.Y hi).move h).cd'.mono fun h => ⟨h⟩

lemma reached (h : S.R.Close (q,y) S.base) : S.R.Close (S.s.Y i q y) q₀.1 := by
  simpa only [base, Function.uncurry, Scene.Y_zero] using (S.Y hi).close' (by omega) h

lemma G : Slow S.R (k+31) 1 (uncurry (S.s.G i)) S.base := by
  have g' := (S.g.move (S.reached hi .rfl)).cut (show k+31 ≤ k+32 by omega)
  exact (S.coat hi).apply (g'.comp' (f := uncurry (S.s.Y i)) (x := S.base) (S.Y hi) (by omega))

lemma Jdet : (S.s.J i q₀ 0).det ≐[B] 1 := by
  simp only [Scene.J_zero]
  exact S.E_det hi .rfl

lemma Ji : Slow S.R (k+31) 1 (fun z => (S.s.J i z.1 z.2)⁻¹) S.base :=
  (S.J hi).minv (by omega) (S.Jdet hi).2

lemma J_ne (h : S.R.Close (q,y) S.base) : Ev ((S.s.J i q y).det ≠ 0) := by
  have t := (Tame.id (S.J hi).val).det.touch ((S.J hi).close (by omega) h).touch
  change Touch B (S.s.J i q y).det (S.s.J i q₀ 0).det at t
  ugrow [t.scalar,S.Jdet hi]

lemma G_metric (h : S.R.Close (q,y) S.base) :
    Ev (Coord.IsMetricAt 2 (S.s.G i q) y) :=
  ((S.J_ne hi h).and (S.metric (S.reached hi h))).mono
    fun ⟨j,g⟩ => S.s.fetch_metric i j g

lemma G_zero (hq : S.R.Close q q₀) : Ev (S.s.G i q 0 = Flat.m) :=
  ((S.sound hq.fst).sliced.and (S.on hi hq)).mono
    fun ⟨g,p⟩ => S.s.G_zero i g p

omit hi in
lemma G_normal (hq : S.R.Close q q₀) : Ev (fderiv ℝ (S.s.G i q) 0 = 0) :=
  (S.metric hq.fst).mono fun h => S.s.G_normal i (h.of_le (by decide))

lemma H_symm (h : S.R.Close (q,y) S.base) :
    Ev (∀ᶠ z in 𝓝 y, (S.s.H i q z).IsSymm) :=
  (S.h_symm (S.reached hi h)).mono fun h => S.s.fetch_symm i h

lemma load_joint (h : S.R.Close (q,y) S.base) {f : Hy Met}
    (hf : Ev (ContDiffAt ℝ (k+32 : ℕ) f (S.s.Y i q y))) :
    Ev (Flat.Joint (k+31) (S.s.load i f) q y) := by
  filter_upwards [hf,S.Y_joint hi h] with _ hf h
  exact ⟨(hf.of_le (by exact_mod_cast (show k+31 ≤ k+32 by omega))).comp
    (f := uncurry (S.s.Y i)) _ h.cd⟩

lemma h_joint (h : S.R.Close (q,y) S.base) :
    Ev (Flat.Joint (k+31) (S.s.load i S.s.h) q y) :=
  S.load_joint hi h (S.h_cd (S.reached hi h))

lemma T_joint (h : S.R.Close (q,y) S.base) :
    Ev (Flat.Joint (k+31) (S.s.load i S.s.T) q y) :=
  S.load_joint hi h ((S.T_jet (S.reached hi h)).cd S.ne)

lemma H_joint (h : S.R.Close (q,y) S.base) :
    Ev (Flat.Joint (k+31) (S.s.H i) q y) :=
  (((S.coat hi).jet h).cd.and (S.h_joint hi h)).mono fun ⟨j,t⟩ => ⟨j.clm_apply t.cd⟩

lemma pulled (h : S.R.Close (q,y) S.base) :
    Ev (Coord.linRic (S.s.G i q) (S.s.H i q) y =
      S.s.D q ^ 2 • S.s.fetch i S.s.T q y) := by
  have r := S.reached hi h
  filter_upwards [S.D_ne h.fst,S.J_ne hi h,S.metric r,S.h_two r,S.h_symm r]
    with _ d j g h s using S.s.pulled_linRic i d j g h s

lemma drift_coat :
    Slow S.R (k+30) 1 (uncurry (Flat.drift S.s.d (S.s.coat i))) S.base :=
  (S.coat hi).deriv.apply ((S.d.cut (by omega)).fst_pre.prod (.fixed _))

lemma driftY :
    Slow S.R (k+30) 1 (uncurry (Flat.drift S.s.d (S.s.Y i))) S.base :=
  (S.Y hi).deriv'.apply ((S.d.cut (by omega)).fst_pre.prod (.fixed _))

lemma Z : Slow S.R (k+30) 1 (uncurry (S.s.Z i)) S.base :=
  (S.D_inv.cut (by omega)).fst_pre.scale (((S.Ji hi).cut (by omega)).left mulVecB (S.driftY hi))

lemma Z_zero (hq : S.R.Close q q₀) : Ev (S.s.Z i q 0 = 0) :=
  (S.Y_joint hi (hq.prod .rfl)).mono fun h => S.s.Z_zero i (h.cut (by omega))

lemma Z_trans (hq : S.R.Close q q₀) {j : I} (hj : j ≠ Flat.v) :
    Ev (pd j (S.s.Z i q) 0 Flat.v = 0) := by
  have h : S.R.Close (q,0) S.base := hq.prod .rfl
  filter_upwards [S.regular hq.fst,S.on hi hq,S.Y_joint hi h,
    (S.Ji hi).joint (f := fun q y => (S.s.J i q y)⁻¹) h (m := 1) (by omega),
    (S.driftY hi).joint h (m := 1) (by omega)]
    with _ g p Y J d
  exact S.s.Z_trans i g p (Y.cut (by omega)) hj
    (J.freeze.differentiableAt (by decide))
    (d.freeze.differentiableAt (by decide))

lemma drift_H (h : S.R.Close (q,y) S.base) :
    Ev (Flat.drift S.s.d (S.s.H i) q y =
      Flat.drift S.s.d (S.s.coat i) q y (S.s.load i S.s.h q y) +
      S.s.coat i q y (fderiv ℝ (S.s.load i S.s.h q) y (S.s.Z i q y))) := by
  filter_upwards [S.D_ne h.fst,S.J_ne hi h,(S.coat hi).joint h (m := 1) (by omega),
    S.Y_joint hi h,S.h_diff (S.reached hi h)]
    with _ d j c y f using S.s.drift_fetch i d j c (y.cut (by omega)) f

end

/-! ## Footprint and domain -/

open Radial

def window (p : Hy Flat.Param) (hp : Ev (p ∈ Flat.square)) : Window B ε :=
  ⟨p,S.wave,hp⟩

lemma offset (hq : S.R.Close q q₀) {p : Hy Flat.Param} (hp : Ev (p ∈ Flat.square))
    {w : Hy Offset} (hw : Ev (w ∈ cube Offset)) :
    S.R.Close (q,Flat.offsets (S.s.e q) p w) S.base := by
  refine hq.prod (.zero ?_)
  let W := S.window p hp
  have e : ‖Flat.offsets (S.s.e q) p‖ ≲[B] S.R.r :=
    ((W.offsets S.e).jet hq).val.trans W.top
  vgrow [e, (cube_bound hw : ‖w‖ ≲[B] 1)]

lemma footprint (hq : S.R.Close q q₀) (C : Hy (X → Prop))
    (h : ∀ y : Hy X, S.R.Close (q,y) S.base → Ev (C y)) :
    Ev (∀ p ∈ Flat.square, ∀ w ∈ cube Offset, C (Flat.offsets (S.s.e q) p w)) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun hp =>
  ev_forall.mpr fun _ => ev_imp.mpr fun hw => h _ (S.offset hq hp hw)

lemma fetch_of (hq : S.R.Close q q₀) {n : Hy ℕ}
    (he : Ev (ContDiffAt ℝ n S.s.e q))
    (hh : ∀ y : Hy X, S.R.Close (q,y) S.base → Ev (Flat.Joint n (S.s.H i) q y)) :
    Ev (Flat.Fetch n S.s.e (S.s.H i) q) := by
  filter_upwards [he, S.e.pos hq,
    S.footprint hq (fun y => Flat.Joint n (S.s.H i) q y) hh]
    with _ e p h using ⟨e,p,h⟩

lemma fetch (hi : S.Active i) (hq : S.R.Close q q₀) :
    Ev (Flat.Fetch (k+31) S.s.e (S.s.H i) q) :=
  S.fetch_of hq (((S.e.slow.cut (by omega)).jet hq).cd)
    fun _ h => S.H_joint hi h

lemma charge_cd (hi : S.Active i) (hq : S.R.Close q q₀) (j : I) :
    Ev (ContDiffAt ℝ (k+27 : ℕ) (S.s.charge i j) q) :=
  (S.fetch hi hq).mono fun h => S.s.charge_cd i h j

lemma deficit (hi : S.Active i) (hq : S.R.Close q q₀) (j : I) :
    Ev (S.s.deficit i j q = Flat.gather
      (Flat.residual S.s.e (fun z => pd j (S.s.H i z)) S.s.d q)) := by
  filter_upwards [S.fetch hi hq, S.footprint hq
    (fun y => ∀ᶠ z in 𝓝 y, (S.s.H i q z).IsSymm) (fun _ h => S.H_symm hi h)]
    with _ f h using S.s.deficit_eq i (f.cut (by omega)) h j

lemma term_dead (hi : ¬ S.Active i) (hq : S.R.Close q q₀) :
    Ev (S.s.term i =ᶠ[𝓝 q] 0) :=
  hq.nhds (fun z => S.s.term i z = 0) fun _ hz =>
    (S.dormant hi hz).mono (fun h => S.s.term_dead i _ h)

/-! ## High qualitative regularity -/

structure Higher (m : Hy ℕ) : Prop where
  cd : ∀ {x : Hy X}, S.R.Close x q₀.1 → Ev (High m S.s.refg S.s.newg S.s.width S.s.wave x)

lemma higher : S.Higher (k+26) where
  cd hx := by
    filter_upwards [(S.duo hx).metrics,(S.width.slow.jet hx).cd,(S.wavelength.slow.jet hx).cd]
      with _ g d e using ⟨g.1.contDiffAt,g.2.contDiffAt,d,e⟩

private structure Clear (n : ℕ) (s : Scene) (i : Fin 3) (q : Q) : Prop where
  D : ContDiffAt ℝ n s.D q
  e : ContDiffAt ℝ n s.e q
  premul : ContDiffAt ℝ n (s.premul i) q
  E : ContDiffAt ℝ n (s.E i) q
  bend : ContDiffAt ℝ n (s.bend i) q

private lemma bend_cd {s : Scene} {q : Q} {n : ℕ}
    (hE : ContDiffAt ℝ n (s.E i) q) (hd : ContDiffAt ℝ n s.D q)
    (hg : Coord.IsMetricAt (n+1 : ℕ) s.refg q.1) :
    ContDiffAt ℝ n (s.bend i) q := by
  have hc : ContDiffAt ℝ n s.christ q :=
    hd.smul ((hg.christ_contDiffAt (by simp)).comp q contDiffAt_fst)
  have b := (bridge.contDiff.contDiffAt.comp q hc).clm_comp (mulVecB.contDiff.contDiffAt.comp q hE)
  have := ((matrixMulB.flip.contDiff.contDiffAt.comp q hE).clm_comp b).neg
  exact this

namespace Higher
open SmoothBranching.Extensions

variable {S} {m : Hy ℕ} (h : S.Higher m)
include h

private lemma clear (hi : S.Active i) (hq : S.R.Close q q₀) :
    Ev (Clear (m+5) S.s i q) := by
  have t := (S.state.close (by omega) hq).touch
  filter_upwards [h.cd hq.fst, S.metric hq.fst, (S.aff_tame.move t).cd,
    ((S.frame_tame hi).move t).cd, (cut_tame i (S.moment hq)).cd]
    with _ high met aff' frame' cut'
  have le : ((m+5 : ℕ) : ℕ∞ω) ≤ (m+6 : ℕ) := by exact_mod_cast (show m+5 ≤ m+6 by omega)
  have top : ((m+5 : ℕ) : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have args' : ContDiffAt ℝ (m+5 : ℕ) S.args q :=
    ((high.1.of_le le).comp q contDiffAt_fst).prodMk contDiffAt_snd
  have E' := (frame'.of_le top).comp q args'
  have d := (high.2.2.1.of_le le).comp q contDiffAt_fst
  refine ⟨d,(high.2.2.2.of_le le).comp q contDiffAt_fst,?_,E',bend_cd E' d
    ⟨high.1, met.eventually_isSymm, met.det_ne⟩⟩
  exact ((cut'.of_le top).comp q contDiffAt_snd).mul
    (((aff'.of_le top).comp q args').div_const _)

lemma fetch (hi : S.Active i) (hq : S.R.Close q q₀) :
    Ev (Flat.Fetch (m+5) S.s.e (S.s.H i) q) := by
  apply S.fetch_of hq ((h.clear hi hq).mono Clear.e)
  intro y hy
  filter_upwards [h.clear hi hq, h.cd (S.reached hi hy)] with _ c hh
  have d := c.D.comp (q,y) contDiffAt_fst
  have e := c.E.comp (q,y) contDiffAt_fst
  have b := c.bend.comp (q,y) contDiffAt_fst
  refine ⟨S.s.fetch_cd i (S.s.J_cd i e b contDiffAt_snd)
    (S.s.Y_cd i contDiffAt_fst d e b contDiffAt_snd)
    ((hh.2.1.sub hh.1).of_le ?_)⟩
  exact_mod_cast (show m+5 ≤ m+6 by omega)

lemma term_cd (i : Fin 3) (hq : S.R.Close q q₀) :
    Ev (ContDiffAt ℝ (m+1 : ℕ) (S.s.term i) q) := by
  by_cases hi : S.Active i
  · filter_upwards [h.fetch hi hq, h.clear hi hq, S.E_ne hi hq] with _ f c d
    have le : ((m+1 : ℕ) : ℕ∞ω) ≤ (m+5 : ℕ) := by exact_mod_cast (show m+1 ≤ m+5 by omega)
    exact S.s.term_cd i f (c.premul.of_le le) ((c.E.of_le le).matrix_inv d)
  · exact (S.term_dead hi hq).mono fun he => contDiffAt_const.congr_of_eventuallyEq he

lemma beta_cd (hq : S.R.Close q q₀) :
    Ev (ContDiffAt ℝ (m+1 : ℕ) S.s.beta q) := by
  have all : Ev (∀ i, ContDiffAt ℝ (m+1 : ℕ) (S.s.term i) q) :=
    Filter.eventually_all.mpr fun i => h.term_cd i hq
  exact all.mono fun hh => ContDiffAt.sum fun i _ => hh i

end Higher

lemma term_cd (i : Fin 3) (hq : S.R.Close q q₀) :
    Ev (ContDiffAt ℝ (k+27 : ℕ) (S.s.term i) q) :=
  S.higher.term_cd i hq

lemma beta_cd (hq : S.R.Close q q₀) : Ev (ContDiffAt ℝ (k+27 : ℕ) S.s.beta q) :=
  S.higher.beta_cd hq

lemma beta_diff (hq : S.R.Close q q₀) : Ev (DifferentiableAt ℝ S.s.beta q) :=
  (S.beta_cd hq).mono fun h => h.differentiableAt (by simp)

/-! ## Oscillatory inputs -/

structure Signal (c : Hue) (a : Hy ℝ) (f : Hy Met) : Prop where
  jet : ∀ {x : Hy X}, S.R.Close x q₀.1 → BoostJet B (k+32) ε a f x
  tests : Tested P q₀ S.test ε η c a f
  hue : steady ≤ c
  pos : Ev (0 < a)

lemma osc : S.Signal linear (A*ε) S.s.h :=
  ⟨fun h => S.h_jet h, S.test_h, by decide, S.h_pos⟩

lemma src : S.Signal weak (A*τ^2/ε) S.s.T :=
  ⟨fun h => S.T_jet h, S.test_T, by decide, S.T_pos⟩

namespace Signal

variable {S} {c : Hue} {a : Hy ℝ} {f : Hy Met} (h : S.Signal c a f)
include h

lemma val (hx : S.R.Close x q₀.1) : ‖f x‖ ≲[B] a := (h.jet hx).val

lemma diff (hx : S.R.Close x q₀.1) : Ev (DifferentiableAt ℝ f x) :=
  ((h.jet hx).cd S.ne).mono fun h => h.differentiableAt (by simp)

lemma cost (hx : S.R.Close x q₀.1) : ‖fderiv ℝ f x‖ ≲[B] a/ε := by
  vgrow [(h.jet hx).deriv.val,S.pos]

lemma replace (hx : S.R.Close x q₀.1) {y : Hy X} (hy : ‖y-x‖ ≺[B] ε) :
    ‖f y - f x‖ ≺[B] a := by
  have hl : ‖f y - f x‖ ≲[B] (a/ε) * ‖y-x‖ := by
    apply mean_bound
    intro z hz
    have hz' : S.R.Close z x := ⟨by ugrow [hz,hy,S.reaches]⟩
    exact ⟨h.diff (hz'.trans hx),h.cost (hz'.trans hx)⟩
  ugrow [hl,hy,S.pos,h.pos]

lemma short {y : Hy (Ω → X)} {w : Hy X} (hw : ‖w‖ ≲[B] η)
    (hd : ∀ j : Hy Ω, ‖y j - ((S.test j).1 + w)‖ ≺[B] ε) :
    Color P c a (fun j => f (y j)) :=
  (h.tests.short w hw).near fun j =>
    .inr (h.replace ((Rad.Close.add (hw.trans S.η_reach)).trans (S.sample j).fst) (hd j))

end Signal

/-! ## Grazing -/

namespace Enhanced

variable {S} (g : S.Enhanced)
include g

lemma A_one : A ≐[B] 1 := by ugrow [g.amp]
lemma h_weight : A*ε ≐[B] ε := by ugrow [g.A_one]
lemma T_weight : A*τ^2/ε ≐[B] 1 := by ugrow [g.A_one,g.time,S.pos]

lemma slot {v : Hy X} (hv : ‖v‖ ≲[B] 1) (hq : S.R.Close q q₀) :
    ‖fderiv ℝ S.s.h q.1 v *ᵥ S.s.L q‖ ≺[B] 1 := by
  have he : ‖fderiv ℝ S.s.h q.1 v *ᵥ S.s.L q₀‖ ≺[B] 1 :=
    g.grazing.slot v hv _ (S.within hq.fst)
  have d : ‖fderiv ℝ S.s.h q.1 v *ᵥ S.s.L q - fderiv ℝ S.s.h q.1 v *ᵥ S.s.L q₀‖ ≺[B] 1 := by
    simp only [← Matrix.mulVec_sub]
    change ‖mulVecB (fderiv ℝ S.s.h q.1 v) (S.s.L q - S.s.L q₀)‖ ≺[B] 1
    vgrow [(S.L.close (by omega) hq).touch.small,S.osc.cost hq.fst,g.A_one,S.pos,hv]
  ugrow [he,(Touch.norm («B» := B) ⟨d⟩)]

lemma transv {v w : Hy X} (hw : ‖w‖ ≲[B] 1)
    (he : Ev (bil (S.s.refg q₀.1) (S.s.L q₀) w = 0))
    (t : Touch B v w) (hx : S.R.Close x q₀.1) :
    ‖fderiv ℝ S.s.h x v‖ ≺[B] 1 ∧ ε * ‖fderiv ℝ S.s.T x v‖ ≺[B] 1 := by
  obtain ⟨h₁,h₂⟩ := g.grazing.transv w hw he x (S.within hx)
  change ‖fderiv ℝ S.s.h x w‖ ≺[B] 1 at h₁
  change ε * ‖fderiv ℝ S.s.T x w‖ ≺[B] 1 at h₂
  have d₁ : ‖fderiv ℝ S.s.h x v - fderiv ℝ S.s.h x w‖ ≺[B] 1 := by
    simp only [← map_sub]
    vgrow [S.osc.cost hx,t.small,g.h_weight,S.pos]
  have d₂ : ε * ‖fderiv ℝ S.s.T x v - fderiv ℝ S.s.T x w‖ ≺[B] 1 := by
    simp only [← map_sub]
    vgrow [S.src.cost hx,t.small,g.T_weight,S.pos]
  constructor
  · ugrow [h₁,(Touch.norm («B» := B) ⟨d₁⟩)]
  · ugrow [h₂,d₂,sub_norms («B» := B) (fderiv ℝ S.s.T x v) (fderiv ℝ S.s.T x w)]

end Enhanced

/-! ## Linearization of displacements -/

section

variable (hi : S.Active i) {y z : Hy X}

def linearize (i : Fin 3) : Hy (X →L[ℝ] X) :=
  S.s.D q₀ • mulVecB (S.s.E i q₀)

include hi

lemma jac_slow :
    Slow S.R (k+31) 1 (uncurry fun q => fderiv ℝ (S.s.Y i q)) S.base := by
  have r := ((S.D.cut (by omega)).fst_pre.scale ((S.J hi).map mulVecB))
  exact r.congr
    fun z _ => .of_forall (ContinuousLinearMap.ext fun v => (S.s.Y_tan i z.1 z.2 v).eq)

omit hi in
lemma linearize_eq :
    Ev (S.linearize i = fderiv ℝ (S.s.Y i q₀) 0) := by
  apply Ev.of_forall
  intro
  apply ContinuousLinearMap.ext
  intro v
  rw [(S.s.Y_tan i q₀ 0 v).eq,S.s.J_zero]
  rfl

lemma linearize_bound : ‖S.linearize i‖ ≲[B] 1 := by
  have h : ‖fderiv ℝ (S.s.Y i q₀) 0‖ ≲[B] 1 := (S.jac_slow hi).val
  vgrow [h,S.linearize_eq (i := i)]

lemma jac_gap (h : S.R.Close (q,y) S.base) :
    ‖fderiv ℝ (S.s.Y i q) y - S.linearize i‖ ≲[B] S.R.r := by
  have a : S.R.Close (fderiv ℝ (S.s.Y i q) y) (fderiv ℝ (S.s.Y i q₀) 0) :=
    (S.jac_slow hi).close (by omega) h
  have e : Ev (‖fderiv ℝ (S.s.Y i q) y - S.linearize i‖ =
      ‖fderiv ℝ (S.s.Y i q) y - fderiv ℝ (S.s.Y i q₀) 0‖) :=
    (S.linearize_eq (i := i)).mono fun h => by rw [h]
  ugrow [e,a.bound]

lemma Y_gap (h : S.R.Close (q,y) S.base) (hz : ‖z‖ ≲[B] S.R.r) :
    ‖S.s.Y i q (y+z) - (S.s.Y i q y + S.linearize i z)‖ ≲[B] S.R.r * ‖z‖ := by
  let f : Hy (X → X) := fun u => S.s.Y i q u - S.linearize i u
  have d : ‖f (y+z) - f y‖ ≲[B] S.R.r * ‖y+z - y‖ := by
    apply mean_bound
    intro u hu
    simp only [add_sub_cancel_left] at hu
    have c := ((show S.R.Close u y from ⟨hu.trans hz⟩).trans h.snd)
    have e : Ev (HasFDerivAt f (fderiv ℝ (S.s.Y i q) u - S.linearize i) u) :=
      .of_forall ((S.s.Y_tan i q u 0).diff.hasFDerivAt.sub (S.linearize i).hasFDerivAt)
    refine ⟨e.mono fun h => h.differentiableAt, ?_⟩
    vgrow [e.mono (fun h => h.fderiv), S.jac_gap hi (h.fst.prod c)]
  have e : Ev (S.s.Y i q (y+z) - (S.s.Y i q y + S.linearize i z) = f (y+z) - f y) :=
    .of_forall (by intro; simp only [f,map_add]; abel)
  simp only [add_sub_cancel_left] at d
  vgrow [e,d]

lemma axis_orth {j : I} (hj : j ≠ Flat.v) :
    Ev (bil (S.s.refg q₀.1) (S.s.L q₀) (S.linearize i (Flat.axis j)) = 0) := by
  filter_upwards [(S.sound .rfl).sliced, S.on hi .rfl] with _ hg hp
  change bil (S.s.refg q₀.1) (tang (S.s.refg q₀.1) q₀.2)
    (S.s.D q₀ • (frame i (S.s.refg q₀.1) q₀.2 *ᵥ Flat.axis j)) = 0
  rw [bil_smul_right,bil_frame hg hp]
  simp [Flat.axis,hj.symm]

lemma load_small (g : S.Enhanced) {j : I} (hj : j ≠ Flat.v)
    (h : S.R.Close (q,y) S.base) :
    ‖pd j (S.s.load i S.s.h q) y‖ ≺[B] 1 ∧ ε * ‖pd j (S.s.load i S.s.T q) y‖ ≺[B] 1 := by
  let v : Hy X := fderiv ℝ (S.s.Y i q) y (Flat.axis j)
  have t : Touch B v (S.linearize i (Flat.axis j)) := by
    constructor
    simp only [v, ← sub_apply]
    vgrow [S.jac_gap hi h, S.R.small]
  have r := S.reached hi h
  obtain ⟨a,b⟩ := g.transv (by vgrow [S.linearize_bound hi]) (S.axis_orth hi hj) t r
  have e (f : Hy Met) (hf : Ev (DifferentiableAt ℝ f (S.s.Y i q y))) :
      Ev (pd j (S.s.load i f q) y = fderiv ℝ f (S.s.Y i q y) v) := by
    filter_upwards [hf] with _ hf
    simp only [v,(S.s.Y_tan i q y (Flat.axis j)).eq]
    exact (S.s.load_tan i hf _).eq
  exact ⟨by vgrow [a,e _ (S.osc.diff r)], by vgrow [b,e _ (S.src.diff r)]⟩

lemma axis_size : ‖S.linearize i (Flat.axis Flat.u)‖ ≐[B] 1 := by
  have e : Ev (S.linearize i (Flat.axis Flat.u) 0 = S.s.D q₀) := by
    apply Ev.of_forall
    intro
    change S.s.D q₀ * (S.s.E i q₀ *ᵥ Flat.axis Flat.u) 0 = S.s.D q₀
    rw [S.s.E_u, show S.s.L q₀ 0 = 1 from rfl, mul_one]
  have d : S.s.D q₀ ≐[B] 1 := S.width.size .rfl
  vgrow [e,d,S.linearize_bound hi]

lemma find_direction {v : Hy X} (hv : ‖v‖ ≲[B] 1) :
    ∃ z : Hy X, ‖z‖ ≲[B] 1 ∧ Ev (S.linearize i z = v) := by
  refine ⟨(S.s.D q₀)⁻¹ • mulVecB (S.s.E i q₀)⁻¹ v,
    by vgrow [S.D_inv.val,(S.E_inv hi).val,hv], ?_⟩
  filter_upwards [S.E_ne hi .rfl,S.D_ne .rfl] with _ e d
  change S.s.D q₀ • (S.s.E i q₀ *ᵥ ((S.s.D q₀)⁻¹ • ((S.s.E i q₀)⁻¹ *ᵥ v))) = v
  rw [Matrix.mulVec_smul,smul_inv_smul₀ d,Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr e),Matrix.one_mulVec]

end

end Stage

/-! ## The single-sample stage -/

def vacuous (B : Budget) : Palette where
  B := B
  moment := Tap.diff (true,0) (true,0)
  mass := .const _
  prim a x := ∀ i : Hy Ω, ‖x i‖ ≲[B] a
  one _ := .const _
  bound h := h
  isotropic _ _ := by simp only [Tap.diff_act,sub_self,norm_zero]; ugrow []

section

variable {B : Budget} {ε A τ : Hy ℝ} {k : ℕ}

lemma Tested.const {center q : Hy Q} {a : Hy ℝ} {c : Hue} {f : Hy Met}
    (hc : steady ≤ c) (ha : Ev (0 < a))
    (h : ∀ w : Hy X, ‖w‖ ≲[B] ε → ‖f (q.1+w)‖ ≲[B] a) :
    Tested (vacuous B) center (fun _ => q) ε ε c a f where
  short w hw := (Color.const (h w hw)).relax hc
  long _ _ y z v _ _ he _ := by
    have d : Ev (‖average f y v ε - average f z v ε‖ = 0) :=
      he.mono fun h => by rw [h rfl,sub_self,norm_zero]
    change _ ≺[B] a
    ugrow [d,ha]

variable (s : Hy Scene) (q : Hy Q)
  (h : Input B k ε A τ s.refg s.newg s.width s.wave q.1)

lemma nearAdd (pos : Ev (0 < ε)) (small : ε ≺[B] 1)
    {x y : Hy Q} {w : Hy X} (hy : ‖y-x‖ ≲[B] reach ε) (hw : ‖w‖ ≲[B] ε) :
    Within ε x.1 (y.1+w) := by
  have h : ‖(y-x).1 + w‖ ≲[B] ε ^ (0.1 : ℝ) := by
    unfold reach at hy
    vgrow [hy, hw, pos, small]
  simp only [Prod.fst_sub, sub_add_eq_add_sub] at h
  unfold Within
  ugrow [pos,small,h]

include h

def single (hp : ‖q.2‖ ≐[B] 1) (q' : Hy Q) (hq : ‖q'-q‖ ≲[B] reach ε) : Stage where
  P := vacuous B
  s := s
  q₀ := q
  k := k
  ε := ε
  A := A
  τ := τ
  input := h
  momentum := hp
  test _ := q'
  spread _ := hq
  η := ε
  η_pos := h.ε_pos
  seed := .refl _
  cap := by
    change ε ≲[B] _
    ugrow [h.small,h.ε_pos]
  test_h := .const (by decide) (by ugrow [h.A_pos,h.ε_pos])
    fun _ hw => (h.data _ (nearAdd h.ε_pos h.small hq hw)).incr.val
  test_T := .const (by decide) (by ugrow [h.A_pos,h.ε_pos,h.τ_pos])
    fun _ hw => (h.data _ (nearAdd h.ε_pos h.small hq hw)).src.val

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel
