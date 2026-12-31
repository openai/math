module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Jets
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gravity
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RigMSpacesDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigMCoreZoom
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.CoreKit
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Solve

/-!
# The joint cap solve for placements

The operators used for correction (Me–Mi, Xi).

* `Pack` contains the triple of unknowns. As in the macro construction, keep
  a joint system with the auxiliary stress and its divergence equation. The
  gauge command allows imposing the gauge only at a solution.
* `res` is the residual, `lin` its linearization. Keep the gauge fixed within
  each solve.
* `controlG`, `forceG` are the estimates of interest; `cd` on any of our field
  types measures classical cylinder regularity.
* `GTends`, `GCont` work with any gauge. `Slick`, `SlickOn` for smoothness and
  family continuity through all standard orders.
* `Layer` quantifies a concentration bound used for the control in the collar.

All fields use normalized cylinder conventions. Gauges below **do not**
include periodicity (or a twist) or any support condition; use
`Loops`/`LoopTwist`, `Cap`, as needed.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix SmoothBranching.FilterAll SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Render SmoothBranching.Cyl SmoothBranching.Rig.Spaces SmoothBranching.Rig.Zoom SmoothBranching.Ultra Filter Set
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology
  SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

/-! ## Correction system -/

/-- Metric, cap stress, gauge command. -/
abbrev Pack := Tensor × Tensor × VField

def res (B : BlockField) (x : Pack) : Force :=
  (grav x.1 + gaugeZ B (gaugeC B x.1 - x.2.2) - x.2.1,
   divert x.1 x.2.1)

def lin (B : BlockField) (x v : Pack) : Force :=
  (gravLin x.1 v.1 + gaugeZ B (gaugeC B v.1 - v.2.2) - v.2.1,
   divert x.1 v.2.1 + divertLin x.1 v.1 x.2.1)

/-- Completion of metric data to a formal solution (cap support separate). -/
def whole (B : BlockField) (g : Tensor) : Pack :=
  (g, grav g, gaugeC B g)

def controlG (g : Tensor) (w : ℝ → ℝ) : Gauge Pack :=
  (Spaces.X (met g) w).prod ((H (-1/2) w).prod (H (-1/2) w))

def forceG (g : Tensor) (w : ℝ → ℝ) : Gauge Force :=
  (Y (met g) w).prod (H (-3/2) w)

section

variable {g : Tensor} {w : ℝ → ℝ}

lemma control_valid : (controlG g w).Valid :=
  x_valid.prod (h_valid.prod h_valid)

lemma force_valid : (forceG g w).Valid :=
  y_valid.prod h_valid

end

/-! ## Basic gauge operations -/

def two {E : Type} (p : Gauge E) : Gauge (Fin 2 → E) :=
  ⟨fun x r => ∀ i, p (x i) r⟩

/-- Gauge convergence, including finiteness. -/
structure GTends {E : Type} [Sub E] (p : Gauge E) {ι : Type*} (f : ι → E)
    (l : Filter ι) (x : E) : Prop where
  mem : p.mem x
  tendsto : p.Tendsto f l x

def GCont {E : Type} [Sub E] (p : Gauge E) {ι : Type*} [TopologicalSpace ι]
    (K : Set ι) (f : ι → E) : Prop :=
  ∀ t ∈ K, GTends p f (𝓝[K] t) (f t)

section

variable {E F : Type} {p : Gauge E} {q : Gauge F} {ι κ : Type*}
  {f g : ι → E} {l : Filter ι} {x y : E}

lemma mem_fst {z : E × F} (h : (p.prod q).mem z) : p.mem z.1 :=
  ⟨_, h.choose_spec.1⟩

lemma mem_snd {z : E × F} (h : (p.prod q).mem z) : q.mem z.2 :=
  ⟨_, h.choose_spec.2⟩

lemma mem_two {z : Fin 2 → E} (h : (two p).mem z) (i : Fin 2) : p.mem (z i) :=
  ⟨_, h.choose_spec i⟩

section

variable [Sub E] [Sub F]

lemma GTends.congr (h : GTends p f l x) (e : f =ᶠ[l] g) : GTends p g l x :=
  ⟨h.mem, fun ε hε =>
    ((h.tendsto ε hε).and e).mono fun _ ⟨h₁, h₂⟩ => h₂ ▸ h₁⟩

lemma GTends.comp {k : κ → ι} {m : Filter κ}
    (h : GTends p f l x) (e : Tendsto k m l) : GTends p (f ∘ k) m x :=
  ⟨h.mem, fun ε hε => e.eventually (h.tendsto ε hε)⟩

lemma GTends.fst {f : ι → E × F} {x : E × F} (h : GTends (p.prod q) f l x) :
    GTends p (fun t => (f t).1) l x.1 :=
  ⟨mem_fst h.mem, fun ε hε => (h.tendsto ε hε).mono fun _ => And.left⟩

lemma GTends.snd {f : ι → E × F} {x : E × F} (h : GTends (p.prod q) f l x) :
    GTends q (fun t => (f t).2) l x.2 :=
  ⟨mem_snd h.mem, fun ε hε => (h.tendsto ε hε).mono fun _ => And.right⟩

lemma GTends.two_apply {f : ι → Fin 2 → E} {x : Fin 2 → E}
    (h : GTends (two p) f l x) (i : Fin 2) :
    GTends p (fun t => f t i) l (x i) :=
  ⟨mem_two h.mem _, fun ε hε => (h.tendsto ε hε).mono fun _ h => h i⟩

namespace GCont

variable [TopologicalSpace ι] {K : Set ι}

lemma congr (h : GCont p K f) (e : EqOn f g K) : GCont p K g := by
  intro t ht
  rw [← e ht]
  exact (h t ht).congr (eventually_mem_nhdsWithin.mono fun _ h => e h)

lemma comp [TopologicalSpace κ] {L : Set κ} {k : κ → ι}
    (h : GCont p K f) (hk : ContinuousOn k L) (hm : MapsTo k L K) :
    GCont p L (f ∘ k) :=
  fun _ ht => (h _ (hm ht)).comp ((hk _ ht).tendsto_nhdsWithin hm)

lemma fst {f : ι → E × F} (h : GCont (p.prod q) K f) : GCont p K (fun t => (f t).1) :=
  fun _ ht => (h _ ht).fst

lemma snd {f : ι → E × F} (h : GCont (p.prod q) K f) : GCont q K (fun t => (f t).2) :=
  fun _ ht => (h _ ht).snd

end GCont
end

variable [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

lemma two_valid (hp : p.Valid) : (two p).Valid where
  nonneg _ _ h := hp.nonneg (h 0)
  mono _ _ _ h e i := hp.mono (h i) e
  closed _ _ h i := hp.closed fun _ e => h _ e i
  zero _ := hp.zero
  add _ _ _ _ h g i := hp.add (h i) (g i)
  smul a _ _ h i := hp.smul a (h i)

lemma mem_prod (hp : p.Valid) (hq : q.Valid) {z : E × F}
    (hx : p.mem z.1) (hy : q.mem z.2) : (p.prod q).mem z :=
  ⟨_, hp.mono hx.choose_spec (le_max_left ..), hq.mono hy.choose_spec (le_max_right ..)⟩

lemma mem_two_iff (hp : p.Valid) {z : Fin 2 → E} : (two p).mem z ↔ ∀ i, p.mem (z i) := by
  refine ⟨mem_two, fun h => ⟨Finset.univ.sup' Finset.univ_nonempty
    (fun i => p.norm (z i)), fun i => ?_⟩⟩
  exact hp.mono (hp.self (h i)) (Finset.le_sup' (fun i => p.norm (z i)) (Finset.mem_univ i))

namespace GTends

variable (hp : p.Valid)
include hp

lemma const (hx : p.mem x) : GTends p (fun _ => x) l x :=
  ⟨hx, fun _ h => Eventually.of_forall fun _ => (sub_self x).symm ▸ hp.zero_of_nonneg h.le⟩

lemma eventually_mem (h : GTends p f l x) : ∀ᶠ i in l, p.mem (f i) :=
  (h.tendsto 1 one_pos).mono fun i hi =>
    sub_add_cancel (f i) x ▸ hp.add_mem ⟨_, hi⟩ h.mem

lemma space {f : ι → hp.Space} {x : hp.Space} (h : Tendsto f l (𝓝 x)) :
    GTends p (fun i => (f i).val) l x.val :=
  ⟨x.mem, hp.tendsto_iff.mp h⟩

lemma exists_space (h : GTends p f l x) :
    ∃ f' : ι → hp.Space, Tendsto f' l (𝓝 ⟨x, h.mem⟩) ∧ (fun i => (f' i).val) =ᶠ[l] f := by
  classical
  let f' (i : ι) : hp.Space := if h : p.mem (f i) then ⟨_, h⟩ else 0
  have e : (fun i => (f' i).val) =ᶠ[l] f :=
    (h.eventually_mem hp).mono fun i hi => by simp [f', hi, Gauge.Valid.Space.val]
  exact ⟨f', hp.tendsto_iff.mpr (h.congr e.symm).tendsto, e⟩

protected lemma add (hf : GTends p f l x) (hg : GTends p g l y) :
    GTends p (fun i => f i + g i) l (x + y) := by
  obtain ⟨_, hx, h₁⟩ := hf.exists_space hp
  obtain ⟨_, hy, h₂⟩ := hg.exists_space hp
  exact (space hp (hx.add hy)).congr (h₁.add h₂)

protected lemma neg (hf : GTends p f l x) :
    GTends p (fun i => -f i) l (-x) := by
  obtain ⟨_, hx, h₁⟩ := hf.exists_space hp
  exact (space hp hx.neg).congr h₁.neg

protected lemma sub (hf : GTends p f l x) (hg : GTends p g l y) :
    GTends p (fun i => f i - g i) l (x - y) := by
  simpa only [sub_eq_add_neg] using hf.add hp (hg.neg hp)

protected lemma smul {a : ι → ℝ} {r : ℝ} (hf : GTends p f l x)
    (ha : Tendsto a l (𝓝 r)) :
    GTends p (fun i => a i • f i) l (r • x) := by
  obtain ⟨_, hx, h₁⟩ := hf.exists_space hp
  exact (space hp (ha.smul hx)).congr ((EventuallyEq.refl _ _).smul h₁)

lemma prod {g : ι → F} {y : F} (hq : q.Valid)
    (hf : GTends p f l x) (hg : GTends q g l y) :
    GTends (p.prod q) (fun i => (f i, g i)) l (x, y) :=
  ⟨mem_prod hp hq hf.mem hg.mem, fun _ h => (hf.tendsto _ h).and (hg.tendsto _ h)⟩

lemma two_mk {f : ι → Fin 2 → E} {x : Fin 2 → E}
    (h : ∀ i, GTends p (fun t => f t i) l (x i)) :
    GTends (two p) f l x :=
  ⟨(mem_two_iff hp).mpr fun i => (h i).mem,
   fun _ e => eventually_all.mpr fun i => (h i).tendsto _ e⟩

end GTends

namespace GCont

variable [TopologicalSpace ι] {K : Set ι} (hp : p.Valid)
include hp

lemma const (hx : p.mem x) : GCont p K (fun _ => x) :=
  fun _ _ => GTends.const hp hx

protected lemma zero : GCont p K 0 := const hp hp.zero_mem

protected lemma add (hf : GCont p K f) (hg : GCont p K g) :
    GCont p K (fun t => f t + g t) :=
  fun _ h => (hf _ h).add hp (hg _ h)

protected lemma neg (hf : GCont p K f) : GCont p K (fun t => -f t) :=
  fun _ h => (hf _ h).neg hp

protected lemma sub (hf : GCont p K f) (hg : GCont p K g) :
    GCont p K (fun t => f t - g t) :=
  fun _ h => (hf _ h).sub hp (hg _ h)

protected lemma smul {a : ι → ℝ} (hf : GCont p K f) (ha : ContinuousOn a K) :
    GCont p K (fun t => a t • f t) :=
  fun _ h => (hf _ h).smul hp (ha _ h)

protected lemma sum {f : κ → ι → E} {s : Finset κ} (h : ∀ j ∈ s, GCont p K (f j)) :
    GCont p K (fun t => ∑ j ∈ s, f j t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact GCont.zero hp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h _ (Finset.mem_insert_self ..)).add hp
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma prod {g : ι → F} (hq : q.Valid) (hf : GCont p K f) (hg : GCont q K g) :
    GCont (p.prod q) K (fun t => (f t, g t)) :=
  fun _ h => (hf _ h).prod hp hq (hg _ h)

end GCont
end

/-! ## Scale of cylinder gauges -/

/-- Cylinder regularity gauges for fields and products of fields. -/
class CdScale (E : Type) [AddCommGroup E] [Module ℝ E] where
  cd : ℕ → Gauge E
  cd_valid {n : ℕ} : (cd n).Valid
  cd_sep {n : ℕ} : (cd n).Separated
  cd_lower {k n : ℕ} {x : E} {s : ℝ} : k ≤ n → cd n x s → cd k x s

export CdScale (cd cd_valid cd_sep cd_lower)

instance scaleField {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    CdScale (V 4 → E) where
  cd := cdGauge
  cd_valid := cdGauge_valid _
  cd_sep h := cdGauge_separated _ h
  cd_lower h hx := CdBall.lower hx h

section

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [CdScale E]
  [AddCommGroup F] [Module ℝ F] [CdScale F]

instance scaleProd : CdScale (E × F) where
  cd n := (cd n).prod (cd n)
  cd_valid := cd_valid.prod cd_valid
  cd_sep h := Prod.ext (cd_sep h.1) (cd_sep h.2)
  cd_lower h hx := ⟨cd_lower h hx.1, cd_lower h hx.2⟩

instance scaleTwo : CdScale (Fin 2 → E) where
  cd n := two (cd n)
  cd_valid := two_valid cd_valid
  cd_sep h := funext fun i => cd_sep (h i)
  cd_lower h hx i := cd_lower h (hx i)

section

variable {k n : ℕ} {x : E} {ι : Type*} {f : ι → E} {l : Filter ι}

lemma cd_mem_lower (h : k ≤ n) (hx : (cd n).mem x) : (cd k).mem x :=
  ⟨_, cd_lower h hx.choose_spec⟩

lemma cd_mem_prod {x : E × F} :
    (cd n).mem x ↔ (cd n).mem x.1 ∧ (cd n).mem x.2 :=
  ⟨fun h => ⟨mem_fst h, mem_snd h⟩, fun h => mem_prod cd_valid cd_valid h.1 h.2⟩

lemma cd_mem_two {x : Fin 2 → E} :
    (cd n).mem x ↔ ∀ i, (cd n).mem (x i) :=
  mem_two_iff cd_valid

lemma GTends.lower (hx : GTends (cd n) f l x) (h : k ≤ n) :
    GTends (cd k) f l x :=
  ⟨cd_mem_lower h hx.mem,
   fun ε he => (hx.tendsto ε he).mono fun _ => cd_lower h⟩

lemma cd_tends_prod {f : ι → E × F} {x : E × F} :
    GTends (cd n) f l x ↔
    GTends (cd n) (fun i => (f i).1) l x.1 ∧ GTends (cd n) (fun i => (f i).2) l x.2 :=
  ⟨fun h => ⟨h.fst, h.snd⟩, fun h => h.1.prod cd_valid cd_valid h.2⟩

lemma GCont.lower [TopologicalSpace ι] {K : Set ι} (hx : GCont (cd n) K f) (h : k ≤ n) :
    GCont (cd k) K f :=
  fun _ e => (hx _ e).lower h

end

lemma cd_ok {n : Hy ℕ} : EvValid (cd (E := E) n) := .of_forall cd_valid

/-- Cylinder regularity through all standard orders. -/
def Slick (x : Hy E) : Prop := ∀ n : ℕ, Ev ((cd n).mem x)

/-- Family continuity through all standard orders. -/
def SlickOn {ι : Type} [TopologicalSpace ι] (K : Hy (Set ι)) (f : Hy (ι → E)) : Prop :=
  ∀ n : ℕ, Ev (GCont (cd n) K f)

namespace Slick

variable {x y : Hy E}

protected lemma zero : Slick (E := E) 0 := fun _ => .of_forall cd_valid.zero_mem

protected lemma add (hx : Slick x) (hy : Slick y) : Slick (x + y) :=
  fun n => filter_all _ => cd_valid.add_mem ¡(hx n) ¡(hy n)

protected lemma neg (hx : Slick x) : Slick (-x) :=
  fun n => filter_all _ => cd_valid.neg_mem ¡(hx n)

protected lemma sub (hx : Slick x) (hy : Slick y) : Slick (x - y) :=
  fun n => filter_all _ => cd_valid.sub_mem ¡(hx n) ¡(hy n)

protected lemma smul (hx : Slick x) (a : Hy ℝ) : Slick (a • x) :=
  fun n => filter_all _ => cd_valid.smul_mem a ¡(hx n)

lemma congr (hx : Slick x) (h : Ev (x = y)) : Slick y :=
  fun n => filter_all _ => show (cd n).mem y from ¡h ▸ ¡(hx n)

lemma fst {x : Hy (E × F)} (hx : Slick x) : Slick x.1 :=
  fun n => filter_all _ => (cd_mem_prod.mp ¡(hx n)).1

lemma snd {x : Hy (E × F)} (hx : Slick x) : Slick x.2 :=
  fun n => filter_all _ => (cd_mem_prod.mp ¡(hx n)).2

lemma prod {y : Hy F} (hx : Slick x) (hy : Slick y) : Slick (x, y) :=
  fun n => filter_all _ => cd_mem_prod.mpr ⟨¡(hx n), ¡(hy n)⟩

lemma sheet {x : Hy (Fin 2 → E)} (hx : Slick x) (i : Hy (Fin 2)) : Slick (x i) :=
  fun n => filter_all _ => cd_mem_two.mp ¡(hx n) _

end Slick

lemma slick_two {x : Hy (Fin 2 → E)} :
    Slick x ↔ ∀ i : Fin 2, Slick (x i) :=
  ⟨fun h i => h.sheet i, fun h n => by
    have m : Ev (∀ i, (cd n).mem (x i)) :=
      eventually_all.mpr fun i => h i n
    exact m.mono fun h => cd_mem_two.mpr h⟩

namespace SlickOn

variable {ι κ : Type} [TopologicalSpace ι] [TopologicalSpace κ]
    {K : Hy (Set ι)} {f g : Hy (ι → E)}

lemma slick {t : Hy ι} (hf : SlickOn K f) (ht : Ev (t ∈ K)) : Slick (f t) :=
  fun n => filter_all _ => ((¡(hf n)) t ¡ht).mem

lemma const {x : Hy E} (hx : Slick x) : SlickOn K (fun _ => x) :=
  fun n => filter_all _ => GCont.const cd_valid ¡(hx n)

protected lemma zero : SlickOn (E := E) K 0 := const Slick.zero

protected lemma add (hf : SlickOn K f) (hg : SlickOn K g) :
    SlickOn K (fun t => f t + g t) :=
  fun n => filter_all _ => (¡(hf n)).add cd_valid ¡(hg n)

protected lemma neg (hf : SlickOn K f) : SlickOn K (fun t => -f t) :=
  fun n => filter_all _ => (¡(hf n)).neg cd_valid

protected lemma sub (hf : SlickOn K f) (hg : SlickOn K g) :
    SlickOn K (fun t => f t - g t) :=
  fun n => filter_all _ => (¡(hf n)).sub cd_valid ¡(hg n)

protected lemma smul {a : Hy (ι → ℝ)} (hf : SlickOn K f) (ha : Ev (ContinuousOn a K)) :
    SlickOn K (fun t => a t • f t) :=
  fun n => filter_all _ => (¡(hf n)).smul cd_valid ¡ha

lemma const_smul (hf : SlickOn K f) (a : Hy ℝ) : SlickOn K (fun t => a • f t) :=
  hf.smul (.of_forall continuousOn_const)

lemma congr (hf : SlickOn K f) (e : Ev (EqOn f g K)) : SlickOn K g :=
  fun n => filter_all _ => (¡(hf n)).congr ¡e

lemma comp {k : Hy (κ → ι)} {L : Hy (Set κ)} (hf : SlickOn K f)
    (hc : Ev (ContinuousOn k L)) (hm : Ev (MapsTo k L K)) :
    SlickOn L (f ∘ k) :=
  fun n => filter_all _ => (¡(hf n)).comp ¡hc ¡hm

lemma fst {f : Hy (ι → E × F)} (hf : SlickOn K f) : SlickOn K (fun t => (f t).1) :=
  fun n => filter_all _ => (¡(hf n)).fst

lemma snd {f : Hy (ι → E × F)} (hf : SlickOn K f) : SlickOn K (fun t => (f t).2) :=
  fun n => filter_all _ => (¡(hf n)).snd

lemma prod {g : Hy (ι → F)} (hf : SlickOn K f) (hg : SlickOn K g) :
    SlickOn K (fun t => (f t, g t)) :=
  fun n => filter_all _ => (¡(hf n)).prod cd_valid cd_valid ¡(hg n)

end SlickOn

end

/-! ## Fields -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

section

variable {n : ℕ} {f : V 4 → E} {ι : Type} {l : Filter ι} {g : ι → V 4 → E}

lemma regular (hf : (cd n).mem f) : IsCd n f :=
  CdBall.isCd hf.choose_spec

lemma GTends.isCd (hf : GTends (cd n) g l f) : IsCd n f :=
  regular hf.mem

lemma GTends.localC (hf : GTends (cd n) g l f) : TendsCOn n l g f Cyl.X :=
  of_cdGauge_tendsto hf.isCd hf.tendsto

lemma GTends.eval (hf : GTends (cd n) g l f) (x : V 4) :
    Tendsto (fun i => g i x) l (𝓝 (f x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hf.tendsto _ (half_pos hε)] with i h
  rw [dist_eq_norm]
  exact (CdBall.eval h x).trans_lt (half_lt_self hε)

variable [TopologicalSpace ι] {K : Set ι} {p : ℕ}

lemma GCont.tracks (hg : GCont (cd n) K g) : Tracks n K g :=
  fun _ h => (hg _ h).localC

lemma gcont_of_tracks (hg : Tracks n K g) (hp : 0 < p)
    (he : ∀ t ∈ K, Echo p (g t)) (hz : ∀ t ∈ K, g t 0 = 0) : GCont (cd n) K g := by
  intro t ht
  have h : IsCd n (g t) :=
    ⟨hz t ht, fun hx => (hg t ht _ hx).contDiffAt⟩
  exact ⟨(he t ht).cd_mem hp h,
    (cdGauge_tendsto_iff_echo hp
      (eventually_mem_nhdsWithin.mono fun _ h => ⟨hz _ h, he _ h⟩)
      h (he t ht)).mpr (hg t ht)⟩

end

variable {p : Hy ℕ} {f : Hy (V 4 → E)}

lemma Slick.isCd (hf : Slick f) (n : ℕ) : Ev (IsCd n f) :=
  filter_all _ => regular ¡(hf n)

lemma Slick.at_zero (hf : Slick f) : Ev (f 0 = 0) :=
  filter_all _ => (¡(hf.isCd 0)).at_zero

lemma Slick.recenter (hf : Slick f) (j : Hy ℤ) : Slick (recenter j f) :=
  fun n => (hf n).mono fun h => ⟨_, CdBall.recenter h.choose_spec j⟩

lemma Slick.rpd (hf : Slick f) (i : Hy (Fin 4)) : Slick (rpd i f) := by
  intro n
  obtain ⟨_, _, h⟩ := exists_cd_rpd_bound (n := 4) (E := E) n
  exact (hf (n+1)).mono fun e => ⟨_, h _ _ _ e.choose_spec⟩

section

variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {g : Hy (V 4 → F)}

lemma Slick.clm (hf : Slick f) (L : E →L[ℝ] F) : Slick (L ∘ f) :=
  fun n => (hf n).mono fun e => ⟨_, CdBall.clm_comp e.choose_spec L⟩

lemma Slick.bilinear (hf : Slick f) (hg : Slick g) (B : E →L[ℝ] F →L[ℝ] G) :
    Slick (fun x => B (f x) (g x)) :=
  fun n => filter_all _ =>
    ⟨_, CdBall.bilinear B (¡(hf n)).choose_spec (¡(hg n)).choose_spec⟩

end

lemma slick_echo (hp : Ev (0 < p)) (he : Ev (Echo p f))
    (hf : ∀ n : ℕ, Ev (IsCd n f)) : Slick f :=
  fun n => filter_all _ => (¡he).cd_mem ¡hp ¡(hf n)

lemma slick_twists {z : Hy Circle} {f : Hy (Fin 2 → V 4 → E)}
    (hp : Ev (0 < p)) (he : Ev (Twists p z f))
    (hf : ∀ n : ℕ, Ev (∀ i, IsCd n (f i))) : Slick f :=
  fun n => filter_all _ => cd_mem_two.mpr ((¡he).cd_mem ¡hp ¡(hf n))

variable {ι : Type} [TopologicalSpace ι] {g : Hy (ι → V 4 → E)} {K : Hy (Set ι)}

lemma SlickOn.tracks (hg : SlickOn K g) (n : ℕ) : Ev (Tracks n K g) :=
  filter_all _ => (¡(hg n)).tracks

lemma slickOn_of_tracks (hg : ∀ n, Ev (Tracks n K g)) (hp : Ev (0 < p))
    (he : Ev (∀ t ∈ K, Echo p (g t))) (hz : Ev (∀ t ∈ K, g t 0 = 0)) :
    SlickOn K g :=
  fun n => filter_all _ => gcont_of_tracks ¡(hg n) ¡hp ¡he ¡hz

end

/-! ## Asymptotic bounds -/

section

variable {E F : Type} {p : Hy (Gauge E)} {q : Hy (Gauge F)}
  {R : Hy ℝ → Hy ℝ → Prop} {s : Hy ℝ}

lemma sheet_bound {x : Hy (Fin 2 → E)} (h : GBound R (two p) x s) (i : Hy (Fin 2)) :
    GBound R p (x i) s :=
  h.map (.of_forall fun _ e => e _)

variable [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

lemma prod_ok (hp : EvValid p) (hq : EvValid q) : EvValid (p.prod q) :=
  filter_all _ => (¡hp).prod ¡hq

lemma two_ok (hp : EvValid p) : EvValid (two p) :=
  filter_all _ => two_valid ¡hp

variable {B : Budget} [hr : GRel R B]
include hr

lemma two_iff {x : Hy (Fin 2 → E)} (hp : EvValid p) :
    GBound R (two p) x s ↔ ∀ i : Fin 2, GBound R p (x i) s := by
  refine ⟨fun h i => sheet_bound h i, fun h => ?_⟩
  have h' := (hp.prod_iff hp (z := (x 0, x 1))).mpr ⟨h 0, h 1⟩
  refine h'.map (.of_forall ?_)
  intros _ a e
  show ∀ i, p (x i) a
  exact Fin.forall_fin_two.mpr ⟨e.1, e.2⟩

variable [CdScale E] [CdScale F] {n : Hy ℕ}

lemma cd_prod_iff {x : Hy (E × F)} :
    GBound R (cd n) x s ↔ GBound R (cd n) x.1 s ∧ GBound R (cd n) x.2 s :=
  cd_ok.prod_iff cd_ok

lemma cd_two_iff {x : Hy (Fin 2 → E)} :
    GBound R (cd n) x s ↔ ∀ i : Fin 2, GBound R (cd n) (x i) s :=
  two_iff cd_ok

end

section

variable {g : Hy Tensor} {w : Hy (ℝ → ℝ)}

lemma control_ok : EvValid (controlG g w) := .of_forall control_valid
lemma force_ok : EvValid (forceG g w) := .of_forall force_valid

variable {R : Hy ℝ → Hy ℝ → Prop} {s : Hy ℝ} {B : Budget} [hr : GRel R B]
include hr

lemma control_iff {x : Hy Pack} :
    GBound R (controlG g w) x s ↔
    GBound R (Spaces.X (met g) w) x.1 s ∧
    GBound R (H (-1/2) w) x.2.1 s ∧
    GBound R (H (-1/2) w) x.2.2 s :=
  (x_ok.prod_iff (prod_ok h_ok h_ok)).trans
    (and_congr_right' (h_ok.prod_iff h_ok))

lemma force_iff {x : Hy Force} :
    GBound R (forceG g w) x s ↔
    GBound R (Y (met g) w) x.1 s ∧
    GBound R (H (-3/2) w) x.2 s :=
  y_ok.prod_iff h_ok

variable {w' : Hy (ℝ → ℝ)} {d : Hy ℝ}

lemma control_weight {x : Hy Pack} (h : GBound R (controlG g w) x s)
    (hw : ∀ k : Hy ℝ, Ev (1 ≤ k) → w' k ≲[B] d * w k) :
    GBound R (controlG g w') x (d*s) :=
  let ⟨h₁, h₂, h₃⟩ := control_iff.mp h
  control_iff.mpr ⟨h₁.xWeight hw, h₂.hWeight hw, h₃.hWeight hw⟩

lemma force_weight {x : Hy Force} (h : GBound R (forceG g w) x s)
    (hw : ∀ k : Hy ℝ, Ev (1 ≤ k) → w' k ≲[B] d * w k) :
    GBound R (forceG g w') x (d*s) :=
  let ⟨h₁, h₂⟩ := force_iff.mp h
  force_iff.mpr ⟨h₁.yWeight hw, h₂.hWeight hw⟩

lemma control_mono {x : Hy Pack} (h : GBound R (controlG g w) x s)
    (hw : ∀ k : Hy ℝ, Ev (1 ≤ k) → w' k ≲[B] w k) :
    GBound R (controlG g w') x s :=
  let ⟨h₁, h₂, h₃⟩ := control_iff.mp h
  control_iff.mpr ⟨h₁.xMono hw, h₂.hMono hw, h₃.hMono hw⟩

lemma force_mono {x : Hy Force} (h : GBound R (forceG g w) x s)
    (hw : ∀ k : Hy ℝ, Ev (1 ≤ k) → w' k ≲[B] w k) :
    GBound R (forceG g w') x s :=
  let ⟨h₁, h₂⟩ := force_iff.mp h
  force_iff.mpr ⟨h₁.yMono hw, h₂.hMono hw⟩

end

/-! ## Layers and collars -/

open MeasureTheory SmoothBranching.Gauge

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A scaled jet density, with derivatives all charged at the same rate. -/
def density (n : ℕ) (δ : ℝ) (f : V 4 → E) (x : V 4) : ℝ :=
  jnorm n (fun y => f (x + δ • y)) 0

variable [Zoom] [Depth]

def ThinJet (f : Hy (V 4 → E)) (σ : Hy ℝ) : Prop :=
  ∀ (n : ℕ) (j : Hy ℤ) (x : Hy (V 4)), Ev (x ∈ ringSet) →
    density n r (recenter j f) x ≲[poly] σ

/-- Sup bound and local average bound on scaled jets. Use with sufficient
regularity separately (usually `Slick`). -/
structure Layer (f : Hy (V 4 → E)) (σ : Hy ℝ) : Prop where
  sup : ThinJet f σ
  mass (n : ℕ) (j : Hy ℤ) (x : Hy (V 4)) (l : Hy ℝ) :
    Ev (l ∈ Icc r 1) →
    density n r (recenter j f)
      ≲g[poly, L1 (volume.restrict (ringSet ∩ Metric.closedBall x l))] σ*r*l^3

/-- Collar bounds relative to a macroscopic station. Use `Cap α x.2.1` separately. -/
structure Collar (α : Hy ℝ) (g : Hy Tensor) (x : Hy Pack) (σ : Hy ℝ) : Prop where
  stress : Layer (x.2.1 - grav g) σ
  ext : ∃ h : Hy Tensor, Slick h ∧
    Ev (∀ y, y ≠ 0 → α ≤ lat y → x.1 =ᶠ[𝓝 y] g + h) ∧
    ThinJet h (σ*r) ∧ ∀ i : Fin 4, Layer (rpd i h) σ

end

/-! ### Basic concentration bound -/

def discVol (x : V 4) (l : ℝ) : Measure (V 4) :=
  volume.restrict (ringSet ∩ Metric.closedBall x l)

lemma disc_finite (x : V 4) (l : ℝ) : IsFiniteMeasure (discVol x l) :=
  ⟨by
    rw [discVol, Measure.restrict_apply_univ]
    exact (measure_mono inter_subset_right).trans_lt measure_closedBall_lt_top⟩

lemma disc_ae (x : V 4) (l : ℝ) : ∀ᵐ y ∂discVol x l, y ∈ ringSet := by
  have hm : MeasurableSet ringSet := continuous_rad.measurable measurableSet_Icc
  exact (ae_restrict_mem (hm.inter measurableSet_closedBall)).mono fun _ h => h.1

lemma disc_measure (x : V 4) {l : ℝ} (hl : 0 ≤ l) :
    (discVol x l).real univ ≤ (2*l)^4 := by
  rw [discVol, measureReal_restrict_apply_univ]
  refine (measureReal_mono inter_subset_right measure_closedBall_lt_top.ne).trans ?_
  simp [measureReal_def, Real.volume_pi_closedBall x hl,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (2*l)^4)]

lemma ann_ne_zero {x : V 4} (hx : x ∈ ringSet) : x ≠ 0 := by
  rintro rfl
  have : (1 : ℝ) / 128 ≤ rad (0 : V 4) := hx.1
  norm_num at this

section

variable [Zoom] [Depth]

/-- Layer size on one recentered annulus; no derivatives. -/
structure Film (f : Hy (V 4 → ℝ)) (σ : Hy ℝ) : Prop where
  sup (x : Hy (V 4)) : Ev (x ∈ ringSet) → f x ≲[poly] σ
  mass (x : Hy (V 4)) (l : Hy ℝ) :
    Ev (l ∈ Icc r 1) → f ≲g[poly, L1 (discVol x l)] σ*r*l^3

namespace Film

variable {f g : Hy (V 4 → ℝ)} {σ τ : Hy ℝ}

lemma trans (hf : Film f σ) (h : σ ≲[poly] τ) : Film f τ where
  sup _ hx := (hf.sup _ hx).trans h
  mass _ _ hl := (hf.mass _ _ hl).trans ((h.mul (.refl _)).mul (.refl _))

lemma scale (hf : Film f σ)
    (hg : ∀ x : Hy (V 4), Ev (x ∈ ringSet) → g x ≲[poly] τ * f x) :
    Film g (τ*σ) where
  sup x hx := (hg x hx).trans ((Budget.Bound.refl τ).mul (hf.sup _ hx))
  mass x l hl := by
    simpa only [mul_assoc] using (hf.mass x l hl).lscaleOn (s := τ) (g := g)
      (· ∈ ringSet) (.of_forall (disc_ae x l)) (fun y hy => by ugrow [hg y hy])

lemma dom (hf : Film f σ)
    (hg : ∀ x : Hy (V 4), Ev (x ∈ ringSet) → g x ≲[poly] f x) :
    Film g σ := by
  simpa only [one_mul] using hf.scale (τ := 1) (g := g) (by simpa only [one_mul])

protected lemma add (hf : Film f σ) (hg : Film g σ) : Film (fun x => f x + g x) σ where
  sup _ hx := GRel.add (hf.sup _ hx) (hg.sup _ hx)
  mass _ _ hl := (hf.mass _ _ hl).ladd (hg.mass _ _ hl)

protected lemma zero : Film (fun _ => 0) σ where
  sup _ _ := GRel.zero
  mass _ _ _ := GBound.lzero

omit [Depth] in
lemma crude (hf : ∀ y : Hy (V 4), Ev (y ∈ ringSet) → f y ≲[poly] σ)
    (x : Hy (V 4)) (l : Hy ℝ) (hl : Ev (0 ≤ l)) :
    f ≲g[poly, L1 (discVol x l)] σ*l^4 := by
  refine (GBound.lboundOn (p := .one) (r := σ)
    (.of_forall (disc_finite x l)) (· ∈ ringSet) (.of_forall (disc_ae x l))
    (fun y hy => by ugrow [hf y hy])).trans ?_
  have h : Ev (0 ≤ (discVol x l).real univ ∧ (discVol x l).real univ ≤ (2*l)^4) :=
    filter_all _ => ⟨measureReal_nonneg, disc_measure _ ¡hl⟩
  show σ * (discVol x l).real univ ≲[poly] σ*l^4
  ugrow [h]

lemma of_small [Early] [Slow]
    (hf : ∀ x : Hy (V 4), Ev (x ∈ ringSet) → f x ≲[poly] σ*r) :
    Film f σ where
  sup x hx := (hf _ hx).trans (by ugrow [r_pos, r_lt])
  mass x l hl := by
    have hp : Ev (0 ≤ l ∧ l ≤ 1) :=
      filter_all _ => ⟨(¡(r_pos)).le.trans (¡hl).1, (¡hl).2⟩
    exact (crude hf x l (hp.mono And.left)).trans (by ugrow [hp])

end Film

end

/-! ### Density operations -/

section

variable {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma density_nonneg (n : ℕ) (δ : ℝ) (f : V 4 → E) (x : V 4) :
    0 ≤ density n δ f x := jnorm_nonneg ..

lemma density_cd {f : V 4 → E} {n : ℕ} (hf : IsCd n f)
    (δ : ℝ) (j : ℤ) {x : V 4} (hx : x ∈ ringSet) :
    ContDiffAt ℝ n (fun y => recenter j f (x + δ • y)) 0 :=
  ((hf.recenter j).contDiffAt (by simpa using ann_ne_zero hx : x + δ • 0 ≠ 0)).comp 0
    (contDiffAt_const.add (contDiffAt_id.const_smul δ))

lemma density_le {δ : ℝ} (hδ : |δ| ≤ 1) {n : ℕ} {f : V 4 → E} {x : V 4}
    (hf : ContDiffAt ℝ n f x) : density n δ f x ≤ jnorm n f x := by
  let L := δ • ContinuousLinearMap.id ℝ (V 4)
  have hL : ‖L‖ ≤ 1 := by simpa [L, norm_smul] using hδ
  have hd : ContDiffAt ℝ n (fun y => f (x + y)) (L 0) :=
    (show ContDiffAt ℝ n f (x + L 0) by simpa using hf).comp _
      (contDiffAt_const.add contDiffAt_id)
  apply (jnorm_comp_clm L hd).trans
  rw [max_eq_left hL, one_pow, one_mul, map_zero, jnorm_comp_add_left, add_zero]

lemma density_ann {δ : ℝ} (hδ : |δ| ≤ 1) {n : ℕ} {f : V 4 → E} {a : ℝ}
    (hf : CdBall n f a) {x : V 4} (hx : x ∈ ringSet) :
    density n δ f x ≤ 128 ^ n * a := by
  have hz := ann_ne_zero hx
  have hr : (rad x)⁻¹ ≤ 128 := by
    simpa using one_div_le_one_div_of_le (by norm_num) hx.1
  apply (density_le hδ (hf.isCd.contDiffAt hz)).trans
  apply (jnorm_le_cnorm hf.isCd hz).trans
  exact mul_le_mul (pow_le_pow_left₀ (le_max_of_le_left zero_le_one)
    (max_le (by norm_num) hr) _) (hf.bound hz) (cnorm_nonneg ..) (by positivity)

lemma density_neg (n : ℕ) (δ : ℝ) (f : V 4 → E) (x : V 4) :
    density n δ (-f) x = density n δ f x :=
  jnorm_neg (f := fun y => f (x + δ • y))

variable [Zoom] [Depth] {f f' : Hy (V 4 → E)} {g : Hy (V 4 → F)} {σ τ : Hy ℝ}

-- Growth of density under pointwise operations; need only regularity,
-- not uniform membership, here.

section

variable {x : Hy (V 4)} (n : ℕ) (j : Hy ℤ) (hx : Ev (x ∈ ringSet))

include hx

lemma density_add (hf : Ev (IsCd n f)) (hg : Ev (IsCd n f')) :
    density n r (recenter j (f + f')) x ≲[poly]
      density n r (recenter j f) x + density n r (recenter j f') x :=
  poly.of_bound (Bound.of_le (.of_forall (density_nonneg ..)) (
    filter_all _ => jnorm_add (density_cd ¡hf r j ¡hx) (density_cd ¡hg r j ¡hx)))

lemma density_clm (L : E →L[ℝ] F) (hf : Ev (IsCd n f)) :
    density n r (recenter j (L ∘ f)) x ≲[poly] density n r (recenter j f) x := by
  have h : density n r (recenter j (L ∘ f)) x ≲ ‖L‖ * density n r (recenter j f) x :=
    Bound.of_le (.of_forall (density_nonneg ..)) (
      filter_all _ => jnorm_clm_comp L (density_cd ¡hf r j ¡hx))
  exact poly.of_bound (h.trans (.const_mul _ .rfl))

lemma density_smul (a : Hy ℝ) (hf : Ev (IsCd n f)) :
    density n r (recenter j (a • f)) x ≲[poly] a * density n r (recenter j f) x := by
  have h : Ev (density n r (recenter j (a • f)) x = ‖a‖ * density n r (recenter j f) x) :=
    filter_all _ => jnorm_const_smul a (density_cd ¡hf r j ¡hx)
  ugrow [h]

lemma density_bilinear (B : E →L[ℝ] F →L[ℝ] G)
    (hf : Ev (IsCd n f)) (hg : Ev (IsCd n g)) :
    density n r (recenter j (fun y => B (f y) (g y))) x ≲[poly]
      density n r (recenter j f) x * density n r (recenter j g) x := by
  have h : density n r (recenter j (fun y => B (f y) (g y))) x ≲
      ‖B‖ * (2 ^ n * density n r (recenter j f) x * density n r (recenter j g) x) :=
    Bound.of_le (.of_forall (density_nonneg ..)) (
      filter_all _ => jnorm_bilinear B (density_cd ¡hf r j ¡hx) (density_cd ¡hg r j ¡hx))
  ugrow [h]

end

lemma ThinJet.trans (hf : ThinJet f σ) (h : σ ≲[poly] τ) : ThinJet f τ :=
  fun _ _ _ hx => (hf _ _ _ hx).trans h

lemma ThinJet.add (hf : ThinJet f σ) (hg : ThinJet f' σ)
    (sf : Slick f) (sg : Slick f') : ThinJet (f + f') σ :=
  fun n j _ hx => (density_add n j hx (sf.isCd _) (sg.isCd _)).trans
    (GRel.add (hf _ _ _ hx) (hg _ _ _ hx))

lemma ThinJet.bilinear (hf : ThinJet f σ) (hg : ThinJet g τ)
    (sf : Slick f) (sg : Slick g) (B : E →L[ℝ] F →L[ℝ] G) :
    ThinJet (fun x => B (f x) (g x)) (σ*τ) :=
  fun n j _ hx => (density_bilinear n j hx B (sf.isCd _) (sg.isCd _)).trans
    ((hf _ _ _ hx).mul (hg _ _ _ hx))

lemma ThinJet.of_cd [Early] [Slow] (h : ∀ n : ℕ, f ≲g[poly, cd n] σ) :
    ThinJet f σ := by
  intro n j x hx
  obtain ⟨a, ha, h⟩ := h n
  have hr : Ev (|r| ≤ 1) := by ugrow [r_pos, r_lt]
  have g : density n r (recenter j f) x ≲ 128 ^ n * a :=
    Bound.of_le (.of_forall (density_nonneg ..))
      (filter_all _ => density_ann ¡hr (CdBall.recenter ¡ha _) ¡hx)
  exact (poly.of_bound (g.trans (.const_mul _ .rfl))).trans h

namespace Layer

lemma film (hf : Layer f σ) (n : ℕ) (j : Hy ℤ) :
    Film (density n r (recenter j f)) σ :=
  ⟨hf.sup n j, hf.mass n j⟩

lemma of_film (h : ∀ (n : ℕ) (j : Hy ℤ), Film (density n r (recenter j f)) σ) :
    Layer f σ :=
  ⟨fun n j => (h n j).sup, fun n j => (h n j).mass⟩

lemma integral (hf : Layer f σ) (n : ℕ) (j : Hy ℤ) (x : Hy (V 4)) (l : Hy ℝ)
    (hl : Ev (l ∈ Icc r 1)) :
    (∫ y in ringSet ∩ Metric.closedBall x l, density n r (recenter j f) y)
      ≲[poly] σ*r*l^3 :=
  (hf.mass n j x l hl).lintegral_real

lemma trans (hf : Layer f σ) (h : σ ≲[poly] τ) : Layer f τ :=
  of_film fun n j => (hf.film n j).trans h

lemma of_small [Early] [Slow] (hf : ThinJet f (σ*r)) : Layer f σ :=
  of_film fun n j => Film.of_small (hf n j)

protected lemma add (hf : Layer f σ) (hg : Layer f' σ)
    (sf : Slick f) (sg : Slick f') : Layer (f + f') σ :=
  of_film fun n j => ((hf.film n j).add (hg.film n j)).dom
    fun _ hx => density_add n j hx (sf.isCd _) (sg.isCd _)

protected lemma neg (hf : Layer f σ) : Layer (-f) σ :=
  of_film fun n j => (hf.film n j).dom fun _ _ => by
    simp only [map_neg, density_neg]
    exact .refl _

protected lemma sub (hf : Layer f σ) (hg : Layer f' σ)
    (sf : Slick f) (sg : Slick f') : Layer (f - f') σ := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg sf sg.neg

lemma clm (hf : Layer f σ) (sf : Slick f) (L : E →L[ℝ] F) :
    Layer (L ∘ f) σ :=
  of_film fun n j => (hf.film n j).dom fun _ hx =>
    density_clm n j hx L (sf.isCd _)

protected lemma smul (hf : Layer f σ) (sf : Slick f) (a : Hy ℝ) :
    Layer (a • f) (a*σ) :=
  of_film fun n j => (hf.film n j).scale fun _ hx =>
    density_smul n j hx a (sf.isCd _)

/-- Layer in the second input. -/
lemma bilinear (hg : Layer g τ) (hf : ThinJet f σ)
    (sf : Slick f) (sg : Slick g) (B : E →L[ℝ] F →L[ℝ] G) :
    Layer (fun x => B (f x) (g x)) (σ*τ) :=
  of_film fun n j => (hg.film n j).scale fun _ hx =>
    (density_bilinear n j hx B (sf.isCd _) (sg.isCd _)).trans ((hf _ _ _ hx).mul (.refl _))

protected lemma zero : Layer (E := E) 0 σ :=
  of_film fun n j => Film.zero.dom fun x _ =>
    poly.of_bound (Bound.of_abs_le (.of_forall (le_of_eq (congrArg abs (show
      density n r (recenter j (0 : V 4 → E)) x = 0 from jnorm_zero_fun)))))

end Layer

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Solve
