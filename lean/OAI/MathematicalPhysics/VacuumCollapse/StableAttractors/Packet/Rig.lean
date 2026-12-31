module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Pad
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes

/-!
# Rigs: posed lines and Picard solver

* Quantities on patches that plot along parameter lines (`Rig.Bold`).
  The patches may be independently posed along the line.
* Natural symbols (`Pen`): preserve this structure.
  Thus close to translation-invariant and homogeneous, along with
  growth and analyticity properties (`Pen.regular`).
* Solving equations in natural symbols (`Picard`):
  combination of grading and `Pad` solver.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open scoped Dominance EvRW Price

open Filter Topology

/-! ## Patch pads -/

open ER PS
open scoped Matrix.Norms.Elementwise

variable {S : Scope}

namespace Scope

def width (S : Scope) : ℝ := |S.r| + 1
lemma width_pos (S : Scope) : 0 < S.width := by unfold width; positivity
def zoom (S : Scope) : Scale := S.K.power S.width S.width_pos

lemma powers_zoom (S : Scope) : S.K.Powers S.width S.zoom :=
  S.K.powers S.width S.width_pos

end Scope

namespace Patch

variable (P : Patch S)

lemma near_thick (x y : ℋ (X 4)) (hx : P.near x)
    (h : S.K.Bd (-S.width) (y - x)) : P.near y := by
  have h' := h.mono (by unfold Scope.width; price [P.pos] : -S.width ≤ -0.02 * S.r)
  unfold near at *
  simpa only [sub_add_sub_cancel] using h'.add hx

lemma box_thick (x y : ℋ Z4) (hx : P.box x)
    (h : S.K.Bd (-S.width) (y - x)) : P.box y := by
  refine ⟨P.near_thick x.1 y.1 hx.1 ?_, ?_⟩
  · change S.K.Bd _ (y - x).1
    dominance
  · have h₁ : S.K.Bd (-S.width) (y - x).2 := by dominance
    have h₂ : S.K.Bd (0.93 * S.r) (y.2 - x.2) := h₁.mono (by price [S.width_pos, P.pos])
    simpa only [sub_add_sub_cancel] using h₂.add hx.2

def pad : Pad S.K Z4 (Fin 4 ⊕ Fin 3) :=
  ⟨P.cap, P.box, ⟨_, P.box_thick⟩⟩

def mat : Pad S.K (X 4) (Fin 4) :=
  ⟨fun _ => P.d, P.near, ⟨_, P.near_thick⟩⟩

lemma width : P.pad.Width S.width where
  thick := P.box_thick
  cap
  | .inl _ => by change P.d ≤ |S.r| + 1; price [P.pos, P.small]
  | .inr _ => by change -P.ℓ ≤ |S.r| + 1; price [P.pos, P.lower]

end Patch

/-! ## Poses

We will want naturality in powers with respect to translating spacetime
and positively scaling frequencies. To save duplication in the symbol
calculus, we prove line bounds allowing the frame to be posed independently
at each point of the line parameter.
-/

structure Pose where
  v : X 4
  rad : ℝ

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {P : Patch S} {m n w q : ℝ}

namespace Pose

def tr (p : Pose) (z : Z4) : Z4 := (z.1 + p.v, p.rad • z.2)
def pull (p : Pose) (w : ℝ) (f : Z4 → E) (z : Z4) : E :=
  (p.rad ^ (-w)) • f (p.tr z)
def inv (p : Pose) : Pose := ⟨-p.v, p.rad⁻¹⟩

structure Nice (S : Scope) (p : ℋ Pose) : Prop where
  pos : Ev (0 < p.rad)
  mag : S.K.Mag 0 p.rad

def lin (p : Pose) : Z4 →L[ℝ] Z4 :=
  (ContinuousLinearMap.fst ℝ _ _).prod (p.rad • ContinuousLinearMap.snd ℝ _ _)

theorem tr_lin (p : Pose) : p.tr = fun z => p.lin z + (p.v, 0) := by
  funext z
  apply Prod.ext
  · rfl
  · exact (add_zero _).symm

def deg : Fin 4 ⊕ Fin 3 → ℝ := Sum.elim (fun _ => 0) (fun _ => 1)

theorem lin_axis (p : Pose) (i : Fin 4 ⊕ Fin 3) :
    p.lin (axis Z4 i) = p.rad ^ deg i • axis Z4 i := by
  cases i with
  | inl i =>
    simp only [deg, Sum.elim_inl, Real.rpow_zero, one_smul]
    refine Prod.ext rfl ?_
    change p.rad • (0 : X 3) = 0
    simp
  | inr i =>
    simp only [deg, Sum.elim_inr, Real.rpow_one]
    exact Prod.ext (smul_zero _).symm rfl

variable {p : ℋ Pose} {y : ℋ Z4}

theorem Nice.rpow (hp : Nice S p) (w : ℝ) : S.K.Mag 0 (p.rad ^ w) := by
  dominance [hp.pos, hp.mag]

theorem Nice.fits (hp : Nice S p) (c : ℋ (Fin 4 ⊕ Fin 3 → ℝ)) :
    S.K.g.Fits ⊤ p.tr y c c := by
  simp only [tr_lin]
  refine Gauge.Fits.add ?_ (.const _)
  refine .of_linear _ (fun i j => ?_)
  simp only [lin_axis, map_smul, smul_eq_mul]
  by_cases h : j = i
  · subst j
    simp only [Axes.coord_axis, ↓reduceIte, mul_one]
    dominance [hp.rpow (deg i)]
  · simpa [h] using Gauge.Dom.zero

def Nice.act (hp : Nice S p) (P : Patch S) : Patch S :=
  (P.shift p.v).dil hp.mag

theorem Nice.box (hp : Nice S p) (hy : P.box y) :
    (hp.act P).box (p.tr y) := by
  refine ⟨?_, ?_⟩
  · change S.K.Bd _ (y.1 + p.v - (P.z.1 + p.v))
    simpa only [add_sub_add_right_eq_sub] using (show S.K.Bd _ _ from hy.1)
  · change S.K.Bd _ (p.rad • y.2 - p.rad • P.z.2)
    simp only [← smul_sub]
    dominance [hp.mag, hy.2]

variable {f : ℋ (Z4 → E)}

theorem Nice.ok (hp : Nice S p) (h : (hp.act P).pad.OK m f) : P.pad.OK m (p.pull w f) := by
  intro y hy
  change S.K.ASym P.cap m (p.pull w f) y
  have hz : S.K.ASym P.cap m f (p.tr y) := h _ (hp.box hy)
  have hr : S.K.g.Dom (p.rad ^ (-w)) 1 := by dominance [hp.rpow (-w)]
  exact ((Gauge.Sym.const hr).smul (hz.comp (hp.fits _))).mono (by dominance)

theorem pull_inv (p : Pose) (hp : 0 < p.rad) (f : Z4 → E) :
    p.inv.pull w (p.pull w f) = f := by
  funext z
  simp [pull, tr, inv, smul_smul, Real.inv_rpow hp.le,
    (Real.rpow_pos_of_pos hp (-w)).ne', hp.ne']

lemma hasF (p : Pose) (z : Z4) : HasFDerivAt p.tr p.lin z := by
  rw [tr_lin]
  exact p.lin.hasFDerivAt.add_const _

theorem pull_pd (p : Pose) (hp : 0 < p.rad) {f : Z4 → E} {z : Z4}
    (hf : DifferentiableAt ℝ (p.pull w f) z) (i : Fin 4 ⊕ Fin 3) :
    p.pull (w - deg i) (pd i f) z = pd i (p.pull w f) z := by
  have hf : DifferentiableAt ℝ f (p.tr z) := by
    have hz : p.inv.tr (p.tr z) = z := by simp [inv, tr, smul_smul, hp.ne']
    rw [← hz] at hf
    rw [← pull_inv (w := w) p hp f]
    exact (hf.comp _ (p.inv.hasF _).differentiableAt).const_smul _
  have he : HasFDerivAt (p.pull w f)
      ((p.rad ^ (-w)) • ((fderiv ℝ f (p.tr z)).comp p.lin)) z :=
    (hf.hasFDerivAt.comp z (p.hasF z)).const_smul _
  unfold pd
  rw [he.fderiv, smul_apply, ContinuousLinearMap.comp_apply, lin_axis,
    map_smul, smul_smul, ← Real.rpow_add hp, show -w + deg i = -(w - deg i) by ring]
  rfl

def id : Pose := ⟨0, 1⟩
theorem pull_id (w : ℝ) (f : Z4 → E) : id.pull w f = f := by
  funext z; simp [pull, tr, id]

end Pose

/-- A family of poses over line parameter t. -/
structure Rig (P : Patch S) where
  pose : ℋ (ℝ → Pose)
  nice : ∀ t : ℋ ℝ, S.K.Bd 0 t → Pose.Nice S (pose t)

namespace Rig
open scoped Est

variable (R : Rig P)

def act (t : ℋ ℝ) (ht : S.K.Bd 0 t) : Patch S :=
  (R.nice t ht).act P

/-- Line of symbols of weight `w`, growth bound `m`: the line condition
is imposed *after* pulling back each symbol according to the rig. -/
@[estimate a -w -m]
def Bold (w m : ℝ) (a : ℋ (ℝ → Z4 → E)) : Prop :=
  P.pad.Line m (fun t => (R.pose t).pull w (a t))

def id (P : Patch S) : Rig P :=
  ⟨fun _ => Pose.id, fun _ _ =>
    ⟨Ev.all zero_lt_one, by change S.K.Mag 0 (fun [Cur] => (1 : ℝ)); dominance⟩⟩

variable {R}
  {a : ℋ (ℝ → Z4 → E)}

theorem id_iff : (id P).Bold w m a ↔ P.pad.Line m a := by
  simp only [Bold, id, Pose.pull_id]

theorem Bold.line (ha : R.Bold w m a) :
    P.pad.Line m (fun t => (R.pose t).pull w (a t)) := ha

@[est_weaken]
theorem Bold.weaken (ha : R.Bold w m a) (hw : w = q) (hm : m ≤ n) : R.Bold q n a :=
  hw ▸ show R.Bold w n a from ha.line.mono hm

theorem Bold.mono (ha : R.Bold w m a) (hm : m ≤ n) : R.Bold w n a :=
  ha.weaken rfl hm

@[est]
theorem Bold.pd (ha : R.Bold w m a) (i : Fin 4 ⊕ Fin 3) :
    R.Bold (w - Pose.deg i) (m + P.cap i) (fun t => pd i (a t)) := by
  apply (ha.line.pd i).congr
  intro t ht y hy
  have h := ha.line.ok t ht y hy
  evt [h.uc 1 le_top, (R.nice t ht).pos] with hf hp
  exact Pose.pull_pd _ hp (hf.differentiableAt (by simp)) i

theorem Bold.zero : R.Bold w m (fun _ _ => (0 : E)) := by
  unfold Bold Pose.pull
  simp only [smul_zero]
  exact Pad.Line.zero

@[est 10]
theorem Bold.const (c : E) : R.Bold 0 0 (fun _ _ => c) := by
  unfold Bold Pose.pull
  simp only [neg_zero, Real.rpow_zero, one_smul]
  exact (Pad.OK.const (by dominance)).line

variable {u v : ℋ (ℝ → Z4 → E)}

@[est]
theorem Bold.neg (hu : R.Bold w m u) :
    R.Bold w m (fun t x => -u t x) := by
  unfold Bold Pose.pull
  simpa only [Pose.pull, smul_neg] using hu.line.neg

theorem Bold.add (hu : R.Bold w m u) (hv : R.Bold w m v) :
    R.Bold w m (fun t x => u t x + v t x) := by
  unfold Bold Pose.pull
  simpa only [Pose.pull, smul_add] using hu.line.add hv.line

@[est]
theorem Bold.addMax (hu : R.Bold w m u) (hv : R.Bold w n v) :
    R.Bold w (max m n) (fun t x => u t x + v t x) :=
  (hu.mono (le_max_left _ _)).add (hv.mono (le_max_right _ _))

theorem Bold.sub (hu : R.Bold w m u) (hv : R.Bold w m v) :
    R.Bold w m (fun t x => u t x - v t x) := by
  unfold Bold Pose.pull
  simpa only [Pose.pull, smul_sub] using hu.line.sub hv.line

@[est]
theorem Bold.subMax (hu : R.Bold w m u) (hv : R.Bold w n v) :
    R.Bold w (max m n) (fun t x => u t x - v t x) :=
  (hu.mono (le_max_left _ _)).sub (hv.mono (le_max_right _ _))

theorem Bold.prodMk {v : ℋ (ℝ → Z4 → F)}
    (hu : R.Bold w m u) (hv : R.Bold w m v) :
    R.Bold w m (fun t x => (u t x, v t x)) := by
  unfold Bold Pose.pull
  simpa only [Pose.pull, Prod.smul_mk] using hu.line.prodMk hv.line

@[est]
theorem Bold.prodMkMax {v : ℋ (ℝ → Z4 → F)}
    (hu : R.Bold w m u) (hv : R.Bold w n v) :
    R.Bold w (max m n) (fun t x => (u t x, v t x)) :=
  (hu.mono (le_max_left _ _)).prodMk (hv.mono (le_max_right _ _))

@[est]
theorem Bold.clm (hu : R.Bold w m u) (A : E →L[ℝ] F) :
    R.Bold w m (fun t x => A (u t x)) := by
  unfold Bold Pose.pull
  simpa only [Pose.pull, map_smul] using hu.line.clm A

@[est]
theorem Bold.bilinear {v : ℋ (ℝ → Z4 → F)}
    (hu : R.Bold w m u) (hv : R.Bold q n v) (A : E →L[ℝ] F →L[ℝ] G) :
    R.Bold (w + q) (m + n) (fun t x => A (u t x) (v t x)) := by
  apply (hu.line.bilinear hv.line A).congr
  intro t ht y _
  evt [(R.nice t ht).pos] with hp
  unfold Pose.pull
  rw [neg_add, Real.rpow_add hp, map_smul A, smul_apply, map_smul, smul_smul]

@[est]
theorem Bold.smul {u : ℋ (ℝ → Z4 → ℝ)} {v : ℋ (ℝ → Z4 → E)}
    (hu : R.Bold w m u) (hv : R.Bold q n v) :
    R.Bold (w + q) (m + n) (fun t x => u t x • v t x) :=
  hu.bilinear hv (ContinuousLinearMap.lsmul ℝ ℝ)

@[est]
theorem Bold.sum {j : Type} (s : Finset j) {a : j → ℋ (ℝ → Z4 → E)}
    (ha : ∀ i ∈ s, R.Bold w m (a i)) :
    R.Bold w m (fun t z => ∑ i ∈ s, a i t z) := by
  simp only [← Finset.sum_apply]
  exact Finset.sum_induction a _ (fun _ _ => Bold.add) .zero ha

end Rig

/-! ### Admissible input families

* Geometry `g`
* Additional fields (for changes of convention)
* Step (semiclassical parameter) `h`
-/

namespace Rig

variable (R : Rig P)

def Geo (g : ℋ (ℝ → Glass)) : Prop :=
  P.Arc (fun t => (g t).move (R.pose t).v)

def Field (m : ℝ) (f : ℋ (ℝ → X 4 → E)) : Prop :=
  P.mat.Line m (fun t x => f t (x + (R.pose t).v))

def normStep [Cur] (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  (R.pose t).rad⁻¹ * h t

structure Step (m : ℝ) (h : ℋ (ℝ → ℝ)) : Prop where
  bd : ∀ t : ℋ ℝ, S.K.Bd 0 t → S.K.Bd m (h t)
  plot : S.K.Plot .arc (R.normStep h)

variable {R} {g : ℋ (ℝ → Glass)} {f : ℋ (ℝ → X 4 → E)} {h : ℋ (ℝ → ℝ)}

theorem Geo.id_iff : (id P).Geo g ↔ P.Arc g := by
  simp only [Geo, id, Pose.id, Glass.move_zero]

theorem Field.id_iff : (id P).Field m f ↔ P.mat.Line m f := by
  simp only [Field, id, Pose.id, add_zero]

theorem Geo.arc (hg : R.Geo g) : P.Arc (fun t => (g t).move (R.pose t).v) := hg

theorem Geo.fits (hg : R.Geo g) (t : ℋ ℝ) (ht : S.K.Bd 0 t) :
    (R.act t ht).Fits (g t) :=
  (hg.arc.fits t ht).unmove.dil (R.nice t ht).pos (R.nice t ht).mag

theorem Field.line (hf : R.Field m f) : P.mat.Line m (fun t x => f t (x + (R.pose t).v)) := hf

theorem Field.field (hf : R.Field m f) (t : ℋ ℝ) (ht : S.K.Bd 0 t) :
    (R.act t ht).Field m (f t) :=
  Patch.Field.unmove (P := P) (v := (R.pose t).v) (hf.line.ok t ht)

theorem Field.bold (hf : R.Field m f) : R.Bold 0 m (fun t z => f t z.1) := by
  unfold Bold Pose.pull
  simp only [neg_zero, Real.rpow_zero, one_smul]
  exact ⟨fun t ht => Patch.Field.to_sym (P := P) (hf.line.ok t ht),
    fun z hz => hf.line.plot _ hz.1⟩

theorem Field.okMat {f : ℋ (X 4 → E)} (hf : (id P).Field m (fun _ => f)) :
    P.mat.OK m f := (Field.id_iff.mp hf).ok 0 .zero

theorem Field.okPad {f : ℋ (X 4 → E)} (hf : (id P).Field m (fun _ => f)) :
    P.pad.OK m (fun z => f z.1) := (Rig.id_iff.mp hf.bold).ok 0 .zero

theorem Step.norm (hh : R.Step m h) (t : ℋ ℝ) (ht : S.K.Bd 0 t) :
    S.K.Bd m (R.normStep h t) := by
  unfold normStep
  dominance [hh.bd t ht, (R.nice t ht).mag]

theorem Step.bold (hh : R.Step m h) : R.Bold 1 m (fun t _ => h t) := by
  unfold Bold Pose.pull
  simp only [Real.rpow_neg_one]
  exact Pad.Line.scalar hh.norm hh.plot

theorem Step.mono (hh : R.Step m h) (hle : m ≤ n) : R.Step n h :=
  ⟨fun t ht => (hh.bd t ht).mono hle, hh.plot⟩

theorem Step.flat (hbd : ∀ t : ℋ ℝ, S.K.Bd 0 t → S.K.Bd m (h t))
    (hp : S.K.Plot .arc h) : (id P).Step m h where
  bd := hbd
  plot := by
    unfold normStep
    simpa only [id, Pose.id, inv_one, one_mul] using hp

theorem Step.const {x : ℋ ℝ} (hx : S.K.Bd m x) : (id P).Step m (fun _ => x) :=
  Step.flat (fun _ _ => hx) (.const ⟨_, hx⟩)

theorem Step.linear {x : ℋ ℝ} (hx : S.K.Bd m x) :
    (id P).Step m (fun t => t * x) :=
  Step.flat (fun _ _ => by dominance) ((S.K.plot_id _).mul (.const ⟨_, hx⟩))

theorem Geo.point {f : Glass → Z4 → E} (hg : R.Geo g) (hf : Glass.OfPoint w f) :
    R.Bold w (w * P.ℓ) (fun t => f (g t)) := by
  let u : ℋ (ℝ → Glass) := fun t => (g t).move (R.pose t).v
  have hu : P.Arc u := hg.arc
  have hb : P.pad.Line (w * P.ℓ) (fun t => f (u t)) :=
    ⟨fun t ht => (hu.fits t ht).sym_ofPoint hf,
     fun _ hy => (hu.atBox hy).plot_ofPoint hf⟩
  apply hb.congr
  intro t ht y hy
  have good : Ev ((u t).Reg y) := ((hu.fits t ht).atBox hy).reg
  evt [good, (R.nice t ht).pos] with hy hp
  unfold Pose.pull
  have e : f (g t) ((R.pose t).tr y) = f (u t) (y.1, (R.pose t).rad • y.2) :=
    hf.raw.trans ((hf.raw (G := u t) (z := (y.1, (R.pose t).rad • y.2))).symm)
  rw [e, hf.dil hy.toGood hp, smul_smul, ← Real.rpow_add hp]
  simp

variable {u : ℋ (ℝ → X 4 → E)} {d : ℝ}

theorem Geo.film (hg : R.Geo g) : R.Field 0 (fun t => (g t).film) :=
  ⟨fun t ht => (hg.arc.fits t ht).field, hg.arc.plot⟩

theorem Field.mono (hu : R.Field m u) (h : m ≤ d) : R.Field d u := hu.line.mono h

theorem Field.clm (hu : R.Field m u) (L : E →L[ℝ] F) :
    R.Field m (fun t x => L (u t x)) := hu.line.clm L

theorem Field.fst {u : ℋ (ℝ → X 4 → E × F)} (hu : R.Field m u) :
    R.Field m (fun t x => (u t x).1) := hu.clm (.fst ..)

theorem Field.snd {u : ℋ (ℝ → X 4 → E × F)} (hu : R.Field m u) :
    R.Field m (fun t x => (u t x).2) := hu.clm (.snd ..)

theorem Field.eval {ι : Type} [Fintype ι] {u : ℋ (ℝ → X 4 → ι → E)} (hu : R.Field m u)
    (i : ι) : R.Field m (fun t x => u t x i) := hu.clm (.proj i)

theorem Field.scale {c : ℋ ℝ} (hu : R.Field m u) (hc : S.K.Bd d c) :
    R.Field (d + m) (fun t x => c • u t x) := (Pad.OK.const hc).line.smul hu.line

theorem Field.pd (hu : R.Field m u) (i : Fin 4) :
    R.Field (m + P.d) (fun t => pd i (u t)) := by
  refine (hu.line.pd i).congr ?_
  intro t _ x _
  simp only [StableAttractors.pd, fderiv_comp_add_right]
  exact .of_forall fun _ => trivial

theorem Field.pi {ι : Type} [Fintype ι] {u : ℋ (ℝ → X 4 → ι → E)}
    (h : ∀ i, R.Field m (fun t x => u t x i)) : R.Field m u :=
  ⟨fun t ht x hx => Gauge.Sym.pi fun i => (h i).line.ok t ht x hx,
    fun x hx => Scale.Plot.pi (f := fun i t => u t (x + (R.pose t).v) i)
      (fun i => (h i).line.plot x hx)⟩

lemma Field.add {v : ℋ (ℝ → X 4 → E)} (hu : R.Field m u) (hv : R.Field m v) :
    R.Field m (fun t x => u t x + v t x) := hu.line.add hv.line

lemma Field.zero : R.Field m (fun _ _ => (0 : E)) := Pad.Line.zero

lemma Field.neg (hu : R.Field m u) : R.Field m (fun t x => -u t x) := hu.line.neg

lemma Field.prod {v : ℋ (ℝ → X 4 → F)} (hu : R.Field m u) (hv : R.Field m v) :
    R.Field m (fun t x => (u t x, v t x)) := hu.line.prodMk hv.line

lemma Field.sum {ι : Type} (s : Finset ι) {u : ι → ℋ (ℝ → X 4 → E)}
    (hu : ∀ i, R.Field m (u i)) : R.Field m (fun t x => ∑ i ∈ s, u i t x) := by
  simp only [← Finset.sum_apply]
  exact Finset.sum_induction u _ (fun _ _ => Field.add) .zero (fun i _ => hu i)

lemma Field.smul {v : ℋ (ℝ → X 4 → ℝ)} (hv : R.Field d v) (hu : R.Field m u) :
    R.Field (d + m) (fun t x => v t x • u t x) := hv.line.smul hu.line

lemma Field.cscale (hu : R.Field m u) (c : ℝ) : R.Field m (fun t x => c • u t x) := by
  simpa using hu.scale (S.K.const_bd c)

end Rig

theorem Patch.Fits.congr {g g' : ℋ Glass}
    (hg : P.Fits g) (h : Ev (g' = g)) : P.Fits g' where
  valid := by
    obtain ⟨s, hc, hs⟩ := hg.valid
    refine ⟨s, ?_, hs⟩
    have hh : Ev (g.view (P.z.1, ‖P.z.2‖⁻¹ • P.z.2) = g'.view (P.z.1, ‖P.z.2‖⁻¹ • P.z.2)) := by
      evt [h]; rw [h]
    exact Tendsto.congr' hh hc
  field :=
    Pad.OK.congr (R := P.mat) hg.field (fun _ _ => by evt [h]; rw [h])
  time := fun x hx => by evrw [h]; exact hg.time x hx

/-! ### Passing naturality by a plot with a switch

If after pose pullback the input changes negligibly (thus switching data
still gives admissible plots), the output can't jump either. -/

namespace Switch

def flip {α : Type} (a b : α) (t : ℝ) : α := if t = 0 then a else b

theorem cases {α : Type} (a b : ℋ α) (t : ℋ ℝ) :
    Ev (flip a b t = a) ∨ Ev (flip a b t = b) :=
  Ev.or_iff.mp (Ev.all (by intro; unfold flip; split <;> simp))

theorem plot_eq {K : Scale} {a b : ℋ E} (h : K.Plot .arc (flip a b)) : K.Negl (a - b) := by
  obtain ⟨m, hm⟩ := h.bound
  intro n
  let d := min (n - m) 0
  have h₀ : K.PlotDom .arc 0 := by change K.Bd 0 _; dominance
  have ht : K.Bd d (K.val ^ d) := by dominance
  have h₁ := h.lip hm h₀ (ht.mono (min_le_right _ _))
    (by dominance : K.Bd d (0 - K.val ^ d))
  have hn [Cur] : K.val ^ d ≠ 0 := (Real.rpow_pos_of_pos K.pos d).ne'
  simpa [flip, hn] using
    h₁.mono (show m + d ≤ n by dsimp [d]; price)

variable {p : ℋ Pose}

def rig (P : Patch S) (hp : Pose.Nice S p) : Rig P where
  pose := flip Pose.id p
  nice t ht := by
    constructor
    · evt [hp.pos] with h
      unfold flip
      split
      · exact zero_lt_one
      · exact h
    · rcases cases Pose.id p t with h | h
      · evrw [h]
        simp only [Pose.id]
        dominance
      · evrw [h]
        exact hp.mag

theorem step (hp : Pose.Nice S p) {h : ℋ ℝ} (hh : S.K.Bd m h) :
    (rig P hp).Step m (flip h (p.rad * h)) where
  bd t _ := by
    rcases cases h (p.rad * h) t with he | he
    · evrw [he]; exact hh
    · evrw [he]; dominance [hp.mag]
  plot := (Scale.Plot.const ⟨_, hh⟩).congr (fun t _ => by
    evt [hp.pos] with hp'
    simp only [Rig.normStep, rig, flip]
    split
    · simp [Pose.id]
    · simp [hp'.ne'])

theorem line {f g : ℋ (X 4 → E)}
    (hf : P.mat.OK m f) (hg : P.mat.OK m g) (h : P.mat.Negl (fun x => f x - g x)) :
    P.mat.Line m (flip f g) where
  ok t _ := by
    rcases cases f g t with he | he
    · exact hf.congr fun _ _ => by evt [he]; rw [he]
    · exact hg.congr fun _ _ => by evt [he]; rw [he]
  plot x hx := (hf.line.plot x hx).congr_negl (fun t _ => by
    rcases cases f g t with he | he
    · evrw [he]; simp only [sub_self]; dominance
    · evrw [he]; exact h x hx)

theorem field (hp : Pose.Nice S p) {f g : ℋ (X 4 → E)}
    (hf : P.Field m f) (hg : (P.shift p.v).Field m g)
    (h : P.Agrees p.v f g) :
    (rig P hp).Field m (flip f g) := by
  apply (line (P := P) hf hg.move h).congr
  intro t _ x _
  apply Ev.all
  intro
  simp only [rig, flip]
  split
  · simp [Pose.id]
  · rfl

theorem arc {f g : ℋ Glass}
    (hf : P.Fits f) (hg : P.Fits g)
    (h : P.mat.Negl (fun x => f.film x - g.film x)) :
    P.Arc (flip f g) where
  fits t _ := by
    rcases cases f g t with he | he
    · exact hf.congr he
    · exact hg.congr he
  plot x hx := ((line hf.field hg.field h).plot x hx).congr (fun _ _ =>
    Ev.all (by intro; unfold flip; split <;> rfl))
  close := by
    refine ⟨1, zero_lt_one, fun t _ => ?_⟩
    have e [Cur] : flip f g 0 = f := by simp [flip]
    simp only [e]
    rcases cases f g t with he | he
    · evrw [he]; simp only [sub_self]; dominance
    · evrw [he]
      change S.K.Bd _ (g.film P.z.1 - f.film P.z.1).1
      have h' : S.K.Bd (-1) (g.film P.z.1 - f.film P.z.1) := by
        simpa using (h _ P.near_self (-1)).neg
      dominance

theorem geo (hp : Pose.Nice S p) {f g : ℋ Glass}
    (hf : P.Fits f) (hg : (P.shift p.v).Fits g)
    (h : P.Agrees p.v f.film g.film) :
    (rig P hp).Geo (flip f g) := by
  have e [Cur] (t : ℝ) :
      (flip f g t).move ((rig P hp).pose t).v = flip f (g.move p.v) t := by
    simp only [rig, flip]
    split
    · exact f.move_zero
    · rfl
  simpa only [Rig.Geo, e] using arc hf hg.move h

end Switch

/-! ## Natural symbols -/

-- Exponents of step disks.

def Scope.radius (S : Scope) := 0.82 * S.r
def Scope.outer (S : Scope) := 0.88 * S.r

theorem Patch.radius (P : Patch S) : 0 ≤ S.radius := by unfold Scope.radius; price [P.pos]

/-- Track space between the radii for constructions such as Picard.
Bounds need only hold when there are patches (so `S.r > 0`). -/
structure Margin (S : Scope) where
  size : ℝ
  lower (P : Patch S) : S.radius < size
  upper (P : Patch S) : size ≤ S.outer

namespace Margin

def full : Margin S where
  size := S.outer
  lower P := by unfold Scope.radius Scope.outer; price [P.pos]
  upper _ := le_rfl

def meet (a b : Margin S) : Margin S where
  size := min a.size b.size
  lower P := lt_min (a.lower P) (b.lower P)
  upper P := (min_le_left ..).trans (a.upper P)

end Margin

theorem Patch.outer (P : Patch S) : S.radius ≤ S.outer := (Margin.full.lower P).le

/-- Natural symbol of weight w: produces bold families with the
corresponding growth cost. Builds in a little space to shrink the step disk.
For resulting estimates, see `Pen.regular`. -/
structure Pen (S : Scope) (w : ℝ) (E : Type) [NormedAddCommGroup E]
    [NormedSpace ℝ E] where
  fn : ℋ (Glass → ℝ → Z4 → E)
  margin : Margin S
  law {P : Patch S} {R : Rig P} {g : ℋ (ℝ → Glass)} {h : ℋ (ℝ → ℝ)} :
    R.Geo g → R.Step margin.size h →
    R.Bold w (w * P.ℓ) (fun t => fn (g t) (h t))

namespace Scope

/-- Variant depending on a change field (with its own growth cost).
We don't need Picard again in this layer, so use just the public radius. -/
def Cov (S : Scope) (w m : ℝ) (a : ℋ (Glass → Change → ℝ → Z4 → E)) : Prop :=
  ∀ ⦃P : Patch S⦄ ⦃R : Rig P⦄ ⦃g : ℋ (ℝ → Glass)⦄ ⦃h : ℋ (ℝ → ℝ)⦄
    ⦃W : ℋ (ℝ → Change)⦄, R.Geo g → R.Field m W → R.Step S.radius h →
    R.Bold w (m + w * P.ℓ) (fun t => a (g t) (W t) (h t))

open Switch

variable {b : ℋ (Glass → Change → ℝ → Z4 → E)}
    {g g' : ℋ Glass} {h : ℋ ℝ} {W W' : ℋ Change}

theorem Cov.disk (hb : S.Cov w m b) (hg : P.Fits g) (hw : P.mat.OK m W) :
    P.pad.Disk S.radius (m + w * P.ℓ) (b g W) :=
  fun _ hu => Rig.id_iff.mp (hb (Rig.Geo.id_iff.mpr hg.arc)
    (Rig.Field.id_iff.mpr hw.line) (.linear hu))

theorem Cov.transport (hb : S.Cov w m b) {p : ℋ Pose} (hp : Pose.Nice S p)
    (hg : P.Fits g) (hg' : (P.shift p.v).Fits g') (he : P.Agrees p.v g.film g'.film)
    (hW : P.Field m W) (hW' : (P.shift p.v).Field m W') (heW : P.Agrees p.v W W')
    (hh : S.K.Bd S.radius h) :
    S.K.Negl (b g W h P.z - p.pull w (b g' W' (p.rad * h)) P.z) := by
  have h' := hb (geo hp hg hg' he) (field hp hW hW' heW) (step hp hh)
  apply plot_eq
  refine (h'.line.plot _ P.box_self).congr fun t _ => Ev.all ?_
  intro
  simp only [rig, Switch.flip]
  split
  · rw [Pose.pull_id]
  · rfl

omit [NormedSpace ℝ E] in
theorem agree_zero (f : ℋ (X 4 → E)) : P.Agrees 0 f f := by
  intro x _
  simp only [add_zero, sub_self]
  dominance

theorem Cov.regular (hb : S.Cov w m b) : S.RegularChange m w b where
  sym hg hw hh := (hb.disk hg hw).ok hh
  plot {P _ _ _} hg hw hp hh := (Rig.id_iff.mp <|
    hb (Rig.Geo.id_iff.mpr hg) (Rig.Field.id_iff.mpr ⟨hw, hp⟩)
      (.flat hh.2 hh.1)).plot _ P.box_self
  shift {P g g' W W' h v} hg hg' hw hw' hh e ew := by
    have hp : Pose.Nice S (fun [Cur] => ⟨v, 1⟩) :=
      ⟨Ev.all zero_lt_one, by change S.K.Mag 0 (fun [Cur] => (1 : ℝ)); dominance⟩
    simpa [Pose.pull, Pose.tr, Patch.shift] using hb.transport hp hg hg' e hw hw' ew hh
  dil {P g W h t} hg hw hh ht hm := by
    have hp : Pose.Nice S (fun [Cur] => ⟨0, t⟩) := ⟨ht, hm⟩
    have he := hb.transport hp hg (by simpa [Patch.shift_zero] using hg) (agree_zero _)
      hw (by simpa [Patch.shift_zero] using hw) (agree_zero _) hh
    simp only [Pose.pull, Pose.tr, add_zero] at he
    let x : ℋ E := b g W h P.z
    let y : ℋ E := b g W (t * h) (P.z.1, t • P.z.2)
    change S.K.Negl (x - (t ^ (-w)) • y) at he
    change S.K.Negl (y - (t ^ w) • x)
    have e : Ev (y - (t ^ w) • x = -((t ^ w) • (x - (t ^ (-w)) • y))) := by
      evt [ht]
      rw [smul_sub, smul_smul, ← Real.rpow_add ht]
      simp
    evrw [e]
    dominance

end Scope

namespace Pen

variable (a : Pen S w E)

theorem bold {R : Rig P} {g : ℋ (ℝ → Glass)} {h : ℋ (ℝ → ℝ)}
    (hg : R.Geo g) (hh : R.Step S.radius h) :
    R.Bold w (w * P.ℓ) (fun t => a.fn (g t) (h t)) :=
  a.law hg (hh.mono (a.margin.lower P).le)

theorem disk {g : ℋ Glass} (hg : P.Fits g) :
    P.pad.Disk S.radius (w * P.ℓ) (a.fn g) :=
  fun _ hu => Rig.id_iff.mp (a.bold (Rig.Geo.id_iff.mpr hg.arc) (.linear hu))

-- Transfer locality and dilation using covariant variant (dummy change).

theorem cov : S.Cov w 0 (fun g _ => a.fn g) :=
  fun _ _ _ _ _ hg _ hh => (a.bold hg hh).mono (by price)

lemma change_zero : P.Field 0 (fun _ => (0 : X 4 × ℝ)) :=
  Pad.OK.zero (R := P.mat)

theorem regular : S.Regular w a.fn where
  sym hg hh := (a.disk hg).ok hh
  plot {P _ _} hg hh := (Rig.id_iff.mp <|
    a.bold (Rig.Geo.id_iff.mpr hg) (.flat hh.2 hh.1)).plot _ P.box_self
  shift hg hg' hh e := a.cov.regular.shift hg hg' change_zero change_zero hh e
    (fun _ _ => by simp only [sub_self]; dominance)
  dil hg hh ht hm := a.cov.regular.dil hg change_zero hh ht hm

end Pen

/-! ## Picard

Combination of grading/property preservation and the Pad solver. -/

theorem Rig.Bold.of_approx {R : Rig P} {a : ℋ (ℝ → Z4 → E)}
    (hok : ∀ (t : ℋ ℝ) (ht : S.K.Bd 0 t), (R.act t ht).pad.OK m (a t))
    (h : ∀ e, ∃ b : ℋ (ℝ → Z4 → E), R.Bold w n b ∧
      ∀ (t : ℋ ℝ) (ht : S.K.Bd 0 t), (R.act t ht).pad.OK e (fun z => a t z - b t z)) :
    R.Bold w m a := by
  constructor
  · exact fun t ht => (R.nice t ht).ok (hok t ht)
  · intro y hy
    apply Scale.Plot.of_approx
    intro e
    obtain ⟨b, hb, he⟩ := h e
    refine ⟨_, hb.line.plot y hy, fun t ht => ?_⟩
    simpa only [Pose.pull, smul_sub] using
      ((R.nice t ht).ok (w := w) (he t ht)).cost y hy

/-- Data for a fixed point producing a pen on a smaller disk.

The only special check is at step zero (where our uses become pointwise):
small inputs map to quadratically small outputs. At full size just require
the operation preserve passage along plots. -/
structure Picard (S : Scope) (w : ℝ) (E : Type) [NormedAddCommGroup E]
    [NormedSpace ℝ E] where
  run : ℋ (Glass → ℝ → (Z4 → E) → Z4 → E)
  margin : Margin S
  closure {P : Patch S} {R : Rig P} {g : ℋ (ℝ → Glass)} {h : ℋ (ℝ → ℝ)}
    {u : ℋ (ℝ → Z4 → E)} :
    R.Geo g → R.Step margin.size h → R.Bold w (w * P.ℓ) u →
    R.Bold w (w * P.ℓ) (fun t => run (g t) (h t) (u t))
  bare {P : Patch S} {g : ℋ Glass} {u : ℋ (Z4 → E)} {d : ℝ} :
    P.Fits g → 0 ≤ d → P.pad.OK (w * P.ℓ - d) u →
    P.pad.OK (w * P.ℓ - 2 * d) (run g 0 u)

namespace Picard

variable (I : Picard S w E) {g : ℋ Glass} {h : ℋ ℝ}

def gain := (I.margin.size - S.radius) / 4

theorem pos (P : Patch S) : 0 < I.gain := by
  unfold gain; price [I.margin.lower P]

def inner : Margin S where
  size := I.margin.size - 2 * I.gain
  lower P := by unfold gain; price [I.margin.lower P]
  upper P := by price [I.pos P, I.margin.upper P]

theorem inner_le (P : Patch S) : I.inner.size ≤ I.margin.size := by
  simp only [inner]; price [I.pos P]

-- Target order of the solution (gain even beyond required).

def target (P : Patch S) := w * P.ℓ - 2 * I.gain

-- Trait "small inputs map even smaller" persists at all inner steps,
-- by taking the difference from step zero; thus contraction on a small disk.

theorem works (hg : P.Fits g) (hh : S.K.Bd I.inner.size h) :
    P.pad.Works (I.target P + I.gain) (I.target P) (I.run g h) := by
  have pos := I.pos P
  intro a ha
  have ha' := ha.mono (show _ ≤ w * P.ℓ by unfold target; price)
  constructor
  · intro t ht
    have disk : P.pad.Disk I.margin.size (w * P.ℓ) (fun r => I.run g r (a t)) :=
      fun _ hx => Rig.id_iff.mp (I.closure (Rig.Geo.id_iff.mpr hg.arc)
        (.linear hx) (Rig.id_iff.mpr (ha'.ok t ht).line))
    have hd := (disk.lip hh (I.inner_le P)).mono
      (show _ ≤ I.target P by simp only [target, inner]; price)
    have hs := I.bare hg pos.le ((ha.ok t ht).mono (by unfold target; price))
    simpa only [sub_add_cancel] using hd.add hs
  · exact (Rig.id_iff.mp (I.closure (Rig.Geo.id_iff.mpr hg.arc)
      (.const (hh.mono (I.inner_le P))) (Rig.id_iff.mpr ha'))).plot

def major (S : Scope) (w : ℝ) : ℝ := |w| * (1.04 * S.r)

theorem le_major (P : Patch S) : I.target P ≤ major S w := by
  unfold target major
  have h₁ := mul_le_mul_of_nonneg_right (le_abs_self w)
    (by price [P.pos, P.lower] : 0 ≤ P.ℓ)
  have h₂ := mul_le_mul_of_nonneg_left P.upper (abs_nonneg w)
  price [I.pos P]

variable [CompleteSpace E]

def sol : ℋ (Glass → ℝ → Z4 → E) :=
  fun g h => Pad.solve S.K S.zoom (major S w) I.gain (I.run g h)

theorem sol_ok (hg : P.Fits g) (hh : S.K.Bd I.inner.size h) :
    P.pad.OK (I.target P) (I.sol g h) ∧
    ∀ i : ℕ, P.pad.OK (I.target P - I.gain * i)
      (fun z => I.sol g h z - Pad.iter (I.run g h) i z) :=
  ((I.works hg hh).iter_stair (I.pos P)).limit_ok (I.le_major P) P.width S.powers_zoom

def fix : Pen S w E where
  fn := I.sol
  margin := I.inner
  law := by
    -- Recover plot by approximation with iterates. Note uniformity of the
    -- target order and rate estimates through posing.
    intro P R g h hg hh
    have hb (i : ℕ) : R.Bold w (w * P.ℓ) (fun t => Pad.iter (I.run (g t) (h t)) i) := by
      induction i with
      | zero => exact Rig.Bold.zero
      | succ i ih => exact I.closure hg (hh.mono (I.inner_le P)) ih
    have hv (t : ℋ ℝ) ht := I.sol_ok (hg.fits t ht) (hh.bd t ht)
    have le : I.target P ≤ w * P.ℓ := by unfold target; price [I.pos P]
    refine Rig.Bold.of_approx (n := w * P.ℓ) (fun t ht => (hv t ht).1.mono le) fun e => ?_
    obtain ⟨i, -, hi⟩ := Pad.late (I.target P) e (I.pos P) 0
    exact ⟨_, hb i, fun t ht => ((hv t ht).2 i).mono hi⟩

theorem fixed (hg : P.Fits g) (hh : S.K.Bd S.radius h) :
    P.pad.Negl (fun z => I.fix.fn g h z - I.run g h (I.fix.fn g h) z) :=
  (I.works hg (hh.mono (I.inner.lower P).le)).solve_eq
    (I.pos P) (I.le_major P) P.width S.powers_zoom

theorem zero (hg : P.Fits g) : P.pad.Negl (I.fix.fn g 0) := by
  intro x hx e
  obtain ⟨i, -, hi⟩ := Pad.late (I.target P) e (I.pos P) 0
  let d := max 0 (w * P.ℓ - e)
  have hd : 0 ≤ d := le_max_left ..
  have hu : P.pad.OK (w * P.ℓ - d) (Pad.iter (I.run g 0) i) := by
    clear hi
    induction i with
    | zero => exact Pad.OK.zero
    | succ i ih => exact (I.bare hg hd ih).mono (by price)
  have v := (I.sol_ok hg (h := 0) (by dominance)).2 i
  have H := (v.mono hi).add (hu.mono (by dsimp [d]; price))
  simp only [sub_add_cancel] at H
  exact H.cost x hx

end Picard

/-! ## Expansions from the public disk -/

theorem Pad.Disk.principal {a : ℋ (ℝ → Z4 → E)} {f : ℋ (Z4 → E)}
    (ha : P.pad.Disk S.radius m a) (hf : P.pad.Modt f)
    (hz : P.pad.Negl (fun x => a 0 x - f x)) :
    P.Principal m a f where
  zero := hz
  error hh := by
    have h₁ := ha.lip hh (by unfold Scope.radius; price [P.pos])
    have h₂ := ha.ok (s := 0) (by dominance)
    have h₃ := h₁.add ((h₂.modt.sub hf).of_negl hz)
    simp only [sub_add_sub_cancel] at h₃
    exact h₃.mono (by unfold Scope.radius; price)

theorem Pad.Disk.twoTerm {a : ℋ (ℝ → Z4 → E)} {f g : ℋ (Z4 → E)}
    (ha : P.pad.Disk S.radius m a) (hf : P.pad.Modt f) (hg : P.pad.Modt g)
    (hz : P.pad.Negl (fun x => a 0 x - f x))
    (ho : P.pad.Negl (fun x => S.K.pcoeff .arc a 1 x - g x)) :
    P.TwoTerm m a f g where
  toPrincipal := ha.principal hf hz
  one x hx := by simpa only [Scale.pcoeff_apply] using ho x hx
  error2 {s} hs := by
    have hp : 0 ≤ S.radius := by unfold Scope.radius; price [P.pos]
    have hz' := ha.ok (s := 0) (by dominance)
    have h₁ := ha.linear hp hs (by unfold Scope.radius; price [P.pos])
    have h₂ := (Pad.OK.const hs).smul
      (((ha.coeff_one hp).modt.sub hg).of_negl (m := m - 2 * S.r) ho)
    have h₃ := h₁.add (h₂.mono (by unfold Scope.radius; price [P.pos]))
    simp only [smul_sub, sub_add_sub_cancel] at h₃
    have h₄ := h₃.add ((hz'.modt.sub hf).of_negl hz)
    have h₅ := h₄.mono (show _ ≤ m - 1.58 * S.r by unfold Scope.radius; price)
    change P.pad.OK _ (fun x => a s x - (f x + s • g x))
    exact h₅.congr fun _ _ => Ev.all (by intro; abel)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet
