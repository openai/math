module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Slot
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT

/-!
# Leaf potentials

Mixed Legendre generating charts for rays peeling off a bridge
(Ce3; also the variation tests of Cd–Ce).

On a time slice choose a signed-permutation spatial cut and its contact
coordinates (z, X, η), contact form dz−η dX. A peeled leaf gives a
two-dimensional Legendrian here. For incidence tests we do **not** require
a regular projection at the end-point. Use any of these charts:

* graph over (X₀, X₁), height z
* dual over (η₀, η₁), height z−η X
* mixed: choose an axis order and write X=(x, y), η=(σ, p).
  Coordinates (x, v), v=p+c y. Height z−v y+c y²/2.

Here c=0 or 1; this option lets us always use mixed coordinates when the
projection of the leaf has positive rank. The potential G is height as
a function of chart coordinates, also time and leaf label. Its gradients
in these three cases are η, −X, (σ, −y), respectively.

A `Book` is one choice of metric and slot; a `Patch` selects a branch
in these coordinates. `Basic` gives:

* Chart existence from projection ranks.
* Singular tests via the potential Hessian.
* Basic potential calculus, also across leaves.
* Smooth dependence on parameters.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Leaf

set_option autoImplicit false
set_option genSizeOf false

@[expose] public section

noncomputable section

open Bichar Hb Filter Set
open scoped Topology ContDiff FastInstances Matrix.Norms.Elementwise

abbrev X := ℝ × Wing
abbrev U := ℝ × ℝ
abbrev Y := ℝ × ℝ × U

abbrev Face := Fin 3 × Bool
def front (f : Face) : Cut := .affine (Cut.front f.1 f.2) 0

inductive Mode
  | graph
  | dual
  | mixed (i : Fin 2) (b : Bool)
  deriving Inhabited, DecidableEq

def curl (b : Bool) : ℝ := if b then 1 else 0

def Mode.uv : Mode → Hb.Phase → U
  | .graph, ((_, x), _) => (x 0, x 1)
  | .dual, (_, η) => (η 0, η 1)
  | .mixed i b, ((_, x), η) => (x i, η i.rev + curl b * x i.rev)

def Mode.height : Mode → Hb.Phase → ℝ
  | .graph, ((z, _), _) => z
  | .dual, ((z, x), η) => z - (η 0 * x 0 + η 1 * x 1)
  | .mixed i b, ((z, x), η) =>
    z - (η i.rev + curl b * x i.rev) * x i.rev + curl b * (x i.rev)^2 / 2

def Mode.normal : Mode → Hb.Phase → U
  | .graph, (_, η) => (η 0, η 1)
  | .dual, ((_, x), _) => (-x 0, -x 1)
  | .mixed i _, ((_, x), η) => (η i, -x i.rev)

structure Book where
  P : ℝ
  s : End
  g : Met
  c : Cell

namespace Book

variable (d : Book)

abbrev Valid := d.c.Valid d.P d.g
abbrev Pinned := d.c.Pinned d.P d.g

abbrev Good (a : Address) := a.Good d.c d.P d.g d.s
abbrev Peeled (a : Address) := a.Valid d.c d.P d.g d.s
abbrev Visible (a : Address) := a.Visible d.c d.P d.g d.s

def dir (a : Address) : Bichar.Phase := a.direction d.c d.P d.g d.s

/-- In cycles. No offset. -/
def label (a : Address) : ℝ := a.value d.c d.P d.s 0 / d.P

/-- Rank two of the leaf projection, expressed via all three wing parameters.
At peeled addresses, equivalent to visibility. -/
def Regular (a : Address) : Prop :=
  Function.Bijective (fderiv ℝ (fun w => (d.dir ⟨a.i, a.x.1, w⟩).1) a.x.2)

/-- Rank zero of the leaf projection. -/
def Blind (a : Address) : Prop :=
  fderiv ℝ (fun w => (d.dir ⟨a.i, a.x.1, a.x.2.1, w⟩).1) a.x.2.2 = 0

end Book

/-- Choices to decode a branch near the center. The clock label is used for ordinary
(noncentral) peeled rays. When using a central leaf we instead use the raw "a"
coordinate, including for nearby rays on both sides of zero (whether peeled or not). -/
@[ext] structure Patch where
  face : Face
  central : Bool
  mode : Mode
  center : Address
  deriving Inhabited

namespace Patch

variable (p : Patch) (d : Book)

abbrev cut : Cut := front p.face

def addr (x : X) : Address := ⟨p.center.i, x⟩

def ray (x : X) : Bichar.Phase := d.dir (p.addr x)

def point (x : X) : Hb.Phase := p.cut.chart (p.ray d x)

def coords (x : X) : Y :=
  (x.1, if p.central then x.2.1 else d.label (p.addr x), p.mode.uv (p.point d x))

def lift (y : Y) : X :=
  Classical.epsilon fun x => p.coords d x = y ∧ ∀ b, p.coords d b = y →
    dist x p.center.x ≤ dist b p.center.x

def G (y : Y) : ℝ :=
  p.mode.height (p.point d (p.lift d y))

abbrev seed : Y := p.coords d p.center.x

/-- Freeze time and label. -/
def leaf (q : U) : ℝ :=
  p.G d ((p.seed d).1, (p.seed d).2.1, q)

abbrev root : U := (p.seed d).2.2

def hess : U →L[ℝ] U →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ (p.leaf d)) (p.root d)

def move (x : X) : Patch := { p with center := p.addr x }

structure Faces : Prop where
  good : d.Good p.center
  peeled : p.central = false → d.Peeled p.center
  valid : p.cut.Valid (d.dir p.center)

/-- A regular parameterization. -/
structure Fits : Prop extends Faces p d where
  jac : Function.Bijective (fderiv ℝ (p.coords d) p.center.x)

end Patch

/-- Family of books with fixed period length and end. -/
structure Album (E : Type) where
  P : ℝ
  s : End
  g : E → Met
  c : E → Cell

variable {E : Type}

def Album.read (α : Album E) (e : E) : Book := ⟨α.P, α.s, α.g e, α.c e⟩

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Album.Joined (α : Album E) (m : ℕ) (e : E) : Prop where
  two : 2 ≤ m
  valid : ∀ᶠ v in 𝓝 e, (α.read v).Valid
  symm : ∀ᶠ v in 𝓝 e, ∀ x, (α.g v x).IsSymm
  cd (z) : ContDiffAt ℝ (m+1) (fun v => α.g v.1 v.2) (e, z)
  cells : TendsCellAt m (pure ()) (fun _ => α.c) α.c e

/-- The regularity hypothesis for families (at a particular parameter). -/
def Album.Live (α : Album E) (m : ℕ) (e : E) : Prop :=
  ∀ᶠ v in 𝓝 e, α.Joined m v

lemma Album.Live.joined {α : Album E} {m : ℕ} {e : E} (h : α.Live m e) : α.Joined m e :=
  Filter.Eventually.self_of_nhds h

lemma Album.Live.eventually {α : Album E} {m : ℕ} {e : E} (h : α.Live m e) :
    ∀ᶠ v in 𝓝 e, α.Live m v :=
  Filter.Eventually.eventually_nhds h

/-- Solving with a fixed book. Coordinates include leaf label. -/
structure Patch.Opens (p : Patch) (d : Book) (m : ℕ) : Prop where
  cd_point : ContDiffAt ℝ m (p.point d) p.center.x
  cd_coords : ContDiffAt ℝ m (p.coords d) p.center.x
  cd_lift : ContDiffAt ℝ m (p.lift d) (p.seed d)
  cd_G : ContDiffAt ℝ m (p.G d) (p.seed d)
  cd_leaf : ContDiffAt ℝ m (p.leaf d) (p.root d)
  lift_coords : ∀ᶠ x in 𝓝 p.center.x, p.lift d (p.coords d x) = x
  coords_lift : ∀ᶠ y in 𝓝 (p.seed d), p.coords d (p.lift d y) = y
  move : ∀ᶠ x in 𝓝 p.center.x, (p.move x).Fits d ∧ p.G d =ᶠ[𝓝 (p.coords d x)] (p.move x).G d
  value : p.leaf d (p.root d) = p.mode.height (p.point d p.center.x)
  gradient : ∀ v, let N := p.mode.normal (p.point d p.center.x)
    fderiv ℝ (p.leaf d) (p.root d) v = N.1 * v.1 + N.2 * v.2
  across : 0 < fderiv ℝ (p.G d) (p.seed d) (0, 1, 0)
  dual : p.mode = .dual → d.Blind p.center → p.hess d = 0
  mixed : (∃ i b, p.mode = .mixed i b) →
    (d.Regular p.center ↔ p.hess d (0, 1) (0, 1) ≠ 0)

/-- Selection and calculus with fixed book. -/
structure Book.Laws (d : Book) (m : ℕ) : Prop where
  cd {a : Address} : d.Good a → ContDiffAt ℝ m (fun x => d.dir ⟨a.i, x⟩) a.x
  cd_label {a : Address} : d.Peeled a → ContDiffAt ℝ m (fun x => d.label ⟨a.i, x⟩) a.x
  regular_iff {a : Address} : d.Peeled a → (d.Regular a ↔ d.Visible a)
  graph {p : Patch} : p.Faces d → p.mode = .graph → (p.Fits d ↔ d.Regular p.center)
  dual {p : Patch} : p.Faces d → p.mode = .dual → d.Blind p.center → p.Fits d
  mixed {p : Patch} : p.Faces d → ¬d.Blind p.center →
    ∃ i b, Patch.Fits { p with mode := .mixed i b } d
  mixed_regular {p : Patch} : p.Faces d → d.Regular p.center →
    ∀ i, ∃ b, Patch.Fits { p with mode := .mixed i b } d
  opens {p : Patch} : p.Fits d → p.Opens d m

/-- Persistence and smooth dependence in families. -/
structure Patch.Persists (p : Patch) (α : Album E) (m : ℕ) (e : E) : Prop where
  cd_point : ContDiffAt ℝ m (fun z => p.point (α.read z.1) z.2) (e, p.center.x)
  cd_coords : ContDiffAt ℝ m (fun z => p.coords (α.read z.1) z.2) (e, p.center.x)
  cd_lift : ContDiffAt ℝ m (fun z => p.lift (α.read z.1) z.2) (e, p.seed (α.read e))
  cd_G : ContDiffAt ℝ m (fun z => p.G (α.read z.1) z.2) (e, p.seed (α.read e))
  lift_coords : ∀ᶠ z in 𝓝 (e, p.center.x), let d := α.read z.1
    p.lift d (p.coords d z.2) = z.2
  coords_lift : ∀ᶠ z in 𝓝 (e, p.seed (α.read e)), let d := α.read z.1
    p.coords d (p.lift d z.2) = z.2
  move : ∀ᶠ z in 𝓝 (e, p.center.x), let d := α.read z.1
    (p.move z.2).Fits d ∧ p.G d =ᶠ[𝓝 (p.coords d z.2)] (p.move z.2).G d

class Basic : Prop where
  laws {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {α : Album E} {m : ℕ} {e : E} : α.Live m e → (α.read e).Laws m
  persists {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {α : Album E} {m : ℕ} {e : E} (h : α.Live m e) {p : Patch} :
    p.Fits (α.read e) → p.Persists α m e

namespace Album.Live

export Basic (laws persists)

end Album.Live

lemma Patch.Opens.lift_seed {p : Patch} {d : Book} {m : ℕ} (h : p.Opens d m) :
    p.lift d (p.seed d) = p.center.x :=
  h.lift_coords.self_of_nhds

end
end

/-!
# Transverse Hessian criterion at a connector

A nonzero (or nonsingular) Hessian of the difference of leaf potentials
in a common `graph` chart implies the connector rank test in any coordinates
and either direction.
-/

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions

open _root_.Filter _root_.Set Hb Function
open scoped Topology _root_.ContDiff FastInstances Matrix.Norms.Elementwise

section Calculus

variable {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]

private abbrev hes (f : E → F) := fderiv ℝ (fderiv ℝ f)

private lemma D {x : E} {f : E → F} (h : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ f x :=
  h.differentiableAt (by decide)

private lemma DD {x : E} {f : E → F} (h : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (fderiv ℝ f) x :=
  (h.fderiv_right (m := 1) le_rfl).differentiableAt (by decide)

private lemma heq {x : E} {f g : E → F} (h : f =ᶠ[𝓝 x] g) : hes f x = hes g x :=
  h.fderiv.fderiv_eq

private lemma hcomp {x : E} {f : E → F} {g : F → H} (h : ContDiffAt ℝ 2 f x)
    (k : ContDiffAt ℝ 2 g (f x)) (v w : E) :
    hes (g ∘ f) x v w =
      fderiv ℝ g (f x) (hes f x v w) + hes g (f x) (fderiv ℝ f x v) (fderiv ℝ f x w) := by
  have dh := ((DD k).hasFDerivAt.comp x (D h).hasFDerivAt).clm_comp (DD h).hasFDerivAt
  have e : fderiv ℝ (g ∘ f) =ᶠ[𝓝 x] fun y => (fderiv ℝ g (f y)).comp (fderiv ℝ f y) := by
    filter_upwards [h.eventually (by decide), h.continuousAt.eventually (k.eventually (by decide))]
      with y hy ky
    exact fderiv_comp y (D ky) (D hy)
  exact DFunLike.congr_fun (DFunLike.congr_fun (dh.congr_of_eventuallyEq e).fderiv v) w

private lemma hpost {x : E} {f : E → F} (h : ContDiffAt ℝ 2 f x)
    (L : F →L[ℝ] H) (v w : E) :
    hes (L ∘ f) x v w = L (hes f x v w) := by
  have : fderiv ℝ L = fun _ => L := funext fun _ => L.fderiv
  rw [hcomp h L.contDiff.contDiffAt]
  simp [hes, this]

private def Positive (full : Prop) (A : E →L[ℝ] E →L[ℝ] ℝ) : Prop :=
  A ≠ 0 ∧ (full → Bijective A)

private lemma Positive.transfer [FiniteDimensional ℝ E] {full : Prop}
    {A : E →L[ℝ] E →L[ℝ] ℝ} {B : F →L[ℝ] F →L[ℝ] ℝ} {L : E →L[ℝ] F} {c : ℝ}
    (h : Positive full B) (l : Bijective L) (hc : c ≠ 0)
    (he : ∀ v w, A v w = c * B (L v) (L w)) : Positive full A := by
  constructor
  · intro e
    subst A
    apply h.1
    ext v w
    obtain ⟨v, rfl⟩ := l.surjective v
    obtain ⟨w, rfl⟩ := l.surjective w
    exact (mul_eq_zero.mp (he v w).symm).resolve_left hc
  · intro hf
    constructor
    · intro v w e
      apply l.injective
      apply (h.2 hf).injective
      ext u
      obtain ⟨u, rfl⟩ := l.surjective u
      apply mul_left_cancel₀ hc
      rw [← he, ← he, e]
    · let M := (LinearEquiv.ofBijective L.toLinearMap l).toContinuousLinearEquiv
      intro z
      obtain ⟨u, hu⟩ := (h.2 hf).surjective (c⁻¹ • z.comp M.symm.toContinuousLinearMap)
      obtain ⟨v, rfl⟩ := l.surjective u
      use v
      ext w
      rw [he, hu]
      change c * (c⁻¹ * z (M.symm (M w))) = _
      rw [mul_inv_cancel_left₀ hc, M.symm_apply_apply]

end Calculus

private abbrev Z := ℝ × U
private abbrev vertical : Z := (1, 0)
private def graph (P : U → ℝ) (u : U) : Z := (P u, u)

private lemma cd_graph {P : U → ℝ} {u} (h : ContDiffAt ℝ 2 P u) :
    ContDiffAt ℝ 2 (graph P) u := h.prodMk contDiffAt_id

private lemma d_graph {P : U → ℝ} {u} (h : ContDiffAt ℝ 2 P u) (v : U) :
    fderiv ℝ (graph P) u v = (fderiv ℝ P u v, v) :=
  DFunLike.congr_fun ((D h).hasFDerivAt.prodMk (hasFDerivAt_id _)).fderiv v

private lemma h_graph {P : U → ℝ} {u} (h : ContDiffAt ℝ 2 P u) (v w : U) :
    hes (graph P) u v w = hes P u v w • vertical := by
  simp only [vertical, Prod.smul_mk, smul_eq_mul, mul_one, smul_zero]
  refine Prod.ext (hpost (cd_graph h) (ContinuousLinearMap.fst ..) v w).symm ?_
  refine (hpost (cd_graph h) (ContinuousLinearMap.snd ..) v w).symm.trans ?_
  change hes id u v w = 0
  have : fderiv ℝ (@id U) = fun _ => ContinuousLinearMap.id _ _ := funext fun _ => fderiv_id
  simp [hes, this]

private structure Represents (f : Z → ℝ) (z : Z) (P : U → ℝ) : Prop where
  eq : P z.2 = z.1
  cd : ContDiffAt ℝ 2 P z.2
  level : ∀ᶠ y in 𝓝 z, f y = f z ↔ P y.2 = y.1
  cd_phase : ContDiffAt ℝ 2 f z
  slope : fderiv ℝ f z vertical ≠ 0

section
variable {P Q : U → ℝ} {f g : Z → ℝ} {z : Z} {full : Prop}

private lemma aligned_hess (hf : Represents f z P) (hg : Represents g z Q)
    (dh : fderiv ℝ P z.2 = fderiv ℝ Q z.2) :
    fderiv ℝ (g ∘ graph P) z.2 = 0 ∧
    ∀ v w, hes (g ∘ graph P) z.2 v w =
      fderiv ℝ g z vertical * (hes P z.2 v w - hes Q z.2 v w) := by
  have hP := cd_graph hf.cd
  have hQ := cd_graph hg.cd
  have ep : graph P z.2 = z := Prod.ext hf.eq rfl
  have eq : graph Q z.2 = z := Prod.ext hg.eq rfl
  have cgP := hg.cd_phase
  have cgQ := hg.cd_phase
  rw [← ep] at cgP
  rw [← eq] at cgQ
  have dh' : fderiv ℝ (graph P) z.2 = fderiv ℝ (graph Q) z.2 := by
    refine DFunLike.ext _ _ fun v => ?_
    rw [d_graph hf.cd, d_graph hg.cd, dh]
  have c : g ∘ graph Q =ᶠ[𝓝 z.2] fun _ => g z := by
    have ht := hQ.continuousAt.tendsto
    rw [eq] at ht
    exact (ht.eventually hg.level).mono fun _ h => h.mpr rfl
  constructor
  · have e := c.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp _ (D cgQ) (D hQ), eq, fderiv_const_apply] at e
    rw [fderiv_comp _ (D cgP) (D hP), ep, dh', e]
  · intro v w
    have e : hes (g ∘ graph Q) z.2 v w = 0 := by
      rw [heq c]
      simp [hes]
    rw [← sub_zero (hes _ _ _ _), ← e, hcomp hP cgP, hcomp hQ cgQ,
      ep, eq, dh', add_sub_add_right_eq_sub, h_graph hf.cd, h_graph hg.cd,
      map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← sub_mul, mul_comm]

private lemma representative_test (hf : Represents f z P) (hg : Represents g z Q)
    (dh : fderiv ℝ P z.2 = fderiv ℝ Q z.2)
    (pos : Positive full (hes P z.2 - hes Q z.2))
    {χ : V 2 → Z} {x} (eq : χ x = z) (hc : ContDiffAt ℝ 2 χ x)
    (hi : Injective (fderiv ℝ χ x))
    (l : ∀ᶠ t in 𝓝 x, f (χ t) = f z) :
    Positive full (hes (g ∘ χ) x) := by
  let ψ := fun t => (χ t).2
  have hp : ContDiffAt ℝ 2 ψ x := hc.snd
  have e : ψ x = z.2 := congrArg Prod.snd eq
  have ht := hc.continuousAt.tendsto
  rw [eq] at ht
  have he : χ =ᶠ[𝓝 x] graph P ∘ ψ := by
    filter_upwards [ht.eventually hf.level, l] with t hh hl
    exact Prod.ext (hh.mp hl).symm rfl
  have cp : ContDiffAt ℝ 2 (graph P) (ψ x) := e.symm ▸ cd_graph hf.cd
  have inj : Injective (fderiv ℝ ψ x) := by
    rw [he.fderiv_eq, fderiv_comp _ (D cp) (D hp)] at hi
    exact fun _ _ h => hi (congrArg (fderiv ℝ (graph P) (ψ x)) h)
  have surj : Surjective (fderiv ℝ ψ x) := by
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ ψ x).toLinearMap) (by simp [U, V])).mp inj
  apply pos.transfer ⟨inj, surj⟩ hg.slope
  intro v w
  have cg : ContDiffAt ℝ 2 g (graph P (ψ x)) :=
    (show graph P (ψ x) = z from he.self_of_nhds.symm.trans eq).symm ▸ hg.cd_phase
  have he' : g ∘ χ =ᶠ[𝓝 x] (g ∘ graph P) ∘ ψ := he.fun_comp g
  obtain ⟨d, h⟩ := aligned_hess hf hg dh
  rw [heq he', hcomp hp (cg.comp _ cp), e, d, h]
  simp

end

private lemma represents_of {F f : Z → ℝ} {s : Z} {a b : ℝ}
    (hF : ContDiffAt ℝ 2 F s) (hd : fderiv ℝ F s vertical ≠ 0)
    (ha : a ≠ 0)
    (eq : ∀ᶠ x in 𝓝 s, f (F x, x.2) = a * x.1 + b) :
    Represents f (F s, s.2) (fun u => F (s.1, u)) := by
  let G : Z → Z := fun x => (F x, x.2)
  have cg : ContDiffAt ℝ 2 G s := hF.prodMk contDiffAt_snd
  have dg (v) : fderiv ℝ G s v = (fderiv ℝ F s v, v.2) :=
    DFunLike.congr_fun ((D hF).hasFDerivAt.prodMk (hasFDerivAt_id _).snd).fderiv v
  have inv : (fderiv ℝ G s).IsInvertible := by
    have h : Injective (fderiv ℝ G s) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      rw [dg] at hv
      obtain ⟨hx, hy⟩ := Prod.ext_iff.mp hv
      have h : v.1 • vertical = v := Prod.ext (mul_one _) (smul_zero _ |>.trans hy.symm)
      refine Prod.ext ?_ hy
      change fderiv ℝ F s v = 0 at hx
      rw [← h, map_smul, smul_eq_mul] at hx
      exact (mul_eq_zero.mp hx).resolve_right hd
    let g := (fderiv ℝ G s).toLinearMap
    exact ⟨(LinearEquiv.ofBijective g ⟨h, (LinearMap.injective_iff_surjective (f := g)).mp h⟩)
      |>.toContinuousLinearEquiv, rfl⟩
  obtain ⟨_, r, cr, _, l, _, p⟩ :=
    (cg.tendsCAt (l := pure ())).exists_inverse (by decide) inv
  have t := cr.contDiffAt.continuousAt.tendsto
  rw [l.self_of_nhds] at t
  change ∀ᶠ x in 𝓝 s, f (G x) = _ at eq
  have g : f =ᶠ[𝓝 (G s)] fun y => a * (r y).1 + b := by
    filter_upwards [p, t.eventually eq] with y e h
    rwa [e] at h
  have cd : ContDiffAt ℝ 2 f (G s) :=
    ((contDiffAt_const.mul cr.contDiffAt.fst).add contDiffAt_const).congr_of_eventuallyEq g
  refine ⟨rfl, hF.comp s.2 (contDiffAt_const.prodMk contDiffAt_id), ?_, cd, ?_⟩
  · have q : Tendsto (fun y => (s.1, y.2)) (𝓝 (G s)) (𝓝 s) :=
      tendsto_const_nhds.prodMk_nhds continuousAt_snd
    filter_upwards [p, g, q.eventually eq] with y e h hh
    change _ = f (G s) ↔ _
    rw [eq.self_of_nhds]
    constructor
    · rw [h]
      intro h'
      have pe : (s.1, y.2) = r y :=
        Prod.ext (mul_left_cancel₀ ha (add_right_cancel h'.symm))
          (Prod.ext_iff.mp e.symm).2
      rw [pe]
      exact congrArg Prod.fst e
    · intro he
      have : G (s.1, y.2) = y := Prod.ext he rfl
      rwa [this] at hh
  · change fderiv ℝ f (G s) vertical ≠ 0
    have D₁ := (D cd).hasFDerivAt.comp s (D cg).hasFDerivAt
    have D₂ := ((hasFDerivAt_id (𝕜 := ℝ) s).fst.const_mul a).add_const b
    have e : fderiv ℝ f (G s) (fderiv ℝ G s vertical) = a * 1 :=
      DFunLike.congr_fun (D₁.unique (D₂.congr_of_eventuallyEq eq)) vertical
    have de : fderiv ℝ G s vertical = fderiv ℝ F s vertical • vertical := by
      rw [dg]
      simp [vertical]
    intro hf
    rw [de, map_smul, hf, smul_zero, mul_one] at e
    exact ha e.symm

private def spatial (f : Face) : V 3 ≃L[ℝ] Z :=
  (Bichar.Cut.front f.1 f.2).trans <|
    (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)

namespace Patch

variable {p : Patch} {d : Book} {m : ℕ}

private lemma geo (hg : p.mode = .graph) (x : X) :
    spatial p.face (p.ray d x).1 =
      (p.mode.height (p.point d x), (p.coords d x).2.2) := by
  rw [coords, hg]
  simp only [Mode.height, Mode.uv, point, Bichar.Cut.chart, cut, front,
    Bichar.Cut.affine, sub_zero]
  rfl

private lemma u (hg : p.mode = .graph) :
    (spatial p.face (d.dir p.center).1).2 = p.root d :=
  (Prod.ext_iff.mp (geo (d := d) hg p.center.x)).2

private lemma represents (hg : p.mode = .graph) (hc : p.central = false)
    (ho : p.Opens d m) (hm : 2 ≤ m) (hp : 0 < d.P)
    {f : V 3 → ℝ} {W : V 4 → ℝ} {r b : ℝ} (hr : 0 < r)
    (hf : f =ᶠ[𝓝 (d.dir p.center).1] fun y => r * W (tx p.center.x.1 y) + b)
    (hW : p.center.Reads d.c d.P d.g d.s 0 W) :
    Represents (f ∘ (spatial p.face).symm) (spatial p.face (d.dir p.center).1) (p.leaf d) := by
  let s := (p.seed d).2
  let e := fun y : Z => ((p.seed d).1, y)
  let z := spatial p.face (d.dir p.center).1
  let F := p.G d ∘ e
  have hcd : ContDiffAt ℝ 2 (p.G d) (e s) := ho.cd_G.of_le (by exact_mod_cast hm)
  have hF : ContDiffAt ℝ 2 F s := hcd.comp _ (contDiffAt_const.prodMk contDiffAt_id)
  have he : HasFDerivAt e (ContinuousLinearMap.inr ℝ ℝ Z) s :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have wd : 0 < fderiv ℝ F s vertical := by
    rw [((D hcd).hasFDerivAt.comp s he).fderiv]
    exact ho.across
  have hz : z = (F s, s.2) := Prod.ext
    ((Prod.ext_iff.mp (geo hg p.center.x)).1.trans ho.value.symm)
    (u hg)
  change Represents _ z _
  rw [hz]
  refine represents_of (F := F) (s := s) (a := r*d.P) (b := b)
    hF wd.ne' (mul_pos hr hp).ne' ?_
  have tl := ho.cd_lift.continuousAt.tendsto
  rw [ho.lift_seed] at tl
  have te := he.continuousAt.tendsto
  have tf : Tendsto (fun y => (F y, y.2)) (𝓝 s) (𝓝 z) := by
    rw [hz]
    exact hF.continuousAt.prodMk continuousAt_snd
  have tw := ((spatial p.face).symm.continuous.tendsto z).comp tf
  have : (spatial p.face).symm z = (d.dir p.center).1 := (spatial p.face).symm_apply_apply _
  rw [this] at tw
  filter_upwards [tw.eventually hf, (tl.comp te).eventually hW.agree,
    te.eventually ho.coords_lift] with y hf' hw hy
  let x := p.lift d (e y)
  have pxy : (spatial p.face).symm (F y, y.2) = (p.ray d x).1 := by
    apply (spatial p.face).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, geo hg, hy]
    rfl
  have t : x.1 = p.center.x.1 := (Prod.ext_iff.mp hy).1
  have l : d.label (p.addr x) = y.1 := by
    rw [coords, hc] at hy
    exact (Prod.ext_iff.mp (Prod.ext_iff.mp hy).2).1
  rw [Book.label, div_eq_iff hp.ne'] at l
  change W (tx x.1 (p.ray d x).1) = (p.addr x).value _ _ _ _ at hw
  rw [l, t] at hw
  refine hf'.trans ?_
  change r * W (tx _ ((spatial p.face).symm (F y, y.2))) + _ = _
  rw [pxy, hw, mul_assoc, mul_comm d.P]

end Patch

namespace Patch

@[expose] public section

/-- An arbitrarily normalized slot phase as in the connector test. -/
def PhaseAt (p : Patch) (d : Book) (f : V 3 → ℝ) : Prop :=
  ∃ W, p.center.Reads d.c d.P d.g d.s 0 W ∧
    ∃ r b : ℝ, 0 < r ∧ f =ᶠ[𝓝 (d.dir p.center).1] fun y => r * W (tx p.center.x.1 y) + b

/-- Local version of the transverse rank test at a connector. -/
def RankTest (p : Patch) (d : Book) (q : Patch) (e : Book) (full : Prop) : Prop :=
  ∀ f g : V 3 → ℝ, p.PhaseAt d f → q.PhaseAt e g →
  ∀ (χ : V 2 → V 3) (z : V 2), ContDiffAt ℝ 2 χ z →
    Injective (fderiv ℝ χ z) → χ z = (d.dir p.center).1 →
    (∀ᶠ w in 𝓝 z, f (χ w) = f (χ z)) →
    let H := fderiv ℝ (fderiv ℝ (g ∘ χ)) z
    H ≠ 0 ∧ (full → Bijective H)

/-- The chart selection hypotheses on each side. -/
structure GraphHere (m : ℕ) (p : Patch) (d : Book) : Prop where
  mode : p.mode = .graph
  peeled : p.central = false
  opens : p.Opens d m
  pos : 0 < d.P

end

variable {p q : Patch} {d e : Book} {m : ℕ} {full : Prop}

private lemma rank (hm : 2 ≤ m) (hl : GraphHere m p d) (hr : GraphHere m q e)
    (face : p.face = q.face) (eq : d.dir p.center = e.dir q.center)
    (hp : Positive full (p.hess d - q.hess e)) :
    p.RankTest d q e full := by
  rintro f g ⟨_, hw, _, _, hr₁, hf⟩ ⟨_, hw', _, _, hr₂, hg⟩ χ z hc hi hz h
  have left := represents hl.mode hl.peeled hl.opens hm hl.pos hr₁ hf hw
  have right := represents hr.mode hr.peeled hr.opens hm hr.pos hr₂ hg hw'
  rw [← face, ← eq] at right
  let y := spatial p.face (d.dir p.center).1
  let L := spatial p.face
  have yr : y.2 = q.root e := by dsimp [y]; rw [face, eq]; exact u hr.mode
  have yl : y.2 = p.root d := u hl.mode
  have dh : fderiv ℝ (p.leaf d) y.2 = fderiv ℝ (q.leaf e) y.2 := by
    calc
      _ = fderiv ℝ (p.leaf d) (p.root d) := by rw [yl]
      _ = fderiv ℝ (q.leaf e) (q.root e) := by
        refine DFunLike.ext _ _ fun v => ?_
        rw [hl.opens.gradient, hr.opens.gradient, hl.mode, hr.mode]
        have hpt : p.point d p.center.x = q.point e q.center.x := by
          change (front p.face).chart (d.dir p.center) = (front q.face).chart (e.dir q.center)
          rw [eq, face]
        rw [hpt]
      _ = _ := by rw [yr]
  have pos : Positive full (hes (p.leaf d) y.2 - hes (q.leaf e) y.2) := by
    nth_rw 1 [yl]
    rw [yr]
    exact hp
  change Positive full (hes (g ∘ χ) z)
  have eχ : g ∘ χ = (g ∘ L.symm) ∘ L ∘ χ := by simp [Function.comp_def]
  rw [eχ]
  apply representative_test left right dh pos
  · exact congrArg L hz
  · exact L.contDiff.contDiffAt.comp z hc
  · rw [(L.hasFDerivAt.comp z (D hc).hasFDerivAt).fderiv]
    exact L.injective.comp hi
  · filter_upwards [h] with w hw
    change f (L.symm (L (χ w))) = f (L.symm (L _))
    rw [L.symm_apply_apply, L.symm_apply_apply, hw, hz]

/-- Hessian of the difference of the two height functions gives the rank test,
in arbitrary coordinates and in either direction. The result `RankTest` is phrased
to be usable directly with shots, i.e., as `Scene.RankTest` for books coming
from a scene and a joined pair of shots. -/
public theorem rank_of_graph (hm : 2 ≤ m) (hl : GraphHere m p d) (hr : GraphHere m q e)
    (face : p.face = q.face) (eq : d.dir p.center = e.dir q.center)
    (hne : p.hess d - q.hess e ≠ 0)
    (hf : full → Bijective (p.hess d - q.hess e)) :
    p.RankTest d q e full ∧ q.RankTest e p d full := by
  have hp : Positive full (p.hess d - q.hess e) := ⟨hne, hf⟩
  refine ⟨rank hm hl hr face eq hp, rank hm hr hl face.symm eq.symm ?_⟩
  rw [← neg_sub (p.hess d) (q.hess e)]
  exact hp.transfer (L := ContinuousLinearMap.id ℝ U) (c := -1) bijective_id
    (by norm_num) fun _ _ => by simp

end Patch

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Leaf
