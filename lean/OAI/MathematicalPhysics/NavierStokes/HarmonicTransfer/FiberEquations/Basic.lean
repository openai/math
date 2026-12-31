module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.OrderedFiberEquations
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Leibniz

/-!
# Calculus on pages

Elementary consequences of `Page.Sound`, through locality of the laws:
everything is compatible with pointwise agreement on patches, and we
can restrict or paste the loci where a set of equations holds.
To work with joins, we introduce
an equivalent description of the condition, using pairwise comparisons.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.FiberEquations

open Analysis.AsymptoticField

/-! ## Algebra of comparisons

Whether comparing two fields on a patch, reading on a second page,
or matching two traces along a join, the elementary agreement is
after a pair of ring homomorphisms.
-/

namespace ReadPair

variable {A B E : Type} [Ring A] [Ring B] [Ring E]
  {r : A →+* E} {s : B →+* E} {a a' : A} {b b' : B}

lemma zero : r 0 = s 0 := by rw [r.map_zero, s.map_zero]

lemma one : r 1 = s 1 := by rw [r.map_one, s.map_one]

lemma add (h : r a = s b) (h' : r a' = s b') : r (a + a') = s (b + b') := by
  rw [r.map_add, s.map_add, h, h']

lemma sub (h : r a = s b) (h' : r a' = s b') : r (a - a') = s (b - b') := by
  rw [r.map_sub, s.map_sub, h, h']

lemma mul (h : r a = s b) (h' : r a' = s b') : r (a * a') = s (b * b') := by
  rw [r.map_mul, s.map_mul, h, h']

lemma neg (h : r a = s b) : r (-a) = s (-b) := by rw [r.map_neg, s.map_neg, h]

lemma pow (h : r a = s b) (n : ℕ) : r (a ^ n) = s (b ^ n) := by rw [r.map_pow, s.map_pow, h]

end ReadPair

/-! ## Evaluation and agreement -/

namespace Page

variable [Scale]
variable {X B L E : Type} [NormedCommRing B] [NormedAlgebra 𝓒 B]
  [NormedCommRing L] [NormedAlgebra 𝓒 L] [NormedCommRing E]
  {p : Page X B L E} {s t : Set X}

section Calculus

section Evaluation
variable [TopologicalSpace X] [NormedAlgebra 𝓒 E] [p.Sound]
variable (p)

lemma continuous_ev (x) : Continuous (p.ev x) :=
  AddMonoidHomClass.continuous_of_bound _ 1 fun f =>
    (p.norm_ev_le x f).trans (one_mul _).symm.le

lemma continuous_lev (x b i y q) : Continuous (p.lev x b i y q) :=
  AddMonoidHomClass.continuous_of_bound _ 1 fun f =>
    (p.norm_lev_le x b i y q f).trans (one_mul _).symm.le

lemma ev_smul (x) (z : 𝓒) (f : B) : p.ev x (z • f) = z • p.ev x f := by
  rw [Algebra.smul_def, map_mul, ev_alg, ← Algebra.smul_def]

lemma lev_smul (x b i y q) (z : 𝓒) (f : L) :
    p.lev x b i y q (z • f) = z • p.lev x b i y q f := by
  rw [Algebra.smul_def, map_mul, lev_alg, ← Algebra.smul_def]

lemma lift_one : p.lift 1 = 1 :=
  extL (p := p) fun x hx b i y hy q hq => by
    rw [lev_lift _ _ _ hx hy hq, map_one, map_one]

lemma lift_mul (f g) : p.lift (f * g) = p.lift f * p.lift g :=
  p.extL fun x hx b i y hy q hq => by
    rw [lev_lift _ _ _ hx hy hq, map_mul, map_mul, lev_lift _ _ _ hx hy hq,
      lev_lift _ _ _ hx hy hq]

lemma lift_pow (f) (n : ℕ) : p.lift (f ^ n) = p.lift f ^ n :=
  p.extL fun x hx b i y hy q hq => by
    rw [lev_lift _ _ _ hx hy hq, map_pow, map_pow, lev_lift _ _ _ hx hy hq]

end Evaluation

namespace Base

variable {f g k k' : B}

lemma refl : p.Base s f f :=
  fun _ _ => rfl

lemma of_eq (h : f = g) : p.Base s f g := h ▸ refl

lemma symm (h : p.Base s f g) : p.Base s g f :=
  fun x hx => (h x hx).symm

lemma trans (h : p.Base s f g) (h' : p.Base s g k) : p.Base s f k :=
  fun x hx => (h x hx).trans (h' x hx)

lemma left (h : p.Base s f g) (e : f = k) : p.Base s k g := e ▸ h

lemma right (h : p.Base s f g) (e : g = k) : p.Base s f k := e ▸ h

lemma mono (h : p.Base s f g) (ht : t ⊆ s) : p.Base t f g :=
  fun x hx => h x (ht hx)

lemma add (h : p.Base s f g) (h' : p.Base s k k') : p.Base s (f + k) (g + k') :=
  fun x hx => ReadPair.add (h x hx) (h' x hx)

lemma sub (h : p.Base s f g) (h' : p.Base s k k') : p.Base s (f - k) (g - k') :=
  fun x hx => ReadPair.sub (h x hx) (h' x hx)

lemma mul (h : p.Base s f g) (h' : p.Base s k k') : p.Base s (f * k) (g * k') :=
  fun x hx => ReadPair.mul (h x hx) (h' x hx)

lemma neg (h : p.Base s f g) : p.Base s (-f) (-g) :=
  fun x hx => ReadPair.neg (h x hx)

lemma pow (h : p.Base s f g) (n : ℕ) : p.Base s (f ^ n) (g ^ n) :=
  fun x hx => ReadPair.pow (h x hx) n

lemma smul (h : p.Base s f g) (z : 𝓒) : p.Base s (z • f) (z • g) := by
  rw [Algebra.smul_def, Algebra.smul_def]
  exact refl.mul h

variable [TopologicalSpace X] [NormedAlgebra 𝓒 E] [p.Sound]

lemma dh (h : p.Base s f g) (hs : p.Patch s) (a) :
    p.Base s (p.dh a f) (p.dh a g) :=
  base_dh a hs h

lemma dt (h : p.Base s f g) (hs : p.Patch s) : p.Base s (p.dt f) (p.dt g) :=
  h.dh hs .time

lemma dx (h : p.Base s f g) (hs : p.Patch s) : p.Base s (p.dx f) (p.dx g) :=
  h.dh hs .space

lemma da (h : p.Base s f g) (hs : p.Patch s) : p.Base s (p.da f) (p.da g) :=
  h.dh hs .angle

lemma lift (h : p.Base s f g) (hs : s ⊆ p.dom) : p.Layer s (p.lift f) (p.lift g) :=
  fun x hx b i y hy q hq => by
    rw [lev_lift _ _ _ (hs hx) hy hq, lev_lift _ _ _ (hs hx) hy hq, h x hx]

end Base

namespace Layer

variable {f g k k' : L}

lemma refl : p.Layer s f f :=
  fun _ _ _ _ _ _ _ _ => rfl

lemma of_eq (h : f = g) : p.Layer s f g := h ▸ refl

lemma symm (h : p.Layer s f g) : p.Layer s g f :=
  fun x hx b i y hy q hq => (h x hx b i y hy q hq).symm

lemma trans (h : p.Layer s f g) (h' : p.Layer s g k) : p.Layer s f k :=
  fun x hx b i y hy q hq => (h x hx b i y hy q hq).trans (h' x hx b i y hy q hq)

lemma left (h : p.Layer s f g) (e : f = k) : p.Layer s k g := e ▸ h

lemma right (h : p.Layer s f g) (e : g = k) : p.Layer s f k := e ▸ h

lemma mono (h : p.Layer s f g) (ht : t ⊆ s) : p.Layer t f g :=
  fun x hx => h x (ht hx)

lemma add (h : p.Layer s f g) (h' : p.Layer s k k') : p.Layer s (f + k) (g + k') :=
  fun x hx b i y hy q hq => ReadPair.add (h x hx b i y hy q hq) (h' x hx b i y hy q hq)

lemma sub (h : p.Layer s f g) (h' : p.Layer s k k') : p.Layer s (f - k) (g - k') :=
  fun x hx b i y hy q hq => ReadPair.sub (h x hx b i y hy q hq) (h' x hx b i y hy q hq)

lemma mul (h : p.Layer s f g) (h' : p.Layer s k k') : p.Layer s (f * k) (g * k') :=
  fun x hx b i y hy q hq => ReadPair.mul (h x hx b i y hy q hq) (h' x hx b i y hy q hq)

lemma neg (h : p.Layer s f g) : p.Layer s (-f) (-g) :=
  fun x hx b i y hy q hq => ReadPair.neg (h x hx b i y hy q hq)

lemma pow (h : p.Layer s f g) (n : ℕ) : p.Layer s (f ^ n) (g ^ n) :=
  fun x hx b i y hy q hq => ReadPair.pow (h x hx b i y hy q hq) n

lemma smul (h : p.Layer s f g) (z : 𝓒) : p.Layer s (z • f) (z • g) := by
  rw [Algebra.smul_def, Algebra.smul_def]
  exact refl.mul h

variable [TopologicalSpace X] [NormedAlgebra 𝓒 E] [p.Sound]

lemma dh (h : p.Layer s f g) (hs : p.Patch s) (a) :
    p.Layer s (p.dhL a f) (p.dhL a g) :=
  layer_dh a hs h

lemma dt (h : p.Layer s f g) (hs : p.Patch s) : p.Layer s (p.dtL f) (p.dtL g) :=
  h.dh hs .time

lemma dx (h : p.Layer s f g) (hs : p.Patch s) : p.Layer s (p.dxL f) (p.dxL g) :=
  h.dh hs .space

lemma da (h : p.Layer s f g) (hs : p.Patch s) : p.Layer s (p.daL f) (p.daL g) :=
  h.dh hs .angle

lemma dq (h : p.Layer s f g) (hs : s ⊆ p.dom) : p.Layer s (p.dq f) (p.dq g) :=
  layer_dq hs h

end Layer

lemma Base.sub_zero {f g : B} : p.Base s (f - g) 0 ↔ p.Base s f g := by
  simp only [Base, map_sub, map_zero, sub_eq_zero]

lemma Layer.sub_zero {f g : L} : p.Layer s (f - g) 0 ↔ p.Layer s f g := by
  simp only [Layer, map_sub, map_zero, sub_eq_zero]

/-! ## Derivative notation -/

section Derivatives
variable [TopologicalSpace X] [NormedAlgebra 𝓒 E] [p.Sound]
variable (p)

lemma dt_mul (f g) : p.dt (f * g) = p.dt f * g + f * p.dt g :=
  p.dh_mul .time f g

lemma dt_one : p.dt 1 = 0 :=
  Leibniz.one p.dt_mul

lemma dx_mul (f g) : p.dx (f * g) = p.dx f * g + f * p.dx g :=
  p.dh_mul .space f g

lemma dx_one : p.dx 1 = 0 :=
  Leibniz.one p.dx_mul

lemma dx_pow (f) (n : ℕ) : p.dx (f ^ n) = n * f ^ (n - 1) * p.dx f :=
  Leibniz.pow p.dx_mul f n

lemma da_mul (f g) : p.da (f * g) = p.da f * g + f * p.da g :=
  p.dh_mul .angle f g

lemma da_one : p.da 1 = 0 :=
  Leibniz.one p.da_mul

lemma dtL_mul (f g) : p.dtL (f * g) = p.dtL f * g + f * p.dtL g :=
  p.dhL_mul .time f g

lemma dtL_one : p.dtL 1 = 0 :=
  Leibniz.one p.dtL_mul

lemma dtL_lift (f) : p.dtL (p.lift f) = p.lift (p.dt f) :=
  p.dhL_lift .time f

lemma dxL_mul (f g) : p.dxL (f * g) = p.dxL f * g + f * p.dxL g :=
  p.dhL_mul .space f g

lemma dxL_one : p.dxL 1 = 0 :=
  Leibniz.one p.dxL_mul

lemma dxL_lift (f) : p.dxL (p.lift f) = p.lift (p.dx f) :=
  p.dhL_lift .space f

lemma daL_mul (f g) : p.daL (f * g) = p.daL f * g + f * p.daL g :=
  p.dhL_mul .angle f g

lemma daL_one : p.daL 1 = 0 :=
  Leibniz.one p.daL_mul

lemma daL_lift (f) : p.daL (p.lift f) = p.lift (p.da f) :=
  p.dhL_lift .angle f

lemma dq_one : p.dq 1 = 0 :=
  Leibniz.one p.dq_mul

lemma dt_dx (f) : p.dt (p.dx f) = p.dx (p.dt f) :=
  p.dh_comm .time .space f

lemma dt_da (f) : p.dt (p.da f) = p.da (p.dt f) :=
  p.dh_comm .time .angle f

lemma dx_da (f) : p.dx (p.da f) = p.da (p.dx f) :=
  p.dh_comm .space .angle f

lemma dq_dtL (f) : p.dq (p.dtL f) = p.dtL (p.dq f) :=
  p.dq_dhL .time f

lemma dtL_dxL (f) : p.dtL (p.dxL f) = p.dxL (p.dtL f) :=
  p.dhL_comm .time .space f

lemma dtL_daL (f) : p.dtL (p.daL f) = p.daL (p.dtL f) :=
  p.dhL_comm .time .angle f

end Derivatives

section Material

variable (p) (l : Film L) (u : Thread L)

/-- CLM presentations of the derivative formulas. -/
def Dop : L →L[𝓒] L :=
  (p.dtL + l.u • p.dxL + l.v • p.daL + l.w • p.dq).copy (p.D l) rfl

def alongOp : L →L[𝓒] L :=
  (u.wx • p.dxL + u.wa • p.daL + u.wq • p.dq).copy (p.along u) rfl

lemma D_smul (α : 𝓒) (f) : p.D l (α • f) = α • p.D l f :=
  (p.Dop l).map_smul α f

lemma along_smul (α : 𝓒) (f) : p.along u (α • f) = α • p.along u f :=
  (p.alongOp u).map_smul α f

variable [TopologicalSpace X] [NormedAlgebra 𝓒 E] [p.Sound]

lemma D_mul (f g) : p.D l (f * g) = p.D l f * g + f * p.D l g :=
  ((Leibniz.axpy p.dtL_mul p.dxL_mul l.u).axpy p.daL_mul l.v).axpy p.dq_mul l.w f g

lemma along_mul (f g) : p.along u (f * g) = p.along u f * g + f * p.along u g :=
  ((Leibniz.mul p.dxL_mul u.wx).axpy p.daL_mul u.wa).axpy p.dq_mul u.wq f g

end Material

/-! ## Sites -/

/-- An evaluation site in the fiber or on the rims. -/
inductive Site [Scale]
  | inner
  | outer
  | layer (b : Block) (i : Strip) (y : 𝓡) (hy : y ∈ yBand.dom)
    (q : 𝓡) (hq : q ∈ qBand.dom)

namespace Site

abbrev face (p : LayerCharging.Face) (hy : p.y ∈ yBand.dom) : Site :=
  layer p.block p.strip p.y hy p.q p.q_mem

/-- The pairs at which values are required to coincide. -/
inductive Link : Site → Site → Prop
  | inner : Link (face .first zero_mem_yBand) .inner
  | outer : Link (face .last zero_mem_yBand) .outer
  | kiss {p p'} (k : LayerCharging.Kiss p p') : Link (face p k.y_left) (face p' k.y_right)

end Site

def site (p : Page X B L E) (x : X) : Site → (B × L × B →+* E)
  | .inner => (p.ev x).comp (RingHom.fst ..)
  | .outer => ((p.ev x).comp (RingHom.snd ..)).comp (RingHom.snd ..)
  | .layer b j y _ q _ => ((p.lev x b j y q).comp (RingHom.fst ..)).comp (RingHom.snd ..)

variable {i i' o o' : B} {f f' : L}

lemma site_congr (hi : p.Base s i i') (hf : p.Layer s f f') (ho : p.Base s o o')
    {x} (hx : x ∈ s) (a) :
    p.site x a (i, f, o) = p.site x a (i', f', o') := by
  cases a with
  | inner => exact hi x hx
  | outer => exact ho x hx
  | layer b j y hy q hq => exact hf x hx b j y hy q hq

lemma Joins.link (h : p.Joins s i f o) {x} (hx : x ∈ s) {a b : Site} (l : a.Link b) :
    p.site x a (i, f, o) = p.site x b (i, f, o) := by
  have e := h x hx
  cases l with
  | inner => exact e.inner
  | outer => exact e.outer
  | kiss k => exact e.kiss k

lemma joins_of_link (h : ∀ x ∈ s, ∀ (a b : Site), a.Link b →
    p.site x a (i, f, o) = p.site x b (i, f, o)) : p.Joins s i f o :=
  fun x hx => {
    inner := h x hx _ _ .inner
    outer := h x hx _ _ .outer
    kiss k := h x hx _ _ (.kiss k)
  }

namespace Joins

lemma mono (h : p.Joins s i f o) (ht : t ⊆ s) : p.Joins t i f o :=
  fun x hx => h x (ht hx)

lemma congr (h : p.Joins s i f o) (hi : p.Base s i i') (hf : p.Layer s f f')
    (ho : p.Base s o o') : p.Joins s i' f' o' :=
  joins_of_link fun _ hx a b l => by
    rw [← site_congr hi hf ho hx, ← site_congr hi hf ho hx, h.link hx l]

lemma inner (h : p.Joins s i f o) (h' : p.Joins s i' f o') : p.Base s i i' :=
  fun x hx => (h x hx).inner.symm.trans (h' x hx).inner

lemma outer (h : p.Joins s i f o) (h' : p.Joins s i' f o') : p.Base s o o' :=
  fun x hx => (h x hx).outer.symm.trans (h' x hx).outer

lemma one : p.Joins s 1 1 1 :=
  joins_of_link fun _ _ _ _ _ => ReadPair.one

lemma add (h : p.Joins s i f o) (h' : p.Joins s i' f' o') :
    p.Joins s (i + i') (f + f') (o + o') :=
  joins_of_link fun _ hx _ _ l => ReadPair.add (h.link hx l) (h'.link hx l)

lemma sub (h : p.Joins s i f o) (h' : p.Joins s i' f' o') :
    p.Joins s (i - i') (f - f') (o - o') :=
  joins_of_link fun _ hx _ _ l => ReadPair.sub (h.link hx l) (h'.link hx l)

lemma mul (h : p.Joins s i f o) (h' : p.Joins s i' f' o') :
    p.Joins s (i * i') (f * f') (o * o') :=
  joins_of_link fun _ hx _ _ l => ReadPair.mul (h.link hx l) (h'.link hx l)

lemma pow (h : p.Joins s i f o) (n : ℕ) : p.Joins s (i ^ n) (f ^ n) (o ^ n) :=
  joins_of_link fun _ hx _ _ l => ReadPair.pow (h.link hx l) n

end Joins

variable [TopologicalSpace X] [NormedAlgebra 𝓒 E] [p.Sound]

lemma site_lift {x : X} (hx : x ∈ p.dom) (a) (i : B) :
    p.site x a (i, p.lift i, i) = p.ev x i := by
  cases a with
  | layer _ _ _ hy _ hq => exact p.lev_lift _ _ _ hx hy hq
  | _ => rfl

lemma joins_lift (hs : s ⊆ p.dom) (i : B) : p.Joins s i (p.lift i) i :=
  joins_of_link fun _ hx _ _ _ => by rw [site_lift (hs hx), site_lift (hs hx)]

lemma site_smul (x a) (z : 𝓒) (i f o) :
    p.site x a (z • i, z • f, z • o) = z • p.site x a (i, f, o) := by
  cases a with
  | inner => exact p.ev_smul x z i
  | outer => exact p.ev_smul x z o
  | layer b j y _ q _ => exact p.lev_smul x b j y q z f

namespace Joins

lemma smul (h : p.Joins s i f o) (z : 𝓒) : p.Joins s (z • i) (z • f) (z • o) :=
  joins_of_link fun _ hx _ _ l => by rw [site_smul, site_smul, h.link hx l]

lemma dh (h : p.Joins s i f o) (hs : p.Patch s) (a) :
    p.Joins s (p.dh a i) (p.dhL a f) (p.dh a o) :=
  joins_dh a hs h

end Joins

variable (p)

lemma patch_dom : p.Patch p.dom := ⟨p.open_dom, Set.Subset.rfl⟩

lemma continuous_site (x a) : Continuous (p.site x a) := by
  cases a with
  | inner => exact (p.continuous_ev x).comp continuous_fst
  | outer => exact (p.continuous_ev x).comp continuous_snd.snd
  | layer b j y _ q _ => exact (p.continuous_lev x b j y q).comp continuous_snd.fst

variable {Y : Type*} [TopologicalSpace Y] (s)

lemma isClosed_base {f g : Y → B} (hf : Continuous f) (hg : Continuous g) :
    IsClosed {y | p.Base s (f y) (g y)} := by
  simp only [Base, Set.ofPred_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun _ =>
    isClosed_eq ((p.continuous_ev x).comp hf) ((p.continuous_ev x).comp hg)

lemma isClosed_layer {f g : Y → L} (hf : Continuous f) (hg : Continuous g) :
    IsClosed {y | p.Layer s (f y) (g y)} := by
  simp only [Layer, Set.ofPred_forall]
  repeat' apply isClosed_iInter; intro
  rename_i x _ b j y _ q _
  exact isClosed_eq ((p.continuous_lev x b j y q).comp hf)
    ((p.continuous_lev x b j y q).comp hg)

end Calculus

/-! ## Componentwise agreement -/

section Congruence

section
variable (p s)

abbrev WallEq := Wall.Rel (p.Base s)
abbrev FilmEq := Film.Rel (p.Layer s)
abbrev ThreadEq := Thread.Rel (p.Layer s)
abbrev RimEq := Rim.Rel (p.Base s)
abbrev StoryEq := Story.Rel (p.Base s) (p.Layer s)

abbrev TripBEq := Trip.Rel (p.Base s)
abbrev TripLEq := Trip.Rel (p.Layer s)

end

lemma WallEq.refl {f : Wall B} : p.WallEq s f f :=
  ⟨.refl, .refl, .refl, .refl⟩

lemma RimEq.refl {f : Rim B} : p.RimEq s f f :=
  ⟨.refl, .refl⟩

lemma TripBEq.refl {f : Trip B} : p.TripBEq s f f :=
  ⟨.refl, .refl, .refl⟩

section
variable {f g k : Story B L}

theorem StoryEq.of_all (hc : ∀ j, p.Layer s (f.cell j) (g.cell j))
    (hb : ∀ j, p.Base s (f.base j) (g.base j)) : p.StoryEq s f g :=
  Story.Rel.of_all hc hb

lemma StoryEq.refl : p.StoryEq s f f :=
  .of_all (fun _ => .refl) (fun _ => .refl)

lemma StoryEq.symm (h : p.StoryEq s f g) : p.StoryEq s g f :=
  .of_all (fun j => (h.cell j).symm) (fun j => (h.base j).symm)

lemma StoryEq.trans (h : p.StoryEq s f g) (h' : p.StoryEq s g k) : p.StoryEq s f k :=
  .of_all (fun j => (h.cell j).trans (h'.cell j)) (fun j => (h.base j).trans (h'.base j))

lemma StoryEq.mono (h : p.StoryEq s f g) (ht : t ⊆ s) : p.StoryEq t f g :=
  .of_all (fun j => (h.cell j).mono ht) (fun j => (h.base j).mono ht)

end

namespace TripBEq

variable {u u' : Trip B}

lemma square (h : p.TripBEq s u u') : p.Base s u.square u'.square :=
  ((h.r.pow _).add (h.z.pow _)).add (h.a.pow _)

end TripBEq

namespace TripLEq

variable {u u' v v' : Trip L}

lemma sub (h : p.TripLEq s u u') (g : p.TripLEq s v v') :
    p.TripLEq s (u - v) (u' - v') :=
  ⟨h.r.sub g.r, h.z.sub g.z, h.a.sub g.a⟩

lemma square (h : p.TripLEq s u u') : p.Layer s u.square u'.square :=
  ((h.r.pow _).add (h.z.pow _)).add (h.a.pow _)

end TripLEq

/-! ## Local quantities respect agreement -/

variable {w w' : Wall B} {l l' : Film L} {u u' : Thread L}
  {a a' h h' f f' : L}

lemma WallEq.r {i i'} (hw : p.WallEq s w w') (hi : p.Base s i i') :
    p.Base s (w.r i) (w'.r i') :=
  hw.R.add (hi.mul hw.nr)

lemma WallEq.z {i i'} (hw : p.WallEq s w w') (hi : p.Base s i i') :
    p.Base s (w.z i) (w'.z i') :=
  hw.Z.add (hi.mul hw.nz)

variable [TopologicalSpace X] [NormedAlgebra 𝓒 E] [p.Sound]

section
variable (hs : p.Patch s)

include hs

lemma r_congr (hw : p.WallEq s w w') (hh : p.Layer s h h') :
    p.Layer s (p.r w h) (p.r w' h') :=
  (hw.R.lift hs.sub).add (hh.mul (hw.nr.lift hs.sub))

lemma z_congr (hw : p.WallEq s w w') (hh : p.Layer s h h') :
    p.Layer s (p.z w h) (p.z w' h') :=
  (hw.Z.lift hs.sub).add (hh.mul (hw.nz.lift hs.sub))

lemma jac_congr (hw : p.WallEq s w w') (hh : p.Layer s h h') :
    p.Layer s ((p.wall w).jac p.dxL h) ((p.wall w').jac p.dxL h') := by
  have nr := hw.nr.lift hs.sub
  have nz := hw.nz.lift hs.sub
  have er := ((hw.R.lift hs.sub).dx hs).add (hh.mul (nr.dx hs))
  have ez := ((hw.Z.lift hs.sub).dx hs).add (hh.mul (nz.dx hs))
  exact (r_congr hs hw hh).mul ((nr.mul ez).sub (nz.mul er))

lemma D_congr (hu : p.Layer s l.u l'.u) (hv : p.Layer s l.v l'.v)
    (hq : p.Layer s l.w l'.w) (hf : p.Layer s f f') :
    p.Layer s (p.D l f) (p.D l' f') :=
  (((hf.dt hs).add (hu.mul (hf.dx hs))).add (hv.mul (hf.da hs))).add
    (hq.mul (hf.dq hs.sub))

lemma velocity_congr (hw : p.WallEq s w w') (hu : p.Layer s l.u l'.u)
    (hv : p.Layer s l.v l'.v) (hq : p.Layer s l.w l'.w) (hh : p.Layer s l.h l'.h) :
    p.TripLEq s (p.velocity w l) (p.velocity w' l') := by
  have hr := r_congr hs hw hh
  exact ⟨D_congr hs hu hv hq hr, D_congr hs hu hv hq (z_congr hs hw hh), hr.mul hv⟩

lemma accel_congr (hw : p.WallEq s w w') (hu : p.Layer s l.u l'.u)
    (hv : p.Layer s l.v l'.v) (hq : p.Layer s l.w l'.w) (hh : p.Layer s l.h l'.h) :
    p.TripLEq s (p.accel w l) (p.accel w' l') := by
  have g := velocity_congr hs hw hu hv hq hh
  exact ⟨(D_congr hs hu hv hq g.r).sub (g.a.mul hv), D_congr hs hu hv hq g.z,
    (D_congr hs hu hv hq g.a).add (g.r.mul hv)⟩

lemma continuity_congr (g : p.FilmEq s l l') :
    p.Layer s (p.continuity l) (p.continuity l') :=
  (((g.m.dt hs).add ((g.m.mul g.u).dx hs)).add ((g.m.mul g.v).da hs)).add
    ((g.m.mul g.w).dq hs.sub)

lemma along_congr (hx : p.Layer s u.wx u'.wx) (ha : p.Layer s u.wa u'.wa)
    (hq : p.Layer s u.wq u'.wq) (hf : p.Layer s f f') :
    p.Layer s (p.along u f) (p.along u' f') :=
  ((hx.mul (hf.dx hs)).add (ha.mul (hf.da hs))).add (hq.mul (hf.dq hs.sub))

lemma tangent_congr (hw : p.WallEq s w w') (hh : p.Layer s h h')
    (hx : p.Layer s u.wx u'.wx) (ha : p.Layer s u.wa u'.wa)
    (hq : p.Layer s u.wq u'.wq) :
    p.TripLEq s (p.tangent w h u) (p.tangent w' h' u') := by
  have hr := r_congr hs hw hh
  exact ⟨along_congr hs hx ha hq hr, along_congr hs hx ha hq (z_congr hs hw hh), hr.mul ha⟩

lemma direction_congr (hw : p.WallEq s w w') (hh : p.Layer s h h')
    (hu : p.ThreadEq s u u') :
    p.TripLEq s (p.direction w h u) (p.direction w' h' u') := by
  have g := tangent_congr hs hw hh hu.wx hu.wa hu.wq
  exact ⟨hu.k.mul g.r, hu.k.mul g.z, hu.k.mul g.a⟩

lemma tension_congr (hw : p.WallEq s w w') (ha : p.Layer s a a') (hh : p.Layer s h h')
    (hu : p.ThreadEq s u u') :
    p.TripLEq s (p.tension w a h u) (p.tension w' a' h' u') := by
  have g := direction_congr hs hw hh hu
  exact ⟨ha.mul ((along_congr hs hu.wx hu.wa hu.wq g.r).sub (g.a.mul hu.wa)),
    ha.mul (along_congr hs hu.wx hu.wa hu.wq g.z),
    ha.mul ((along_congr hs hu.wx hu.wa hu.wq g.a).add (g.r.mul hu.wa))⟩

variable {i i' φ φ' : B} {v v' : Trip B}

lemma flux_congr (hw : p.WallEq s w w') (hi : p.Base s i i') (hv : p.TripBEq s v v') :
    p.Base s (w.flux p.dx p.da i v) (w'.flux p.dx p.da i' v') := by
  have hr := hw.r hi
  have er := (hw.R.dx hs).add (hi.mul (hw.nr.dx hs))
  have ez := (hw.Z.dx hs).add (hi.mul (hw.nz.dx hs))
  have hh := hr.mul ((ez.mul hv.r).sub (er.mul hv.z))
  have hx := hr.mul ((hw.nr.mul hv.z).sub (hw.nz.mul hv.r))
  have ha := ((hw.nr.mul ez).sub (hw.nz.mul er)).mul hv.a
  exact (hh.sub (hx.mul (hi.dx hs))).sub (ha.mul (hi.da hs))

lemma kin_congr (hw : p.WallEq s w w') (hi : p.Base s i i') (hv : p.TripBEq s v v') :
    p.Base s (p.kin w i v) (p.kin w' i' v') :=
  (flux_congr hs hw hi hv).sub (flux_congr hs hw hi
    ⟨(hw.r hi).dt hs, (hw.z hi).dt hs, .refl⟩)

lemma bern_congr (hw : p.WallEq s w w') (hi : p.Base s i i') (hφ : p.Base s φ φ')
    (hv : p.TripBEq s v v') :
    p.Base s (p.bern w i φ v) (p.bern w' i' φ' v') :=
  (((hφ.dt hs).neg.add (hv.r.mul ((hw.r hi).dt hs))).add
    (hv.z.mul ((hw.z hi).dt hs))).sub (hv.square.smul _)

end

/-! ## Transporting local laws -/

variable {F F' : Trip L} {i i' o o' : Rim B} {S S' : Story B L}
  {φ φ' : B} {v v' : Trip B}

section
omit [TopologicalSpace X] [NormedAlgebra 𝓒 E] [p.Sound]

lemma Round.mono (g : p.Round s w) (ht : t ⊆ s) : p.Round t w :=
  ⟨g.R.mono ht, g.Z.mono ht, g.nr.mono ht, g.nz.mono ht⟩

lemma Static.mono (g : p.Static s w) (ht : t ⊆ s) : p.Static t w :=
  ⟨g.R.mono ht, g.Z.mono ht, g.nr.mono ht, g.nz.mono ht⟩

lemma Pressure.mono (g : p.Pressure s w h F f) (ht : t ⊆ s) : p.Pressure t w h F f :=
  ⟨g.axial.mono ht, g.angular.mono ht, g.strip.mono ht⟩

lemma Mechanics.mono (g : p.Mechanics s w l F i o) (ht : t ⊆ s) : p.Mechanics t w l F i o :=
  ⟨g.round.mono ht, g.height.mono ht, g.pressure.mono ht, g.vol.mono ht, g.mass.mono ht,
    g.momentum.mono ht⟩

lemma Strung.mono (g : p.Strung s w l u) (ht : t ⊆ s) : p.Strung t w l u :=
  ⟨g.wx.mono ht, g.wa.mono ht, g.wq.mono ht, g.norm.mono ht⟩

lemma Laws.mono (g : p.Laws s w a S) (ht : t ⊆ s) : p.Laws t w a S :=
  ⟨g.mech.mono ht, g.strung.mono ht⟩

lemma Meets.mono (g : p.Meets s w i φ v) (ht : t ⊆ s) : p.Meets t w i φ v :=
  ⟨g.pressure.mono ht, g.kin.mono ht⟩

end

lemma Round.congr (g : p.Round s w) (hs : p.Patch s) (hw : p.WallEq s w w') :
    p.Round s w' :=
  ⟨(hw.R.symm.da hs).trans g.R, (hw.Z.symm.da hs).trans g.Z, (hw.nr.symm.da hs).trans g.nr,
    (hw.nz.symm.da hs).trans g.nz⟩

lemma Pressure.congr (g : p.Pressure s w h F f) (hs : p.Patch s)
    (hw : p.WallEq s w w') (hh : p.Layer s h h') (hF : p.TripLEq s F F')
    (hf : p.Layer s f f') : p.Pressure s w' h' F' f' := by
  have r := r_congr hs hw hh
  have z := z_congr hs hw hh
  exact {
    axial := (((hf.dx hs).add ((r.dx hs).mul hF.r)).add
      ((z.dx hs).mul hF.z)).symm.trans g.axial
    angular := ((((hf.da hs).add ((r.da hs).mul hF.r)).add
      ((z.da hs).mul hF.z)).add (r.mul hF.a)).symm.trans g.angular
    strip := (((hf.dq hs.sub).add ((r.dq hs.sub).mul hF.r)).add
      ((z.dq hs.sub).mul hF.z)).symm.trans g.strip
  }

lemma Mechanics.congr (g : p.Mechanics s w l F i o) (hs : p.Patch s)
    (hw : p.WallEq s w w') (hl : p.FilmEq s l l') (hF : p.TripLEq s F F')
    (hi : p.RimEq s i i') (ho : p.RimEq s o o') : p.Mechanics s w' l' F' i' o' where
  round := g.round.congr hs hw
  height := g.height.congr hi.h hl.h ho.h
  pressure := g.pressure.congr hi.p hl.p ho.p
  vol := ((jac_congr hs hw hl.h).mul (hl.h.dq hs.sub)).symm.trans
    (g.vol.trans (Layer.refl.mul hl.m))
  mass := (continuity_congr hs hl).symm.trans g.mass
  momentum := g.momentum.congr hs hw hl.h
    ((accel_congr hs hw hl.u hl.v hl.w hl.h).sub hF) hl.p

lemma Strung.congr (g : p.Strung s w l u) (hs : p.Patch s)
    (hw : p.WallEq s w w') (hl : p.FilmEq s l l') (hu : p.ThreadEq s u u') :
    p.Strung s w' l' u' where
  wx := (D_congr hs hl.u hl.v hl.w hu.wx).symm.trans
    (g.wx.trans (along_congr hs hu.wx hu.wa hu.wq hl.u))
  wa := (D_congr hs hl.u hl.v hl.w hu.wa).symm.trans
    (g.wa.trans (along_congr hs hu.wx hu.wa hu.wq hl.v))
  wq := (D_congr hs hl.u hl.v hl.w hu.wq).symm.trans
    (g.wq.trans (along_congr hs hu.wx hu.wa hu.wq hl.w))
  norm := ((tangent_congr hs hw hl.h hu.wx hu.wa hu.wq).square.mul
    (hu.k.pow 2)).symm.trans g.norm

lemma Laws.congr (g : p.Laws s w a S) (hs : p.Patch s)
    (hw : p.WallEq s w w') (ha : p.Layer s a a') (hS : p.StoryEq s S S') :
    p.Laws s w' a' S' where
  mech := g.mech.congr hs hw hS.film (tension_congr hs hw ha hS.film.h hS.thread)
    hS.inner hS.outer
  strung := g.strung.congr hs hw hS.film hS.thread

lemma Meets.congr (g : p.Meets s w i φ v) (hs : p.Patch s)
    (hw : p.WallEq s w w') (hi : p.RimEq s i i') (hφ : p.Base s φ φ')
    (hv : p.TripBEq s v v') : p.Meets s w' i' φ' v' where
  pressure := hi.p.symm.trans (g.pressure.trans (bern_congr hs hw hi.h hφ hv))
  kin := (kin_congr hs hw hi.h hv).symm.trans g.kin

end Congruence

/-! ## Pasting laws -/

variable {f g : L} {x y : B} {w : Wall B} {F : Trip L} {u : Film L} {T : Thread L}
  {i o : Rim B} {S S' : Story B L} {V : Trip B}

theorem Base.union (h : p.Base s x y) (k : p.Base t x y) :
    p.Base (s ∪ t) x y :=
  fun a ha => Or.elim ha (h a) (k a)

theorem Layer.union (h : p.Layer s f g) (k : p.Layer t f g) :
    p.Layer (s ∪ t) f g :=
  fun a ha => Or.elim ha (h a) (k a)

theorem Joins.union (h : p.Joins s x f y) (k : p.Joins t x f y) :
    p.Joins (s ∪ t) x f y :=
  fun a ha => Or.elim ha (h a) (k a)

theorem Round.union (h : p.Round s w) (k : p.Round t w) :
    p.Round (s ∪ t) w :=
  ⟨h.R.union k.R, h.Z.union k.Z, h.nr.union k.nr, h.nz.union k.nz⟩

theorem Pressure.union (h : p.Pressure s w f F g) (k : p.Pressure t w f F g) :
    p.Pressure (s ∪ t) w f F g :=
  ⟨h.axial.union k.axial, h.angular.union k.angular, h.strip.union k.strip⟩

theorem Strung.union (h : p.Strung s w u T) (k : p.Strung t w u T) :
    p.Strung (s ∪ t) w u T :=
  ⟨h.wx.union k.wx, h.wa.union k.wa, h.wq.union k.wq, h.norm.union k.norm⟩

theorem Mechanics.union (h : p.Mechanics s w u F i o) (k : p.Mechanics t w u F i o) :
    p.Mechanics (s ∪ t) w u F i o :=
  ⟨h.round.union k.round, h.height.union k.height, h.pressure.union k.pressure,
    h.vol.union k.vol, h.mass.union k.mass, h.momentum.union k.momentum⟩

theorem Laws.union (h : p.Laws s w f S) (k : p.Laws t w f S) :
    p.Laws (s ∪ t) w f S :=
  ⟨h.mech.union k.mech, h.strung.union k.strung⟩

theorem Meets.union (h : p.Meets s w i x V) (k : p.Meets t w i x V) :
    p.Meets (s ∪ t) w i x V :=
  ⟨h.pressure.union k.pressure, h.kin.union k.kin⟩

theorem StoryEq.union (h : p.StoryEq s S S') (k : p.StoryEq t S S') :
    p.StoryEq (s ∪ t) S S' :=
  of_all (fun j => (h.cell j).union (k.cell j)) (fun j => (h.base j).union (k.base j))

end Page

end HarmonicTransfer.FiberEquations

end

end OAI.MathematicalPhysics.NavierStokes
