module

public import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Certificate
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Spec
public import OAI.MathematicalPhysics.NewtonianGravity.Extension
public import OAI.MathematicalPhysics.NewtonianGravity.Bound

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Contract

open Set Filter Metric Cplx
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.Two.Fast

variable {d : ℕ} {m : Machine d}

local notation "E" => PC d
local notation "Ec" => Cplx E

/-! ## Engine -/

section

/-- Spatial domain, width `t`. We will stick to one width throughout iteration. -/
def tube {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (t : ℝ) (K : Set X) :
    Set (Cplx X) :=
  thickening t (ofReal '' K)

/-- Analytic parameter family and window. -/
structure Fam (m : Machine d) where
  P : Type
  [normed : NormedAddCommGroup P]
  [space : NormedSpace ℝ P]
  [fd : FiniteDimensional ℝ P]
  T : P → Table m
  center : P
  width : ℝ
  width_pos : 0 < width

attribute [instance] Fam.normed Fam.space Fam.fd

/-- Observation such as a table entry or an intermediate read. -/
abbrev Obs (m : Machine d) := Table m → E ≃ E

def lookup (e : m.Edge) (b : Bool) : Obs m :=
  fun T => orient b (T e)

/-- Uniform bound on a tube. -/
def OnTube (l : ℕ) (t : ℝ) (K : Set E) (f : Ec → Ec) (C : ℝ) : Prop :=
  ∀ z ∈ tube t K, CBound l f z C

namespace Fam
variable (A : Fam m)

def zone : Set (Cplx A.P) :=
  ball (ofReal A.center) A.width

def centerPoint : A.zone := ⟨ofReal A.center, mem_ball_self A.width_pos⟩

def domain (t : ℝ) (K : Set E) : Set (Cplx A.P × Ec) :=
  A.zone ×ˢ tube t K

/-- Canonical complex evaluation of a family of maps. -/
def eval (f : Obs m) (p : Cplx A.P) (z : Ec) : Ec :=
  extend (fun y => f (A.T y.1) y.2) (prodEquiv.symm (p, z))

def scale (s : Scheme m) (p : Cplx A.P) : ℂ :=
  realEquiv (extend (fun y => s.factor (A.T y)) p)

/-- Such evaluation varies holomorphically on the product domain. -/
def Evol (t : ℝ) (K : Set E) (f : Obs m) : Prop :=
  AnalyticOnNhd ℂ (Function.uncurry (A.eval f)) (A.domain t K)

/-- Family after one step. -/
def next (s : Scheme m) : Fam m := { A with T := fun z => s.step (A.T z) }

def level (s : Scheme m) (i : ℕ) : Fam m :=
  { A with T := fun z => s.level (A.T z) i }

def Flat : Prop := ∀ p, A.T p = nominal

/-- Qualitative conditions for a single family. -/
structure Regular (t : ℝ) : Prop where
  regular : ∀ p ∈ ball A.center A.width, (A.T p).Regular
  hol : ∀ e b, A.Evol t e.K (lookup e b)

end Fam

/-- One evaluation parameter in a family. -/
structure Trial (m : Machine d) where
  family : Fam m
  arg : family.zone

def Fam.base (A : Fam m) : Trial m := ⟨A, A.centerPoint⟩

def Trial.next (p : Trial m) (s : Scheme m) : Trial m := ⟨p.family.next s, p.arg⟩

def Trial.eval (p : Trial m) (f : Obs m) := p.family.eval f p.arg

def Trial.scale (p : Trial m) (s : Scheme m) := p.family.scale s p.arg

/-- Two evaluations. -/
structure Pair (m : Machine d) where
  left : Trial m
  right : Trial m

def Pair.next (r : Pair m) (s : Scheme m) : Pair m :=
  ⟨r.left.next s, r.right.next s⟩

def Pair.diff (r : Pair m) (f : Obs m) : Ec → Ec :=
  r.left.eval f - r.right.eval f

/-- Difference norm in the tables (space derivatives *only*). -/
def Pair.Close (r : Pair m) (l : ℕ) (t δ : ℝ) : Prop :=
  ∀ e b, OnTube l t e.K (r.diff (lookup e b)) δ

/-- Basic admissibility. We control parameter oscillation on an entire window,
so that even off the real parameters we can enter the next tube by a contracting
read. -/
structure Fam.Good (A : Fam m) (k : ℕ) (t ε : ℝ) : Prop extends A.Regular t where
  small (p : A.zone) : ∀ e b, OnTube k t e.K (A.eval (lookup e b) p - id) ε
  osc (p : A.zone) : Pair.Close ⟨⟨A, p⟩, A.base⟩ (k - 1) t (ε * t)

/-- Real and imaginary components. -/
def proj {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (c : Bool) :
    Cplx X →L[ℝ] X :=
  if c then imL else reL

namespace Pair
variable (r : Pair m)

/-- Which secants we want to estimate. We can compare any two admissible
families in order `k-1`, or an admissible family against the nominal in order
`k`. In either case on the right we have an extra derivative. -/
structure Usable (k l : ℕ) (t ε : ℝ) : Prop where
  left : r.left.family.Good k t ε
  right : r.right.family.Good k t ε
  order : l = k - 1 ∨ (l = k ∧ r.right.family.Flat)

/-- The forward-entry difference, restricted to real spatial arguments
and projected onto a component. -/
def gap (c : Bool) (e : m.Edge) (x : E) : E :=
  proj c (r.diff (lookup e false) (ofReal x))

/-- Strong norm: heavily penalize sharing defects, somewhat less heavily the
nonconstant parts on special classes. For these additional checks only the
forward entries, on the real spatial patches, are needed. `p` is a small weight. -/
structure Strong (a : Sharing m) (p : ℝ) (l : ℕ) (t δ : ℝ) : Prop where
  close : r.Close l t (δ / 2)
  shared (c : Bool) {e f} : a.rel e f →
    ∀ x ∈ e.K, CBound l (r.gap c e - r.gap c f) x (p ^ 2 * δ)
  special (c : Bool) {e} : a.special e →
    ∃ v, ∀ x ∈ e.K, CBound l (fun y => r.gap c e y - v) x (p * δ)

end Pair

/-- The observations from `Scheme.Bounds`. -/
inductive Watch (s : Scheme m) (port : Door d) (M : ℝ) : Obs m → Set E → Prop
  | table (e : m.Edge) (b : Bool) : Watch s port M (lookup e b) e.K
  | emb (p : m.Phase) : Watch s port M (fun T => s.emb T p) m.disk
  | link (b : Bool) : Watch s port M (fun T => s.link T b) (port.band M b)
  | place (e : m.Edge) (u) (a : m.Edge) : u ++ [a] <+: s.sub e →
      Watch s port M (fun T => s.place T e u) e.K
  | linkPlace (b : Bool) (u) (a : m.Edge) : u ++ [a] <+: s.linkPath b →
      Watch s port M (fun T => s.linkPlace T b u) (port.band M b)

variable {s : Scheme m} {q : Request d} {port : Door d} {M : ℝ}

theorem bounds_of_watch {B : Obs m → E → Prop}
    (h : ∀ ⦃f K⦄, Watch s port M f K → ∀ x ∈ K, B f x) :
    s.Bounds q M B (port.band M) where
  table e b := h (.table e b)
  emb p := h (.emb p)
  link b := h (.link b)
  place e u a hu := h (.place e u a hu)
  linkPlace b u a hu := h (.linkPlace b u a hu)

/-- Finite stability: applied to any one sufficiently good family (or pair).
All constants here may depend on the particular scheme. -/
structure Works (s : Scheme m) (q : Problem d) (port : Door d) (M θ : ℝ)
    (k : ℕ) (t ε a B : ℝ) : Prop where
  safe {A : Fam m} : A.Good k t ε → s.Safe q.q M θ (A.T A.center) (port.band M)
  step {A : Fam m} : A.Good k t ε → (A.next s).Regular t
  scale {A : Fam m} : A.Good k t ε → AnalyticOnNhd ℂ (A.scale s) A.zone
  obs {A : Fam m} : A.Good k t ε → ∀ {f K}, Watch s port M f K →
    A.Evol (a * t) K f ∧ ∀ p : A.zone, OnTube k (a * t) K (A.eval f p) B
  compare {l} {r : Pair m} {δ : ℝ} :
    r.Usable k l t ε → r.Close l t δ → 0 < δ →
    ‖r.left.scale s - r.right.scale s‖ ≤ B * δ ∧
      ∀ {f K}, Watch s port M f K → OnTube l (a * t) K (r.diff f) (B * δ)

/-- Central contraction test at this radix. -/
def Shrinks (s : Scheme m) (k : ℕ) (t ε : ℝ)
    (a : Sharing m) (p μ : ℝ) : Prop :=
  ∀ {l} {r : Pair m} {δ : ℝ},
    r.Usable k l t ε → r.Strong a p l t δ → 0 < δ →
    (r.next s).Strong a p l t (δ * μ)

/-- A scheme suited to iteration with decay exponent D. Positive cap
`ε` for admissibility, simultaneous on all tube widths up to the cap. -/
structure Prepared (s : Scheme m) (q : Problem d) (port : Door d) (M θ : ℝ) (k D : ℕ) where
  plan : s.Planned q.q M q.patch q.holes (port.model M)
  ε : ℝ
  a : ℝ
  B : ℝ
  sh : Sharing m
  p : ℝ
  hε : 0 < ε
  ha : 0 < a
  hB : 0 < B
  hp : p ∈ Ioc (0 : ℝ) 1
  works : ∀ {t}, t ∈ Ioc (0 : ℝ) ε → Works s q port M θ k t ε a B
  shrinks : ∀ {t}, t ∈ Ioc (0 : ℝ) ε → Shrinks s k t ε sh p (M⁻¹ ^ D)

end

/-! ## Basic facts -/

open scoped Topology

variable {s : Scheme m}
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {t t' ε C : ℝ} {l k : ℕ}

theorem eventually_Ioc {b : ℝ} (hb : 0 < b) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc (0 : ℝ) b := Ioc_mem_nhdsGT hb

theorem around_compact {Z : Type} [PseudoMetricSpace Z] {K : Set Z}
    {P : Z → Prop} (hK : IsCompact K) (h : ∀ x ∈ K, ∀ᶠ z in 𝓝 x, P z) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ z ∈ thickening t K, P z := by
  have hs : K ⊆ interior {z | P z} := fun x hx => mem_interior_iff_mem_nhds.mpr (h x hx)
  obtain ⟨b, hb, h⟩ := hK.exists_thickening_subset_open isOpen_interior hs
  exact (eventually_Ioc hb).mono fun _ ht _ hz =>
    interior_subset (h (thickening_mono ht.2 _ hz))

theorem real_compact {K : Set X} (hK : IsCompact K) : IsCompact (ofReal '' K) :=
  hK.image ofRealL.continuous

theorem around_tube {K : Set X} {P : Cplx X → Prop} (hK : IsCompact K)
    (h : ∀ x ∈ K, ∀ᶠ z in 𝓝 (ofReal x), P z) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ z ∈ tube t K, P z := by
  apply around_compact (real_compact hK)
  rintro _ ⟨x, hx, rfl⟩; exact h x hx

/-! ### Complex domains -/

section
variable {K K' : Set X} {z : Cplx X} {x : X}

theorem tube_mem : z ∈ tube t K ↔ ∃ x ∈ K, dist z (ofReal x) < t := by
  rw [tube, mem_thickening_iff, exists_mem_image]

theorem tube_open : IsOpen (tube t K) := isOpen_thickening

theorem tube_nhds (hz : z ∈ tube t K) : tube t K ∈ 𝓝 z := tube_open.mem_nhds hz

theorem tube_ball (hx : x ∈ K) : ball (ofReal x) t ⊆ tube t K :=
  fun _ hz => tube_mem.mpr ⟨_, hx, hz⟩

theorem tube_real (ht : 0 < t) (hx : x ∈ K) : ofReal x ∈ tube t K :=
  tube_ball hx (mem_ball_self ht)

theorem tube_add (hz : ‖z‖ < t) (hx : x ∈ K) : z + ofReal x ∈ tube t K :=
  tube_ball hx (by rwa [mem_ball, dist_eq_norm, add_sub_cancel_right])

theorem tube_mono (htt : t ≤ t') (hK : K ⊆ K') : tube t K ⊆ tube t' K' := by
  intro y hy
  obtain ⟨x, hx, hy⟩ := tube_mem.mp hy
  exact tube_mem.mpr ⟨_, hK hx, hy.trans_le htt⟩

theorem tube_convex (hK : Convex ℝ K) : Convex ℝ (tube t K) :=
  (hK.linear_image ofRealL.toLinearMap).thickening _

end

/-- Open, and contains the vertical segment down to the real slice. -/
structure Vertical (U : Set (Cplx X)) : Prop where
  op : IsOpen U
  seg {z} : z ∈ U → segment ℝ (ofReal z.re) z ⊆ U

namespace Vertical

variable {U : Set (Cplx X)} {V : Set (Cplx Y)}

theorem ball {x : X} : Vertical (ball (ofReal x) t) := by
  refine ⟨isOpen_ball, fun {z} hz => (convex_ball ..).segment_subset ?_ hz⟩
  rw [mem_ball, dist_eq_norm, ← ofReal_sub, norm_ofReal]
  rw [mem_ball, dist_eq_norm] at hz
  exact (norm_re_le (z - ofReal x)).trans_lt hz

theorem tube {K : Set X} : Vertical (tube t K) := by
  refine ⟨tube_open, fun {z} hz => ?_⟩
  obtain ⟨x, hx, hz⟩ := tube_mem.mp hz
  exact (ball.seg hz).trans (tube_ball hx)

theorem prod (h : Vertical U) (h' : Vertical V) :
    Vertical (prodEquiv ⁻¹' (U ×ˢ V)) := by
  refine ⟨(h.op.prod h'.op).preimage prodEquiv.continuous, fun {z} hz => ?_⟩
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  exact ⟨h.seg hz.1 ⟨a, b, ha, hb, hab, rfl⟩, h'.seg hz.2 ⟨a, b, ha, hb, hab, rfl⟩⟩

/-- An extension on the domain is automatically equal to the canonical one. -/
theorem eq {f : X → Y} {g : Cplx X → Cplx Y}
    (h : Vertical U) (hg : AnalyticOnNhd ℂ g U)
    (he : ∀ x, ofReal x ∈ U → g (ofReal x) = ofReal (f x)) :
    EqOn (extend f) g U := by
  intro z hz
  have hm := h.seg hz (left_mem_segment ℝ _ _)
  have hm' := (ofRealL.continuous.continuousAt (x := z.re)).eventually
    (eventually_mem_set.mpr (h.op.mem_nhds hm))
  have : Continues f g z := ⟨hg.mono (h.seg hz), hm'.mono he⟩
  exact this.eq
end Vertical

/-- `ABound` by exhibiting a bounded extension. -/
theorem analytic_bound {x : X} {f : X → Y} {g : Cplx X → Cplx Y}
    (hg : AnalyticOnNhd ℂ g (ball (ofReal x) t))
    (he : ∀ x', ofReal x' ∈ ball (ofReal x) t → g (ofReal x') = ofReal (f x'))
    (hb : ∀ z ∈ ball (ofReal x) t, ‖g z‖ ≤ C) :
    ABound t f x C := by
  have eq := Vertical.ball.eq hg he
  refine ⟨hg.congr isOpen_ball eq.symm, fun z hz => ?_⟩
  rw [eq hz]; exact hb z hz

theorem analytic_prod {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {f : Cplx X × Cplx Y → Z} {z : Cplx (X × Y)}
    (h : AnalyticAt ℂ f (prodEquiv z)) :
    AnalyticAt ℂ (f ∘ prodEquiv) z :=
  h.comp (prodEquiv.analyticAt z)

/-! ### Models of an observation -/

variable {A : Fam m} {K K' : Set (PC d)} {f g : Obs m}

/-- Holomorphic model (on such a domain extension is always unique). -/
structure Fam.Model (A : Fam m) (t : ℝ) (K : Set E) (f : Obs m)
    (F : Cplx A.P → Ec → Ec) : Prop where
  hol : AnalyticOnNhd ℂ (Function.uncurry F) (A.domain t K)
  real (p : A.P) (x : E) : ofReal p ∈ A.zone → ofReal x ∈ tube t K →
    F (ofReal p) (ofReal x) = ofReal (f (A.T p) x)

namespace Fam

theorem real_zone {p : A.P} : ofReal p ∈ A.zone ↔ p ∈ ball A.center A.width := by
  rw [zone, mem_ball, dist_eq_norm, ← ofReal_sub, norm_ofReal, mem_ball, dist_eq_norm]

theorem eval_real (A : Fam m) (f : Obs m) (p : A.P) (x : E) :
    A.eval f (ofReal p) (ofReal x) = ofReal (f (A.T p) x) :=
  extend_ofReal (fun y : A.P × E => f (A.T y.1) y.2) (p, x)

theorem scale_real (A : Fam m) (s : Scheme m) (p : A.P) :
    A.scale s (ofReal p) = (s.factor (A.T p) : ℂ) := by
  rw [scale, extend_ofReal]; rfl

theorem Evol.model (h : A.Evol t K f) : A.Model t K f (A.eval f) :=
  ⟨h, fun _ _ _ _ => eval_real ..⟩

theorem Evol.mono (h : A.Evol t K f) (ht : t' ≤ t) (hK : K' ⊆ K) :
    A.Evol t' K' f :=
  fun z hz => h z ⟨hz.1, tube_mono ht hK hz.2⟩

theorem Evol.at_arg (h : A.Evol t K f) {p : Cplx A.P} (hp : p ∈ A.zone)
    {z : Ec} (hz : z ∈ tube t K) :
    AnalyticAt ℂ (A.eval f p) z :=
  (h (p, z) ⟨hp, hz⟩).comp (analyticAt_const.prod analyticAt_id)

namespace Model

variable {F G : Cplx A.P → Cplx (PC d) → Cplx (PC d)}

theorem eq (h : A.Model t K f F) {p : Cplx A.P} (hp : p ∈ A.zone)
    {z : Ec} (hz : z ∈ tube t K) : A.eval f p z = F p z := by
  let u (y : A.P × E) := f (A.T y.1) y.2
  let v := Function.uncurry F ∘ prodEquiv
  have hv : Vertical (prodEquiv ⁻¹' A.domain t K) := Vertical.ball.prod Vertical.tube
  have hhol : AnalyticOnNhd ℂ v (prodEquiv ⁻¹' A.domain t K) :=
    fun y hy => analytic_prod (h.hol _ hy)
  exact hv.eq (f := u) hhol (fun y hy => h.real y.1 y.2 hy.1 hy.2)
    (x := prodEquiv.symm (p, z)) ⟨hp, hz⟩

theorem evol (h : A.Model t K f F) : A.Evol t K f :=
  h.hol.congr (isOpen_ball.prod tube_open)
    (fun _ hz => (h.eq hz.1 hz.2).symm)

theorem trans (hf : A.Model t K f F) (hg : A.Model t' K' g G)
    (hm : ∀ p ∈ A.zone, MapsTo (F p) (tube t K) (tube t' K')) :
    A.Model t K (fun T => (f T).trans (g T)) (fun p z => G p (F p z)) := by
  constructor
  · rintro ⟨p, z⟩ hz
    exact (hg.hol (p, F p z) ⟨hz.1, hm p hz.1 hz.2⟩).comp_of_eq
      (analyticAt_fst.prod (hf.hol _ hz)) rfl
  · intro p x hp hx
    have hm := hm _ hp hx
    rw [hf.real p x hp hx] at hm ⊢
    exact hg.real _ _ hp hm

end Model

/-! ### The nominal family -/

theorem Flat.id_model (h : A.Flat) (hf : f nominal = Equiv.refl _) :
    A.Model t K f (fun _ => id) := by
  refine ⟨fun _ _ => analyticAt_snd, fun p x _ _ => ?_⟩
  rw [h, hf]; rfl

theorem Flat.eval_id (h : A.Flat) (hf : f nominal = Equiv.refl _)
    {p : Cplx A.P} (hp : p ∈ A.zone) : A.eval f p = id := by
  funext z
  exact (h.id_model (t := dist z (ofReal 0) + 1) (K := univ) hf).eq hp
    (tube_mem.mpr ⟨0, trivial, lt_add_one _⟩)

theorem Flat.lookup (h : A.Flat) (p : A.zone) (e : m.Edge) (b : Bool) :
    A.eval (lookup e b) p = id :=
  h.eval_id (orient_nominal ..) p.property

theorem Flat.good (h : A.Flat) (ht : 0 ≤ t) (hε : 0 ≤ ε) : A.Good k t ε := by
  refine ⟨⟨fun p _ => ?_, fun e b => ?_⟩, fun p e b => ?_, fun p e b => ?_⟩
  · rw [h]
    exact (root_nominal (k := 0) hε).regular
  · exact (h.id_model (orient_nominal b e)).evol
  · rw [h.lookup, sub_self]
    exact fun _ _ => CBound.zero.mono hε
  · change OnTube _ _ _ (A.eval _ p - A.eval _ A.centerPoint) _
    rw [h.lookup, h.lookup, sub_self]
    exact fun _ _ => CBound.zero.mono (mul_nonneg hε ht)

def nom (A : Fam m) : Fam m := { A with T := fun _ => nominal }

theorem flat_nom : A.nom.Flat := fun _ => rfl

end Fam

namespace Trial

/-- Comparison with the nominal family. -/
def refPair (p : Trial m) : Pair m := ⟨p, ⟨p.family.nom, p.arg⟩⟩

/-- Comparison with the center evaluation. -/
def oscPair (p : Trial m) : Pair m := ⟨p, p.family.base⟩

variable (p : Trial m)

theorem usable_ref (h : p.family.Good k t ε) (ht : 0 ≤ t) (hε : 0 ≤ ε) :
    p.refPair.Usable k k t ε :=
  ⟨h, Fam.flat_nom.good ht hε, .inr ⟨rfl, Fam.flat_nom⟩⟩

theorem usable_osc (h : p.family.Good k t ε) : p.oscPair.Usable k (k - 1) t ε :=
  ⟨h, h, .inl rfl⟩

theorem diff_ref (e : m.Edge) (b : Bool) :
    p.refPair.diff (lookup e b) = p.eval (lookup e b) - id :=
  congrArg (_ - ·) (p.family.flat_nom.lookup p.arg e b)

theorem close_ref (h : p.family.Good k t ε) : p.refPair.Close k t ε := by
  intro e b
  rw [diff_ref]
  exact h.small p.arg e b

theorem close_osc (h : p.family.Good k t ε) : p.oscPair.Close (k - 1) t (ε * t) :=
  h.osc p.arg

theorem next_ref {q : Request d} {M : ℝ} {patch holes port}
    (hp : s.Planned q M patch holes port) :
    (p.refPair.next s) = (p.next s).refPair := by
  exact congrArg (fun T => (⟨p.next s, ⟨{ p.family with T := fun _ => T }, p.arg⟩⟩ : Pair m))
    hp.step_nominal

end Trial

/-! ### Restriction of derivative bounds -/

theorem proj_le (c : Bool) (z : Cplx X) : ‖proj c z‖ ≤ ‖z‖ := by
  cases c
  · exact norm_re_le _
  · exact norm_im_le _

theorem proj_norm (c : Bool) : ‖proj (X := X) c‖ ≤ 1 :=
  (proj c).opNorm_le_bound zero_le_one fun z => (proj_le c z).trans (one_mul _).ge

theorem ofReal_norm : ‖(ofRealL : X →L[ℝ] Cplx X)‖ ≤ 1 :=
  ofRealL.opNorm_le_bound zero_le_one fun x => (norm_ofReal x).le.trans (one_mul _).ge

section
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {x : X}

theorem bound_clm {f : X → Y} (h : CBound k f x C) {L : Y →L[ℝ] Z} (hL : ‖L‖ ≤ 1) :
    CBound k (fun y => L (f y)) x C :=
  (h.clm L).mono (mul_le_of_le_one_left h.nonneg hL)

theorem bound_proj {f : X → Cplx Y} (c : Bool) (h : CBound k f x C) :
    CBound k (fun y => proj c (f y)) x C :=
  bound_clm h (proj_norm c)

theorem bound_ofReal {f : X → Y} (h : CBound k f x C) :
    CBound k (fun y => ofReal (f y)) x C :=
  bound_clm h ofReal_norm

theorem bound_restrict {f : Cplx X → Y} (h : CBound k f (ofReal x) C) :
    CBound k (fun y => f (ofReal y)) x C :=
  h.comp_clm (z := x) ofReal_norm

theorem bound_shift_restrict {f : Cplx X → Y} {z : Cplx X}
    (h : CBound k f (z + ofReal x) C) :
    CBound k (fun y => f (z + ofReal y)) x C :=
  bound_restrict h.translate

theorem bound_real {f : Cplx X → Cplx Y} (h : CBound k f (ofReal x) C)
    {g : X → Y} (he : ∀ y, f (ofReal y) = ofReal (g y)) :
    CBound k g x C :=
  (bound_proj false (bound_restrict h)).congr
    (Eventually.of_forall fun y => congrArg re (he y).symm)

variable [CompleteSpace Y]

/-- Recover bounds on the complex space with at most a fixed factor. -/
theorem bound_complex {f : Cplx X → Cplx Y} {z : Cplx X}
    (h : CBound k (fun y => f (z + ofReal y)) x C)
    (hf : AnalyticAt ℂ f (z + ofReal x)) :
    CBound k f (z + ofReal x) (2 ^ k * C) := by
  rw [← add_zero x] at h
  have h0 : CBound k (fun y => f (z + ofReal (x + y))) 0 C :=
    h.translate
  apply cbound_ofReal hf.contDiffAt
  exact h0.congr (Eventually.of_forall fun y => by simp only [ofReal_add, add_assoc])

theorem bound_complex_real {f : Cplx X → Cplx Y} {g : X → Y}
    (hg : CBound k g x C) (hf : AnalyticAt ℂ f (ofReal x))
    (he : ∀ y, f (ofReal y) = ofReal (g y)) :
    CBound k f (ofReal x) (2 ^ k * C) := by
  rw [← zero_add (ofReal x)] at hf ⊢
  refine bound_complex ((bound_ofReal hg).congr (Eventually.of_forall fun y => ?_)) hf
  exact (congrArg f (zero_add _)).trans (he y)

end

namespace OnTube

variable {f : Cplx (PC d) → Cplx (PC d)} {D : ℝ}

theorem mono (h : OnTube k t K f C) (hC : C ≤ D) : OnTube k t K f D :=
  fun _ hz => (h _ hz).mono hC

theorem of_le (h : OnTube k t K f C) (hk : l ≤ k) : OnTube l t K f C :=
  fun _ hz => (h _ hz).of_le hk

theorem shrink (h : OnTube k t K f C) (ht : t' ≤ t) (hK : K' ⊆ K) :
    OnTube k t' K' f C :=
  fun _ hz => h _ (tube_mono ht hK hz)

end OnTube

/-! ### Strong pairs -/

namespace Pair

variable {r : Pair m} {δ δ' p : ℝ} {sh : Sharing m}

theorem Usable.le (h : r.Usable k l t ε) : l ≤ k := by
  rcases h.order with rfl | ⟨rfl, _⟩
  · exact Nat.sub_le ..
  · exact le_rfl

theorem Usable.ge (h : r.Usable k l t ε) : k - 1 ≤ l := by
  rcases h.order with rfl | ⟨rfl, _⟩
  · exact le_rfl
  · exact Nat.sub_le ..

theorem Close.mono (h : r.Close l t δ) (hδ : δ ≤ δ') : r.Close l t δ' :=
  fun e b => (h e b).mono hδ

theorem Strong.weak (h : r.Strong sh p l t δ) (hδ : 0 ≤ δ) : r.Close l t δ :=
  h.close.mono (half_le_self hδ)

theorem Close.gap (h : r.Close l t δ) (ht : 0 < t) (c : Bool)
    {e : m.Edge} {x : E} (hx : x ∈ e.K) : CBound l (r.gap c e) x δ :=
  bound_proj c (bound_restrict (h e false _ (tube_real ht hx)))

/-- Anyone can meet the strong pair test, paying a fixed factor. -/
theorem Close.strong (h : r.Close l t (p ^ 2 / 2 * δ))
    (hp : p ∈ Ioc (0 : ℝ) 1) (ht : 0 < t) (hδ : 0 ≤ δ) : r.Strong sh p l t δ := by
  have hp2 : p ^ 2 ≤ p := by rw [sq]; exact mul_le_of_le_one_right hp.1.le hp.2
  have eq : p ^ 2 / 2 * δ = p ^ 2 * δ / 2 := div_mul_eq_mul_div ..
  rw [eq] at h
  constructor
  · exact h.mono ((div_le_div_iff_of_pos_right zero_lt_two).mpr
       (mul_le_of_le_one_left hδ (hp2.trans hp.2)))
  · intro c e g heg x hx
    have hxg : x ∈ g.K := by rw [← sh.version heg]; exact hx
    exact ((h.gap ht c hx).sub (h.gap ht c hxg)).mono (add_halves _).le
  · intro c e _
    refine ⟨0, fun x hx => ?_⟩
    simp only [sub_zero]
    exact (h.gap ht c hx).mono ((half_le_self (mul_nonneg (sq_nonneg p) hδ)).trans
      (mul_le_mul_of_nonneg_right hp2 hδ))

end Pair
end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Contract
