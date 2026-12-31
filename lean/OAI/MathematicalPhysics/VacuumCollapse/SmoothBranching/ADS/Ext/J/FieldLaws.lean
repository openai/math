module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldTransform
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldFrames
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldBand
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.DetHessian
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.WaveWBaseActionCore

/-!
# Rules for Einstein linearization and slots

Specification of the linear toolkit at a rest metric. See ADS jfabric
(hard slots, pinning and lifting), jbelt, janchor (slope Ward),
and F E2/4/12. In particular:

* L and second variation here are on actual fields. Profiles needn't
  be presented in any particular spectral expansion.
* For the Green identity we also give the specified current derived
  from first variation. The slope (speed) identities hold not
  just at resonance but throughout an isolated band, as the pin
  transports exactly by modulation.
* Clean solves are unique irrespective of the particular band used to
  construct them. Moreover in the setting of band solvers, we get liftability
  in families automatically, even for `answer` defined using choice.
* A `site` here is the plane site translation acting on fields (without
  freezing lower order terms of the actual metric). It's particularly
  useful for moving through wide pitch ranges within a hard test.

See `ProfileTheory` for application.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc
open scoped ComplexConjugate

variable [Zoom]

local notation "VF" => K4 → Fin 4 → KC

set_option genSizeOf false
set_option genInjectivity false

namespace Rest

variable (G : Rest)

/-- Current bilinear piece: variation along `u` with `v` fixed. -/
def bcur (u v : MF) (X : K4) : Fin 4 → KC :=
  WAction.Raw.dJ (WAction.jet G.gc X, (G.gc X)⁻¹, G.mu X)
    (WAction.jet u X) (WAction.jet v X)

/-- Symplectic current density. -/
def cur (u v : MF) : VF :=
  G.bcur u v - G.bcur v u

/-! ## Rest toolkit -/

/-- Regular fields at a valid background. -/
structure BackgroundLaw : Prop where
  reg_gc : Reg G.gc
  still_gc : Still G.gc
  sym_gc : SymF G.gc
  reg_mu : Reg G.mu
  still_mu : Still G.mu
  mu_ne_zero (X) : G.mu X ≠ 0
  reg_mu_inv : Reg (fun X => (G.mu X)⁻¹)
  reg_inv : Reg (fun X => (G.gc X)⁻¹)
  reg_base (i) : Reg (fun X => G.base X i)
  still_base (i) : Still (fun X => G.base X i)
  metricAt (X) : EE.Spot.IsMetricAt G.g X
  metricAt_c (X) : EE.Spot.IsMetricAt G.gc X
  volumeAt (X) : EE.Spot.IsVolumeAt G.gc G.mu X
  density_zero {X} (h : G.Vacuum X) : EE.Spot.density (G.lam : KC) G.mu G.gc X = 0
  div_L {u X} (hu : Reg u) (su : SymF u) (h : G.Vacuum X) :
    EE.Spot.divDen G.gc (G.L u) X = 0
  L_lie {u : VF} (hu : Reg u) :
    G.L (EE.Spot.lieCov u G.gc) =
      EE.Spot.lieDen u (EE.Spot.density (G.lam : KC) G.mu G.gc)
  profile_lie {u : VF} {l} (hu : Profile l u) : Profile l (EE.Spot.lieCov u G.gc)
  sym_lie (u : VF) : SymF (EE.Spot.lieCov u G.gc)

/-- Linear and quadratic variation rules. -/
structure HessLaw : Prop where
  L_zero : G.L 0 = 0
  L_add {u v} (hu : Reg u) (hv : Reg v) : G.L (u + v) = G.L u + G.L v
  L_sub {u v} (hu : Reg u) (hv : Reg v) : G.L (u - v) = G.L u - G.L v
  L_smul {u} (hu : Reg u) (c : KC) : G.L (c • u) = c • G.L u
  L_bar {u} (hu : Reg u) : G.L (bar u) = bar (G.L u)
  reg_L {u} (hu : Reg u) : Reg (G.L u)
  sym_L {u} (hu : Reg u) (su : SymF u) : SymF (G.L u)
  flo_L {l u} (hu : Reg u) (fu : Flo l u) : Flo l (G.L u)
  short_L {u} (hu : Reg u) (qu : Short u) : Short (G.L u)
  profile_L {l u} (hu : Profile l u) : Profile l (G.L u)
  D2_comm (u v) : G.D2 u v = G.D2 v u
  D2_zero (v) : G.D2 0 v = 0
  D2_add {u v} (hu : Reg u) (hv : Reg v) (w) : G.D2 (u + v) w = G.D2 u w + G.D2 v w
  D2_smul {u} (hu : Reg u) (c : KC) (w) : G.D2 (c • u) w = c • G.D2 u w
  D2_bar {u v} (hu : Reg u) (hv : Reg v) : G.D2 (bar u) (bar v) = bar (G.D2 u v)
  reg_D2 {u v} (hu : Reg u) (hv : Reg v) : Reg (G.D2 u v)
  sym_D2 {u v} (hu : Reg u) (hv : Reg v) (su : SymF u) (sv : SymF v) : SymF (G.D2 u v)
  flo_D2 {l m u v} (hu : Reg u) (hv : Reg v) (fu : Flo l u) (fv : Flo m v) :
    Flo (l + m) (G.D2 u v)
  short_D2 {u} (hu : Reg u) (qu : Short u) (v) : Short (G.D2 u v)

/-- Covariance under the basic transformations, including for `D2`. -/
structure CovarianceLaw : Prop where
  -- Penrose dilation
  pen {a} (ha : a ≠ 0) : (G.pen a).Valid
  pen_vacuum {a} (ha : a ≠ 0) (X) :
    (G.pen a).Vacuum X ↔ G.Vacuum (dil a X)
  pen_gc (a) : (G.pen a).gc = penF a G.gc
  pen_mu {a} (ha : a ≠ 0) (X) : (G.pen a).mu X = G.mu (dil a X)
  pen_gaussian (hg : G.Gaussian) {a} (ha : a ≠ 0) : (G.pen a).Gaussian
  L_pen {a u} (ha : a ≠ 0) (hu : Reg u) (su : SymF u) :
    (G.pen a).L (penF a u) = penDen a (G.L u)
  D2_pen {a u v} (ha : a ≠ 0) (hu : Reg u) (hv : Reg v) (su : SymF u) (sv : SymF v) :
    (G.pen a).D2 (penF a u) (penF a v) = penDen a (G.D2 u v)
  -- reversal
  rev_gc (hg : G.Reversible) : revF G.gc = G.gc
  rev_mu (hg : G.Reversible) (X) : G.mu (rev X) = G.mu X
  L_rev (hg : G.Reversible) {u} (hu : Reg u) (su : SymF u) :
    G.L (revF u) = revF (G.L u)
  D2_rev (hg : G.Reversible) {u v} (hu : Reg u) (hv : Reg v) (su : SymF u) (sv : SymF v) :
    G.D2 (revF u) (revF v) = revF (G.D2 u v)
  lie_rev (hg : G.Reversible) {u : VF} (hu : Reg u) :
    revF (EE.Spot.lieCov u G.gc) =
      EE.Spot.lieCov (fun X i => revWeight i • u (rev X) i) G.gc
  -- site
  site {p : Plane} {w} (hp : p.Valid w) (d) : (G.site p d).Valid
  site_reversible (hg : G.Reversible) {p : Plane} {w} (hp : p.Valid w) (d) :
    (G.site p d).Reversible
  site_vacuum {p : Plane} {w} (hp : p.Valid w) (d X) :
    (G.site p d).Vacuum X ↔ G.Vacuum (p.site d X)
  site_gc {p : Plane} {w} (hp : p.Valid w) (d) :
    (G.site p d).gc = p.siteF d G.gc
  site_mu {p : Plane} {w} (hp : p.Valid w) (d X) :
    (G.site p d).mu X = G.mu (p.site d X)
  L_site {p : Plane} {w} (hp : p.Valid w) (d) {u} (hu : Reg u) (su : SymF u) :
    (G.site p d).L (p.siteF d u) = p.siteDen d (G.L u)
  D2_site {p : Plane} {w} (hp : p.Valid w) (d) {u v}
    (hu : Reg u) (hv : Reg v) (su : SymF u) (sv : SymF v) :
    (G.site p d).D2 (p.siteF d u) (p.siteF d v) = p.siteDen d (G.D2 u v)

/-- Current conservation, pairing and slope form. In the last rule,
`t` can be the time in any frame; no validity hypothesis on it. -/
structure CurrentLaw : Prop where
  bcur_eq (u v X i) :
    G.bcur u v X i =
      let g := G.gc
      let μ := G.mu X
      let r := (g X)⁻¹
      (EE.boundary
        (EE.duo μ (EE.linVol μ r (u X)))
        (EE.duoM r (EE.linInv r (u X)))
        (fun a => EE.duoM (EE.Spot.dm g X a) (EE.Spot.dm u X a))
        (EE.duoM (v X) 0) (fun a => EE.duoM (EE.Spot.dm v X a) 0)
        i).snd
  bcur_add_left {u v} (hu : Reg u) (hv : Reg v) (w) :
    G.bcur (u+v) w = G.bcur u w + G.bcur v w
  bcur_add_right {u v} (hu : Reg u) (hv : Reg v) (w) :
    G.bcur w (u+v) = G.bcur w u + G.bcur w v
  bcur_smul_left {u} (hu : Reg u) (c : KC) (w) :
    G.bcur (c • u) w = c • G.bcur u w
  bcur_smul_right {u} (hu : Reg u) (c : KC) (w) :
    G.bcur w (c • u) = c • G.bcur w u
  reg_bcur {u v} (hu : Reg u) (hv : Reg v) : Reg (G.bcur u v)
  short_bcur {u v} (hu : Reg u) (hv : Reg v) (h : Short u ∨ Short v) : Short (G.bcur u v)
  flo_bcur {l m u v} (hu : Reg u) (hv : Reg v) (fu : Flo l u) (fv : Flo m v) :
    Flo (l + m) (G.bcur u v)
  profile_bcur {l m u v} (hu : Profile l u) (hv : Profile m v) :
    Profile (l + m) (G.bcur u v)
  div_cur {u v} (hu : Reg u) (hv : Reg v) (su : SymF u) (sv : SymF v) (X) :
    ∑ i, Cal.D i (fun Y => G.cur u v Y i) X =
      EE.pair (u X) (G.L v X) - EE.pair (v X) (G.L u X)
  couple_L {l u v} (hu : Reg u) (hv : Reg v) (fu : Flo (-l) u) (fv : Flo l v)
    (su : SymF u) (sv : SymF v) (h : Short u ∨ Short v) :
    couple u (G.L v) = couple v (G.L u)
  listen_L {l u v} (hu : Profile l u) (hv : Profile l v)
    (su : SymF u) (sv : SymF v) :
    listen u (G.L v) = listen (G.L u) v
  profile_strike {l u} (hu : Profile l u) (f : Frame) :
    Profile l (G.strike f.t u)
  cur_strike {l u v} (hu : Profile l u) (hv : Profile l v)
    (su : SymF u) (sv : SymF v) (f : Frame) :
    pave (fun X => ∑ i, ((Cal.D i f.t X : K) : KC) * G.cur (bar u) (KC.I • v) X i)
      = listen u (G.strike f.t v)

/-- A useful uniform bound on solve spaces: one common support radius
and regularity width. -/
structure Boxed (r w : ℝ) (S : MF → Prop) : Prop where
  zero : S 0
  support {u} : S u → ∀ X, u X ≠ 0 → Price r (X 2)
  width {u} : S u → UniformZ w u

/-- Slot manipulations, slope identity and parameter lifting. -/
structure SlotLaw : Prop where
  answer_of_clean {l Y f a u s} (h : G.Clean l Y f a u s) :
    G.answer Y f a = (u,s)
  -- linearity
  clean_add {l Y f a u s g b v t}
    (h : G.Clean l Y f a u s) (i : G.Clean l Y g b v t) :
    G.Clean l Y (f+g) (a+b) (u+v) (s+t)
  clean_sub {l Y f a u s g b v t}
    (h : G.Clean l Y f a u s) (i : G.Clean l Y g b v t) :
    G.Clean l Y (f-g) (a-b) (u-v) (s-t)
  clean_smul {l Y f a u s} (h : G.Clean l Y f a u s) (c : KC) :
    G.Clean l Y (c • f) (c*a) (c • u) (c*s)
  clean_bar {l Y f a u s} (h : G.Clean l Y f a u s) :
    G.Clean (-l) (bar Y) (bar f) (conj a) (bar u) (conj s)
  clean_rev (hg : G.Reversible) {l Y f a u s} (h : G.Clean l Y f a u s) :
    G.Clean (-l) (revF Y) (revF f) a (revF u) s
  clean_pin_smul {l Y f a u s} (h : G.Clean l Y f a u s) {c : KC} (hc : c ≠ 0) :
    G.Clean l (c • Y) f (conj c * a) u (s/c)
  -- listening on a restricted solve: equivalent tested equation
  listen_solution {l Y f a u s} (h : G.Solution l Y f a u s)
    {v} (hv : Profile l v) (sv : Light v) :
    listen (G.L v) u + listen v f = s * listen v Y
  sec_solution {l Y f a u s X z} (h : G.Solution l Y f a u s)
    (k : G.Solution l Y 0 1 X z) :
    s = listen X f + z * a
  col_impedance {l Y X z} (h : G.Clean l Y 0 1 X z) :
    z = (G.impedance Y : KC)
  -- identify solutions and use estimates
  answer_solution {l Y S c} (P : G.Pass l Y S c) {f a u s}
    (h : G.Solution l Y f a u s) (hu : S u) (hf : Profile l f) :
    G.answer Y f a = (u,s)
  price_solution {l Y S c} (P : G.Pass l Y S c) {f a u s}
    (h : G.Solution l Y f a u s) (hu : S u) (hf : S f) (sf : SymF f)
    {p} (pf : Price p f) (pa : Price p a) :
    Price (p-c) (u,s)
  -- vary a column along temporal frequency
  impedance_dif (f : Frame) {l : Label} {Y : MF} {X : K → MF} {d : K → K} {r : ℝ}
    (h : ∀ δ ∈ disc r 0,
      G.Solution (f.lab (δ,0) + l) (f.modulate δ Y) 0 1 (X δ) (d δ : KC))
    (hd : HolAt d 0)
    (hX : LiftsOn (Function.uncurry X) (disc r 0 ×ˢ Set.univ)) :
    ((difZ d 0 1 : K) : KC) = listen (X 0) (G.strike f.t (X 0))
  -- joint liftability of answers (both components) for arbitrary
  -- families of solve spaces with fixed support bound, regularity and loss
  liftsOn_answer {A R : Type} [Reps A R] {s : Set A}
    {l : A → Label} {Y f : A → MF} {a : A → KC}
    {S : A → MF → Prop} {r w c : ℝ}
    (box : ∀ t ∈ s, Boxed r w (S t))
    (pass : ∀ t ∈ s, G.Pass (l t) (Y t) (S t) c)
    (ll : LiftsOn l s)
    (yl : LiftsOn (Function.uncurry Y) (s ×ˢ Set.univ))
    (fl : LiftsOn (Function.uncurry f) (s ×ˢ Set.univ))
    (al : LiftsOn a s)
    (hf : ∀ t ∈ s, S t (f t)) (sf : ∀ t ∈ s, SymF (f t))
    (ha : ∀ t ∈ s, Y t = 0 → a t = 0) :
    LiftsOn (Function.uncurry fun t => (G.answer (Y t) (f t) (a t)).1) (s ×ˢ Set.univ) ∧
      LiftsOn (fun t => (G.answer (Y t) (f t) (a t)).2) s

/-- Rest toolkit, all laws together. -/
structure FieldLaws : Prop extends BackgroundLaw G, HessLaw G, CovarianceLaw G,
    CurrentLaw G, SlotLaw G

end Rest

/-! ## Site translations -/

/-- Site rules at a valid plane. See also covariance in the rest kit.
A site change is nonlinear, so to transport *uniform* regularity we can
ask for bounded normal support or a still field. -/
structure SiteLaw (p : Plane) : Prop where
  reg_site (d) : Reg (p.site d)
  reg_jac (d) : Reg (Cal.Jac (p.site d))
  still_jac (d) : Still (Cal.Jac (p.site d))
  -- scalar change of variables
  still_centered {A : Type} {u : K4 → A} (hu : Still u) (d) : Still (p.centered d u)
  flo_centered {A : Type} [SMul KC A] {l} {u : K4 → A} (hu : Flo l u) (d) :
    Flo (p.retune d l) (p.centered d u)
  short_centered {A : Type} [Zero A] {u : K4 → A} (hu : Short u) (d) :
    Short (p.centered d u)
  reg_centered {A R : Type} [Zero A] [Arcs A] [Reps A R]
    {u : K4 → A} (hu : Reg u) (h : Short u ∨ Still u) (d) :
    Reg (p.centered d u)
  profile_centered {A R : Type} [Zero A] [SMul KC A] [Arcs A] [Reps A R]
    {l} {u : K4 → A} (hu : Profile l u) (d) :
    Profile (p.retune d l) (p.centered d u)
  pave_centered {u : K4 → KC} (hu : Profile 0 u) (d) :
    pave (p.centered d u) = pave u
  -- tensors
  zero_siteF (u : MF) : p.siteF 0 u = u
  add_siteF (u : MF) (c d) :
    p.siteF (c+d) u = p.siteF d (p.siteF c u)
  rev_siteF (u : MF) (d) :
    revF (p.siteF d u) = p.siteF d (revF u)
  reg_siteF {u : MF} (hu : Reg u) (h : Short u ∨ Still u) (d) :
    Reg (p.siteF d u)
  flo_siteF {u : MF} {l} (hu : Flo l u) (d) :
    Flo (p.retune d l) (p.siteF d u)
  profile_siteF {u : MF} {l} (hu : Profile l u) (d) :
    Profile (p.retune d l) (p.siteF d u)
  bar_siteF (u : MF) (d) : bar (p.siteF d u) = p.siteF d (bar u)
  sym_siteF {u : MF} (hu : SymF u) (d) : SymF (p.siteF d u)
  zero_siteDen (u : MF) : p.siteDen 0 u = u
  add_siteDen (u : MF) (c d) :
    p.siteDen (c+d) u = p.siteDen d (p.siteDen c u)
  rev_siteDen (u : MF) (d) :
    revF (p.siteDen d u) = p.siteDen d (revF u)
  reg_siteDen {u : MF} (hu : Reg u) (h : Short u ∨ Still u) (d) :
    Reg (p.siteDen d u)
  flo_siteDen {u : MF} {l} (hu : Flo l u) (d) :
    Flo (p.retune d l) (p.siteDen d u)
  profile_siteDen {u : MF} {l} (hu : Profile l u) (d) :
    Profile (p.retune d l) (p.siteDen d u)
  bar_siteDen (u : MF) (d) : bar (p.siteDen d u) = p.siteDen d (bar u)
  sym_siteDen {u : MF} (hu : SymF u) (d) : SymF (p.siteDen d u)
  light_siteF {u : MF} (hu : Light u) (d) : Light (p.siteF d u)
  keepOff_siteDen (u : MF) (d) :
    keepOff 1 (p.siteDen d (keepOff 1 u)) = keepOff 1 (p.siteDen d u)
  pair_site (u v : MF) (d X) :
    EE.pair (p.siteF d u X) (p.siteDen d v X) = EE.pair (u (p.site d X)) (v (p.site d X))
  listen_site {u v : MF} {l} (hu : Profile l u) (hv : Profile l v) (d) :
    listen (p.siteF d u) (p.siteDen d v) = listen u v

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
