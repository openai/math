module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.KernelDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.SlopeDefs


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory MonoidalCategory

namespace BSD.P2.Tape
open H SharedCat

variable {A : Arith}

/-- Passing the thin section tests for the orbit `f`. -/
def Passes (T : Tape A) (F : Level) {X : A.C} (f : TimeAxis → Cut X) {w : ℝ}
    (Y : Cut (T.obj w ⊗ X)) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ z {p : Profile}, p.Basic → p.AtLevel F → p.Within F z δ →
    dirDist Y (cylL (T.kernel w p) X ⊔ cylR _ (f z)) ≤ p.mu * ε

variable (T : Tape A)

/-- A way to recognize codes, intrinsically (without mentioning local reduction).
We can `resolve` the family of cuts to arbitrarily high accuracy by reading a
single clear cut in a moving fibre, i.e., modulo a kernel translating with the point. -/
structure Photograph {X : A.C} (f : TimeAxis → Cut X) : Prop where
  scale (z) : Rational (f z) ∧ cutDeg (f z) = z.R * cutDeg (f 1)
  resolve : ∀ ε > 0, ∃ (w : ℝ) (p : Profile) (Y : Cut (T.obj w ⊗ X)),
    0 ≤ p ∧ 0 < p.mu ∧ p.mu ≤ w ∧ Clear Y ∧ ∀ z,
      let k := cylL (T.kernel w (p.right z)) X
      dist (k ⊔ cylR _ (f z)) (k ⊔ Y) ≤ p.mu * ε

/-- In a neutral coefficient bundle, `f` is a core family at level F for `s`.
Our definition doesn't assume a specific family of local reduction operations
(`Shifts`); with any that work with `T`, we'll prove equivalence to the
germ definition. -/
structure Orbit (F : Level) {X : A.C} (s : Cut X) (f : TimeAxis → Cut X) : Prop where
  one : f 1 = s
  factors : Function.FactorsThrough f F.resTime
  core_family : f ∈ closure {g | T.Photograph g}

open scoped Classical

/-- In a neutral coefficient bundle, cut with a core orbit at F. -/
def Core (F : Level) {X : A.C} (s : Cut X) : Prop :=
  ∃ f, T.Orbit F s f

/-- Right translation on core cuts. -/
def tr (z : TimeAxis) {X : A.C} (s : Cut X) : Cut X :=
  Classical.epsilon (fun f => ∃ F, T.Orbit F s f) z

/-- Sections with coefficients in a core cut. -/
def Γ (w : ℝ) {X : A.C} (s : Cut X) : Cut (T.obj w ⊗ X) :=
  sSup {Y | ∃ F f, T.Orbit F s f ∧ T.Passes F f Y}

def diag (a b : ℝ) (p : Profile) : Cut (T.obj a ⊗ T.obj b) :=
  T.Γ a (T.kernel b p)

variable (F : Level)

structure Translation (X : A.C) : Prop where
  continuous {s : Cut X} {f} : T.Orbit F s f → Continuous f
  move {s : Cut X} {f} : T.Orbit F s f → ∀ z, T.Orbit F (f z) (fun u => f (z * u))
  isometry {s t : Cut X} {f g} : T.Orbit F s f → T.Orbit F t g → ∀ z, dist (f z) (g z) = dist s t
  degree {s : Cut X} {f} : T.Orbit F s f → Rational s →
    ∀ z, Rational (f z) ∧ cutDeg (f z) = z.R * cutDeg s
  clear {s : Cut X} : Clear s → T.Orbit F s (fun _ => s)
  inf {s t : Cut X} {f g} : T.Orbit F s f → T.Orbit F t g → T.Orbit F (s ⊓ t) (fun z => f z ⊓ g z)
  sup {s t : Cut X} {f g} : T.Orbit F s f → T.Orbit F t g → T.Orbit F (s ⊔ t) (fun z => f z ⊔ g z)
  tensor {Y : A.C} [Neutral Y] {s : Cut X} {t : Cut Y} {f g} :
    T.Orbit F s f → T.Orbit F t g → T.Orbit F (s ⊗ₖ t) (fun z => f z ⊗ₖ g z)
  push {Y : A.C} [Neutral Y] (u : X ⟶ Y) {s f} :
    T.Orbit F s f → T.Orbit F (pushCut u s) (fun z => pushCut u (f z))
  pull {Y : A.C} [Neutral Y] (u : Y ⟶ X) {s f} :
    T.Orbit F s f → T.Orbit F (pullCut u s) (fun z => pullCut u (f z))
  uncyl {Y : A.C} [Neutral Y] {s : Cut X} {f : TimeAxis → Cut X} :
    T.Orbit F (cylR Y s) (fun z => cylR Y (f z)) → 0 < mass Y → T.Orbit F s f
  optimize {s t : Cut X} {f g} : T.Orbit F s f → T.Orbit F t g → Rational s → s ≤ t → ∀ r,
    (∀ z, betweenH (f z) (g z) (z.R * r) = z.R * betweenH s t r) ∧
    T.Orbit F (betweenGE s t r) (fun z => betweenGE (f z) (g z) (z.R * r)) ∧
    T.Orbit F (betweenGT s t r) (fun z => betweenGT (f z) (g z) (z.R * r))

structure Translations : Prop where
  translation (X : A.C) [Neutral X] : T.Translation F X
  kernel (w : ℝ) {p : Profile} : 0 ≤ p → p.AtLevel F →
    T.Orbit F (T.kernel w p) (fun z => T.kernel w (p.right z))

structure Sections (X : A.C) : Prop where
  clear {s : Cut X} {f} : T.Orbit F s f → ∀ w, Clear (T.Γ w s)
  size {s : Cut X} {f} : T.Orbit F s f → ∀ w, size (T.Γ w s) = Hcut s w
  passes_iff {s : Cut X} {f} : T.Orbit F s f →
    ∀ {w} {Y : Cut (T.obj w ⊗ X)}, T.Passes F f Y ↔ Y ≤ T.Γ w s
  prior_size {s : Cut X} {f} : T.Orbit F s f →
    ∀ w {m : Profile}, m.Basic →
      SharedCat.size (T.Γ w s ⊓ cylL (T.kernel w m) X) = Hcut s (w - m.mu)
  prior_leak {s : Cut X} {f} : T.Orbit F s f →
    ∀ ε > 0, ∃ δ > 0, ∀ w z {m p : Profile},
      m.Basic → m.AtLevel F → p.Basic → p.AtLevel F → p.Within F z δ →
      dirDist (T.Γ w s ⊓ cylL (T.kernel w m) X)
        (cylL (T.kernel w (m + p)) X ⊔ cylR _ (f z)) ≤ p.mu * ε
  of_clear {s : Cut X} : Clear s → ∀ w, T.Γ w s = cylR _ s
  inf {s t : Cut X} {f g} : T.Orbit F s f → T.Orbit F t g →
    ∀ w, T.Γ w (s ⊓ t) = T.Γ w s ⊓ T.Γ w t
  cyl {s : Cut X} {f} : T.Orbit F s f → ∀ w (Y : A.C) [Neutral Y],
    T.Γ w (cylL s Y) = pushCut (α_ _ _ _).hom (cylL (T.Γ w s) Y)
  pull {Y : A.C} [Neutral Y] (u : Y ⟶ X) {s f} : T.Orbit F s f →
    ∀ w, T.Γ w (pullCut u s) = pullCut (_ ◁ u) (T.Γ w s)
  pull_tape {s : Cut X} {f} : T.Orbit F s f → ∀ {w v} (u : T.obj w ⟶ T.obj v),
    (∀ {p : Profile}, p.Basic → p.AtLevel F → pullCut u (T.kernel v p) = T.kernel w p) →
    pullCut (u ▷ X) (T.Γ v s) = T.Γ w s

structure Diagonal (p : Profile) : Prop where
  Hcut_zero (b : ℝ) : Hcut (T.kernel b p) p.nu = 0
  transpose (a b : ℝ) : pushCut (β_ _ _).hom (T.diag a b p) = T.diag b a p.transpose
  prior_rect {m n f g : Profile} :
    m.Basic → n.Basic → f.Basic → g.Basic →
    p.TestPair f g →
    ∀ a b, T.diag a b p ⊓ (T.kernel a m ⊗ₖ T.kernel b n) ≤ T.rect a b (m + f) (n + g)
  generation {a b} {Y : Cut (T.obj a ⊗ T.obj b)} :
    (∀ f g : Profile, f.AtLevel F → g.AtLevel F → f.IsPacket → g.IsPacket →
      p.StrictPair f g → Y ≤ T.rect a b f g) →
    Y ≤ T.diag a b p
  prior_size {m n : Profile} : m.Basic → n.Basic →
    ∀ a b, size (T.diag a b p ⊓ (T.kernel a m ⊗ₖ T.kernel b n)) =
      size (T.diag (a - m.mu) (b - n.mu) p)
  compare {q : Profile} : q.Lsc → q.AtLevel F → q.StrictlyInside p →
    ∃ δ > 0, ∀ {f : Profile}, f.Lsc → f.AtLevel F → f.Within F 1 δ → ∀ a b,
      T.diag a b p ≤ T.rect a b f q ∧
      ∀ Y : Cut (T.obj a ⊗ T.obj b), Rational Y → Y ≤ T.rect a b f p →
        cutDeg Y + f.nu * dirDist Y (T.diag a b q) ≤ cutDeg (Y ⊓ T.diag a b q)

end BSD.P2.Tape

end OAI.NumberTheory.BirchSwinnertonDyer
