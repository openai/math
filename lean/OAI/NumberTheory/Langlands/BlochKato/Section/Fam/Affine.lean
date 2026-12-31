module

public import OAI.NumberTheory.Langlands.BlochKato.Spectral
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Regular

/-!
# Affine-intercept laws

Paper 9 sw:X1–X2. Basic form on the scalar orbit of an admissible
model, on every regular interval. Includes admissibility rules,
axis invariance, and spectral degree modularity for diamonds (under
axis modularity).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section.Fam

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

variable {B : Surface G}

namespace Model

variable {F : Fam B.D}

/-- Euler intercept plus spectral energy recovery. -/
def fund (M : F.Model) (x y : F.Generic) : ℝ :=
  (M.chiOn x y).toReal + ‖M.spectral y - M.spectral x‖ ^ 2 / (rk y - rk x) / 2

/-- A regular diamond with modular charge. -/
structure Diamond (M : F.Model) (x y : F.Generic) : Prop where
  left : F.Regular x
  right : F.Regular y
  sup : F.Regular (x ⊔ y)
  inf : F.Regular (x ⊓ y)
  axis (i) :
    M.axis i (x ⊔ y) + M.axis i (x ⊓ y) = M.axis i x + M.axis i y

end Model

variable (F : Fam B.D)

/-- Rules for admissibility. -/
structure AdmFacts : Prop where
  free : F.free.Admissible
  twist {M : F.Model} (h : M.Admissible) (d) : (Twists.twist d M).Admissible
  sup {M N : F.Model} (h : M.Admissible) (k : N.Admissible) : (M ⊔ N).Admissible
  inf {M N : F.Model} (h : M.Admissible) (k : N.Admissible) : (M ⊓ N).Admissible
  glue {M N P : F.Model} (h : M.Admissible) (k : N.Admissible)
    {d e} (hde : d ⊓ e = 0) (hg : Glue d e M N P) : P.Admissible
  axis {M N : F.Model} (h : M.Admissible) (k : N.FiniteChi)
    {i a} (ha : 0 ≤ a) (hne : Near (B.axis i a) M N) : N.Admissible

/-- Affine-intercept calculus. -/
structure Affine : Prop extends F.AdmFacts where
  formula {M : F.Model} (hm : M.Admissible) {x y} (h : F.Cell x y) :
    M.SpectralOn x y (M.spectral y - M.spectral x)
  spectral_bot {M : F.Model} (hm : M.Admissible) : M.spectral ⊥ = 0
  spectral_twist {M : F.Model} (hm : M.Admissible) (d) {x} (h : F.Regular x) :
    (Twists.twist d M).spectral x = M.spectral x + rk x • B.cls d
  spectral_free : F.free.spectral ⊤ = 0
  spectral_axis {M N : F.Model} (hm : M.Admissible) (hn : N.Admissible)
    {d : B.D} (hd : 0 ≤ d) (ha : B.age d = 0) (hne : Near d M N)
    {x} (h : F.Regular x) : M.spectral x = N.spectral x
  spectral_mod {M N : F.Model} (hm : M.Admissible) (hn : N.Admissible) :
    (M ⊔ N).spectral ⊤ + (M ⊓ N).spectral ⊤ = M.spectral ⊤ + N.spectral ⊤
  diamond {M : F.Model} (hm : M.Admissible) {x y} (h : M.Diamond x y) :
    M.spectral (x ⊔ y) + M.spectral (x ⊓ y) = M.spectral x + M.spectral y

end OAI.NumberTheory.Langlands.BlochKato.Section.Fam
