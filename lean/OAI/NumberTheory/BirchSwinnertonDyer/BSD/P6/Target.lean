module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Ops


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6

open CategoryTheory BSD.P3.Vol

variable {C : Type*} [Category C] [Preadditive C] [CostCat C] [Linear ℝ C] [CostLinear ℝ C]

/-- Target for pointwise harmonic detection. Think: three consecutive
terms of a complex, with homotopy projector. We will detect vanishing of
the projector on homology at the middle term. -/
structure Target (W : C) where
  X₁ : RList
  X₂ : RList
  X₃ : RList
  d : RM W X₁ X₂
  e : RM W X₂ X₃
  P₁ : RM W X₁ X₁
  P₂ : RM W X₂ X₂
  P₃ : RM W X₃ X₃
  H : RM W X₂ X₁
  K : RM W X₃ X₂
  zero : e * d = 0
  comm_d : P₂ * d = d * P₁
  comm_e : P₃ * e = e * P₂
  idem : P₂ * P₂ - P₂ = d * H + K * e
  flat₁ : P₁.Flat
  flat₂ : P₂.Flat
  flat₃ : P₃.Flat

structure Detector (W : C) where
  S : RList
  R : RList
  T : RM W S S
  U : RM W R R
  h : RM W 1 S
  Δ : RM W S R
  α : RM W 1 R
  p : End W
  tame : Tame p
  idem : p * p = p
  comm : Δ * T = U * Δ
  delta_h : Δ * h = (1 - U) * α
  flat_T : T.Flat
  flat_U : U.Flat
  rapid_h : h.Rapid

variable {W : C}

/-- Detection certificate. The detector's Δ should satisfy Δ y = α a
on solutions of the probe equation. `r` retracts α onto tested cohomology
(with p); and kills Δ, up to homotopy. -/
structure Cert (q : Detector W) (X : Target W) where
  r : RM W (q.R * X.X₂) X.X₂
  H : RM W X.X₂ X.X₁
  K : RM W X.X₃ X.X₂
  L : RM W (q.S * X.X₂) X.X₁
  M : RM W (q.S * X.X₃) X.X₂
  alpha : r * q.α.LUnit X.X₂ - X.P₂ * RM.diag _ q.p q.tame = X.d * H + K * X.e
  delta : r * q.Δ.L X.X₂ = X.d * L + M * X.e.R q.S

/-- Coefficient support. -/
structure Target.Supported (X : Target W) (A : Set (End W)) : Prop where
  d : X.d.Supported A
  e : X.e.Supported A
  P₁ : X.P₁.Supported A
  P₂ : X.P₂.Supported A
  P₃ : X.P₃.Supported A
  H : X.H.Supported A
  K : X.K.Supported A

/-- Coefficient support. -/
structure Detector.Supported (q : Detector W) (A : Set (End W)) : Prop where
  T : q.T.Supported A
  U : q.U.Supported A
  h : q.h.Supported A
  Δ : q.Δ.Supported A
  α : q.α.Supported A
  p : q.p ∈ A

/-- Coefficient support (of the certificate data themselves). -/
structure Cert.Supported {q : Detector W} {X : Target W} (c : Cert q X) (A : Set (End W)) : Prop where
  r : c.r.Supported A
  H : c.H.Supported A
  K : c.K.Supported A
  L : c.L.Supported A
  M : c.M.Supported A

variable {A B : Set (End W)}

theorem Target.Supported.mono {X : Target W}
    (h : X.Supported A) (hab : A ⊆ B) : X.Supported B where
  d i j n := hab (h.d i j n)
  e i j n := hab (h.e i j n)
  P₁ i j n := hab (h.P₁ i j n)
  P₂ i j n := hab (h.P₂ i j n)
  P₃ i j n := hab (h.P₃ i j n)
  H i j n := hab (h.H i j n)
  K i j n := hab (h.K i j n)

theorem Detector.Supported.mono {q : Detector W}
    (h : q.Supported A) (hab : A ⊆ B) : q.Supported B where
  T i j n := hab (h.T i j n)
  U i j n := hab (h.U i j n)
  h i j n := hab (h.h i j n)
  Δ i j n := hab (h.Δ i j n)
  α i j n := hab (h.α i j n)
  p := hab h.p

theorem Cert.Supported.mono {q : Detector W} {X : Target W} {c : Cert q X}
    (h : c.Supported A) (hab : A ⊆ B) : c.Supported B where
  r i j n := hab (h.r i j n)
  H i j n := hab (h.H i j n)
  K i j n := hab (h.K i j n)
  L i j n := hab (h.L i j n)
  M i j n := hab (h.M i j n)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
