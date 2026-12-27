module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Target


@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6

open CategoryTheory BSD.Bound BSD.P3.Vol

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [CostCat C] [CostLinear ℝ C]
variable {W : C}

namespace RM

variable {L M : RList}

/-- Constant power series. -/
def Static (f : RM W L M) : Prop :=
  ∀ i j n, Formal.coeff (f i j) (n+1) = 0

def Shining (f : RM W L M) : Prop :=
  ∃ a b : RM W L M, a.Static ∧ a.Rapid ∧ b.Flat ∧ a + b = f

/-- Regular with lower delay except for static part. -/
def Hued (f : RM W L M) : Prop :=
  ∃ a b : RM W L M, a.Static ∧
    (∃ t > 0, b.mat.Decay t (RMat.band L M)) ∧ a + b = f

/-- Fourth-root depth gain. -/
def fourth (L M : RList) (i : M) (j : L) : ℝ :=
  Real.sqrt (M.r i) + Real.sqrt (L.r j)

/-- Fourth-root rapid, static plus positive lower delay. -/
def Singing (f : RM W L M) : Prop :=
  ∃ a b : RM W L M, a.Static ∧ a.mat.Decay 0 (fourth L M) ∧
    (∃ t > 0, b.mat.Decay t (fourth L M)) ∧ a + b = f

/-- Every coefficient is in the (two-sided) corner. -/
def InCorner (f : RM W L M) (p : End W) : Prop :=
  f.Supported {x | x * p = x ∧ p * x = x}

end RM

/-- A bounded list complex (nonnegative) at the level of shapes. -/
def RList.Bounded (l : ℤ → RList) : Prop :=
  ∃ u : ℤ, ∀ i, ¬ (0 ≤ i ∧ i ≤ u) → IsEmpty (l i)

structure Aim (W : C) (k : ℤ) where
  l : ℤ → RList
  bounded : RList.Bounded l
  d (i) : RM W (l i) (l (i+1))
  P (i) : RM W (l i) (l i)
  H (i) : RM W (l (i+1)) (l i)
  zero (i) : d (i+1) * d i = 0
  comm (i) (hi : i ≤ k) : P (i+1) * d i = d i * P i
  idem (i) (hi : i+1 ≤ k) :
    P (i+1) * P (i+1) - P (i+1) = d i * H i + H (i+1) * d (i+1)
  shining_d (i) : (d i).Shining
  flat_P (i) : (P i).Flat
  flat_H (i) : (H i).Flat

structure Detector.Fine (q : Detector W) : Prop where
  flat_h : q.h.Flat
  flat_α : q.α.Flat
  singing_Δ : q.Δ.Singing
  corner_T : q.T.InCorner q.p
  corner_U : q.U.InCorner q.p
  corner_h : q.h.InCorner q.p
  corner_α : q.α.InCorner q.p
  corner_Δ : q.Δ.InCorner q.p

variable {k : ℤ}

/-- Detection certificate through `k` for the pair `q` (probe), `X` (target).
Compare `Cert`, the shadow in a fixed three-term range. -/
structure Recovery (q : Detector W) (X : Aim W k) where
  r (i) : RM W (q.R * X.l i) (X.l i)
  H (i) : RM W (X.l (i+1)) (X.l i)
  L (i) : RM W (q.S * X.l (i+1)) (X.l i)
  flat_r (i) : (r i).Flat
  flat_H (i) : (H i).Flat
  flat_L (i) : (L i).Flat
  corner_r (i) : (r i).InCorner q.p
  corner_H (i) : (H i).InCorner q.p
  corner_L (i) : (L i).InCorner q.p
  alpha (i) (hi : i+1 ≤ k) :
    r (i+1) * q.α.LUnit _ - X.P (i+1) * RM.diag _ q.p q.tame =
    X.d i * H i + H (i+1) * X.d (i+1)
  delta (i) (hi : i+1 ≤ k) :
    r (i+1) * q.Δ.L _ =
    X.d i * L i + L (i+1) * (X.d (i+1)).R _

namespace Aim

/-- Three-term shadow at `i+1`. -/
@[instance_reducible] def target (X : Aim W k) (i) (hi : i+1 ≤ k) : Target W where
  X₁ := X.l i
  X₂ := X.l (i+1)
  X₃ := X.l (i+1+1)
  d := X.d i
  e := X.d (i+1)
  P₁ := X.P i
  P₂ := X.P (i+1)
  P₃ := X.P (i+1+1)
  H := X.H i
  K := X.H (i+1)
  zero := X.zero i
  comm_d := X.comm i (by omega)
  comm_e := X.comm _ hi
  idem := X.idem i hi
  flat₁ := X.flat_P _
  flat₂ := X.flat_P _
  flat₃ := X.flat_P _

/-- Coefficient support. -/
structure Supported (X : Aim W k) (A : Set (End W)) : Prop where
  d (i) : (X.d i).Supported A
  P (i) : (X.P i).Supported A
  H (i) : (X.H i).Supported A

variable {X : Aim W k} {A B : Set (End W)}

lemma Supported.mono (h : X.Supported A) (hab : A ⊆ B) : X.Supported B where
  d i r c n := hab (h.d i r c n)
  P i r c n := hab (h.P i r c n)
  H i r c n := hab (h.H i r c n)

lemma Supported.target (h : X.Supported A) (i) (hi : i+1 ≤ k) :
    (X.target i hi).Supported A :=
  ⟨h.d _, h.d _, h.P _, h.P _, h.P _, h.H _, h.H _⟩

end Aim

namespace Recovery

variable {q : Detector W} {X : Aim W k} {A B : Set (End W)}

/-- Coefficient support (of the recovery data themselves). -/
structure Supported (c : Recovery q X) (A : Set (End W)) : Prop where
  r (i) : (c.r i).Supported A
  H (i) : (c.H i).Supported A
  L (i) : (c.L i).Supported A

lemma Supported.mono {c : Recovery q X} (h : c.Supported A) (hab : A ⊆ B) :
    c.Supported B where
  r i j l n := hab (h.r i j l n)
  H i j l n := hab (h.H i j l n)
  L i j l n := hab (h.L i j l n)

/-- Three-term certificate. -/
def cert (c : Recovery q X) (i) (hi : i+1 ≤ k) : Cert q (X.target i hi) where
  r := c.r (i+1)
  H := c.H i
  K := c.H (i+1)
  L := c.L i
  M := c.L (i+1)
  alpha := c.alpha _ hi
  delta := c.delta _ hi

lemma Supported.cert {c : Recovery q X} (h : c.Supported A) (i) (hi : i+1 ≤ k) :
    (c.cert i hi).Supported A :=
  ⟨h.r _, h.H _, h.H _, h.L _, h.L _⟩

end Recovery

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
