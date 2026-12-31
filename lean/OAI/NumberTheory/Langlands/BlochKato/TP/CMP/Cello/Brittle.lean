module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Palm
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Ring
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Basic
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Jet
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.SQ

/-!
# Cell interface

Hypotheses for a finite compact Euler
calculation à la Synthetic Arithmetic Cohomology II
`sec:tr-finite-euler`, in the section-system model. A separator
for downstream use, not one of the nine main results.

We use full-face representatives everywhere: reading at a fan is
defined by a kernel in this ambient module. Even the simultaneous
leaf kernel (`ast`) is defined here. `Brittle` packages quantitative
finite-depth properties. Full depth analogues will be consequences
by compactness.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello


variable {E : Point} {X : Sys E.R Area}

abbrev ambient (X : Sys E.R Area) (I : Finset ℕ) : Ob E.R := X.val (Area.full I)

variable {I J : Finset ℕ} {r : ℕ}

def rp (X : Sys E.R Area) (h : I ⊆ J) : ambient X I →ₗ[E.R] ambient X J :=
  X.res (Area.full_anti h)

abbrev Windows := ℕ → Win

@[instance_reducible] def fan (hr : r ∈ I) (w : Windows) : Fan := ⟨I, r, hr, w⟩

def taper (w v : Windows) (i : ℕ) : Windows := Function.update w i (v i)

def sample (X : Sys E.R Area) (F : Fan) :
    ambient X F.face →ₗ[E.R] X.val F.area :=
  X.res (Fan.area_le_full.mpr le_rfl)

/-- A choice of depth kernel. -/
structure Scope (X : Sys E.R Area) where
  ear (F : Fan) (d : ℝ) : Submodule E.R (X.val F.area)

namespace Scope

variable (s : Scope X)

/-- Readings at top depth are actual sections. -/
def tail (F : Fan) : WithTop ℝ → Submodule E.R (X.val F.area) :=
  WithTop.recTopCoe ⊥ (s.ear F)

/-- Kernel of the reading in terms of ambient representatives. -/
def ky (hr : r ∈ I) (w : Windows) (d : WithTop ℝ) :
    Submodule E.R (ambient X I) :=
  (s.tail (fan hr w) d).comap (sample X (fan hr w))

/-- Numerator: vanishing for each single-leaf drop. -/
def dark (hr : r ∈ I) (w v : Windows) (d : WithTop ℝ) :
    Submodule E.R (ambient X I) :=
  ⨅ i ∈ I.erase r, s.ky hr (taper w v i) d

def ast (hr : r ∈ I) (w v : Windows) (d : WithTop ℝ) :
    SQ E.R (ambient X I) :=
  ⟨s.dark hr w v d, s.ky hr w d⟩

structure Clear (h : ℝ) : Prop where
  stone (F : Fan) (hf : F.Short h) : E.Stone (X.val F.area)
  compact (F : Fan) (hf : F.Short h) (d : ℝ) :
    E.Compact (s.ear F d : Set (X.val F.area))
  separated (F : Fan) (hf : F.Short h) : ⨅ d, s.ear F d = ⊥
  anti (F : Fan) (hf : F.Short h) : Antitone (s.ear F)
  fixed {F G : Fan} (hfg : G ≤ F) (root : G.root = F.root)
    (hf : F.Short h) (hg : G.Short h) (d : ℝ) :
    s.ear F d ≤ (s.ear G d).comap (X.res (Fan.area_mono hfg))
  vacant (F : Fan) (hf : F.Short h) (he : F.mask = ∅) :
    Subsingleton (X.val F.area)

end Scope

namespace SQ

variable {K L : Finset ℕ}

/-- The representative lifting properties for a square of the natural maps
to be a short exact sequence (first to middle pair to last). -/
structure Joint
    (ij : I ⊆ J) (ik : I ⊆ K) (jl : J ⊆ L) (kl : K ⊆ L)
    (a : SQ E.R (ambient X I)) (b : SQ E.R (ambient X J))
    (c : SQ E.R (ambient X K)) (d : SQ E.R (ambient X L)) : Prop where
  left : ∀ x ∈ a.num, rp X ij x ∈ b.den → rp X ik x ∈ c.den → x ∈ a.den
  middle : ∀ y ∈ b.num, ∀ z ∈ c.num, rp X jl y - rp X kl z ∈ d.den →
    ∃ x ∈ a.num, rp X ij x - y ∈ b.den ∧ rp X ik x - z ∈ c.den
  right : ∀ u ∈ d.num, ∃ y ∈ b.num, ∃ z ∈ c.num,
    rp X jl y - rp X kl z - u ∈ d.den

end SQ

structure Test where
  b : ℕ → ℝ
  h : ℝ
  L : ℝ
  k : ℕ
  M : ℝ

structure Test.Small (a : Test) (u : Win) : Prop where
  short : u.Short a.h
  range : ∀ t, 0 < u t → |t| ≤ a.L
  jet : Jet a.k a.M u

structure Test.Face (a : Test) (I : Finset ℕ) : Prop where
  unit : ∀ i ∈ I, a.b i = 1
  size : (I.card:ℝ) ≤ a.M

structure Test.Good (a : Test) (I : Finset ℕ) (r : ℕ) (w : Windows) : Prop
    extends a.Face I where
  win : ∀ i ∈ I.erase r, a.Small (w i)

def Thinner (I : Finset ℕ) (r : ℕ) (v w : Windows) :=
  ∀ i ∈ I.erase r, v i ≤ w i

def weight (I : Finset ℕ) (r : ℕ) (w v : Windows) : ℝ :=
  ∏ i ∈ I.erase r, ((w i).mass - (v i).mass)

/-- Thickness in the common scale (using times t), zero at root. -/
def thick (w : Windows) (r : ℕ) (t : ℕ → ℝ) (i : ℕ) :=
  if i = r then 0 else Real.exp (t i) * w i (t i - t r)

/-- The common receiver edge ending at r can be split in
proportions p, each part handled by one triangle on leaf i
(or directly if that leaf is the receiver root). -/
def SplitPath (I : Finset ℕ) (r : ℕ) (v : Windows) (s : ℕ) (u : Windows) : Prop :=
  ∃ p : ℕ → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i ∈ I.erase r, p i) = 1 ∧
    ∀ i ∈ I.erase r, 0 < p i → ∀ t, 0 < thick u s t r →
      (i ≠ s → 0 < thick u s t i) →
      thick u s t i + p i * thick u s t r ≤ thick v r t i

structure Flag (I J K L : Finset ℕ) (r : ℕ) (w v : Windows) where
  i : ℕ
  j : ℕ
  rooted : r ∈ I
  ne : i ≠ j
  ni : i ∉ I
  nj : j ∉ I
  mass_i : (w i).mass = 1
  mass_j : (w j).mass = 1
  low_i : v i = 0
  low_j : v j = 0
  J_eq : J = insert i I
  K_eq : K = insert j I
  L_eq : L = insert i K

namespace Flag

variable {K L : Finset ℕ} {w v : Windows} (f : Flag I J K L r w v)
include f

lemma ij : I ⊆ J := by rw [f.J_eq]; exact Finset.subset_insert ..
lemma ik : I ⊆ K := by rw [f.K_eq]; exact Finset.subset_insert ..
lemma jl : J ⊆ L := by rw [f.J_eq]; exact (Finset.insert_subset_insert _ f.ik).trans f.L_eq.ge
lemma kl : K ⊆ L := by rw [f.L_eq]; exact Finset.subset_insert ..
lemma il : I ⊆ L := f.ij.trans f.jl

abbrev Square (S : Scope X) (d : WithTop ℝ) :=
  SQ.Joint f.ij f.ik f.jl f.kl
    (S.ast f.rooted w v d) (S.ast (f.ij f.rooted) w v d)
    (S.ast (f.ik f.rooted) w v d) (S.ast (f.il f.rooted) w v d)

end Flag

structure Test.Paired (a : Test) (I : Finset ℕ) (r : ℕ) (w v : Windows) : Prop where
  upper : a.Good I r w
  lower : a.Good I r v
  le : Thinner I r v w

structure Test.Guard (a : Test) (r : ℕ) (u : Windows) (lag d e toll : ℝ) : Prop where
  tiny : |lag| ≤ a.L
  low : ∀ x, 0 < u r x → lag ≤ x
  depth : Real.exp (a.M⁻¹-lag) * e + toll ≤ d

/-- Quantitative properties at finite depth. -/
structure Crackle (S : Scope X) (a : Test) (toll : ℝ) : Prop where
  /-- Lift a measured simultaneous restriction kernel upon increasing the
  upper windows and depth. -/
  raise {I : Finset ℕ} {r : ℕ} (hr : r ∈ I)
    {v w w' : Windows} (h : a.Paired I r w v) (h' : a.Good I r w')
    (le : Thinner I r w w') {d d' : ℝ} (hd : toll ≤ d) (hd' : d ≤ d') :
    ∀ x ∈ S.dark hr w v d, ∃ y ∈ S.dark hr w' v d', y - x ∈ S.ky hr w d
  /-- Length bound with no exponential loss in face size. -/
  bound {I : Finset ℕ} {r : ℕ} (hr : r ∈ I)
    {v w : Windows} (h : a.Paired I r w v) {d : ℝ} (hd : toll ≤ d) :
    E.length (S.ast hr w v d).ob ≤ ENNReal.ofReal
      (toll * (1+d) * weight I r w v)
  critical {I J K L : Finset ℕ} {r : ℕ} {w v : Windows}
    (f : Flag I J K L r w v)
    (h : a.Paired L r w v) {d : ℝ} (hd : toll ≤ d) :
    f.Square S d
  /-- Detection of vanishing via separated binary subdivision. -/
  detect {I : Finset ℕ} {r : ℕ} (hr : r ∈ I)
    {w : Windows} (h : a.Good I r w)
    {i : ℕ} (hi : i ∈ I.erase r) {l g m : Win}
    (split : (w i).Split l g m)
    (hl : a.Small l) (hg : a.Small g) (hm : a.Small m)
    {d : ℝ} (hd : toll ≤ d) :
    S.ky hr (Function.update w i l) (↑(d+toll)) ⊓
      S.ky hr (Function.update w i g) (↑(d+toll)) ≤ S.ky hr w d
  /-- A change of root, and split triangle vanishing. -/
  death {I J : Finset ℕ} (ij : I ⊆ J) {r s : ℕ}
    (hr : r ∈ I) (hs : s ∈ J) (ne : r ≠ s)
    {w v u : Windows} (h : a.Paired I r w v) (hu : a.Good J s u)
    (path : fan hs u ≤ fan hr w)
    {d e : ℝ} (hd : toll ≤ d) (he : toll ≤ e)
    {lag : ℝ} (guard : a.Guard r u lag d e toll)
    (x : ambient X I)
    (hx : x ∈ S.ky hr w d ∨ (x ∈ S.dark hr w v d ∧ SplitPath I r v s u)) :
    rp X ij x ∈ S.ky hs u e

structure Brittle (S : Scope X) (b : ℕ → ℝ) (h : ℝ) : Prop extends S.Clear h where
  quantitative (L : ℝ) (hL : 1 ≤ L) : ∃ (k n : ℕ) (C : ℝ), 1 ≤ C ∧
    ∀ M : ℝ, 1 ≤ M → Crackle S ⟨b,h,L,k,M⟩ (C*M^n)

/-- Cell Euler relation in compact degree numbering (= face size). -/
class CellAPI : Prop where
  estimate : ∃ H : ℝ, ∀ {E : Point} {X : Sys E.R Area} {b : ℕ → ℝ} {h : ℝ},
    H ≤ h → {i | b i = 1}.Infinite → X.Palm b h →
    ∀ S : Scope X, Brittle S b h →
    (∀ i : ℤ, 3 < i → E.length (X.formal.H i) = 0) →
    E.length (X.formal.H 2) ≠ ⊤ ∧
    E.length (X.formal.H 2) = E.length (X.formal.H 1) + E.length (X.formal.H 3)

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello
