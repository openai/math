module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Space.Cofinal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Density
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.EdgeProfile.Ring
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.EventsDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.SimpleFunc


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch
open Space _root_.MeasureTheory MeasureTheory BSD.Common.Hodge BSD.SharedCat Filter
open scoped BSD.SharedCat.Cut

universe u v
variable {p : Nat.Primes} {n : ℕ} {C : Type} [Preorder C]
  {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]

/-- Phase-wise unary scalars. -/
abbrev PhInt (p : Nat.Primes) (n : ℕ) := SimpleFunc (Phase p) (WInt p n)

def PhInt.const (n : ℕ) : AInf p →+* PhInt p n :=
  (SimpleFunc.constRingHom _).comp (WInt.map p n)

/-- Action allowed for profile and event. -/
def Eligible (edge : Cut P2.Seam → Cut T) (Y : Space C T)
    (h : EdgeProfile p) (s : Set (PhasePair p)) : Prop :=
  MeasurableSet s ∧ ∃ E, E.val.Compact ∧ Y.shift (edge E) = 0 ∧ h.Covers E s

/-- Projection to a phase-pair event and action on eligible
(profile,event) pairs. -/
structure EdgeOps (edge : Cut P2.Seam → Cut T) {Y : Space C T}
    (x y : PhInt p n →+* Map Y Y) where
  proj : Events (PhasePair p) (Map Y Y)
  proj_ae : ∀ {s t}, MeasurableSet s → MeasurableSet t → s =ᵐ[volume] t → proj s = proj t
  proj_degree : ∀ s, (proj s).Degree 0
  proj_x : ∀ {s}, MeasurableSet s → proj (Prod.fst ⁻¹' s) = x ((1 : PhInt p n).restrict s)
  proj_y : ∀ {s}, MeasurableSet s → proj (Prod.snd ⁻¹' s) = y ((1 : PhInt p n).restrict s)
  commute_proj_x : ∀ s b, Commute (proj s) (x b)
  commute_proj_y : ∀ s b, Commute (proj s) (y b)
  act : ∀ {h s}, Eligible edge Y h s → (h : EdgeProfile p).R →ₙ+* Map Y Y
  act_degree : ∀ {h s} (hs : Eligible edge Y h s) a, (act hs a).Degree 0
  act_one : ∀ {h s} (hs : Eligible edge Y h s), act hs 1 = proj s
  act_x : ∀ {h s} (hs : Eligible edge Y h s) a, act hs (h.x a) = proj s * x (PhInt.const n a)
  act_y : ∀ {h s} (hs : Eligible edge Y h s) a, act hs (h.y a) = proj s * y (PhInt.const n a)
  commute_proj_act : ∀ {h s} (hs : Eligible edge Y h s) t a, Commute (proj t) (act hs a)
  commute_act_x : ∀ {h s} (hs : Eligible edge Y h s) a b, Commute (act hs a) (x b)
  commute_act_y : ∀ {h s} (hs : Eligible edge Y h s) a b, Commute (act hs a) (y b)
  act_res : ∀ {h s k t} (hs : Eligible edge Y h s) (ht : Eligible edge Y k t)
    (hle : k ≤ h), t ≤ᵐ[volume] s → ∀ a, act ht (h.res k hle a) = proj t * act hs a

variable {edge : Cut P2.Seam → Cut T} {Y Z : Space C T} {x y : PhInt p n →+* Map Y Y}
variable {x' y' : PhInt p n →+* Map Z Z}
variable {h k : EdgeProfile p} {s t : Set (PhasePair p)}

lemma Eligible.mono (hs : Eligible edge Y h s) (hk : h ≤ k) : Eligible edge Y k s :=
  let ⟨m,E,c,e,cv⟩ := hs
  ⟨m,E,c,e,cv.mono hk⟩

lemma Eligible.mono_event (hs : Eligible edge Y h s) (mt : MeasurableSet t) (ht : t ≤ᵐ[volume] s) :
    Eligible edge Y h t :=
  let ⟨_,E,c,e,cv⟩ := hs
  ⟨mt,E,c,e,cv.mono_event ht⟩

lemma Eligible.surj (hs : Eligible edge Y h s) (f : Map Y Z) (hf : Function.Surjective f) :
    Eligible edge Z h s :=
  let ⟨m,E,c,e,cv⟩ := hs
  ⟨m,E,c,f.shift_zero_of_surjective hf e,cv⟩

@[simp] lemma EdgeOps.proj_mul_act (D : EdgeOps edge x y) (hs : Eligible edge Y h s) (a) :
    D.proj s * D.act hs a = D.act hs a := by
  rw [← D.act_one hs, ← map_mul, one_mul]

@[simp] lemma EdgeOps.act_mul_proj (D : EdgeOps edge x y) (hs : Eligible edge Y h s) (a) :
    D.act hs a * D.proj s = D.act hs a := by
  rw [← D.act_one hs, ← map_mul, mul_one]

/-- Restriction map respects events and actions. -/
structure EdgeOps.Respects (D : EdgeOps edge x y) (D' : EdgeOps edge x' y')
    (f : Map Y Z) : Prop where
  proj : ∀ s v, f (D.proj s v) = D'.proj s (f v)
  act : ∀ {h s} (hs : Eligible edge Y h s) (hs' : Eligible edge Z h s) a v,
    f (D.act hs a v) = D'.act hs' a (f v)

/-- Thickness criterion at one pair of phases. We use any one winding
at this pair. `a` and `b` are ordinary durations. -/
def HeavyEdge (E : P2.Seam) (a b : ℝ) (z : PhasePair p) : Prop :=
  ∃ d : ℤ, Real.exp z.1.time * a / Phase.period p +
    (p : ℝ)^(-d) * Real.exp z.2.time * b / Phase.period p ≤
      ∫ w in {w : WeilGroup p | w.deg = d}, E.density z w

/-- Thickness at corresponding windings. -/
def LegsCover (E : P2.Seam) (J H : Finset ℤ) (r : ℕ) (z : PhasePair p) : Prop :=
  ∀ j ∈ J, ∀ h ∈ H, ∀ w : WeilGroup p, w.deg = h - j →
    (r : ℝ) * (p : ℝ)^j ≤ E.density z w

/-- Extra rules for window slots. -/
structure EdgeOps.Rules (D : EdgeOps edge x y) (wx wy : NNReal → Cut T) : Prop where
  /-- **Heavy seam**: if killed by windows `a,b`, a sufficiently thick
  edge (using just one winding) kills as well. -/
  heavy (E : Cut P2.Seam) (hc : E.val.Compact) (a b) : Y.shift (wx a) = 0 → Y.shift (wy b) = 0 →
    ∀ {s}, MeasurableSet s →
    (∀ᵐ z : PhasePair p, z ∈ s → HeavyEdge E a b z) →
    D.proj s * Y.shift (edge E) = 0
  /-- **Simultaneous leg coverage**: if thickness covers leg multiplicities at
  all pairs, edge shift image lies in the sum of the leg images. -/
  legs (E : Cut P2.Seam) (hc : E.val.Compact) (J H : Finset ℤ) (r k l : ℕ) :
    k + l ≤ r + 1 →
    ∀ {s}, MeasurableSet s →
    (∀ᵐ z : PhasePair p, z ∈ s → LegsCover E J H r z) →
    ∀ v, ∃ v₁ v₂, D.proj s (Y.shift (edge E) v) =
      (x (PhInt.const n (∏ j ∈ J, AInf.xi p j)) ^ k) v₁ +
      (y (PhInt.const n (∏ h ∈ H, AInf.xi p h)) ^ l) v₂

lemma EdgeOps.Rules.leg {D : EdgeOps edge x y} {wx wy}
    (h : D.Rules wx wy)
    (E : Cut P2.Seam) (hc : E.val.Compact) (d j : ℤ) (r k l : ℕ)
    (hk : k + l ≤ r + 1)
    {s} (ms : MeasurableSet s)
    (he : ∀ᵐ z : PhasePair p, z ∈ s →
      ∀ w : WeilGroup p, w.deg = d → (r : ℝ) * (p : ℝ)^j ≤ E.val.density z w)
    (v) : ∃ v₁ v₂, D.proj s (Y.shift (edge E) v) =
      (x (PhInt.const n (AInf.xi p j)) ^ k) v₁ +
      (y (PhInt.const n (AInf.xi p (j+d))) ^ l) v₂ := by
  simpa only [Finset.prod_singleton] using h.legs E hc {j} {j+d} r k l hk ms
    (by simpa [LegsCover] using he) v

variable {X : Space.{u} C T} {cx cy : Cut T}

/-- Two-axis scalar kit on a space with unary window actions.

`edge E` gives seam cut. `wx` and `wy` give uniform pins indexed
by ordinary duration. Towers are at cuts `cx` and `cy` respectively. -/
structure EdgeKit (edge : Cut P2.Seam → Cut T) (wx wy : NNReal → Cut T)
    (ax : WAct X cx (PhInt p n)) (ay : WAct X cy (PhInt p n)) where
  cofinal (E : Cut P2.Seam) : E.val.Compact → (X.slot [edge E]).Cofinal cx cy
  revCofinal (E : Cut P2.Seam) : E.val.Compact → (X.slot [edge E]).Cofinal cy cx
  atSlot {Y : Space.{u} C T} {f : Map X Y} {ps}
    (hf : IsSlot ps f) (hx : Y.IsNil cx) (hy : Y.IsNil cy) :
    EdgeOps edge (ax.atSlot hf hx.complete) (ay.atSlot hf hy.complete)
  rules {Y : Space.{u} C T} {f : Map X Y} {ps} (hf : IsSlot ps f) (hx hy) :
    (atSlot hf hx hy).Rules wx wy
  respects {Y Z : Space.{u} C T} {f : Map X Y} {g : Map X Z} {ps qs}
    (hf : IsSlot ps f) (hx hy) (hg : IsSlot qs g) (hx' hy') (r : Map Y Z) :
    (∀ v, r (f v) = g v) → (atSlot hf hx hy).Respects (atSlot hg hx' hy') r

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch
