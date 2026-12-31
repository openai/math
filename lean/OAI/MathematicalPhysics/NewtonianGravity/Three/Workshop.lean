module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Trip
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CalDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Three.FlowSpec
public import OAI.MathematicalPhysics.NewtonianGravity.GPredDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Code

/-!
# Tools and specifications for the calibrated machine

## Tracking physical passages on families of germs

For §§CF–CH we annotate our analytic maps, or model maps close to these,
by the transitions realized in the actual system.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Mech

open Filter

variable {ι κ E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {l : Filter ι} {u : Filter κ} {ρ : κ → ι} {S : Set E} {D : Dim}

def Tracks (B : ι → Bench D E) (strict : ι → Bool) (cost : ι → ℝ)
    (src tgt : ι → E → D.State) (f : LGEnd l S) : Prop :=
  ∀ᶠ z in (ADom.local l (S ×ˢ S)).filter,
    Trip (B z.1) (strict z.1) (cost z.1) (src z.1) (tgt z.1) z.2
      (f.rep z.1 z.2.1, f.rep z.1 z.2.2)

def Shadows (B : ι → Bench D E) (strict : ι → Bool) (cost : ι → ℝ)
    (src tgt : ι → E → D.State) (ε : ι → ℝ) (f : LGEnd l S) : Prop :=
  ∃ g, LMap.Near ε g f ∧ Tracks B strict cost src tgt g

/-- Preserves the bench structure, without physical-passage tests. -/
def Natural (B : ι → Bench D E) (f : LGEnd l S) : Prop :=
  ∀ᶠ z in (ADom.local l (S ×ˢ S)).filter,
    Keeps (B z.1) z.2 (f.rep z.1 z.2.1, f.rep z.1 z.2.2)

variable {B : ι → Bench D E} {a b : ι → Bool} {c d ε ε' : ι → ℝ}
    {p p' q q' r : ι → E → D.State} {f g : LGEnd l S}

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem twin_both {P : ι × E → Prop} (h : ∀ᶠ z in (ADom.local l S).filter, P z) :
    ∀ᶠ z in (ADom.local l (S ×ˢ S)).filter, P (z.1, z.2.1) ∧ P (z.1, z.2.2) :=
  ((ADom.tendsto_local_map tendsto_id (fun _ _ => continuousAt_fst)
    (fun _ hx => hx.1)).eventually h).and <|
  (ADom.tendsto_local_map tendsto_id (fun _ _ => continuousAt_snd)
    (fun _ hx => hx.2)).eventually h

private theorem twin_tendsto {φ} (hf : f.Rep φ) :
    Tendsto (fun z => (z.1, φ z.1 z.2.1, φ z.1 z.2.2))
      (ADom.local l (S ×ˢ S)).filter (ADom.local l (S ×ˢ S)).filter := by
  have h := ((hf.comp LMap.fst_rep).pair (hf.comp LMap.snd_rep)).into_iff.mp (LMap.into _)
  exact h

theorem Tracks.rep_iff {φ} (hf : f.Rep φ) :
    Tracks B a c p q f ↔
      ∀ᶠ z in (ADom.local l (S ×ˢ S)).filter,
        Trip (B z.1) (a z.1) (c z.1) (p z.1) (q z.1) z.2
          (φ z.1 z.2.1, φ z.1 z.2.2) := by
  apply eventually_congr
  filter_upwards [twin_both hf.rep_eq] with z h
  rw [← h.1, ← h.2]

theorem Natural.rep_iff {φ} (hf : f.Rep φ) :
    Natural B f ↔
      ∀ᶠ z in (ADom.local l (S ×ˢ S)).filter,
        Keeps (B z.1) z.2 (φ z.1 z.2.1, φ z.1 z.2.2) := by
  apply eventually_congr
  filter_upwards [twin_both hf.rep_eq] with z h
  rw [← h.1, ← h.2]

theorem Tracks.natural (hf : Tracks B a c p q f) : Natural B f :=
  hf.mono fun _ h => h.keeps

theorem Natural.tracks (hf : Natural B f)
    (hp : ∀ᶠ z in (ADom.local l S).filter, p z.1 z.2 = q z.1 (f.rep z.1 z.2)) :
    Tracks B (fun _ => false) 0 p q f := by
  filter_upwards [hf, twin_both hp] with z h hp'
  exact h.idle hp'.1

theorem Tracks.one (B : ι → Bench D E) (p : ι → E → D.State) :
    Tracks B (fun _ => false) 0 p p (1 : LGEnd l S) :=
  (rep_iff LMap.one_rep).mpr (.of_forall fun _ => Trip.refl ..)

theorem Natural.one (B : ι → Bench D E) : Natural B (1 : LGEnd l S) :=
  (Tracks.one B 0).natural

theorem Tracks.ports (hf : Tracks B a c p q f)
    (hp : ∀ᶠ z in (ADom.local l S).filter, p z.1 z.2 = p' z.1 z.2)
    (hq : ∀ᶠ z in (ADom.local l S).filter, q z.1 z.2 = q' z.1 z.2) :
    Tracks B a c p' q' f := by
  filter_upwards [hf, twin_both hp, (twin_tendsto f.rep_ok).eventually (twin_both hq)]
    with z h hp' hq'
  exact h.ports hp'.1 hq'.1

theorem Tracks.relax (hf : Tracks B a c p q f) (ha : b ≤ᶠ[l] a) (hc : c ≤ᶠ[l] d) :
    Tracks B b d p q f := by
  filter_upwards [hf, ADom.tendsto_local_fst.eventually (ha.and hc)] with z h hz
  exact h.mono hz.1 hz.2

theorem Tracks.reidx (hf : Tracks B a c p q f) (h : Tendsto ρ u l) :
    Tracks (B ∘ ρ) (a ∘ ρ) (c ∘ ρ) (p ∘ ρ) (q ∘ ρ) (f.reidx h) :=
  (rep_iff (f.rep_ok.reidx h)).mpr ((ADom.tendsto_local_reindex h).eventually hf)

theorem Natural.reidx (hf : Natural B f) (h : Tendsto ρ u l) :
    Natural (B ∘ ρ) (f.reidx h) :=
  (rep_iff (f.rep_ok.reidx h)).mpr ((ADom.tendsto_local_reindex h).eventually hf)

theorem Tracks.trans (hf : Tracks B a c p q f) (hg : Tracks B b d q r g) :
    Tracks B (fun i => a i || b i) (c + d) p r (g * f) := by
  apply (rep_iff (g.rep_ok.mul f.rep_ok)).mpr
  filter_upwards [hf, (twin_tendsto f.rep_ok).eventually hg] with z hf' hg'
  exact hf'.trans hg'

theorem Natural.mul (hf : Natural B f) (hg : Natural B g) : Natural B (f * g) := by
  apply (rep_iff (f.rep_ok.mul g.rep_ok)).mpr
  filter_upwards [hg, (twin_tendsto g.rep_ok).eventually hf] with z hg' hf'
  exact hg'.trans hf'

theorem Tracks.shadows (hf : Tracks B a c p q f) (ε : ι → ℝ) : Shadows B a c p q ε f :=
  ⟨_, .refl ε f, hf⟩

theorem Shadows.replace (hf : Shadows B a c p q ε f) (h : LMap.Near ε f g) :
    Shadows B a c p q ε g := by
  obtain ⟨_, ha, ht⟩ := hf
  exact ⟨_, ha.trans h, ht⟩

theorem Shadows.mono (hf : Shadows B a c p q ε f) (h : ε =O[l] ε') :
    Shadows B a c p q ε' f := by
  obtain ⟨_, ha, ht⟩ := hf
  exact ⟨_, ha.mono h, ht⟩

theorem Shadows.ports (hf : Shadows B a c p q ε f)
    (hp : ∀ᶠ z in (ADom.local l S).filter, p z.1 z.2 = p' z.1 z.2)
    (hq : ∀ᶠ z in (ADom.local l S).filter, q z.1 z.2 = q' z.1 z.2) :
    Shadows B a c p' q' ε f := by
  obtain ⟨_, ha, ht⟩ := hf
  exact ⟨_, ha, ht.ports hp hq⟩

theorem Shadows.relax (hf : Shadows B a c p q ε f) (ha : b ≤ᶠ[l] a) (hc : c ≤ᶠ[l] d) :
    Shadows B b d p q ε f := by
  obtain ⟨_, hg, ht⟩ := hf
  exact ⟨_, hg, ht.relax ha hc⟩

theorem Shadows.reidx (hf : Shadows B a c p q ε f) (h : Tendsto ρ u l) :
    Shadows (B ∘ ρ) (a ∘ ρ) (c ∘ ρ) (p ∘ ρ) (q ∘ ρ) (ε ∘ ρ) (f.reidx h) := by
  obtain ⟨_, ha, ht⟩ := hf
  exact ⟨_, ha.reidx h, ht.reidx h⟩

theorem Shadows.trans (hf : Shadows B a c p q ε f) (hg : Shadows B b d q r ε g) :
    Shadows B (fun i => a i || b i) (c + d) p r ε (g * f) := by
  obtain ⟨_, ha, ht⟩ := hf
  obtain ⟨_, hb, hu⟩ := hg
  exact ⟨_, hb.mul ha, ht.trans hu⟩

section Product

open LMap

variable {n : ι → ℕ} {step : LGEnd (widenFin l n) S}

theorem Tracks.product (ht : Taped n step)
    (p : ∀ i, Fin (n i + 1) → E → D.State)
    (h : Tracks (B ∘ Sigma.fst) (a ∘ Sigma.fst) (c ∘ Sigma.fst)
      (fun z => p z.1 z.2.succ) (fun z => p z.1 z.2.castSucc) step) :
    Tracks B (fun i => a i && decide (0 < n i)) (fun i => n i * c i)
      (fun i => p i (Fin.last _)) (fun i => p i 0) (vprod n step) := by
  let P := tape n step
  apply (rep_iff (P.rep_ok.pick fun _ => 0)).mpr
  have hr := ht.isTape.runs step.rep_ok P.rep_ok
  have hh := (twin_tendsto (P.rep_ok.cols (fun _ => Fin.succ))).eventually h
  filter_upwards [twin_both hr, ADom.eventually_local_widen.mp hh]
    with z hz hstep
  let x (j : Fin (n z.1 + 1)) := (P.rep ⟨z.1, j⟩ z.2.1, P.rep ⟨z.1, j⟩ z.2.2)
  have hl : x (Fin.last _) = z.2 := Prod.ext hz.1.1 hz.2.1
  change Trip _ _ _ _ _ z.2 (x 0)
  rw [← hl]
  exact Trip.iterate_rev _ x fun j => by
    dsimp only [x]
    rw [hz.1.2 j, hz.2.2 j]
    exact hstep j

theorem Shadows.product (hs : Short n ε step) (he : ε' =O[l] ε)
    (p : ∀ i, Fin (n i + 1) → E → D.State)
    (h : Shadows (B ∘ Sigma.fst) (a ∘ Sigma.fst) (c ∘ Sigma.fst)
      (fun z => p z.1 z.2.succ) (fun z => p z.1 z.2.castSucc)
      (ε' ∘ Sigma.fst) step) :
    Shadows B (fun i => a i && decide (0 < n i)) (fun i => n i * c i)
      (fun i => p i (Fin.last _)) (fun i => p i 0) (fun i => n i * ε' i)
      (vprod n step) := by
  obtain ⟨actual, hn, ha⟩ := h
  have hs' := hs.replace hn he
  exact ⟨_, hs'.near_vprod hs hn, ha.product hs'.taped p⟩

private theorem from_rotated
    (U V : LGEnd (widenFin l fun i => n i + 1) S) (hUV : U * V = 1)
    (rot : LGEnd (widenFin l n) S)
    (he : rot = (V.cols fun _ => Fin.castSucc) * step * (U.cols fun _ => Fin.succ))
    (h : Taped n rot) :
    Taped n step ∧
    vprod n step = (U.pick fun _ => 0) * vprod n rot * (V.pick fun _ => Fin.last _) := by
  let M := LGEnd (widenFin l fun i => n i + 1) S
  let src : M →* LGEnd (widenFin l n) S :=
    reidxHom (tendsto_widen_cols fun _ => Fin.succ)
  let tgt : M →* LGEnd (widenFin l n) S :=
    reidxHom (tendsto_widen_cols fun _ => Fin.castSucc)
  let pick (j : ∀ i, Fin (n i + 1)) : M →* LGEnd l S :=
    reidxHom (tendsto_widen_pick j)
  let P := tape n rot
  let W : M := V.cols (fun _ _ => Fin.last _)
  have hw := V.rep_ok.cols (K := fun i => Fin (n i + 1)) (fun _ _ => Fin.last _)
  have ww : tgt W = src W :=
    (hw.cols fun _ => Fin.castSucc).eq' (hw.cols fun _ => Fin.succ)
  have wj (j) : pick j W = pick (fun _ => Fin.last _) V := (hw.pick _).eq' (V.rep_ok.pick _)

  -- Switch back at every tape index.
  have hp : IsTape n step (U * P * W) := by
    constructor
    · let j := fun i => Fin.last (n i)
      have hl : pick j P = 1 := h.isTape.last
      change pick j (U * P * W) = 1
      rw [map_mul, map_mul, hl, mul_one, wj, ← map_mul, hUV, map_one]
    · have hstep : tgt P = rot * src P := h.isTape.step
      change rot = tgt V * step * src U at he
      change tgt (U * P * W) = step * src (U * P * W)
      rw [map_mul, map_mul, hstep, ww, he, map_mul, map_mul]
      simp only [← mul_assoc]
      rw [← map_mul, hUV, map_one, one_mul]
  refine ⟨hp.taped, hp.vprod_eq.trans ?_⟩
  change pick (fun _ => 0) (U * P * W) = _
  rw [map_mul, map_mul, wj]
  rfl

/--
Use when the maps tracking the actual transitions are close to small model maps
only after changing frame at each index. `U` carries new coordinates back to
original, `V` is its inverse. No physical realization or naturality is required
of these frames.
-/
theorem Shadows.product_rotated {model : LGEnd (widenFin l n) S}
    (hs : Short n ε model) (he : ε' =O[l] ε)
    (p : ∀ i, Fin (n i + 1) → E → D.State)
    (h : Shadows (B ∘ Sigma.fst) (a ∘ Sigma.fst) (c ∘ Sigma.fst)
      (fun z => p z.1 z.2.succ) (fun z => p z.1 z.2.castSucc)
      (ε' ∘ Sigma.fst) step)
    (U V : LGEnd (widenFin l fun i => n i + 1) S) (hUV : U * V = 1)
    (hm : Near (ε' ∘ Sigma.fst)
      ((V.cols fun _ => Fin.castSucc) * step * (U.cols fun _ => Fin.succ)) model) :
    Shadows B (fun i => a i && decide (0 < n i)) (fun i => n i * c i)
      (fun i => p i (Fin.last _)) (fun i => p i 0) (fun i => n i * ε' i)
      ((U.pick fun _ => 0) * vprod n model * (V.pick fun _ => Fin.last _)) := by
  obtain ⟨actual, hn, ha⟩ := h
  let rot := (V.cols fun _ => Fin.castSucc) * actual * (U.cols fun _ => Fin.succ)
  have hn' : Near (ε' ∘ Sigma.fst) rot model :=
    (((Near.refl _ _).mul hn).mul (.refl _ _)).trans hm
  have hs' := hs.replace hn' he
  obtain ⟨ht, hv⟩ := from_rotated U V hUV rot rfl hs'.taped
  refine ⟨_, ?_, ha.product ht p⟩
  rw [hv]
  exact ((Near.refl _ _).mul (hs'.near_vprod hs hn')).mul (.refl _ _)

end Product
end OAI.MathematicalPhysics.NewtonianGravity.Three.Mech

/-!
## Gauges in the processing phase

Used in §§CG, CH, CK.2.

While following a processing schedule we change frames via flows of
calibrated (small-weight) Hamiltonians. Although the flows are those
of model vector fields, they may be used exactly in defining our
processor charts.

We collect the changes into the inductive class `Gauge`. In other files
we show that gauge changes are canonical on ordinary phase space and
control their effect on yaw and offsets.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open Filter
open scoped FastCore

namespace Cal.Model

variable {D : Dim} {ι : Type} {l : Filter ι} (M : Model D l)

abbrev bench (qPhys : ι → ℝ) (i : ι) : Mech.Bench D D.NPhase :=
  (M.nb i).bench (qPhys i)

abbrev exp (H : NHam D l) : (LGEnd l D.phaseDom)ˣ :=
  flowExp (M.field H)

inductive Gauge : (LGEnd l D.phaseDom)ˣ → Prop
  | one : Gauge 1
  | mul {f g} : Gauge f → Gauge g → Gauge (f * g)
  | exp {H} (h : M.Weight (-0.0002) H) : Gauge (M.exp H)

end Cal.Model
end OAI.MathematicalPhysics.NewtonianGravity.Three

/-!
## Ports in normalized coordinates

For §§CF, CK.2 and theorem T, we need interpretations of boundary
coordinates as actual states. A port is such a map on normalized phase
space. To express its geometry we switch to ordinary coordinates on
each leaf of constant parameters. Below `u` specifies the
working unit for offsets.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open Filter Symp
open scoped FastCore

variable {D : Dim}

namespace NBScale

variable (s : NBScale D) (u : D.NB → ℝ)

/-- Normalized coordinates → ordinary section coordinates, with standard offsets. -/
def box (x : D.NPhase) : D.Box :=
  (s.base x.1, u x.1 • x.2)

/-- Pack phase coordinates on a leaf with specified parameters. -/
def boxPack (r : D.NBPar) (x : D.Box) : D.NPhase :=
  (s.pack r x.1, (u (s.pack r x.1))⁻¹ • x.2)

end NBScale

/-- Ordinary box tensor. For zero coupling this uses the regular
continuation instead of an inverse form. -/
def Dim.boxTensor (D : Dim) (lam : ℝ) : Bivec D.Box :=
  Sharp.prod (D.baseTensor lam) (pairsTensor D.d)

/-- Deck involution on working phase space. -/
def Dim.deckPhase (D : Dim) (x : D.NPhase) : D.NPhase :=
  ((x.1.1, -x.1.spin), x.2)

namespace Mech

/-- The port tests. The two arguments can also agree. `c` bounds
the difference between actual and abstract slow data. -/
structure Port (s : NBScale D) (u : D.NB → ℝ) (c : ℝ)
    (p : D.NPhase → D.State) (x y : D.NPhase) : Prop where
  analytic : AnalyticAt ℝ (p ∘ s.boxPack u (s.par x.1)) (s.box u x)
  preserves : Symp.Preserves (D.boxForm (s.lam x.1))
    (ofPairing ((s.w x.1).mass s.idx).pairing)
    (fderiv ℝ (p ∘ s.boxPack u (s.par x.1)) (s.box u x))
  ordinary : p x ∈ OAI.MathematicalPhysics.NewtonianGravity.ordinary
  centered : ((s.w x.1).mass s.idx).com (p x) = 0
  energy : ((s.w x.1).mass s.idx).H (p x) = s.energy x.1
  angular : ((s.w x.1).mass s.idx).J (p x) = D.J (s.lam x.1) (s.base x.1)
  slow : dist (D.slowActual s.idx ((s.w x.1).mass s.idx) (s.lam x.1) (p x))
    (D.slowData (s.base x.1)) ≤ c
  inj : s.par y.1 = s.par x.1 → p x = p y → y = x ∨ y = D.deckPhase x
  equivariant : ∀ g : D.Symmetry, g.Diag → y = g.nPhase x → p y = g.state (p x)

variable {ι : Type}

def PortOK (s : ι → NBScale D) (u : ι → D.NB → ℝ) (qPhys c : ι → ℝ)
    (p : ι → D.NPhase → D.State) (l : Filter ι) : Prop :=
  ∀ᶠ z in (ADom.local l (D.phaseDom ×ˢ D.phaseDom)).filter,
    z.2.1.1.q = qPhys z.1 → z.2.2.1.q = qPhys z.1 →
      Port (s z.1) (u z.1) (c z.1) (p z.1) z.2.1 z.2.2

end Mech
end OAI.MathematicalPhysics.NewtonianGravity.Three

/-!
## Shared prediction assumptions on the calibration model

Here are the calibrated-model inputs needed for predictions based on
Poisson brackets.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three
open NC Filter
open scoped FastCore

namespace Cal.Model

variable {ι : Type} {D : Dim}

/-- Scale identification and predictability of basic model data. -/
structure Accurate (C : Ctx ι) (k : Knobs) (M : Model D C.l) : Prop where
  tends : Tendsto C.n C.l atTop
  X : M.X = k.X ∘ C.n
  tensor : GPred C (k.lo 27000) (k.hi 27000) M.tensor.tensor
  s : GPred C (k.lo 27000) (k.hi 27000) M.s.val
  inv : GPred C (k.lo 27000) (k.hi 27000) M.s⁻¹.val
  scInv : GPred C (k.lo 27000) (k.hi 27000) M.valid.scInv

end Cal.Model
end OAI.MathematicalPhysics.NewtonianGravity.Three

/-!
## Commands and letters in the Hamiltonian model

In a calibration model `M`, log polynomials (`NHam`) evaluate to normalized
phase-space vector fields `M.field`. We use the time-one germs `M.exp` of
their flows, especially for small logs and for the nominal flows.
Here `M.nom η a` is the nominal flow for command `a`, including when `a`
varies with the installation or machine state. It is the exponential
of a polynomial Hamiltonian `M.gen η a`.

After compilation each letter is modeled by the **same** log at every
use. In the calibration frame it implements the flow of its log followed
by its nominal action, to high accuracy.

This file specifies the letters themselves (for Block CH). The actual
simulation guarantee will be in `CG.Spec`.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Cal.Model

open Filter PolyHam
open scoped FastCore

variable {ι : Type} {l : Filter ι} {D : Dim} (M : Model D l)

/-- Generator of the nominal action: fixed command. -/
def fixed (η : ι → ℝ) (a : Cmd D.d) : NHam D l :=
  a.shape.ham M.s (AGerm.const (fun i => a.time (η i)))

/-- Generator of the nominal action. -/
def gen (η : ι → ℝ) (a : ι → Cmd D.d) : NHam D l :=
  ∑ c, (AGerm.const (fun i => if a i = c then 1 else 0) : NGerm D l ℝ) • M.fixed η c

/-- Nominal action. -/
def nom (η : ι → ℝ) (a : ι → Cmd D.d) := M.exp (M.gen η a)

end OAI.MathematicalPhysics.NewtonianGravity.Three.Cal.Model

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CG
open NC Filter Cal
open scoped FastCore

variable {ι : Type} {l : Filter ι} {D : Dim}

/-- Shared Hamiltonians, and duration (in bottom ticks). -/
structure Letters (D : Dim) (l : Filter ι) where
  m : ι → ℕ
  H : Letter D.d → NHam D l

namespace Letters
variable (t : Letters D l)

/-- Log, normalized to one bottom tick. -/
def avg (a : Letter D.d) : NHam D l :=
  (AGerm.const (fun i => (t.m i : ℝ)⁻¹) : NGerm D l ℝ) • t.H a

/-- Model map for a letter. -/
def map (M : Model D l) (η : ι → ℝ) (a : Letter D.d) : LGEnd l D.phaseDom :=
  (M.exp (M.fixed η (.letter a)) * M.exp (t.H a)).val

/-- Letters calibrated and predictable. -/
structure Good (C : Ctx ι) (k : Knobs) (M : Model D C.l) (t : Letters D C.l) : Prop where
  pos : ∀ᶠ i in C.l, 0 < t.m i
  size : (fun i => (t.m i : ℝ)) =O[C.l] M.w 0.00001
  easy : Runs .nc C t.m
  deg (a) : (t.H a).totalDegree ≤ k.ord 14000
  tick (a) : M.Tick 1 (t.avg a)
  mark : M.Mark 1 (t.avg .blank)
  pred (a v) : GPred C (k.lo 24500) (k.hi 24500) ((t.H a).coeff v)

end Letters
end OAI.MathematicalPhysics.NewtonianGravity.Three.CG
