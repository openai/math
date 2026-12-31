module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Principal.Criteria
public import OAI.Analysis.AsymptoticField.ComplexVector
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.World
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Structure
import OAI.Analysis.AsymptoticField.Chain
import OAI.Analysis.AsymptoticField.Regular

/-! # Crossing from real frozen aprons to principal inversion

Pass frozen frame pairs from a real apron score to the symbol
algebra. We use only two node data (deformation gradient and a
rate) as symbols on the new domain; no rate or analytic estimates
for the frozen displacements or velocities themselves. We read off
the **update** gradients on the real apron, including their
nilpotent structure, rank and mean properties, by the fast
derivatives and the aperture character.

This file sets requirements (`PhaseCrossingData.OK`) and obtains the
one-angle calculus shared by the increments. In Cross,
`PhaseCrossingData.OK.stage` constructs the principal layer identities.

Used for the RX vertical oscillation construction (P), and the
RR sleeve inversion (K). See also Route, for the complementary
interface to frequency selection and repair; we share its indexing
(q = 1 dummy slot; q = 2 first real slot).
-/

open OAI.Analysis.AsymptoticField.GaugeSpace
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Vertical.Wrapper

open Analysis.AsymptoticField Set PressureFeedback Principal Realm
open scoped FastCol Matrix Matrix.Norms.Elementwise Principal.Fast
open Matrix NonlinearStack
open DifferentialLayer (Defo)

section
variable {m : ℕ}

/-- Nodes of an `m+1`-slot tower read in packet indexing. -/
def index (m q : ℕ) : Fin (m + 2) := ⟨min (q - 2) (m + 1), by omega⟩

lemma index_node (n : Fin (m + 2)) : index m (n.val + 2) = n :=
  Fin.ext (by rw [index]; simp; omega)

lemma index_prev (j : Fin (m + 1)) : index m (j.val + 2) = j.castSucc :=
  index_node j.castSucc

lemma index_next (j : Fin (m + 1)) : index m (j.val + 2 + 1) = j.succ :=
  index_node j.succ

lemma slot_cases {q} (h : 1 ≤ q) (l : q < m + 3) :
    q = 1 ∨ ∃ j : Fin (m + 1), q = j.val + 2 := by
  by_cases one : q = 1
  · exact .inl one
  · exact .inr ⟨⟨q - 2, by omega⟩, by dsimp; omega⟩

end

variable [Scale] {X ι E : Type} [Fintype ι] [DecidableEq ι]
variable {R : Realm X ι} {w : World ι} {m : ℕ}

/-- A tower of frozen deformation pairs. In particular, if Q is the deformation
update 1 + fast Jacobian of the time primitive of v, one step (under score OK) is
(F,D) ↦ (FQ, DQ + F Q'). We need not have F' = D. -/
structure Frozen (s : Score w m) (f : Fin (m + 2) → DifferentialLayer.Defo w.Sym)
    (v : Fin (m + 1) → Vec w.Sym) : Prop where
  pref (n) : DifferentialLayer.DPred (s.stack.pref n) (f n)
  velocity (j : Fin (m + 1)) : DifferentialLayer.VPred (s.stack.pref j.succ) (v j)
  child (j : Fin (m + 1)) : (s.cell j).fChild (f j.castSucc) (v j) = f j.succ

/-- Crossing data. The two sides do not have to use precisely
the same phase normalization. Also the packet may silence a score
angle (probe angle).

We identify symbols for the node frames (F,D) in a new algebra by
how they read on real paths ('pegs'). In K, essentially restriction
to one label: a single peg, path coordinate just time. In P, symbols
also encode continuation along arcs off those paths; keys:
`lift`, `tests`. -/
structure PhaseCrossingData (R : Realm X ι) (E : Type) (w : World ι) (m : ℕ) where
  base : Base R E
  label : E → AsymptoticVector3
  peg : X → E
  s : Score w m
  f : Fin (m + 2) → DifferentialLayer.Defo w.Sym
  v : Fin (m + 1) → Vec w.Sym
  /-- Symbols for node frames. -/
  F : Fin (m + 2) → Mat R.A
  /-- Symbols for the deformation pair second components. -/
  D : Fin (m + 2) → Mat R.A
  tick : Fin (m + 1) → ι
  /-- Phase covectors, with packet normalization. -/
  k : E → ι → AsymptoticVector3

namespace PhaseCrossingData

variable (b : PhaseCrossingData R E w m)

def frame (n : Fin (m + 2)) : Frame R where
  F := b.F n
  B := (b.F n)ᵀ * b.D n - (b.D n)ᵀ * b.F n

def leap (n r) := (b.F n).adjugate * b.F r

/-- Principal frames and update increments.

Expressed algebraically in node frames; in particular, the update
`J` does *not* require differentiation in the new algebra. Later we
show J still represents time differentiation of H (on paths,
hence also along arcs, with speed factor). -/
def stack : Stack R where
  N q := b.frame (index m q)
  H q := b.leap (index m q) (index m (q + 1)) - 1
  J q :=
    let n := index m q; let r := index m (q + 1)
    (b.F n).adjugate * (b.D r - b.D n * b.leap n r)

/-- Fix a position in all angles except this level. -/
def circle (R : Realm X ι) (q : ℕ) (β : Θ ι) :=
  {θ : Θ ι | ∀ i, R.lev i ≠ q → θ i = β i}

/-- Effective slope on an aperture. Invariant shifts for the frozen
data; in RX we can use these for *all* symbols. First alternative:
invariance gives a one-angle description, with predicted slope k.
Other alternative: no dependence, k can be chosen freely. -/
def Mask (j : Fin (m + 1)) (e : E) (θ : Θ ι) (k : AsymptoticVector3) : Prop :=
  let q := j.val + 2
  let shut (a) := a = 0 ∨ (b.label e, θ) ∈ b.s.gate j a
  (∃ μ : Θ ι, μ (b.tick j) = 1 ∧ k = ∑ i ∈ R.slot q, μ i • b.k e i ∧
    ∀ a ∈ circle R q 0, μ ⬝ᵥ a = 0 → shut a) ∨
  (∀ a ∈ circle R q 0, shut a)

/-- A slot with just the one angle in the packet. -/
def Single (j : Fin (m + 1)) :=
  ∀ i, R.lev i = j.val + 2 → i = b.tick j

abbrev point (e : E) (t : 𝓡) (θ : Θ ι) := w.here (t, b.label e, θ)

/-- A symbol agrees with its real apron counterpart. -/
def Reads (a : R.A) (g : w.Sym) : Prop :=
  ∀ e t, t ∈ b.base.I → ∀ θ, b.base.ev e t θ a = g (b.point e t θ)

def ReadsM (A : Mat R.A) (G : Mat w.Sym) : Prop :=
  ∀ r c, b.Reads (A r c) (G r c)

/-- If all packet symbols share the gate invariances. -/
def Gated : Prop :=
  ∀ a x θ j u, (b.label (b.peg x), θ) ∈ b.s.gate j u →
    R.eval x (θ + u) a = R.eval x θ a

open scoped Topology

structure OK (p : Packet R) : Prop where
  score : b.s.OK
  frozen : Frozen b.s b.f b.v
  label (e) : b.label e ∈ w.W
  times : b.base.I ⊆ w.U
  tests : b.base.TestsMoves
  /-- Peg-wise identity theorem for continuation. -/
  lift (x) {a a' : R.A} {θ θ'} :
    (∀ t ∈ b.base.I, b.base.ev (b.peg x) t θ a = b.base.ev (b.peg x) t θ' a') →
    R.eval x θ a = R.eval x θ' a'
  F (n) : b.ReadsM (b.F n) (b.f n).1
  D (n) : b.ReadsM (b.D n) (b.f n).2
  det (n e θ) : ∀ t ∈ b.base.I, ∀ᶠ u in 𝓝 t, (SymbolAlgebra.A.mat (b.point e u θ) (b.f n).1).det = 1
  count : R.n = m + 3
  level (i) : R.lev i ≠ 0 → R.lev i = (b.s.slot i).val + 2
  tick (j) : R.lev (b.tick j) = j.val + 2
  /-- Gate closes silenced angles (we need the invariance only for
  the frozen data, not for the whole packet algebra). -/
  quiet (i) : R.lev i = 0 → ∀ e θ (r : 𝓡), (b.label e, θ) ∈ b.s.gate (b.s.slot i) (r • axis i)
  mask (j e θ) : ∃ k, b.Mask j e θ k
  packet (e t) (ht : t ∈ b.base.I) (θ i) (hi : R.lev i ≠ 0) (r) :
    b.base.ev e t θ (p.k i r) = b.k e i r
  /-- Units change is label- and slot-dependent (uniform in time and angles). -/
  slopes (j : Fin (m + 1)) (e) : ∃ d : 𝓡, d ≠ 0 ∧
    ∀ i, R.lev i = j.val + 2 → ∀ t ∈ w.U, ∀ θ,
      SymbolAlgebra.A.vec (b.point e t θ) (b.s.wave i) = d • b.k e i

structure Paid (p : Packet R) : Prop where
  F (n x θ) : ‖R.me x θ (b.F n)‖ ≤ p.C
  B (n x θ) : ‖R.me x θ (b.frame n).B‖ ≤ p.C
  sector (n x θ) : Sector (R.me x θ (b.F n))

end PhaseCrossingData

/-! ## One-angle derivatives through an aperture

Under the local gate invariances, a mask implies one-angle
differentiation at the effective slope. Apply to symbol
derivatives as well as to the actual fast derivatives of the
underlying (real-domain) apron data.

Compare the one-angle character argument (`SingleAngleGeometry.Station.fast`)
for the apron's own angles. Here we need it on a different domain,
sometimes extended in time (P); and in K while omitting an angle.
-/

namespace PhaseCrossingData

variable {p : Packet R} {b : PhaseCrossingData R E w m}
variable {j : Fin (m + 1)} {e : E} {θ β : Θ ι} {k : AsymptoticVector3}

lemma Single.slot (s : b.Single j) (tick : R.lev (b.tick j) = j.val + 2) :
    R.slot (j.val + 2) = {b.tick j} := by
  ext
  simpa [slot] using Iff.intro (s _) (by rintro rfl; exact tick)

lemma Single.mask (s : b.Single j) (tick : R.lev (b.tick j) = j.val + 2) (e θ) :
    b.Mask j e θ (b.k e (b.tick j)) := by
  refine .inl ⟨Pi.single (b.tick j) 1, by simp, by simp [s.slot tick], ?_⟩
  intro a ha z
  left
  funext i
  by_cases hi : R.lev i = j.val + 2
  · rw [s i hi]; simpa using z
  · exact ha i hi

omit [DecidableEq ι] in
lemma dark {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    {g : Θ ι → Y} {u} (hg : DifferentiableAt 𝓡 g β)
    (hz : ∀ r : 𝓡, g (β + r • u) = g β) : dirDerivWithin univ u g β = 0 := by
  apply (hasDerivAt_dirDerivWithin_line hg u).unique
  simp only [hz]
  exact hasDerivAt_const ..

namespace OK

variable (h : b.OK p)
include h

lemma through (hβ : β ∈ circle R (j.val + 2) θ) {a}
    (ha : (b.label e, θ) ∈ b.s.gate j a) :
    (b.label e, β) ∈ b.s.gate j a :=
  h.score.cylinder (h.label e) ha fun i hi => hβ i fun eq => by
    rw [h.level i (by omega)] at eq
    omega

/-- One-angle rule at slot j: fast derivative in packet units reads as
k × tick-angle derivative. Only uses invariance for this slot. -/
lemma direction {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    {g : Θ ι → Y} (hg : DifferentiableAt 𝓡 g β) (hM : b.Mask j e θ k)
    (hβ : β ∈ circle R (j.val + 2) θ)
    (gate : ∀ a, (b.label e, β) ∈ b.s.gate j a → g (β + a) = g β) (c) :
    ∑ i ∈ R.slot (j.val + 2), b.k e i c • dirDerivWithin univ (axis i) g β =
      k c • dirDerivWithin univ (axis (b.tick j)) g β := by
  let v := ∑ i ∈ R.slot (j.val + 2), b.k e i c • axis i
  let u := v - k c • axis (b.tick j)
  have z : dirDerivWithin univ u g β = 0 := by
    apply dark hg
    intro r
    suffices r • u = 0 ∨ (b.label e, θ) ∈ b.s.gate j (r • u) from
      this.elim (fun e => by rw [e, add_zero]) (fun h' => gate _ (h.through hβ h'))
    -- The shift lives in our slot
    have here : r • u ∈ circle R (j.val + 2) 0 := by
      intro l hl
      have off (i) (hi : R.lev i = j.val + 2) : axis i l = 0 :=
        Pi.single_eq_of_ne (by rintro rfl; contradiction) _
      have : v l = 0 := by
        unfold v
        rw [Finset.sum_apply]
        exact Finset.sum_eq_zero fun i hi => by
          rw [Pi.smul_apply, off i (by simpa [slot] using hi), smul_zero]
      simp [u, this, off _ (h.tick j)]
    rcases hM with ⟨μ, tick, rfl, shut⟩ | shut
    · apply shut _ here
      simp [u, v, axis, dotProduct_smul, dotProduct_sum, tick, Finset.sum_apply, mul_comm]
    · exact shut _ here
  simpa [u, v, dirDerivWithin, map_sum, sub_eq_zero] using z

lemma slope_eq (x θ i) (hi : R.lev i ≠ 0) (c) :
    R.eval x θ (p.k i c) = b.k (b.peg x) i c := by
  refine Eq.trans ?_ ((R.eval x θ).commutes _)
  exact h.lift x fun _ ht => (h.packet _ _ ht _ i hi _).trans ((b.base.ev ..).commutes _).symm

omit h in
lemma eval_freq (j : Fin (m + 1)) (e x β)
    (k : ∀ i, R.lev i ≠ 0 → ∀ c, R.eval x β (p.k i c) = b.k e i c) (a c) :
    R.eval x β (p.D₀ (j.val + 2) c a) =
      ∑ i ∈ R.slot (j.val + 2), b.k e i c • R.eval x β (R.d i a) := by
  rw [Packet.D₀_apply, map_sum]
  exact Finset.sum_congr rfl fun i hi => by
    simp only [slot, Finset.mem_filter] at hi
    rw [map_mul, k i (by omega), Algebra.smul_def]

/-- One-angle rule for the packet derivative if the packet is gated. -/
lemma line (g : b.Gated) {x} (hM : b.Mask j (b.peg x) θ k)
    (hβ : β ∈ circle R (j.val + 2) θ) (a c) :
    R.eval x β (p.D₀ (j.val + 2) c a) = k c * R.eval x β (R.d (b.tick j) a) := by
  rw [eval_freq _ _ _ _ (h.slope_eq x β), ← Algebra.smul_def]
  simp_rw [eval_d]
  exact h.direction ((R.cdr _ _ _).diff.differentiableAt Filter.univ_mem)
    hM hβ (g a x β j) c

/-- For a single-angle slot no gating is needed. -/
lemma single (s : b.Single j) (x β a c) :
    R.eval x β (p.D₀ (j.val + 2) c a) =
      b.k (b.peg x) (b.tick j) c * R.eval x β (R.d (b.tick j) a) := by
  rw [eval_freq _ _ _ _ (h.slope_eq x β), s.slot (h.tick j), Finset.sum_singleton, Algebra.smul_def]

lemma dummy : p.D₀ 1 = 0 := by
  have : R.slot 1 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi => by
    simp [slot] at hi
    have := h.level i (by omega); omega
  funext c
  simp [Packet.D₀, this]

/-! ## Reading along a real peg -/

variable {t : 𝓡}

omit h in
/-- Apron path with time fixed. -/
abbrev sectionAt (b : PhaseCrossingData R E w m) (e) (t) (g : w.Sym) (θ) := g (b.point e t θ)

lemma site (ht : t ∈ w.U) (e θ) : (t, b.label e, θ) ∈ w.S :=
  ⟨ht, h.label e, trivial⟩

lemma reg (ht : t ∈ w.U) (g : w.Sym) :
    RegularAt (w.play g) (t, b.label e, θ) :=
  (h.score.world.reg g).regAt (h.score.world.open_S.mem_nhds (h.site ht ..))

lemma slice₁ (ht : t ∈ w.U) (g : w.Sym) :
    RegularAt (fun z => w.play g (t, z)) (b.label e, θ) :=
  (h.reg ht g).comp (f := fun z => (t, z)) ((RegularAt.const _).prod .id)

lemma slice (ht : t ∈ w.U) (g : w.Sym) :
    RegularAt (sectionAt b e t g) θ :=
  (h.slice₁ ht g).comp (f := fun β => (b.label e, β)) ((RegularAt.const _).prod .id)

lemma angle (ht : t ∈ w.U) (e θ) (i : ι) (g : w.Sym) :
    w.daAngle i g (b.point e t θ) = dirDerivWithin univ (axis i) (sectionAt b e t g) θ :=
  (h.score.world.daAngle i g (h.site ht e θ)).trans
    (((h.slice₁ ht g).dirDerivWithin_right _).trans ((h.reg ht g).dirDerivWithin_right _)).symm

lemma time (ht : t ∈ w.U) (e θ) (g : w.Sym) :
    HasDerivAt (fun r => g (b.point e r θ)) (SymbolAlgebra.A.dt g (b.point e t θ)) t := by
  rw [point, h.score.world.dt g (h.site ht ..)]
  exact hasDerivAt_dirDerivWithin_left (h.reg ht g).diff

lemma mean (ht : t ∈ w.U) (e θ) (i : ι) (g : w.Sym) (L : 𝓡 →L[𝓡] 𝓒) :
    intervalIntegral 0 1 (fun r => L (w.daAngle i g (b.point e t (θ + r • axis i)))) = 0 := by
  have n := (h.score.world.reg (w.daAngle i g)).ni
  rw [intervalIntegral_clm (n.comp ((NearlyInternalOn.const t).prod ((NearlyInternalOn.const _).prod
    ((NearlyInternalOn.const θ).add (NearlyInternalOn.id.smul (.const _)))))
      (fun _ _ => h.site ht e _))]
  have vanish : SymbolAlgebra.A.avg i (w.daAngle i g) = 0 := by
    change SymbolAlgebra.A.avg i (SymbolAlgebra.A.const (w.da i) * SymbolAlgebra.A.da i g) = 0
    rw [(SymbolAlgebra.A.indep_const ..).avg_mul, SymbolAlgebra.A.avg_da_self, mul_zero]
  have eq := h.score.world.avg i (w.daAngle i g) (h.site ht e θ)
  rw [vanish] at eq
  simp only [SymbolAlgebra.ea, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero] at eq
  exact (congrArg L eq.symm).trans (map_zero _)

/-- On real apron, own normalized derivative equals scaled packet formula
(silenced angles contribute nothing on gated data). -/
lemma fast (j) (e : E) (ht : t ∈ w.U) :
    ∃ d : 𝓡, d ≠ 0 ∧ ∀ g, b.s.Gated g → ∀ θ c,
      b.s.fast j c g (b.point e t θ) =
        d * ∑ i ∈ R.slot (j.val + 2), b.k e i c * w.daAngle i g (b.point e t θ) := by
  obtain ⟨d, ne, equ⟩ := h.slopes j e
  refine ⟨d, ne, fun g hg θ c => ?_⟩
  rw [Score.fast_apply, SymbolAlgebra.A.sum_apply, Finset.mul_sum]
  rw [← Finset.sum_subset (s₁ := R.slot (j.val + 2)) _ _]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have eq := congrFun (equ i (by simpa [slot] using hi) _ ht θ) c
    rw [SymbolAlgebra.A.vec_apply, Pi.smul_apply, smul_eq_mul] at eq
    rw [SymbolAlgebra.A.mul_apply, eq, _root_.mul_assoc]
  · intro i hi
    simp only [slot, Finset.mem_filter] at hi
    exact Score.mem_angles.mpr <| Fin.ext (by have := h.level i (by omega); omega)
  · intro i hi off
    have zi : R.lev i = 0 := by
      by_contra nz
      simp [slot, h.level i nz, Score.mem_angles.mp hi] at off
    rw [SymbolAlgebra.A.mul_apply, h.angle ht, dark (h.slice ht g).diff, mul_zero]
    exact fun r => hg _ (h.site ht e θ) _ _ (h.quiet i zi e θ r)

/-- Thus the one-angle rule on the apron itself, giving exact rank ≤ 1. -/
lemma longitudinal (hM : b.Mask j e θ k) (ht : t ∈ w.U) :
    ∃ d : 𝓡, ∀ g, b.s.Gated g → ∀ β ∈ circle R (j.val + 2) θ, ∀ c,
      b.s.fast j c g (b.point e t β) =
        (d * w.daAngle (b.tick j) g (b.point e t β)) * k c := by
  obtain ⟨d, _, eq⟩ := h.fast j e ht
  refine ⟨d, fun g hg β hβ c => ?_⟩
  rw [eq g hg, _root_.mul_assoc, mul_comm _ (k c)]
  simp_rw [h.angle ht]
  exact congrArg (d * ·) (h.direction (h.slice ht g).diff hM hβ (hg _ (h.site ht e β) j) c)

/-! ## Transferring derivatives and independence -/

variable {a : R.A} {g : w.Sym}

omit h in
lemma real (rd : b.Reads a g) : b.base.Real a :=
  fun e t ht θ => by rw [rd e _ ht]; simp

lemma angle_read (rd : b.Reads a g) (i) :
    b.Reads (R.d i a) (w.daAngle i g) := by
  intro e t ht θ
  rw [h.angle (h.times ht), eval_d]
  simp_rw [rd e _ ht]
  exact (h.slice (h.times ht) g).cdr.dirDerivWithin_ofReal _

lemma free_read {q : ℕ} (hq : 1 ≤ q) (rd : b.Reads a g)
    (pref : b.s.Early (index m q) g) : R.free q a :=
  (R.free_iff ..).mpr fun i hi => b.base.ext fun _ _ ht _ => by
    have : index m q ≤ (b.s.slot i).castSucc :=
      Fin.le_def.mpr (by dsimp [index]; have := h.level i (by omega); omega)
    rw [h.angle_read rd i _ _ ht, daAngle_indep (pref i this), SymbolAlgebra.A.zero_apply,
      map_zero, map_zero]

lemma rate_read {a' : R.A} (rd : b.Reads a g) (dr : b.Reads a' (SymbolAlgebra.A.dt g)) :
    b.base.Rate a a' := by
  intro e θ t ht
  rw [dr e _ ht]
  exact (cOfReal_hasDerivAt (h.time (h.times ht) e θ g)).hasDerivWithinAt.congr_of_mem
    (fun _ hu => rd e _ hu θ) ht

/-- On symbols extending a row of real fast derivatives, the curl
(slot derivative without shift) vanishes, because the underlying
derivatives commute. -/
lemma closed {A : Vec R.A} (hg : b.s.stack.pref j.succ g)
    (rd : ∀ c, b.Reads (A c) (b.s.fast j c g)) :
    ClosedFor (p.D₀ (j.val + 2)) A := by
  refine fun i l => b.base.ext fun e t ht θ => ?_
  obtain ⟨d, ne, eq⟩ := h.fast j e (h.times ht)
  have step r c : (d : 𝓒) * b.base.ev e t θ (p.D₀ (j.val + 2) r (A c)) =
      b.s.fast j r (b.s.fast j c g) (b.point e t θ) := by
    have pref := (h.score.curved_fast j c).pref h.score hg
    rw [eval_freq _ _ _ _ (h.packet _ _ ht θ), eq _ pref.2, map_mul, map_sum]
    simp_rw [h.angle_read (rd c) _ e t ht, Algebra.smul_def, map_mul]
  apply mul_left_cancel₀ ((map_ne_zero (algebraMap 𝓡 𝓒)).mpr ne)
  rw [step, step, h.score.fast_comm j i j l g]

/-- Extend tick-mean vanishing of a gated fast derivative. Take the
mean *as a symbol*, then test back on pegs where we have one-angle
differentiation (and derivative integrates to zero). -/
lemma still {c} (hg : b.s.Gated g) (rd : b.Reads a (b.s.fast j c g))
    (ha : R.free (j.val + 2 + 1) a) :
    Still (b.tick j) a := by
  obtain ⟨z, send⟩ := send_exists (a := a) (i := b.tick j) Realm.mean
    (by rw [h.tick]; exact ha)
  have avg := avg_iff.mpr send
  suffices z = 0 by
    intro x θ
    rw [← avg, this, map_zero]
  refine b.base.ext fun e t ht θ => ?_
  rw [avg, map_zero]
  obtain ⟨k, hM⟩ := h.mask j e θ
  obtain ⟨d, eq⟩ := h.longitudinal hM (h.times ht)
  let L := cOfRealCLM.comp
    ((d * k c) • ContinuousLinearMap.id 𝓡 𝓡)
  refine Eq.trans (intervalIntegral_congr ?_) (h.mean (h.times ht) e θ (b.tick j) g L)
  intro r _
  have hr : θ + r • axis (b.tick j) ∈ circle R (j.val + 2) θ := by
    intro i hi
    have ne : i ≠ b.tick j := fun e => hi (e ▸ h.tick j)
    simp [axis, ne]
  dsimp only
  rw [rd _ _ ht, eq _ hg _ hr, mul_right_comm]
  rfl

lemma outer {v : Vec w.Sym} (hv : ∀ r, b.s.Gated (v r))
    (hM : b.Mask j e θ k) (hβ : β ∈ circle R (j.val + 2) θ) (ht : t ∈ w.U) :
    ∃ l, SymbolAlgebra.A.mat (b.point e t β)
      (DifferentialLayer.jacobian (b.s.fast j) v) = vecMulVec l k := by
  obtain ⟨d, eq⟩ := h.longitudinal hM ht
  exact ⟨fun r => _, Matrix.ext fun r c => eq (v r) (hv r) β hβ c⟩

omit h in
private lemma pivot (k : AsymptoticVector3) : ∃ c d, ∀ i, k i * d * k c = k i := by
  by_cases h : ∃ i, k i ≠ 0
  · obtain ⟨i, ne⟩ := h
    exact ⟨i, (k i)⁻¹, fun _ => inv_mul_cancel_right₀ ne _⟩
  · simp only [not_exists, ne_eq, not_not] at h
    exact ⟨0, 0, by simp [h]⟩

/-- The Jacobian row condition extends from pegs. `lift` only tests
symbol identities, so test the condition as a pivot identity. -/
lemma row {v : Vec w.Sym} {A : Mat R.A} (hv : ∀ r, b.s.Gated (v r))
    (rd : b.ReadsM A (DifferentialLayer.jacobian (b.s.fast j) v))
    {x} (hM : b.Mask j (b.peg x) θ k) (hβ : β ∈ circle R (j.val + 2) θ) :
    Row (R.me x β A) (fun i => ↑(k i)) := by
  obtain ⟨i, d, eq⟩ := pivot k
  refine ⟨fun r => d * R.eval x β (A r i), Matrix.ext fun r c => ?_⟩
  rw [me_apply, vecMulVec_apply, mul_comm _ (k c : 𝓒), ← _root_.mul_assoc,
    ← smul_eq_mul, ← map_smul]
  refine h.lift x fun t ht => ?_
  obtain ⟨l, el⟩ := h.outer hv hM hβ (h.times ht)
  rw [map_smul, smul_eq_mul, rd r i _ _ ht, rd r c _ _ ht,
    ← map_mul, ← map_mul, ← SymbolAlgebra.A.mat_apply, ← SymbolAlgebra.A.mat_apply, el,
    vecMulVec_apply, vecMulVec_apply, mul_left_comm, eq]

end OK
end PhaseCrossingData
end PressureFeedback.Vertical.Wrapper
end

end OAI.MathematicalPhysics.NavierStokes
