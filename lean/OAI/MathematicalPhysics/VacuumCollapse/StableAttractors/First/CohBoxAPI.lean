module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Mass.CohBox
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.StatPriceAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstHalfPacketAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstHalfUnary -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPLinear -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Hamel -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Core -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Packet and price rules for macro masses

A good mass acts on packets preserving frequency band and price,
with symmetric output. For a continuous family of good symbols we
can produce representative operators (`family_exists`) by Hamel
extension at each parameter. Continuity is recovered on packet
families (`Family.continuous`); no need for continuity as operators.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Stat

variable [Run]
attribute [local instance] Run.curr

variable {a b : ℝ}
variable {P A B : ℋ Type} [∀ [Cur], Fintype A] [∀ [Cur], Fintype B]
    {μ : Mode} {e : ℝ}

/-! ## Component algebra -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma Price.sum_fixed {ι : Type} {s : Finset ι}
    {f : ℋ (ι → P → A → B → X 4 → E)}
    (h : ∀ i ∈ s, Price a b μ e (f i)) :
    Price a b μ e (fun p i j x => ∑ k ∈ s, f k p i j x) := /-impl-/ by
  refine (Finset.sum_induction _ (Price a b μ e) (fun _ _ => add) zero h).congr ?_
  exact Ev.all (by intro; funext; simp only [Finset.sum_apply])

lemma Price.congr_packets [∀ [Cur], Nonempty P]
    [∀ [Cur], Nonempty A] [∀ [Cur], Nonempty B]
    {f g : ℋ (P → A → B → X 4 → E)}
    (hf : Price a b μ e f)
    (he : ∀ (p : ℋ P) (i : ℋ A) (j : ℋ B), Ev (f p i j = g p i j)) :
    Price a b μ e g := /-impl-/ by
  apply hf.congr
  have : Ev (∀ p i j, f p i j = g p i j) :=
    Ev.forall_dep.mpr fun p => Ev.forall_dep.mpr fun i => Ev.forall_dep.mpr (he p i)
  evt [this]
  exact funext fun p => funext fun i => funext (this p i)

section
variable {ι : Type} [Fintype ι]

lemma Price.apply {f : ℋ (P → A → B → X 4 → ι → E)}
    (h : Price a b μ e f) (k : ι) :
    Price a b μ e (fun p i j x => f p i j x k) := /-impl-/ h.clm (.proj k)

lemma Price.pi {f : ℋ (P → A → B → X 4 → ι → E)}
    (h : ∀ k, Price a b μ e (fun p i j x => f p i j x k)) :
    Price a b μ e f := /-impl-/ by
  classical
  have s : Price a b μ e (fun p i j x => ∑ k, Pi.single k (f p i j x k) : ℋ
      (P → A → B → X 4 → ι → E)) :=
    sum_fixed fun k _ => (h k).clm (.single ℝ (fun _ => E) k)
  simpa only [Finset.univ_sum_single] using s

end

lemma Packet.sum_fixed {ι : Type} {s : Finset ι}
    {f : ℋ (ι → X 4 → E)}
    (h : ∀ i ∈ s, Packet a b (f i)) :
    Packet a b (fun x => ∑ k ∈ s, f k x) := /-impl-/ by
  refine (Finset.sum_induction _ (Packet a b) (fun _ _ => add) zero_packet h).congr ?_
  exact Ev.all (by intro; funext; simp only [Finset.sum_apply])

variable {ι : Type} [Fintype ι]

lemma Packet.apply {f : ℋ (X 4 → ι → E)} (h : Packet a b f) (k : ι) :
    Packet a b (fun x => f x k) := /-impl-/ h.clm (.proj k)

lemma Packet.pi {f : ℋ (X 4 → ι → E)}
    (h : ∀ k, Packet a b (fun x => f x k)) : Packet a b f := /-impl-/ by
  classical
  have s : Packet a b ((fun x => ∑ k, Pi.single k (f x k)) : ℋ (X 4 → ι → E)) :=
    sum_fixed fun k _ => (h k).clm (.single ℝ (fun _ => E) k)
  simpa only [Finset.univ_sum_single] using s

end

namespace Mass

/-! ## Mapping properties -/

section

variable {m : ℋ Box} {M : ℋ MOp} {u : ℋ Met}

lemma Represents.symm (hM : Represents m M) (hm : Good m) (hu : Packet a b u) :
    Ev ((M u).Symm) := /-impl-/ by
  evt [hM hu, hm.symm] with h s
  rw [h]
  intro x j i
  have : m (j, i) = m (i, j) := s (i, j)
  unfold op entry
  rw [this]

lemma Represents.packet (hM : Represents m M) (hm : Good m) (hu : Packet a b u) :
    Packet a b (M u) := /-impl-/ by
  have ho : Packet a b (op m u) := Packet.pi fun i => Packet.pi fun j =>
    Packet.sum_fixed fun k _ =>
      ((hu.apply k.1).apply k.2).op (hm.bounds (i, j) k)
        (N.const_bd (1 : ℝ)).modt (hm.real _ _) (hm.echo _ _)
  exact ho.congr ((hM hu).mono fun h => h.symm)

lemma Represents.price [∀ [Cur], Nonempty P] [∀ [Cur], Nonempty A]
    [∀ [Cur], Nonempty B] {f : ℋ (P → A → B → Met)}
    (hM : Represents m M) (hm : Good m)
    (hf : Price a b μ e f) (hA : Few N A) (hB : Few N B) :
    Price a b μ e (fun p i j => M (f p i j)) := /-impl-/ by
  have ho : Price a b μ e (fun p i j => op m (f p i j)) := by
    refine Price.pi fun i => Price.pi fun j => Price.sum_fixed fun k _ => ?_
    simpa only [zero_mul, max_self, add_zero] using
      ((hf.apply k.1).apply k.2).op hA hB (hm.bounds (i, j) k) (N.const_bd (1 : ℝ))
        (hm.real _ _) (hm.echo _ _)
  exact ho.congr_packets fun p i j => (hM (hf.packet p i j)).mono fun h => h.symm

end

/-! ## Representatives -/

-- begin internal

omit [Run] in
private lemma ready : DSS.Ready 4 0 10 := by norm_num [DSS.Ready]

private lemma tame {m : ℋ Box} (hm : Good m) :
    Ev (∀ i j, ∃ C, DSS.Temper 0 C (entry m i j)) :=
  Ev.forall_finite.mpr fun i => Ev.forall_finite.mpr fun j =>
    let ⟨_, _, h⟩ := (hm.bounds i j).temper
    h.mono fun ht => ⟨_, ht⟩

omit [Run] in
private lemma slot {k : ℕ} {u : Met} (hu : DSS.Has k 10 u) (j : Index) :
    DSS.Has k 10 (fun x => u x j.1 j.2) :=
  (hu.clm (.proj j.1)).clm (.proj j.2)

private def extend (k : ℕ) (m : Box) : MOp :=
  Hamel.extend (op m) (DSS.Has k 10)

private lemma rep_extend {m : ℋ Box} (hm : Good m) :
    Represents m (extend per m) := by
  intro a b u hu
  evt [tame hm, hu.has 10] with ht hh
  refine Hamel.extend_eq (op m) (DSS.Has per 10) (DSS.has_zero ..)
    (fun hu hv => hu.add hv) (fun c {_} hu => hu.smul c) ?_ ?_ hh
  · intro u v hu hv
    funext x a b
    simp only [op, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨_, h⟩ := ht (a, b) j
    exact congrFun (h.op_add ready (slot hu j) (slot hv j)) x
  · intro c u _
    funext x a b
    simp only [op, Pi.smul_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ =>
      congrFun (DSS.op_smul_right _ c (fun x => u x j.1 j.2)) x

-- end internal

omit [Run] in
lemma entry_add (m n : Box) (i j : Index) :
    entry (m+n) i j = entry m i j + entry n i j := /-impl-/ by
  funext; simp [entry]

lemma family_exists (m : ℋ (X 4 → Box))
    (hc : Ev (∀ i j x, x ≠ 0 → ∀ ξ, ContinuousOn (fun v => m v i j (x, ξ)) cube))
    (hg : ∀ v : ℋ (X 4), Ev (v ∈ cube) → Good (m v)) :
    ∃ M : ℋ (X 4 → MOp), Family m M := /-impl-/
  ⟨fun [Cur] v => extend per (m v), hc, hg _, fun hv => rep_extend (hg _ hv)⟩

lemma Represents.add {m n : ℋ Box} {M Q : ℋ MOp}
    (hM : Represents m M) (hQ : Represents n Q) (hm : Good m) (hn : Good n) :
    Represents (m+n) (M+Q) := /-impl-/ by
  intro a b u hu
  evt [tame hm, tame hn, hu.has 10, hM hu, hQ hu] with tm tn hh h k
  rw [LinearMap.add_apply, h, k]
  funext x i a
  simp only [Pi.add_apply, op, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨_, h⟩ := tm (i, a) j
  obtain ⟨_, h'⟩ := tn (i, a) j
  rw [entry_add, h.add_op h' ready (slot hh j)]
  rfl

lemma Good.add {m n : ℋ Box} (hm : Good m) (hn : Good n) : Good (m+n) := /-impl-/ {
  real i j := by
    evt [hm.real i j, hn.real i j] with h k
    rw [entry_add]
    intro x hx ξ
    rw [Pi.add_apply, h x hx, k x hx, Pi.add_apply, map_add]
  echo i j := by
    evt [hm.echo i j, hn.echo i j] with h k
    rw [entry_add]
    exact fun ξ x => congrArg₂ (· + ·) (h ξ x) (k ξ x)
  bounds i j := by
    simp only [entry_add]
    exact fun z hz => (hm.bounds i j z hz).add (hn.bounds i j z hz)
  symm := by
    evt [hm.symm, hn.symm] with h k
    exact fun i => congrArg₂ (· + ·) (h i) (k i) }

lemma Family.add {m n : ℋ (X 4 → Box)} {M Q : ℋ (X 4 → MOp)}
    (h : Family m M) (k : Family n Q) : Family (m+n) (M+Q) := /-impl-/ {
  cont := by
    evt [h.cont, k.cont] with h k
    exact fun i j x hx ξ => (h i j x hx ξ).add (k i j x hx ξ)
  good hv := (h.good hv).add (k.good hv)
  rep hv := (h.rep hv).add (k.rep hv) (h.good hv) (k.good hv) }

open TopologicalSpace

lemma Family.continuous {m : ℋ (X 4 → Box)} {M : ℋ (X 4 → MOp)}
    (h : Family m M) [∀ [Cur], TopologicalSpace P] [∀ [Cur], Nonempty P]
    (hp : Ev (FirstCountableTopology P))
    {v : ℋ (P → X 4)} {u : ℋ (P → Met)}
    (hc : Ev (Continuous v ∧ Continuous u)) (hv : Ev (∀ p, v p ∈ cube))
    (hu : ∀ p : ℋ P, Packet a b (u p)) :
    Ev (Continuous (fun p => M (v p) (u p))) := /-impl-/ by
  have Hv (p : ℋ P) : Ev (v p ∈ cube) := hv.mono fun h => h p
  have he : Ev (∀ p, M (v p) (u p) = op (m (v p)) (u p)) :=
    Ev.forall_dep.mpr fun p => h.rep (Hv p) (hu p)
  have ho : Ev (∀ i j : Index, Continuous (fun p =>
      DSS.op (entry (m (v p)) i j) (fun y => u p y j.1 j.2))) := by
    refine Ev.forall_finite.mpr fun i => Ev.forall_finite.mpr fun j => ?_
    apply op_continuous hp 0
    · exact fun p => ⟨1, (N.const_bd (1 : ℝ)).modt, (h.good (Hv p)).bounds i j⟩
    · evt [h.cont, hc, hv] with h hc hv
      intro x hx ξ
      exact Complex.continuous_ofReal.comp ((h i j x hx ξ).comp_continuous hc.1 hv)
    · exact fun p => (((hu p).apply _).apply _).reg
    · evt [hc]
      exact continuous_pi fun _ => (continuous_apply _).comp <|
        (continuous_apply _).comp <| (continuous_apply _).comp hc.2
  evt [he, ho]
  rw [funext he]
  exact continuous_pi fun x => continuous_pi fun i => continuous_pi fun k =>
    continuous_finsetSum _ fun j _ => (continuous_apply x).comp (ho (i, k) j)

end Mass

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First
