module
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Rational
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Tensor
public import OAI.NumberTheory.BSD.RADCOM.Cat.ArrMetric
import Mathlib.Topology.Sequences
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductTopology

/-!
# Visible cuts

Visible cuts are the closure of rational ones in the rank metric,
a closed sublattice stable under rectangles, sums and rational maps.

Map preservation is in `Map`, invariance of visible cuts under
commensurability in `Forms`.
-/

set_option maxHeartbeats 60000

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Filter Topology

variable {W : Coh} {A B C : W.C.Ob} {X Y : W.G.Cut}

theorem Reg.visible (h : W.Reg A X) : W.Visible A X :=
  ⟨h.toHost, subset_closure h⟩

@[wt] theorem Bundle.visible_bot (a : W.Bundle A) : W.Visible A ⊥ :=
  a.reg_bot.visible

@[wt] theorem Bundle.visible_full (a : W.Bundle A) :
    W.Visible A (W.η.ob A).full :=
  a.reg_full.visible

theorem visible_iff :
    W.Visible A X ↔ X ∈ closure {Y | W.Reg A Y} := by
  refine ⟨Visible.mem_closure, fun h => ⟨⟨?_,?_⟩, h⟩⟩
  · obtain ⟨_, hy⟩ := Set.nonempty_of_mem h |>.of_closure
    exact (show W.Reg A _ from hy).bundle
  · exact (isClosed_Iic.closure_subset_iff.mpr (fun _ (hy : W.Reg A _) => hy.le)) h

theorem closure_reg (W : Coh) (A) :
    closure {Y | W.Reg A Y} = {Y | W.Visible A Y} :=
  Set.ext (fun _ => visible_iff.symm)

theorem isClosed_visible (W : Coh) (A) :
    IsClosed {Y | W.Visible A Y} :=
  W.closure_reg A ▸ isClosed_closure

theorem Host.visible [W.Dense] (h : W.Host A X) : W.Visible A X := Dense.visible h

theorem dense_iff (W : Coh) :
    W.Dense ↔ ∀ ⦃A⦄, W.Bundle A →
      closure {Y | W.Reg A Y} = Set.Iic (W.η.ob A).full := by
  constructor
  · intro _ A a
    rw [W.closure_reg]
    exact Set.ext (fun _ => ⟨fun v => (Visible.toHost v).le, fun l => Host.visible ⟨a,l⟩⟩)
  · intro h
    constructor
    intro A X x
    rw [visible_iff,h x.bundle]
    exact x.le

namespace Visible

theorem induction {P : W.G.Cut → Prop} (h : W.Visible A X)
    (c : IsClosed {Y | P Y}) (b : ∀ Y, W.Reg A Y → P Y) : P X :=
  c.closure_subset_iff.mpr (fun _ hy => b _ hy) h.mem_closure

theorem approx (h : W.Visible A X) :
    ∃ v : ℕ → W.G.Cut, (∀ n, W.Reg A (v n)) ∧ Tendsto v atTop (𝓝 X) :=
  mem_closure_iff_seq_limit.mp h.mem_closure

theorem exists_dist_lt (h : W.Visible A X) {ε : ℝ} (hε : 0 < ε) :
    ∃ Y, W.Reg A Y ∧ dist X Y < ε :=
  Metric.mem_closure_iff.mp h.mem_closure ε hε

theorem unary {F : W.G.Cut → W.G.Cut} (h : W.Visible A X) (c : Continuous F)
    (r : ∀ ⦃U⦄, W.Reg A U → W.Reg B (F U)) : W.Visible B (F X) :=
  h.induction ((W.isClosed_visible B).preimage c) (fun _ u => (r u).visible)

theorem binary {F : W.G.Cut → W.G.Cut → W.G.Cut}
    (h : W.Visible A X) (k : W.Visible B Y) (c : Continuous (Function.uncurry F))
    (r : ∀ ⦃U V⦄, W.Reg A U → W.Reg B V → W.Reg C (F U V)) :
    W.Visible C (F X Y) := by
  obtain ⟨u,hu,tu⟩ := h.approx
  obtain ⟨v,hv,tv⟩ := k.approx
  exact visible_iff.mpr (mem_closure_iff_seq_limit.mpr
    ⟨fun n => F (u n) (v n), fun n => r (hu n) (hv n),
     (c.tendsto (X,Y)).comp (tu.prodMk_nhds tv)⟩)

@[wt] theorem sup (h : W.Visible A X) (k : W.Visible A Y) : W.Visible A (X ⊔ Y) :=
  h.binary k (continuous_fst.sup continuous_snd) (fun _ _ => Reg.sup)

@[wt] theorem inf (h : W.Visible A X) (k : W.Visible A Y) : W.Visible A (X ⊓ Y) :=
  h.binary k (continuous_fst.inf continuous_snd) (fun _ _ => Reg.inf)

variable [W.Strict]

@[wt] theorem mul (h : W.Visible A X) (k : W.Visible B Y) :
    W.Visible (A * B) (X * Y) :=
  h.binary k continuous_mul (fun _ _ => Reg.mul)

end Visible

section
variable [W.Strict] {f : W.G.Arr}

theorem Rational.visible_map (h : W.Rational A B f) (x : W.Visible A X) :
    W.Visible B (f.map X) :=
  x.unary f.continuous_map (fun _ => h.reg_map)

theorem Rational.visible_comap (h : W.Rational A B f) (y : W.Visible B Y) :
    W.Visible A (f.comap Y) :=
  y.unary f.continuous_comap (fun _ => h.reg_comap)

theorem Integral.visible_map (h : W.Integral A B f) (x : W.Visible A X) :
    W.Visible B (f.map X) := h.rational.visible_map x

theorem Integral.visible_comap (h : W.Integral A B f) (y : W.Visible B Y) :
    W.Visible A (f.comap Y) := h.rational.visible_comap y

@[wt] theorem Visible.box (h : W.Visible A X) (k : W.Visible B Y) :
    W.Visible (A ⊞ B) ((W.η.ob A).box (W.η.ob B) X Y) :=
  ((W.integral_inl h.bundle k.bundle).visible_map h).sup
    ((W.integral_inr h.bundle k.bundle).visible_map k)

/-- Actions of visible generic arrows, i.e. arrows with visible graph. -/
theorem visible_map (on : f :ₒ W.η.ob A ⟶ W.η.ob B)
    (g : W.Visible (A ⊞ B) f.graph) (x : W.Visible A X) :
    W.Visible B (f.map X) := by
  have b : W.Bundle B := (W.bundle_plus.mp g.bundle).2
  rw [f.map_via_graph,on.src,on.tgt]
  exact (W.integral_snd x.bundle b).visible_map
    (g.inf ((W.integral_fst x.bundle b).visible_comap x))

theorem visible_comap (on : f :ₒ W.η.ob A ⟶ W.η.ob B)
    (g : W.Visible (A ⊞ B) f.graph) (y : W.Visible B Y) :
    W.Visible A (f.comap Y) := by
  have a := (W.bundle_plus.mp g.bundle).1
  rw [f.comap_via_graph,on.src,on.tgt]
  exact (W.integral_fst a y.bundle).visible_map
    (g.inf ((W.integral_snd a y.bundle).visible_comap y))

end

/-! ## Rank-topology lemmas under `Metric` -/

variable (W) [W.Metric]

theorem isClosed_deg (A) :
    IsClosed {p : W.G.Cut × ℝ | W.Reg A p.1 ∧ p.2 ≤ W.deg A p.1} := by
  by_cases a : W.Bundle A
  · exact Metric.closed a
  have : ∀ X, ¬ W.Reg A X := fun _ h => a h.bundle
  simp [this]

theorem isClosed_deg_ge (A) (r) :
    IsClosed {X | W.Reg A X ∧ r ≤ W.deg A X} :=
  (W.isClosed_deg A).preimage (continuous_id.prodMk continuous_const)

theorem reg_of_limit {ι : Type*} {l : Filter ι} [l.NeBot]
    {u : ι → W.G.Cut} (t : Tendsto u l (𝓝 X))
    (r : ℝ) (h : ∀ᶠ i in l, W.Reg A (u i) ∧ r ≤ W.deg A (u i)) :
    W.Reg A X ∧ r ≤ W.deg A X :=
  (W.isClosed_deg_ge A r).mem_of_tendsto t h

theorem isClosed_pole (A B) :
    IsClosed {p : W.G.Arr × ℝ | W.Rational A B p.1 ∧ W.pole A B p.1 ≤ p.2} := by
  have c := ((Arr.isClosed_on (W.η.ob A) (W.η.ob B)).preimage continuous_fst).inter
    ((W.isClosed_deg (A ⊞ B)).preimage ((Arr.continuous_graph.comp continuous_fst).prodMk
      ((continuous_const (y := W.d A)).sub continuous_snd)))
  refine Eq.mp (congrArg IsClosed (Set.ext (fun p => ?_))) c
  change ((_ :ₒ _ ⟶ _) ∧ W.Reg _ p.1.graph ∧ W.d A - p.2 ≤ _) ↔
    (W.Rational A B p.1 ∧ W.pole A B p.1 ≤ p.2)
  rw [pole, sub_le_comm]
  exact ⟨fun ⟨on,g,le⟩ => ⟨⟨g.left,g.right,on,g⟩,le⟩,fun ⟨h,le⟩ => ⟨h.on,h.graph,le⟩⟩

theorem isClosed_pole_le (A B) (r) :
    IsClosed {f | W.Rational A B f ∧ W.pole A B f ≤ r} :=
  (W.isClosed_pole A B).preimage (continuous_id.prodMk continuous_const)

theorem isClosed_integral [W.Strict] (A B) : IsClosed {f | W.Integral A B f} := by
  refine Eq.mp (congrArg IsClosed (Set.ext (fun _ => ?_))) (W.isClosed_pole_le A B 0)
  change (W.Rational A B _ ∧ _) ↔ W.Integral A B _
  exact ⟨fun ⟨h,le⟩ => h.pole_le_iff.mp le,fun i => ⟨i.rational,i.pole_zero.le⟩⟩

end OAI.NumberTheory.BSD.RADCOM.Coh
