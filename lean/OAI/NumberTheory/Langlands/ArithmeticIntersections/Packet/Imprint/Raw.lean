module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Imprint.InterpolationAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.Subspace
public import OAI.NumberTheory.Langlands.RawPP.Closed.RankClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Support
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MobilePP.MobileMetric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MobilePP.NomEmb.NomMetric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Fit

/-!
# Subsystem supported on genuine packets and its completion
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter
open scoped Ac Topology NNReal ENNReal
variable {S : Space} {a b : Mat}

namespace Imprint
open scoped Pointwise

/-- Fixed predicates for a family of endomorphisms. The parameter and
condition allow restricting to permutation lifts along some context. -/
def fixed (A : RawPP Mat) {ι : Type*} (H : ι → Prop) (f : (i : ι) → H i → A.Hom A) :
    A.Closed where
  mem x := ∀ i h, (f i h).app x = x
  top _ _ := (f ..).app_top
  bot _ _ := (f ..).app_bot
  sup hx hy i h := by rw [RawPP.Hom.app_sup, hx i h, hy i h]
  inf hx hy i h := by rw [RawPP.Hom.app_inf, hx i h, hy i h]
  map _ _ hx i h := by rw [RawPP.Hom.app_map, hx i h]
  pre _ _ hx i h := by rw [RawPP.Hom.app_pre, hx i h]

def context (S : Space) (s : Set Wire) : S.Closed :=
  fixed _ (fun g : Sym => ∀ w ∈ s, g • w = w) (fun g _ => S.rename g)

theorem mem_context (s : Set Wire) (x : S.pred a) :
    (context S s).mem x ↔ Supports s x := Iff.rfl

theorem isClosed_context (s : Set Wire) :
    IsClosed {x : S.pred a | (context S s).mem x} := S.isClosed_supports s

theorem Raw.one {x : S.pred a} {y : S.pred b} (hx : Raw S x)
    (h : ∀ s, (context S s).mem x → (context S s).mem y) : Raw S y := by
  obtain ⟨s, hs, h₁, h₂⟩ := hx
  exact ⟨s, hs, h₁, h s h₂⟩

theorem Raw.two {x y z : S.pred a} (hx : Raw S x) (hy : Raw S y)
    (h : ∀ s, (context S s).mem x → (context S s).mem y → (context S s).mem z) :
    Raw S z := by
  obtain ⟨s, hs, h₁, h₂⟩ := hx
  obtain ⟨t, ht, h₃, h₄⟩ := hy
  exact ⟨s ∪ t, hs.union ht, union_subset h₁ h₃,
    h _ (h₂.mono subset_union_left) (h₄.mono subset_union_right)⟩

def rawSystem (S : Space) : S.Closed where
  mem x := Raw S x
  top := ⟨∅, finite_empty, empty_subset _, (context S ∅).top⟩
  bot := ⟨∅, finite_empty, empty_subset _, (context S ∅).bot⟩
  sup hx hy := hx.two hy fun s => (context S s).sup
  inf hx hy := hx.two hy fun s => (context S s).inf
  map f _ hx := hx.one fun s => (context S s).map f
  pre f _ hx := hx.one fun s => (context S s).pre f

@[simp] theorem PacketName.wire_smul (p : PacketName) (g : Sym) :
    (g • p).wire = g • p.wire := rfl

theorem Raw.smul {x : S.pred a} (hx : Raw S x) (g : Sym) : Raw S (g • x) := by
  obtain ⟨s, hs, h₁, h₂⟩ := hx
  refine ⟨g • s, hs.image _, ?_, h₂.smul g⟩
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨p, rfl⟩ := h₁ hw
  exact ⟨g • p, rfl⟩

theorem Raw.packet {p : PacketName} {x : S.pred a} (hx : Supports {p.wire} x) : Raw S x :=
  ⟨_, finite_singleton _, singleton_subset_iff.mpr (mem_range_self _), hx⟩

/-- Complete the genuine finite contexts. -/
def genuine (S : Space) : S.Subspace where
  toClosed := (rawSystem S).rankClosure
  closed _ := by
    simp only [RawPP.Closed.mem_rankClosure]
    exact isClosed_closure
  smul g _ _ hx := by
    rw [RawPP.Closed.mem_rankClosure] at hx ⊢
    exact map_mem_closure (S.isometry g).continuous hx fun _ h => Raw.smul h g

theorem mem_genuine {x : S.pred a} :
    (genuine S).mem x ↔ x ∈ closure {y | Raw S y} := (rawSystem S).mem_rankClosure _

/-- Raw predicate as member. -/
def Raw.here {x : S.pred a} (hx : Raw S x) : (genuine S).space.pred a :=
  (genuine S).ofMem x (mem_genuine.mpr (subset_closure hx))

@[simp] theorem Raw.emb_here {x : S.pred a} (hx : Raw S x) :
    (genuine S).emb hx.here = x := rfl

theorem genuine_dense (x : (genuine S).space.pred a) :
    x ∈ closure {y | Raw (genuine S).space y} := by
  have hx := mem_genuine.mp ((genuine S).emb_mem x)
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.mp hx ε hε
  change Raw S y at hy
  refine ⟨hy.here, ?_, ?_⟩
  · obtain ⟨s, hf, hs, h⟩ := hy
    exact ⟨s, hf, hs, (genuine S).emb.supports_app.mp h⟩
  · rwa [← (genuine S).emb.isometry.dist_eq]

theorem genuine_recover (h : (genuine S).space.Gauge) (x : (genuine S).space.pred a) :
    ∃ r : ℕ → _, (∀ n, Raw _ (r n)) ∧
      Tendsto r atTop (𝓝 x) ∧ Tendsto (fun n => h (r n)) atTop (𝓝 (h x)) := by
  apply h.fit_recover _ (genuine_dense x)
  rintro y ⟨s, hf, hs, hy⟩
  exact ⟨s, hy, fun _ hz => ⟨s, hf, hs, hz⟩⟩

end Imprint
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
