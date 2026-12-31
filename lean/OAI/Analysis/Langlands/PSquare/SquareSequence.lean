module

public import OAI.Analysis.Langlands.PSquare

/-!
# Reading projective tensors by arbitrary sequences

Extension to the completed symmetric square, described by a rule
on sequences in the algebraic one.
-/

@[expose] public section
noncomputable section

namespace OAI.Analysis.Langlands.PSquare

open Filter Topology

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Natural map from the algebraic square. -/
abbrev algebraic : Square 𝕜 E →ₗ[𝕜] PSquare 𝕜 E := Square.mapP LinearMap.id

/-- `x` displays a tensor `t` in the completion. -/
def Via (t : PSquare 𝕜 E) (x : ℕ → Square 𝕜 E) : Prop :=
  Tendsto (fun n => algebraic (x n)) atTop (𝓝 t)

theorem exists_via (t : PSquare 𝕜 E) : ∃ x, Via t x := by
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp (Square.denseRange_mapP 𝕜 E t)
  choose x hx using hu
  exact ⟨x, (funext hx ▸ ht : Tendsto (fun n => algebraic (x n)) atTop (𝓝 t))⟩

theorem map_algebraic (f : E →L[𝕜] F) (x) :
    map f (algebraic x) = algebraic (Square.map f.toLinearMap x) := by
  induction x using Square.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul => simp [algebraic]

namespace Via

variable {s t : PSquare 𝕜 E} {x y : ℕ → Square 𝕜 E}

theorem add (hx : Via s x) (hy : Via t y) : Via (s+t) (x+y) := by
  unfold Via
  simp only [Pi.add_apply, map_add]
  exact Tendsto.add hx hy

theorem sub (hx : Via s x) (hy : Via t y) : Via (s-t) (x-y) := by
  unfold Via
  simp only [Pi.sub_apply, map_sub]
  exact Tendsto.sub hx hy

theorem smul (hx : Via t x) (r : 𝕜) : Via (r • t) (r • x) := by
  unfold Via
  simp only [Pi.smul_apply, map_smul]
  exact Tendsto.const_smul hx r

theorem map (hx : Via t x) (f : E →L[𝕜] F) :
    Via (map f t) (fun n => Square.map f.toLinearMap (x n)) := by
  unfold Via
  simp only [←map_algebraic]
  exact ((PSquare.map f).continuous.tendsto _).comp hx

end Via

variable {X Y : Type*} [AddCommGroup X] [Module 𝕜 X]
  [AddCommGroup Y] [Module 𝕜 Y]

/-- A linear map prescribed via sequences of approximants. -/
def Reads (a : (ℕ → Square 𝕜 E) →ₗ[𝕜] X) (b : PSquare 𝕜 E →ₗ[𝕜] X) : Prop :=
  ∀ ⦃t x⦄, Via t x → b t = a x


theorem exists_reads_iff (a : (ℕ → Square 𝕜 E) →ₗ[𝕜] X) :
    (∃ b, Reads a b) ↔ ∀ x, Via 0 x → a x = 0 := by
  constructor
  · rintro ⟨b,hb⟩ x hx
    rw [← hb hx, map_zero]
  · intro h
    choose z hz using exists_via (𝕜 := 𝕜) (E := E)
    have he {t x} (hx : Via t x) : a (z t) = a x := by
      rw [← sub_eq_zero, ← map_sub]
      exact h _ (sub_self t ▸ (hz t).sub hx)
    refine ⟨⟨⟨fun t => a (z t), ?_⟩, ?_⟩, fun _ _ => he⟩
    · intro s t
      rw [← map_add]
      exact he ((hz s).add (hz t))
    · intro r t
      change a (z (r • t)) = r • a (z t)
      rw [← map_smul]
      exact he ((hz t).smul r)

namespace Reads

variable {a : (ℕ → Square 𝕜 E) →ₗ[𝕜] X} {b : PSquare 𝕜 E →ₗ[𝕜] X}

theorem algebraic (h : Reads a b) (x) :
    b (algebraic x) = a (fun _ => x) := h tendsto_const_nhds

theorem unique {c} (h : Reads a b) (h' : Reads a c) : b = c := by
  apply LinearMap.ext
  intro t
  obtain ⟨_, hx⟩ := exists_via t
  exact (h hx).trans (h' hx).symm

theorem natural {a' : (ℕ → Square 𝕜 F) →ₗ[𝕜] Y} {b'} (h : Reads a b) (h' : Reads a' b')
    (f : E →L[𝕜] F) {R : X → Y → Prop}
    (hf : ∀ x, R (a x) (a' (fun n => Square.map f.toLinearMap (x n)))) (t) :
    R (b t) (b' (map f t)) := by
  obtain ⟨x, hx⟩ := exists_via t
  rw [h hx, h' (hx.map f)]
  exact hf x

end Reads
end OAI.Analysis.Langlands.PSquare
