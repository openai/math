module

public import OAI.ArithmeticGeometry.Langlands.Pack.Sweep

/-!
# Tidying pad validity

For Sweep obstructions, we may assume pads are valid
on every fiber. These helpers replace the pad on a small set.
-/

public section
namespace OAI.ArithmeticGeometry.Langlands.Pack

open NumberTheory.Langlands
open Filter

variable {K : Type} [NormedField K] {I : Type} {U : UFrame I} {T : I → ℝ}
  {a b : I → Pad K} {r : ℝ}

lemma Tested.clean (h : Tested U T a) :
    ∃ b : I → Pad K, (∀ i, (b i).Valid) ∧ a =ᶠ[U.f] b := by
  classical
  obtain ⟨i,g⟩ := h.valid.exists
  refine ⟨fun j => if (a j).Valid then a j else a i, fun j => ?_, ?_⟩
  · by_cases q : (a j).Valid <;> simp [q,g]
  · filter_upwards [h.valid] with j q; simp [q]

omit [NormedField K] in
private lemma lift (e : a =ᶠ[U.f] b) (f : Pad K → ℝ) :
    U.cls (fun i => f (a i)) = U.cls (fun i => f (b i)) := by
  exact Quotient.sound (e.fun_comp f)

lemma Tested.of_eventuallyEq (h : Tested U T a) (e : a =ᶠ[U.f] b) :
    Tested U T b where
  big := h.big
  valid := by filter_upwards [h.valid,e] with i q g; rwa [← g]
  layer_count := by rw [← lift e (fun p => p.layers)]; exact h.layer_count
  margin := by rw [← lift e Pad.margin]; exact h.margin

lemma Shallow.of_eventuallyEq (h : Shallow U T a r) (e : a =ᶠ[U.f] b) :
    Shallow U T b r where
  toTested := h.toTested.of_eventuallyEq e
  dims := by filter_upwards [h.dims,e] with i q g; rwa [← g]
  depth := by rw [← lift e Pad.depth]; exact h.depth

lemma Deep.of_eventuallyEq (h : Deep U T a) (e : a =ᶠ[U.f] b) :
    Deep U T b where
  toTested := h.toTested.of_eventuallyEq e
  linear := by filter_upwards [h.linear,e] with i q g; rwa [← g]
  depth := by rw [← lift e (fun p => p.depth / p.size)]; exact h.depth
  scale := by rw [← lift e Pad.g]; exact h.scale
  quiet := by rw [← lift e Pad.g,← lift e Pad.depth]; exact h.quiet

lemma Sweep.of_eventuallyEq {single : Prop} {base : PhaseBase K} {s : Seq K} {N : ℕ}
    (h : Sweep single U T base s N a) (e : a =ᶠ[U.f] b) :
    Sweep single U T base s N b := by
  obtain ⟨h',_,_,P,w,r,d,h⟩ := h
  refine ⟨h',_,_,P,w,?_,d,?_⟩
  · rwa [Reach,← lift e (fun p => p.layers)]
  · filter_upwards [h,e] with i q g; rwa [← g]

lemma Far.of_eventuallyEq {s : Seq K} (h : Far U T a s r) (e : a =ᶠ[U.f] b) :
    Far U T b s r := by
  obtain ⟨_,_,_,g,t,f,c,h⟩ := h
  refine ⟨_,_,_,g,t,f,c,?_⟩
  filter_upwards [h,e] with i q p; rwa [← p]

end OAI.ArithmeticGeometry.Langlands.Pack
