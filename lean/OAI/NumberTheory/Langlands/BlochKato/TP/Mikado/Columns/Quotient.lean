module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Mikado.Columns.Amplification

/-!
# Quotient amplification

For c columns T→W→X and quotients π:T→S and f:X→Y, if
columns over ker π vanish in Y then c induces columns d on S,
and if c complete then d at least spanning. (So to show d complete
it suffices to give matching rank.)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Mikado

open Function

variable {R k T S W X Y : Type} [Ring R] [Field k]
  [AddCommGroup T] [Module k T] [AddCommGroup S] [Module k S]
  [AddCommGroup W] [Module R W] [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]

namespace Columns
variable (c : Columns R k T W X)

def Spans : Prop :=
  ∀ (I : Type) [Fintype I] (b : Module.Basis I k T), Surjective (c.sum b)

lemma mem_sum {I : Type} [Fintype I] (b : Module.Basis I k T) (t : T) (x : W) :
    c.e t x ∈ (c.sum b).range := by
  refine ⟨fun i => c.act (b.repr t i) x, ?_⟩
  show (∑ i, c.e (b i) (c.act (b.repr t i) x)) = c.e t x
  simp only [← c.balance, ← LinearMap.sum_apply, ← map_sum, b.sum_repr]

/-- Columns commute. -/
def Square (d : Columns R k S W Y) (π : T →ₗ[k] S) (f : X →ₗ[R] Y) :=
  d.act = c.act ∧ ∀ t x, d.e (π t) x = f (c.e t x)

variable {c} {π : T →ₗ[k] S} {f : X →ₗ[R] Y}

theorem descent (hπ : Surjective π) (h : ∀ t, π t = 0 → ∀ x, f (c.e t x) = 0) :
    ∃ d, c.Square d π f := by
  obtain ⟨g, hg⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hπ)
  refine ⟨⟨c.act, (c.map f).e.comp g.toAddMonoidHom, ?_⟩, rfl, ?_⟩
  · intro a s x
    show f (c.e (g (a • s)) x) = f (c.e (g s) (c.act a x))
    rw [g.map_smul, c.balance]
  · intro t x
    have h0 : π (g (π t) - t) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact DFunLike.congr_fun hg _
    have e := h _ h0 x
    rw [map_sub, LinearMap.sub_apply, map_sub, sub_eq_zero] at e
    exact e

variable {d d' : Columns R k S W Y}

lemma Square.unique (h : c.Square d π f) (hπ : Surjective π) (h' : c.Square d' π f) :
    d = d' := by
  have a := h.1.trans h'.1.symm
  have e : d.e = d'.e := by
    ext s x
    obtain ⟨t, rfl⟩ := hπ s
    rw [h.2, h'.2]
  cases d; cases d'; congr

lemma Square.spans (h : c.Square d π f) (hf : Surjective f) (hc : c.Full) :
    d.Spans := by
  have := hc.1
  let b := Module.finBasis k T
  intro I _ u y
  obtain ⟨z, rfl⟩ := hf y
  obtain ⟨x, rfl⟩ := (hc.2 _ b).2 z
  change f (∑ i, c.e (b i) (x i)) ∈ (d.sum u).range
  rw [map_sum]
  exact Submodule.sum_mem _ fun i _ => by rw [← h.2]; exact d.mem_sum ..

variable (c)

lemma sum_map (f : X →ₗ[R] Y) {I : Type} [Fintype I] (t : I → T) (x : I → W) :
    (c.map f).sum t x = f (c.sum t x) :=
  (map_sum f _ _).symm

lemma full_map (hc : c.Full) (f : X →ₗ[R] Y) (hf : Bijective f) :
    (c.map f).Full := by
  refine ⟨hc.1, fun I _ b => ?_⟩
  have h : ⇑((c.map f).sum b) = f ∘ c.sum b := funext (c.sum_map f b)
  rw [h]
  exact hf.comp (hc.2 _ b)

end Columns
end OAI.NumberTheory.Langlands.BlochKato.TP.Mikado
