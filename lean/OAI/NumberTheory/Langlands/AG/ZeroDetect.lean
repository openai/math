module

public import OAI.NumberTheory.Langlands.AG.Op.ProjLaw

/-! # Towers with no new zero-cycles -/

@[expose] public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG

variable {C : Type 1} [Category.{1} C] [BM C] {X Y Z : C} {f : Y ⟶ X}

structure ZeroDetect (f : Y ⟶ X) : Prop where
  proper : BProper f
  detect {T U : C} [Good T] {u : T ⟶ X} {v : U ⟶ Y} {p : U ⟶ T}
    (s : IsPullback v p f u) {x : CH U} : x ∈ grade U 0 → push p x = 0 → x = 0

variable [Biv C]

lemma ZeroDetect.base (h : ZeroDetect f) {T U : C} {u : T ⟶ X} {v : U ⟶ Y} {p : U ⟶ T}
    (s : IsPullback v p f u) : ZeroDetect p where
  proper := h.proper.base s
  detect s' := h.detect (s'.paste_horiz s)

omit [Biv C] in
lemma BEquiv.zeroDetect (h : BEquiv f) : ZeroDetect f where
  proper := h.proper
  detect s _ _ e := (h.bijective s).injective (e.trans (map_zero _).symm)

variable [Limits.HasPullbacks C]

lemma ZeroDetect.comp {g : Z ⟶ Y} (hg : ZeroDetect g) (hf : ZeroDetect f) :
    ZeroDetect (g ≫ f) where
  proper := hg.proper.comp hf.proper
  detect := by
    intro T V _ u w r s x h e
    obtain ⟨U,v,p,t⟩ := obtain_pb f u
    obtain ⟨q,k,rfl⟩ := split_pb s t
    have := hf.proper.rep t
    have := hg.proper.rep k
    rw [push_comp (hg.proper.base k) (hf.proper.base t)] at e
    exact hg.detect k h (hf.detect t (push_grade (hg.proper.base k) h) e)

lemma Op.ProjLaw.zeroDetect {α : Op f} {ξ : A Y} {r} (h : α.ProjLaw ξ r)
    (d : ξ.HasDegree 1) (n : ∀ (T : C) [Good T] (i : ℤ), i < 0 → grade T i = ⊥) :
    ZeroDetect f where
  proper := h.proper
  detect := by
    intro T U _ u v p s x hx he
    have := h.proper.rep s
    apply (h.basis s).detect
    intro i _
    rw [map_zero]
    change push p ((ξ ^ i).act (.id_vert v) x) = _
    cases i with
    | zero =>
      rw [pow_zero]
      change push p ((Op.unit _).act _ x) = _
      rw [Op.unit_act]; exact he
    | succ i =>
      have a := d.pow (i+1) (.id_vert v) hx
      rw [n _ _ (by omega)] at a
      simp only [Submodule.mem_bot] at a
      rw [a, map_zero]

end OAI.NumberTheory.Langlands.AG
