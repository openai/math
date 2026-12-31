module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bar.Lift
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

namespace Bar

variable {P S B : Type}
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Turn S]
  [AddCommGroup B] [Lattice B] [IsOrderedAddMonoid B]
  {R E : Type} [Ring R] [AddCommGroup E] [Module R E]
variable (t : Bar P S B) (X : Twist P S → Submodule R E)
variable (F : Fabric R (Twist P S)) (η : E →ₗ[R] F.A)

local notation "D" => Twist P S

/-- Finite tests together with a map of sections, identifying them at high twists. -/
structure Cast : Prop extends Lift t X (fun d => (F.w d).space) where
  pos : F.Pos
  inj : Function.Injective η
  maps (d) : (t.sat X d).map η ≤ F.W d
  w_high (d) : t.High d → (X d).map η = F.W d
  van (d) : t.High d → (F.w d).cx.AtMost 0

variable {t X F η}

omit [IsOrderedAddMonoid P] [IsOrderedAddMonoid B] in
lemma OK.extend (ok : t.OK) (x : S) : ∃ p, x ≤ p ∧ p ∈ t.null := by
  obtain ⟨_,_,u,_,-,h,-⟩ := ok.arms (-x)
  exact ⟨_, by simpa using h.nonneg, h.packet⟩

namespace Cast

variable (c : t.Cast X F η)
include c

omit [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] [IsOrderedAddMonoid B] in
lemma meets {a b : D} (h : Meet (t.sat X) a b) : Meet F.w a b :=
  c.meet a b h

lemma w (s : t.Seed X) (d) : (t.sat X d).map η = F.W d := by
  refine le_antisymm (c.maps _) ?_
  obtain ⟨_,⟨e,he⟩,hl,-⟩ := s.finite_sat d
  obtain ⟨le,h⟩ := hl e he
  intro x hx
  have m f (lf : d ≤ f) (hf : t.High f) : x ∈ (X f).map η := by
    rw [c.w_high f hf]
    exact F.W_mono lf hx
  obtain ⟨y,-,yx⟩ := m e le h
  refine ⟨y, mem_sat.mpr ?_, yx⟩
  intro f hf lf
  obtain ⟨y',hy',yx'⟩ := m f lf hf
  exact (c.inj (yx'.trans yx.symm)) ▸ hy'

omit [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] [IsOrderedAddMonoid B] in
lemma start {g : t.Wind} (h : t.Fueled X g) :
    Start g X (fun d => (F.w d).space) := ⟨h, c.toLift⟩

end Cast
end Bar
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
