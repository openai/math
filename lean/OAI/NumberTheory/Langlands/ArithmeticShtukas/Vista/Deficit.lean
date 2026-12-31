module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vista.Taut

/-!
# Year deficits from narrowing fixation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Vista
open Filter LatticeModifications
open scoped Ac

open scoped Topology
open High

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}]
variable {I : Type} {U : UFrame I}
  {A B : I → Cloud} [∀ i, QLinear (A i).C] [∀ i, QLinear (B i).C]
  {W w : I → Width}
  {m : Sky A U W} {m' : Sky B U W} {n : Sky A U w}

theorem High.Compress.deficit {h : High m n} {X S T}
    (g : h.Compress X (m.plan.sub _ S) (n.plan.sub _ T)) :
    Tendsto (fun i => m.factor i *
      gap (((A i).broaden (h.wide i)).sub (T i))
        (((A i).reduce (h.wide i) (X i)).push (S i))) U.f (𝓝 0) := by
  have eq := g.push
  rw [h.travels.sub, reduction, ← ULPlan.sub_push] at eq
  have hge := eq.ge
  rw [Bulk.sub_le_iff] at hge
  exact hge

omit [Serre.Available.{0}] in
section

def rewidth (m : Sky A U W) (w) : Sky A U w where
  factor i := m.factor i * ((w i).1 / (W i).1)
  nonneg i := mul_nonneg (m.nonneg i) (div_nonneg (w i).2.le (W i).2.le)

lemma high (m : Sky A U W) (h : w ≤ W) : High m (rewidth m w) where
  wide := h
  factor := .of_forall fun i => by
    dsimp only [rewidth]
    rw [← mul_div_assoc, mul_comm (m.factor _), mul_div_assoc,
      mul_div_cancel_left₀ _ (w i).2.ne']

lemma rewidth_rises (w) {s} (b : m.Rises m' s) :
    (rewidth m w).Rises (rewidth m' w) s := by
  obtain ⟨k,h⟩ := b
  refine ⟨k,h.mono fun i hi => ?_⟩
  dsimp only [rewidth]
  rw [mul_right_comm, ← mul_assoc k]
  exact mul_le_mul_of_nonneg_right hi (div_nonneg (w i).2.le (W i).2.le)

end

namespace Depot

variable {F : ∀ i, AF (A i).N (B i).N}
  (s : ∀ i, (A i).Spree (B i) (F i))
  (b : m.Rises m' (fun i => (s i).scale))

/-- Fixation at every narrower width. -/
def Protected (p : Depot A) : Prop :=
  ∀ ⦃w : I → Width⦄ ⦃n : Sky A U w⦄ (h : High m n), p.Fixed h s b

theorem protect [∀ i, (A i).Central] [∀ i, (B i).Central] (p : Depot A)
    (hs : ∀ᶠ i in U.f, (s i).Scalar)
    (ht : ∀ r, Taut (time m' r _) (p.ceiling s b)) :
    p.Protected s b :=
  fun _ _ h => p.fixed s b h hs (ht _)

abbrev wetTop (p : Depot A) (W : I → Width) (i : I) :=
  (s i).tintWash (W i) (p.wall i) (p.here (W := W) i).pad.range

theorem ceiling_eq (p : Depot A) :
    p.ceiling s b = m'.plan.sub _ (p.wetTop s W) := by
  rw [ceiling, top_eq]
  exact (flush s b p.wall).down_sub _

variable {s b}

theorem Protected.deficit {p : Depot A} (hp : p.Protected s b) (h : w ≤ W) :
    Tendsto (fun i => m'.factor i *
      gap (((B i).broaden (h i)).sub (p.wetTop s w i))
        (((B i).reduce (h i) _).push (p.wetTop s W i))) U.f (𝓝 0) := by
  have c := (hp (high m h)).compress (high m' h) (rewidth_rises w b)
  rw [ceiling_eq, ceiling_eq] at c
  exact c.deficit

end Depot
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Vista
