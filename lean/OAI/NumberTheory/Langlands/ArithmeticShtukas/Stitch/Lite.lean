module

public import OAI.NumberTheory.Langlands.Price.Integral
public import OAI.NumberTheory.Langlands.Price.CompareDefs
public import OAI.NumberTheory.Langlands.Price.MassDef
import OAI.NumberTheory.Langlands.Price.IntegralBasic
import OAI.NumberTheory.Langlands.Price.Mass
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.Cuts.HeartGeneration
import OAI.NumberTheory.Langlands.Price.Compare

/-!
# Extending pure gives-bounds and pure sends-bounds
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch


open CategoryTheory

variable {C D : TriCat.{0}} {P : Price C} {Q : Price D}
  {F : C ⥤ D}

private lemma induction (i : P.IsIntegral)
    {R : C → Prop}
    (base : ∀ v, P.Icc 0 0 v → R v)
    (susp : ∀ ⦃X Y⦄, C.susp X Y → (R X ↔ R Y))
    (ext : ∀ q A X B, P.IsCut q A X B → R A → R B → R X)
    (X : C) : R X := by
  refine P.heart_induction (-1) ?_ susp ext X
  rintro ⟨v, hv⟩
  have u : P.High (↑(-1 : ℤ)) v := by simpa using hv.1
  exact base v
    ⟨by simpa using i.high_iff_ge.mp u, by simpa using hv.2⟩

lemma bounded_of_pure (i : P.IsIntegral) (f : TriCat.Exact F)
    {m : ℝ} (h : ∀ v, P.Icc 0 0 v → Q.mass (F.obj v) ≤ m * P.mass v) :
    ∀ v, Q.mass (F.obj v) ≤ m * P.mass v := by
  refine induction i h ?_ ?_
  · intros X Y s
    rw [P.mass_susp s, Q.mass_susp (s.map f)]
  · intro q A X B t a b
    apply (Q.mass_triangle (t.ext.map f)).trans
    rw [P.mass_split t, mul_add]
    exact add_le_add a b

lemma sends_of_pure (i : P.IsIntegral) (f : TriCat.Exact F)
    {d : ℝ} (h : ∀ v, P.Icc 0 0 v → Q.Icc (-d) d (F.obj v)) :
    P.Sends Q F d := by
  let R (v : C) (p : ℝ) :=
    (P.High p v → Q.High (p - d) (F.obj v)) ∧
    (P.Low p v → Q.Low (p + d) (F.obj v))
  suffices ∀ v p, R v p from
    Price.Strict.sends ⟨fun _ _ => (this _ _).1, fun _ _ => (this _ _).2⟩
  refine induction i ?_ ?_ ?_
  · intro v hv p
    obtain ⟨l, u⟩ := h v hv
    rcases lt_or_ge p 0 with pl|pl
    · exact ⟨fun _ => l (by linarith),
        fun m => Q.low_zero _ (f.isZero (P.isZero (hv.1 pl) m))⟩
    · exact ⟨fun m => Q.high_zero _ (f.isZero (P.isZero (P.high_mono m pl) hv.2)),
        fun _ => Q.low_mono u (by linarith)⟩
  · intro X Y s
    have sh p : R Y (p+1) ↔ R X p := by
      unfold R
      rw [P.high_susp s, P.low_susp s,
        show p+1-d = p-d+1 by ring,
        show p+1+d = p+d+1 by ring,
        Q.high_susp (s.map f), Q.low_susp (s.map f)]
    constructor
    · intro x p
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p-1, by ring⟩
      exact (sh q).mpr (x q)
    · exact fun y p => (sh p).mp (y _)
  · intro q A X B t a b p
    constructor
    · intro m
      obtain ⟨l,k⟩ := t.high_of_high m
      exact Q.high_ext (t.ext.map f) ((a p).1 l) ((b p).1 k)
    · intro m
      obtain ⟨l,k⟩ := t.low_of_low m
      exact Q.low_ext (t.ext.map f) ((a p).2 l) ((b p).2 k)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch
