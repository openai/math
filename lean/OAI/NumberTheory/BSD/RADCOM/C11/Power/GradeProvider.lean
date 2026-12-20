module
public import OAI.NumberTheory.BSD.RADCOM.C11.Power.GradeService
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.FreeDefs
import OAI.NumberTheory.BSD.RADCOM.C11.Power.Box
import OAI.NumberTheory.BSD.RADCOM.C11.Power.Tight
import OAI.NumberTheory.BSD.RADCOM.C11.Power.PowerFacts
import OAI.NumberTheory.BSD.RADCOM.C11.World.Letter
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.FreeCyl
import OAI.NumberTheory.BSD.RADCOM.C11.Power.Distributor

/-!
# Word laws pass to grading

Use thin powers, reducing boxed and spectator transfer to rectangular
grading along arbitrary binary splits. Free frames of cells of thin powers
form exact products and satisfy boxed and cylinder laws, so these pass
to grading via the shifted stack lemmas.
-/

namespace OAI.NumberTheory.BSD.RADCOM
open Sheet

variable {C : Sheet}

namespace C11.Words
open Chart OAI.NumberTheory.HeckeWeil.AR

variable [C.Tensor] [C.Rectangle] [C.Length]
    [C.Ab] [C.Biexact] [C.PureRects] [C.Ranked] [C.ProductLength] [FreeTheory]
    {γ : Type} [Finite γ] {U : Type} {W V : C.Ob}
    {w : Words W U} {f : C.Fil γ} {σ : U → γ → ℝ} {w' : Words V U}
    (h : w.ThinGrades f σ w') (hw : w.Law)
include h hw

structure PairLaw (l r t : Deg C.Cut ℝ) (spec : Prop) : Prop where
  reg : ∀ {X Y}, l.Reg X → r.Reg Y → t.Reg (X * Y)
  deg : ∀ {X Y}, l.Reg X → r.Reg Y →
    t.deg (X * Y) = l.deg X * len Y + len X * r.deg Y
  strips : ∀ {X X' Y Y'},
    l.Reg X' → l.Reg X → X' ≤ X → r.Reg Y' → r.Reg Y → Y' ≤ Y →
      t.deg (X' * Y') + t.deg (X' * Y ⊔ X * Y') =
        t.deg (X' * Y) + t.deg (X * Y')
  cyl : spec → ∀ {a a' b b'},
    l.Reg a → l.Reg a' → a ≤ a' → r.Reg b → r.Reg b' → b ≤ b' → ∀ u,
      (t.interval (a*b' ⊔ a'*b) (a'*b')).H u =
        (l.interval a a').H u * (len b' - len b)

theorem ThinGrades.pair {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] [Nonempty I] [Nonempty J] [Nonempty K]
    (e : J ⊕ K ≃ I) (p : I → U) (A : (V.word J).Col) (B : (V.word K).Col) :
    let l := p ∘ e ∘ Sum.inl
    let r := p ∘ e ∘ Sum.inr
    PairLaw ((w'.chart l).D A) ((w'.chart r).D B)
      ((w'.chart p).D ((V.wordBox e).box A B))
      ((w.chart l).Weak ∧ (w.chart p).Weak ∧ (∀ i, wordShift σ r i = 0) ∧
        (w.chart l).Cyl (w.chart r) (w.chart p) (W.wordBox e)) := by
  intro l r
  obtain ⟨g, a, ha⟩ := (h.thin l).scope.repr (B := A) trivial
  obtain ⟨k, b, hb⟩ := (h.thin r).scope.repr (B := B) trivial
  have u := hw.law l
  have v := hw.law r
  have t := hw.law p
  have box := hw.boxed e p
  have m := FreeTheory.boxed u v t box (FreeTheory.freeOK u v t box)
  have x := ((h.thin l).frame ha).shiftStack u
  have y := ((h.thin r).frame hb).shiftStack v
  have fg := h.frame_split e p ha hb (W.wordSplit_iso e) (V.wordSplit_iso e)
  have z := fg.shiftStack t
  let := Fintype.ofFinite γ
  refine ⟨fun hx hy => x.reg_mul y (p := m) z hx hy,
    fun hx hy => x.deg_mul y (p := m) z hx hy, ?_, ?_⟩
  · exact x.strips y (p := m) z
  · rintro ⟨w₁, w₂, zero, cyl⟩
    exact x.cyl y (p := m) z (w₁.free u) (w₂.free t) zero (cyl.free u v t box)

theorem ThinGrades.law : w'.Law where
  law p := (h.link p).law (hw.law p)
  columns p := (h.link p).columns (hw.law p) (hw.columns p)
  reg := h.toGrades.reg hw
  rename' := h.rename hw
  boxed' e p i := by
    have hl := (h.link p).law (hw.law p)
    have hc := (h.link p).columns (hw.law p) (hw.columns p)
    exact {
      reg_mul := (h.pair hw e p _ _).reg
      deg_mul := (h.pair hw e p _ _).deg
      strips := (h.pair hw e p _ _).strips
      plusMul _ _ _ := hc.plusMul hl _ i _ _ _
      mulPlus _ _ _ := hc.mulPlus hl _ i _ _ _
    }


theorem ThinGrades.gradeFacts : w.GradeFacts f σ w' where
  law := h.law hw
  scalars K _ _ _ := h.toGrades.scalars hw K
  letter := h.toGrades.letter
  spectator wk sp z := by
    constructor
    · intro I _ _ _ A x hx
      obtain ⟨g, a, ha⟩ := (h.link 0).scope.repr (B := A) trivial
      have t := (h.link 0).frame ha
      let := Fintype.ofFinite γ
      rw [Chart.deg, t.same.eq hx, Deg.gradeFil_deg]
      refine Finset.sum_eq_zero fun i _ => ?_
      have u := sp.zero ((t.reg.mp hx).2 i)
      have v := sp.zero (t.filters.lo i)
      unfold Chart.deg at u v
      simp [u, v, wordShift, z]
    · intro I _ _ _ J _ _ _ K _ _ _ e p i hz a b _ _ _ _
      have k := h.pair hw e p a b
      dsimp only at k
      rw [hz] at k
      exact k.cyl ⟨wk _, wk _, by intro; simp [wordShift, z], sp.cyl' e p _ hz⟩

end C11.Words

public theorem C11.powerGradeService [Chart.FreeTheory] : C11.PowerGradeService where
  powers hw := hw.powerFacts
  grades hw h := (h.thinGrades hw).gradeFacts hw

end OAI.NumberTheory.BSD.RADCOM
