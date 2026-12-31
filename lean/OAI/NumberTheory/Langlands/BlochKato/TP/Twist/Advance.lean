module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Turn
public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.SplitSpec.Narrow
public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Rescale
public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Pool.Seeded

/-!
# Adding a dial task to a solved family
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Twist

open Script ArithmeticGeometry.Langlands.Script

variable [Serre.Available.{0}] {A : Anch} (P : Pool A)
  {μ J : Type}

open Extra
variable [Finite μ]

omit [Serre.Available] in
lemma Rect.has_length {C : StageCat} {g : Grid C.cat (Context A μ)}
    (r : Rect g 1) (x : ℝ) (hx : 0 ≤ x) : ∃ X : C.cat, len C.cat X = x := by
  let := Fintype.ofFinite μ
  use g.obj ((x • Pin.H, ⊤), fun _ => (1, 0))
  simp [r.length, vol, wWidth, A.width_top, hx, bandVol_prod]

namespace Pool

open CategoryTheory.Langlands

/-- Given answers on a low strip, return to unit normalization. -/
lemma rescale {C : StageCat} {g : Grid C.cat (Context A (Option μ))}
    (ok : P.ok C g) {F : Frame g 1} {d : ℝ} (hd : 0 < d)
    {a : J → Aim μ} {q w} (h : Answers (Low.drop F hd.le) a q w) :
    P.Solved a q := by
  obtain ⟨X, hx⟩ := F.rect.has_length d⁻¹ (inv_nonneg.mpr hd.le)
  let r : Rescale C.cat C.cat d :=
    ⟨tRight X, tRight_exact X, hd, fun Y =>
      (len_tObj Y X).trans (by rw [hx, mul_comm])⟩
  exact ⟨C, _, P.drop ok d X, _, _, r.answers h⟩

variable (a : J → Aim μ) (s : SplitSpec μ)

lemma add_dial (k)
    (h : ∀ D, P.Seeded (fun j => (a j).map above) (mark (above (s.seed D)))) :
    P.Solved (addOne a (s.aim k)) 0 := by
  obtain ⟨E, thin, t⟩ := s.narrow
  apply P.limit _ t
  intro n
  let D := E n
  have hd : 0 < (D.d : ℝ) := Rat.cast_pos.mpr D.pos
  obtain ⟨C, g, ok, F, w, Y, ans, seed, comm⟩ := h D
  obtain ⟨v, dial, turns⟩ := F.dial (thin n) seed k
  have old j := Low.Model.old (ans.1 j) D.d
  have hw : Answers (Low.drop F hd.le) a (s.budget D) (fun j => (old j).apply) :=
    ⟨fun j => ((old j).answer hd.le).mono hd.le (s.budget_nonneg D),
      fun j i ne b c => (old j).commute (old i) (ans.2 j i ne b c)⟩
  exact P.rescale ok hd (hw.addOne (dial.answer hd.le)
    (fun j b c => dial.commute (old j) (turns _ ((ans.1 j).level c) (comm j c) b)))

end Pool
end OAI.NumberTheory.Langlands.BlochKato.TP.Twist
