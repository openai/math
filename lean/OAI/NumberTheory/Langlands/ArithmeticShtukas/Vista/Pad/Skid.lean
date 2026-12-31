module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vista.Pad

/-!
# Square descent on pads
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Vista
open LatticeModifications
open scoped Ac

namespace Pad
section
variable {C : Ac.{0}} [Abel C]
  {X Y X' Y' : C} {p : Pad X Y} {q : Sq X Y} {p' : Pad X' Y'} {q' : Sq X' Y'}

theorem Fits.has (h : p.Fits q) {x y} :
    q.has x y ↔ p.pad x = x ∧ p.read x = y := by
  constructor
  · intro he
    have r := h.reads x
    rw [h.fix he] at r
    exact ⟨h.fix he, q.uniq r he⟩
  · rintro ⟨hx,rfl⟩
    simpa only [hx] using h.reads x

theorem Fits.square (h : p.Fits q) (h' : p'.Fits q') {f : Mor X X'} {g : Mor Y Y'} :
    q.Square q' f g ↔
      p.pad ≫ₐ f ≫ₐ p'.pad = p.pad ≫ₐ f ∧
      p.pad ≫ₐ f ≫ₐ p'.read = p.pad ≫ₐ p.read ≫ₐ g := by
  constructor
  · intro e
    constructor <;> apply Mor.ext <;> intro x <;> simp only [Mor.seq_apply]
    · exact (h'.has.mp (e (h.reads x))).1
    · exact (h'.has.mp (e (h.reads x))).2
  · rintro ⟨a,b⟩ x y he
    obtain ⟨hx,rfl⟩ := h.has.mp he
    rw [h'.has, ← hx]
    constructor
    · simpa only [Mor.seq_apply] using congrArg (· x) a
    · simpa only [Mor.seq_apply] using congrArg (· x) b

end

variable {b : Bench} {D D' : Heart} (F : b.Eye D) (G : b.Eye D')
variable {X Y X' Y' : b.N}
variable (p : Pad X Y) (p' : Pad X' Y')

private theorem eye {q : Sq (F.eval X) (F.eval Y)} (h : (p.map F.eval).Fits q)
    {q' : Sq (F.eval X') (F.eval Y')} (h' : (p'.map F.eval).Fits q')
    (f : b.Arr X X') (g : b.Arr Y Y') :
    q.Square q' (F.map f) (F.map g) ↔
      F.map (b.F.map p.pad ≫ₐ f ≫ₐ b.F.map p'.pad) = F.map (b.F.map p.pad ≫ₐ f) ∧
      F.map (b.F.map p.pad ≫ₐ f ≫ₐ b.F.map p'.read) =
        F.map (b.F.map p.pad ≫ₐ b.F.map p.read ≫ₐ g) := by
  simp only [h.square h', Bench.Eye.map, AF.map_seq]
  rfl

theorem square_desc
    (e : ∀ ⦃X Y⦄ (f g : b.Arr X Y), F.map f = F.map g → G.map f = G.map g)
    {q : Sq (F.eval X) (F.eval Y)} (h : (p.map F.eval).Fits q)
    {q' : Sq (F.eval X') (F.eval Y')} (h' : (p'.map F.eval).Fits q')
    {r : Sq (G.eval X) (G.eval Y)} (k : (p.map G.eval).Fits r)
    {r' : Sq (G.eval X') (G.eval Y')} (k' : (p'.map G.eval).Fits r')
    {f : b.Arr X X'} {g : b.Arr Y Y'} (s : q.Square q' (F.map f) (F.map g)) :
    r.Square r' (G.map f) (G.map g) := by
  rw [eye F p p' h h'] at s
  rw [eye G p p' k k']
  exact ⟨e _ _ s.1,e _ _ s.2⟩

end Pad
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Vista
