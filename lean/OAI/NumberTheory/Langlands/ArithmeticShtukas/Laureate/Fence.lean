module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Torchlight
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Slice

/-!
# Reading a frame
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
open LatticeModifications Probe DG.Brand Filter Press
open scoped Ac
set_option backward.isDefEq.lazyProjDelta false

section
variable {C : Type} [SmallCategory C] [Preadditive C] {X Y X' Y' : C}
open Classical in
def wick (a : Brand C) (X Y : C) : X ⟶ Y :=
  if h : a.Fits X Y then h.iso.hom else 0
lemma wick_iso {a : Brand C} (h : a.Fits X Y) : IsIso (wick a X Y) := by
  rw [wick,dite_eq_left h]; infer_instance

lemma wick_comm {a b : Brand C} {f : X ⟶ X'} {g : Y ⟶ Y'}
    (h : Across a b f g) :
    f ≫ wick b _ _ = wick a _ _ ≫ g := by
  rw [wick,wick,dite_eq_left h.2,dite_eq_left h.1]
  exact h.comm

end

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {W : Stock K S}
variable {σ : Type} {d : σ → ℕ}
variable {T : Type} {P : Plate K T}
  (p : Print W P (Level σ))
  (c : p.Clock (Press.Tick d))
  (v : P.graph.Rep (cat ℚ d (Db W.C)).Obj)

lemma frame (a : P.graph.Obj → Level σ → Brand (Db W.C).Obj)
    (fits : ∀ i, ∀ᶠ s in atTop,
      Fits (a i s) (W.wearing (p.row i s)) ((v.obj i).ob (corner d s)))
    (tick : ∀ i, ∀ᶠ s : Level σ × Level σ in atTop, ∀ k : Press.Tick d s.1 s.2,
      Across (a i s.1) (a i s.2) (printWire W (W.F.map (c.row i k))) ((lines (v.obj i)).map k))
    (edge : ∀ ⦃i j⦄ (e : P.edge i j), ∀ᶠ s in atTop,
      Across (a i s) (a j s) (printWire W (p.stroke e s)) (atV (v.map e) (corner d s))) :
    ∃ f : Frame ((soak W).probed d) p v, f.Ticks ((soak W).time d) c :=
  ⟨⟨fun i => ⟨fun s => wick (a i s) _ _, (fits i).mono (fun _ h => wick_iso h)⟩,
    fun e => (edge e).mono (fun _ h => wick_comm h)⟩,
   fun i => (tick i).mono (fun _ h k => wick_comm (h k))⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
