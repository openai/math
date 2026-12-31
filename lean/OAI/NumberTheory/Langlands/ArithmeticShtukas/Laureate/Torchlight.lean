module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Decal
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Mark
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneLight

/-!
# Live wire ticks
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
open LatticeModifications Probe Filter DG.Brand
open scoped Ac
set_option backward.isDefEq.lazyProjDelta false

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {W : Stock K S}
variable {σ : Type} {d : σ → ℕ}

variable (W)

/-- Ink across page plus passive clock. -/
structure Candle (q : Line ℚ d → K) (k : ∀ {t s}, (t ⟶ s) → Mor (q t) (q s))
    (L : Line ℚ d → Prop) (X : K) (D : (cat ℚ d (Db W.C)).Obj)
    (p : Line ℚ d → Brand (Db W.C).Obj) : Prop where
  high : ∀ᶠ t in probeHigh d, L t
  fits {t} : L t → Fits (p t) (W.wearing (X ⊗ₒ q t)) (D.ob (corner d t.level))
  tick {t s} (f : t ⟶ s) : L t → L s →
    Across (p t) (p s) (printWire W (W.F.map (X ◁ₐ k f))) ((lines D).map f)

lemma print_seq {X Y Z} (f : W.arr X Y) (g : W.arr Y Z) :
    printWire W (f ≫ₐ g) = printWire W f ≫ printWire W g :=
  (Press.soak W).paint.dye_seq f g

variable [Db.Law]

abbrev metal := (⟨Db W.C,Db.price W.C⟩ : Metal)

abbrev photo (d : σ → ℕ) := (metal W).portrait d

lemma clear [Fintype σ] [PrismLaw] (c : (Db.price W.C).Complete) :
    (photo W d).Clean :=
  PrismLaw.clean d ⟨Db.integral W.C,c⟩

variable {W}
variable {q : Line ℚ d → K} {k : ∀ {t s}, (t ⟶ s) → Mor (q t) (q s)}
  {L : Line ℚ d → Prop} {X Y : K} {D E : (cat ℚ d (Db W.C)).Obj}
  {p a : Line ℚ d → Brand (Db W.C).Obj}

namespace Candle

variable (h : Candle W q k L X D p)
include h

lemma decal :
    Decal (photo W d) L (fun t => W.wearing (X ⊗ₒ q t))
      (fun f => printWire W (W.F.map (X ◁ₐ k f))) p D :=
  ⟨h.high, fun _ ht =>
    let e := (h.fits ht).iso
    let m := Db.lands W.C _
    ⟨Cuts.high_iso _ m.1 e,Cuts.low_iso _ m.2 e⟩, fun l => h.fits l, fun _ => h.tick _⟩

lemma lit : (photo W d).Lit D := h.decal.lit


lemma lift (g : Candle W q k L Y E a) (c : (photo W d).Clean)
    (f : W.arr X Y) :
    ∃ F : D ⟶ E, ∀ t, L t →
      Across (p t) (a t) (printWire W (W.A.wr f (q t))) (atV F (corner d t.level)) := by
  refine h.decal.lift g.decal c (fun t => printWire W (W.A.wr f (q t))) ?_
  intro t s i _ _
  rw [← print_seq, ← print_seq]
  exact congrArg _ (W.A.wr_natural f (k i)).symm

lemma link (g : Candle W q k L X E a) (c : (photo W d).Clean) :
    ∃ w, Fits w D E ∧ ∀ t, L t → p t * vertex (corner d t.level) w = a t := by
  obtain ⟨w,i,e⟩ := h.decal.link g.decal c
  exact ⟨w,i,e⟩

end Candle

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
