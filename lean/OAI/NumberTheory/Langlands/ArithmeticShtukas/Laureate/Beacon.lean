module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Torchlight
public import OAI.NumberTheory.Langlands.Stock.Tandem

/-!
# Coefficient spectator
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
open Press DG.Brand
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} (W : Stock K S)
  (e : Stock.Tandem S) {V X Y Z : K}
set_option backward.isDefEq.lazyProjDelta false

abbrev ray (X : K) : Recipe W W where
  obj Y := X ⊗ₒ Y
  map := W.join e (aid _)

lemma ray_lawful (X) : (ray W e X).Lawful where
  aid Y := W.join_id e X Y
  seq' f g := by
    simpa only [Mor.aid_seq] using! W.join_seq e (aid (W.F X)) (aid _) f g
  add f g := W.join_add _ _ _ _

lemma ray_measures (X) : (ray W e X).Measures (W.rank X) :=
  fun Y => W.port.rank_tensor X Y

abbrev beacon (X) := (ray W e X).stir

variable [Db.Law] [W.Sound]

abbrev beam (X) := (ray W e X).dye (ray_lawful W e X)
abbrev band (X Y) := sig ((beam W e X).cmp Y)

lemma band_fits (X Y) :
    Fits (band W e X Y) (W.wearing (X ⊗ₒ Y)) ((beacon W e X).ob (W.wearing Y)) :=
  Brand.fits _

lemma band_across (X) (g : W.arr Y Z) :
    Across (band W e X Y) (band W e X Z)
      (printWire W (W.join e (aid (W.F X)) g))
      ((beacon W e X).h.map (printWire W g)) :=
  (Brand.across _ _).mpr ((beam W e X).comm g)

/-- Enhanced spectating of left noise. -/
def Gleam (f : W.arr X Y) (α : beacon W e X ⟶ beacon W e Y) :=
  ∀ Z, Across (band W e X Z) (band W e Y Z)
    (printWire W (W.join e f (aid (W.F Z)))) (atV α (W.wearing Z))


theorem gleam (f : W.arr X Y) : ∃ α, Gleam W e f α := by
  choose u h using fun Z =>
    (band_fits W e X Z).reach (band_fits W e Y Z) (printWire W (W.join e f (aid (W.F Z))))
  have key {V Z} (g : W.arr V Z) :
      (beacon W e X).h.map (printWire W g) ≫ u Z = u V ≫ (beacon W e Y).h.map (printWire W g) := by
    have a := (band_across W e X g).comp (h Z)
    have b := (h V).comp (band_across W e Y g)
    rw [← print_seq, ← W.join_seq, Mor.seq_aid, Mor.aid_seq] at a b
    exact a.unique b
  obtain ⟨α,E⟩ := W.control_wires.lift_app
    (Recipe.Fit.cross_noNeg (beam W e X) (beam W e Y))
    (fun Z => u (W.off Z)) (fun g => key (W.realize.map g))
  refine ⟨α,fun Z => ?_⟩
  rw [show atV α (W.wearing Z) = u Z from E (W.on Z)]
  exact h Z


end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
