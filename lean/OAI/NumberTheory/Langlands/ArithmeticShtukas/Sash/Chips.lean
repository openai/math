module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sash.Honor
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Grant
public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Snap.Photo.Clerk
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Growth

/-! Salary chips

A resized slice of `honor` at the canonical pad and `.direct`. For Badger merchant wages at
various layouts. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sash

open LatticeModifications Wall FieldSetup

variable {F : Type} [Field F] [NumberField F]
  {g : Config F} {p : Nat.Primes} {l : g.setup.Scope p}

open scoped Ac
open Supply Rush Lander Author Emission

variable {u : ℕ}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D} {H : Fleet R p}

open AG Space

variable [ChowBM l.ground.k] [Biv (Space l.ground.k)] [Good (pt l.ground.k)]
  [MarkActionLaws p l.ground.k g.n g.Emb]
  [ChainOrientation p l.ground.k g.n g.Emb]
  [TileOrientation p l.ground.k g.n g.Emb]
  [WTProgram (l.roster Unit)]
  [HaveLocale]

variable [Serre.Available.{0}]
variable {y : ℕ → g.setup.QuakeShape}
variable (r : Sash g l u) (o : x.Slot H) (c f : Face) (t : Terrain l y) (W : ℝ)
  (ly : (P.film.years fun _ : Index => W).Layouts)
  (w : l.Weight)

open Classical in
def chips :
    (((P.film.years fun _ => W).resize ly).venue frame .direct c (P.film.pad f t).data).C.Obj → ℂ :=
  if h : 1 ≤ W then
    ((r.photo (o.stop h t (P.film.pad f t)) (epsilon (fun j => c.slots = {j})) c).salary ly .direct).income
      () (g.clock.totalDim / 2) 0 (g.grant l w)
  else 0

theorem chips_worn :
    r.chips o c f t W (P.film.years fun _ => W).asWorn w =
      (r.honor (g.grant l w) .direct o).fee c f t W := rfl

open Classical in
lemma chips_eq_income {i : ℕ} (hs : c.slots = {i}) (h : 1 ≤ W) :
    r.chips o c f t W ly w =
      ((r.photo (o.stop h t (P.film.pad f t)) i c).salary ly .direct).income
        () (g.clock.totalDim / 2) 0 (g.grant l w) := by
  rw [chips, dite_eq_left h]
  have e : c.slots = {epsilon (fun j => c.slots = {j})} :=
    epsilon_spec (p := fun j => c.slots = {j}) ⟨_, hs⟩
  rw [Finset.singleton_inj.mp (e.symm.trans hs)]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Sash
