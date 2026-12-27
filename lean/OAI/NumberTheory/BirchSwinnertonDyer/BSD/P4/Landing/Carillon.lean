module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sound.Ocean
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TestF
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Columns.ColumnTransport

/-!
# Integral finite evaluation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing

open _root_.CategoryTheory CategoryTheory Limits Category
open P2 Sound Depth Log

variable {R : Realization} {p : Nat.Primes}

set_option maxHeartbeats 30000

open Proj.Hom

variable (p) {X Y Z : Raw R.A}

abbrev bell (X : Raw R.A) := (R.floorF p).obj X

/-- To bounded operators. -/
abbrev peal (f : bell p X ⟶ bell p Y) : X.finite p ⟶ Y.finite p :=
  (Raw.baseChange (R.fi p).subtype).map f

lemma peal_comp (f : bell p X ⟶ bell p Y) (g : bell p Y ⟶ bell p Z) :
    peal p (f ≫ g) = peal p f ≫ peal p g :=
  (Raw.baseChange _).map_comp ..

lemma peal_add (f g : bell p X ⟶ bell p Y) : peal p (f+g) = peal p f + peal p g :=
  (Raw.baseChange _).map_add

lemma peal_nsmul (f : bell p X ⟶ bell p Y) (n : ℕ) : peal p (n • f) = n • peal p f :=
  (Raw.baseChange _).map_nsmul

lemma peal_inj {f g : bell p X ⟶ bell p Y} (h : peal p f = peal p g) : f = g :=
  have := Raw.faithful_baseChange (R.fi p).subtype Subtype.val_injective
  (Raw.baseChange _).map_injective h

lemma peal_floor (f : X ⟶ Y) : peal p ((R.floorF p).map f) = f.finite p := rfl

lemma peal_clear (f : X.finite p ⟶ Y.finite p) :
    ∃ m : ℕ, 0 < m ∧ ∃ a : bell p X ⟶ bell p Y, peal p a = m • f := by
  obtain ⟨k,h⟩ := R.clear_finite p (fun i : Y.shape × X.shape => f.matrix i.1 i.2)
  refine ⟨_, pow_pos p.prop.pos k,
    Columns.lift_hom (R.fi p).subtype _ (fun i j => ⟨⟨_, h (i,j)⟩, ?_⟩)⟩
  exact (entry_nsmul ..).symm

section
variable (n : ℕ)

lemma trial_proj (X : Raw R.A) :
    ((R.trialF p n).obj X).proj = (bell p X).proj.map (R.redF p n) := by
  funext i j; exact (R.redF_afi p (X.proj i j) n).symm

def trialFiMap (f : bell p X ⟶ bell p Y) :
    (R.trialF p n).obj X ⟶ (R.trialF p n).obj Y := by
  refine Raw.hom (f.matrix.map (R.redF p n)) ?_ ?_
  · rw [trial_proj, ← Matrix.map_mul, right_matrix]
  · rw [trial_proj, ← Matrix.map_mul, left_matrix]

lemma trialFiMap_matrix (f : bell p X ⟶ bell p Y) :
    (trialFiMap p n f).matrix = f.matrix.map (R.redF p n) := rfl

lemma trialFiMap_comp (f : bell p X ⟶ bell p Y) (g : bell p Y ⟶ bell p Z) :
    trialFiMap p n (f ≫ g) = trialFiMap p n f ≫ trialFiMap p n g := by
  apply ext_matrix
  exact Matrix.map_mul ..

lemma trialFiMap_add (f g : bell p X ⟶ bell p Y) :
    trialFiMap p n (f+g) = trialFiMap p n f + trialFiMap p n g := by
  apply ext_matrix
  funext i j
  exact (R.redF p n).map_add (f.matrix i j) (g.matrix i j)

lemma trialFiMap_floor (f : X ⟶ Y) :
    trialFiMap p n ((R.floorF p).map f) = (R.trialF p n).map f := by
  apply ext_matrix
  funext i j
  exact R.redF_afi p (f.matrix i j) n

end

section
variable (n : ℕᵒᵖ)

/-- Evaluation at precision n. -/
def rawFiMap (f : bell p X ⟶ bell p Y) :
    ((powerEval R p).obj n).obj X ⟶ ((powerEval R p).obj n).obj Y :=
  (Raw.evaluate _).map (trialFiMap p n.unop f)

lemma rawFiMap_comp (f : bell p X ⟶ bell p Y) (g : bell p Y ⟶ bell p Z) :
    rawFiMap p n (f ≫ g) = rawFiMap p n f ≫ rawFiMap p n g := by
  erw [rawFiMap, trialFiMap_comp, Functor.map_comp]
  rfl

lemma rawFiMap_add (f g : bell p X ⟶ bell p Y) :
    rawFiMap p n (f+g) = rawFiMap p n f + rawFiMap p n g := by
  exact (congrArg (Raw.evaluate _).map (trialFiMap_add p n.unop f g)).trans
    ((Raw.evaluate _).map_add)

lemma rawFiMap_floor (f : X ⟶ Y) :
    rawFiMap p n ((R.floorF p).map f) = ((powerEval R p).obj n).map f := by
  erw [rawFiMap, trialFiMap_floor]
  rfl

lemma rawFiMap_entry (f : bell p X ⟶ bell p Y) (i j) :
    (R.evalFrame ((powerTower p).obj n) X).incl i ≫ rawFiMap p n f ≫
      (R.evalFrame ((powerTower p).obj n) Y).proj j = R.redF p n.unop (f.matrix j i) :=
  (Raw.evaluateFrame _).incl_map_proj (Raw.evaluateFrame _) (trialFiMap p n.unop f) i j

lemma rawFiMap_map {n n' : ℕᵒᵖ} (h : n ⟶ n') (f : bell p X ⟶ bell p Y) :
    ((powerEval R p).map h).app X ≫ rawFiMap p n' f =
      rawFiMap p n f ≫ ((powerEval R p).map h).app Y := by
  change (R.eval.map _).app X ≫ _ = _ ≫ (R.eval.map _).app Y
  refine (R.evalFrame ((powerTower p).obj n) X).incl_ext fun i =>
    (R.evalFrame ((powerTower p).obj n') Y).proj_ext fun j => ?_
  erw [R.eval_incl_map_assoc, assoc, assoc, rawFiMap_entry,
    assoc, assoc, R.eval_map_proj, ← assoc (rawFiMap p n f), ← assoc _ (_ ≫ _),
    rawFiMap_entry]
  exact ((R.red_iff ..).mp (R.red_redF p (leOfHom h.unop) _)).symm

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing
