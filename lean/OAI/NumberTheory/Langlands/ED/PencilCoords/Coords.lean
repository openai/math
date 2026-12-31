module

public import OAI.NumberTheory.Langlands.ED.Evaluator.Ratio
public import OAI.NumberTheory.Langlands.ED.TE.TowerMaps

/-!
# Pencil coordinates and the reconstruction law
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.PencilCoords

open CategoryTheory AG LineData Division QC.Line.Frame
open Division (Arrow)

variable [Curve] [OriginData]
variable {A : CommAlgCat.{0} K0}

def BaseFree : Prop :=
  ∀ (A) (y : E A) (e : thetaTwo.Frame y),
    IsCoprime (e.coeff (twoS.app y 1)) (e.coeff (twoT.app y 1))

variable [LineData] [Division] [Realize]
variable {d : Type} [Fintype d] {W V W' V' U : Width d}

def Coords (x : TE d A) (y : E A) (a f : Arrow W V) : Prop :=
  ∀ (b : (L W).Frame x) (c : (L V).Frame x), ∃ e : thetaTwo.Frame y,
    e.coeff (twoS.app y 1) = entry b c (realize a) ∧
    e.coeff (twoT.app y 1) = entry b c (realize f)

variable {x : TE d A} {y : E A} {a f : Arrow W V}

lemma cast (h₁ : W = W') (h₂ : V = V') (h : Coords x y a f) :
    Coords x y (castArrow h₁ h₂ a) (castArrow h₁ h₂ f) := by
  subst_vars; exact h

lemma change {d' : Type} [Fintype d'] (z : TE d' A) (T : Matrix d d' GaussRat)
    (h : Coords ((TE.change T).app z) y a f) :
    Coords z y (pull T a) (pull T f) := by
  intro b c
  rw [realize_pull, realize_pull]
  exact h ⟨QC.appEquiv (pullIso T W) z ≪≫ₗ b.coeffL⟩
    ⟨QC.appEquiv (pullIso T V) z ≪≫ₗ c.coeffL⟩

lemma translate (h : Coords x y a f) (e : W + U = U) :
    Coords x y (tensor a (Division.id U)) (tensor f (Division.id U)) := by
  intro b c
  let v : (L U).Frame x := e ▸ b
  obtain ⟨b', hb⟩ := (mul_right_bijective (L W) v).2 (b.transport (mulIso ..).symm)
  obtain ⟨c', hc⟩ := (mul_right_bijective (L V) v).2 (c.transport (mulIso ..).symm)
  have g (a : Arrow W V) :
      entry b c (realize (tensor a (Division.id U))) = entry b' c' (realize a) := by
    rw [realize_tensor, realize_id]
    change entry (b.transport (L':=(L W).mul (L U)) (mulIso ..).symm)
      (c.transport (L':=(L V).mul (L U)) (mulIso ..).symm) (QC.tensorHom (realize a) (𝟙 _)) = _
    rw [← hb, ← hc]
    change _ * v.coeff v.vec = _
    rw [coeff_vec, mul_one]
    rfl
  rw [g, g]
  exact h b' c'

lemma basic (x : TE d A) (W) (i : d) :
    Coords x ((TE.eval (axisRow i)).app x) (s W i) (t W i) := by
  intro b c
  obtain ⟨v, hv⟩ := (mul_left_bijective b (L (axis i))).2 (c.transport (mulIso ..).symm)
  have g (n) :
      c.coeff ((mulIso W (axis i)).hom.app x (QC.tmul b.vec n)) = v.coeff n := by
    change (c.transport (L':=(L W).mul (L (axis i))) (mulIso ..).symm).coeff (QC.tmul b.vec n) = _
    rw [← hv]
    change b.coeff b.vec * v.coeff n = _
    rw [coeff_vec, one_mul]
  refine ⟨⟨QC.appEquiv (axisIso i) x ≪≫ₗ v.coeffL⟩, ?_⟩
  unfold entry
  rw [realize_s, realize_t, g, g]
  exact ⟨rfl, rfl⟩

lemma row_coords (x : TE d A) (W) (u : d → GaussRat) :
    Coords x ((TE.eval u).app x) (sqS W u) (sqT W u) := by
  refine cast (by simp) (by simp [axis_pull_row, add_comm]) (translate (change _ _ ?_) (by simp))
  have g := basic ((TE.change (row u)).app x) 0 ()
  rw [← Space.comp_app, TE.change_eval] at g
  simpa [axisRow, row] using g

lemma row_coprime (h : BaseFree) (x : TE d A) (W) (u : d → GaussRat)
    (b : (L W).Frame x) (c : (L (W + twice u)).Frame x) :
    IsCoprime (entry b c (realize (sqS W u))) (entry b c (realize (sqT W u))) := by
  obtain ⟨e, h₁, h₂⟩ := row_coords x W u b c
  rw [← h₁, ← h₂]
  exact h _ _ _

set_option backward.isDefEq.respectTransparency.types false in
lemma exists_framed (h : BaseFree) (k : Type) [Field k] [Algebra K0 k]
    (R : Type) [CommRing R] [Algebra k R] (x : TE d (overK0 k R))
    (b : ∀ W, (L W).Frame x) : ∃ p : Framed k d R, p.Matches x b := by
  refine ⟨{
    eval := fun a => entry (b _) (b _) (realize a)
    eval_id := ?_
    eval_comp := ?_
    eval_add := ?_
    eval_smul := ?_
    coprime := fun W u => row_coprime h x W u _ _
  }, fun _ _ _ => rfl⟩
  · intro W; rw [realize_id, entry_id]; rfl
  · intro W V U a f
    rw [realize_comp, entry_comp _ (b V)]
    rfl
  · intro W V a f; rw [map_add, entry_add]; rfl
  · intro W V r a
    rw [map_smul, entry_smul]
    simp only [Algebra.smul_def]
    rfl

variable [FiberLaw]

lemma unit_of_entry (b : (L W).Frame x) (c : (L V).Frame x)
    (he : IsUnit (entry b c (realize a))) : IsUnit (value x (symbol a)) := by
  have hu : IsUnit (value x (symbol a) * Fiber.mk W b.vec) := by
    rw [value_symbol_mul, Fiber.isUnit_iff, QC.Line.isFrame_iff_coeff c]
    exact he
  exact (IsUnit.mul_iff.mp hu).1

lemma basefree (h : BaseFree) [IsLocalRing A] (x : TE d A) (W) (u : d → GaussRat) :
    IsUnit (value x (symbol (sqS W u))) ∨ IsUnit (value x (symbol (sqT W u))) := by
  obtain ⟨b⟩ := QC.Line.Frame.nonempty (L W) x
  obtain ⟨c⟩ := QC.Line.Frame.nonempty (L (W + twice u)) x
  obtain ⟨_, _, e⟩ := row_coprime h x W u b c
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one e with h | h
  · exact Or.inl (unit_of_entry b c (IsUnit.mul_iff.mp h).2)
  · exact Or.inr (unit_of_entry b c (IsUnit.mul_iff.mp h).2)

theorem framedLaw [Laws] [GeometryLaw] (h : BaseFree)
    (std : ∀ d : Type, [Fintype d] → Evaluator.HasStandards d) :
    FramedLaw where
  reconstruction p := Evaluator.reconstruction (std _) p
  exists_framed k _ _ R _ _ _ _ x b := exists_framed h k R x b
  coord x W u := row_coords x W u

end OAI.NumberTheory.Langlands.ED.PencilCoords
