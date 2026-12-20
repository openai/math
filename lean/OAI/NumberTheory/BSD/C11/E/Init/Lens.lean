module

public import OAI.NumberTheory.BSD.C11.E.Init.Rotor
public import OAI.NumberTheory.BSD.AG.Rel.Deck
public import OAI.NumberTheory.BSD.AG.Curve.Theta
import OAI.NumberTheory.BSD.AG.Rel.FormCalc

noncomputable section
namespace OAI.NumberTheory.BSD.C11.Gardening

open D AuxGeom AG Branch
open scoped Matrix AuxFast
open Classical

variable {P S : Type} (L : Lines P S) (Y : Matrix P (Fin 2) ℤ)

def angle (z : Set2) : P → Tors :=
  fun i => ∑ j, Y i j • z j

lemma angle_walk (z : Set2) (w : Fin 2 → ℤ) (s : Tors) :
    angle Y (walk z w s) = angle Y z + stepBy (Y *ᵥ w) s := by
  funext i
  simp only [angle, walk, smul_add, Finset.sum_add_distrib, Pi.add_apply, stepBy,
    Matrix.mulVec, dotProduct, Finset.sum_smul, mul_smul]

def plane (p : Site P S) : Map surf (pow P) :=
  Map.const ((pow P).pt p.2) + Map.lin Y

lemma plane_track (p : Site P S) (z : Set2) (w : Fin 2 → ℤ) :
    (plane Y (Site.move (-angle Y z) p)).comp (track z w) =
      pathMap (Y *ᵥ w) p.2 := by
  rw [plane, Map.add_comp, Map.const_comp, track, Map.lin_col,
    show Map.lin Y (surf.pt z) = (pow P).pt (angle Y z) from Map.Acts.lin Y z]
  change Map.const ((pow P).pt (p.2 + -angle Y z)) + _ = _
  rw [Map.col_eq, ← add_assoc, ← Map.const_add, ← map_add, neg_add_cancel_right,
    pathMap, Map.col_eq]

lemma lift_track (n : ℕ) (z : Set2) (w : Fin 2 → ℤ) :
    (track (n • z) w).comp (n • Map.id) =
      (n • Map.id).comp (track z w) := by
  rw [track, track, Map.col_eq, Map.col_eq, Map.add_comp, Map.const_comp,
    (Map.Additive.ray w).comp_nsmul, Map.comp_id, Map.nsmul_comp, Map.id_comp,
    smul_add, map_nsmul, Map.const_nsmul]

/-- The line shifted to a site and pulled onto the testing plane. -/
def coverLine (p : Site P S) : Line surf.sp :=
  (L.line p.1).pull (plane Y p).hom

lemma cover_track (p : Site P S) (z : Set2) (w : Fin 2 → ℤ) :
    (coverLine L Y (Site.move (-angle Y z) p)).pull (track z w).hom =
      L.path (Y *ᵥ w) p := by
  rw [Lines.path, ← plane_track Y p z]
  rfl

lemma cover_form [Curve.CubeAPI] [Fintype P] (hL : L.Good)
    (hY : ∀ s, Yᵀ * L.slope s * Y = 0) (p : Site P S) :
    Form (coverLine L Y p) 0 := by
  rw [← hY p.1]
  exact FormWith.affine (hL p.1) (fun i => ⟨p.2 i, rfl⟩) Y

/-- Deck trivializations of one site. -/
structure Lens (n : ℕ) [NeZero n] (F : Line surf.sp) where
  y : Tags n → Set2
  e (j : Tags n) : (pair (n • Map.id) (.const (surf.pt (y j)))).Iso F
  unit t : IsUnit (Matrix.of fun i j : Tags n => atK (surf.pt (atTag t i)) (e j).val)

namespace Lens
variable {n : ℕ} [NeZero n] {F : Line surf.sp}

lemma exists_of_zero [Deck] (h : Form F 0) : Nonempty (Lens n F) := by
  obtain ⟨y, e, he⟩ := Deck.pow h n
  exact ⟨fun j => y + toSet j, e, fun t => by
    simp only [atTag, map_add]; exact he _⟩

variable (l : Lens n F)

def matrix (t : Set2) : Matrix (Tags n) (Tags n) Kalg :=
  .of fun i j => atK (surf.pt (atTag t i)) (l.e j).val

lemma matrix_lift (z : Set2) (w : Fin 2 → ℤ) (s : Tors) (j : Tags n) :
    l.matrix (walk (n • z) w (n • s)) (Rotor.orbit z w s) j =
      atK ((track z w) (M.pt s)) (l.e j).val := by
  rw [matrix, Matrix.of_apply, Rotor.orbit, atTag_tag _ _ (nsmul_walk ..), acts_track z w s]

lemma section_lift {H D : Line M.sp} (c : (H.pull (n • Map.id).hom).Iso D)
    (z : Set2) (w : Fin 2 → ℤ) (j : Tags n) (f : Tors → Kalg)
    (hf : f ∈ Γ (pair (track (n • z) w) (.const (surf.pt (l.y j))) + H)) :
    (fun s => values M.pt c.val s *
      (l.matrix (walk (n • z) w (n • s)) (Rotor.orbit z w s) j * f (n • s))) ∈
      Γ (F.pull (track z w).hom + D) := by
  let p := ((l.e j).pull (track z w).hom).add c
  have he :
      (fun s => values M.pt c.val s *
        (l.matrix (walk (n • z) w (n • s)) (Rotor.orbit z w s) j * f (n • s))) =
        values M.pt p.val * (fun s => f (n • s)) := by
    funext s
    rw [Pi.mul_apply, matrix_lift, values_apply, values_apply, Line.Iso.add_val,
      map_mul, Line.Iso.pull_val, atK_pull, ← mul_assoc, mul_comm (atK _ c.val)]
  rw [he]
  apply ΓOn.iso _ p
  have h := Γ.pull hf (Map.Acts.id.nsmul n)
  rw [Line.add_pull, pair_pull, Map.const_comp, lift_track] at h
  rw [pair_pull, Map.const_comp]
  exact h

end Lens

/-- A rotor realizing the given totally isotropic testing plane. -/
public theorem exists_rotor [AtlasGap] [Deck] [Curve.CubeAPI] [Fintype P] [Finite S]
    (hL : L.Good) (hY : ∀ s, Yᵀ * L.slope s * Y = 0)
    (n : ℕ) [NeZero n] :
    ∃ r : Rotor P S n, r.Connects L (Y *ᵥ ·) := by
  let l (p) : Lens n (coverLine L Y p) :=
    Classical.choice (Lens.exists_of_zero (cover_form L Y hL hY p))
  refine ⟨⟨fun x => (l x.1).y x.2, fun t p => (l p).matrix t, fun t p => (l p).unit t,
    fun t i => angle Y (atTag t i)⟩, ?_⟩
  intro t w H d hH
  have hd := DegWith.mul_n hH n
  rw [mul_comm d] at hd
  obtain ⟨ν, ⟨c⟩⟩ := exists_twist_iso hd
  refine ⟨ν, fun z hz => ⟨-angle Y z, values M.pt c.val,
    ?_, fun s => c.isUnit.map (atK (M.pt s)), ?_⟩⟩
  · intro s
    subst t
    dsimp only
    rw [Rotor.orbit, atTag_tag _ _ (nsmul_walk ..), angle_walk, neg_add_cancel_left]
  · intro p j q f hf
    subst t
    rw [hL.fiber_code, ← cover_track L Y p z w]
    exact (l q).section_lift c z w j f hf

end OAI.NumberTheory.BSD.C11.Gardening
