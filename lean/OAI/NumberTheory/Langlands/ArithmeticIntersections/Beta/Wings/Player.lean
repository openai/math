module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Wings.Insign
public import OAI.NumberTheory.Langlands.BF.RackBring
import OAI.NumberTheory.Langlands.BF.JensenBring

/-!
# Image comparisons on wings

"Bring" is push with a floor. For wire families playing on trunk and
collars (e.g. literal matrices), the sum-with-image of positive
expressions is positive. This avoids forming pure images (with no floor)
and works directly for completed inputs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Wings

open CategoryTheory.Langlands
open BF Filter

open BLine LForm Jensen

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
  [LengthComplete C] [LocalCore C] [SemTensor C] [TailTensor C]
  [LMS.CompletionTheory.{0}]
  {Ω : Type} {b : Box K}
  {P Q : FG C} {L : LForm P} {M : LForm Q} {A B : Row (FB C)}
  (W : Wings b (FB.system C))

/-- Playing on all of the wings. -/
structure Actor (f : K → Wire A B) : Prop where
  trunk : Player (pt ⁻¹' b.trunk) (fun _ => {z | MarkOn _ b.trunk W.gens z}) f
  collar : ∀ x ∈ b.bd, Player (pt ⁻¹' (W.U x))
    (fun _ => {z | MarkOn _ (W.U x) (W.collar x) z}) f

variable (c : L.Coord A) (d : M.Coord B)

def addImage (f : Wire A B) (x : Cell L) (y : Cell M) : Cell M :=
  d.place (bring f (c.place.symm x) (d.place.symm y))

lemma gap_addImage (f : Wire A B) (x x' : Cell L) (y y' : Cell M) :
    gap (addImage c d f x y) (addImage c d f x' y') ≤ gap x x' + gap y y' := by
  obtain ⟨u,rfl⟩ := c.place.surjective x
  obtain ⟨u',rfl⟩ := c.place.surjective x'
  obtain ⟨v,rfl⟩ := d.place.surjective y
  obtain ⟨v',rfl⟩ := d.place.surjective y'
  simp only [addImage, c.place.symm_apply_apply, d.place.symm_apply_apply,
    c.gap_place, d.gap_place]
  apply (mul_le_mul_of_nonneg_left (gap_bring ..) B.dim_pos.le).trans
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ B.dim_pos.ne']

lemma dist_sq_addImage (f : Wire A B) (x x' : Cell L) (y y' : Cell M) :
    dist (addImage c d f x y) (addImage c d f x' y') ^ 2 ≤ dist x x' ^ 2 + dist y y' ^ 2 := by
  obtain ⟨u,rfl⟩ := c.place.surjective x
  obtain ⟨u',rfl⟩ := c.place.surjective x'
  obtain ⟨v,rfl⟩ := d.place.surjective y
  obtain ⟨v',rfl⟩ := d.place.surjective y'
  simp only [addImage, c.place.symm_apply_apply, d.place.symm_apply_apply,
    c.dist_place, d.dist_place, mul_pow, Real.sq_sqrt A.dim_pos.le,
    Real.sq_sqrt B.dim_pos.le]
  apply (mul_le_mul_of_nonneg_left (dist_sq_bring ..) B.dim_pos.le).trans
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ B.dim_pos.ne']

lemma rdist_addImage (f : Wire A B) (x x' : Cell L) (y y' : Cell M) :
    rdist (addImage c d f x y) (addImage c d f x' y') ≤ rdist x x' + rdist y y' :=
  (add_le_add (gap_addImage ..) (gap_addImage ..)).trans_eq (add_add_add_comm ..)

lemma dist_addImage (f : Wire A B) (x x' : Cell L) (y y' : Cell M) :
    dist (addImage c d f x y) (addImage c d f x' y') ≤ dist x x' + dist y y' := by
  apply le_of_sq_le_sq _ (by positivity)
  exact (dist_sq_addImage ..).trans (by rw [add_sq]; gcongr; exact le_add_of_nonneg_right (by positivity))

variable [Subsingleton (Eval C)]

lemma cellAdd {f : K → Wire A B} {U} {g : Rack.Gens (FB.system C) K}
    (p : Player (pt ⁻¹' U) (fun _ => {z | MarkOn _ U g z}) f) (o : IsOpen U)
    {x : K → Cell L} {y : K → Cell M}
    (hx : CellSignedOn U g .pos x) (hy : CellSignedOn U g .pos y) :
    CellSignedOn U g .pos (fun z => addImage c d (f z) (x z) (y z)) := by
  rw [cellSignedOn_coord d]
  simp only [addImage, d.place.symm_apply_apply]
  exact p.signedOn o (hx.coord c) (hy.coord d)

variable {W} {s : Stage b Ω} {f : K → Wire A B}
  (π : Ω → K) (o : π s.o = s.center)
  (read : ∀ v ∈ b.bd, ∀ z, π (s.read v z) = z)
  {x : Ω → Cell L} {y : Ω → Cell M}

include o read

lemma Actor.addSign (p : W.Actor f)
    (hx : W.Sign s .pos x) (hy : W.Sign s .pos y) :
    W.Sign s .pos (fun i => addImage c d (f (π i)) (x i) (y i)) where
  collar v hv := by
    simp only [Stage.germ, Function.comp_def, read v hv]
    exact cellAdd c d (p.collar v hv) (W.isOpen v hv) (hx.collar v hv) (hy.collar v hv)
  trunk := by
    obtain ⟨u,hu,xu⟩ := hx.trunk
    obtain ⟨v,hv,yv⟩ := hy.trunk
    refine ⟨_,cellAdd c d p.trunk b.isOpen_trunk hu hv, ⟨?_,?_⟩⟩
    · rw [o,xu.center,yv.center]
    intro t ht
    have h := (xu.near t ht).add (yv.near t ht)
    rw [zero_add] at h
    refine squeeze_zero (fun _ => dist_nonneg) ?_ h
    simp only [Stage.germ, Function.comp_def, read t ht]
    exact fun _ => dist_addImage ..

lemma Actor.positive (p : W.Actor f)
    (hx : W.Insign s .pos x) (hy : W.Insign s .pos y) :
    W.Insign s .pos (fun i => addImage c d (f (π i)) (x i) (y i)) :=
  hx.binary (t := fun i => addImage c d (f (π i))) hy
    (fun u v => p.addSign c d π o read u v) 1
    (fun _ _ _ _ _ _ => by rw [one_mul]; exact rdist_addImage ..)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Wings
