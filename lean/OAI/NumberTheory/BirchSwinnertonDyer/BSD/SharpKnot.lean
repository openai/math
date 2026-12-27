module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Knot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Price.ArchPrice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic

/-!
# Peeling costs

If a morphism peels to the exterior product of a morphism and the
identity on spectators, and peeling is literally by relabeling, then
for affordability we pay nothing for the spectators themselves
(apart from size bounds). Indeed taking a slice at a spectator
label selects input coordinates from the relabeled coordinates.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.Log.Knot.Label
open Proj

variable {R : Type*} [Ring R]
variable {X X' Y Z Z' : Raw R} {K : Knot X Y Z} {K' : Knot X' Y Z'}
variable (l : K.Label) (l' : K'.Label)

private theorem act (f : X ⟶ X') (j) :
    f.matrix * Matrix.of (fun i z => Z.proj (l.e (i,j)) z) =
      Matrix.of (fun i z => f.matrix i (l.e.symm z).1 * Y.proj j (l.e.symm z).2) := by
  ext i z
  obtain ⟨p,rfl⟩ := l.e.surjective z
  simp only [Matrix.mul_apply,Matrix.of_apply,l.proj,Equiv.symm_apply_apply,←mul_assoc,
    ←Finset.sum_mul]
  rw [←Matrix.mul_apply,f.right_matrix]

def part (j : Y.shape) : Z ⟶ X :=
  Raw.hom (Matrix.of (fun i z => Z.proj (l.e (i,j)) z))
    (Matrix.ext fun _ _ => congrFun₂ Z.proj_idem _ _) (by
      rw [←Hom.matrix_id,l.act]
      ext i z
      obtain ⟨p,rfl⟩ := l.e.surjective z
      simp [l.proj])

lemma part_matrix (j i z) : (l.part j).matrix i z = Z.proj (l.e (i,j)) z := rfl

lemma comp_part {B : Raw R} (g : B ⟶ Z) (j i b) :
    (g ≫ l.part j).matrix i b = g.matrix (l.e (i,j)) b :=
  congrFun₂ g.left_matrix _ _

variable {S T U : Subring R}

@[reassoc]
lemma part_map (c : Cross S T U) (hx : X.over S) (hy : Y.over T)
    {f : X ⟶ X'} (hf : f.over S) (j) :
    K.map K' f (𝟙 Y) ≫ l'.part j = l.part j ≫ f := by
  refine Hom.ext_matrix (Matrix.ext fun i z => ?_)
  obtain ⟨p,rfl⟩ := l.e.surjective z
  rw [comp_part,l.map l' c hx hy hf hy.id]
  simpa using! congrFun₂ (l.act f j).symm i (l.e p)

open P3.Vol P3.Vol.Ban P5 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
variable {P : Probe} [P.Saturated] {𝕜 : Type} [RCLike 𝕜] {W : Ban 𝕜 P}
variable (ρ : R →+* End W)

@[reassoc]
lemma part_proj (j i) :
    (evalRaw ρ).map (l.part j) ≫ evalProj ρ X i = evalProj ρ Z (l.e (i,j)) := by
  refine (rawFrame ρ Z).incl_ext fun z => ?_
  exact (evalIncl_map_proj ..).trans (evalIncl_proj ..).symm

lemma part_free (j) : ocost ((evalRaw ρ).map (l.part j)) 0 = 0 := by
  apply nonpos_iff_eq_zero.mp
  simpa [part_proj] using ocost_le_evalProj ((evalRaw ρ).map (l.part j)) 0

lemma ocost_part_le {f : X ⟶ X'} {g : Z ⟶ Z'}
    (nat : ∀ j, g ≫ l'.part j = l.part j ≫ f) (z t) :
    ocost ((evalRaw ρ).map g ≫ evalProj ρ Z' z) t ≤ ocost ((evalRaw ρ).map f) t := by
  obtain ⟨⟨i,j⟩,rfl⟩ := l'.e.surjective z
  rw [←l'.part_proj, ←Category.assoc, ←Functor.map_comp, nat,Functor.map_comp]
  refine (ocost_comp_evalProj_le ..).trans ?_
  simpa [part_free] using ocost_comp ((evalRaw ρ).map (l.part j)) ((evalRaw ρ).map f) 0 t

section
variable {I : Type*} {X X' Y Z Z' : I → Raw R} {u : I → ℝ} {r : Rate}
variable {K : ∀ i, Knot (X i) (Y i) (Z i)}
variable {K' : ∀ i, Knot (X' i) (Y i) (Z' i)}

lemma affordable_of_part (l : ∀ i, (K i).Label) (l' : ∀ i, (K' i).Label)
    (sz : ExpLin u (fun i => Fintype.card (Z' i).shape))
    {f : ∀ i, X i ⟶ X' i} {g : ∀ i, Z i ⟶ Z' i}
    (nat : ∀ i j, g i ≫ (l' i).part j = (l i).part j ≫ f i) :
    letI := Price.evalRaw ρ
    Affordable r u f → Affordable r u g := by
  change Affordable r u (fun i => (evalRaw ρ).map (f i)) →
    Affordable r u (fun i => (evalRaw ρ).map (g i))
  intro hf
  rw [affordable_evalProj_iff sz]
  exact (hf.reindex Sigma.fst).of_ocost_le fun i t => ocost_part_le _ _ ρ (nat i.1) i.2 t

lemma scaled_of_part {T w : I → ℝ} (l : ∀ i, (K i).Label) (l' : ∀ i, (K' i).Label)
    (sz : ScaledModerate u T (fun i => Fintype.card (Z' i).shape))
    {f : ∀ i, X i ⟶ X' i} {g : ∀ i, Z i ⟶ Z' i}
    (nat : ∀ i j, g i ≫ (l' i).part j = (l i).part j ≫ f i)
    (h : ScaledWeight u T w (fun i => (evalRaw ρ).map (f i))) :
    ScaledWeight u T w (fun i => (evalRaw ρ).map (g i)) := by
  rw [scaledWeight_evalProj_iff sz]
  exact (h.reindex Sigma.fst).of_ocost_le fun i t => ocost_part_le _ _ ρ (nat i.1) i.2 t

lemma ordinary_of_part (l : ∀ i, (K i).Label) (l' : ∀ i, (K' i).Label)
    (sz : Moderate u (fun i => Fintype.card (Z' i).shape))
    {f : ∀ i, X i ⟶ X' i} {g : ∀ i, Z i ⟶ Z' i}
    (nat : ∀ i j, g i ≫ (l' i).part j = (l i).part j ≫ f i) :
    letI := Price.evalRaw ρ
    Ordinary u f → Ordinary u g := by
  change Ordinary u (fun i => (evalRaw ρ).map (f i)) →
    Ordinary u (fun i => (evalRaw ρ).map (g i))
  rw [ordinary_iff_weight,ordinary_iff_weight]
  exact scaled_of_part ρ l l' (sz.scaled _) nat

end

end BSD.Log.Knot.Label

namespace BSD.P5.Affordable
open Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P3.Vol
variable {P : Probe} [P.Saturated] {W : Lat P}

variable {I : Type*} {u : I → ℝ} {r : Rate}
variable {X X' Y Z Z' : I → Raw W.A}
variable {K : ∀ i, Knot (X i) (Y i) (Z i)}
variable {K' : ∀ i, Knot (X' i) (Y i) (Z' i)}

lemma by_knot (l : ∀ i, (K i).Label) (l' : ∀ i, (K' i).Label)
    (sz : ExpLin u (fun i => Fintype.card (Z' i).shape))
    {S T U : I → Subring W.A} (c : ∀ i, Cross (S i) (T i) (U i))
    (hx : ∀ i, (X i).over (S i)) (hy : ∀ i, (Y i).over (T i))
    {f : ∀ i, X i ⟶ X' i} (hf : ∀ i, (f i).over (S i))
    (h : Affordable r u f) :
    Affordable r u (fun i => (K i).map (K' i) (f i) (𝟙 _)) :=
  Knot.Label.affordable_of_part W.actArchA l l' sz
    (fun i => Knot.Label.part_map _ _ (c i) (hx i) (hy i) (hf i)) h

end BSD.P5.Affordable

namespace BSD.P5.Affordable
open Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P3.Vol
variable {P : Probe} [P.Saturated] {W : Lat P}

variable {I : Type*} {u : I → ℝ} {r : Rate}
variable {X X' Y Z Z' : I → Raw W.Λ}
variable {K : ∀ i, Knot (X i) (Y i) (Z i)}
variable {K' : ∀ i, Knot (X' i) (Y i) (Z' i)}

lemma by_knotΛ (l : ∀ i, (K i).Label) (l' : ∀ i, (K' i).Label)
    (sz : ExpLin u (fun i => Fintype.card (Z' i).shape))
    {S T U : I → Subring W.Λ} (c : ∀ i, Cross (S i) (T i) (U i))
    (hx : ∀ i, (X i).over (S i)) (hy : ∀ i, (Y i).over (T i))
    {f : ∀ i, X i ⟶ X' i} (hf : ∀ i, (f i).over (S i))
    (h : Affordable r u f) :
    Affordable r u (fun i => (K i).map (K' i) (f i) (𝟙 _)) :=
  Knot.Label.affordable_of_part W.actArch l l' sz
    (fun i => Knot.Label.part_map _ _ (c i) (hx i) (hy i) (hf i)) h

end BSD.P5.Affordable

namespace BSD.P5.Ordinary
open Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P3.Vol
variable {P : Probe} [P.Saturated] {W : Lat P}

variable {I : Type*} {u : I → ℝ}
variable {X X' Y Z Z' : I → Raw W.A}
variable {K : ∀ i, Knot (X i) (Y i) (Z i)}
variable {K' : ∀ i, Knot (X' i) (Y i) (Z' i)}

lemma by_knot (l : ∀ i, (K i).Label) (l' : ∀ i, (K' i).Label)
    (sz : Moderate u (fun i => Fintype.card (Z' i).shape))
    {S T U : I → Subring W.A} (c : ∀ i, Cross (S i) (T i) (U i))
    (hx : ∀ i, (X i).over (S i)) (hy : ∀ i, (Y i).over (T i))
    {f : ∀ i, X i ⟶ X' i} (hf : ∀ i, (f i).over (S i))
    (h : Ordinary u f) :
    Ordinary u (fun i => (K i).map (K' i) (f i) (𝟙 _)) :=
  Knot.Label.ordinary_of_part W.actArchA l l' sz
    (fun i => Knot.Label.part_map _ _ (c i) (hx i) (hy i) (hf i)) h

end BSD.P5.Ordinary

namespace BSD.P5.Ordinary
open Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P3.Vol
variable {P : Probe} [P.Saturated] {W : Lat P}

variable {I : Type*} {u : I → ℝ}
variable {X X' Y Z Z' : I → Raw W.Λ}
variable {K : ∀ i, Knot (X i) (Y i) (Z i)}
variable {K' : ∀ i, Knot (X' i) (Y i) (Z' i)}

lemma by_knotΛ (l : ∀ i, (K i).Label) (l' : ∀ i, (K' i).Label)
    (sz : Moderate u (fun i => Fintype.card (Z' i).shape))
    {S T U : I → Subring W.Λ} (c : ∀ i, Cross (S i) (T i) (U i))
    (hx : ∀ i, (X i).over (S i)) (hy : ∀ i, (Y i).over (T i))
    {f : ∀ i, X i ⟶ X' i} (hf : ∀ i, (f i).over (S i))
    (h : Ordinary u f) :
    Ordinary u (fun i => (K i).map (K' i) (f i) (𝟙 _)) :=
  Knot.Label.ordinary_of_part W.actArch l l' sz
    (fun i => Knot.Label.part_map _ _ (c i) (hx i) (hy i) (hf i)) h

end BSD.P5.Ordinary

end OAI.NumberTheory.BirchSwinnertonDyer
