module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows.Freight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Mat.Map

/-!
# Joint rank through one common projector

A head of a fixed projector factoring through one band operator.
Arithmetic proof can be done before realization. Here abstract the
factorization. After realization deduce joint rank on all Taylor columns.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped ENNReal

namespace BSD.P5.Windows

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P3.Vol

variable {C : Type*} [Category* C] [Preadditive C]

/-- Prefix rows all factor through one band; the right factor
uses only a finite number of inputs. -/
def Tunnel (r : ∀ {A : C}, (A ⟶ A) → ℝ≥0∞) (h : ℝ) (k : ℝ≥0∞)
    {Y : DSeq C} (P : Mat Y Y) : Prop :=
  ∃ (A : C) (b : A ⟶ A)
    (p : ∀ x, Y.obj x ⟶ A) (q : ∀ y, A ⟶ Y.obj y) (s : Finset Y.ι),
    r b ≤ k ∧ (∀ x ∉ s, p x = 0) ∧
    ∀ y, (Y.d y : ℝ) ≤ h → ∀ x, P y x = p x ≫ b ≫ q y

variable {h : ℝ} {k k' : ℝ≥0∞}

lemma Tunnel.map {r : ∀ {A : C}, (A ⟶ A) → ℝ≥0∞}
    {Y : DSeq C} {P : Mat Y Y}
    (t : Tunnel r h k P)
    {D : Type*} [Category* D] [Preadditive D] {r' : ∀ {A : D}, (A ⟶ A) → ℝ≥0∞}
    (F : C ⥤ D) [F.Additive]
    (le : ∀ {A} (b : A ⟶ A), r b ≤ k → r' (F.map b) ≤ k') :
    Tunnel r' h k' (P.map F) := by
  obtain ⟨A,b,p,q,s,hb,hp,e⟩ := t
  exact ⟨F.obj A,F.map b,fun x => F.map (p x),fun y => F.map (q y),s,
    le b hb, fun x hx => by beta_reduce; rw [hp x hx,F.map_zero],
    fun y hy x => by rw [Mat.map_apply, e y hy x, F.map_comp,F.map_comp]⟩

variable [CostCat C] [Linear ℂ C] [CostLinear ℂ C] [ShrinkRank C]
  {X Y : EntCat C} {W : X ⟶ Y} {P : Y.seq.base.prop ⟶ Y.seq.base.prop}

/-- Every finite assembly factors through the single band. -/
theorem Tunnel.loads (t : Tunnel ShrinkRank.rk h k P.mat)
    (fixes : W ≫ (EntCat.static C).map P = W) : Loads W h k := by
  obtain ⟨A,b,p,q,s,hb,hp,e⟩ := t
  constructor
  intro α β _ _ U V x z l f y g dy
  let G a := specimen (z a) (l a) W
  have corner a j :
      (G a).mat (y j) (x a) =
        (∑ i ∈ s, (G a).mat i (x a) ≫ p i) ≫ b ≫ q (y j) := by
    have keep : G a ≫ P = G a := by
      unfold G
      exact (specimen_post (U := Y.seq.base.prop) _ _ W P).symm.trans (congrArg _ fixes)
    nth_rw 1 [← keep]
    rw [MatSystem.mat_comp, Mat.comp_apply, tsum_eq_sum (s := s)]
    · rw [Preadditive.sum_comp]
      exact Finset.sum_congr rfl fun i _ => by rw [Category.assoc, e _ (dy j)]
    · intro i hi
      rw [e _ (dy j), hp i hi, Limits.zero_comp, Limits.comp_zero]
  let pre := ∑ a, f a ≫ ∑ i ∈ s, (G a).mat i (x a) ≫ p i
  let post := ∑ j, q (y j) ≫ g j
  refine le_trans ?_ ((ShrinkRank.comp_right pre (b ≫ post)).trans
    ((ShrinkRank.comp_left b post).trans hb))
  apply le_of_eq
  apply congrArg
  rw [show post = ∑ j, q (y j) ≫ g j from rfl,
    Preadditive.comp_sum, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show pre = ∑ a, f a ≫ ∑ i ∈ s, (G a).mat i (x a) ≫ p i from rfl,
    Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun a _ => by
    rw [corner]
    simp only [Category.assoc]

end BSD.P5.Windows

end OAI.NumberTheory.BirchSwinnertonDyer
