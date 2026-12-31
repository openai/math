module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peak.Grove
public import OAI.NumberTheory.Langlands.BlochKato.TP.Peak.Alpine
public import OAI.NumberTheory.Langlands.Tensor.CurvatureExtensionAPI
public import OAI.NumberTheory.Langlands.Tensor.CurvatureAPI
public import OAI.NumberTheory.Langlands.Tensor.PlacementAPI
public import OAI.NumberTheory.Langlands.Tensor.WidthAPI
public import OAI.NumberTheory.Langlands.Tensor.GaugeAPI
public import OAI.NumberTheory.Langlands.Tensor.Price.Comparison
import Mathlib.Analysis.InnerProductSpace.ProdL2
import OAI.NumberTheory.Langlands.Tensor.Branching.Axis
import OAI.NumberTheory.Langlands.Tensor.CalculusChange
import OAI.NumberTheory.Langlands.BlochKato.TP.Peak.Twist
import OAI.NumberTheory.Langlands.BlochKato.TP.Peak.Homogeneous

/-! From Euclidean activations to canopy activations. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peak

open Tensor Branching

variable {D : Club} {X Y : Type} [PseudoMetricSpace X] [PseudoMetricSpace Y]
  [MulAction ℝ X] [MulAction ℝ Y]

private abbrev Viable (D : Club) (x y : X) :=
  ∃ p : Price X ℚ, Successful (fun _ => False) p ∧ Activates D p x y

private theorem along {x y : X} (φ : X → Y) (h : Viable D (φ x) (φ y))
    (hom : ∀ t : ℝ, ∀ x, φ (t • x) = t • φ x)
    (dist2 : ∀ x y, dist (φ x) (φ y) ^ 2 = dist x y ^ 2) : Viable D x y := by
  obtain ⟨p,hp,a⟩ := h
  exact ⟨_, hp.along φ (fun x y => (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (dist2 x y))
    (fun t _ => hom t), active_along a⟩

private abbrev pair {X Y : Type} (x : X) (y : Y) : Box X Y := WithLp.toLp 2 (x,y)

variable [Zero X] {y : X}

private def Across (D : Club) (y : X) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    Viable D 0 (pair y (0:E))

section Iteration

variable [PlacementAPI] [GaugeAPI] [WidthAPI] [CurvatureAPI] [ExtensionAPI] (hD : D.Stable)
include hD

private theorem advance (fr : Frame X)
    (h : ∀ j : Step.J, Viable D 0 (pair y (0 : Space j.val))) :
    Viable D 0 (pair y (0 : Page)) := by
  obtain ⟨q,hq,extra⟩ := Step.step_extra
    (Q := fun _ p => Activates D p 0 (pair y 0)) fr h
  refine ⟨q,hq,?_⟩
  intro _ _ _ ok _ _ _ _ _ _ F _ _ _ _ play
  apply extra
  intro z j d p hp
  refine twist_active d _ ⟨rfl,rfl⟩ ?_ hD hp ok F play z
  intro i
  have hh (x : X) : Step.send j i (pair x 0) = pair x 0 :=
    congrArg (pair x) (zero_smul ℝ (dir i))
  exact ⟨hh 0,hh y⟩

private theorem book (fr : Frame X) (h : Across D y) :
    Across D (pair y (0 : Page)) := by
  intro E _ _ _
  have old (j : Step.J) : Viable D 0 (pair (pair y (0:E)) (0 : Space j.val)) := by
    refine along (fun x => pair x.fst.fst (pair x.fst.snd x.snd)) (h _) (fun _ _ => rfl) ?_
    intro x y
    rw [box_sq,box_sq,box_sq,box_sq, add_assoc]
    rfl
  refine along (fun x => pair (pair x.fst.fst x.snd) x.fst.snd)
    (advance hD (fr.box (Frame.normed E)) old) (fun _ _ => rfl) ?_
  intro x y
  rw [box_sq,box_sq,box_sq,box_sq]
  exact add_right_comm ..

private abbrev rackEnd {X : Type} (I : Type) (x : X) : Box X (Grid.ArraySpace I Page) :=
  pair x (WithLp.toLp 2 (fun _ => 0))

private theorem rack (I : Type) [Fintype I] :
    ∀ (X : Type) [PseudoMetricSpace X] [MulAction ℝ X] [Zero X], Frame X →
      ∀ y : X, Across D y → Viable D (rackEnd I 0) (rackEnd I y) := by
  revert I
  refine Fintype.induction_empty_option ?_ ?_ ?_
  · intro A B _ e ih X _ _ _ fr y h
    let : Fintype A := Fintype.ofEquiv B e.symm
    refine along (fun x => pair x.fst (WithLp.toLp 2 (fun i => x.snd (e i))))
      (ih X fr y h) (fun _ _ => rfl) ?_
    intro x y
    rw [box_sq,box_sq,Grid.dist_sq,Grid.dist_sq]
    exact congrArg (_ + ·) (e.sum_comp (fun i => dist (x.snd i) (y.snd i) ^ 2))
  · intro X _ _ _ fr y h
    refine along (fun x => pair x.fst (0:ℝ)) (h _) ?_ ?_
    · exact fun t x => congrArg (pair _) (smul_zero t (M := ℝ)).symm
    · intro x y
      rw [box_sq,box_sq,Grid.dist_sq]
      change _ + dist (0:ℝ) 0 ^ 2 = _
      simp
  · intro I _ ih X _ _ _ fr y h
    refine along (fun x => pair (pair x.fst (x.snd none))
      (WithLp.toLp 2 (fun i => x.snd (some i))))
      (ih _ (fr.box Page.frame) _ (book hD fr h)) (fun _ _ => rfl) ?_
    intro x y
    rw [box_sq,box_sq,box_sq,Grid.dist_sq,Grid.dist_sq,Fintype.sum_option,add_assoc]
    rfl

end Iteration

open ArithmeticIntersections.Measurements

variable [PlacementAPI]
  {C : Ac.{0}} [Tensor C] [QLinear C] [Abel C] [Measured C]
  (m : ∀ d : ℕ, Directed.Mountain C (EuclideanSpace ℝ (Fin d)))
include m

private theorem base : Across (represented C) (1:ℝ) := by
  intro E _ _ _
  obtain ⟨p,hp⟩ := m (Module.finrank ℝ E)
  let L := (stdOrthonormalBasis ℝ E).repr
  let φ (x : Box ℝ E) := (L x.snd, -x.fst)
  have hm : (p.ordinary.along φ).MetricLaw .trivial := by
    refine ⟨(hp.law.ordinary_law hp.cheap).along _, fun x y => ?_⟩
    rw [Price.along_gap,Price.gap,hp.law.ordinary_width]
    convert (hp.width (L x.snd) (L y.snd) (-x.fst) (-y.fst)) using 1
    · apply congrArg
      ext; simp [φ]
    rw [←dist_eq_norm,L.dist_map,neg_sub_neg,
      ←Real.sqrt_sq (dist_nonneg (x := x) (y := y)),box_sq,
      dist_comm x.fst,Real.dist_eq,sq_abs,add_comm]
  have ha (t : ℝ) (ht : 0 < t) : Activates (represented C) (p.ordinary.along φ) 0
      (t • pair 1 0) := by
    apply active_along
    change Activates _ _ (L 0,-0) (L (t • 0),-(t*1))
    rw [smul_zero,map_zero,neg_zero,mul_one]
    exact alpine_active hp (neg_nonpos.mpr ht.le)
  obtain ⟨q,b,c,d⟩ := homogenize hm ha
  exact ⟨q, ⟨b,c,fun _ h => h.elim⟩, d⟩

/-- A canopy rational tensor price supporting operator activations. -/
public theorem grove [GaugeAPI] [WidthAPI] [CurvatureAPI] [ExtensionAPI]
    (ι : Type) [Fintype ι] :
    ∃ p : Price (Grove ι) ℚ, p.MetricLaw .trivial ∧
      Activates (represented C) p (radial 0) (radial 1) := by
  obtain ⟨_,hp⟩ := m 0
  obtain ⟨q,b,d⟩ := rack (represented_stable hp) ι ℝ (Frame.normed ℝ) 1 (base m)
  exact ⟨q,b.metric,d⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Peak
