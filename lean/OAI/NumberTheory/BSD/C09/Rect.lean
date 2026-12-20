module

public import OAI.NumberTheory.BSD.Cat.Grid.RectDefs
public import OAI.NumberTheory.HeckeWeil.AR.Rank
public import Mathlib.Order.Hom.CompleteLattice

/-!
# Continuity and completeness for rectangles

On rank lattices, the cylinder maps in `OAI.NumberTheory.BSD.Rect` are automatically
continuous and hence preserve arbitrary joins and meets. Boxes preserve
arbitrary joins in each variable separately; dually crosses preserve meets.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD
open HeckeWeil.AR Topology
open Filter (Tendsto atTop Eventually)

/-! ## Continuity and complete lattice maps -/

section Topology

variable {A B : Type*} [CompleteLattice A] [CompleteLattice B] [TopologicalSpace A]
  [TopologicalSpace B] [OrderClosedTopology B]

lemma tendsto_finset_sup_iSup [SupConvergenceClass A] {ι : Type*} (x : ι → A) :
    Tendsto (fun s : Finset ι => s.sup x) atTop (𝓝 (⨆ i, x i)) := by
  have h : (⨆ i, x i) = ⨆ s : Finset ι, s.sup x := by
    apply le_antisymm
    · exact iSup_le fun i => le_iSup_of_le {i} (by simp)
    · exact iSup_le fun s => Finset.sup_le fun i _ => le_iSup x i
  rw [h]
  exact tendsto_atTop_iSup fun _ _ => Finset.sup_mono

lemma map_iSup_of_continuous [SupConvergenceClass A] {f : A → B} (hf : Continuous f)
    (hbot : f ⊥ = ⊥) (hsup : ∀ x y, f (x ⊔ y) = f x ⊔ f y) {ι : Sort*} (x : ι → A) :
    f (⨆ i, x i) = ⨆ i, f (x i) := by
  classical
  have hm : Monotone f := by
    intro u v huv
    rw [← sup_eq_right, ← hsup, sup_eq_right.mpr huv]
  apply le_antisymm _ (iSup_le fun i => hm (le_iSup x i))
  have e : (⨆ i, x i) = ⨆ i : PLift ι, x i.down :=
    le_antisymm (iSup_le fun i => le_iSup_of_le (PLift.up i) le_rfl) (iSup_le fun i => le_iSup x _)
  rw [e]
  apply le_of_tendsto ((hf.tendsto _).comp (tendsto_finset_sup_iSup _))
  apply Eventually.of_forall
  intro s
  change f (s.sup fun i => x i.down) ≤ _
  induction s using Finset.induction_on with
  | empty => simp [hbot]
  | @insert i s _ ih =>
    rw [Finset.sup_insert, hsup]
    exact sup_le (le_iSup (fun j => f (x j)) i.down) ih

lemma map_iInf_of_continuous [InfConvergenceClass A] {f : A → B} (hf : Continuous f)
    (htop : f ⊤ = ⊤) (hinf : ∀ x y, f (x ⊓ y) = f x ⊓ f y) {ι : Sort*} (x : ι → A) :
    f (⨅ i, x i) = ⨅ i, f (x i) :=
  map_iSup_of_continuous (A := Aᵒᵈ) (B := Bᵒᵈ) hf htop hinf x

def completeOfContinuous [SupConvergenceClass A] [InfConvergenceClass A]
    (f : BoundedLatticeHom A B) (hf : Continuous f) : CompleteLatticeHom A B where
  toFun := f
  map_sSup' s := by
    rw [sSup_image, sSup_eq_iSup]
    simpa only [iSup_subtype] using
      map_iSup_of_continuous hf (map_bot f) (map_sup f) (Subtype.val : s → A)
  map_sInf' s := by
    rw [sInf_image, sInf_eq_iInf]
    simpa only [iInf_subtype] using
      map_iInf_of_continuous hf (map_top f) (map_inf f) (Subtype.val : s → A)

end Topology

variable {A B C : Type*} [RankLat A] [RankLat B] [RankLat C]

lemma dist_of_len_scale {f : A → B} {c : ℝ} (hinf : ∀ x y, f (x ⊓ y) = f x ⊓ f y)
    (h : ∀ x, len (f x) = c * len x) (x y : A) : dist (f x) (f y) = c * dist x y := by
  simp only [dist_eq_d1, d1, gap_eq, ← hinf, h]
  ring

lemma continuous_of_len_scale {f : A → B} {c : ℝ}
    (hinf : ∀ x y, f (x ⊓ y) = f x ⊓ f y) (h : ∀ x, len (f x) = c * len x) :
    Continuous f := by
  apply LipschitzWith.continuous (K := c.toNNReal)
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_of_len_scale hinf h]
  exact mul_le_mul_of_nonneg_right (le_max_left ..) dist_nonneg

namespace Rect

variable (p : Rect A B C) {ι : Sort*}

lemma continuous_right : Continuous p.right :=
  continuous_of_len_scale (map_inf _) p.len_right

lemma continuous_left : Continuous p.left := p.swap.continuous_right

def leftCL : CompleteLatticeHom A C := completeOfContinuous p.left p.continuous_left

def rightCL : CompleteLatticeHom B C := completeOfContinuous p.right p.continuous_right

@[simp] lemma coe_leftCL : ⇑p.leftCL = p.left := rfl
@[simp] lemma coe_rightCL : ⇑p.rightCL = p.right := rfl

lemma left_iSup (x : ι → A) : p.left (⨆ i, x i) = ⨆ i, p.left (x i) :=
  map_iSup p.leftCL x

lemma right_iSup (y : ι → B) : p.right (⨆ i, y i) = ⨆ i, p.right (y i) :=
  map_iSup p.rightCL y

lemma left_iInf (x : ι → A) : p.left (⨅ i, x i) = ⨅ i, p.left (x i) :=
  map_iInf p.leftCL x

lemma right_iInf (y : ι → B) : p.right (⨅ i, y i) = ⨅ i, p.right (y i) :=
  map_iInf p.rightCL y

lemma continuous_box : Continuous fun xy : A × B => p.box xy.1 xy.2 := by
  simp only [box_eq_inf]
  exact (p.continuous_left.comp continuous_fst).inf (p.continuous_right.comp continuous_snd)

@[fun_prop] lemma continuous_box_comp {X : Type*} [TopologicalSpace X]
    {f : X → A} {g : X → B} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => p.box (f x) (g x) :=
  p.continuous_box.comp (hf.prodMk hg)

lemma box_iInf (x : ι → A) (y : ι → B) :
    p.box (⨅ i, x i) (⨅ i, y i) = ⨅ i, p.box (x i) (y i) := by
  simp only [box_eq_inf, left_iInf, right_iInf, iInf_inf_eq]

lemma box_iSup_right (x) (y : ι → B) :
    p.box x (⨆ i, y i) = ⨆ i, p.box x (y i) :=
  map_iSup_of_continuous (p.continuous_box_comp continuous_const continuous_id)
    (p.box_bot_right x) (p.box_sup_right x) y

lemma box_iSup_left (x : ι → A) (y) :
    p.box (⨆ i, x i) y = ⨆ i, p.box (x i) y := by
  simpa only [swap_box] using p.swap.box_iSup_right y x

lemma continuous_cross : Continuous fun xy : A × B => p.cross xy.1 xy.2 := by
  simp only [cross_eq_sup]
  exact (p.continuous_left.comp continuous_fst).sup (p.continuous_right.comp continuous_snd)

@[fun_prop] lemma continuous_cross_comp {X : Type*} [TopologicalSpace X]
    {f : X → A} {g : X → B} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => p.cross (f x) (g x) :=
  p.continuous_cross.comp (hf.prodMk hg)

lemma cross_iSup (x : ι → A) (y : ι → B) :
    p.cross (⨆ i, x i) (⨆ i, y i) = ⨆ i, p.cross (x i) (y i) := by
  simp only [cross_eq_sup, left_iSup, right_iSup, iSup_sup_eq]

lemma cross_iInf_right (x) (y : ι → B) :
    p.cross x (⨅ i, y i) = ⨅ i, p.cross x (y i) :=
  map_iInf_of_continuous (p.continuous_cross_comp continuous_const continuous_id)
    (p.cross_top_right x) (p.cross_inf_right x) y

lemma cross_iInf_left (x : ι → A) (y) :
    p.cross (⨅ i, x i) y = ⨅ i, p.cross (x i) y := by
  simpa only [swap_cross] using p.swap.cross_iInf_right y x

end Rect
end OAI.NumberTheory.BSD
