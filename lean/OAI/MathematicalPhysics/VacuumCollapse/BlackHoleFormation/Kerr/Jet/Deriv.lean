module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.JetCalculus
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Ops

/-!
# Differentiation rules on jets

Pointwise algebraic operations commute with differentiation as expected.
We provide `map` and `bilin` to apply a standard continuous linear or bilinear
map; for a hyperfamily constant in spacetime one can use `const` with `ap`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Ultra
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open SmoothBranching

variable {z : Zone} {ι : Type*}
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {α : Type} [Fintype α]

def map (L : E →L[ℝ] F) (f : Jet z E) : Jet z F :=
  (const z L).ap f

def bilin (B : E →L[ℝ] F →L[ℝ] G) (f : Jet z E) (g : Jet z F) : Jet z G :=
  (map B f).ap g

@[simp] lemma run_map [UIdx] (L : E →L[ℝ] F) (f : Jet z E) (x : z.Loc) :
    map L f x = L (f x) := rfl

@[simp] lemma run_bilin [UIdx] (B : E →L[ℝ] F →L[ℝ] G)
    (f : Jet z E) (g : Jet z F) (x : z.Loc) :
    bilin B f g x = B (f x) (g x) := rfl

section
variable (Z : Jet z (V 4))

lemma D_const (c : Hy E) : D Z (const z c) = 0 := by
  refine Jet.ext fun x => ?_
  have h : Zone.Represents (const z c).run (Function.const _ c) :=
    ⟨fun _ => contDiffAt_const, fun _ => rfl⟩
  rw [h.eq_D, fderiv_const]
  rfl

lemma D_zero : D Z (0 : Jet z E) = 0 := D_const Z 0

lemma D_coord : D Z (coord z) = Z := by
  refine Jet.ext fun x => ?_
  have h : Zone.Represents (coord z).run id :=
    ⟨fun _ => contDiffAt_id, fun _ => rfl⟩
  rw [h.eq_D, fderiv_id]
  rfl

private lemma diffAt_rep [UIdx] (f : Jet z E) (x : z.Loc) :
    DifferentiableAt ℝ f.rep x.val :=
  (f.cd x).differentiableAt (by simp)

lemma D_post (f : Jet z E) (g : Hy (E → F)) (h) :
    D Z (f.post g h) =
      (f.post (fderiv ℝ g) (fun x => (h x).fderiv_right_succ)).ap (D Z f) := by
  refine Jet.ext fun x => ?_
  have hg (y : z.Loc) : ContDiffAt ℝ ∞ g (f.rep y.val) := by
    rw [f.rep_val]; exact h y
  have r : Zone.Represents (f.post g h).run (g ∘ f.rep) :=
    ⟨fun y => (hg y).comp _ (f.cd y), fun y => congrArg g (f.rep_val y)⟩
  rw [r.eq_D, fderiv_comp _ ((hg x).differentiableAt (by simp)) (diffAt_rep f x), f.rep_val]
  rfl

lemma D_ap (f : Jet z (E →L[ℝ] F)) (g : Jet z E) :
    D Z (f.ap g) = (D Z f).ap g + f.ap (D Z g) := by
  rw [add_comm]
  refine Jet.ext fun x => ?_
  have h : Zone.Represents (f.ap g).run (fun y => f.rep y (g.rep y)) :=
    ⟨fun x => (f.cd x).clm_apply (g.cd x), fun x => by
      rw [f.rep_val, g.rep_val]; rfl⟩
  rw [h.eq_D, fderiv_clm_apply (diffAt_rep f x) (diffAt_rep g x), f.rep_val, g.rep_val]
  rfl

lemma D_const_ap (L : Hy (E →L[ℝ] F)) (f : Jet z E) :
    D Z ((const z L).ap f) = (const z L).ap (D Z f) := by
  rw [D_ap, D_const]
  exact Jet.ext fun _ => zero_add _

lemma D_map (L : E →L[ℝ] F) (f : Jet z E) :
    D Z (map L f) = map L (D Z f) :=
  D_const_ap Z L f

lemma D_bilin (B : E →L[ℝ] F →L[ℝ] G) (f : Jet z E) (g : Jet z F) :
    D Z (bilin B f g) = bilin B (D Z f) g + bilin B f (D Z g) := by
  unfold bilin
  rw [D_ap, D_map]

lemma D_smul (f : Jet z ℝ) (g : Jet z E) :
    D Z (f • g) = D Z f • g + f • D Z g :=
  D_bilin Z (.lsmul ℝ ℝ) f g

lemma D_mul (f g : Jet z ℝ) : D Z (f*g) = D Z f*g + f*D Z g := D_smul Z f g

lemma D_neg (f : Jet z E) : D Z (-f) = -D Z f :=
  D_map Z (-ContinuousLinearMap.id ℝ E) f

lemma D_real_smul (c : ℝ) (f : Jet z E) : D Z (c • f) = c • D Z f :=
  D_map Z (c • ContinuousLinearMap.id ℝ E) f

lemma D_get (f : Jet z (α → E)) (i : α) : D Z (f.get i) = (D Z f).get i :=
  D_map Z (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : α => E) i) f

lemma D_fst (f : Jet z (E × F)) : D Z f.fst = (D Z f).fst :=
  D_map Z (.fst ℝ E F) f

lemma D_snd (f : Jet z (E × F)) : D Z f.snd = (D Z f).snd :=
  D_map Z (.snd ℝ E F) f

lemma D_pi (f : α → Jet z E) : D Z (pi f) = pi (fun i => D Z (f i)) :=
  Jet.ext fun x => funext fun i => congrArg (fun p : Jet z E => p x) (D_get Z (pi f) i).symm

lemma D_pair (f : Jet z E) (g : Jet z F) :
    D Z (f.pair g) = (D Z f).pair (D Z g) :=
  Jet.ext fun x => Prod.ext
    (congrArg (fun p : Jet z E => p x) (D_fst Z (f.pair g)).symm)
    (congrArg (fun p : Jet z F => p x) (D_snd Z (f.pair g)).symm)

lemma D_add (f g : Jet z E) : D Z (f + g) = D Z f + D Z g := by
  let L := ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E
  change D Z (map L (f.pair g)) = _
  rw [D_map, D_pair]
  rfl

lemma D_sub (f g : Jet z E) : D Z (f - g) = D Z f - D Z g := by
  rw [sub_eq_add_neg, D_add, D_neg, sub_eq_add_neg]

lemma D_sum {β : Type*} (s : Finset β) (f : β → Jet z E) :
    D Z (∑ i ∈ s, f i) = ∑ i ∈ s, D Z (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, D_zero, Finset.sum_empty]
  | insert _ _ ha ih => rw [Finset.sum_insert ha, D_add, ih, Finset.sum_insert ha]

end

variable (Z : ι → Jet z (V 4))

lemma Ds_nil (f : Jet z E) : Ds Z [] f = f := rfl

lemma Ds_cons (i : ι) (l : List ι) (f : Jet z E) :
    Ds Z (i :: l) f = D (Z i) (Ds Z l f) := rfl

lemma Ds_append (l m : List ι) (f : Jet z E) :
    Ds Z (l ++ m) f = Ds Z l (Ds Z m f) := by
  induction l with
  | nil => rfl
  | cons i l ih => exact congrArg (D (Z i)) ih

lemma Ds_snoc (l : List ι) (i : ι) (f : Jet z E) :
    Ds Z (l ++ [i]) f = Ds Z l (D (Z i) f) := Ds_append Z l [i] f

lemma Ds_zero (l : List ι) : Ds Z l (0 : Jet z E) = 0 := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [Ds_cons, ih, D_zero]

lemma Ds_const {l : List ι} (hl : l ≠ []) (c : Hy E) :
    Ds Z l (const z c) = 0 := by
  induction l using List.reverseRecOn with
  | nil => contradiction
  | append_singleton => rw [Ds_snoc, D_const, Ds_zero]

variable (l : List ι)

lemma Ds_const_ap (L : Hy (E →L[ℝ] F)) (f : Jet z E) :
    Ds Z l ((const z L).ap f) = (const z L).ap (Ds Z l f) := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [Ds_cons, ih, D_const_ap]

lemma Ds_map (L : E →L[ℝ] F) (f : Jet z E) :
    Ds Z l (map L f) = map L (Ds Z l f) := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [Ds_cons, ih, D_map]

lemma Ds_neg (f : Jet z E) : Ds Z l (-f) = -Ds Z l f := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [Ds_cons, ih, D_neg]

lemma Ds_real_smul (c : ℝ) (f : Jet z E) : Ds Z l (c • f) = c • Ds Z l f := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [Ds_cons, ih, D_real_smul]

lemma Ds_get (f : Jet z (α → E)) (i : α) : Ds Z l (f.get i) = (Ds Z l f).get i := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [Ds_cons, ih, D_get]

lemma Ds_fst (f : Jet z (E × F)) : Ds Z l f.fst = (Ds Z l f).fst := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [Ds_cons, ih, D_fst]

lemma Ds_snd (f : Jet z (E × F)) : Ds Z l f.snd = (Ds Z l f).snd := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [Ds_cons, ih, D_snd]

lemma Ds_pi (f : α → Jet z E) : Ds Z l (pi f) = pi (fun i => Ds Z l (f i)) := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [Ds_cons, ih, D_pi]

lemma Ds_pair (f : Jet z E) (g : Jet z F) :
    Ds Z l (f.pair g) = (Ds Z l f).pair (Ds Z l g) := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [Ds_cons, ih, D_pair]

lemma Ds_add (f g : Jet z E) : Ds Z l (f + g) = Ds Z l f + Ds Z l g := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [Ds_cons, ih, D_add]

lemma Ds_sub (f g : Jet z E) : Ds Z l (f - g) = Ds Z l f - Ds Z l g := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [Ds_cons, ih, D_sub]

lemma Ds_sum {β : Type*} (s : Finset β) (f : β → Jet z E) :
    Ds Z l (∑ i ∈ s, f i) = ∑ i ∈ s, Ds Z l (f i) := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [Ds_cons, ih, D_sum]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet
