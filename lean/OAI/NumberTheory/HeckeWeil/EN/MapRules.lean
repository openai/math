module
public import OAI.NumberTheory.HeckeWeil.EN.MapLimits
public import OAI.NumberTheory.HeckeWeil.EN.FunctorOps

/-!
# Basic rules for quotient and restriction

From MapLimits: order characterizations, plus passage to the
limit on the floor/ceiling. In particular this allows us to handle
commutative squares with a pair of inclusions or a pair of quotient
maps. See GradeExact for an improvement in a more specific situation
(`project_inflate`).
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent.ENProof

open AR

variable {s : Scale} {G : Geo s} {A B : Reg s}

variable [EA G] [EmAPI] [ProjLaw G] {p i : Value A B}

lemma push_eq (hp : Onto p) (b) (x : Em G A) :
    push b p x = project p x ⊓ anchor b := by
  refine eq_of_forall_le_iff (fun y => ?_)
  rw [le_push hp.quasi, le_inf_iff, project_iff hp, and_comm]

lemma pull_eq_r (hi : MonoMap i) (a) (y : Em G B) :
    pull a i y = restrict i y ⊔ anchor a := by
  refine eq_of_forall_ge_iff (fun x => ?_)
  rw [pull_le hi.quasi, sup_le_iff, restrict_iff hi, and_comm]

lemma push_eq_project (hp : Onto p) {b} {x : Em G A} (hx : x ≤ anchor b) :
    push b p x = project p x := by
  rw [push_eq hp, inf_eq_left.mpr (onto_bound hp hx (emit_project hp x))]

lemma pull_eq_restrict (hi : MonoMap i) {a} {y : Em G B} (hy : anchor a ≤ y) :
    pull a i y = restrict i y := by
  rw [pull_eq_r hi, sup_eq_left.mpr (mono_bound hi hy (restrict_emit hi y))]

lemma project_anchor (hp : Onto p) (t) :
    project p (anchor t : Em G A) = anchor t := by
  rw [← push_eq_project hp le_rfl, push_anchor hp.quasi]

lemma restrict_anchor (hi : MonoMap i) (t) :
    restrict i (anchor t : Em G B) = anchor t := by
  rw [← pull_eq_restrict hi le_rfl, pull_anchor hi.quasi]

lemma project_inf (hp : Onto p) (x y : Em G A) :
    project p (x ⊓ y) = project p x ⊓ project p y := by
  refine eq_of_forall_le_iff (fun z => ?_)
  rw [le_inf_iff, project_iff hp, project_iff hp, project_iff hp, emit_inf hp.quasi]

lemma restrict_sup (hi : MonoMap i) (y z : Em G B) :
    restrict i (y ⊔ z) = restrict i y ⊔ restrict i z := by
  refine eq_of_forall_ge_iff (fun x => ?_)
  rw [sup_le_iff, restrict_iff hi, restrict_iff hi, restrict_iff hi, emit_sup_iff]

lemma project_mono (hp : Onto p) :
    Monotone (project (G := G) p) :=
  fun x y h => by rw [← inf_eq_left, ← project_inf hp, inf_eq_left.mpr h]

lemma restrict_mono (hi : MonoMap i) :
    Monotone (restrict (G := G) i) :=
  fun x y h => by rw [← sup_eq_right, ← restrict_sup hi, sup_eq_right.mpr h]

lemma project_cap (hp : Onto p) {a b} {x : Em G A} (hx : InCap a b x) :
    InCap a b (project p x) := by
  simpa [InCap, project_anchor hp] using
    And.intro (project_mono hp hx.1) (project_mono hp hx.2)

lemma dist_project (hp : Onto p) (x y : Em G A) :
    dist (project p x) (project p y) ≤ dist x y :=
  le_of_tendsto ((tendsto_push hp _).dist (tendsto_push hp _))
    (.of_forall fun _ => dist_push hp.quasi ..)

lemma gap_project (hp : Onto p) (x y : Em G A) :
    gap (project p x) (project p y) ≤ gap x y :=
  le_of_tendsto ((tendsto_push hp _).gap (tendsto_push hp _))
    (.of_forall fun _ => gap_push hp.quasi ..)

lemma continuous_project (hp : Onto p) :
    Continuous (project (G := G) p) :=
  (LipschitzWith.of_dist_le_mul (K := 1)
    (fun x y => by simpa using dist_project hp x y)).continuous

lemma restrict_cap (hi : MonoMap i) {a b} {y : Em G B} (hy : InCap a b y) :
    InCap a b (restrict i y) := by
  simpa [InCap, restrict_anchor hi] using
    And.intro (restrict_mono hi hy.1) (restrict_mono hi hy.2)

lemma dist_restrict (hi : MonoMap i) (y z : Em G B) :
    dist (restrict i y) (restrict i z) ≤ dist y z :=
  le_of_tendsto ((tendsto_pull hi _).dist (tendsto_pull hi _))
    (.of_forall fun _ => dist_pull hi.quasi ..)

lemma gap_restrict (hi : MonoMap i) (y z : Em G B) :
    gap (restrict i y) (restrict i z) ≤ gap y z :=
  le_of_tendsto ((tendsto_pull hi _).gap (tendsto_pull hi _))
    (.of_forall fun _ => gap_pull hi.quasi ..)

lemma continuous_restrict (hi : MonoMap i) :
    Continuous (restrict (G := G) i) :=
  (LipschitzWith.of_dist_le_mul (K := 1)
    (fun x y => by simpa using dist_restrict hi x y)).continuous

lemma project_shift (hp : Onto p) (x : Em G A) (t) :
    project p (shift x t) = shift (project p x) t := by
  symm
  refine eq_of_forall_le_iff (fun y => ?_)
  rw [le_shift_iff, project_iff hp, project_iff hp,
    ← emit_shift_iff _ _ _ t, Em.val_shift, shift_neg_shift, Em.val_shift]

lemma restrict_shift (hi : MonoMap i) (y : Em G B) (t) :
    restrict i (shift y t) = shift (restrict i y) t := by
  symm
  refine eq_of_forall_ge_iff (fun x => ?_)
  rw [shift_le_iff, restrict_iff hi, restrict_iff hi,
    ← emit_shift_iff _ _ _ t, Em.val_shift, shift_neg_shift, Em.val_shift]

lemma project_comp (hp : Onto p) {C : Reg s} {g : Value C A} (hg : Onto g) (x : Em G C) :
    project (p ∘ₑ g) x = project p (project g x) := by
  refine tendsto_nhds_unique_of_eventuallyEq (tendsto_push (hp.comp hg) x)
    (tendsto_push hp (project g x)) (.of_forall fun b => ?_)
  dsimp only
  rw [push_comp hp.quasi hg.quasi, push_eq hg, push_inf hp.quasi, push_anchor hp.quasi,
    inf_eq_left.mpr (push_upper hp.quasi ..)]

lemma restrict_comp (hi : MonoMap i) {C : Reg s} {g : Value C A} (hg : MonoMap g)
    (y : Em G B) :
    restrict (i ∘ₑ g) y = restrict g (restrict i y) := by
  refine tendsto_nhds_unique_of_eventuallyEq (tendsto_pull (hi.comp hg) y)
    (tendsto_pull hg (restrict i y)) (.of_forall fun a => ?_)
  dsimp only
  rw [pull_comp hi.quasi hg.quasi, pull_eq_r hi, pull_sup hg.quasi, pull_anchor hg.quasi,
    sup_eq_left.mpr (pull_lower hg.quasi ..)]

lemma restrict_pull (hi : MonoMap i) {C D : Reg s} {j : Value C D} (hj : MonoMap j)
    {f : Value D B} (hf : Quasi f) {g : Value C A} (hg : Quasi g)
    (h : i ∘ₑ g = f ∘ₑ j) (a) (x : Em G B) :
    restrict j (pull a f x) = pull a g (restrict i x) := by
  rw [← pull_eq_restrict hj (pull_lower hf ..), pull_pull hj.quasi hf, ← h,
    pull_comp hi.quasi hg, pull_eq_r hi, pull_sup hg, pull_anchor hg,
    sup_eq_left.mpr (pull_lower hg ..)]

lemma pull_project (hp : Onto p) {C D : Reg s} {q : Value C D} (hq : Onto q)
    {f : Value C A} (hf : Quasi f) {g : Value D B} (hg : Quasi g)
    (h : p ∘ₑ f = g ∘ₑ q) (a) (x : Em G A) :
    pull a g (project p x) ≤ project q (pull a f x) := by
  rw [project_iff hq,
    emit_pull hg ((Em.lower_iff ..).mpr (pull_lower hf ..)), ← h]
  exact eqcomp hp.quasi (pull_emit hf ..) (emit_project hp x)

end OAI.NumberTheory.HeckeWeil.Ent.ENProof
