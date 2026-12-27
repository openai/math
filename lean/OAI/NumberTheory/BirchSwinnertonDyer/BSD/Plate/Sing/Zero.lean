module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Basic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing

/-!
Point evaluation and degree-zero cochains.
Also evaluation on the degree-zero part of a cohomology class.
-/

variable {X Y Z : Type} {n : ℕ}
variable {f : X → Y} {g : Y → Z}
variable {M N L : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
variable {R R' : Type} [CommRing R] [CommRing R']
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem raw_ext_cube {a b : Raw X M}
    (h : ∀ n (c : Box n → X) (hc : Continuous c), a (cube hc) = b (cube hc)) : a = b :=
  Shape.raw_ext fun _ c => h _ c c.good

theorem raw_ext_point {a b : Raw X M}
    (ha : (Raw X M).Deg 0 a) (hb : (Raw X M).Deg 0 b)
    (h : ∀ x, a (point x) = b (point x)) : a = b := by
  apply raw_ext_cube
  intro n c hc
  cases n with
  | zero => rw [cube_eq_point,h]
  | succ n =>
    rw [ha.dual_zero (deg_cube hc) (by omega), hb.dual_zero (deg_cube hc) (by omega)]

def mkRaw₀ (p : X → M) : Raw X M :=
  DG.dual.cut 0 (Shape.chainLift fun _ c => p (c 0))

theorem deg_mkRaw₀ (p : X → M) : (Raw X M).Deg 0 (mkRaw₀ p) :=
  DG.dual.cut_deg ..

@[simp] theorem mkRaw₀_point (p : X → M) (x) : mkRaw₀ p (point x) = p x := by
  rw [mkRaw₀,DG.dual.cut_apply,neg_zero,(deg_point x).eq,point,cube,Shape.chainLift_gen]
  simp

/-- Descend an additive map through a surjection. -/
def descend (p : M →+ N) (f : M →+ L) (hp : Function.Surjective p)
    (h : ∀ x, p x = 0 → f x = 0) : N →+ L :=
  p.liftOfRightInverse _ hp.hasRightInverse.choose_spec ⟨f,fun x => h x⟩

@[simp] theorem descend_apply (p : M →+ N) (f : M →+ L) (hp h) (x) :
    descend p f hp h (p x) = f x :=
  p.liftOfRightInverse_comp_apply ..

theorem Shape.rZeroNear.point {a : Raw X M} {x : X} (h : Shape.rZeroNear x a) :
    a (point x) = 0 :=
  let ⟨_,hv,h⟩ := h
  h.gen ⟨fun _ : Box 0 => x,continuous_const⟩
    (by rintro _ ⟨_,rfl⟩; exact mem_of_mem_nhds hv)

/-- Evaluation at a point. -/
def atPt (x : X) : Co X M →+ M :=
  descend (q X M).toAddMonoidHom (DG.dualOver.eval (point x)).toAddMonoidHom
    (q_surjective X M) (fun _ h => (q_eq_zero.mp h x).point)

@[simp] theorem atPt_q (x : X) (a : Raw X M) :
    atPt x (q X M a) = a (point x) :=
  descend_apply ..

@[simp] theorem atPt_pull (x : X) (hf : Continuous f) (a : Co Y M) :
    atPt x (pull hf M a) = atPt (f x) a := by
  induction a using Co_induction with
  | of_raw a =>
    rw [pull_q,atPt_q,atPt_q]
    exact congrArg a (push_point hf x)

@[simp] theorem atPt_coeff (x : X) (u : M →+ N) (a : Co X M) :
    atPt x (coeff X u a) = u (atPt x a) := by
  induction a using Co_induction
  simp

@[simp] theorem atPt_smul (x : X) [Module R M] (r : R) (a : Co X M) :
    atPt x (r • a) = r • atPt x a := by
  rw [← coeff_scale,atPt_coeff]
  rfl

@[simp] theorem atPt_cnst (x : X) (m : M) : atPt x (cnst X M m) = m := by
  rw [← q_rCnst,atPt_q,Shape.rCnst_apply]
  simp [point,cube]

@[simp] theorem atPt_one (x : X) : atPt x (one X R) = 1 := atPt_cnst ..

@[simp] theorem atPt_cupWith (x : X) (p : M →+ N →+ L) (a : Co X M) (b : Co X N) :
    atPt x (cupWith X p a b) = p (atPt x a) (atPt x b) := by
  induction a using Co_induction
  induction b using Co_induction
  rw [cupWith_q,atPt_q,atPt_q,atPt_q]
  exact Shape.rCupWith_point ..

@[simp] theorem atPt_cup (x : X) (a b : Co X R) :
    atPt x (cup X R a b) = atPt x a * atPt x b :=
  atPt_cupWith ..

@[simp] theorem atPt_d (x : X) (a : Co X M) : atPt x ((Co X M).d a) = 0 := by
  induction a using Co_induction
  simp

@[simp] theorem atPt_part (x : X) (i) (a : Co X M) :
    atPt x ((Co X M).part i a) = if i = 0 then atPt x a else 0 := by
  induction a using Co_induction
  by_cases e : i = 0 <;> simp [(deg_point x).part,e]

theorem zeroNear.atPt {x : X} {a : Co X M} (ha : zeroNear x a) : atPt x a = 0 := by
  induction a using Co_induction
  rw [atPt_q]
  exact (zeroNear_q.mp ha).point

theorem pull_const (X : Type) [TopologicalSpace X] (y : Y) (a : Co Y M) :
    pull (f := fun _ : X => y) continuous_const M a = cnst X M (atPt y a) := by
  induction a using Co_induction with
  | of_raw a =>
    rw [pull_q,atPt_q,← q_rCnst]
    apply congrArg
    ext c
    rw [Shape.rPull_apply,Shape.rCnst_apply]
    have e := Shape.mapCh_const
      (show (space Y).Cube 0 from ⟨fun _ => y,continuous_const⟩) c
    exact (congrArg a e).trans (map_zsmul ..)

theorem atPt_ext {a b : Co X M}
    (ha : (Co X M).Deg 0 a) (hb : (Co X M).Deg 0 b)
    (h : ∀ x, atPt x a = atPt x b) : a = b := by
  obtain ⟨a,da,rfl⟩ := (q X M).lift_deg₀ ha (q_surjective _ _ _)
  obtain ⟨b,db,rfl⟩ := (q X M).lift_deg₀ hb (q_surjective _ _ _)
  exact congrArg _ (raw_ext_point da db (by simpa using h))

/-- Degree-zero cochain of any function. -/
def co₀ : (X → M) →+ Co X M where
  toFun p := q X M (mkRaw₀ p)
  map_zero' := atPt_ext ((q X M).deg₀ (deg_mkRaw₀ _)) (DG.deg_zero ..) (by simp)
  map_add' _ _ := by
    apply atPt_ext ((q X M).deg₀ (deg_mkRaw₀ _))
      (((q X M).deg₀ (deg_mkRaw₀ _)).add ((q X M).deg₀ (deg_mkRaw₀ _)))
    simp

theorem q_mkRaw₀ (p : X → M) : q X M (mkRaw₀ p) = co₀ p := rfl

@[simp] theorem deg_co₀ (p : X → M) : (Co X M).Deg 0 (co₀ p) :=
  (q X M).deg₀ (deg_mkRaw₀ _)

@[simp] theorem atPt_co₀ (x : X) (p : X → M) : atPt x (co₀ p) = p x := by
  rw [← q_mkRaw₀,atPt_q,mkRaw₀_point]

theorem co₀_atPt (a : Co X M) :
    co₀ (fun x => atPt x a) = (Co X M).part 0 a :=
  atPt_ext (deg_co₀ _) (DG.deg_part ..) (by simp)

@[simp] theorem pull_co₀ (hf : Continuous f) (p : Y → M) :
    pull hf M (co₀ p) = co₀ (p ∘ f) :=
  atPt_ext ((pull hf M).deg₀ (deg_co₀ _)) (deg_co₀ _) (by simp)

@[simp] theorem co₀_const (X : Type) [TopologicalSpace X] (m : M) :
    co₀ (fun _ : X => m) = cnst X M m :=
  atPt_ext (deg_co₀ _) (deg_cnst ..) (by simp)

@[simp] theorem coeff_co₀ (u : M →+ N) (p : X → M) :
    coeff X u (co₀ p) = co₀ (u ∘ p) :=
  atPt_ext ((coeff X u).deg₀ (deg_co₀ _)) (deg_co₀ _) (by simp)

theorem cupWith_co₀ (p : M →+ N →+ L) (a : X → M) (b : X → N) :
    cupWith X p (co₀ a) (co₀ b) = co₀ (fun x => p (a x) (b x)) :=
  atPt_ext ((cupWith X p).deg (deg_co₀ _) (deg_co₀ _)) (deg_co₀ _) (by simp)

theorem cup_co₀ (a b : X → R) :
    cup X R (co₀ a) (co₀ b) = co₀ (a*b) :=
  cupWith_co₀ ..

open Topology Filter

theorem zeroNear_co₀ {p : X → M} {x : X} :
    zeroNear x (co₀ p) ↔ ∀ᶠ y in 𝓝 x, p y = 0 := by
  constructor
  · intro h
    exact h.eventually.mono fun y k => by simpa using k.atPt
  · intro h
    refine zeroNear_iff.mpr ⟨{y | p y = 0}, h, ?_⟩
    rw [pull_co₀]
    exact (congrArg co₀ (show _ = 0 from funext fun t => t.property)).trans (map_zero _)

/-- Evaluation of classes at a point. -/
def bAtPt (x : X) : Betti X M →+ M :=
  descend (Co X M).classMap.toAddMonoidHom
    ((atPt x).comp (Co X M).cycles.ι.toAddMonoidHom)
    (Co X M).surjective_classMap fun y h =>
      let ⟨a,e⟩ := (DG.classMap_eq_zero y).mp h
      show atPt x (y : Co X M) = 0 by rw [← e,atPt_d]

@[simp] theorem bAtPt_cl (x : X) (a : Co X M) (ha : (Co X M).Cycle a) :
    bAtPt x ((Co X M).cl a ha) = atPt x a :=
  descend_apply _ _ _ _ (⟨a,ha⟩ : (Co X M).cycles.dg)

theorem bAtPt_ext {a b : Betti X M}
    (ha : (Betti X M).Deg 0 a) (hb : (Betti X M).Deg 0 b)
    (h : ∀ x, bAtPt x a = bAtPt x b) : a = b := by
  obtain ⟨a,_,da,rfl⟩ := ha.exists_cl
  obtain ⟨b,_,db,rfl⟩ := hb.exists_cl
  exact DG.cl_congr (atPt_ext da db (by simpa using h))

theorem cl_one (X : Type) [TopologicalSpace X] (R : Type) [CommRing R] :
    (Co X R).cl (one X R) (cycle_one ..) = bOne X R := rfl

@[simp] theorem bAtPt_bPull (x : X) (hf : Continuous f) (a : Betti Y M) :
    bAtPt x (bPull hf M a) = bAtPt (f x) a := by
  induction a using DG.H_induction
  simp

@[simp] theorem bAtPt_bCoeff (x : X) (u : M →+ N) (a : Betti X M) :
    bAtPt x (bCoeff X u a) = u (bAtPt x a) := by
  induction a using DG.H_induction
  simp

@[simp] theorem bAtPt_smul (x : X) [Module R M] (r : R) (a : Betti X M) :
    bAtPt x (r • a) = r • bAtPt x a := by
  rw [← bCoeff_scale,bAtPt_bCoeff]
  rfl

@[simp] theorem bAtPt_bCnst (x : X) (m : M) : bAtPt x (bCnst X M m) = m := by simp [← cl_cnst]

@[simp] theorem bAtPt_bOne (x : X) : bAtPt x (bOne X R) = 1 := bAtPt_bCnst ..

@[simp] theorem bAtPt_bCupWith (x : X) (p : M →+ N →+ L) (a : Betti X M) (b : Betti X N) :
    bAtPt x (bCupWith X p a b) = p (bAtPt x a) (bAtPt x b) := by
  induction a using DG.H_induction
  induction b using DG.H_induction
  simp

@[simp] theorem bAtPt_bCup (x : X) (a b : Betti X R) :
    bAtPt x (bCup X R a b) = bAtPt x a * bAtPt x b :=
  bAtPt_bCupWith ..

@[simp] theorem bAtPt_part (x : X) (i) (a : Betti X M) :
    bAtPt x ((Betti X M).part i a) = if i = 0 then bAtPt x a else 0 := by
  induction a using DG.H_induction
  simp

theorem bPull_const (X : Type) [TopologicalSpace X] (y : Y) (a : Betti Y M) :
    bPull (f := fun _ : X => y) continuous_const M a = bCnst X M (bAtPt y a) := by
  induction a using DG.H_induction
  simp [pull_const,cl_cnst]

theorem cnst_injective (X : Type) [TopologicalSpace X] [Nonempty X]
    (M : Type) [AddCommGroup M] :
    Function.Injective (cnst X M) :=
  Function.LeftInverse.injective (atPt_cnst (Classical.ofNonempty : X))

theorem bCnst_injective (X : Type) [TopologicalSpace X] [Nonempty X]
    (M : Type) [AddCommGroup M] :
    Function.Injective (bCnst X M) :=
  Function.LeftInverse.injective (bAtPt_bCnst (Classical.ofNonempty : X))

section Trivial
variable [Subsingleton X]

@[simp] theorem cnst_atPt (x : X) (a : Co X M) :
    cnst X M (atPt x a) = a := by
  rw [← pull_const,pull_congr _ continuous_id M (fun _ => Subsingleton.elim ..),
    pull_id,DG.id_apply]

@[simp] theorem bCnst_bAtPt (x : X) (a : Betti X M) :
    bCnst X M (bAtPt x a) = a := by
  rw [← bPull_const,bPull_congr _ continuous_id M (fun _ => Subsingleton.elim ..),
    bPull_id,DG.id_apply]

end Trivial

instance [IsEmpty X] : Subsingleton (Co X M) :=
  ⟨fun _ _ => sub_eq_zero.mp (forall_zeroNear.mp (isEmptyElim))⟩

instance [IsEmpty X] : Subsingleton (Betti X M) := by
  constructor
  intro a b
  induction a using DG.H_induction
  induction b using DG.H_induction
  exact DG.cl_congr (Subsingleton.elim ..)

theorem cnst_surjective (X : Type) [TopologicalSpace X] [Subsingleton X]
    (M : Type) [AddCommGroup M] :
    Function.Surjective (cnst X M) := by
  intro a
  rcases isEmpty_or_nonempty X with _ | ⟨⟨x⟩⟩
  · exact ⟨0,Subsingleton.elim ..⟩
  · exact ⟨_,cnst_atPt x a⟩

theorem bCnst_surjective (X : Type) [TopologicalSpace X] [Subsingleton X]
    (M : Type) [AddCommGroup M] :
    Function.Surjective (bCnst X M) := by
  intro a
  rcases isEmpty_or_nonempty X with _ | ⟨⟨x⟩⟩
  · exact ⟨0,Subsingleton.elim ..⟩
  · exact ⟨_,bCnst_bAtPt x a⟩

theorem Co_single (X : Type) [TopologicalSpace X] [Subsingleton X]
    (M : Type) [AddCommGroup M] :
    (Co X M).Single 0 :=
  (cnst_surjective X M).forall.mpr (deg_cnst X)

theorem Betti_single (X : Type) [TopologicalSpace X] [Subsingleton X]
    (M : Type) [AddCommGroup M] :
    (Betti X M).Single 0 :=
  (bCnst_surjective X M).forall.mpr (deg_bCnst X)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing
