import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import OAI.CategoryTheory.BigradedDG.Bimodule

/-!
Tensor sums compute cohomology layer by layer. The filtration carries local nilpotence to the total
complex. Graded subcomplexes admit quotient complexes and linear splittings.
-/

/-! Non-canonical sections of cycles used **only** to prove that the canonical assembly map (in
tensor order unchanged) is bijective. -/

namespace OAI.CategoryTheory.BigradedDG

open OAI.Algebra.BigradedComplex
noncomputable section

namespace Cochain
variable (X : Cochain)

/-- Choose linear representatives of ungraded classes. -/
theorem section_raw : ∃ f : X.coh →ₗ[ℂ] X.cycles, ∀ x, X.onto (f x) = x := by
  obtain ⟨f, e⟩ :=
    X.onto.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr
        X.boundaries.mkQ_surjective)
  exact ⟨f, DFunLike.congr_fun e⟩

private def restrictProj (i : Degree) : X.cycles →ₗ[ℂ] X.cycles :=
  (X.cx.proj i).restrict (X.stable_cycles i)

private lemma proj_cl (i) (t : X.cycles) :
    X.onto (restrictProj X i t) = X.coh.cx.proj i (X.onto t) := by

  rfl

def cycleLift : X.coh →ₗ[ℂ] X.cycles :=
  X.coh.cx.sumMaps (fun i => (X.restrictProj i).comp X.section_raw.choose)

lemma cycleLift_spec (x) : X.onto (X.cycleLift x) = x := by
  induction x using X.coh.cx.toGrading.induction with
  | A => simp [*]
  | H i x hx =>
    rw [cycleLift, X.coh.cx.sumMaps_apply hx, LinearMap.comp_apply, X.proj_cl,
      X.section_raw.choose_spec, X.coh.cx.mem_component.mp hx]

def liftQ : Hom X.coh X where
  map := X.cycles.subtype.comp X.cycleLift
  preservesDegree i x h := by
    change ((X.cycleLift x).1 : X) ∈ X.G i
    rw [cycleLift, X.coh.cx.sumMaps_apply h]
    exact X.cx.mem_component.mpr (X.cx.proj_idempotent ..)
  comm x := by
    rw [X.zeroDifferential_d, map_zero]
    exact ((LinearMap.mem_ker).mp (X.cycleLift x).property).symm

lemma liftQ_cycle (x) : X.d (X.liftQ x) = 0 := (X.cycleLift x).property

lemma liftQ_cl (x) : X.cl (X.liftQ x) (X.liftQ_cycle x) = x := X.cycleLift_spec x

lemma acyclic_zero : X.cx.Acyclic ↔ ∀ (x : X.coh), x = 0 := by
  rw [X.ungraded]; constructor
  · intro h x
    exact (X.liftQ_cl x).symm.trans ((X.cl_eq0 _).mpr (h (X.liftQ_cycle x)))
  intro h x hx; exact (X.cl_eq0 hx).mp (h _)

def toCohomology (h : ∀ x, X.d x = 0) : Hom X X.coh where
  map := X.onto.comp ((LinearMap.id : X →ₗ[ℂ] X).codRestrict X.cycles h)
  preservesDegree i x hx := X.cl_G (h x) hx
  comm x := by rw [h,map_zero,X.zeroDifferential_d]

lemma toCohomology_cl (h x) : X.toCohomology h x = X.cl x (h x) := rfl

lemma toCohomology_bijective (h) : Function.Bijective (X.toCohomology h) := by
  refine ⟨fun x y e => ?_, fun x => ?_⟩
  · obtain ⟨u, f⟩ := (X.cl_eq (h x) (h y)).mp e
    exact sub_eq_zero.mp (f.symm.trans (h u))
  obtain ⟨z, d, rfl⟩ := X.surj x; exact ⟨z, rfl⟩

lemma liftQ_quasi : X.liftQ.QuasiIso := by
  have e : (mapH X.liftQ).comp (X.coh.toCohomology X.zeroDifferential_d) = X.coh.id :=
    CochainMap.eq_of_apply_eq (fun x => X.liftQ_cl x)
  apply (quasi_iff_total _).mpr
  have h : Function.Bijective ((mapH X.liftQ).comp (X.coh.toCohomology X.zeroDifferential_d)) := by
    rw [e]; exact Function.bijective_id
  exact (Function.Bijective.of_comp_iff _ (X.coh.toCohomology_bijective _)).mp h

end Cochain

namespace TensorSum
variable {ι : Type} (A B : ι → Cochain)

abbrev tensorSumCohomology := tensorSum (fun i => (A i).coh) (fun i => (B i).coh)

lemma d_eq_zero (x) : (tensorSumCohomology A B).d x = 0 := by
  induction x using induction with
  | zero => simp
  | step => rw [Pairing.deriv]; simp
  | add => simp [*]

/-- Canonical map. -/
def mergeH : Hom (tensorSumCohomology A B) (tensorSum A B).coh := cases (fun i => (wrap A B i).H)

lemma mergeH_wrap (i x y) : mergeH A B ((wrap (fun i => (A i).coh) (fun i => (B i).coh) i).e x y) =
    (wrap A B i).H.e x y := cases_wrap ..

lemma merge_bijective : Function.Bijective (mergeH A B) := by
  let g : Hom (tensorSumCohomology A B) (tensorSum A B) :=
    TensorSum.map id _ _ _ _ (fun i => (A i).liftQ) (fun i => (B i).liftQ)
  let f := (mapH g).comp ((tensorSumCohomology A B).toCohomology (d_eq_zero A B))
  have e : mergeH A B = f := by
    apply CochainMap.eq_of_apply_eq; intro x
    induction x using induction with
    | zero => simp
    | add => simp [*]
    | step i x y =>
      let a := (A i).liftQ x
      let b := (B i).liftQ y
      rw [mergeH_wrap]
      unfold f; rw [CochainMap.comp_apply, Cochain.toCohomology_cl, mapH_cl]
      refine (congrArg₂ (fun z w => (wrap A B i).H.e z w) ((A i).liftQ_cl x).symm
          ((B i).liftQ_cl y).symm).trans ?_
      exact (tensorSum A B).cl_congr (Eq.symm (map_wrap ..))
  rw [e]
  exact (mapH_bijective g (TensorSum.quasi id _ _ A B (fun i => (A i).liftQ)
    (fun i => (B i).liftQ) Function.bijective_id (fun i => (A i).liftQ_quasi)
    (fun i => (B i).liftQ_quasi))).comp ((tensorSumCohomology A B).toCohomology_bijective _)

lemma H_induction (p : (tensorSum A B).coh → Prop)
    (_zero : p 0) (_add : ∀ u v, p u → p v → p (u+v))
    (_pack : ∀ i x y, p ((wrap A B i).H.e x y)) (x) : p x := by
  obtain ⟨w, rfl⟩ := (merge_bijective A B).surjective x
  induction w using induction with
  | zero => rw [CochainMap.map_zero]; exact _zero
  | add a b h k => rw [CochainMap.map_add]; exact _add _ _ h k
  | step => rw [mergeH_wrap]; apply _pack

lemma bindLast_coh {E F : Cochain} {Y : ι → Cochain} (s : ∀ i, Pairing (B i) E (Y i))
    (g : ∀ i, Pairing (A i) (Y i) F)
    (i x y z) : (bindLast s g).H.e ((wrap A B i).H.e x y) z = (g i).H.e x ((s i).H.e y z) := by
  obtain ⟨_, _, rfl⟩ := (A i).surj x
  obtain ⟨_, _, rfl⟩ := (B i).surj y
  obtain ⟨_, _, rfl⟩ := E.surj z
  exact F.cl_congr (bindLast_wrap ..)

end TensorSum

end

end OAI.CategoryTheory.BigradedDG

/-! All modules here over k=ℂ. -/

namespace OAI.CategoryTheory.BigradedDG

open OAI.Algebra.BigradedComplex
noncomputable section

section
variable {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module ℂ M] [Module ℂ N]
  {f : Module.End ℂ M} {g : Module.End ℂ N}

/-- Torsion for the f-operator. -/
def Killed (f : Module.End ℂ M) (x : M) := ∃ n : ℕ, (f^n) x = 0

def LocallyNilpotent (f : Module.End ℂ M) := ∀ x, Killed f x

lemma Killed.zero : Killed f 0 := ⟨0, map_zero _⟩

lemma Killed.add {x y} (h : Killed f x) (k : Killed f y) : Killed f (x+y) := by
  obtain ⟨a, e⟩ := h; obtain ⟨b, w⟩ := k
  use max a b
  rw [map_add, Module.End.pow_map_zero_of_le (le_max_left ..) e,
    Module.End.pow_map_zero_of_le (le_max_right ..) w, add_zero]

lemma commute_pow_of_commute (h : M →ₗ[ℂ] N) (p : ∀ x, g (h x) = h (f x)) (n : ℕ) :
    ∀ x, (g^n) (h x) = h ((f^n) x) := DFunLike.congr_fun
      (Module.End.commute_pow_left_of_commute (g := f) (g₂ := g) (f := h) (LinearMap.ext p) n)

lemma Killed.transfer {x} (e : Killed f x) (h : M →ₗ[ℂ] N) (p : ∀ y, g (h y) = h (f y)) :
    Killed g (h x) := by
  obtain ⟨n, a⟩ := e; exact ⟨n, by rw [commute_pow_of_commute h p, a, map_zero]⟩

end

structure CohomologyOperator (X : Cochain) where
  onC : Module.End ℂ X
  commute : ∀ x, onC (X.d x) = X.d (onC x)
  onCohomology : Module.End ℂ X.coh
  apply_class : ∀ x (p : X.d x = 0), onCohomology (X.cl x p) =
    X.cl (onC x) (by rw [← commute, p, map_zero])

namespace CohomologyOperator
variable {X : Cochain} (p : CohomologyOperator X)

lemma pow_commute (n x) : (p.onC^n) (X.d x) = X.d ((p.onC^n) x) :=
  commute_pow_of_commute X.d p.commute n x

lemma cycle_pow (n) {x} (h : X.d x = 0) : X.d ((p.onC^n) x) = 0 := by
  rw [← p.pow_commute, h, map_zero]

lemma pow_move (n : ℕ) {x} (h : X.d x = 0) :
    (p.onCohomology ^ n) (X.cl x h) = X.cl ((p.onC^n) x) (p.cycle_pow n h) := by
  induction n with
  | zero =>
    apply Eq.trans (b := X.cl x h)
    · rw [pow_zero]; rfl
    exact (X.cl_congr (by rw [pow_zero]; rfl)).symm
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, p.apply_class]
    exact X.cl_congr (by rw [pow_succ']; rfl)

lemma kill_iff : LocallyNilpotent p.onCohomology ↔ ∀ ⦃x⦄, X.d x = 0 →
    ∃ n : ℕ, (p.onC^n) x ∈ LinearMap.range X.d := by
  constructor
  · intro v x hx
    obtain ⟨n, e⟩ := v (X.cl x hx); rw [p.pow_move n hx] at e; exact ⟨n, (X.cl_eq0 _).mp e⟩
  intro v x; obtain ⟨t, ht, rfl⟩ := X.surj x; obtain ⟨n, h⟩ := v ht
  exact ⟨n, (p.pow_move n ht).trans ((X.cl_eq0 _).mpr h)⟩

/-- Pull through a closed second argument. -/
def rightAction {A : Cochain} (q : Pairing X A X) (a : A) (u : A.d a = 0) :
    CohomologyOperator X where
  onC := q.e.flip a
  commute x := by change q.e (X.d x) a = X.d (q.e x a); rw [q.deriv,u,map_zero,add_zero]
  onCohomology := q.H.e.flip (A.cl a u)
  apply_class x p := rfl

end CohomologyOperator

namespace LayerFiltration

variable {X : Cochain} {A : ℕ → Cochain} (B : LayerFiltration A X) (s : CohomologyOperator X)
  (u : ∀ n, CohomologyOperator (A n))

variable (k : ∀ n x, s.onC (B.put n x) = B.put n ((u n).onC x))
include k
lemma onC_below {n x} (t : B.Below n x) : B.Below n (s.onC x) := by
  induction n generalizing x with
  | zero => unfold Below at *; rw [t,map_zero]
  | succ n ih =>
    obtain ⟨a, b, rfl, e⟩ := t; rw [map_add, k]; exact ⟨_, _, rfl, ih e⟩

lemma pow_below {n x} (t : B.Below n x) (m : ℕ) : B.Below n ((s.onC^m) x) := by
  induction m with
  | zero => rwa [pow_zero,Module.End.one_apply]
  | succ _ ih => rw [pow_succ',Module.End.mul_apply]; exact B.onC_below s u k ih

theorem locallyNilpotent_total (e : ∀ x, B.Finite x) (v : ∀ n, LocallyNilpotent
      (u n).onCohomology) :
    LocallyNilpotent s.onCohomology := by
  rw [s.kill_iff]
  intro z hz
  obtain ⟨n, w⟩ := e z
  induction n generalizing z with
  | zero => unfold Below at w; subst z; exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨x, y, rfl, w⟩ := w
    have top := B.top_closed n x y w hz
    obtain ⟨r, t, ht⟩ := (u n).kill_iff.mp (v _) top
    let b := (-1 : ℂ)^n • t
    obtain ⟨q, hq, a⟩ := B.delta n b
    have d : (-1 : ℂ)^n • (A n).d b = ((u n).onC^r) y := by
      unfold b; rw [map_smul, smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul, ht]
    rw [d] at a
    let rest := (s.onC^r) (x+B.put n y) - X.d (B.put n b)
    have small : B.Below n rest := by
      dsimp only [rest]
      rw [map_add (s.onC^r), commute_pow_of_commute (B.put n) (k n) r, a, add_sub_add_right_eq_sub]
      exact B.sub (B.pow_below s u k w _) hq
    have dz : X.d rest = 0 := by
      unfold rest; rw [map_sub, s.cycle_pow r hz, X.dd, sub_zero]
    obtain ⟨l, g, hg⟩ := ih dz small
    rw [show rest = _ - _ from rfl, map_sub] at hg
    refine ⟨l+r, g+(s.onC^l) (B.put n b), ?_⟩
    rw [map_add, ← s.pow_commute, hg, sub_add_cancel, pow_add, Module.End.mul_apply]

end LayerFiltration

namespace DoubleComplex
variable (D : DoubleComplex)

def filtration : LayerFiltration D.lv D.tot where
  put := D.inc
  out := D.get
  take := D.get_same
  drop n m e x := D.get_else m n x e.ne.symm
  base := D.d_base
  succ n x := ⟨D.bd n x, (D.d_succ n x).trans (by rw [map_smul])⟩

lemma filtrationFinite (x) : D.filtration.Finite x := by
  induction x using D.induction with
  | _zero => exact ⟨0,D.filtration.zero_below _⟩
  | _inc => exact ⟨_,D.filtration.put_below ..⟩
  | _add x y hx hy => exact LayerFiltration.Finite.add _ hx hy

namespace EndAct
variable {D} {E : Cochain} (p : EndAct D D E)

theorem nil_end (e : E.coh) (h : ∀ n, LocallyNilpotent ((p.layer n).H.e.flip e)) :
    LocallyNilpotent (p.onTot.H.e.flip e) := by
  obtain ⟨a, k, rfl⟩ := E.surj e
  exact D.filtration.locallyNilpotent_total (CohomologyOperator.rightAction p.onTot a k)
    (fun n => CohomologyOperator.rightAction (p.layer n) a k)
    (fun n x => p.onTot_inc n x a) D.filtrationFinite h

end EndAct
end DoubleComplex

end

end OAI.CategoryTheory.BigradedDG

namespace OAI.CategoryTheory.BigradedDG.Subquotient

open OAI.Algebra.BigradedComplex
noncomputable section

structure Subcomplex (X : Cochain) where
 σ : Submodule ℂ X
 graded : X.cx.IsGraded σ
 d_mem : ∀ {x}, x ∈ σ → X.d x ∈ σ

variable {X Y U V : Cochain}
namespace Subcomplex
variable (P : Subcomplex X)

def S : Cochain where
 V := P.σ
 cx := { X.cx.restrict P.graded with
   d := X.d.restrict (p := P.σ) (q := P.σ) (fun _ h => P.d_mem h)
   d_sq := fun x => Subtype.ext (X.dd x)
   d_mem := fun _ _x h => (X.cx.mem_restrict P.graded).2 (X.cx.d_mem ((X.cx.mem_restrict P.graded).1 h))}

def inclusion : Hom P.S X where
 map := P.σ.subtype
 preservesDegree _ _ h := (X.cx.mem_restrict P.graded).1 h
 comm _ := rfl

lemma inclusion_mem (x) : P.inclusion x ∈ P.σ := x.property

lemma uniq : Function.Injective P.inclusion := fun _ _ h => Subtype.ext h

def Q : Cochain where
 V := X ⧸ P.σ
 cx := { X.cx.quotient P.graded with
   d := P.σ.mapQ P.σ X.d (fun _ h => P.d_mem h)
   d_sq := by
     intro x; obtain ⟨x, rfl⟩ := P.σ.mkQ_surjective x
     exact congrArg P.σ.mkQ (X.dd x) |>.trans (map_zero _)
   d_mem := by
     intro i x h
     obtain ⟨x, hx, rfl⟩ := X.cx.exists_homogeneous_lift P.graded h
     exact X.cx.mk_mem_quotient P.graded (X.cx.d_mem hx)}

def projection : Hom X P.Q where
 map := P.σ.mkQ
 preservesDegree _i _x h := X.cx.mk_mem_quotient P.graded h
 comm _x := rfl

lemma range : Function.Surjective P.projection := P.σ.mkQ_surjective

lemma projection_eq_zero {x} : P.projection x = 0 ↔ x ∈ P.σ := Submodule.Quotient.mk_eq_zero _

private lemma existence_section : ∃ f : P.Q →ₗ[ℂ] X, (∀ x, P.projection (f x) = x) ∧
   (∀ i x, x ∈ P.Q.G i → f x ∈ X.G i) := by
 obtain ⟨f, hf⟩ :=
   P.projection.map.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr P.range)
 refine ⟨P.Q.cx.sumMaps (fun i => (X.cx.proj i).comp f), ?_, ?_⟩
 intro x
 induction x using P.Q.cx.toGrading.induction with
 | A x y h q => rw [map_add,CochainMap.map_add,h,q]
 | H i x hx =>
    rw [P.Q.cx.sumMaps_apply hx, LinearMap.comp_apply, show (P.projection : X → P.Q) =
        P.projection.map from rfl]
    rw [X.cx.map_proj P.Q.cx.toGrading P.projection.map (@fun i x h => P.projection.preservesDegree h), show P.projection.map (f x) = x from DFunLike.congr_fun hf x]; exact P.Q.cx.mem_component.mp hx
 intro i x h; rw [P.Q.cx.sumMaps_apply h]; exact ⟨_, rfl⟩

def liftQ : P.Q →ₗ[ℂ] X := (P.existence_section).choose

@[simp] lemma projection_lift (x) : P.projection (P.liftQ x) = x :=
  P.existence_section.choose_spec.1 x

lemma lift_loc {i x} (h : x ∈ P.Q.G i) : P.liftQ x ∈ X.G i :=
  P.existence_section.choose_spec.2 _ _ h

def retraction : X →ₗ[ℂ] P.S :=
 (LinearMap.id - P.liftQ.comp P.projection.map).codRestrict P.σ (fun x => P.projection_eq_zero.mp <| by change P.projection (x-P.liftQ (P.projection x))=0; simp)

lemma sum_eq_self (x) : P.inclusion (P.retraction x) + P.liftQ (P.projection x) = x :=
  sub_add_cancel x _

lemma retraction_mem {i x} (h : x ∈ X.G i) : P.retraction x ∈ P.S.G i :=
 (X.cx.mem_restrict P.graded).2 ((X.G i).sub_mem h (P.lift_loc (P.projection.preservesDegree h)))

/-- Postcompose a pairing when it always lies in a subchain. -/
lemma split {x} (h : x ∈ P.σ) : P.inclusion (P.retraction x) = x := by
 simpa [P.projection_eq_zero.mpr h] using P.sum_eq_self x

def restrictPair (p : Pairing Y U X) (h : ∀ y u, p.e y u ∈ P.σ) : Pairing Y U P.S where
 e := (LinearMap.llcomp ℂ _ _ _ P.retraction).comp p.e
 deg i j y u hy hu := P.retraction_mem <| p.deg hy hu
 diff i y hy u := by
   apply P.uniq
   change P.inclusion (P.S.d (P.retraction (p.e y u))) = P.inclusion (P.retraction (p.e (Y.d y) u) +
       sign ℂ i • P.retraction (p.e y (U.d u)))
   simp only [CochainMap.map_add, CochainMap.map_smul, P.inclusion.commute_d, P.split (h y u),
       P.split (h y _), P.split (h _ u), p.diff hy]

@[simp] lemma restrictPair_val (p : Pairing Y U X) h y u :
    P.inclusion ((P.restrictPair p h).e y u) = p.e y u := by
  change P.inclusion (P.retraction _) = _
  simpa [show P.projection (p.e y u) = 0 from P.projection_eq_zero.mpr (h y u)] using P.sum_eq_self
    (p.e y u)

/-- Descend a pairing through the *left* argument when it kills the subchain. -/
def descend (p : Pairing X U Y) (h : ∀ x u, p.e (P.inclusion x) u = 0) : Pairing P.Q U Y where
 e := p.e.comp P.liftQ
 deg i j x u hx hu := p.deg (P.lift_loc hx) hu
 diff i x hx u := by
   change Y.d (p.e (P.liftQ x) u) = _
   rw [p.diff (P.lift_loc hx) u]
   suffices hw : p.e ((X.d) (P.liftQ x)) u = p.e (P.liftQ (P.Q.d x)) u by rw [hw]; rfl
   simpa [h, map_add, LinearMap.add_apply, P.projection_lift, P.projection.commute_d] using
     congrArg (fun z => p.e z u) (P.sum_eq_self (X.d (P.liftQ x))) |>.symm

@[simp] lemma descend_projection (p : Pairing X U Y) h x u :
    (P.descend p h).e (P.projection x) u = p.e x u := by
 simpa only [descend, LinearMap.comp_apply, map_add, LinearMap.add_apply, h,
     zero_add] using congrArg (fun z => p.e z u) (P.sum_eq_self x)

def descendR (p : Pairing U X Y) (h : ∀ x u, p.e u (P.inclusion x) = 0) : Pairing U P.Q Y where
 e := (p.e.flip.comp P.liftQ).flip
 deg i j u x hu hx := p.deg hu (P.lift_loc hx)
 diff i u hu x := by
   change Y.d (p.e u (P.liftQ x)) = _
   rw [p.diff hu (P.liftQ x)]
   suffices hw : p.e u (X.d (P.liftQ x)) = p.e u (P.liftQ (P.Q.d x)) by rw [hw]; rfl
   simpa [h, map_add, LinearMap.add_apply, P.projection_lift, P.projection.commute_d] using
     congrArg (fun z => p.e u z) (P.sum_eq_self (X.d (P.liftQ x))) |>.symm

@[simp] lemma descendR_projection (p : Pairing U X Y) h x u :
    (P.descendR p h).e u (P.projection x) = p.e u x := by
 simpa only [descendR, LinearMap.flip_apply, LinearMap.comp_apply, map_add, h,
     zero_add] using congrArg (fun z => p.e u z) (P.sum_eq_self x)

end Subcomplex

end

end OAI.CategoryTheory.BigradedDG.Subquotient

/-! For adjacent levels of arbitrary integers use square-zero extension of d. -/

namespace OAI.CategoryTheory.BigradedDG.Subquotient

open OAI.Algebra.BigradedComplex
noncomputable section

namespace SquareZeroExtension
variable (X Y : Cochain)

def sum : Cochain where
 V := X.V × Y.V
 cx := { X.cx.prod Y.cx.toGrading with
   d := X.d.prodMap Y.d
   d_sq := fun z => by simp [LinearMap.prodMap_apply]
   d_mem := by intro i x h; obtain ⟨h,g⟩:= (Grading.mem_prod ..).1 h; exact (Grading.mem_prod ..).2 ⟨X.cx.d_mem h,Y.cx.d_mem g⟩ }

def left : Hom (sum X Y) X where
 map := LinearMap.fst ..
 preservesDegree _i _x h := ((Grading.mem_prod ..).1 h).1
 comm _x := rfl

def right : Hom (sum X Y) Y where
 map := LinearMap.snd ..
 preservesDegree _i _x h := ((Grading.mem_prod ..).1 h).2
 comm _x := rfl

def liftL : Hom X (sum X Y) where
 map := LinearMap.inl ..
 preservesDegree i x h := (Grading.mem_prod ..).2 ⟨h, Submodule.zero_mem _⟩
 comm x := by change (_,0) = (X.d _,Y.d 0); rw [map_zero]; rfl

def liftR : Hom Y (sum X Y) where
 map := LinearMap.inr ..
 preservesDegree i x h := (Grading.mem_prod ..).2 ⟨Submodule.zero_mem _, h⟩
 comm x := by change (0,_) = (X.d 0,Y.d _); rw [map_zero]; rfl

@[simp] lemma left_liftL (x) : left X Y (liftL X Y x) = x := rfl

@[simp] lemma left_liftR (x) : left X Y (liftR X Y x) = 0 := rfl

@[simp] lemma right_liftR (x) : right X Y (liftR X Y x) = x := rfl

@[simp] lemma right_liftL (x) : right X Y (liftL X Y x) = 0 := rfl

lemma ext_of_projections {x y : sum X Y} (l : left X Y x = left X Y y)
    (r : right X Y x = right X Y y) :
    x = y := Prod.ext l r

lemma sum_eq (x : sum X Y) : x = liftL X Y (left X Y x) + liftR X Y (right X Y x) := by apply ext_of_projections <;> simp
-- Pair to union.
variable {X Y U V : Cochain}

protected def pairInto (p : Pairing X Y U) (q : Pairing X Y V) : Pairing X Y (sum U V) where
 e := LinearMap.mk₂ ℂ (fun (x : X) (y : Y) => liftL U V (p.e x y)+liftR U V (q.e x y))
   (by intros; simp only [map_add, LinearMap.add_apply, CochainMap.map_add]; abel)
   (by intros;simp[smul_add]) (by intros; simp; abel) (by intros; simp[smul_add])
 deg i j x y hx hy := Submodule.add_mem _ ((liftL _ _).preservesDegree (p.deg hx hy)) ((liftR _ _).preservesDegree (q.deg hx hy))
 diff i x hx y := by
   change (sum _ _).d (_ + _) = (_+_)+_•(_+_)
   rw [map_add, ← (liftL _ _).commute_d, ← (liftR _ _).commute_d, p.diff hx y, q.diff hx y]
   simp only [CochainMap.map_add, CochainMap.map_smul, smul_add]
   abel

@[simp] lemma left_pairInto (p : Pairing X Y U) (q : Pairing X Y V) x y :
    left U V ((SquareZeroExtension.pairInto p q).e x y) = p.e x y := by
  simp [SquareZeroExtension.pairInto]

@[simp] lemma right_pairInto (p : Pairing X Y U) (q : Pairing X Y V) x y :
    right U V ((SquareZeroExtension.pairInto p q).e x y) = q.e x y := by
  simp [SquareZeroExtension.pairInto]

protected def plus (p q : Pairing X Y V) : Pairing X Y V where
 e := p.e + q.e
 deg := fun _ _ _ _ hx hy => Submodule.add_mem _ (p.deg hx hy) (q.deg hx hy)
 diff := fun i x hx y => by simp only [LinearMap.add_apply,map_add,p.diff hx y,q.diff hx y,smul_add]; abel

variable {D : Semicategory} (J : Bimodule D D)

def extendedHom (x y) := sum (D.homComplex x y) (J.C x y)
local notation "X(" x "," y ")" => extendedHom J x y
abbrev basePart (x y) : Hom (X(x, y)) (D.homComplex x y) := left _ _

abbrev modulePart (x y) : Hom (X(x, y)) (J.C x y) := right _ _

def compose (a b c) : Pairing (X(b, c)) (X(a, b)) (X(a, c)) :=
 SquareZeroExtension.pairInto (((D.comp a b c).arg₁ (basePart J b c)).arg₂ (basePart J a b))
   (SquareZeroExtension.plus
  (((J.leftAct a b c).arg₁ (basePart J b c)).arg₂ (modulePart J a b))
  (((J.rightAct a b c).arg₁ (modulePart J b c)).arg₂ (basePart J a b)))

@[simp] lemma basePart_compose (a b c f g) :
    basePart J a c ((compose J a b c).e f g) = (D.comp a b c).e (basePart J b c f)
      (basePart J a b g) := by
  unfold compose; exact left_pairInto _ _ f g

@[simp] lemma modulePart_compose (a b c f g) :
    modulePart J a c ((compose J a b c).e f g) = (J.leftAct a b c).e (basePart J b c f)
      (modulePart J a b g) +
   (J.rightAct a b c).e (modulePart J b c f) (basePart J a b g) := by unfold compose; exact right_pairInto _ _ f g

lemma assoc (a b c d f g h) :
    (compose J a c d).e f ((compose J a b c).e g h) = (compose J a b d).e
      ((compose J b c d).e f g) h := by
 apply ext_of_projections
 · change basePart J a d _ = basePart J a d _; simp only [basePart_compose, D.assoc']
 change modulePart J a d _ = modulePart J a d _
 rw [modulePart_compose, modulePart_compose J a b c, modulePart_compose, modulePart_compose J b c d]
 simp only [map_add, LinearMap.add_apply, basePart_compose, J.assocLeft, J.assoc', J.assocRight]
 rw [add_assoc]

/-! Squarezero decomposition lifts. -/

end SquareZeroExtension

end

end OAI.CategoryTheory.BigradedDG.Subquotient
