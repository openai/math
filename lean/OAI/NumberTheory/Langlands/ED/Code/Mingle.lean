module

public import OAI.NumberTheory.Langlands.ED.Code.Frame
public import OAI.NumberTheory.Langlands.ED.Code.Cancel
public import OAI.NumberTheory.Langlands.ED.Code.Fay

/-!
# Mixing directions

At integer diagonal widths, use the Fay identity to propagate
matching from two directions to their sum. The extra factor in
the difference direction need not be controlled; we only need its
joint monicity when its parameter is allowed to vary.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Code

open Torsion
open Matrix

open scoped Ac

variable [Division] [TorsionData]
  {n : Type} [Fintype n]
  {C : Ac.{0}} {T : Target C} {A : Diagram n C} {X : C}
  {W : Width n}

/-- A front ratio at a chosen width. -/
structure Front (A : Diagram n C) (b : Mor X (A W)) (d : Width n)
    (f g : (n → P) → K0) (r : Mor X X) : Prop where
  numerator : f ∈ gamma d
  denom : g ∈ gamma d
  eqn :
    b ≫ₐ A.act W (W+d) f = r ≫ₐ b ≫ₐ A.act W (W+d) g

namespace Front

variable {b : Mor X (A W)} {d e : Width n}
  {f f' g g' : (n → P) → K0} {r s : Mor X X}
  (h : IsPencil T Set.univ A)

include h

lemma neg_both (hf : Front A b d f g r) :
    Front A b d (-f) (-g) r where
  numerator := (gamma d).neg_mem hf.numerator
  denom := (gamma d).neg_mem hf.denom
  eqn := by rw [h.act_neg,h.act_neg]; simp [hf.eqn]

lemma sub (hf : Front A b d f g r) (hf' : Front A b d f' g s) :
    Front A b d (f-f') g (r-s) where
  numerator := (gamma d).sub_mem hf.numerator hf'.numerator
  denom := hf.denom
  eqn := by rw [h.act_sub, Mor.seq_sub, hf.eqn, hf'.eqn, Mor.sub_seq]

variable [TorsionLaws]

lemma prod_right (hf : Front A b e f g r) {V} {k} (hk : k ∈ gamma (V-W-e)) :
    b ≫ₐ A.act W V (k*f) = r ≫ₐ b ≫ₐ A.act W V (k*g) := by
  rw [mul_comm, mul_comm k, ← Mor.seq_assoc]
  exact pull_front h hf.numerator hf.denom hk (by rw [Mor.seq_assoc, hf.eqn])

lemma mul (hf : Front A b d f g r) (hf' : Front A b e f' g' s) :
    Front A b (d+e) (f*f') (g*g') (r*s) where
  numerator := gamma_mul hf.numerator hf'.numerator
  denom := gamma_mul hf.denom hf'.denom
  eqn := by
    rw [hf'.prod_right h (by simpa using hf.numerator), mul_comm f,
      hf.prod_right h (by simpa using hf'.denom), mul_comm g', Mor.mul_def, Mor.seq_assoc]

lemma scale [Algebra K0 (Mor X X)] (ht : T.Effective)
    (hs : ∀ c, T.scalar c X = algebraMap K0 _ c)
    (hf : Front A b d f g r) (c : K0) : Front A b d (c • f) g (c • r) where
  numerator := (gamma d).smul_mem c hf.numerator
  denom := hf.denom
  eqn := by
    rw [h.act_smul_left, ← Mor.seq_assoc, ← ht.natural, Mor.seq_assoc, hf.eqn,
      ← Mor.seq_assoc, ht.natural, hs, Algebra.smul_def, Mor.mul_def]

end Front

variable [Phases] [Algebra K0 (Mor X X)]
def jointCoeff (f g : P → Mor X X) (a b s t : P) :=
  (thetaFn (s-t) * thetaFn (a-b))⁻¹ • fayDiff f g a b s t

variable {F : (n → ℤ) → P → Mor X X} {p q : n → ℤ}

omit [Fintype n] in
lemma jointCoeff_shift (h : Coordinates F)
    (hp : p ≠ 0) (hq : q ≠ 0) (hne : p+q ≠ 0)
    (a b) {s t} (hs : thetaFn (s-t) ≠ 0) (ht : thetaFn (-t-t) ≠ 0) :
    jointCoeff (F p) (F q) a b s t =
      jointCoeff (F p) (F q) a b (-t) t * F (p+q) (s+t) := by
  have e := h.add hp hq hne a b s (-t) t
  rw [neg_add_cancel, h.norm hne, one_mul] at e
  have cp (x y) := (h.commute hne hp (s+t) x).mul_right (h.commute hne hq (s+t) y)
  have cd : Commute (F (p+q) (s+t)) (fayDiff (F p) (F q) a b (-t) t) :=
    ((cp ..).mul_right (cp ..)).sub_right ((cp ..).mul_right (cp ..))
  rw [jointCoeff, jointCoeff, smul_mul_assoc, ← cd.eq]
  apply (smul_right_inj ht).mp
  rw [smul_comm, e, ← mul_smul, ← mul_smul, mul_inv, mul_inv,
    mul_right_comm _ _ (thetaFn (s-t)), inv_mul_cancel₀ hs,
    ← mul_assoc, mul_inv_cancel₀ ht]

variable [TorsionLaws] [PhaseLaws]

lemma fayDiff_theta (v w : n → P) (a b s t : P) :
    fayDiff (thetaAlong v) (thetaAlong w) a b s t =
      (thetaFn (s-t)*thetaFn (a-b)) •
        (thetaAlong (v+w) (s+t) * thetaAlong (v-w) (a+b)) := by
  funext x
  simp only [fayDiff, Pi.sub_apply, Pi.mul_apply, thetaAlong, Pi.smul_apply, smul_eq_mul,
    add_dotProduct, sub_dotProduct]
  rw [fay_bar]
  ring

namespace Frame

variable [DecidableEq n]
  {b : ∀ W, Mor X (A W)}
  (h : Frame T A F b)

/-- Theta family matches at the front, at integer diagonal widths. -/
def Good (_ : Frame T A F b) (p : n → ℤ) : Prop :=
  ∀ W ∈ integerDiag n, ∀ t, Front A (b W) (Width.sq (vp p))
    (thetaAlong (vp p) t) (thetaAlong (vp p) 0) (F p t)

lemma joint (hp : h.Good p) (hq : h.Good q)
    (hw : W ∈ integerDiag n)
    {a c s t} (hac : thetaFn (a-c) ≠ 0) (hs : thetaFn (s-t) ≠ 0) :
    Front A (b W) (Width.sq (vp (p+q)) + Width.sq (vp p - vp q))
      (thetaAlong (vp (p+q)) (s+t) * thetaAlong (vp p - vp q) (a+c))
      ((thetaAlong (vp p) 0 * thetaAlong (vp q) 0) *
        (thetaAlong (vp p) 0 * thetaAlong (vp q) 0))
      (jointCoeff (F p) (F q) a c s t) := by
  have pt x y := (hp W hw x).mul h.pencil (hq W hw y)
  rw [vp_add, Width.sq_add_add_sq_sub,
    show Width.sq (vp p) + Width.sq (vp p) + Width.sq (vp q) + Width.sq (vp q)
      = Width.sq (vp p) + Width.sq (vp q) + (Width.sq (vp p) + Width.sq (vp q)) by abel,
    ← inv_smul_smul₀ (mul_ne_zero hs hac) (thetaAlong _ _ * _), ← fayDiff_theta,
    jointCoeff]
  apply Front.scale h.pencil h.hT h.scalar
  unfold fayDiff
  exact Front.sub h.pencil
    (Front.mul h.pencil (pt ..) (pt ..))
    (Front.mul h.pencil (pt ..) (pt ..))

omit [PhaseLaws] in
lemma good_ax [InfiniteLaws] (i : n) : h.Good (axZ i) := by
  intro W hw t
  rw [axZ,vp_single,Int.cast_one]
  refine ⟨thetaAlong_mem ..,thetaAlong_mem ..,?_⟩
  change b W ≫ₐ A.act _ _ (thetaAlong (axes i) t) =
    F (axZ i) t ≫ₐ b W ≫ₐ A.act _ _ (thetaAlong (axes i) 0)
  rw [h.axis W hw, h.axis W hw, h.coords.norm (axZ_ne i), Mor.one_def, Mor.aid_seq]

lemma good_neg (hp : p ≠ 0) (gp : h.Good p) : h.Good (-p) := by
  intro W hw t
  have e s : thetaAlong (-vp p) s = -thetaAlong (vp p) (-s) :=
    funext fun x => by simp [thetaAlong,neg_dotProduct,thetaBar_neg]
  rw [vp_neg, Width.sq_neg, e, e 0, neg_zero, h.coords.neg hp]
  exact (gp W hw _).neg_both h.pencil

variable [Division.Laws] [InfiniteLaws] [PencilExtension.{0}]

lemma good_add (hp : p ≠ 0) (hq : q ≠ 0) (hne : p+q ≠ 0)
    (gp : h.Good p) (gq : h.Good q) : h.Good (p+q) := by
  intro W hw x
  refine ⟨thetaAlong_mem ..,thetaAlong_mem ..,?_⟩
  let V := W + Width.sq (vp (p+q))
  let U := W + (Width.sq (vp (p+q)) + Width.sq (vp p - vp q))
  have e : U-V = Width.sq (vp p - vp q) := by unfold U V; abel
  apply theta_cancel_target h.hT h.pencil e
  intro y
  obtain ⟨a,c,rfl,hac⟩ : ∃ a c, y = a+c ∧ thetaFn (a-c) ≠ 0 := by
    obtain ⟨z,hz⟩ := theta_not_zero_gen.exists
    exact ⟨(y+z)/2, (y-z)/2, by ring, by rw [show (y+z)/2 - (y-z)/2 = z by ring]; exact hz⟩
  obtain ⟨s,t,rfl,hs,ht⟩ :
      ∃ s t, x = s+t ∧ thetaFn (s-t) ≠ 0 ∧ thetaFn (-t-t) ≠ 0 := by
    obtain ⟨z,hz,hxz⟩ :=
      (theta_not_zero_gen.and ((gen_add' x).eventually theta_not_zero_gen)).exists
    refine ⟨x+z/2, -z/2, by ring, ?_, ?_⟩
    · rw [show x+z/2 - -z/2 = x+z by ring]
      exact hxz
    · rw [show -(-z/2) - -z/2 = z by ring]
      exact hz
  have h₁ := (h.joint gp gq hw hac hs).eqn
  have h₀ := (h.joint gp gq hw hac ht).eqn
  rw [neg_add_cancel] at h₀
  have hm z : thetaAlong (vp (p+q)) z ∈ gamma (V-W) := by
    simpa [V] using thetaAlong_mem (vp (p+q)) z
  have hm' : thetaAlong (vp p - vp q) (a+c) ∈ gamma (U-V) := by
    rw [e]; exact thetaAlong_mem ..
  rw [Mor.seq_assoc, Mor.seq_assoc, Mor.seq_assoc,
    ← h.pencil.act_mul (hm _) hm', ← h.pencil.act_mul (hm _) hm', h₁, h₀,
    jointCoeff_shift h.coords hp hq hne a c hs ht, Mor.mul_def, Mor.seq_assoc]

lemma good (hp : p ≠ 0) : h.Good p := by
  let S : AddSubgroup (n → ℤ) := {
    carrier := {p | p ≠ 0 → h.Good p}
    zero_mem' := fun hz => (hz rfl).elim
    add_mem' := by
      intro p q gp gq he
      by_cases hp : p = 0
      · subst p
        rw [zero_add] at he ⊢
        exact gq he
      by_cases hq : q = 0
      · subst q
        rw [add_zero] at he ⊢
        exact gp he
      exact h.good_add hp hq he (gp hp) (gq hq)
    neg_mem' := by
      intro p gp hp
      exact h.good_neg (neg_ne_zero.mp hp) (gp (neg_ne_zero.mp hp))
  }
  have ax i : axZ i ∈ S := fun _ => h.good_ax i
  have mem : p ∈ S := by
    rw [show p = ∑ i, p i • axZ i from funext fun i => by simp [axZ, Pi.single_apply]]
    exact S.sum_mem fun i _ => S.zsmul_mem (ax i) (p i)
  exact mem hp

include h in
lemma propagate [CoreAPI.{0}] (hp : p ≠ 0) (t : P) :
    ∃ g, A.Natural A Set.univ g ∧
      (∀ W ∈ integerDiag n, b W ≫ₐ g W = F p t ≫ₐ b W) ∧
      (∀ W, g W ≫ₐ A.act W (W+Width.sq (vp p)) (thetaAlong (vp p) 0)
        = A.act W (W+Width.sq (vp p)) (thetaAlong (vp p) t)) := by
  obtain ⟨g,hg,e⟩ := h.lift hp t
  let d := Width.sq (vp p)
  let B := A.twist d
  have pen : IsPencil T Set.univ B := PencilExtension.twist h.hT h.pencil h.pencil.domain
    (fun _ _ => Set.mem_univ _)
  let θ u W := A.act W (W+d) (thetaAlong (vp p) u)
  have nat u : A.Natural B Set.univ (θ u) := by
    intro W V _ _ a
    let a' := Division.tensor a (Division.id d)
    have he : arEval a' = arEval a := by
      rw [show arEval a' = _ from TorsionLaws.eval_tensor a _, TorsionLaws.eval_id,mul_one]
    change A.map a ≫ₐ A.act _ _ _ = A.act _ _ _ ≫ₐ A.map a'
    have hm X : thetaAlong (vp p) u ∈ gamma (X+d-X) := by
      rw [add_sub_cancel_left]
      exact thetaAlong_mem ..
    rw [← A.act_arEval, ← A.act_arEval (a := a'), ← h.pencil.act_mul (arEval_mem _) (hm V),
      ← h.pencil.act_mul (hm W) (arEval_mem _), he, mul_comm]
  have rhs : A.Natural B Set.univ (fun W => g W ≫ₐ θ 0 W) := by
    intro W V hw hv a
    rw [← Mor.seq_assoc, hg hw hv, Mor.seq_assoc, nat 0 hw hv, Mor.seq_assoc]
  refine ⟨g,hg,e,fun W => (CoreAPI.extend h.hT).faithful h.pencil pen rhs (nat t) ?_
    W (Set.mem_univ _)⟩
  intro V hv
  change g V ≫ₐ A.act _ _ _ = A.act _ _ _
  apply (h.iso V hv).cancel_left.mp
  rw [← Mor.seq_assoc,e V hv,Mor.seq_assoc]
  exact (h.good hp V hv t).eqn.symm

lemma matches_axes_and_beyond [CoreAPI.{0}] (hp : p ≠ 0) :
    Matches A (h.iso 0 zero_int).iso (vp p) (F p) := by
  choose g hg e eqn using h.propagate hp
  have iso : Denominators A (vp p) := by
    intro W
    apply theta_factors_iso h.hT h.pencil (add_sub_cancel_left ..)
    · intro t
      rw [← eqn]
      exact ⟨_, (hg t (Set.mem_univ _) (Set.mem_univ _) _).symm⟩
    · exact fun t => ⟨_, (eqn t W).symm⟩
  refine ⟨iso, fun t => ?_⟩
  have : ratio A (vp p) t 0 = g t 0 :=
    (iso 0).cancel_right.mp ((ratio_comp iso t (add_sub_cancel_left ..)).trans
      (eqn t 0).symm)
  rw [this]
  exact e t 0 zero_int

end Frame

end OAI.NumberTheory.Langlands.ED.Code
