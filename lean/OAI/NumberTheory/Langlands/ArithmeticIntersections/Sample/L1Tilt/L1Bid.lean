module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Optimization

/-!
Finite bids, and their uniform closure on all translates of a cut interval.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.L1Tilt

open Filter Topology TimeGroup

variable {R : Arith} {P : PrimePlaces R} {G : Type} [Group G] [TopologicalSpace G]
variable (s : Sample P G) {A : R.Bundle}

def Bid (f : TimeGroup G → A.Cut → ℝ) : Prop :=
  ∃ (v c : ℝ) (J : CutTilt A.Cut), J.Uses (s.Core A) ∧ ∀ z x,
    f z x = v * rk x - (J.refMap (s.act A z)).charge x + c

def dom (a b : A.Cut) (z : TimeGroup G) : Set A.Cut :=
  Set.Icc (s.act A z a) (s.act A z b)

/-- Uniform closure on dom. -/
def Approx (a b : A.Cut) (f : TimeGroup G → A.Cut → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ g, Bid s g ∧ ∀ z, ∀ x ∈ dom s a b z, |f z x - g z x| ≤ ε

variable {s} {f g : TimeGroup G → A.Cut → ℝ} {a b : A.Cut}

lemma Bid.add (hf : Bid s f) (hg : Bid s g) : Bid s (fun z x => f z x + g z x) := by
  obtain ⟨v, c, J, hJ, hf⟩ := hf
  obtain ⟨w, d, K, hK, hg⟩ := hg
  refine ⟨v+w, c+d, J++K, (J.uses_append _ _).mpr ⟨hJ, hK⟩, fun z x => ?_⟩
  beta_reduce
  rw [hf, hg, CutTilt.refMap_append, CutTilt.charge_append]; ring

lemma Bid.zero : Bid s (fun _ (_ : A.Cut) => 0) := by
  exact ⟨0, 0, [], by simp⟩

lemma Bid.sum {ι : Type} (S : Finset ι) {w : ι → TimeGroup G → A.Cut → ℝ}
    (h : ∀ i, Bid s (w i)) : Bid s (fun z x => ∑ i ∈ S, w i z x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (Bid.zero (s := s) (A := A))
  | @insert i S hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

lemma Bid.approx (hf : Bid s f) : Approx s a b f :=
  fun ε hε => ⟨_, hf, fun _ _ _ => by simp [hε.le]⟩

lemma Approx.add (hf : Approx s a b f) (hg : Approx s a b g) :
    Approx s a b (fun z x => f z x + g z x) := by
  intro ε hε
  obtain ⟨u, U, bnd⟩ := hf _ (half_pos hε)
  obtain ⟨v, V, bnd'⟩ := hg _ (half_pos hε)
  refine ⟨_, U.add V, fun z x hx => ?_⟩
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add (bnd z x hx) (bnd' z x hx)).trans_eq (add_halves _))

lemma Bid.covariant (hf : Bid s f) (hs : s.Action) {x} (hx : s.Core A x) (z : TimeGroup G) :
    f z (s.act A z x) = f 1 x := by
  have e (J : CutTilt A.Cut) (h : J.Uses (s.Core A)) z' :
      (J.refMap (s.act A z')).charge (s.act A z' x) = J.charge x := by
    induction J with
    | nil => rfl
    | cons p J ih =>
      rw [CutTilt.uses_cons] at h
      rw [CutTilt.refMap_cons, CutTilt.charge_cons, CutTilt.charge_cons,
        hs.gap_act hx h.1, ih h.2]
  obtain ⟨v, c, J, hJ, h⟩ := hf
  conv_rhs => rw [← hx.act_one]
  rw [h, h, e J hJ, e J hJ, hs.rk_act hx, hs.rk_act hx]

lemma Approx.covariant (hf : Approx s a b f) (hs : s.Action) (ha : s.Core A a) (hb : s.Core A b)
    {x} (hx : s.Core A x) (xm : x ∈ Set.Icc a b) (z : TimeGroup G) :
    f z (s.act A z x) = f 1 x := by
  refine sub_eq_zero.mp (abs_nonpos_iff.mp (le_of_forall_pos_le_add fun ε he => ?_))
  obtain ⟨u, U, bd⟩ := hf _ (half_pos he)
  have h1 := bd 1 x (by rwa [dom, ha.act_one, hb.act_one])
  have hz := bd z _ ⟨(hs.act_le_act ha hx z).mpr xm.1, (hs.act_le_act hx hb z).mpr xm.2⟩
  rw [U.covariant hs hx z] at hz
  rw [zero_add]
  exact (abs_sub_le _ (u 1 x) _).trans ((add_le_add hz
    ((abs_sub_comm _ _).trans_le h1)).trans_eq (add_halves ε))

lemma Bid.continuous (hf : Bid s f) (z : TimeGroup G) : Continuous (f z) := by
  have hc (J : CutTilt A.Cut) : Continuous J.charge := by
    induction J with
    | nil => exact continuous_const
    | cons p J ih =>
      rw [funext (CutTilt.charge_cons J p)]
      exact (continuous_const.mul (continuous_gap.comp
        (continuous_id'.prodMk continuous_const))).add ih
  obtain ⟨v, c, J, _, h⟩ := hf
  rw [funext (h z)]
  exact ((continuous_const.mul continuous_rk).sub (hc _)).add continuous_const

lemma Approx.continuousOn (hf : Approx s a b f) (z : TimeGroup G) :
    ContinuousOn (f z) (dom s a b z) := by
  rw [Metric.continuousOn_iff]
  intro x hx ε he
  obtain ⟨g, hg, bd⟩ := hf (ε/3) (by positivity)
  obtain ⟨δ, hd, hc⟩ := Metric.continuous_iff.mp (hg.continuous z) x (ε/3) (by positivity)
  refine ⟨δ, hd, fun y hy h => ?_⟩
  rw [Real.dist_eq, abs_lt]
  have h' := hc y h
  rw [Real.dist_eq, abs_lt] at h'
  constructor <;> linarith [abs_le.mp (bd z x hx), abs_le.mp (bd z y hy)]

variable [Arith.Coherent R]

lemma Bid.supermod (hf : Bid s f) (z : TimeGroup G) : Supermodular (f z) := by
  obtain ⟨v, c, J, _, h⟩ := hf
  let K := J.refMap (s.act A z)
  intro x y
  have hh := (Degree.flat v + K.charges).supermod x y
  simp only [Degree.add_apply, Degree.flat_apply, CutTilt.charges_apply,
    ← EReal.coe_add, EReal.coe_le_coe_iff, K] at hh
  simp only [h]
  linarith only [hh]

lemma Approx.supermod (hf : Approx s a b f) (z : TimeGroup G) {x y : A.Cut}
    (hx : x ∈ dom s a b z) (hy : y ∈ dom s a b z) :
    f z x + f z y ≤ f z (x ⊔ y) + f z (x ⊓ y) := by
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨g, hg, bd⟩ := hf (ε/4) (by positivity)
  have hi : x ⊓ y ∈ dom s a b z := ⟨le_inf hx.1 hy.1, inf_le_of_left_le hx.2⟩
  have hu : x ⊔ y ∈ dom s a b z := ⟨le_sup_of_le_left hx.1, sup_le hx.2 hy.2⟩
  linarith [hg.supermod z x y, abs_le.mp (bd z x hx), abs_le.mp (bd z y hy),
    abs_le.mp (bd z _ hi), abs_le.mp (bd z _ hu)]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.L1Tilt
