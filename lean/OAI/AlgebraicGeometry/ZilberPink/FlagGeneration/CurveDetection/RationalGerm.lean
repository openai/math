module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.AffineLoops

/-!
# Rational functions valid near x
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

open _root_.Topology Set Filter

variable {X : Type} [TopologicalSpace X]

namespace Arena

variable {A : Arena X}

def Rat (A : Arena X) (f : X → ℂ) : Prop :=
  ∃ p q, ∀ᶠ y in A.near, A.ev y q ≠ 0 ∧ f y = A.ev y p / A.ev y q

namespace Rat
variable {f g : X → ℂ}

lemma congr (h : A.Rat f) (e : f =ᶠ[A.near] g) : A.Rat g := by
  obtain ⟨p,q,h⟩ := h
  exact ⟨p,q,(h.and e).mono fun _ he => ⟨he.1.1,he.2.symm.trans he.1.2⟩⟩

lemma poly (p) : A.Rat (fun y => A.ev y p) := ⟨p,1,by simp⟩

lemma coord (i) : A.Rat (fun y => A.pr y i) :=
  (poly (MvPolynomial.X i)).congr (.of_forall fun _ => MvPolynomial.aeval_X ..)

lemma const (c : ℂ) : A.Rat (fun _ => c) :=
  (poly (MvPolynomial.C c)).congr (.of_forall fun _ => MvPolynomial.aeval_C ..)

lemma cont (h : A.Rat f) : ∀ᶠ y in A.near, ContinuousAt f y := by
  obtain ⟨p,q,h⟩ := h
  filter_upwards [A.eventually_nhds h] with y hy
  exact (((A.continuous_ev p).continuousAt).div (A.continuous_ev q).continuousAt
    hy.self_of_nhds.1).congr (hy.mono fun _ hz => hz.2.symm)

lemma ne (h : A.Rat f) (h0 : f A.x ≠ 0) : ∀ᶠ y in A.near, f y ≠ 0 := by
  obtain ⟨p,q,h⟩ := h
  have w : A.ev A.x p ≠ 0 := fun hp => h0 (by rw [(A.self h).2,hp,zero_div])
  filter_upwards [h,A.away w] with y hy wy
  rw [hy.2]; exact div_ne_zero wy hy.1

lemma inv (h : A.Rat f) (h0 : f A.x ≠ 0) : A.Rat (fun y => (f y)⁻¹) := by
  have n := h.ne h0
  obtain ⟨p,q,h⟩ := h
  refine ⟨q,p,?_⟩
  filter_upwards [n,h] with y ny hy
  exact ⟨fun e => ny (by rw [hy.2,e,zero_div]), by rw [hy.2,inv_div]⟩

lemma add (h : A.Rat f) (k : A.Rat g) : A.Rat (fun y => f y + g y) := by
  obtain ⟨p,q,h⟩ := h
  obtain ⟨r,s,k⟩ := k
  refine ⟨p*s + q*r, q*s, ?_⟩
  filter_upwards [h,k] with y hy ky
  rw [map_mul]
  refine ⟨mul_ne_zero hy.1 ky.1,?_⟩
  rw [hy.2,ky.2,map_add,map_mul,map_mul,div_add_div _ _ hy.1 ky.1]

lemma sub (h : A.Rat f) (k : A.Rat g) : A.Rat (fun y => f y - g y) := by
  obtain ⟨p,q,h⟩ := h
  obtain ⟨r,s,k⟩ := k
  refine ⟨p*s - q*r, q*s, ?_⟩
  filter_upwards [h,k] with y hy ky
  rw [map_mul]
  refine ⟨mul_ne_zero hy.1 ky.1,?_⟩
  rw [hy.2,ky.2,map_sub,map_mul,map_mul,div_sub_div _ _ hy.1 ky.1]

lemma mul (h : A.Rat f) (k : A.Rat g) : A.Rat (fun y => f y * g y) := by
  obtain ⟨p,q,h⟩ := h
  obtain ⟨r,s,k⟩ := k
  refine ⟨p*r, q*s, ?_⟩
  filter_upwards [h,k] with y hy ky
  rw [map_mul]
  refine ⟨mul_ne_zero hy.1 ky.1,?_⟩
  rw [hy.2,ky.2,map_mul,div_mul_div_comm]

lemma div (h : A.Rat f) (k : A.Rat g) (h0 : g A.x ≠ 0) :
    A.Rat (fun y => f y / g y) := by
  simp_rw [div_eq_mul_inv]
  exact h.mul (k.inv h0)

lemma pow (h : A.Rat f) (n : ℕ) : A.Rat (fun y => f y ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact const _
  | succ n ih => simp only [pow_succ]; exact ih.mul h

variable {E : IntermediateField ℚ ℂ} {ι : Type}

lemma aeval {v : X → ι → ℂ} (h : ∀ i, A.Rat (fun y => v y i)) (p : MvPolynomial ι E) :
    A.Rat (fun y => MvPolynomial.aeval (v y) p) := by
  induction p using MvPolynomial.induction_on with
  | C _ => simp only [MvPolynomial.aeval_C]; exact const _
  | add _ _ h k => simp only [map_add]; exact h.add k
  | mul_X _ _ hp => simp only [map_mul,MvPolynomial.aeval_X]; exact hp.mul (h _)

variable [FiniteDimensional ℚ E] [Finite ι]

lemma plain (P : Plain E ι) {s : X → P.H.Pt}
    (h : ∀ i, A.Rat (fun y => P.coord (s y) i)) (a : P.A) :
    A.Rat (fun y => s y a) := by
  induction a using P.induction with
  | base => simp only [Sol.commutes]; exact const _
  | X => exact h _
  | add _ _ ha hb => simp only [map_add]; exact ha.add hb
  | mul _ _ ha hb => simp only [map_mul]; exact ha.mul hb
  | inv =>
    simp only [P.apply_inv]
    exact (aeval h _).inv (P.good_coord _)

lemma through (P : Plain E ι) {v : X → ι → ℂ} (h : ∀ i, A.Rat (fun y => v y i))
    (n : v A.x ∈ P.good) :
    ∃ s : X → P.H.Pt, (∀ a, A.Rat (fun y => s y a)) ∧
      ∀ᶠ y in A.near, P.coord (s y) = v y ∧ ContinuousAt s y := by
  classical
  let s y := if hy : v y ∈ P.good then P.point (v y) hy else P.H.a
  have e : ∀ᶠ y in A.near, P.coord (s y) = v y := by
    filter_upwards [(aeval h _).ne n] with y hy
    change v y ∈ P.good at hy
    rw [show s y = _ from dite_eq_left hy, P.coord_point]
  have r (i) : A.Rat (fun y => P.coord (s y) i) :=
    (h i).congr (e.mono fun y hy => congrFun hy.symm i)
  refine ⟨s,plain P r,e.and ?_⟩
  filter_upwards [eventually_all.mpr (fun i => (r i).cont)] with y hy
  exact P.isOpenEmbedding_coord.isInducing.continuousAt_iff.mpr (continuousAt_pi.mpr hy)
