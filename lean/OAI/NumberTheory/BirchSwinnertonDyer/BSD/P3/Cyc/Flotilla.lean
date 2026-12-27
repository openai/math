module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc.Products
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.WeilDegree
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Quadrature: heterogeneous version

Mixed lists, with coset mass interpretation. Weak approximation
throughout tested on locally constant functions. In y-weight as in
`Sampling`, i.e., both the empirical measure and target include an extra
degree weight compared with the absolute-label, x-weight form.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc
open WeilGroup Common.Hodge
open Filter Topology MeasureTheory

variable {p : Nat.Primes}

namespace Chart
variable (A : Chart p)

instance : CompactSpace A.H := isCompact_iff_compactSpace.mp A.compact
open TopologicalSpace

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc.weil_second : SecondCountableTopology (WeilGroup p) :=
  deck_isClosedEmbedding.isEmbedding.secondCountableTopology

attribute [local instance] weil_second

def prob : Measure A.H := Measure.haarMeasure ⊤

instance : A.prob.IsHaarMeasure := by unfold prob; infer_instance
instance : IsProbabilityMeasure A.prob := ⟨Measure.haarMeasure_self⟩
local instance : SecondCountableTopology ↥A.H :=
  IsInducing.subtypeVal.secondCountableTopology

instance : A.prob.IsMulRightInvariant where
  map_mul_right_eq_self g := by
    let ν := A.prob.map (· * g)
    have h := Measure.isMulLeftInvariant_eq_smul ν A.prob
    have e := congrArg (fun μ : Measure A.H => μ Set.univ) h
    simp [ν, Measure.map_apply (measurable_mul_const g)] at e
    unfold ν at h
    rw [h,← e,one_smul]

def avg (f : WeilGroup p → ℝ) (x : WeilGroup p) :=
  ∫ u, f (x*u.val) ∂A.prob

variable {f : WeilGroup p → ℝ}

lemma avg_test (hf : IsLocallyConstant f) : A.GoodTest (A.avg f) := by
  constructor
  · apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    have ho : IsOpen {z : WeilGroup p × A.H | f (z.1*z.2.val) - f (x*z.2.val) = 0} :=
      ((IsLocallyConstant.sub (hf.comp_continuous (by fun_prop))
        (hf.comp_continuous (by fun_prop))).isClopen_fiber 0).isOpen
    obtain ⟨U,V,hu,_,hx,hv,e⟩ := generalized_tube_lemma
      (isCompact_singleton (x := x)) isCompact_univ ho (by simp [Set.prod_subset_iff])
    filter_upwards [hu.mem_nhds (hx rfl)] with y hy
    exact integral_congr_ae (.of_forall fun u => sub_eq_zero.mp
      (e (a := (y,u)) ⟨hy,hv trivial⟩))
  · intro g hg x
    dsimp [avg]
    simpa [mul_assoc] using integral_mul_left_eq_self (μ := A.prob)
      (fun u : A.H => f (x*u.val)) (⟨g,hg⟩ : A.H)

lemma moment_avg {h : EdgeProfile p} (hh : A.Stable h) (hf : IsLocallyConstant f) :
    moment h (A.avg f) = moment h f := by
  have hr : Continuous (rho h) := (h.loc.div (loc_deg.comp (scale p))).continuous
  simp only [moment,avg,← integral_const_mul]
  rw [integral_integral_swap]
  · have he (u : A.H) : ∫ x, rho h x * f (x*u.val) = ∫ x, rho h x * f x := by
      simpa [hh.rho _ u.property] using integral_right (fun x => rho h x * f x) u.val
    simp [he]
  · exact ((hr.comp continuous_fst).mul (hf.continuous.comp
      (continuous_fst.mul (continuous_subtype_val.comp continuous_snd))))
      |>.integrable_of_hasCompactSupport (.of_support_subset_isCompact (h.compact.prod isCompact_univ)
        (by
          rintro ⟨x,u⟩ he
          refine ⟨fun hx => he ?_,trivial⟩
          simp [rho,hx]))

lemma avg_trace {B : Chart p} (U : Reps A.H B.H) (hf : B.GoodTest f)
    (x : WeilGroup p) :
    Fintype.card U.ι * A.avg f x = ∑ i, f (x * U.elt i) := by
  have eq (u : A.H) : ∑ i, f (x * (u.val * U.elt i)) = ∑ i, f (x * U.elt i) := by
    obtain ⟨π,hπ⟩ := U.perm_err _ u.property
    refine Fintype.sum_equiv π _ _ fun i => ?_
    simpa [mul_assoc] using hf.2 _ (hπ i) (x * U.elt (π i))
  have e := congrArg (fun g : A.H → ℝ => ∫ u, g u ∂A.prob) (funext eq)
  rw [integral_finsetSum,integral_const] at e
  · have e' (i) : ∫ u, f (x * (u.val * U.elt i)) ∂A.prob = A.avg f x :=
      integral_mul_right_eq_self (μ := A.prob) (fun u => f (x*u.val)) ⟨_,U.mem i⟩
    simpa [e'] using e
  · intro i _
    exact (hf.1.continuous.comp (continuous_const.mul
      (continuous_subtype_val.mul continuous_const))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)

lemma avg_sq (hf : IsLocallyConstant f) (x : WeilGroup p) :
    (A.avg f x)^2 ≤ A.avg (fun x => f x ^ 2) x := by
  let a := A.avg f x
  have hc := hf.continuous.comp (continuous_const (y := x) |>.mul
    (continuous_subtype_val (p := (· ∈ A.H))))
  have h : ∫ u, 2 * a * f (x*u.val) - a^2 ∂A.prob ≤ A.avg (fun x => f x ^ 2) x :=
    integral_mono (((hc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _).sub (integrable_const _))
      ((hc.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun u => by simp; nlinarith [sq_nonneg (f (x*u.val) - a)])
  rw [integral_sub, integral_const_mul, integral_const, probReal_univ,one_smul] at h
  · exact le_trans (show a^2 ≤ 2*a*a - a^2 by linarith) h
  · exact (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _
  · exact integrable_const _

end Chart

/-- One quadrature atom; `g` need only be specified modulo `chart.H`. -/
structure Atom (p : Nat.Primes) where
  chart : Chart p
  sh : Bool
  n : ℤ
  g : WeilGroup p

variable {R S : Type*} [CommRing R] [CommRing S]

namespace Atom
variable (a : Atom p)

def wt := a.chart.beta a.n
def factor (D : Axes p R) := a.chart.factor D a.sh a.n a.g

lemma pos : 0 < a.wt := a.chart.beta_pos a.n

def score (f : WeilGroup p → ℝ) := a.chart.avg f a.g * a.wt

def In (s : Set (WeilGroup p)) := ∀ i ∈ a.chart.H, a.g * i ∈ s

lemma in_degrees {d : Finset ℤ} (h : a.g.deg ∈ d) : a.In {g | g.deg ∈ d} := by
  intro i hi
  simp [hi.1,h]

lemma nonneg {f : WeilGroup p → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ a.score f :=
  mul_nonneg (integral_nonneg (fun _ => hf _)) a.pos.le

lemma one {f : WeilGroup p → ℝ} (hf : a.In {g | f g = 1}) : a.score f = a.wt := by
  have e (u : a.chart.H) : f (a.g * u.val) = 1 := hf _ u.property
  simp [score,Chart.avg,e]

end Atom

/-- Possibly heterogeneous sample. -/
abbrev Flotilla (p : Nat.Primes) := Multiset (Atom p)

namespace Flotilla
variable (P Q : Flotilla p)

def score (f : WeilGroup p → ℝ) := ms P (fun a => a.score f)

def product (D : Axes p R) := mp P (fun a => a.factor D)

lemma add_product (D : Axes p R) :
    product (P+Q) D = product P D * product Q D := mp_add ..

lemma map_product (D : Axes p R) (f : R →+* S) :
    f (P.product D) = P.product (D.map f) := by
  simp [product,map_mp,Atom.factor,Chart.map_factor]

def In (s : Set (WeilGroup p)) := ∀ a ∈ P, a.In s

lemma in_mono {s t : Set (WeilGroup p)} (hs : P.In s) (h : s ⊆ t) : P.In t :=
  fun a ha i hi => h (hs a ha i hi)

lemma nil_of_product (D : Axes p R) (hp : IsNilpotent (p : R))
    (hx : IsNilpotent (D.x (AInf.z p))) (he : P.product D = 0) :
    IsNilpotent (D.y (AInf.z p)) := by
  have : IsReduced (R ⧸ nilradical R) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)
  let q := Ideal.Quotient.mk (nilradical R)
  let E := D.map q
  have ep : (p : R ⧸ nilradical R) = 0 := by
    rw [← map_natCast q,Ideal.Quotient.eq_zero_iff_mem]
    exact mem_nilradical.mpr hp
  have hk := (modp_kills E.x ep).mpr (hx.map q)
  let z (a : Atom p) := root a.n a.chart.t
  have fac (a : Atom p) : a.factor E = modp E.y ep (z a) := by
    unfold Atom.factor
    rw [a.chart.factor_eq _ _ ep, sub_eq_self]
    refine (hk.nil ?_).eq_zero
    rw [a.chart.v_hat_root,WithTop.coe_pos]
    exact mul_pos a.pos (scale_pos _)
  have h0 : P.product E = 0 := (P.map_product D q).symm.trans (by rw [he,map_zero])
  rw [product, mp_congr (fun a _ => fac a), ← map_mp] at h0
  have ne : mp P z ≠ 0 := by
    simp [mp,z,Chart.ne]
  apply mem_nilradical.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  exact ((modp_kills E.y ep).mp (Kills.of_nil ne (by simp [h0]))).eq_zero

end Flotilla

variable {ι : Type*}

/-- A weak quadrature for `h`: the chart depth is bounded;
and we test convergence on all locally constant functions
(the atom spreads its measure on the whole coset). -/
structure Teems (l : Filter ι) (P : ι → Flotilla p) (h : EdgeProfile p) : Prop where
  bounded : ∃ A, ∀ᶠ i in l, ∀ a ∈ P i, a.chart ≤ A
  test {f} : IsLocallyConstant f → Tendsto (fun i => (P i).score f) l (𝓝 (moment h f))

variable {l : Filter ι} {P Q : ι → Flotilla p} {h k u : EdgeProfile p}

lemma Teems.comp {κ : Type*} {m : Filter κ} {i : κ → ι} (hp : Teems l P h)
    (hi : Tendsto i m l) : Teems m (fun j => P (i j)) h where
  bounded := hp.bounded.imp (fun _ => hi.eventually)
  test hf := (hp.test hf).comp hi

lemma Teems.add (hp : Teems l P h) (hq : Teems l Q k) (e : ∀ x, u x = h x + k x) :
    Teems l (fun i => P i + Q i) u where
  bounded := by
    obtain ⟨A,hA⟩ := hp.bounded
    obtain ⟨B,hB⟩ := hq.bounded
    obtain ⟨C,ac,bc⟩ := exists_ge_ge A B
    exact ⟨C,(hA.and hB).mono fun _ ⟨p,q⟩ a ha => (Multiset.mem_add.mp ha).elim
      (fun h => (p a h).trans ac) (fun h => (q a h).trans bc)⟩
  test {f} hf := by
    have em : moment u f = moment h f + moment k f := by
      rw [moment,moment,moment,← integral_add (integrable_rho_mul _ hf)
        (integrable_rho_mul _ hf)]
      simp [rho,e,add_div,add_mul]
    simpa [em,Flotilla.score] using (hp.test hf).add (hq.test hf)

namespace Chart
variable (A : Chart p)

def fleet (sh : Bool) (s : Sample p) : Flotilla p :=
  s.labels.map (Atom.mk A sh s.n)

lemma product_fleet (D : Axes p R) (sh s) :
    (A.fleet sh s).product D = A.product D sh s := mp_map ..

lemma score_fleet (sh s f) :
    (A.fleet sh s).score f = A.emp s (A.avg f) := by
  simp [Flotilla.score,fleet,ms_map,Atom.score,Atom.wt,ms_mul_const,emp,mul_comm (ms _ _)]

lemma nil_of_product (D : Axes p R) (sh : Bool) (hp : (p:R) = 0)
    (hx : IsNilpotent (D.x (AInf.z p))) {s} (hs : A.product D sh s = 0) :
    IsNilpotent (D.y (AInf.z p)) :=
  (A.fleet sh s).nil_of_product D (by simp [hp]) hx (by rw [product_fleet,hs])

variable {A}

lemma teems (hh : A.Stable h) (sh : Bool) :
    Teems (A.sampling h) (A.fleet sh) h where
  bounded := ⟨A,.of_forall fun s a ha => by obtain ⟨_,_,rfl⟩ := Multiset.mem_map.mp ha; exact le_rfl⟩
  test hf := by simpa [score_fleet,A.moment_avg hh hf] using A.test h (A.avg_test hf)
lemma fleet_in (hh : A.Stable h) {s : Sample p} (hs : s.On h) (sh : Bool) :
    (A.fleet sh s).In h.support := by
  intro a ha
  obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp ha
  exact fun i hi => (hh.support i hi x).mpr (hs x hx)

end Chart

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc
