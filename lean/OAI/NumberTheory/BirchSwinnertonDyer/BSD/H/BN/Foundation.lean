module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.BN.Arena
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm

/-!
# Physical filtration to completed algebra
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter MeasureTheory
open scoped RealInnerProductSpace Topology

namespace BSD.H.BN

/-- Underlying Banach algebra package (before projections). -/
structure Foundation (K : Type) [NontriviallyNormedField K] where
  X : Type
  [ring : NormedCommRing X]
  [alg : NormedAlgebra K X]
  [one : NormOneClass X]
  [ultra : IsUltrametricDist X]
  [complete : CompleteSpace X]
  pow (x : X) (n : ℕ) : ‖x^n‖ = ‖x‖^n

attribute [instance] Foundation.ring Foundation.alg Foundation.one
  Foundation.ultra Foundation.complete

variable {ι K : Type} [NontriviallyNormedField K] {z : Zoom ι}

structure Filtration (K R : Type) [NontriviallyNormedField K] [CommRing R]
    [Algebra K R] where
  high : ℝ → R → Prop
  mono {a b x} : high b x → a ≤ b → high a x
  closed {x b} : (∀ a < b, high a x) → high b x
  bound x : ∃ b, high b x
  scalar b k : high b (algebraMap K R k) ↔ Deep b k
  add {b x y} : high b x → high b y → high b (x+y)
  neg {b x} : high b x → high b (-x)
  mul {a b x y} : high a x → high b y → high (a+b) (x*y)
  pow {x} (n : ℕ) : n ≠ 0 → ∀ b, high (n*b) (x^n) ↔ high b x


namespace Filtration
open Real

variable {R : Type} [CommRing R] [Algebra K R]
  (p : Filtration K R)

def n (x : R) : ℝ := sInf {t | ∃ b, p.high b x ∧ t = exp (-b)}

lemma n0 (x : R) : 0 ≤ p.n x :=
  le_csInf (by obtain ⟨b,h⟩ := p.bound x; exact ⟨_,_,h,rfl⟩)
    (by rintro _ ⟨_,_,rfl⟩; positivity)

lemma iff (x : R) (b : ℝ) : p.high b x ↔ p.n x ≤ exp (-b) := by
  constructor
  · intro h
    exact csInf_le ⟨0,by rintro _ ⟨_,_,rfl⟩; positivity⟩ ⟨_,h,rfl⟩
  · intro l
    apply p.closed
    intro a ha
    have ne := p.bound x
    obtain ⟨_,⟨_,h,rfl⟩,k⟩ := exists_lt_of_csInf_lt
      (by obtain ⟨_,h⟩ := ne; exact ⟨_,_,h,rfl⟩)
      ((show sInf _ ≤ _ from l).trans_lt (exp_lt_exp.mpr (neg_lt_neg ha)))
    exact p.mono h (neg_lt_neg_iff.mp (exp_lt_exp.mp k)).le

lemma via {x y : ℝ} (y0 : 0 ≤ y)
    (h : ∀ b : ℝ, y ≤ exp (-b) → x ≤ exp (-b)) : x ≤ y := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro z lt
  simpa [exp_log (y0.trans_lt lt)] using h (-log z)
    (by simpa [exp_log (y0.trans_lt lt)] using lt.le)

lemma by_cuts {x y : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y)
    (h : ∀ b : ℝ, x ≤ exp (-b) ↔ y ≤ exp (-b)) : x = y :=
  le_antisymm (via y0 fun b => (h b).mpr) (via x0 fun b => (h b).mp)

lemma nat_scalar (k : K) : p.n (algebraMap K R k) = ‖k‖ :=
  by_cuts (p.n0 _) (norm_nonneg _) fun b => (p.iff _ b).symm.trans (p.scalar _ _)

lemma nz : p.n 0 = 0 := by simpa using p.nat_scalar 0
lemma no : p.n 1 = 1 := by simpa using p.nat_scalar 1

lemma na (x y : R) : p.n (x+y) ≤ max (p.n x) (p.n y) := by
  apply via ((p.n0 _).trans (le_max_left ..))
  intro b
  rw [max_le_iff,←p.iff,←p.iff,←p.iff]
  exact fun h => p.add h.1 h.2

lemma nn (x : R) : p.n (-x) = p.n x := by
  apply by_cuts (p.n0 _) (p.n0 _)
  intro b
  rw [←p.iff,←p.iff]
  exact ⟨fun h => by simpa using p.neg h,p.neg⟩

lemma nm (x y : R) : p.n (x*y) ≤ p.n x * p.n y := by
  have t : Tendsto (fun ε => (p.n x + ε) * (p.n y + ε)) (𝓝[>] (0:ℝ)) (𝓝 (p.n x * p.n y)) := by
    have c : Continuous (fun ε => (p.n x + ε) * (p.n y + ε)) := by fun_prop
    exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa using c.tendsto 0)
  apply ge_of_tendsto t
  filter_upwards [self_mem_nhdsWithin] with ε he
  have h (x : R) : p.n x + ε = exp (- -log (p.n x + ε)) := by
    rw [neg_neg, exp_log (add_pos_of_nonneg_of_pos (p.n0 _) he)]
  rw [h x,h y,←exp_add,←neg_add,←p.iff]
  apply p.mul <;> rw [p.iff,←h] <;> exact le_add_of_nonneg_right (le_of_lt he)

lemma np (x : R) (m : ℕ) : p.n (x^m) = p.n x ^ m := by
  by_cases e : m = 0
  · simp [e,p.no]
  apply by_cuts (p.n0 _) (pow_nonneg (p.n0 _) _)
  intro b
  obtain ⟨a,rfl⟩ : ∃ a : ℝ, b = m*a := ⟨_,(mul_div_cancel₀ b (by positivity)).symm⟩
  rw [← p.iff,p.pow _ e,p.iff,← mul_neg,exp_nat_mul]
  exact (pow_le_pow_iff_left₀ (p.n0 _) (exp_pos _).le e).symm

open UniformSpace

private lemma lift_normed {S : Type} [SeminormedCommRing S] [NormedAlgebra K S]
    (add : ∀ x y : S, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (pow : ∀ x : S, ∀ n : ℕ, ‖x^n‖ = ‖x‖^n)
    (one : ‖(1:S)‖ = 1) :
    ∃ (B : Foundation K) (f : S →ₐ[K] B.X), DenseRange f ∧ ∀ x, ‖f x‖ = ‖x‖ := by
  have u : IsUltrametricDist (Completion S) := by
    apply IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
    intro x y
    induction x,y using Completion.induction_on₂ with
    | hp => exact isClosed_le (by fun_prop) (by fun_prop)
    | ih => simpa only [←Completion.coe_add, Completion.norm_coe] using add _ _
  have o : NormOneClass (Completion S) :=
    ⟨by rw [←Completion.coe_one,Completion.norm_coe]; exact one⟩
  let f : S →ₐ[K] Completion S :=
    { Completion.coeRingHom with commutes' := fun _ => rfl }
  have pp (x : Completion S) (n : ℕ) : ‖x^n‖ = ‖x‖^n := by
    induction x using Completion.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih x =>
      rw [show (x : Completion S)^n = ↑(x^n) from (map_pow f x n).symm,
        Completion.norm_coe,Completion.norm_coe,pow]
  exact ⟨{ X := Completion S, pow := pp },f,Completion.denseRange_coe,Completion.norm_coe⟩

lemma lift :
    ∃ (B : Foundation K) (f : R →ₐ[K] B.X), DenseRange f ∧
      ∀ b x, Deep b (f x) ↔ p.high b x := by
  let k : RingSeminorm R :=
    ⟨⟨p.n,p.nz,fun x y => (p.na x y).trans (max_le (le_add_of_nonneg_right (p.n0 _))
      (le_add_of_nonneg_left (p.n0 _))),p.nn⟩,p.nm⟩
  let : SeminormedCommRing R :=
    { (inferInstance : CommRing R), k.toSeminormedRing with }
  let : NormedAlgebra K R :=
    ⟨fun r x => by
      rw [Algebra.smul_def]
      change p.n _ ≤ ‖r‖ * p.n x
      rw [← p.nat_scalar]
      exact p.nm _ _⟩
  obtain ⟨B,f,d,e⟩ := lift_normed (K := K) (S := R) p.na p.np p.no
  exact ⟨B,f,d,fun b x => by rw [Deep,e,p.iff]; rfl⟩

end Filtration

namespace Focus
variable {A : Arena K z} {c : ι → Base} {α : Type} (F : Focus A c α)

def filtration : Filtration K (Wpoly K α) where
  high := F.High
  mono h l := Filter.Eventually.mono h (fun _ v => Val.lower v l)
  closed := F.high_of_lt
  bound := F.exists_high
  scalar b k := by
    simp only [High,AlgHom.commutes]
    exact ⟨Arena.scalar,fun h => .of_forall fun _ => .scalar h⟩
  add h k := by
    filter_upwards [h,k] with _ h k
    rw [map_add]; exact h.add k
  neg h := by
    filter_upwards [h] with _ h
    rw [map_neg]; exact h.neg
  mul h k := by
    filter_upwards [h,k] with _ h k
    rw [map_mul]; exact h.mul k
  pow {x} n hn b := by
    simp only [High,map_pow]
    obtain ⟨_,l⟩ := F.exists_high x
    exact ⟨fun h => by
      filter_upwards [l,h] with _ k h using h.of_pow hn k.bounded,
      fun h => h.mono fun _ v => v.pow _⟩

structure Stage extends Foundation K where
  den : Word K α → X
  dense : DenseRange den
  deep b t : Deep b (den t) ↔ F.Level b t
  scalar k : den (.const k) = algebraMap K X k
  add t s : den (.add t s) = den t + den s
  mul t s : den (.mul t s) = den t * den s

lemma stage : Nonempty (Stage F) := by
  obtain ⟨B,f,d,h⟩ := F.filtration.lift
  change ∀ b p, Deep b (f p) ↔ F.High b p at h
  have match_poly {p : Wpoly K α} {t}
      (k : ∀ᶠ s in A.gen, F.In s t (F.poly s p)) : f (letter t) = f p := by
    refine Deep.eq fun b => ?_
    rw [← map_sub, h]
    filter_upwards [F.letter_ok t,k] with _ x y
    rw [map_sub]; exact F.uniq x y b
  refine ⟨⟨B,fun t => f (letter t),?_,fun b t => (h _ _).trans (F.high_letter t b),?_,?_,?_⟩⟩
  · apply Dense.mono _ d
    rintro _ ⟨p,rfl⟩
    obtain ⟨_,ok⟩ := F.poly_ok p
    exact ⟨_,match_poly ok⟩
  · intro k
    rw [←f.commutes]
    exact match_poly (.of_forall fun _ => by rw [AlgHom.commutes]; exact Render.scalar _)
  · intro t s
    rw [← map_add]
    apply match_poly
    filter_upwards [F.letter_ok t,F.letter_ok s] with _ v w
    rw [map_add]; exact v.add w
  · intro t s
    rw [← map_mul]
    apply match_poly
    filter_upwards [F.letter_ok t,F.letter_ok s] with _ v w
    rw [map_mul]; exact v.mul w

namespace Stage

variable {F} (D : Stage F)

lemma neg (t : Word K α) : D.den t.neg = -D.den t := by
  simp [Word.neg,Word.smul,D.mul,D.scalar]

lemma sub (t s : Word K α) : D.den (t.sub s) = D.den t - D.den s := by
  simp [Word.sub,D.add,D.neg,sub_eq_add_neg]

lemma render_sub {s : A.State} {t u} {x y} (h : F.In s t x) (k : F.In s u y) :
    F.In s (t.sub u) (x-y) := by
  simpa [Word.sub,Word.neg,Word.smul,sub_eq_add_neg] using h.add ((Render.scalar (-1)).mul k)

omit F in
private lemma extend {X Y : Type} [MetricSpace X] [MetricSpace Y] [CompleteSpace Y]
    {d : α → X} {f : α → Y} (hd : DenseRange d)
    (l : ∀ a b, dist (f a) (f b) ≤ dist (d a) (d b)) :
    ∃ g : X → Y, Continuous g ∧ ∀ a, g (d a) = f a := by
  let := PseudoMetricSpace.induced d inferInstance
  have i := (show Isometry d from fun _ _ => rfl).isUniformInducing
  have lip : LipschitzWith 1 f :=
    .of_dist_le_mul fun a b => (l a b).trans (by simp; exact le_rfl)
  exact ⟨_,(uniformContinuous_uniformly_extend i hd lip.uniformContinuous).continuous,
    uniformly_extend_of_ind i hd lip.uniformContinuous⟩

lemma projection (P : Page) (U : Cell) :
    ∃ g : D.X → D.X, Continuous g ∧ ∀ t, g (D.den t) = D.den (.proj P U t) := by
  apply extend D.dense
  intro t u
  rw [dist_eq_norm,dist_eq_norm]
  refine Deep.norm_le_of_forall (fun b h => ?_) (norm_nonneg _)
  rw [←D.sub,D.deep] at h ⊢
  rw [F.level_iff]
  filter_upwards [F.realized (.proj P U t),F.realized (.proj P U u)]
    with s ⟨x,k⟩ ⟨y,l⟩
  refine ⟨_,render_sub k l,?_⟩
  unfold Focus.In at k l
  rw [Render] at k l
  obtain ⟨_,k,p⟩ := k
  obtain ⟨_,l,q⟩ := l
  exact (p.sub q).val (h s _ (render_sub k l))

end Stage
end Focus

end BSD.H.BN

end OAI.NumberTheory.BirchSwinnertonDyer
