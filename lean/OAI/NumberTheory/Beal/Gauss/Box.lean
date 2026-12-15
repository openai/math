module

public import OAI.NumberTheory.Beal.Gauss.Core
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.ProductFormula
import OAI.NumberTheory.Beal.Gauss.Limit
import OAI.NumberTheory.Transcendence.Arith.Place.Value
import Mathlib.RingTheory.Algebraic.Integral

/-!
## Compact box of prices

For a bounded range of temperatures, a compact space of good lifts can
accommodate all samples. This uses a small model in `Type`.
-/

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open Filter Topology OAI.NumberTheory.ExtendedRiemannHypothesis Cone OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Tensor

variable {A B K X : Type} [Field A] [Field B] [Field K] [NumberField K]

public structure Box (H : ColdPrice A) (a : Arena A B) where
  Ω : Type
  [top : TopologicalSpace Ω]
  [compact : CompactSpace Ω]
  lab : Ω → PriceAt B
  good (s : Ω) : Good a (lab s)
  upper (s : Ω) {X : Type} [Finite X] (L : Layout Plane X)
      {T : X → A} (hT : ∀ x, IsIntegral ℤ (T x)) :
    (lab s).price.real L (a.emb ∘ T) ≤ H.real L T
  continuous_av (x : B) : Continuous (fun s => (lab s).av x)
  continuous_price {X : Type} [Finite X] (L : Layout Plane X) (T : X → B) :
    Continuous (fun s => (lab s).price.real L T)

attribute [instance] Box.top Box.compact

variable {H : ColdPrice A} {a : Arena A B} {i : K →+* A} {t : ℝ} {v : FinPlace K}

@[expose] public def Box.Covers (b : Box H a) (i : K →+* A) (v : FinPlace K) (t : ℝ) :=
  ∀ p : H.Sample i t v,
    ∃ s : b.Ω, (∀ x, (b.lab s).av (a.emb x) = p.av x) ∧
      ∀ {X : Type} [Finite X] (L : Layout Plane X) (T : X → A),
        (b.lab s).price.real L (a.emb ∘ T) = p.price.real L T

private structure Valid (H : ColdPrice A) (a : Arena A B) (g : B → ℝ)
    (p : PriceAt B) : Prop where
  good : Good a p
  bdd (y : B) : p.av y ≤ g y
  upper {X : Type} [Finite X] (L : Layout Plane X)
    {T : X → A} (hT : ∀ x, IsIntegral ℤ (T x)) :
    p.price.real L (a.emb ∘ T) ≤ H.real L T

private theorem Valid.limit {I : Type} {g : B → ℝ} {p : I → PriceAt B}
    (u : Ultrafilter I) (h : ∀ i, Valid H a g (p i)) :
    ∃ q : PriceAt B, Valid H a g q ∧
      (∀ y, Tendsto (fun i => (p i).av y) u (𝓝 (q.av y))) ∧
      ∀ {X : Type} [Finite X] (L : Layout Plane X) (T : X → B),
        Tendsto (fun i => (p i).price.real L T) u (𝓝 (q.price.real L T)) := by
  have m : Price.Model (u : Filter I) (fun _ => @id B) := by constructor <;> simp
  obtain ⟨v,Q,hv,hQ⟩ := price_limit m (fun y => ⟨_,Eventually.of_forall (fun i => (h i).bdd y)⟩)
    (fun i => (p i).price)
  have gen (r n) : v (a.var r n) = Real.exp (-r) :=
    tendsto_nhds_unique_of_eventuallyEq (hv _) tendsto_const_nhds
      (Eventually.of_forall (fun i => (h i).good.generic r n))
  let q : PriceAt B := ⟨v,Q,fun x hx => ⟨a.var (-Real.log x) 0,
    by rw [gen,neg_neg,Real.exp_log hx]⟩⟩
  obtain ⟨i₀,_⟩ := (u : Filter I).eventually_true.exists
  refine ⟨q, ⟨⟨(h i₀).good.inj,gen,?_⟩,fun y => le_of_tendsto' (hv _) (fun i => (h i).bdd y),?_⟩,
    hv,hQ.real m⟩
  · intro ν X _ _ w L s hs hL T D hD d hd
    exact le_of_tendsto_of_tendsto' ((hQ.real m L _).sub_const _)
      ((hQ.real m L _).add_const _) (fun i => (h i).good.lower w hs hL hD hd)
  · intro X _ L T hT
    exact le_of_tendsto' (hQ.real m L _) (fun i => (h i).upper _ hT)

private abbrev Code (B : Type) :=
  (B → ℝ) × ((n : ℕ) → Layout Plane (Fin n) → (Fin n → B) → ℝ)

private def code (p : PriceAt B) : Code B :=
  (p.av, fun _ => p.price.real)

private def rd [Finite X] (L : Layout Plane X) (T : X → B) (c : Code B) :=
  c.2 _ (L.comap (Finite.equivFin X).symm) (T ∘ (Finite.equivFin X).symm)

private theorem rd_code [Finite X] (L : Layout Plane X) (T : X → B) (p : PriceAt B) :
    rd L T (code p) = p.price.real L T :=
  p.price.real_comap _ _ _

private theorem existsValidBox (H : ColdPrice A) (a : Arena A B) (g : B → ℝ) :
    ∃ b : Box H a, ∀ p, Valid H a g p → ∃ s : b.Ω, code (b.lab s) = code p := by
  let S := code '' {p | Valid H a g p}
  choose lab h he using fun c : S => c.property
  have cpt : CompactSpace S := by
    constructor
    rw [isCompact_iff_ultrafilter_le_nhds]
    intro u _
    obtain ⟨q,hq,hav,hpr⟩ := Valid.limit u h
    refine ⟨⟨code q, ⟨q,hq,rfl⟩⟩,trivial,?_⟩
    rw [nhds_subtype, ← map_le_iff_le_comap]
    refine Tendsto.congr he ?_
    apply Tendsto.prodMk_nhds
    · exact tendsto_pi_nhds.mpr hav
    · exact tendsto_pi_nhds.mpr fun _ => tendsto_pi_nhds.mpr fun L =>
        tendsto_pi_nhds.mpr (hpr L)
  have ccode : Continuous (fun s => code (lab s)) := by simp_rw [he]; fun_prop
  refine ⟨⟨S,lab, fun s => (h s).good, fun s => Valid.upper (h s),
    fun y => (continuous_apply y).comp ccode.fst, ?_⟩, ?_⟩
  · intro X _ L T
    simp_rw [← rd_code]
    exact (show Continuous (rd L T) by unfold rd; fun_prop).comp ccode
  · intro p hp
    exact ⟨⟨code p,⟨p,hp,rfl⟩⟩, he _⟩

private theorem sample_dense [IsAlgClosed A]
    (ht : 0 < t) (p : H.Sample i t v) :
    DenseRange (fun x : Aˣ => Real.log (p.av x)) := by
  obtain ⟨y,hy⟩ := v.place.isNontrivial.exists_abv_gt_one
  let a := i y
  have ha : 1 < p.av a := by rw [p.av_map]; exact Real.one_lt_rpow hy ht
  let b := Real.log (p.av a)
  have sur : Function.Surjective (· * b) :=
    fun x => ⟨_,div_mul_cancel₀ x (Real.log_pos ha).ne'⟩
  apply (sur.denseRange.comp Rat.denseRange_cast
    (continuous_id'.mul continuous_const)).mono
  rintro _ ⟨q,rfl⟩
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq a q.den_pos
  have nz : z ≠ 0 := by
    rintro rfl
    rw [← hz, zero_pow q.den_ne_zero, map_zero] at ha
    exact not_lt_of_ge zero_le_one ha
  refine ⟨Units.mk0 (z ^ q.num) (zpow_ne_zero _ nz), ?_⟩
  change Real.log (p.av (z ^ q.num)) = (q : ℝ) * Real.log (p.av a)
  rw [← hz,map_pow,Real.log_pow,map_zpow₀,Real.log_zpow,Rat.cast_def]
  have : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  field_simp

variable [CharZero A] [Algebra.IsAlgebraic ℚ A]

public theorem denominator (x : A) : ∃ d : ℤ, d ≠ 0 ∧ IsIntegral ℤ ((d : A) * x) := by
  simpa only [zsmul_eq_mul] using
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ A).mpr
      (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x)).exists_integral_multiple

private theorem sample_bdd (H : ColdPrice A) (i : K →+* A) (v : FinPlace K)
    (d : ℝ) (x : A) : ∃ c : ℝ, ∀ t, 0 < t → t ≤ d → ∀ p : H.Sample i t v, p.av x ≤ c := by
  obtain ⟨z,hz,h⟩ := denominator x
  have hpos := v.abv.pos (show (z : K) ≠ 0 by exact_mod_cast hz)
  obtain ⟨c,hc⟩ := (isCompact_Icc (a := (0:ℝ)) (b := d)).bddAbove_image
    (f := fun t => (v.abv z ^ t)⁻¹) (by
      simp_rw [Real.rpow_def_of_pos hpos, ← Real.exp_neg]
      fun_prop)
  refine ⟨c,fun t ht htd p => le_trans ?_ (hc ⟨t,⟨ht.le,htd⟩,rfl⟩)⟩
  have hb := abv_le_one_of_isIntegral p.price.ultra h
  rw [map_mul, ← map_intCast i z, p.av_map] at hb
  dsimp only
  rw [← one_div]
  exact (le_div_iff₀' (Real.rpow_pos_of_pos hpos _)).mpr hb

public theorem exists_box [IsAlgClosed A]
    (he : Extending a) (H : ColdPrice A) (i : K →+* A) (v : FinPlace K) (d : ℝ) :
    ∃ b : Box H a, ∀ t, 0 < t → t ≤ d → b.Covers i v t := by
  choose f hf using sample_bdd H i v d
  obtain ⟨g,hg⟩ := he f
  obtain ⟨b,hb⟩ := existsValidBox H a g
  refine ⟨b,fun t ht htd p => ?_⟩
  obtain ⟨q,hgood,hbdd,hav,hpr⟩ :=
    hg _ p.price (fun x => hf x t ht htd p) (sample_dense ht p)
  have hq : Valid H a g q := by
    refine ⟨hgood,hbdd,?_⟩
    intro X _ L T hT
    rw [hpr]
    rcases eq_or_ne T 0 with rfl | hn
    · simp
    rw [← WithBot.coe_le_coe, ← p.price.val_eq_real _ hn, ← H.val_eq_real _ hn]
    exact p.upper L (fun x => abv_le_one_of_isIntegral p.price.ultra (hT x))
  obtain ⟨s,hs⟩ := hb q hq
  refine ⟨s,fun x => (congrArg (fun c => c.1 (a.emb x)) hs).trans (hav x),?_⟩
  intro X _ L T
  rw [← rd_code,hs,rd_code,hpr]

end OAI.NumberTheory.Beal.Gauss
