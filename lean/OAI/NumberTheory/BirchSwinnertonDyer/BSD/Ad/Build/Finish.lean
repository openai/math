module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Target
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Build.Sharp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RecordPrice
import Mathlib.Probability.Distributions.Gaussian.Fernique
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Global
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift.Lattice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical

/-! Globalization of archimedean prices by ultralimit. -/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Flat BSD.H _root_.Filter Filter Topology
open scoped BigOperators

namespace BSD.Ad.Build

variable {E K L Ω : Type} [Field K] [NumberField K] [Places K]
  [Field L] [NumberField L] [Places L]

omit [Places K] [Places L] in
lemma avg_comp (α : K →+* L) (v : (K →+* ℂ) → ℝ) :
    (𝔼 σ, v (RingHom.comp σ α)) = 𝔼 σ, v σ := by
  classical
  let := α.toAlgebra
  have card (σ : K →+* ℂ) :
      Finset.card {w | RingHom.comp w α = σ} = Module.finrank K L := by
    let := σ.toAlgebra
    rw [← Fintype.card_subtype, ← AlgHom.card K L ℂ]
    refine Fintype.card_congr {
      toFun := fun w => { w.val with commutes' := DFunLike.congr_fun w.property }
      invFun := fun w => ⟨w.toRingHom, RingHom.ext w.commutes⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
    }
  simp only [Fintype.expect_eq_sum_div_card, NumberField.Embeddings.card]
  rw [← Finset.sum_fiberwise', ← Module.finrank_mul_finrank ℚ K L]
  simp only [Finset.sum_const, card,nsmul_eq_mul,← Finset.mul_sum,Nat.cast_mul]
  rw [mul_comm, mul_div_mul_right _ _ (by exact_mod_cast Module.finrank_pos.ne')]

lemma Clears.map {t : Ten E K} {B} (h : Clears t B) (α : K →+* L) :
    Clears (t.mapCoeff α) B := by
  obtain ⟨C,h⟩ := h
  refine ⟨C, fun n => ?_⟩
  obtain ⟨a,ha,test,bnd⟩ := h n
  refine ⟨α a, by simpa, ?_,fun w => bnd (w.comp α)⟩
  rw [← map_bulk]
  exact ⟨by simp [test.nz],fun v i => (Lift.integral_finite _).mp
    (((Lift.integral_finite _).mpr (fun v => test.basic v i)).map α.toIntAlgHom) v⟩

lemma clears {t : Ten E K} (ht : t.NZ)
    {a : FPlace K → ℝ} (ha : (Function.support a).Finite)
    (hb : ∀ v i, FPlace.abs v (t.val i) ≤ Real.exp (a v)) :
    Clears t (∑ᶠ v, wf v * a v) := by
  let s := ha.toFinset
  have off v (hv : v ∉ s) : a v = 0 := by simpa [s] using hv
  rw [finsum_eq_sum_of_support_subset _ (s := s) (fun v h => by
    by_contra e; exact h (by simp [off v e]))]
  let B := ∑ v ∈ s, wf v * a v
  obtain ⟨c,h⟩ := Lift.multiplier s
  refine ⟨c+1,fun n => ?_⟩
  obtain ⟨x,hx,u,v,w⟩ := h (fun v => -(a v * n)) (fun _ => n*B+(c+1)) (by
    rw [arch_const]
    simp only [mul_neg, ← mul_assoc, Finset.sum_neg_distrib, ← Finset.sum_mul]
    unfold B; linarith only)
  refine ⟨x,hx,⟨nz_smul hx (by simp [ht]), fun z i => ?_⟩,fun σ => ?_⟩
  · have p : z.abs ((t^n).val i) ≤ Real.exp (a z * n) := by
      rw [Ten.pow_val,map_prod,mul_comm,Real.exp_nat_mul]
      exact (Finset.prod_le_prod₀ (fun _ _ => z.abs.nonneg _) (fun _ _ => hb z _)).trans_eq (by simp)
    have q : z.abs x ≤ Real.exp (-(a z * n)) := by
      by_cases hz : z ∈ s
      · exact u z hz
      simpa [off z hz] using v z hz
    change z.abs (x * _) ≤ _
    rw [map_mul]
    exact (mul_le_mul q p (z.abs.nonneg _) (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add]; simp)
  · have e : (residence σ).toInfinite = NumberField.InfinitePlace.mk σ :=
      IPlace.equivInfinite.apply_symm_apply _
    have := w (residence σ)
    rw [Lift.logs,IPlace.abs_apply,IPlace.norm_eq,e] at this
    exact this

variable [NormedAddCommGroup E] [Field Ω]

section
variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

lemma gw [MeasurableSpace E] [BorelSpace E]
    (s : Finset E) (x y z : E) (hs : (s : Set E) ⊆ convexHull ℝ {x,y,z}) :
    gwidth s ≤ semi x y z := by
  classical
  rcases s.eq_empty_or_nonempty with rfl|hne
  · rw [gwidth,_root_.dite_eq_right (by simp),semi]
    positivity
  let t : Finset E := {x,y,z}
  have ht : t.Nonempty := by simp [t]
  rw [← show gwidth t = semi x y z by
    unfold t semi; rw [gwidth_three,dist_comm z x]; ring,
    gwidth_eq,gwidth_eq,_root_.dite_eq_left hne,_root_.dite_eq_left ht]
  have int0 (u : E) : Integrable (fun q => ⟪u,q⟫) (stdGaussian E) :=
    (innerSL ℝ u).integrable_comp IsGaussian.integrable_id
  have ints (a : Finset E) (h : a.Nonempty) :
      Integrable (fun q => a.sup' h (⟪·,q⟫)) (stdGaussian E) := by
    induction h using Finset.Nonempty.cons_induction with
    | singleton => simp; exact int0 _
    | cons i a _ h ih =>
      simp only [Finset.sup'_cons h]; exact (int0 _).sup ih
  refine mul_le_mul_of_nonneg_left (integral_mono (ints _ _) (ints _ _) (fun q =>
    Finset.sup'_le _ _ (fun u hu => ?_))) (by positivity)
  exact convexHull_min (fun u (h : u ∈ ({x,y,z} : Set E)) =>
      Finset.le_sup' (s := t) (⟪·,q⟫) (by simpa [t] using h))
    (convex_halfSpace_le ((innerₗ E).flip q).isLinear _) (hs hu)

lemma anchor (hi : ∃ i : K, i ^ 2 = -1) : Nonempty (Anchor E K) := by
  let := borel E
  have : BorelSpace E := ⟨rfl⟩
  obtain ⟨H,triv,real,shift,-,global⟩ := exists_flat_global E K
  refine ⟨H,triv,real,shift,fun s x y z h => ?_,global,(denseRange_complex · hi)⟩
  rw [H.width_eq real (TF.large_of_triv triv)]
  exact gw s x y z h

end

structure Depot (E Ω : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [Field Ω] where
  field : Type
  [fld : Field field]
  [nf : NumberField field]
  [pl : Places field]
  ι : field →+* Ω
  base : Anchor E field

attribute [local instance] Depot.fld Depot.nf Depot.pl

section
variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [CharZero Ω] [Algebra.IsAlgebraic ℚ Ω]

lemma depot_ultra (hi : ∃ i : Ω, i ^ 2 = -1) :
    ∃ u : Ultrafilter (Depot E Ω), ∀ x : Ω, ∀ᶠ d in (u : Filter (Depot E Ω)), x ∈ Set.range d.ι := by
  classical
  obtain ⟨i,hi⟩ := hi
  have cover (s : Finset Ω) : ∃ d : Depot E Ω, (s : Set Ω) ⊆ Set.range d.ι := by
    let f := IntermediateField.adjoin ℚ (↑(insert i s) : Set Ω)
    have incl := IntermediateField.subset_adjoin ℚ (↑(insert i s) : Set Ω)
    have : FiniteDimensional ℚ f :=
      IntermediateField.finiteDimensional_adjoin (fun _ _ => Algebra.IsIntegral.isIntegral _)
    have : NumberField f := .mk
    obtain ⟨base⟩ := anchor (E := E) (K := f) ⟨⟨i,incl (by simp)⟩,Subtype.ext hi⟩
    exact ⟨⟨f,f.val.toRingHom,base⟩,fun x hx =>
      ⟨⟨x,incl (Finset.mem_insert_of_mem hx)⟩,rfl⟩⟩
  choose d cover using cover
  refine ⟨(Ultrafilter.of atTop).map d,fun x =>
    Ultrafilter.of_le (atTop (α := Finset Ω)) ?_⟩
  exact (eventually_ge_atTop {x}).mono (fun s h => cover s (h (by simp)))

end

variable [NormedSpace ℝ E]

namespace Depot
variable (d : Depot E Ω)

abbrev H := d.base.H

def eval (t : Ten E Ω) := d.H (t.mapCoeff (Function.invFun d.ι))

lemma eval_map (t : Ten E d.field) : d.eval (t.mapCoeff d.ι) = d.H t :=
  congrArg d.H (congrArg t.tensor (funext fun _ =>
    Function.leftInverse_invFun d.ι.injective _))

lemma val (x) : d.H.logVal x ≤ 0 := by
  rw [d.base.triv]; by_cases h : x = 0
  · simp [h]
  rw [LogVal.trivial_of_ne h]

lemma width (s) : d.H.width s ≤ ∑ q ∈ s, dist 0 q := by
  exact (d.H.width_le_sum s 0).trans_eq (Finset.sum_congr rfl (fun _ _ => d.base.real ..))

lemma bdd (t : Ten E Ω) : d.eval t ≤
    0 + ↑((∑ q ∈ t.support, dist 0 q) * Real.log (Nat.card t.I)) :=
  (d.H.entry_bound _ t.on_support (fun _ => d.val _)).trans
    (add_le_add le_rfl (WithBot.coe_le_coe.mpr
      (mul_le_mul_of_nonneg_right (d.width _) (log_card_nonneg _))))

end Depot

structure Cover (E Ω : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [Field Ω] where
  u : Ultrafilter (Depot E Ω)
  cov x : ∀ᶠ d in (u : Filter (Depot E Ω)), x ∈ Set.range d.ι

namespace Cover
variable (c : Cover E Ω)

abbrev filter : Filter (Depot E Ω) := ↑c.u

lemma lift {I : Type} [Finite I] (x : I → Ω) :
    ∀ᶠ d in c.filter, ∃ y, d.ι ∘ y = x := by
  filter_upwards [eventually_all.mpr (fun i => c.cov (x i))] with d h
  exact ⟨Function.invFun d.ι ∘ x, funext fun i => Function.invFun_eq (h i)⟩

lemma lift_t (t : Ten E Ω) : ∀ᶠ d in c.filter, ∃ v : Ten E d.field, v.mapCoeff d.ι = t := by
  filter_upwards [c.lift t.val] with d h
  obtain ⟨y,h⟩ := h
  exact ⟨t.tensor y,congrArg t.tensor h⟩

lemma lift_k {b a : Box E} (k : Ker b a Ω) :
    ∀ᶠ d in c.filter, ∃ v : Ker b a d.field, v.map d.ι = k := by
  filter_upwards [c.lift (Function.uncurry k.val)] with d h
  obtain ⟨y,h⟩ := h
  have e (p) : d.ι (y p) = k.val p.1 p.2 := congrFun h p
  refine ⟨⟨Function.curry y,?_⟩, ?_⟩
  · intro s x z
    apply d.ι.injective
    simpa only [Function.curry, map_mul,e] using k.sep s x z
  · ext; exact e _

lemma lim (t : Ten E Ω) : ∃ x, Tendsto (fun d => d.eval t) c.filter (𝓝 x) := by
  obtain ⟨x,-,hx⟩ := isCompact_iff_ultrafilter_le_nhds.mp
    (isCompact_Icc (a := (⊥ : WithBot ℝ)))
    (c.u.map fun d => Depot.eval d t)
    (le_principal_iff.mpr (show ∀ᶠ d in c.filter, _ ≤ d.eval t ∧ d.eval t ≤ _ from
      Eventually.of_forall fun d => ⟨bot_le,d.bdd t⟩))
  exact ⟨x,hx⟩

lemma eval_of (d : Depot E Ω) (b : Box E) (x : b.I → d.field) :
    d.eval (b.tensor (d.ι ∘ x)) = d.H (b.tensor x) := d.eval_map (b.tensor x)

def H : TF E Ω where
  toFun t := (c.lim t).choose
  logVal := LogVal.trivial Ω
  ne_bot_iff t := by
    constructor
    · contrapose!
      intro h
      apply tendsto_nhds_unique (c.lim t).choose_spec (tendsto_const_nhds.congr' ?_)
      filter_upwards [c.lift_t t] with d hd
      obtain ⟨t,rfl⟩ := hd
      rw [d.eval_map]; exact ((d.H.eq_bot_iff _).mpr (by simpa using h)).symm
    · intro h
      refine ne_bot_of_le_ne_bot (show (0 : WithBot ℝ) ≠ ⊥ by simp)
        (ge_of_tendsto (c.lim t).choose_spec ?_)
      filter_upwards [c.lift_t t] with d hd
      obtain ⟨t,rfl⟩ := hd
      rw [d.eval_map]; exact d.base.triv.nonneg (by simpa using h)
  scalar x := by
    apply tendsto_nhds_unique (c.lim _).choose_spec (tendsto_const_nhds.congr' ?_)
    filter_upwards [c.cov x] with d hd
    obtain ⟨x,rfl⟩ := hd
    change _ = d.eval ((Ten.scalar x).mapCoeff d.ι)
    rw [d.eval_map,TF.scalar,d.base.triv]
    classical simp [LogVal.trivial]
  mul t u := by
    apply tendsto_nhds_unique (c.lim _).choose_spec
      (((c.lim _).choose_spec.add (c.lim _).choose_spec).congr' ?_)
    filter_upwards [c.lift_t t, c.lift_t u] with d a b
    obtain ⟨t,rfl⟩ := a; obtain ⟨u,rfl⟩ := b
    rw [← Ten.mapCoeff_mul,d.eval_map,d.eval_map,d.eval_map,TF.mul]
  act_le {b a} k _ x := by
    apply le_of_tendsto_of_tendsto (c.lim _).choose_spec (c.lim _).choose_spec
    filter_upwards [c.lift_k k,c.lift x] with d hk hx
    obtain ⟨k,rfl⟩ := hk; obtain ⟨x,rfl⟩ := hx
    rw [show (k.map d.ι).act (d.ι ∘ x) = d.ι ∘ k.act x from funext (k.map_act _ _),
      eval_of,eval_of]
    exact d.H.act_le k (fun _ _ => d.val _) x
  add_bound s := by
    refine ⟨(∑ q ∈ s, dist 0 q) * Real.log 2, fun b hb x y =>
      le_of_tendsto_of_tendsto (c.lim _).choose_spec
      (((c.lim _).choose_spec.max (c.lim _).choose_spec).add tendsto_const_nhds) ?_⟩
    filter_upwards [c.lift x,c.lift y] with d hx hy
    obtain ⟨x,rfl⟩ := hx; obtain ⟨y,rfl⟩ := hy
    rw [show d.ι ∘ x + d.ι ∘ y = d.ι ∘ (x+y) from funext fun i => (map_add ..).symm,eval_of,eval_of,eval_of]
    exact (d.H.add_le hb ..).trans (add_le_add le_rfl (WithBot.coe_le_coe.mpr
      (mul_le_mul_of_nonneg_right (d.width _) log_two_pos.le)))

lemma tends (t : Ten E Ω) :
    Tendsto (fun d => d.eval t) c.filter (𝓝 (c.H t)) :=
  (c.lim t).choose_spec

def score (t : Ten E Ω) (d : Depot E Ω) := (d.eval t).unbotD 0

lemma score_map (d : Depot E Ω) (t : Ten E d.field) :
    score (t.mapCoeff d.ι) d = d.H.real t := by rw [score,d.eval_map]; rfl

lemma tends_score {t : Ten E Ω} (h : t.NZ) :
    Tendsto (score t) c.filter (𝓝 (c.H.real t)) :=
  ((WithBot.continuousOn_unbotD 0).continuousAt
    (isOpen_ne_fun continuous_id continuous_const |>.mem_nhds
      ((c.H.ne_bot_iff _).mpr h))).tendsto.comp (c.tends t)

lemma real : c.H.Realizes := by
  intro x y
  refine tendsto_nhds_unique ((c.tends_score (Ten.wire_nz x y Bool)).div_const _) ?_
  apply tendsto_const_nhds.congr'
  refine Eventually.of_forall fun d => ?_
  dsimp only
  rw [← Ten.mapCoeff_wire d.ι,score_map]
  exact (d.base.real x y).symm

variable {lam : ℝ}

lemma fits (Ps : Depot E Ω → Price E lam) (ρs : Depot E Ω → Ω →+* ℂ)
    (h : ∀ᶠ d in c.filter, (Ps d).Fits d.H ((ρs d).comp d.ι))
    {ρ : Ω →+* ℂ} (st : ∀ x, ∀ᶠ d in c.filter, ρs d x = ρ x) :
    ∃ P, Tendsto Ps c.filter (𝓝 P) ∧ P.Fits c.H ρ := by
  let P := (c.u.map Ps).lim
  have ht : Tendsto Ps c.filter (𝓝 P) := (c.u.map Ps).le_nhds_lim
  refine ⟨P,ht,Price.isClosed_sharp.mem_of_tendsto ht (h.mono fun _ h => h.sharp), ?_⟩
  intro a b _ M x
  refine le_of_tendsto_of_tendsto (Price.tendsto_iff.mp ht _)
    (((Price.tendsto_iff.mp ht _).add (c.tends _)).add tendsto_const_nhds) ?_
  filter_upwards [h, c.lift (Ten.choi a b M).val,
    eventually_all.mpr (fun j => eventually_all.mpr (fun i => st (M j i)))] with d h lift he
  obtain ⟨y,hy⟩ := lift
  let N := Matrix.of fun j i => y (j,i)
  have e : M.map ρ = N.map ((ρs d).comp d.ι) :=
    Matrix.ext fun j i => (he j i).symm.trans (congrArg (ρs d) (congrFun hy (j,i)).symm)
  rw [e, show Ten.choi a b M = (Ten.choi a b N).mapCoeff d.ι from
    congrArg (a.prod b).tensor hy.symm, d.eval_map]
  exact h.inherits a b N x

lemma exists_fit (hl : 0 < lam) (ρ : Ω →+* ℂ) : ∃ P : Price E lam, P.Fits c.H ρ := by
  choose Ps h using fun d : Depot E Ω => d.base.exists_fit hl (ρ.comp d.ι)
  obtain ⟨P,-,fit⟩ := c.fits Ps (fun _ => ρ) (Eventually.of_forall h) (ρ := ρ)
    (fun _ => Eventually.of_forall fun _ => rfl)
  exact ⟨P,fit⟩

variable [CharZero Ω] [Algebra.IsAlgebraic ℚ Ω]

omit [NumberField K] [Places K] in
lemma over_limit {τ : K →+* Ω} {σ}
    (Ps : Depot E Ω → Price E lam)
    (hs : ∀ᶠ d in c.filter, ∃ ρ : Ω →+* ℂ,
      ρ.comp τ = σ ∧ (Ps d).Fits d.H (ρ.comp d.ι)) :
    ∃ P, Tendsto Ps c.filter (𝓝 P) ∧ P.Over c.H τ σ := by
  let prop d (ρ : Ω →+* ℂ) := ρ.comp τ = σ ∧ (Ps d).Fits d.H (ρ.comp d.ι)
  choose! rs hrs using fun d (h : ∃ ρ, prop d ρ) => h
  have hr : ∀ᶠ d in c.filter, prop d (rs d) := hs.mono hrs
  obtain ⟨ρ,st⟩ := exists_limit_hom c.u rs
  obtain ⟨P,ht,h⟩ := c.fits Ps rs (hr.mono fun _ h => h.2) st
  refine ⟨P,ht,ρ,?_,h⟩
  ext x
  obtain ⟨d,hd,e⟩ := (hr.and (st (τ x))).exists
  exact e.symm.trans (DFunLike.congr_fun hd.1 x)

omit [Algebra.IsAlgebraic ℚ Ω] [Places K] in
lemma factor (τ : K →+* Ω) :
    ∀ᶠ d in c.filter, ∃ α : K →+* d.field, d.ι.comp α = τ := by
  let b := Module.finBasis ℚ K
  filter_upwards [c.lift (τ ∘ b)] with d h
  obtain ⟨y,h⟩ := h
  let a := b.constr ℚ y
  have e : d.ι.toRatAlgHom.toLinearMap.comp a = τ.toRatAlgHom.toLinearMap := by
    refine b.ext (fun i => ?_)
    change d.ι ((b.constr ℚ y) (b i)) = τ (b i)
    rw [b.constr_basis]; exact congrFun h i
  have e' x : d.ι (a x) = τ x := DFunLike.congr_fun e x
  exact ⟨{
    a with
    map_zero' := map_zero a
    map_one' := d.ι.injective (by simp [e'])
    map_mul' := fun _ _ => d.ι.injective (by simp [e'])
  }, RingHom.ext e'⟩

variable {I : Type} [Finite I] {f f' : Format E I} {cost : ℝ} {x : I → K} {B : ℝ}

def Step (τ : K →+* Ω) (lam : ℝ) (t z : Ten E K) (cost B : ℝ) (d : Depot E Ω)
    (P : (K →+* ℂ) → Price E lam) : Prop :=
  (∀ σ, ∃ ρ : Ω →+* ℂ, ρ.comp τ = σ ∧ (P σ).Fits d.H (ρ.comp d.ι)) ∧
    2 * score (z.mapCoeff τ) d ≤ score (t.mapCoeff τ) d
      + (𝔼 σ, (P σ).real (t.mapCoeff σ)) + cost + lam*B

lemma step (τ : K →+* Ω) (hl : 0 < lam) (m : Motion lam f f' cost)
    (hx : x ≠ 0) (cl : Clears (Ten.of f x) B) :
    ∀ᶠ d in c.filter, ∃ P, Step τ lam (Ten.of f x) (Ten.of f' x) cost B d P := by
  classical
  filter_upwards [c.factor τ] with d hd
  obtain ⟨α,rfl⟩ := hd
  let t := Ten.of f x
  let z := Ten.of f' x
  let y := α ∘ x
  have hy : y ≠ 0 := (Ten.mapCoeff_nz α t).mpr hx
  obtain ⟨P,fit,high⟩ := d.base.solve hl m hy (cl.map α)
  let value w := (P w).real ((t.mapCoeff α).mapCoeff w)
  choose best hb max using fun σ : K →+* ℂ =>
    Finset.exists_max_image {w | RingHom.comp w α = σ} value
      (by obtain ⟨w,e⟩ := exists_extend_hom α σ; exact ⟨w,by simp [e]⟩)
  have eq σ : (best σ).comp α = σ := (Finset.mem_filter.mp (hb σ)).2
  refine ⟨fun σ => P (best σ), fun σ => ?_, ?_⟩
  · obtain ⟨ρ,h⟩ := exists_extend_hom d.ι (best σ)
    exact ⟨ρ, by rw [← RingHom.comp_assoc,h,eq], by rw [h]; exact fit _⟩
  · change 2 * score ((z.mapCoeff α).mapCoeff d.ι) d ≤
      score ((t.mapCoeff α).mapCoeff d.ι) d + _ + _ + _
    rw [score_map, score_map]
    apply high.trans (add_le_add (add_le_add (add_le_add le_rfl _) le_rfl) le_rfl)
    rw [← avg_comp α (fun σ => (P (best σ)).real ((Ten.of f x).mapCoeff σ))]
    refine Finset.expect_le_expect (fun w _ => ?_)
    apply (max (w.comp α) w (by simp)).trans_eq
    change (P _).real (t.mapCoeff ((best (w.comp α)).comp α)) = _
    rw [eq]

lemma solve (τ : K →+* Ω) (hl : 0 < lam) (m : Motion lam f f' cost)
    (hx : x ≠ 0) (cl : Clears (Ten.of f x) B) :
    let t := Ten.of f x; let z := Ten.of f' x
    ∃ P : (K →+* ℂ) → Price E lam, (∀ σ, (P σ).Over c.H τ σ) ∧
      2*c.H.real (z.mapCoeff τ) ≤ c.H.real (t.mapCoeff τ)
        + (𝔼 σ, (P σ).real (t.mapCoeff σ)) + cost + lam*B := by
  intro t z
  let good := Step τ lam t z cost B
  have h : ∀ᶠ d in c.filter, ∃ P, good d P := c.step τ hl m hx cl
  have : Nonempty (Price E lam) := by
    obtain ⟨_,P,_⟩ := h.exists
    exact ⟨P Classical.ofNonempty⟩
  choose! Ps hPs using fun d (h : ∃ P, good d P) => h
  have ok : ∀ᶠ d in c.filter, good d (Ps d) := h.mono hPs
  choose P limit fit using fun σ =>
    c.over_limit (τ := τ) (σ := σ) (fun d => Ps d σ) (ok.mono fun _ h => h.1 σ)
  have av : Tendsto (fun d => 𝔼 σ, (Ps d σ).real (t.mapCoeff σ))
      c.filter (𝓝 (𝔼 σ, (P σ).real (t.mapCoeff σ))) := by
    simp only [Fintype.expect_eq_sum_div_card]
    exact (tendsto_finsetSum _ (fun σ _ =>
      ((Price.continuous_real _).tendsto _).comp (limit σ))).div_const _
  exact ⟨P,fit,le_of_tendsto_of_tendsto
    ((c.tends_score ((Ten.mapCoeff_nz τ z).mpr hx)).const_mul _)
    ((((c.tends_score ((Ten.mapCoeff_nz τ t).mpr hx)).add av).add_const _).add_const _)
    (ok.mono fun _ h => h.2)⟩

lemma archGood : ArchGood c.H where
  triv := rfl
  realizes := c.real
  exists_fits := c.exists_fit
  product {_} hl {_} _ _ _ τ t ht _ ha hb := by
    obtain ⟨P,fit,h⟩ := c.solve τ hl (.stay t.fmt) ht (clears ht ha hb)
    change 2*c.H.real (t.mapCoeff τ) ≤ c.H.real (t.mapCoeff τ) +
      (𝔼 σ, (P σ).real (t.mapCoeff σ)) + 0 + _ at h
    exact ⟨P,fit,by linarith only [h]⟩
  bridge {_} hl {_} _ _ _ τ h g hg b {_} _ size x hx _ ha hb :=
    c.solve τ hl (.hub h g hg b _ size) hx (clears (t := Ten.of ((Format.leg h _).prod b.fmt) x) hx ha hb)

end Cover

end BSD.Ad.Build

namespace BSD.Ad.Build

public theorem result (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : ∃ H : TF E (AlgebraicClosure ℚ), ArchGood H := by
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨u,h⟩ := depot_ultra (E := E) (Ω := AlgebraicClosure ℚ)
    (IsAlgClosed.exists_pow_nat_eq _ (by decide))
  exact ⟨_,Cover.archGood ⟨u,h⟩⟩

end BSD.Ad.Build

end OAI.NumberTheory.BirchSwinnertonDyer
