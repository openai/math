module

public import OAI.NumberTheory.BSD.C04.Small.OrdDefs
public import OAI.NumberTheory.BSD.AG.Unary.MarkDefined
public import OAI.NumberTheory.BSD.AG.Marks.API
public import OAI.NumberTheory.BSD.AG.Marks.Bridge
public import OAI.NumberTheory.BSD.AG.Metric.Bridge
public import OAI.NumberTheory.BSD.AG.Metric.SupAPI
import OAI.NumberTheory.BSD.AG.Widths.IntegralDiag
import OAI.NumberTheory.BSD.C04.Small.Tensor
import OAI.NumberTheory.BSD.C04.Small.Gaussian
import OAI.NumberTheory.BSD.C04.Small.Span

set_option autoImplicit false
set_option maxSynthPendingDepth 4

noncomputable section
open scoped ComplexOrder
open OAI.NumberTheory.BSD Real

namespace OAI.NumberTheory.BSD

namespace OrdSmall

structure Frame (J : Scope) (S : Width) where
  pd : S.PD J
  good : AGWidth false S
  A : Width
  B : Width
  left : AGSubst false false A
  right : AGSubst false false B
  src : A.In J
  tgt : B.In J
  comp : ∃ k : ℕ, 0 < k ∧ A * B = k • projW J
  u : Axis → ℕ
  pos : ∀ i ∈ J, 0 < u i
  diag : pullW A S = ∑ i ∈ J, u i • i.sq

/-- An abstract width-indexed small-spanning predicate supporting
a pencil step. The step of type i costs uniformly in the matrix A. -/
structure PencilProperty (J : Scope) (P : Width → ℝ → Prop) : Prop where
  mono : ∀ W C D, C ≤ D → P W C → P W D
  base : ∀ W, AGWidth false W → ∃ C, P W C
  step : ∀ i : Axis, ∃ C : ℝ, ∀ A, AGSubst false false A → A.In J →
    ∀ W D, AGWidth false W → P W D → (W - pullW A (2 • i.sq)).PD J →
      P (pullW A (2 • i.sq) + W) (C + D)

variable {J : Scope} {W S : Width} {P : Width → ℝ → Prop}

lemma schedule (h : PencilProperty J P)
    {ι : Type} (s : Finset ι) (i : ι → Axis) :
    ∃ C : ℝ, ∀ A, AGSubst false false A → A.In J →
      ∀ W D, AGWidth false W → P W D →
        let R := ∑ a ∈ s, pullW A (2 • (i a).sq)
        (W - R).PD J → P (R + W) (C + D) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, fun _ _ _ _ _ _ h _ => by simpa using h⟩
  | @insert a s ha ih =>
    obtain ⟨C,hC⟩ := ih
    obtain ⟨D,hD⟩ := h.step (i a)
    refine ⟨D+C, fun A hA hI W E g p => ?_⟩
    rw [Finset.sum_insert ha]
    let R := ∑ a ∈ s, pullW A (2 • (i a).sq)
    let r := pullW A (2 • (i a).sq)
    have nn (a : ι) : 0 ≤ pullW A (2 • (i a).sq) :=
      pullW_nonneg A (nsmul_nonneg (i a).sq_nonneg _)
    have smooth : AGWidth false R :=
      .sum fun a _ => ((i a).rawWidth.two_smul).pullW hA
    have support : R.In J := .sum fun a _ => hI.2.pullW
    change (W - (r + R)).PD J → P (r + R + W) _
    intro pd
    have left : (W - R).PD J := by
      rw [show W - R = W - (r + R) + r by abel]
      exact pd.add_psd hI.2.pullW (FMat.nonneg_iff.mp (nn a))
    have right : (R + W - r).PD J := by
      rw [show R + W - r = W - (r + R) + R + R by abel]
      have pos : R.PSD := FMat.nonneg_iff.mp (Finset.sum_nonneg fun a _ => nn a)
      exact (pd.add_psd support pos).add_psd support pos
    rw [add_assoc, add_assoc]
    exact hD A hA hI _ _ (smooth.add g) (hC A hA hI W E g p left) right

lemma multiples (h : PencilProperty J P)
    {ι : Type} [Fintype ι] (i : ι → Axis) (F : Frame J S)
    (hsum : ∑ a, pullW F.B (2 • (i a).sq) = S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → P (n • S) (C * (1 + log n)) := by
  obtain ⟨D,hD⟩ := schedule h Finset.univ i
  choose e he using fun n => h.base _ (F.good.nsmul n)
  let E := (Finset.range 5).sup' ⟨0, Finset.mem_range.mpr (by decide)⟩ e
  let C := max 0 (max E (D+D))
  refine AG.pencil_recurrence (fun n => P (n • S)) (fun n => h.mono _) C
    (le_max_left ..) ?_ ?_
  · intro n _hn h4
    exact h.mono _ _ _ (le_max_of_le_right (le_max_of_le_left
      (Finset.le_sup' e (Finset.mem_range.mpr (by omega))))) (he n)
  intro m n H _hm lt hn
  have step (k : ℕ) (hk : m^2 < k) (D' : ℝ) (h' : P (k • S) D') :
      P ((m^2 + k) • S) (D + D') := by
    rw [add_smul]
    specialize hD (m • F.B) (F.right.nsmul _) (F.tgt.smul _) _ _ (F.good.nsmul k) h'
    simp only [pullW_nsmul, ← Finset.smul_sum, hsum] at hD
    apply hD
    rw [sub_eq_add_neg, ← sub_nsmul _ hk.le]
    exact F.pd.smul (by omega)
  rw [mul_two, add_assoc]
  refine h.mono _ _ _ ?_ (step _ (by omega) _ (step n (by omega) H hn))
  rw [← add_assoc]
  exact add_le_add_left (le_max_of_le_right (le_max_right ..)) _

lemma exists_frame (hr : RatBlock W) (hp : W.PD J) (h : PencilProperty J P) :
    ∃ d : ℕ, 0 < d ∧ Nonempty (Frame J (d • W)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → P (n • d • W) (C * (1 + log n)) := by
  obtain ⟨A,B,a,b,ha,hb,⟨k,hk,hmul⟩,u,hu,eq⟩ := hr.exists_diag hp
  change pullW A W = ∑ i ∈ J, u i • i.sq at eq
  let d := 2*k^2
  have hd : 0 < d := mul_pos (by decide) (pow_pos hk _)
  let ι := (j : J) × Fin (u j)
  let i (j : ι) := j.1.val
  have sum : ∑ j : ι, pullW B (2 • (i j).sq) = d • W := calc
    _ = ∑ j ∈ J, u j • pullW B (2 • j.sq) := by
      rw [Fintype.sum_sigma, ← Finset.sum_attach J]
      simp [i]
    _ = 2 • pullW B (pullW A W) := by
      simp only [eq, pullW_sum, pullW_smul, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
    _ = d • W := by
      rw [pullW_pullW, hmul, pullW_nsmul, hp.1.pullW_proj, smul_smul]
  have good : AGWidth false (d • W) := by
    rw [← sum]
    exact .sum fun j _ => (i j).rawWidth.two_smul.pullW hb
  have diag : pullW A (d • W) = ∑ i ∈ J, (d * u i) • i.sq := by
    simp only [pullW_smul, eq, Finset.smul_sum, smul_smul]
  let F : Frame J (d • W) :=
    ⟨hp.smul hd, good, A, B, ha, hb, a, b, ⟨k,hk,hmul⟩,
      fun i => d * u i, fun i hi => mul_pos hd (hu i hi), diag⟩
  exact ⟨d,hd,⟨F⟩,multiples h i F sum⟩

end OrdSmall

open RankCircuits RankCircuits.EC ShaFiniteness AG Module

-- Avoid costly searches via ℂ-scalar restriction
attribute [-instance]
  IntermediateField.instSMulSubtypeMem
  IntermediateField.instMulActionSubtypeMem
  IntermediateField.instDistribMulActionSubtypeMem
  IntermediateField.instSMulWithZeroSubtypeMem
  IntermediateField.instMulActionWithZeroSubtypeMem
  IntermediateField.instModuleSubtypeMem
  IntermediateField.instAlgebraSubtypeMem
  Subsemiring.instModuleSubtypeMem

/-! ## Transfer unary basis -/

variable {E : Geo} {W U V : Width} {I J : Scope}

local notation "k" => Kalg
local notation "X" => sections E false
local notation "N" => supOrd E
local notation "F" => gaussField

public theorem ordUnaryAPI_proven
    [UnaryBasisAPI] [ToSAPI] [ToSSupAPI] [ToSDefinedAPI] :
    OrdUnaryAPI := by
  constructor
  intro E' i n hn
  let G := i.color.geo E'
  let B := unaryBasis G n
  obtain ⟨b,hb⟩ := ToSAPI.basis (E := E') (i := i) B
    (fun j g _ => UnaryBasisAPI.cov G n j g)
  have repr (x : sections E' false (n • i.sq)) (j : Fin n) :
      (b.repr x j : ℂ) = B.repr ⟨_,toS_mem E' i n x⟩ j := by
    let c j := (b.repr x j : ℂ)
    suffices (⟨_,toS_mem E' i n x⟩ : Sects G 1 n) = ∑ j, c j • B j by
      rw [this, B.repr_sum_self]
    apply Subtype.ext
    change toS E' i n x = _
    conv_lhs => rw [← b.sum_repr x]
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum, map_smul, hb]
    rfl
  refine ⟨b, ⟨UnaryBasisAPI.err_nonneg .., ?_, ?_, ?_, ?_, ?_⟩, hb⟩
  · intro j
    rw [definedOrd_iff_toS (le_alg F) (b j).property, hb]
    exact fun g _ => UnaryBasisAPI.cov G n j g
  · intro p σ j
    rw [← supS_toS, hb]
    exact UnaryBasisAPI.fin G n σ j
  · intro g j
    rw [← supS_toS, hb]
    exact UnaryBasisAPI.arch G n g j
  · intro w x j
    rw [← supS_toS, repr]
    exact UnaryBasisAPI.coord G n w _ j
  · intro p hp σ x j
    rw [← supS_toS, repr]
    exact UnaryBasisAPI.good G n (Color.geo_good i.color hp) σ _ j

namespace OrdSmall

/-! ## Small spanning by pencil recursion -/

open GaussianBasis

def defd (x : X W) := DefinedOrd E W F x

def fee (W : Width) (w : World) (x : X W) := N W w x

/- For closure and spanning, work in the ambient space of values. -/
structure Small (E' : Geo) (W : Width) (s : ℝ) (x : MarkVal) : Prop where
  defd : DefinedOrd E' W F x
  finite (p : Nat.Primes) (e : ℂ ≃+* Cp p) : supOrd E' W (.fin e) x ≤ 1
  arch : supOrd E' W (.inf 1) x ≤ exp s

variable {s t : ℝ} {x y : MarkVal}

lemma Small.mono (h : Small E W s x) (le : s ≤ t) : Small E W t x :=
  ⟨h.defd, h.finite, h.arch.trans (exp_le_exp.mpr le)⟩

def span (E' : Geo) (W : Width) (s : ℝ) :=
  sections E' false W ≤ Submodule.span k {x | Small E' W s x}

lemma span_sp (h : span E W s) : SmallSpan (fee (E := E) W) defd s := by
  apply top_unique
  apply (Submodule.map_le_map_iff_of_injective (X W).subtype_injective _ _).mp
  rw [Submodule.map_subtype_top, Submodule.map_span]
  refine h.trans (Submodule.span_mono ?_)
  intro x hx
  exact ⟨⟨x,hx.defd.mem⟩, ⟨hx.defd, hx.finite, hx.arch⟩, rfl⟩

variable [SupOrdAPI] [DefinedOrdAPI]

lemma Small.mul (hx : Small E U s x) (hy : Small E V t y) :
    Small E (U+V) (s+t) (x*y) := by
  refine ⟨hx.defd.mul hy.defd, fun p e =>
    (supOrd_mul_le hx.defd.mem hy.defd.mem _).trans
      ((mul_le_of_le_one_left (supOrd_nonneg ..) (hx.finite p e)).trans (hy.finite p e)), ?_⟩
  rw [exp_add]
  exact (supOrd_mul_le hx.defd.mem hy.defd.mem _).trans
    (mul_le_mul hx.arch hy.arch (supOrd_nonneg ..) (exp_pos _).le)

lemma Small.pull (hx : Small E U s x) (hu : AGWidth false U)
    {A : Width} (ha : AGSubst false false A) :
    Small E (pullW A U) s (pullM A x) := by
  have le := fun w => supOrd_pullM_le hx.defd.mem ha hu.pullOK w
  exact ⟨hx.defd.pull ha hu.pullOK (.inr I_mem_gaussField),
    fun p e => (le _).trans (hx.finite p e), (le _).trans hx.arch⟩

lemma shrink (hx : DefinedOrd E W F x) :
    ∃ a : k, a ≠ 0 ∧ ∃ B, Small E W B (a • x) := by
  obtain ⟨d,hd,_h,bd⟩ := supOrd_bound_d E W x
  let B := N W (.inf 1) ((d : k) • x)
  refine ⟨d, by exact_mod_cast hd.ne', B, hx.smul (by simp), ?_, (Real.add_one_le_exp B).trans' ?_⟩
  · intro p e
    rw [supOrd_smul, show ((d:k):ℂ) = d by simp]
    exact bd p e
  · exact le_add_of_nonneg_right zero_le_one

variable [MarkAPI]

lemma base (hw : AGWidth false W) : ∃ C, span E W C := by
  have := finite_sections E W
  have h := DefinedOrd.span E hw.toRawWidth (le_alg F) (.inr I_mem_gaussField)
  obtain ⟨s,hs,g⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp
    (h ▸ Finite.fg_top)
  choose a ha c hc using fun x : s => shrink (hs x.property)
  obtain ⟨C,hC⟩ := (Set.finite_range c).bddAbove
  refine ⟨C, ?_⟩
  unfold span
  rw [← Submodule.map_subtype_top (X W), ← h, g, Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,rfl⟩
  let i : s := ⟨x,hx⟩
  change i.val.val ∈ _
  rw [← inv_smul_smul₀ (ha i) i.val.val]
  exact Submodule.smul_mem _ _ (Submodule.subset_span
    ((hc i).mono (hC (Set.mem_range_self _))))

lemma pair (i : Axis) :
    ∃ C x y, Small E (2 • i.sq) C x ∧ Small E (2 • i.sq) C y ∧ NoBase x y := by
  obtain ⟨a,ha,c,hc⟩ := shrink (((definedOrd_markZ E i).pow 2).mono_nf
    (bot_le (a := F)))
  obtain ⟨b,hb,d,hd⟩ := shrink ((definedOrd_markX E i).mono_nf
    (bot_le (a := F)))
  exact ⟨_,_,_,hc.mono (le_max_left ..),hd.mono (le_max_right ..), fun p =>
    ((markZX_noBase E i).pow_left 2 p).imp (mul_ne_zero ha) (mul_ne_zero hb)⟩

omit [MarkAPI] in
lemma add_span [MarkRR]
    (hx : Small E U s x) (hy : Small E U s y) (hn : NoBase x y)
    (hv : RawWidth false V) (h : span E V t)
    (hi : U.In J) (hp : (V-U).PD J) : span E (U+V) (s+t) := by
  let S := Submodule.span k {z | Small E (U+V) (s+t) z}
  have mul (z) (hz : Small E U s z) {f} (hf : f ∈ X V) : z*f ∈ S := by
    suffices Submodule.span k {x | Small E V t x} ≤
        S.comap (LinearMap.mulLeft k z) from this (h hf)
    exact Submodule.span_le.mpr fun _ ha => Submodule.subset_span (hz.mul ha)
  have hu := hx.defd.raw
  intro z hz
  obtain ⟨f,hf,g,hg,rfl⟩ := NoBase_surj hu hu (hu.add hv) hn hx.defd.mem hy.defd.mem
    hi hi (by simpa) hz
  exact S.add_mem (mul _ hx (by simpa using hf)) (mul _ hy (by simpa using hg))

lemma pencil [MarkRR] : PencilProperty J (span E) where
  mono _ _ _ le h := h.trans (Submodule.span_mono (fun _ hx => Small.mono hx le))
  base _ := base
  step i := by
    obtain ⟨C,x,y,hx,hy,hn⟩ := pair (E := E) i
    have hu : AGWidth false (2 • i.sq) := i.rawWidth.two_smul
    exact ⟨C, fun A hA hI W D hw h => add_span (hx.pull hu hA) (hy.pull hu hA)
      (hn.pullM A) hw.toRawWidth h hI.2.pullW⟩

/-! ## Tensor basis -/

open ArcReduce

def table (E' : Geo) (W : Width) (e : ℝ) (d : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι), Fintype.card ι = d ∧
    ∃ b : Basis ι k (sections E' false W), OrdBasisSpec E' W b e

set_option backward.isDefEq.respectTransparency false in
lemma unit : table E 0 0 1 := by
  let x : X 0 := ⟨1,one_mem_sections E false⟩
  let φ : k →ₗ[k] (X 0) := LinearMap.toSpanSingleton k _ x
  have eq (c : k) : (φ c).val = algebraMap k MarkVal c :=
    (Algebra.algebraMap_eq_smul_one c).symm
  have inj : Function.Injective φ := fun c d e =>
    (algebraMap k MarkVal).injective (by rw [← eq, ← eq, e])
  have sur : Function.Surjective φ := by
    rintro ⟨z,hz⟩
    obtain ⟨c,rfl⟩ := mem_sections_zero.mp hz
    exact ⟨c,Subtype.ext (eq c)⟩
  let b := (Basis.singleton Unit k).map (LinearEquiv.ofBijective φ ⟨inj,sur⟩)
  have bx (i : Unit) : (b i).val = 1 := by
    simp [b,eq]
  have coord (w : World) (z : X 0) (i : Unit) :
      N 0 w z = w.v (b.repr z i) := by
    conv_lhs => rw [← b.sum_repr z, Fintype.sum_unique]
    rw [Submodule.coe_smul_of_tower, bx, supOrd_smul, supOrd_one, mul_one]
  refine ⟨Unit,inferInstance,by simp,b,le_rfl, ?_, ?_, ?_, ?_, fun _ _ z i => (coord _ z i).ge⟩
  · intro i; rw [bx]; exact .one (le_alg F)
  · intro _ e i; rw [bx, supOrd_one]
  · intro g i; rw [bx, supOrd_one, exp_zero]
  · intro w z i; rw [exp_zero, one_mul, coord w z i]

section Tensor

variable [stage.GradeAPI] [stage.MetricAPI] [SupOrdBridge] [EncodeAPI]

lemma product (hu : RawWidth false U) (hv : RawWidth false V)
    (hi : U.In I) (hj : V.In J) (hd : Disjoint I J)
    {d r : ℕ} (hf : table E U s d) (hg : table E V t r) :
    table E (U+V) (s+t) (d*r) := by
  obtain ⟨ι,_,rfl,f,hf⟩ := hf
  obtain ⟨κ,_,rfl,g,hg⟩ := hg
  obtain ⟨e,he⟩ := sections_kunneth₂ E hu hv hi hj hd
  let b := (f.tensorProduct g).map e
  have prod (i j) : (b (i,j)).val = (f i).val * (g j).val := by
    rw [show b (i,j) = e ((f.tensorProduct g) (i,j)) from Basis.map_apply ..,
      Basis.tensorProduct_apply, he]
  refine ⟨ι × κ,inferInstance,Fintype.card_prod ..,b,
    add_nonneg hf.nonneg hg.nonneg, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨i,j⟩
    rw [prod]
    exact (hf.defined i).mul (hg.defined j)
  · rintro p σ ⟨i,j⟩
    rw [prod]
    exact (supOrd_mul_le (f i).property (g j).property _).trans
      ((mul_le_of_le_one_left (supOrd_nonneg ..) (hf.fin σ i)).trans (hg.fin σ j))
  · rintro σ ⟨i,j⟩
    rw [prod, exp_add]
    exact (supOrd_mul_le (f i).property (g j).property _).trans
      (mul_le_mul (hf.arch σ i) (hg.arch σ j) (supOrd_nonneg ..) (exp_pos _).le)
  · intro w x i
    rw [exp_add]
    exact TensorEstimate.tensor hu hv hi hj hd f g b prod w
      (exp_pos _).le (exp_pos _).le (hf.coord w) (hg.coord w) x i
  · intro p hp σ x i
    simpa only [one_mul] using TensorEstimate.tensor hu hv hi hj hd f g b prod (.fin σ)
      zero_le_one zero_le_one
      (fun y j => (hf.good hp σ y j).trans_eq (one_mul _).symm)
      (fun y j => (hg.good hp σ y j).trans_eq (one_mul _).symm)
      x i

lemma diagonal [UnaryBasisAPI] [OrdUnaryAPI] (E' : Geo)
    (u : Axis → ℕ) (J : Scope) (hu : ∀ i ∈ J, 0 < u i) :
    ∃ e : ℕ → ℝ, Slow e ∧ ∃ c : ℕ, 0 < c ∧ ∀ n : ℕ, 0 < n →
      table E' (n • (∑ i ∈ J, u i • i.sq)) (e n) (c * n^J.card) := by
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨_,Slow.const (le_refl 0),1,Nat.zero_lt_one,fun _ _ => ?_⟩
    simpa using (unit (E := E'))
  | @insert i J hi ih =>
    rw [Finset.forall_mem_insert] at hu
    obtain ⟨e,he,c,hc,h⟩ := ih hu.2
    have slow : Slow (unaryErr (i.color.geo E')) := by
      exact ⟨UnaryBasisAPI.err_nonneg _, UnaryBasisAPI.err_lim _⟩
    refine ⟨_,(slow.stretch (u i)).add he,_,mul_pos hu.1 hc,fun n hn => ?_⟩
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, pow_succ,
      show u i * c * (n^J.card * n) = n * u i * (c * n^J.card) by ac_rfl,
      smul_add, smul_smul]
    have nz : NeZero (n * u i) := ⟨(Nat.mul_pos hn hu.1).ne'⟩
    obtain ⟨b,hb,-⟩ := OrdUnaryAPI.exists_unary E' i (n * u i)
    refine product (I := {i}) (J := J)
      (i.rawWidth.nsmul _) (.nsmul (.sum (fun j _ => j.rawWidth.nsmul _)) _)
      (i.sq_PD.1.smul _) ?_ (by simpa) ⟨_,_,Fintype.card_fin _,b,hb⟩ (h n hn)
    exact (FMat.In.sum (fun j hj => (FMat.In.sq hj).smul _)).smul _

end Tensor

/-! ## Pullback coordinates and Gaussian lattice -/

omit [DefinedOrdAPI] [MarkAPI] in
lemma forward {ι : Type} [Fintype ι] {b : Basis ι k (X W)} (h : OrdBasisSpec E W b s)
    (w : World) (z : X W) {B : ℝ} (hB : 0 ≤ B)
    (hz : ∀ i, w.v (b.repr z i) ≤ B) :
    N W w z ≤ w.loss (Fintype.card ι) * (B * w.loss (exp s)) := by
  refine supOrd_basis_le _ _ _ b z (mul_nonneg hB ?_) ?_
  · cases w with
    | inf g => exact (exp_pos _).le
    | fin σ => exact zero_le_one
  · intro i
    refine mul_le_mul (hz i) ?_ (supOrd_nonneg ..) hB
    cases w with
    | inf g => exact h.arch g i
    | fin σ => exact h.fin σ i

lemma descend {S : Width} (fr : Frame J S) (n : ℕ)
    {d : ℕ} (hd : 0 < d) (ht : 0 ≤ t)
    (hc : 0 ≤ cost E (log d+s) t d)
    (tab : table E (pullW fr.A (n • S)) s d)
    (sp : span E (n • S) t) :
    ∃ b : Basis (Fin (finrank k (X (n • S)))) k (X (n • S)),
      OrdBasisSpec E (n • S) b (cost E (log d+s) t d) := by
  obtain ⟨ι,_,card,b,hb⟩ := tab
  let W' := n • S
  let V' := pullW fr.A W'
  have hw := fr.good.nsmul n
  let L : X W' →ₗ[k] X V' :=
    (pullM fr.A).toLinearMap.restrict (fun _ hx => pullM_mem fr.left hw.pullOK hx)
  have iso (w : World) (z : X W') : N V' w (L z) = fee W' w z := by
    obtain ⟨a,ha,e⟩ := fr.comp
    exact supOrd_pullM z.property fr.left hw.pullOK (fr.pd.1.smul _) fr.right ha e w
  have hm : s ≤ log d + s := le_add_of_nonneg_left (log_natCast_nonneg _)
  suffices cmp : Comparison (fee W') defd E (fun i => (b.coord i).comp L) (log d + s) by
    obtain ⟨a,defn,f,i,c,g⟩ := cmp.basis (hb.nonneg.trans hm) ht (span_sp sp) hd card.le
    exact ⟨a,hc,defn,fun {p} => f p,i,c,fun {p} => g p⟩
  constructor
  · exact DefinedOrd.zero hw.toRawWidth (le_alg F) (.inr I_mem_gaussField)
  · exact fun hx hy => DefinedOrd.add hx hy
  · exact fun _ _ ha hx => DefinedOrd.smul hx ha
  · exact fun _ _ => supOrd_nonneg ..
  · intro z hz
    have le := forward hb (.inf 1) (L z) le_rfl (fun i => by
      rw [show b.repr (L z) i = 0 from hz i]
      simp)
    rw [zero_mul, mul_zero, iso] at le
    apply Subtype.ext
    by_contra ne
    exact (supOrd_pos z.property ne _).not_ge le
  · intro z hz i
    have g : DefinedOrd E V' F (L z) :=
      DefinedOrd.pull hz fr.left hw.pullOK (.inr I_mem_gaussField)
    exact g.coeff_mem b hb.defined i
  · intro w z i
    rw [← iso]
    exact (hb.mono hm).coord w _ i
  · intro p hp σ z i
    rw [← iso]
    exact hb.good hp σ _ i
  · intro p σ z hz
    rw [← iso]
    simpa using forward hb (.fin σ) (L z) zero_le_one hz
  · intro g z B hB hz
    rw [← iso, exp_add, exp_log (by positivity), ← card, mul_assoc, mul_comm (exp s)]
    exact forward hb (.inf g) (L z) hB hz

end OrdSmall

open OrdSmall ArcReduce GaussianBasis

public theorem ordBasisAPI_proven
    [SupOrdAPI] [DefinedOrdAPI] [MarkAPI] [MarkRR]
    [stage.GradeAPI] [stage.MetricAPI] [SupOrdBridge] [EncodeAPI]
    [UnaryBasisAPI] [OrdUnaryAPI] :
    OrdBasisAPI := by
  constructor
  intro Z J W hr hp
  obtain ⟨d,hd,⟨fr⟩,C,hC,sp⟩ := exists_frame hr hp (pencil (E := Z))
  obtain ⟨e,he,c,hc,tbl⟩ := diagonal Z fr.u J fr.pos
  have hcst := Slow.mul hC ((Slow.const zero_le_one).add Slow.log_id)
  have h := cost_slow Z ((Slow.log_monomial hc J.card).1.add he) hcst hc J.card
  refine ⟨_,(h.divide hd).lim,d,hd,?_⟩
  rintro _ hn ⟨n,rfl⟩
  rw [Nat.mul_div_cancel_left _ hd, mul_comm d, mul_smul]
  have pos := Nat.pos_of_mul_pos_left hn
  refine descend fr n (by positivity) (hcst.nonneg n) (h.nonneg n) ?_ (sp n pos)
  rw [pullW_smul, fr.diag]
  exact tbl n pos

end OAI.NumberTheory.BSD
