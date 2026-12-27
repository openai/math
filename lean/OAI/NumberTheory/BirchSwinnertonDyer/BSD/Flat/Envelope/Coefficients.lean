module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Height
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Proto
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF.Dense
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Coefficient extension, finite witness reduction

We extend the coefficient field (ultimately algebraically), keeping
a prescribed prolongation of the valuation. Generate from the
old tensors, scalars and new restrictions. Every cost witness
uses only finitely many coefficients.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Flat.Envelope.Extend

open _root_.Filter Filter

variable {P K L : Type} [Field K] [Field L] [Algebra K L]
variable {F : TF P K} {l : LogVal L}

@[expose] public section

def Compatible (F : TF P K) (l : LogVal L) : Prop :=
  ∀ x, l (algebraMap K L x) = F.logVal x

variable (L) in
abbrev send (t : Ten P K) : Ten P L :=
  t.mapCoeff (algebraMap K L)

lemma send_pow (t : Ten P K) (n : ℕ) :
    send L (t^n) = (send L t)^n :=
  congrArg (t^n).tensor (show
    (fun i => algebraMap K L ((t^n).val i)) = ((send L t)^n).val from by
      funext i; rw [Ten.pow_val,Ten.pow_val,map_prod]; rfl)

def Leaf (F : TF P K) (l : LogVal L) (u : Ten P L) (r : ℝ) : Prop :=
  ∃ (t : Ten P K) (z : L) (k : Ker t.toBox u.toBox L),
    l.Allows k ∧ F t + l z ≤ (r : WithBot ℝ) ∧
      u.val = z • k.act (send L t).val

variable (h : Compatible F l)

def base (h : Compatible F l) : Base P l where
  leaf := Leaf F l
  scalar x r := by
    constructor
    · rintro ⟨t,z,k,hk,he,hx⟩
      have eq : x = z * k.act (send L t).val () := congrFun hx ()
      rw [eq,l.map_mul,add_comm]
      exact (add_le_add (hk.act_le (x := (send L t).val)
        (fun i => (h _).trans_le (F.entry_le t i)) _) le_rfl).trans he
    · intro hx
      refine ⟨1,x,_,l.allows_id _,by simpa,?_⟩
      rw [Ker.act_id]
      funext i
      change x = x * algebraMap K L 1
      simp
  restrict := by
    rintro _ _ _ ⟨_,_,_,hk,he,hx⟩ ⟨_,hg,hy⟩
    exact ⟨_,_,_,hk.trans hg,he,by rw [← hy,hx,Ker.act_smul,Ker.act_trans]⟩
  mul := by
    rintro _ _ _ _ ⟨t,z,k,hk,he,hx⟩ ⟨t',z',k',hk',he',hx'⟩
    refine ⟨t*t',z*z',_,hk.prod hk',?_,?_⟩
    · rw [F.mul,l.map_mul,add_add_add_comm]; exact add_le_add he he'
    · funext i
      rw [Ten.mul_val,hx,hx']
      have e : (send L (t*t')).val = (send L t * send L t').val :=
        funext fun _ => map_mul ..
      rw [e,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,Ker.prod_act_val (send L t) (send L t') k k' i]
      exact mul_mul_mul_comm ..

variable {c : ℝ}

def Safe (h : Compatible F l) (c : ℝ) : Prop :=
  ∀ (t : Ten P K) (r : ℝ), (base h).Wrap c (send L t) r → F t ≤ (r : WithBot ℝ)

lemma Safe.extend {h : Compatible F l} (hs : Safe h c) (hc : 0 ≤ c) :
    ∃ G : TF P L, G.logVal = l ∧ G.pullCoeff (algebraMap K L) = F := by
  let R := (base h).rate c hc
  have agree (t : Ten P K) (r) : R.cheap (send L t) r ↔ F t ≤ (r : WithBot ℝ) := by
    refine ⟨hs _ _,fun ht => .leaf ?_⟩
    exact ⟨t,1,_,l.allows_id _,by simpa,by rw [Ker.act_id,one_smul]⟩
  obtain ⟨G,hG,_,he⟩ := R.preserve F (send L)
    (fun _ _ => Ten.mapCoeff_mul ..) (fun _ _ => send_pow ..) agree
  exact ⟨G,hG,TF.ext he⟩

end
variable (h : Compatible F l) {c : ℝ}

lemma safe_of_gap (hc : 0 ≤ c) (C : ℝ)
    (hb : ∀ (t : Ten P K) (r : ℝ),
      (base h).Wrap c (send L t) r → F t ≤ ↑(r+C)) : Safe h c := by
  intro t r w
  by_cases ht : t.NZ
  · rw [← F.coe_real ht,WithBot.coe_le_coe]
    by_contra! he
    obtain ⟨n,hn⟩ := exists_nat_gt (C/(F.real t-r))
    have wn := ((base h).rate c hc).pow w n
    rw [← send_pow] at wn
    have g := hb _ _ wn
    rw [← F.coe_real (t := t^n) (by simp [ht]),F.real_pow,WithBot.coe_le_coe] at g
    linarith [(div_lt_iff₀ (sub_pos.mpr he)).mp hn]
  · rw [(F.eq_bot_iff _).mpr ht]; exact bot_le

lemma Compatible.sub (h : Compatible F l) (E : IntermediateField K L) :
    Compatible F (l.pull E.val.toRingHom) := fun x => h x

private def kerDescend {a b : Box P} (E : IntermediateField K L) (k : Ker a b L)
    (hk : ∀ i j, k.val i j ∈ E) : Ker a b E where
  val i j := ⟨_,hk i j⟩
  sep := fun s x y => Subtype.ext (k.sep s x y)

private abbrev gen (K : Type) [Field K] {L : Type} [Field L] [Algebra K L] (s : Finset L) :=
  IntermediateField.adjoin K (s : Set L)

variable (K) in
private lemma eventually_gen (x : L) : ∀ᶠ s in atTop, x ∈ gen K s := by
  filter_upwards [eventually_ge_atTop ({x} : Finset L)] with s hs
  exact IntermediateField.subset_adjoin _ _ (hs (by simp))

private lemma descend {a : Box P} {x : a.I → L} {r : ℝ}
    (w : (base h).Tree c a x r) : ∀ᶠ s in atTop, ∃ y : a.I → gen K s,
      (∀ i, (y i : L) = x i) ∧ (base (h.sub (gen K s))).Tree c a y r := by
  induction w with
  | leaf w =>
    obtain ⟨t,z,k,hk,he,hx⟩ := w
    filter_upwards [eventually_gen K z,eventually_all.mpr fun i =>
      eventually_all.mpr fun j => eventually_gen K (k.val i j)] with s hz hall
    let E := gen K s
    let k' := kerDescend E k hall
    let z' : E := ⟨z,hz⟩
    refine ⟨z' • k'.act (send E t).val, ?_, .leaf ?_⟩
    · intro i
      change z * E.val.toRingHom (k'.act (send E t).val i) = _
      rw [← Ker.map_act]
      exact (congrFun hx i).symm
    · exact ⟨t,z',k',hk,he,rfl⟩
  | mono _ e ih =>
    filter_upwards [ih] with s hs
    obtain ⟨y,hy,h⟩ := hs; exact ⟨y,hy,.mono h e⟩
  | add _ _ ix iy =>
    filter_upwards [ix,iy] with s hs hs'
    obtain ⟨y,hy,h⟩ := hs; obtain ⟨y',hy',h'⟩ := hs'
    exact ⟨y+y',fun i => congrArg₂ (·+·) (hy i) (hy' i),.add h h'⟩

lemma safe_of_finite [Algebra.IsAlgebraic K L]
    (hs : ∀ E : IntermediateField K L, FiniteDimensional K E → Safe (h.sub E) c) :
    Safe h c := by
  intro t r w
  obtain ⟨s,y,hy,w'⟩ := (descend h w).exists
  have e : y = (send (gen K s) t).val := funext fun i => Subtype.ext (hy i)
  subst y
  exact hs (gen K s) (IntermediateField.finiteDimensional_adjoin
    (fun _ _ => Algebra.IsIntegral.isIntegral _)) t r w'

lemma safe_empty [IsEmpty P] (hc : 0 ≤ c) : Safe h c := by
  intro t r w
  have e (i) : F.logVal (t.val i) ≤ (r : WithBot ℝ) :=
    (h _).symm.trans_le ((base h).entry_le hc w i)
  simpa using F.entry_bound t (s := ∅) (fun p => isEmptyElim p) e

/-! ### Basis expansion -/

lemma log_prod {I : Type} (l : LogVal L) (s : Finset I) (f : I → L) :
    l (∏ i ∈ s, f i) = ∑ i ∈ s, l (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.prod_insert hi,l.map_mul,ih,Finset.sum_insert hi]

section

variable [Fintype P] [DecidableEq P]
  {J : Type} [Fintype J] (b : Module.Basis J K L) (π : L →ₗ[K] K)

private lemma expansion (z : L) (f : P → L) :
    π (z * ∏ p, f p) =
      ∑ u : P → J, π (z * ∏ p, b (u p)) * ∏ p, b.coord (u p) (f p) := by
  have e : ∏ p, f p = ∑ u : P → J, ∏ p, b.coord (u p) (f p) • b (u p) := by
    rw [← Fintype.prod_sum (fun p j => b.coord j (f p) • b j)]
    exact Finset.prod_congr rfl fun _ _ => (b.sum_repr _).symm
  rw [e,Finset.mul_sum,map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [Algebra.smul_def,Finset.prod_mul_distrib,← map_prod]
  rw [mul_left_comm,← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]

variable [Nonempty P]

private lemma projected_kernel {a d : Box P} {D : ℝ}
    (hc : ∀ j x, F.logVal (b.coord j x) ≤ l x + D)
    (hp : ∀ (u : P → J) z, F.logVal (π (z * ∏ p, b (u p))) ≤ l z + D)
    {k : Ker a d L} (hk : l.Allows k) (z : L) :
    ∃ m : (P → J) → Ker a d K,
      (∀ i j, π (z * k.val i j) = ∑ u, (m u).val i j) ∧
      ∀ u i j, F.logVal ((m u).val i j) ≤ l z + ↑(D + ∑ _p : P, D) := by
  obtain ⟨f,hf,rfl⟩ := (show k.In l.gate from hk).factor
  refine ⟨fun u => π (z * ∏ p, b (u p)) • Ker.ofFactors
    (fun p x y => b.coord (u p) (f p x y)), fun i j => ?_,fun u i j => ?_⟩
  · simp only [Ker.ofFactors_val,Ker.smul_val]; exact expansion ..
  · rw [Ker.smul_val,Ker.ofFactors_val,F.logVal.map_mul,log_prod,WithBot.coe_add,
      WithBot.coe_sum,← add_assoc]
    refine add_le_add (hp u z) (Finset.sum_le_sum fun p _ => ?_)
    exact (hc _ _).trans (add_le_of_nonpos_left (hf p _ _))

lemma safe_basis {D : ℝ} (hc : Allowance F c) (hπ : π 1 = 1)
    (hcoord : ∀ j x, F.logVal (b.coord j x) ≤ l x + D)
    (hp : ∀ (u : P → J) z, F.logVal (π (z * ∏ p, b (u p))) ≤ l z + D) :
    Safe h c := by
  let A := D + ∑ _p : P, D
  let C := A + F.width (full P) * Real.log (Finset.univ : Finset (P → J)).card
  have project (d : Box P) (x : d.I → L) (r)
      (w : (base h).Tree c d x r) :
      F (d.tensor (π ∘ x)) ≤ ↑(r+C) := by
    induction w with
    | @leaf x r w =>
      obtain ⟨t,z,k,hk,he,hx⟩ := w
      obtain ⟨m,hm,hb⟩ := projected_kernel b π hcoord hp hk z
      have eq : π ∘ x = ∑ u, (m u).act t.val := by
        let := Fintype.ofFinite t.I
        funext j
        change π ((d.tensor x).val j) = _
        rw [hx,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
        simp only [Ker.act_apply,finsum_eq_sum_of_fintype]
        rw [Finset.mul_sum,map_sum,Finset.sum_comm (f := fun u i => t.val i * (m u).val i j)]
        exact Finset.sum_congr rfl fun i _ => by
          change π (z * (algebraMap K L (t.val i) * _)) = _
          rw [mul_left_comm,← Algebra.smul_def,map_smul,hm,smul_eq_mul,Finset.mul_sum]
      unfold C
      rw [eq,← add_assoc,WithBot.coe_add]
      apply F.sum_le d.on_full
      intro u _
      refine (F.act_bound _ _ (hb u)).trans ?_
      rw [← add_assoc]; exact add_le_add he le_rfl
    | mono _ e ih => exact ih.trans (WithBot.coe_le_coe.mpr (add_le_add e le_rfl))
    | @add x y _ _ _ ix iy =>
      rw [show π ∘ (x+y) = π ∘ x + π ∘ y from funext fun _ => map_add ..,add_right_comm]
      exact hc.add ix iy
  apply safe_of_gap h hc.nonneg C
  intro t r w
  have e : π ∘ (send L t).val = t.val := by
    funext i; change π (algebraMap K L _) = _
    rw [Algebra.algebraMap_eq_smul_one,map_smul,hπ,smul_eq_mul,mul_one]
  have := project t.toBox (send L t).val r w
  rw [e] at this
  exact this

end

lemma safe_linear [Finite P] [FiniteDimensional K L] (hc : Allowance F c)
    (hb : ∀ φ : L →ₗ[K] K, ∃ D : ℝ, ∀ x, F.logVal (φ x) ≤ l x + D) :
    Safe h c := by
  classical
  cases isEmpty_or_nonempty P
  · exact safe_empty h hc.nonneg
  let := Fintype.ofFinite P
  obtain ⟨π,hπ⟩ := (Algebra.linearMap K L).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap K L).injective)
  let J := Fin (Module.finrank K L)
  let b := Module.finBasis K L
  let f : J ⊕ (P → J) → (L →ₗ[K] K)
    | .inl j => b.coord j
    | .inr u => π.comp (LinearMap.mulRight K (∏ p, b (u p)))
  choose d hd using fun i => hb (f i)
  obtain ⟨D,hD⟩ := (Set.finite_range d).bddAbove
  have e (i) (x) : F.logVal (f i x) ≤ l x + (D : WithBot ℝ) :=
    (hd i x).trans (add_le_add le_rfl (WithBot.coe_le_coe.mpr (hD ⟨i,rfl⟩)))
  exact safe_basis h b π hc (by simpa using LinearMap.congr_fun hπ 1)
    (fun j => e (.inl j)) (fun u => e (.inr u))

end BSD.Flat.Envelope.Extend

/-!
# Algebraic coefficients and Proto

The pre-concentration package for Adelic follows from strong
balance with scaling. We extend finite-place local coefficients
first to the completion (dense extension), then algebraically.
-/

namespace BSD.Flat.Envelope
open H

variable {P K L : Type}

section Norm

variable [NormedField L] [IsUltrametricDist L]

variable (L) in
def normVal (t : ℝ) (ht : 0 < t) : LogVal L :=
  absScaled (NormedField.toAbsoluteValue L) IsUltrametricDist.isNonarchimedean_norm
    t⁻¹ (inv_pos.mpr ht)

lemma normVal_of_ne {t : ℝ} (ht : 0 < t) {x : L} (hx : x ≠ 0) :
    normVal L t ht x = ↑(Real.log ‖x‖ / t) := by
  rw [normVal,absScaled_of_ne _ _ _ hx,div_eq_inv_mul]; rfl

variable [NontriviallyNormedField K] [CompleteSpace K]
variable [NormedAlgebra K L] [Algebra.IsAlgebraic K L]

variable (L) in
lemma algebraic_extend (F : TF P K) {t : ℝ} (ht : 0 < t) (h : F.AtTemp t) :
    ∃ G : TF P L, G.logVal = normVal L t ht ∧ G.pullCoeff (algebraMap K L) = F := by
  apply extend_coeff_finite
  intro Q _ f
  have he : Extend.Compatible (F.pull f) (normVal L t ht) := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · rw [normVal_of_ne ht ((map_ne_zero _).mpr hx),norm_algebraMap',TF.pull_logVal,h x hx]
  obtain ⟨c,hc⟩ := exists_allowance (F.pull f)
  refine Extend.Safe.extend (Extend.safe_of_finite he ?_) hc.nonneg
  intro E hd
  apply Extend.safe_linear _ hc
  intro φ
  obtain ⟨D,hD,hb⟩ := (show E →L[K] K from ⟨φ,φ.continuous_of_finiteDimensional⟩).bound
  refine ⟨Real.log D / t,fun x => ?_⟩
  by_cases hφ : φ x = 0
  · simp [hφ]
  have hx : x ≠ 0 := by rintro rfl; exact hφ (map_zero _)
  rw [TF.pull_logVal,h _ hφ,LogVal.pull_apply,normVal_of_ne ht ((map_ne_zero _).mpr hx),
    ← WithBot.coe_add,WithBot.coe_le_coe,← add_div,add_comm _ (Real.log D)]
  apply div_le_div_of_nonneg_right _ ht.le
  simpa only [Real.log_mul hD.ne' (norm_ne_zero_iff.mpr hx)] using!
    Real.log_le_log (norm_pos_iff.mpr hφ) (hb x)

end Norm

lemma local_extend [Field K] [NumberField K] [Places K]
    (F : TF P K) (v : FPlace K) (t : ℝ) (ht : 0 < t)
    (hF : F.logVal = placeVal v t⁻¹ (inv_pos.mpr ht)) :
    ∃ G : TF P (CAlg v.p), G.pullCoeff (CAlg.embed v) = F ∧ G.AtTemp t := by
  have h (x) (hx : x ≠ 0) :
      F.logVal x = ↑(Real.log ‖algebraMap K v.Completion x‖ / t) := by
    rw [hF,placeVal,absScaled_of_ne _ _ _ hx,div_eq_inv_mul]; rfl
  obtain ⟨G,hG,hT⟩ := F.extend_dense (algebraMap K v.Completion)
    (Places.dense (.inl v)) t ht h
  let : Algebra v.Completion (CPlus v.p) := (CPlus.base v).toRingHom.toAlgebra
  let : NormedAlgebra v.Completion (CPlus v.p) :=
    ⟨fun x y => by
      rw [Algebra.smul_def,norm_mul]
      exact mul_le_mul_of_nonneg_right (CPlus.norm_base v x).le (norm_nonneg y)⟩
  let E := algebraicClosure v.Completion (CPlus v.p)
  have alg : Algebra.IsAlgebraic v.Completion E := algebraicClosure.isAlgebraic ..
  obtain ⟨H,hL,hH⟩ := @algebraic_extend P v.Completion E _ _ _ _ _ alg G t ht hT
  let f : CAlg v.p →+* E := CAlg.incl.codRestrict E fun x =>
    mem_algebraicClosure_iff.mpr ((CAlg.range_incl.mp ⟨x,rfl⟩).tower_top v.Completion)
  refine ⟨H.pullCoeff f,?_,fun x hx => ?_⟩
  · rw [← hG,← hH]
    ext; rfl
  · rw [TF.pullCoeff_logVal,LogVal.pull_apply,hL,normVal_of_ne ht ((map_ne_zero _).mpr hx)]
    rfl

variable [Field K] [NumberField K] [Places K] [Dist P]

public lemma HasBalance.proto {F : TF P K} {dil : ℝ → P → P}
    (h : HasBalance True F) (hF : F.Realizes) (hd : F.Homogeneous dil) :
    Proto dil F := by
  refine ⟨hF,h.triv,hd,?_⟩
  intro t a ha s hs ε he
  have ht : 0 < (t:ℝ) := by exact_mod_cast t.2
  obtain ⟨p,hp,hb⟩ := h.answer_outside (inv_pos.mpr ht) ha s hs
  choose q hq hT using fun v => local_extend (p v) v (t:ℝ) ht (hp v).1.logVal
  refine ⟨q,fun v => ⟨fun x y => ?_,hT v,fun b hloc => ?_⟩,?_⟩
  · rw [← (q v).pullCoeff_dist (CAlg.embed v),hq,(hp v).2 trivial,hF]
  · rw [← TF.pullCoeff_apply,hq]; exact (hp v).1.apply_le hloc
  · simp only [← TF.pullCoeff_real,hq,div_eq_inv_mul]
    exact le_add_of_le_of_nonneg hb he.le

end BSD.Flat.Envelope

end OAI.NumberTheory.BirchSwinnertonDyer
