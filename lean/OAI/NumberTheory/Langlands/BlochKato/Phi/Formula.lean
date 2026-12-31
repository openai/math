module

public import OAI.NumberTheory.Langlands.BlochKato.Phi.Book
public import OAI.NumberTheory.Langlands.BlochKato.Compensate.Interpolation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.Burden
import OAI.NumberTheory.Langlands.Prism.LossDiamond
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.Union

/-!
# Submodularity of the potential

Extends Burden's argument: excess budget across all of the primes
simultaneously. Then apply to ternary choices on ticket legs.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Phi

open _root_.MeasureTheory ArithmeticIntersections Price
open scoped BigOperators NNReal

set_option autoImplicit false

variable {F : GField}

open _root_.Topology Filter Arith

section aggregate

variable {R : Arith} [R.Coherent] {v : R.Place}
  (s : Specialization v) (A : R.Bundle)

/-- Limiting specialization excess. -/
def fund (a b : A.Cut) : ℝ :=
  limUnder atTop (fun d : PosReal => s.excess 0 d A a b)

variable [R.Excess] [s.Good]

lemma limit_fund (hp : s.Prismatic v.len)
    {a b : A.Cut} (ha : A.Rational a) (hb : A.Rational b) :
    Tendsto (fun d : PosReal => s.excess 0 d A a b) atTop (𝓝 (fund s A a b)) := by
  obtain ⟨_,_,_,_,_,_,P,h⟩ := hp A
  have he (d : PosReal) : s.excess 0 d A a b = P.overlap d a b := by
    rw [Specialization.excess, show width 0 d.val = d.val by simp [width,d.property.le]]
    exact h.overlap ..
  have ht := (h.acute ha hb).tendsto
  simp_rw [fund, he, ht.limUnder_eq]
  exact ht

lemma uncross (hp : s.Prismatic v.len)
    {ι : Type} [Fintype ι] {x y : ι → A.Cut} (hx : ∀ i, A.Rational (x i))
    (hy : ∀ i, A.Rational (y i)) (hi : iSupIndep (x ⊔ y)) :
    s.loss A (x ⊔ y) + s.loss A (x ⊓ y) - s.loss A x - s.loss A y ≤
      fund s A (⨆ i, x i) (⨆ i, y i) := by
  obtain ⟨_,_,_,_,_,_,P,h⟩ := hp A
  have hm : P.Proper (x ⊔ y) := ⟨hi,h.finite_rational (fun i => (hx i).sup (hy i))⟩
  have ha i := h.acute (hx i) (hy i)
  obtain ⟨hc, he⟩ := hm.loss_uncross ha
  have fund_eq (a b : A.Cut) (hac : P.Acute a b) : fund s A a b = P.excess a b := by
    have eq (d : PosReal) : s.excess 0 d A a b = P.overlap d a b := by
      rw [Specialization.excess, show width 0 d.val = d.val by simp [width,d.property.le]]
      exact h.overlap ..
    simp_rw [fund, eq, hac.tendsto.limUnder_eq]
  simp_rw [← s.lossAt_len, h.loss]
  rw [fund_eq _ _ hc, he]
  exact sub_le_self _ (Finset.sum_nonneg fun i _ => (ha i).excess_nonneg)

end aggregate

lemma total_fund [Kit] {B : Base} [B.Regular] [B.R.Full] [B.R.Excess]
    {A : B.R.Bundle} (hn : A.Neutral) {a b : A.Cut} (ha : A.Rational a) (hb : A.Rational b)
    (bad : Finset Nat.Primes) :
    (∑ p : bad, fund (B.prime p).canSpec A a b) ≤
      (A.height a).toReal + (A.height b).toReal -
        ((A.height (a ⊔ b)).toReal + (A.height (a ⊓ b)).toReal) := by
  have ht (p : bad) := limit_fund _ A ((B.prime p).canSpec.has_prismatic .total) ha hb
  refine le_of_tendsto' (tendsto_finsetSum _ (fun i _ => ht i)) (fun d => ?_)
  have h := sum_weight_mul_excess_le (v := fun p : bad => B.prime p)
    (fun _ _ ne => B.coprime_prime (fun e => ne (Subtype.ext e)))
    (fun _ => Place.canSpec _) Finset.univ (fun _ => 0) (fun _ => d) ha hb
  simp only [B.weight_prime, one_mul] at h
  refine h.trans (le_of_eq ?_)
  simp_rw [← hn.debit_eq, Bundle.debit]
  ring

open Compensate

section layout
variable {R : Arith} [R.Coherent] {Y : R.Bundle}

def Ticket.flat (b : ℝ) : Ticket Y :=
  ⟨.constant 0, fun _ => b⟩

def Ticket.pick (t : Ticket Y) (C : ℝ) : Fin 3 → Ticket Y :=
  ![.flat 0, t, .flat C]

def layout (C : ℝ) (T : F.G → Ticket Y) (x : Config F.G) : F.G → Ticket Y :=
  fun g => (T g).pick C (x g)

variable {C : ℝ} {T : F.G → Ticket Y}

lemma Ticket.flat_good (hy : Y.Neutral) {b : ℝ} (hb : b ∈ Set.Icc 0 C) :
    (Ticket.flat b : Ticket Y).Good C where
  clear := hy.clearRay_const _
  mono := monotone_const
  fin := Set.finite_range_const
  bounds _ := hb

lemma Tickets.layout (hT : Tickets C T) (hy : Y.Neutral) (hC : 0 ≤ C) (x : Config F.G) :
    Tickets C (layout C T x) := by
  intro g
  unfold Phi.layout
  generalize x g = i
  fin_cases i
  · exact Ticket.flat_good hy ⟨le_rfl, hC⟩
  · exact hT g
  · exact Ticket.flat_good hy ⟨hC, le_rfl⟩

end layout

namespace Wheel

variable {B : Base} [B.R.Full] (W : Wheel B F)

lemma leg_flat (a : Profile F.G) (b : ℝ) :
    W.leg a (.flat b) = (Sb.pair W.X.gen W.Y.gen).left (W.S (b.toNNReal • a)) :=
  by simp [leg, Ticket.flat]

namespace Good

open Langlands

variable {W} (hw : W.Good) {C : ℝ}

include hw

lemma leg_zero (a : Profile F.G) : W.leg a (.flat 0) = ⊥ := by
  simp [leg_flat, hw.hs.slot_zero]

lemma leg_pick (a : Profile F.G) {t : Ticket W.Y} (ht : t.Good C) :
    Monotone (fun i => W.leg a (t.pick C i)) := by
  refine Fin.monotone_iff_le_succ.mpr fun i => ?_
  fin_cases i
  · exact (hw.leg_zero a).le.trans bot_le
  · exact (hw.leg_le a ht).trans (W.leg_flat ..).ge

variable {T : F.G → Ticket W.Y} (hT : Tickets C T)
include hT

lemma legs_sup (L : Split F) (x y) :
    W.legs L (layout C T (x ⊔ y)) = W.legs L (layout C T x) ⊔ W.legs L (layout C T y) := by
  funext i
  exact (hw.leg_pick (L.a i) (hT (L.r i))).map_sup (x _) (y _)

lemma legs_inf (L : Split F) (x y) :
    W.legs L (layout C T (x ⊓ y)) = W.legs L (layout C T x) ⊓ W.legs L (layout C T y) := by
  funext i
  exact (hw.leg_pick (L.a i) (hT (L.r i))).map_inf (x _) (y _)

variable {f : F.G → Profile F.G} (hf : Shape f W.w C)
include hf

lemma total_sup (x y) :
    W.total f (layout C T (x ⊔ y)) = W.total f (layout C T x) ⊔ W.total f (layout C T y) := by
  simp_rw [hw.total_eq hf hf.whole_good (hT.layout hw.hy hf.nonneg _)]
  rw [hw.legs_sup hT]
  exact iSup_sup_eq ..

lemma total_inf (x y) :
    W.total f (layout C T (x ⊓ y)) = W.total f (layout C T x) ⊓ W.total f (layout C T y) := by
  have ht := hT.layout hw.hy hf.nonneg
  simp_rw [hw.total_eq hf hf.whole_good (ht _)]
  rw [hw.legs_inf hT]
  exact ((hw.cap_indep hf hf.whole_good).meet
    (hw.cap_le_bound _ (ht x)) (hw.cap_le_bound _ (ht y))).symm

variable [Kit] [B.Regular] [B.R.Ambient] [B.R.Excess]
  {bad : Finset Nat.Primes} {L : bad → Split F}

lemma submod (hp : Plan f bad L) (x y) :
    W.phi f bad L (layout C T (x ⊔ y)) + W.phi f bad L (layout C T (x ⊓ y)) ≤
      W.phi f bad L (layout C T x) + W.phi f bad L (layout C T y) := by
  have ht := hT.layout hw.hy hf.nonneg
  have h (p : bad) :
      W.loss p (L p) (layout C T (x ⊔ y)) + W.loss p (L p) (layout C T (x ⊓ y))
      - W.loss p (L p) (layout C T x) - W.loss p (L p) (layout C T y) ≤
      fund (B.prime p).canSpec W.Z (W.total f (layout C T x)) (W.total f (layout C T y)) := by
    unfold loss
    simp_rw [hw.total_eq hf (hp.good p) (ht _)]
    rw [hw.legs_sup hT, hw.legs_inf hT]
    apply uncross _ _ ((B.prime p).canSpec.has_prismatic .total)
      (hw.leg_rational hf (hp.good p) (ht x)) (hw.leg_rational hf (hp.good p) (ht y))
    rw [← hw.legs_sup hT]
    exact hw.legs_indep hf (hp.good p) (ht _)
  have hs := (Finset.sum_le_sum (fun i _ => h i)).trans
    (total_fund hw.neutral (hw.rational hf (ht x)) (hw.rational hf (ht y)) bad)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hs
  unfold phi
  rw [hw.total_sup hT hf, hw.total_inf hT hf]
  linarith only [hs]

open Function in
lemma dr [DecidableEq F.G] (hp : Plan f bad L) :
    DR (fun x => W.phi f bad L (layout C T x)) := by
  intro x y i t hy he ht
  have h₁ : x ⊔ update y i t = update x i t := by
    funext j
    rw [Pi.sup_apply]
    by_cases e : j = i
    · rw [e, update_self, update_self, sup_eq_right.mpr ht]
    rw [update_of_ne e, update_of_ne e, sup_eq_left.mpr (hy j)]
  have h₂ : x ⊓ update y i t = y := by
    funext j
    rw [Pi.inf_apply]
    by_cases e : j = i
    · rw [e, update_self, inf_eq_left.mpr ht, he]
    rw [update_of_ne e, inf_eq_right.mpr (hy j)]
  have h := hw.submod hT hf hp x (update y i t)
  rw [h₁, h₂] at h
  dsimp only
  linarith only [h]

end Good
end Wheel
end OAI.NumberTheory.Langlands.BlochKato.Phi

/-!
# Price representation by submodular interpolation
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Phi

open _root_.MeasureTheory ArithmeticIntersections Price
open scoped BigOperators NNReal

set_option autoImplicit false

variable {F : GField}

open Compensate Function

section
variable {ι : Type*} [DecidableEq ι] {edge : ι → ι → Prop} {A B : Config ι → ℝ}

private lemma add_sparse (ha : Sparse edge A) (hb : Sparse edge B) :
    Sparse edge (fun x => A x + B x) := by
  intro i j h n x t
  dsimp only
  linarith only [ha h n x t, hb h n x t]

private lemma sub_sparse (ha : Sparse edge A) (hb : Sparse edge B) :
    Sparse edge (fun x => A x - B x) := by
  intro i j h n x t
  dsimp only
  linarith only [ha h n x t, hb h n x t]

private lemma mul_sparse (c : ℝ) (ha : Sparse edge A) :
    Sparse edge (fun x => c * A x) := by
  intro i j h n x t
  dsimp only
  rw [← mul_sub, ← mul_sub, ha h n]

private lemma div_sparse (c : ℝ) (ha : Sparse edge A) :
    Sparse edge (fun x => A x / c) := by
  intro i j h n x t
  dsimp only
  rw [← sub_div, ← sub_div, ha h n]

private lemma sum_sparse {α : Type*} [Fintype α] {D : α → Config ι → ℝ}
    (hd : ∀ a, Sparse edge (D a)) :
    Sparse edge (fun x => ∑ a, D a x) := by
  intro i j h n x t
  dsimp only
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun a _ => hd a h n x t)

private lemma unary (g : ι) (f : Fin 3 → ℝ) :
    Sparse edge (fun x => f (x g)) := by
  intro i j he _ x t
  by_cases e : g = i
  · simp [e, he]
  · simp [e]

private lemma binary (col : ι → Bool) (g h : ι) (ne : col g ≠ col h)
    (f : Fin 3 → Fin 3 → ℝ) :
    Sparse (fun i j => col i ≠ col j) (fun x => f (x g) (x h)) := by
  intro i j he n x t
  replace n := not_ne_iff.mp n
  by_cases e : g = i
  · subst i
    have hg : h ≠ g := fun e => ne (congrArg _ e.symm)
    have hj : h ≠ j := fun e => ne (n.trans (congrArg _ e.symm))
    simp [he, hg, hj]
  by_cases e' : h = i
  · subst i
    have hj : g ≠ j := fun eq => ne ((congrArg _ eq).trans n.symm)
    simp [he, e, hj]
  simp [e, e']

end

def Flip (c : F.G) (col : F.G → Bool) : Prop :=
  ∀ g σ, col g ≠ col (nbr c g σ)

section

variable {R : Arith} [R.Coherent] {Y : R.Bundle}
  {col : F.G → Bool}

lemma Flip.sparse [DecidableEq F.G] {c : F.G} (hc : Flip c col)
    (w C : ℝ) (f : F.G → Profile F.G) (T : F.G → Ticket Y) :
    Sparse (fun i j => col i ≠ col j)
      (fun x => predict f w c (layout C T x)) := by
  unfold predict layout
  simp_rw [Finset.expect_eq_sum_div_card]
  apply add_sparse
  · exact mul_sparse _ (sum_sparse fun g =>
      unary g (fun i => (f g).moment * ((T g).pick C i).mean))
  apply div_sparse
  apply div_sparse
  apply sum_sparse
  intro g
  apply sub_sparse
  · exact unary g (fun i => diag f g * ((T g).pick C i).m2)
  apply div_sparse
  apply sum_sparse
  intro σ
  exact binary col g _ (hc g σ)
    (fun i j => kernel f g (nbr c g σ) * ((T g).pick C i).pair ((T (nbr c g σ)).pick C j))

variable {C : ℝ} {T : F.G → Ticket Y}

lemma coreJoint (hT : Tickets C T) (hy : Y.Neutral) (hC : 0 ≤ C)
    {x : Config F.G} (hx : Core (fun i j => col i ≠ col j) x) :
    Nonempty (Joint C (layout C T x)) := by
  have ex b : ∃ k, ∀ g, col g = b → x g = 1 → g = k := by
    by_cases e : ∃ g, col g = b ∧ x g = 1
    · obtain ⟨k, he, hxk⟩ := e
      exact ⟨k, fun g hg hxg => by_contra fun ne =>
        hx g k ne hxg (by simp [hxk]) (hg.trans he.symm)⟩
    exact ⟨1, fun g hg hxg => (e ⟨g, hg, hxg⟩).elim⟩
  choose k hk using ex
  let M b := (T (k b)).m
  let G := (M false).pairGrid (M true)
  have hm b : ∃ t, G.Realizes (M b) t := by
    cases b
    · exact ⟨_, Score.realizes_fst ..⟩
    · exact ⟨_, Score.realizes_snd ..⟩
  have hr g : ∃ t, G.Realizes (layout C T x g).m t := by
    unfold layout
    generalize e : x g = i
    fin_cases i
    · exact ⟨_, G.realizes_constant 0⟩
    · change ∃ t, G.Realizes (T g).m t
      rw [hk _ _ rfl e]
      exact hm _
    · exact ⟨_, G.realizes_constant 0⟩
  choose t ht using hr
  exact ⟨⟨_, G, t, hT.layout hy hC x,
    (hT _).ray.pairGrid (hT _).ray hy, ht⟩⟩

end

/-- Exact price after compensation. -/
theorem Wheel.Good.formula [Kit] {B : Base} [B.Regular] [B.R.Full] [B.R.Ambient] [B.R.Excess]
    {W : Wheel B F} (hw : W.Good)
    {f : F.G → Profile F.G} {C : ℝ} (hf : Shape f W.w C)
    {bad : Finset Nat.Primes} {L : bad → Split F} (hp : Plan f bad L)
    {T : F.G → Ticket W.Y} (hT : Tickets C T)
    {c : F.G} (hc : Mirror c) {col : F.G → Bool} (flip : Flip c col) :
    W.phi f bad L T = predict f W.w c T := by
  classical
  have := interpolate (hw.dr hT hf hp) (flip.sparse W.w C f T)
    (fun x hx => (coreJoint hT hw.hy hf.nonneg hx).elim (fun J =>
      hw.phi_joint hf J hp hc)) (fun _ => 1)
  exact this

end OAI.NumberTheory.Langlands.BlochKato.Phi

/-!
# From imaginary quadratic to opposite hues
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Phi

open _root_.MeasureTheory ArithmeticIntersections Price
open scoped BigOperators NNReal

set_option autoImplicit false

variable {F : GField}

open _root_.NumberField ComplexEmbedding

def Sunset (c : AbsGal ℚ) : Prop :=
  ∃ φ : AlgClosure ℚ →+* ℂ, ComplexEmbedding.IsConj φ c

theorem exists_sunset : ∃ c, Sunset c := by
  let φ : AlgClosure ℚ →+* ℂ := (IsAlgClosed.lift (R := ℚ)).toRingHom
  obtain ⟨σ, hσ⟩ := exists_comp_symm_eq_of_comp_eq (k := ℚ) φ (conjugate φ)
    (Subsingleton.elim ..)
  exact ⟨σ.symm, φ, hσ.symm⟩

namespace Sunset

variable {c : AbsGal ℚ} (hc : Sunset c)

include hc

lemma mirror (F : GField) : Mirror (F.proj c) := by
  obtain ⟨φ, hφ⟩ := hc
  refine ⟨φ.comp F.emb, RingHom.ext fun x => ?_⟩
  change star (φ (F.emb x)) = φ (F.emb ((F.proj c) x))
  rw [F.emb_proj, hφ.eq]

/-- Lift the neighbor-step involution to an absolute complex conjugation. -/
lemma step (F : GField) (σ : F.G) :
    ∃ d, Sunset d ∧ F.proj d = (σ * F.proj c * σ⁻¹)⁻¹ := by
  obtain ⟨u, rfl⟩ := F.surjective_proj σ
  obtain ⟨φ, hφ⟩ := hc
  exact ⟨((u⁻¹)⁻¹ * c * u⁻¹)⁻¹, ⟨_, (hφ.comp u⁻¹).symm⟩, by simp⟩

variable {K : GField} (hk : ImagQuad K) (h : K ≤ F)

include hk

lemma different (g σ : F.G) :
    GField.res h g ≠ GField.res h (nbr (F.proj c) g σ) := by
  obtain ⟨φ, hφ⟩ := hc.mirror K
  have hn : K.proj c ≠ 1 := by
    rw [isConj_ne_one_iff hφ]
    exact InfinitePlace.isComplex_mk_iff.mp (hk.2.isComplex _)
  rw [nbr, map_mul, map_mul, map_mul, map_inv, GField.res_proj]
  exact fun e => hn (by
    apply mul_left_cancel (a := GField.res h σ)
    rw [mul_one, ← mul_inv_eq_one]
    exact mul_left_cancel (e.symm.trans (mul_one _).symm))

include h

lemma flip : ∃ col, Flip (F.proj c) col := by
  have cd : Fintype.card K.G = 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact (IsGalois.card_aut_eq_finrank ℚ K).trans hk.1
  let e : K.G ≃ Bool := Fintype.equivOfCardEq (by rw [cd]; simp)
  exact ⟨fun g => e (GField.res h g), fun g σ => e.injective.ne (hc.different hk h g σ)⟩

end Sunset
end OAI.NumberTheory.Langlands.BlochKato.Phi
