module
public import OAI.NumberTheory.HeckeWeil.T.Extract.Fair

/-!
# Soft envelope
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis (soft)
open scoped Classical OAI.NumberTheory.ExtendedRiemannHypothesis

namespace Pan

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K] [NumberField K]

variable {v : Place K} {t : ℝ} (H : ExactPrice E K) (k : Coeff v) (ht : 0 < t)
local notation "C" => k.tariff ht

variable {X : Type} (w : ℝ)

/-- An atom: scalar times global tensor. -/
def piece (T : X → K) (a : k.F) : X → k.F := a • (k.emb ∘ T)

variable [Finite X]

/-- Asking price: exact price plus thermal size. -/
def bid (L : Layout E X) (T : X → K) (a : k.F) :=
  H.val L T + (C).mass (piece k T a)

/-- Assemble atoms by addition, charging via softmax. -/
def offers (L : Layout E X) (T : X → k.F) : Set (WithBot ℝ) :=
  {b | ∃ (I : Type) (_ : Fintype I) (U : I → X → K) (a : I → k.F),
    (∑ i, piece k (U i) (a i)) = T ∧
    soft w (fun i => bid H k ht L (U i) (a i)) = b}

/-- Envelope pricing. -/
def book : Book E k.F where
  val L T := sInf (offers H k ht w L T)

local notation "p" => book H k ht w
local notation "B" => bid H k ht

lemma offers_ne (L : Layout E X) (T) : (offers H k ht w L T).Nonempty := by
  let := Fintype.ofFinite X
  refine ⟨_, X, inferInstance, fun i x => if x = i then 1 else 0, T, ?_, rfl⟩
  ext
  simp [piece, apply_ite k.emb]

lemma mem_closure (L : Layout E X) (T) :
    (p).val L T ∈ closure (offers H k ht w L T) :=
  csInf_mem_closure (offers_ne ..) (OrderBot.bddBelow _)

lemma le_bid (L : Layout E X) (T) (a) : (p).val L (piece k T a) ≤ B L T a :=
  csInf_le (OrderBot.bddBelow (offers H k ht w _ _))
    ⟨Unit, inferInstance, fun _ => T, fun _ => a,
      by simp, by rw [OAI.NumberTheory.ExtendedRiemannHypothesis.soft_const]; simp⟩

variable {w}

lemma softBook (hw : 0 ≤ w) : Soft w p := by
  intro X I _ _ L T
  let s := Set.pi Set.univ (fun i => offers H k ht w L (T i))
  have hc : (fun i => (p).val L (T i)) ∈ closure s := by
    rw [show closure s = _ from closure_pi_set _ _]
    exact fun _ _ => mem_closure H k ht w L _
  refine (isClosed_le continuous_const (OAI.NumberTheory.ExtendedRiemannHypothesis.continuous_soft hw)).closure_subset_iff.mpr ?_ hc
  intro b hb
  choose J _ U a eq cost using fun i => hb i (Set.mem_univ i)
  refine csInf_le (OrderBot.bddBelow (offers H k ht w _ _))
    ⟨Sigma J, inferInstance, fun i => U i.1 i.2, fun i => a i.1 i.2, ?_, ?_⟩
  · simp only [Fintype.sum_sigma, eq]
  · rw [OAI.NumberTheory.ExtendedRiemannHypothesis.soft_sigma]
    simp only [cost]

lemma induction (hw : 0 ≤ w) (L : Layout E X) (f : (X → k.F) → WithBot ℝ)
    (a : WithBot ℝ)
    (hs : ∀ {I : Type} [Fintype I] (T), f (∑ i : I, T i) ≤ soft w (f ∘ T))
    (ha : ∀ T b, f (piece k T b) ≤ B L T b + a)
    (T) :
    f T ≤ (p).val L T + a := by
  refine (isClosed_le continuous_const (continuous_id.add continuous_const)).closure_subset_iff.mpr
    ?_ (mem_closure H k ht w L T)
  rintro _ ⟨I, _, U, b, rfl, rfl⟩
  apply (hs _).trans
  rw [Pi.add_apply, id_eq, ← OAI.NumberTheory.ExtendedRiemannHypothesis.soft_add_const]
  exact OAI.NumberTheory.ExtendedRiemannHypothesis.soft_mono hw fun _ => ha _ _

lemma submul (hw : 0 ≤ w) {Y : Type} [Finite Y] (L : Layout E X) (M : Layout E Y) (T U) :
    (p).val (L.prod M) (tmul T U) ≤ (p).val L T + (p).val M U := by
  refine induction H k ht hw L (fun V => (p).val (L.prod M) (tmul V U)) _ ?_ ?_ T
  · intro I _ V
    rw [show tmul (∑ i, V i) U = ∑ i, tmul (V i) U by ext; simp [Finset.sum_mul]]
    exact softBook H k ht hw _ _
  intro V a
  rw [add_comm]
  refine induction H k ht hw M (fun W => (p).val (L.prod M) (tmul (piece k V a) W)) _ ?_ ?_ U
  · intro I _ W
    rw [show tmul (piece k V a) (∑ i, W i) = ∑ i, tmul (piece k V a) (W i) by
      ext; simp [Finset.mul_sum]]
    exact softBook H k ht hw _ _
  intro W b
  have e : tmul (piece k V a) (piece k W b) = piece k (tmul V W) (a * b) := by
    ext; simp [piece]; ring
  rw [e, add_comm]
  refine (le_bid ..).trans ?_
  rw [bid, H.val_tmul, ← e, Tariff.mass_tmul, add_add_add_comm]
  exact le_rfl

lemma fair (hc : (C).c ≤ w) : Fair H k ht p := by
  have hw := (C).c_nonneg.trans hc
  refine {upper := ?_, scalar := ?scale, inherit_bound := ?lin, burst := ?burst}
  · intro X _ L T
    simpa [bid, piece] using le_bid H k ht w L T 1
  case scale =>
    intro X _ L a T
    refine induction H k ht hw L (fun V => (p).val L (a • V)) _ ?_ ?_ T
    · intro I _ V
      rw [Finset.smul_sum]
      exact softBook H k ht hw _ _
    intro V b
    have e : a • piece k V b = piece k V (a * b) := (mul_smul ..).symm
    rw [e]
    refine (le_bid ..).trans ?_
    rw [bid, bid, ← e, Tariff.mass_smul, add_comm ((C).scalar a), ← add_assoc]
  case lin =>
    intro X Y _ _ L M A a ha T
    refine induction H k ht hw L (fun V => (p).val M (mv (A.map k.emb) V)) _ ?_ ?_ T
    · intro I _ V
      rw [mv_sum]
      exact softBook H k ht hw _ _
    intro V b
    have e : mv (A.map k.emb) (piece k V b) = piece k (mv A V) b := by
      rw [piece, piece, mv_smul]
      let := Fintype.ofFinite X
      congr 1
      ext y
      simp [mv, finsum_eq_sum_of_fintype]
    rw [e]
    refine (le_bid ..).trans ?_
    rw [bid, bid, ← e, add_add_add_comm (H.val L V)]
    exact add_le_add (ha.bound _) ((C).mass_mv ..)
  case burst =>
    intro X Y I _ _ _ _ L M f hf inj T U eq
    have c := (C).c_nonneg
    let := Fintype.ofFinite X
    let := Fintype.ofFinite Y
    rw [← OAI.NumberTheory.ExtendedRiemannHypothesis.soft_const, show (fun _ : I => (p).val M U) = fun i => (p).val M (T ∘ f i) by
      funext i; rw [eq], ← add_zero ((p).val L T)]
    refine induction H k ht hw L (fun V => soft _ (fun i => (p).val M (V ∘ f i))) _ ?_ ?_ T
    · intro J _ V
      refine le_trans ?_ (soft_mix c hc (fun i j => (p).val M (V j ∘ f i)))
      refine OAI.NumberTheory.ExtendedRiemannHypothesis.soft_mono c fun i => ?_
      rw [show (∑ j, V j) ∘ f i = ∑ j, V j ∘ f i by ext; simp]
      exact softBook H k ht hw _ _
    intro V a
    rw [add_zero, bid]
    calc
      _ ≤ soft (C).c (fun i => H.val L V + (C).mass (piece k V a ∘ f i)) := by
        refine OAI.NumberTheory.ExtendedRiemannHypothesis.soft_mono c fun i => (le_bid H k ht w M (V ∘ f i) a).trans
          (add_le_add ?_ le_rfl)
        have g := Price.Cost.bound (H.cost_free ((IsLocal.one L).submatrix (hf i) L.local_id)) V
        unfold mv at g
        simpa [Matrix.one_apply, finsum_eq_sum_of_fintype, Function.comp_def] using! g
      _ ≤ _ := by
        rw [soft_const_add]
        refine add_le_add le_rfl ?_
        simp_rw [Tariff.mass_eq]
        rw [← soft_prod _ (fun z : I × Y => (C).scalar ((piece k V a ∘ f z.1) z.2))]
        exact soft_inj c (fun i x => f i.1 i.2 = x) (fun i _ => ⟨_, rfl, le_rfl⟩)
          (fun _ _ _ e d => inj (e.trans d.symm))

lemma mass_le (hc : (C).c + (C).c ≤ w) (L : Layout E X) (T) :
    (C).mass T ≤ (p).val L T := by
  let := Fintype.ofFinite X
  have hn := add_nonneg (C).c_nonneg (C).c_nonneg
  rw [← add_zero ((p).val L T)]
  refine induction H k ht (hn.trans hc) L _ _ ?_ ?_ T
  · intro I _ V
    exact ((C).mass_sum V).trans (soft_mono_width hn hc _)
  intro V a
  rw [bid, add_zero]
  by_cases h : V = 0
  · rw [show piece k V a = 0 by ext; simp [piece, h], Tariff.mass_zero]; exact bot_le
  obtain ⟨x, hx⟩ := Function.ne_iff.mp h
  apply le_add_of_nonneg_left
  exact (Tariff.cold_scalar hx).symm.le.trans (H.rules.entry L V x)

lemma shape (hw : 0 < w) (hc : (C).c + (C).c ≤ w) : Shape p w := by
  have hf := fair H k ht ((le_add_of_nonneg_right (C).c_nonneg).trans hc)
  refine ⟨hw, softBook H k ht hw.le, ?_, fun e h => hf.pull h e.injective,
    submul H k ht hw.le⟩
  let L := Layout.subsingle E Unit
  have ex : H.val L 1 = 0 := by
    rw [show (1 : Unit → K) = Pi.single () 1 by ext ⟨⟩; simp]
    exact (H.rules.val_single L () 1).trans (Tariff.scalar_one _)
  have em : (C).mass (1 : Unit → k.F) = 0 := by
    rw [show (1 : Unit → k.F) = Pi.single () 1 by ext ⟨⟩; simp,
      Tariff.mass_single, Tariff.scalar_one]
  have u := hf.upper L 1
  rw [show k.emb ∘ (1 : Unit → K) = 1 by ext; simp, ex, em, add_zero] at u
  exact le_antisymm u (em.symm.le.trans (mass_le H k ht hc L _))

end Pan

end OAI.NumberTheory.HeckeWeil.T
