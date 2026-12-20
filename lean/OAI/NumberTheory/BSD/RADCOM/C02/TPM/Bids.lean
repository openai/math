module

public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Spine
public import OAI.NumberTheory.HeckeWeil.T.Norm.Mass
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Ice
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Thermal
import OAI.NumberTheory.HeckeWeil.T.Extract.Descend
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace

/-!
# Local thermal bids

For Warmup. Adapted from HW.T.Extract.{Fair,Rules,Hull,Descend,Package}
and Cloud.Feasible, including code. Arbitrary site geometry; our
`Fair` drops full cost inheritance; specialize to RC flavors and QPrice
at the end.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.TPM

open OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.Config (Flavor)
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.HeckeWeil.T hiding Fair
open Filter
open OAI.NumberTheory.ExtendedRiemannHypothesis (soft scaleBot)
open scoped Classical OAI.NumberTheory.ExtendedRiemannHypothesis

variable {E K F : Type} [Field K] [Field F] (H : Ice E K)

section
variable (e : K →+* F) (C : Tariff F)

/-- Density for arch tariffs. -/
def DenseArch : Prop :=
  C.arch → ∃ (_ : TopologicalSpace F) (_ : IsTopologicalRing F),
    DenseRange e ∧ Continuous C.scalar

/-- Upper bounds, cost inheritance and a burst rule: local extraction of
many disjoint identical copies yields a lower bound (at infinity the copies
pay a bonus reflecting the thermal Euclidean size). -/
structure Fair (p : Book E F) : Prop where
  upper {X : Type} [Finite X] (L : Layout E X) (T : X → K) :
    p.val L (e ∘ T) ≤ H.val L T + C.mass (e ∘ T)
  free {X Y : Type} [Finite X] [Finite Y]
      {L : Layout E X} {M : Layout E Y} {A : Matrix Y X K} (h : IsLocal L M A) (T) :
    p.val M (mv (A.map e) T) ≤ p.val L T + C.feeOp (A.map e)
  move {X Y : Type} [Finite X] [Finite Y] (L : Layout E Y) (a b : E) (T) :
    p.val ((Layout.atom b X).prod L) T ≤
      p.val ((Layout.atom a X).prod L) T + ↑(H.dist a b * Real.log (Nat.card X))
  burst {X Y I : Type} [Finite X] [Finite Y] [Fintype I] [Nonempty I]
      {L : Layout E X} {M : Layout E Y} (f : I → Y → X)
      (hf : ∀ i, M.Local L (f i))
      (inj : Function.Injective (Function.uncurry f))
      {T U} (eq : ∀ i, T ∘ f i = U) :
    p.val M U + ↑(C.c * Real.log (Fintype.card I)) ≤ p.val L T
  scalar {X : Type} [Finite X] (L : Layout E X) (a : F) (T) :
    p.val L (a • T) ≤ p.val L T + C.scalar a

namespace Fair

open scoped Kronecker
variable {H e C} {p : Book E F} (h : Fair H e C p)
include h
variable {X Y : Type} [Finite X] [Finite Y]

lemma pull {L : Layout E X} {M : Layout E Y} {f} (hf : M.Local L f)
    (inj : Function.Injective f) (T) :
    p.val M (T ∘ f) ≤ p.val L T := by
  simpa using h.burst (fun _ : Unit => f) (fun _ => hf)
    (fun _ _ e => Prod.ext (by subsingleton) (inj e)) (T := T) (fun _ => rfl)

lemma val_smul (L : Layout E X) (a : F) (T) :
    p.val L (a • T) = C.scalar a + p.val L T := by
  rw [add_comm]
  apply le_antisymm (h.scalar ..)
  by_cases ha : a = 0
  · simp [ha]
  have g := add_le_add (h.scalar L a⁻¹ (a • T)) (le_refl (C.scalar a))
  rwa [inv_smul_smul₀ ha, add_assoc, ← Tariff.scalar_mul, inv_mul_cancel₀ ha, Tariff.scalar_one,
    add_zero] at g

lemma val_zero (L : Layout E X) : p.val L 0 = ⊥ := by
  simpa using h.val_smul L 0 0

lemma eq_bot (hu : p.val (Layout.subsingle E Unit) 1 = 0) {L : Layout E X} {T} :
    p.val L T = ⊥ ↔ T = 0 := by
  refine ⟨fun hz => funext fun x => ?_, by rintro rfl; exact h.val_zero _⟩
  have le := h.pull ((Layout.subsingle E Unit).local_const L x)
    (Function.injective_of_subsingleton _) T
  rw [hz, show T ∘ (fun _ : Unit => x) = T x • (1 : Unit → F)
      from funext fun _ => (mul_one _).symm, h.val_smul, hu, add_zero] at le
  simpa using le

lemma iso {L : Layout E X} {M : Layout E Y} {T U} (e : X ≃ Y)
    (r : ∀ a x y, L.rel a x y ↔ M.rel a (e x) (e y))
    (hm : ∀ x, T x = U (e x)) : p.val L T = p.val M U := by
  rw [show T = U ∘ e from funext hm]
  apply le_antisymm
  · exact h.pull (fun _ _ _ => (r ..).mp) e.injective U
  · have f : M.Local L e.symm := fun _ _ _ v => (r ..).mpr (by simpa)
    simpa [Function.comp_def] using h.pull f e.symm.injective (U ∘ e)

lemma stable {L : Layout E X} {M : Layout E Y} {A : Matrix Y X K} (ha : IsLocal L M A)
    {Z : Type} [Finite Z] [DecidableEq Z] (N : Layout E Z) (T) :
    p.val (M.prod N) (mv (A.map e ⊗ₖ (1 : Matrix Z Z F)) T) ≤
      p.val (L.prod N) T + C.feeOp (A.map e) := by
  have b := h.free (ha.kron (.one N)) T
  rw [show (A ⊗ₖ (1 : Matrix Z Z K)).map e =
      A.map e ⊗ₖ (1 : Matrix Z Z F) by ext; simp [Matrix.one_apply, apply_ite e]] at b
  exact b.trans (add_le_add le_rfl (C.feeOp_kron_one _))

lemma minor {w : ℝ} {q} (hq : Minor p w q) : Fair H e C q where
  upper L T := (hq.le _ _).trans (h.upper L T)
  free ha T := by
    rw [← add_zero (q.val _ _)]
    apply hq.lift
    intro Z _ N V
    simpa only [mv_kron_tmul, one_mv, add_zero] using h.stable ha N (tmul T V)
  move := by
    intro X Y _ _ L a b T
    rw [← add_zero (q.val _ _)]
    apply hq.lift
    intro Z _ N V
    let U := tmul T V ∘ (Equiv.prodAssoc ..).symm
    have iso d : p.val (((Layout.atom d X).prod L).prod N) (tmul T V) =
        p.val ((Layout.atom d X).prod (L.prod N)) U :=
      h.iso (Equiv.prodAssoc ..) (by simp [and_assoc]) (fun _ => rfl)
    rw [iso, iso, add_zero]
    exact h.move ..
  scalar L a T := by
    rw [← add_zero (q.val _ _)]
    apply hq.lift
    intro Z _ N V
    rw [add_zero, show tmul (a • T) V = a • tmul T V from funext fun _ => mul_assoc ..]
    exact h.scalar ..
  burst := by
    intro X Y I _ _ _ _ L M f hf inj T U eq
    rw [← add_zero (q.val L T)]
    apply hq.lift
    intro Z _ N V
    rw [add_zero]
    refine h.burst (L := L.prod N) (M := M.prod N) (fun i yz => (f i yz.1, yz.2))
      (fun i _ _ _ e => ⟨hf i _ e.1, e.2⟩) ?_ ?_
    · rintro ⟨i, y, z⟩ ⟨j, y', z'⟩ he
      obtain ⟨g, rfl⟩ : f i y = f j y' ∧ z = z' := Prod.mk.inj he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (inj (a₁ := (i, y)) (a₂ := (j, y')) g)
      rfl
    · intro i
      rw [← eq i]; rfl

lemma bits (hc : ¬C.arch) {L : Layout E X} {M : Layout E Y} {B}
    (hb : Box (M.prod L).view B) (T) :
    p.val M (fun y => ∑ᶠ x, B.indicator (fun _ => T x) (y, x)) ≤ p.val L T := by
  let A : Matrix Y X K := Matrix.of fun y x => B.indicator (fun _ => 1) (y, x)
  have e : (fun y => ∑ᶠ x, B.indicator (fun _ => T x) (y, x)) = mv (A.map e) T := by
    ext y
    unfold mv
    refine finsum_congr fun x => ?_
    by_cases d : (y, x) ∈ B <;> simp [A, d]
  rw [e]
  refine (h.free (A := A) (box_pure hb) T).trans (add_le_of_nonpos_right ?_)
  refine C.feeOp_ultra hc fun y x => ?_
  by_cases d : (y, x) ∈ B <;> simp [A, d]

theorem val_mv (hd : DenseArch e C) {r w} (hw : 0 ≤ w) (hm : Minor r w p)
    {L : Layout E X} {M : Layout E Y} {A : Matrix Y X F} (ha : IsLocal L M A) (T) :
    p.val M (mv A T) ≤ p.val L T + C.feeOp A := by
  by_cases hc : C.arch
  · obtain ⟨_, _, hd, cs⟩ := hd hc
    refine ha.induction e hd
      (P := fun B => p.val M (mv B T) ≤ p.val L T + C.feeOp B) ?_ (fun _ e => h.free e T)
    have cq : Continuous (p.val M) :=
      continuous_of_sum_rule cs hw (hm.soft M) fun _ _ => (h.val_smul ..).le
    refine isClosed_le (cq.comp ?_) (continuous_const.add (Tariff.continuous_feeOp cs))
    let := Fintype.ofFinite X
    exact continuous_pi fun y => by simp_rw [mv_apply]; fun_prop
  · refine ultra_mv hw ?_ hm.soft h.scalar (h.bits hc) ha T
    refine ⟨h.iso, hm.mul, ?_⟩
    intro X _ _ L
    refine (h.iso (M := Layout.subsingle E Unit) (U := 1)
      (Equiv.equivPUnit X) ?_ (fun _ => rfl)).trans hm.unit
    intro a x y
    rw [Subsingleton.elim x y]
    simp

end Fair

namespace Pan

variable {X : Type} (w : ℝ)

/-- An atom: scalar times global tensor. -/
def piece (T : X → K) (a : F) : X → F := a • (e ∘ T)

variable [Finite X]

/-- Asking price: exact price plus thermal size. -/
def bid (L : Layout E X) (T : X → K) (a : F) :=
  H.val L T + C.mass (piece e T a)

/-- Assemble atoms by addition, charging via softmax. -/
def offers (L : Layout E X) (T : X → F) : Set (WithBot ℝ) :=
  {b | ∃ (I : Type) (_ : Fintype I) (U : I → X → K) (a : I → F),
    (∑ i, piece e (U i) (a i)) = T ∧
    soft w (fun i => bid H e C L (U i) (a i)) = b}

/-- Envelope pricing. -/
def book : Book E F where
  val L T := sInf (offers H e C w L T)

local notation "p" => book H e C w
local notation "B" => bid H e C

lemma offers_ne (L : Layout E X) (T) : (offers H e C w L T).Nonempty := by
  let := Fintype.ofFinite X
  refine ⟨_, X, inferInstance, fun i x => if x = i then 1 else 0, T, ?_, rfl⟩
  ext
  simp [piece, apply_ite e]

lemma mem_closure (L : Layout E X) (T) :
    (p).val L T ∈ closure (offers H e C w L T) :=
  csInf_mem_closure (offers_ne ..) (OrderBot.bddBelow _)

lemma le_bid (L : Layout E X) (T) (a) : (p).val L (piece e T a) ≤ B L T a :=
  csInf_le (OrderBot.bddBelow (offers H e C w _ _))
    ⟨Unit, inferInstance, fun _ => T, fun _ => a,
      by simp, by rw [OAI.NumberTheory.ExtendedRiemannHypothesis.soft_const]; simp⟩

variable {w}

lemma softBook (hw : 0 ≤ w) : Soft w p := by
  intro X I _ _ L T
  let s := Set.pi Set.univ (fun i => offers H e C w L (T i))
  have hc : (fun i => (p).val L (T i)) ∈ closure s := by
    rw [show closure s = _ from closure_pi_set _ _]
    exact fun _ _ => mem_closure H e C w L _
  refine (isClosed_le continuous_const (OAI.NumberTheory.ExtendedRiemannHypothesis.continuous_soft hw)).closure_subset_iff.mpr ?_ hc
  intro b hb
  choose J _ U a eq cost using fun i => hb i (Set.mem_univ i)
  refine csInf_le (OrderBot.bddBelow (offers H e C w _ _))
    ⟨Sigma J, inferInstance, fun i => U i.1 i.2, fun i => a i.1 i.2, ?_, ?_⟩
  · simp only [Fintype.sum_sigma, eq]
  · rw [OAI.NumberTheory.ExtendedRiemannHypothesis.soft_sigma]
    simp only [cost]

lemma induction (hw : 0 ≤ w) (L : Layout E X) (f : (X → F) → WithBot ℝ)
    (a : WithBot ℝ)
    (hs : ∀ {I : Type} [Fintype I] (T), f (∑ i : I, T i) ≤ soft w (f ∘ T))
    (ha : ∀ T b, f (piece e T b) ≤ B L T b + a)
    (T) :
    f T ≤ (p).val L T + a := by
  refine (isClosed_le continuous_const (continuous_id.add continuous_const)).closure_subset_iff.mpr
    ?_ (mem_closure H e C w L T)
  rintro _ ⟨I, _, U, b, rfl, rfl⟩
  apply (hs _).trans
  rw [Pi.add_apply, id_eq, ← OAI.NumberTheory.ExtendedRiemannHypothesis.soft_add_const]
  exact OAI.NumberTheory.ExtendedRiemannHypothesis.soft_mono hw fun _ => ha _ _

lemma submul (hw : 0 ≤ w) {Y : Type} [Finite Y] (L : Layout E X) (M : Layout E Y) (T U) :
    (p).val (L.prod M) (tmul T U) ≤ (p).val L T + (p).val M U := by
  refine induction H e C hw L (fun V => (p).val (L.prod M) (tmul V U)) _ ?_ ?_ T
  · intro I _ V
    rw [show tmul (∑ i, V i) U = ∑ i, tmul (V i) U by ext; simp [Finset.sum_mul]]
    exact softBook H e C hw _ _
  intro V a
  rw [add_comm]
  refine induction H e C hw M (fun W => (p).val (L.prod M) (tmul (piece e V a) W)) _ ?_ ?_ U
  · intro I _ W
    rw [show tmul (piece e V a) (∑ i, W i) = ∑ i, tmul (piece e V a) (W i) by
      ext; simp [Finset.mul_sum]]
    exact softBook H e C hw _ _
  intro W b
  have e : tmul (piece e V a) (piece e W b) = piece e (tmul V W) (a * b) := by
    ext; simp [piece]; ring
  rw [e, add_comm]
  refine (le_bid ..).trans ?_
  rw [bid, H.val_tmul, ← e, Tariff.mass_tmul, add_add_add_comm]
  exact le_rfl

lemma fair (hc : C.c ≤ w) : Fair H e C p := by
  have hw := C.c_nonneg.trans hc
  refine {upper := ?_, scalar := ?scale, move := ?move, free := ?lin, burst := ?burst}
  · intro X _ L T
    simpa [bid, piece] using le_bid H e C w L T 1
  case scale =>
    intro X _ L a T
    refine induction H e C hw L (fun V => (p).val L (a • V)) _ ?_ ?_ T
    · intro I _ V
      rw [Finset.smul_sum]
      exact softBook H e C hw _ _
    intro V b
    have e : a • piece e V b = piece e V (a * b) := (mul_smul ..).symm
    rw [e]
    refine (le_bid ..).trans ?_
    rw [bid, bid, ← e, Tariff.mass_smul, add_comm (C.scalar a), ← add_assoc]
  case lin =>
    intro X Y _ _ L M A ha T
    refine induction H e C hw L (fun V => (p).val M (mv (A.map e) V)) _ ?_ ?_ T
    · intro I _ V
      rw [mv_sum]
      exact softBook H e C hw _ _
    intro V b
    have e : mv (A.map e) (piece e V b) = piece e (mv A V) b := by
      rw [piece, piece, mv_smul]
      let := Fintype.ofFinite X
      congr 1
      ext y
      simp [mv, finsum_eq_sum_of_fintype]
    rw [e]
    refine (le_bid ..).trans ?_
    rw [bid, bid, ← e, add_assoc]
    refine add_le_add ?_ (C.mass_mv ..)
    let := Fintype.ofFinite X
    let := Fintype.ofFinite Y
    have hs : (L.prod M).Local (M.prod L) Prod.swap := fun _ _ _ g => ⟨g.2,g.1⟩
    refine H.mono_kernel (f := fun i => A i.2 i.1) (Layout.Pure.pull ha hs) ?_ ?_
    · exact fun _ _ => OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV_le_one _
    · intro y; simp [mv_apply, mul_comm]
  case move =>
    intro X Y _ _ L a b T
    refine induction H e C hw _ _ _ (softBook H e C hw _) ?_ T
    intro V c
    refine (le_bid ..).trans ?_
    rw [bid, bid, add_right_comm _ _ (WithBot.some _)]
    refine add_le_add ?_ le_rfl
    by_cases h : V = 0
    · simp [h]
    have : Nonempty X := ⟨(Function.ne_iff.mp h).choose.1⟩
    rw [← H.val_wire]
    exact H.via_wire ..
  case burst =>
    intro X Y I _ _ _ _ L M f hf inj T U eq
    have c := C.c_nonneg
    let := Fintype.ofFinite X
    let := Fintype.ofFinite Y
    rw [← OAI.NumberTheory.ExtendedRiemannHypothesis.soft_const, show (fun _ : I => (p).val M U) = fun i => (p).val M (T ∘ f i) by
      funext i; rw [eq], ← add_zero ((p).val L T)]
    refine induction H e C hw L (fun V => soft _ (fun i => (p).val M (V ∘ f i))) _ ?_ ?_ T
    · intro J _ V
      refine le_trans ?_ (soft_mix c hc (fun i j => (p).val M (V j ∘ f i)))
      refine OAI.NumberTheory.ExtendedRiemannHypothesis.soft_mono c fun i => ?_
      rw [show (∑ j, V j) ∘ f i = ∑ j, V j ∘ f i by ext; simp]
      exact softBook H e C hw _ _
    intro V a
    rw [add_zero, bid]
    calc
      _ ≤ soft C.c (fun i => H.val L V + C.mass (piece e V a ∘ f i)) := by
        refine OAI.NumberTheory.ExtendedRiemannHypothesis.soft_mono c fun i => (le_bid H e C w M (V ∘ f i) a).trans
          (add_le_add ?_ le_rfl)
        exact H.val_pull_le V (hf i) fun x y g =>
          Prod.mk.inj (inj (a₁ := (i,x)) (a₂ := (i,y)) g) |>.2
      _ ≤ _ := by
        rw [soft_const_add]
        refine add_le_add le_rfl ?_
        simp_rw [Tariff.mass_eq]
        rw [← soft_prod _ (fun z : I × Y => C.scalar ((piece e V a ∘ f z.1) z.2))]
        exact soft_inj c (fun i x => f i.1 i.2 = x) (fun i _ => ⟨_, rfl, le_rfl⟩)
          (fun _ _ _ e d => inj (e.trans d.symm))

lemma mass_le (hc : C.c + C.c ≤ w) (L : Layout E X) (T) :
    C.mass T ≤ (p).val L T := by
  let := Fintype.ofFinite X
  have hn := add_nonneg C.c_nonneg C.c_nonneg
  rw [← add_zero ((p).val L T)]
  refine induction H e C (hn.trans hc) L _ _ ?_ ?_ T
  · intro I _ V
    exact (C.mass_sum V).trans (soft_mono_width hn hc _)
  intro V a
  rw [bid, add_zero]
  by_cases h : V = 0
  · rw [show piece e V a = 0 by ext; simp [piece, h], Tariff.mass_zero]; exact bot_le
  apply le_add_of_nonneg_left
  rw [H.val_eq_real L h, WithBot.coe_nonneg]
  exact H.nonneg L V

lemma shape (hw : 0 < w) (hc : C.c + C.c ≤ w) : Shape p w := by
  have hf := fair H e C ((le_add_of_nonneg_right C.c_nonneg).trans hc)
  refine ⟨hw, softBook H e C hw.le, ?_, fun e h => hf.pull h e.injective,
    submul H e C hw.le⟩
  let L := Layout.subsingle E Unit
  have ex : H.val L 1 = 0 := H.val_one _
  have em : C.mass (1 : Unit → F) = 0 := by
    rw [show (1 : Unit → F) = Pi.single () 1 by ext ⟨⟩; simp,
      Tariff.mass_single, Tariff.scalar_one]
  have u := hf.upper L 1
  rw [show e ∘ (1 : Unit → K) = 1 by ext; simp, ex, em, add_zero] at u
  exact le_antisymm u (em.symm.le.trans (mass_le H e C hc L _))

end Pan

namespace Pan
variable {X I : Type} [Finite X]

lemma descend [Fintype I] (hd : DenseArch e C)
    (T : X → K) (U : I → X → K) (a : I → F) {r : WithBot ℝ}
    (h : C.mass (e ∘ T - ∑ i, a i • (e ∘ U i)) < r) :
    ∃ b : I → K, C.mass (e ∘ (T - ∑ i, b i • U i)) < r := by
  let f (a : I → F) := C.mass (e ∘ T - ∑ i, a i • (e ∘ U i))
  suffices ∃ b : I → K, f (e ∘ b) < r by
    obtain ⟨b, hb⟩ := this
    exact ⟨b, by rw [show e ∘ (T - ∑ i, b i • U i) =
      e ∘ T - ∑ i, (e ∘ b) i • (e ∘ U i) by ext; simp]; exact hb⟩
  by_cases hv : C.arch
  · obtain ⟨_,_,hd,cs⟩ := hd hv
    by_contra! bad
    have hf : Continuous f := (Tariff.continuous_mass cs).comp (by fun_prop)
    have g := DenseRange.piMap (fun _ : I => hd)
    exact h.not_ge (g.induction_on (p := fun b => r ≤ f b) a
      (isClosed_le continuous_const hf) bad)
  · obtain ⟨b, hb⟩ := Descent.ultra e C hv a Finset.univ T U
    exact ⟨b, hb.trans_lt h⟩

/-- Low envelope price implies approximation: cheap terms (relative to
their soft-budget shares) make a globally cheap combination once coefficients
are descended; the others must be small instead, hence a small error. -/
lemma package (hd : DenseArch e C) {s : Finset E} (hs : s.Nonempty)
    {w} (hw : H.width s + (C.c + C.c) ≤ w)
    {L : Layout E X} (hL : L.supp ⊆ s) (T : X → K)
    {A B B' : ℝ}
    (h : (book H e C w).val L (e ∘ T) < ↑(A + B)) (hB : B < B') :
    ∃ Z, H.val L Z ≤ ↑A ∧ C.mass (e ∘ (T - Z)) ≤ ↑B' := by
  let := Fintype.ofFinite X
  let u := H.width s
  let r := C.c + C.c
  have hu : 0 ≤ u := H.width_nonneg _
  have hr : 0 ≤ r := add_nonneg C.c_nonneg C.c_nonneg
  have wn := (add_nonneg hu hr).trans hw
  obtain ⟨_, ⟨I, _, U, a, eq, rfl⟩, cost⟩ :=
    exists_lt_of_csInf_lt (offers_ne ..) h
  obtain ⟨p, hp, h⟩ := soft_budget wn (fun i => bid H e C L (U i) (a i))
  let cheap (i : I) := H.val L (U i) ≤ ↑A + scaleBot u (p i)
  have low (i : I) (hi : ¬ cheap i) :
      C.mass (piece e (U i) (a i)) ≤ ↑B + scaleBot r (p i) := by
    have hj : ↑A + scaleBot u (p i) < H.val L (U i) := not_le.mp hi
    by_contra! bad
    apply (h i).not_gt
    have nz : H.val L (U i) ≠ ⊥ := (bot_le.trans_lt hj).ne'
    apply lt_of_le_of_lt _ (WithBot.add_lt_add_left nz bad)
    apply le_trans _ (add_le_add hj.le le_rfl)
    rw [add_add_add_comm (↑A : WithBot ℝ), ← WithBot.coe_add, ← scale_add]
    exact add_le_add cost.le (scale_antitone (hp.nonpos i) hw)
  let V i := if cheap i then U i else 0
  let D i := piece e (U i) (a i) - a i • (e ∘ V i)
  have dle : C.mass (e ∘ T - ∑ i, a i • (e ∘ V i)) ≤ ↑B := by
    rw [← eq, ← Finset.sum_sub_distrib]
    refine (C.mass_sum D).trans (hp.bound hr fun i => ?_)
    by_cases hi : cheap i
    · simp [D, V, piece, hi]
    · simpa [D, V, hi, show e ∘ (0 : X → K) = 0 by ext; simp] using low i hi
  obtain ⟨b, hb⟩ := descend e C hd T V a
    (dle.trans_lt (WithBot.coe_lt_coe.mpr hB))
  refine ⟨_, (H.fold hs hL _).trans (hp.bound hu fun i => ?_), hb.le⟩
  rw [H.val_smul]
  by_cases hi : cheap i
  · rw [show V i = U i from ite_eq_left hi, Ice.triv_charge]
    exact le_trans (add_le_of_nonpos_left
      (by simpa using OAI.NumberTheory.ExtendedRiemannHypothesis.logBot_mono (OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV K |>.nonneg _) (OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV_le_one (b i)))) hi
  · rw [show V i = 0 from ite_eq_right hi, H.val_eq_bot.mpr rfl, WithBot.add_bot]
    exact bot_le

end Pan

end

open NumberField

open InfinitePlace Completion in
-- Cf. HW.T.Prices.
lemma dense [NumberField K] [IsTotallyComplex K] (σ : Arch K) : DenseRange σ := by
  have d (v : InfinitePlace K) : DenseRange v.embedding := by
    apply ((surjective_extensionEmbedding_of_isComplex
      (IsTotallyComplex.isComplex v)).denseRange.comp (denseRange_coe v)
      (isometry_extensionEmbedding v).continuous).mono
    rintro _ ⟨x, rfl⟩
    exact ⟨_, (extensionEmbedding_coe v x).symm⟩
  have h := d (InfinitePlace.mk σ)
  rcases embedding_mk_eq σ with e | e <;> rw [e] at h
  · exact h
  · refine (Complex.conjCLE.surjective.denseRange.comp h Complex.conjCLE.continuous).mono ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨x,(star_star (σ x)).symm⟩

variable (σ₀ : Arch K) (v : Flavor K) (t : ℕ+)

lemma arch_dense [NumberField K] [IsTotallyComplex K] : DenseArch (v.emb σ₀) (v.tariff t) := by
  intro ha
  cases v with
  | cold => exact ha.elim
  | fin => exact ha.elim
  | arch σ =>
    refine ⟨inferInstanceAs (TopologicalSpace ℂ), inferInstanceAs (IsTopologicalRing ℂ),
      dense σ, ?_⟩
    exact Tariff.continuous_charge _ |>.comp (continuous_norm (E := ℂ)).sqrt

variable [MetricSpace E]

/-- An admissible thermal bid. -/
public structure Bid extends Quote E v t where
  dom {X : Type} [Finite X] (L : Layout E X) (T : X → K) :
    price.real L (v.emb σ₀ ∘ T) ≤
      H.real L T + v.k / (t : ℝ) * v.mass (v.emb σ₀ ∘ T)

local notation "C" => v.tariff t
local notation "ι" => v.emb σ₀

variable [NumberField K] [IsTotallyComplex K]

lemma bundle (hd : ∀ x y, H.dist x y = dist x y) {p q w}
    (h : Fair H ι C q) (hw : 0 ≤ w) (hm : Minor p w q) :
    ∃ b : Bid H σ₀ v t,
      ∀ {X : Type} [Finite X] (L : Layout E X) (T), b.price.val L T = q.val L T := by
  let P : QPrice E v.av v.na (v.k / (t : ℝ)) := {
    val := q.val
    val_eq_bot := h.eq_bot hm.unit
    val_tmul := hm.mul
    val_smul L a T := by rw [← v.scalar, h.val_smul]
    mono_kernel hf hi e := by
      obtain ⟨A,ha,hf,rfl⟩ := v.kernel t hf hi e
      exact (h.val_mv (arch_dense _ _ _) hw hm ha _).trans (add_le_of_nonpos_right hf)
    binary _ _ := by
      refine ⟨w * Real.log (Fintype.card Bool), fun L _ T U => ?_⟩
      let f (b : Bool) := if b then T else U
      rw [show T + U = ∑ b, f b by simp [f]]
      exact (hm.soft L f).trans (OAI.NumberTheory.ExtendedRiemannHypothesis.soft_le_add_log_card hw (by
        rintro (_|_)
        · exact le_max_right ..
        · exact le_max_left ..)) }
  refine ⟨{ price := P, move := ?_, burst := ?_, dom := ?_ }, fun _ _ => rfl⟩
  · intro X Y _ _ L T x y
    by_cases ht : T = 0
    · rw [ht, P.real_zero, P.real_zero, zero_add]
      exact mul_nonneg dist_nonneg (log_natCard_nonneg _)
    rw [← WithBot.coe_le_coe, WithBot.coe_add, ← P.val_eq_real _ ht, ← hd]
    exact (h.move L x y T).trans (add_le_add (P.val_le_real ..) le_rfl)
  · intro X Y I _ _ _ _ L M f hf inj T U hU eq
    let := Fintype.ofFinite I
    rw [← WithBot.coe_le_coe, WithBot.coe_add, ← P.val_eq_real _ hU,
      Nat.card_eq_fintype_card, ← v.c]
    exact (h.burst f hf inj eq).trans (P.val_le_real ..)
  · intro X _ L T
    by_cases ht : T = 0
    · simp [ht, v.mass_zero]
    rw [← WithBot.coe_le_coe, WithBot.coe_add, ← P.val_eq_real _ (lift_ne _ ht),
      ← H.val_eq_real _ ht, ← v.tariff_mass t (lift_ne _ ht)]
    exact h.upper ..

/-- A bid detecting approximation: its strict shortfall on a target tensor
would imply approximations of the powers. -/
public lemma bid_for [Zero E] (hd : ∀ x y, H.dist x y = dist x y)
    {X : Type} [Finite X]
    (L : Layout E X) (T : X → K) :
    ∃ q : Bid H σ₀ v t,
      ∀ A B : ℝ, q.price.val L (ι ∘ T) < ↑(A + B) →
        ∀ᶠ n : ℕ in atTop, ∃ Z,
          H.val (L.pow n) Z ≤ ↑(n * A) ∧
          (C).mass (ι ∘ (tpow T n - Z)) ≤ ↑(n * B) := by
  let s := insert (0 : E) L.finite_supp.toFinset
  have hs : s.Nonempty := Finset.insert_nonempty ..
  have nn := H.width_nonneg s
  obtain ⟨w, hw⟩ := exists_gt (H.width s + ((C).c + (C).c))
  have cw := lt_of_le_of_lt (le_add_of_nonneg_left nn) hw
  have cn := (C).c_nonneg
  have wn := lt_of_le_of_lt (add_nonneg cn cn) cw
  obtain ⟨q, hq, h⟩ := (Pan.shape H ι C wn cw.le).exists_minor L (ι ∘ T)
  have hf := (Pan.fair H ι C ((le_add_of_nonneg_right cn).trans cw.le)).minor hq
  obtain ⟨r,hr⟩ := bundle H σ₀ v t hd hf wn.le hq
  refine ⟨r, fun A B g => ?_⟩
  rw [hr] at g
  obtain ⟨b, gb, ble⟩ := exists_between g
  lift b to ℝ using (bot_le.trans_lt gb).ne'
  filter_upwards [eventually_gt_atTop 0, h _ gb] with n hn e
  have hsupp : (L.pow n).supp ⊆ s := by
    intro x hx
    exact Finset.mem_insert_of_mem (L.finite_supp.mem_toFinset.mpr (L.supp_pow n hx))
  refine Pan.package H ι C (arch_dense _ _ _) hs hw.le hsupp _ (B := n * (b - A)) ?_
    (mul_lt_mul_of_pos_left (by have := WithBot.coe_lt_coe.mp ble; linarith) (by positivity))
  rw [show ι ∘ tpow T n = tpow (ι ∘ T) n by ext; simp [tpow],
    ← mul_add, add_sub_cancel]
  rwa [← WithBot.coe_nsmul, nsmul_eq_mul] at e


end OAI.NumberTheory.BSD.RADCOM.TPM
