module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericAPI

/-!
# Third order chain rule
Explicit derivatives in the arc calculus and pointwise size estimates up to order three.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter
open scoped FastAdd

variable [Zoom]
variable {A B C : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
variable {x : A} {f : A → B} {g : B → C} {M : K}

def Bounded3 (M : K) (f : A → B) (x : A) : Prop :=
  ∀ n ∈ Set.Icc 1 3, ∀ v : Fin n → A, Cart.size v ≤ 1 → Cart.size (iterZ n f x v) ≤ M

section Formula
variable [ArcTheory]

omit [AddCommGroup C] [Module K C] [Prices C] [Cart C] in
private theorem HolAt.chain3 (hf : HolAt f x) (hg : HolAt g (f x)) :
    HolAt (fun y => g (f y)) x := hg.comp hf

private theorem HolAt.chain3_difZ (hf : HolAt f x) (hg : HolAt g (f x)) (u : A) :
    difZ (fun y => g (f y)) x u = difZ g (f x) (difZ f x u) :=
  hg.difZ_comp hf u

theorem HolAt.difZ_diag {p : A × A → B} (hp : HolAt p (x,x)) (u : A) :
    difZ (fun y => p (y,y)) x u =
      difZ (fun y => p (y,x)) x u + difZ (fun y => p (x,y)) x u := by
  have h : HolAt (fun y => y) x := .id
  have h' : HolAt (fun _ => x) x := .const _
  rw [(h.pair h).chain3_difZ hp, (h.pair h').chain3_difZ hp, (h'.pair h).chain3_difZ hp,
    h.difZ_pair h, h.difZ_pair h', h'.difZ_pair h, difZ_const, difZ_id, ← hp.difZ_dir_add]
  rw [Prod.mk_add_mk, zero_add, add_zero]

theorem HolAt.chain_difZ {w : A → B} (hf : HolAt f x)
    (hg : HolAt g (f x)) (hw : HolAt w x) : HolAt (fun y => difZ g (f y) (w y)) x :=
  (hf.pair hw).chain3 (hg.holAt_difZ _)

theorem HolAt.difZ_chain_difZ {w : A → B} (hf : HolAt f x)
    (hg : HolAt g (f x)) (hw : HolAt w x) (u : A) :
    difZ (fun y => difZ g (f y) (w y)) x u =
      difZ (fun z => difZ g z (w x)) (f x) (difZ f x u) + difZ g (f x) (difZ w x u) := by
  have h : HolAt (fun z => z) (x,x) := .id
  have h₁ := (h.fst.chain3 hf).chain_difZ hg (h.snd.chain3 hw)
  refine (h₁.difZ_diag u).trans (congrArg₂ (· + ·) ?_ ?_)
  · exact hf.chain3_difZ (hg.holAt_difZ_const (w x)) u
  · exact hw.difZ_linear hg.difZLinear u

omit [ArcTheory] [Prices A] [Arcs A] [Cart A] [Arcs B] [Cart B] in
theorem iterZ_two (f : A → B) (x : A) (v : Fin 2 → A) :
    iterZ 2 f x v = difZ (fun y => difZ f y (v 1)) x (v 0) := by
  rw [iterZ_succ]
  simp only [iterZ_one]
  rfl

omit [ArcTheory] [Prices A] [Arcs A] [Cart A] [Arcs B] [Cart B] in
theorem iterZ_three (f : A → B) (x : A) (v : Fin 3 → A) :
    iterZ 3 f x v = difZ (fun y => difZ (fun z => difZ f z (v 2)) y (v 1)) x (v 0) := by
  rw [iterZ_succ]
  simp only [iterZ_two]
  rfl

theorem HolAt.chain_difZ₂ {v w : A → B} (hf : HolAt f x)
    (hg : HolAt g (f x)) (hv : HolAt v x) (hw : HolAt w x) :
    HolAt (fun y => difZ (fun z => difZ g z (w y)) (f y) (v y)) x := by
  have hvw : HolAt (fun y => ![v y, w y]) x := by
    rw [holAt_pi_iff]
    intro i
    fin_cases i
    · exact hv
    · exact hw
  have h := (hf.pair hvw).chain3 (hg.holAt_iterZ 2 _)
  simp only [iterZ_two] at h
  exact h

theorem HolAt.difZ_chain_difZ₂ {v w : A → B} (hf : HolAt f x)
    (hg : HolAt g (f x)) (hv : HolAt v x) (hw : HolAt w x) (u : A) :
    difZ (fun y => difZ (fun z => difZ g z (w y)) (f y) (v y)) x u =
      difZ (fun z => difZ (fun y => difZ g y (w x)) z (v x)) (f x) (difZ f x u) +
      difZ (fun z => difZ g z (w x)) (f x) (difZ v x u) +
      difZ (fun z => difZ g z (v x)) (f x) (difZ w x u) := by
  have h : HolAt (fun z => z) (x,x) := .id
  have h₁ := (h.fst.chain3 hf).chain_difZ₂ hg (h.fst.chain3 hv) (h.snd.chain3 hw)
  refine (h₁.difZ_diag u).trans (congrArg₂ (· + ·) ?_ ?_)
  · exact hf.difZ_chain_difZ (hg.holAt_difZ_const (w x)) hv u
  · refine Eq.trans (difZ_congr (Eventually.of_forall (fun y => hg.difZ_comm (v x) (w y))) u) ?_
    exact hw.difZ_linear (hg.holAt_difZ_const (v x)).difZLinear u

private theorem HolAt.chain_two (hf : HolAt f x) (hg : HolAt g (f x)) (v w : A) :
    difZ (fun y => difZ (g ∘ f) y w) x v =
      difZ (fun z => difZ g z (difZ f x w)) (f x) (difZ f x v) +
      difZ g (f x) (difZ (fun y => difZ f y w) x v) := by
  refine Eq.trans (difZ_congr ?_ v)
    (hf.difZ_chain_difZ hg (hf.holAt_difZ_const w) v)
  filter_upwards [hf.eventually, hf.contAtZ.tendsto.eventually hg.eventually] with y hfy hgy
  exact hfy.chain3_difZ hgy w

theorem HolAt.iterZ_two_comp (hf : HolAt f x) (hg : HolAt g (f x)) (v : Fin 2 → A) :
    iterZ 2 (g ∘ f) x v =
      iterZ 2 g (f x) (fun i => difZ f x (v i)) +
      difZ g (f x) (iterZ 2 f x v) := by
  simp only [iterZ_two]
  exact hf.chain_two hg (v 0) (v 1)

theorem HolAt.iterZ_three_comp (hf : HolAt f x) (hg : HolAt g (f x)) (v : Fin 3 → A) :
    iterZ 3 (g ∘ f) x v =
      iterZ 3 g (f x) (fun i => difZ f x (v i)) +
      iterZ 2 g (f x) ![iterZ 2 f x ![v 0, v 1], difZ f x (v 2)] +
      iterZ 2 g (f x) ![iterZ 2 f x ![v 0, v 2], difZ f x (v 1)] +
      iterZ 2 g (f x) ![difZ f x (v 0), iterZ 2 f x ![v 1, v 2]] +
      difZ g (f x) (iterZ 3 f x v) := by
  simp only [iterZ_three, iterZ_two]
  have h₁ := hf.holAt_difZ_const (v 1)
  have h₂ := hf.holAt_difZ_const (v 2)
  have h₁₂ := h₂.holAt_difZ_const (v 1)
  rw [add_assoc]
  refine Eq.trans (difZ_congr ?_ (v 0))
    (((hf.chain_difZ₂ hg h₁ h₂).difZ_add (hf.chain_difZ hg h₁₂) (v 0)).trans ?_)
  · filter_upwards [hf.eventually, hf.contAtZ.tendsto.eventually hg.eventually] with y hfy hgy
    exact hfy.chain_two hgy (v 1) (v 2)
  · exact congrArg₂ (· + ·) (hf.difZ_chain_difZ₂ hg h₁ h₂ (v 0))
      (hf.difZ_chain_difZ hg h₁₂ (v 0))

end Formula

section Bounds
variable [GenericAPI.SizeTheory]

theorem cart_size_apply {ι : Type} [Finite ι] (v : ι → A) (i : ι) :
    Cart.size (v i) ≤ Cart.size v := by
  refine Cart.size_le_iff.mpr ⟨Cart.size_nonneg _, fun j => ?_⟩
  have h := Cart.abs_coord_le_size v (⟨i,j⟩ : Cart.Index (ι → A))
  exact h

theorem cart_size_pi {ι : Type} [Finite ι] (hM : 0 ≤ M) {v : ι → A}
    (hv : ∀ i, Cart.size (v i) ≤ M) : Cart.size v ≤ M := by
  refine Cart.size_le_iff.mpr ⟨hM, ?_⟩
  rintro ⟨i,j⟩
  exact (Cart.abs_coord_le_size (v i) j).trans (hv i)

theorem Bounded3.apply (bf : Bounded3 M f x)
    {n} (hn : n ∈ Set.Icc 1 3) {v : Fin n → A} (hv : ∀ i, Cart.size (v i) ≤ 1) :
    Cart.size (iterZ n f x v) ≤ M :=
  bf n hn v (cart_size_pi zero_le_one hv)

theorem Bounded3.one (bf : Bounded3 M f x) {v : A} (hv : Cart.size v ≤ 1) :
    Cart.size (difZ f x v) ≤ M := by
  rw [← show iterZ 1 f x (fun _ => v) = _ from iterZ_one ..]
  exact bf.apply (by decide) (fun _ => hv)

theorem Bounded3.two (bf : Bounded3 M f x) {a b}
    (ha : Cart.size a ≤ 1) (hb : Cart.size b ≤ 1) :
    Cart.size (iterZ 2 f x ![a,b]) ≤ M := by
  apply bf.apply (by decide)
  intro i
  fin_cases i
  · exact ha
  · exact hb

variable [ArcTheory]

/-- Coarse rescaled bound uniform in the number of slots. -/
theorem Bounded3.scaled (bf : Bounded3 M f x) (hf : HolAt f x)
    (hM : 1 ≤ M) {n} (hn : n ∈ Set.Icc 1 3)
    {v : Fin n → A} (hv : ∀ i, Cart.size (v i) ≤ M) :
    Cart.size (iterZ n f x v) ≤ M^4 := by
  have hM' := lt_of_lt_of_le zero_lt_one hM
  have hv' (i) : Cart.size (M⁻¹ • v i) ≤ 1 := by
    rw [Cart.size_smul, abs_of_pos (inv_pos.mpr hM'), inv_mul_le_iff₀ hM', mul_one]
    exact hv i
  have h := bf.apply hn hv'
  rw [hf.iterZ_dir_const_smul, Cart.size_smul, inv_pow,
    abs_of_pos (inv_pos.mpr (pow_pos hM' _)), inv_mul_le_iff₀ (pow_pos hM' _), ← pow_succ] at h
  exact h.trans (pow_le_pow_right₀ hM (Nat.succ_le_succ hn.2))

theorem Bounded3.scaled_one (bf : Bounded3 M f x) (hf : HolAt f x) (hM : 1 ≤ M)
    {v} (hv : Cart.size v ≤ M) : Cart.size (difZ f x v) ≤ M^4 := by
  rw [← show iterZ 1 f x (fun _ => v) = _ from iterZ_one ..]
  exact bf.scaled hf hM (by decide) (fun _ => hv)

theorem Bounded3.scaled_two (bf : Bounded3 M f x) (hf : HolAt f x) (hM : 1 ≤ M)
    {a b} (ha : Cart.size a ≤ M) (hb : Cart.size b ≤ M) :
    Cart.size (iterZ 2 f x ![a,b]) ≤ M^4 := by
  apply bf.scaled hf hM (by decide)
  intro i
  fin_cases i
  · exact ha
  · exact hb

omit [ArcTheory] in
private theorem combine {a b : A} {m n : K} (ha : Cart.size a ≤ m) (hb : Cart.size b ≤ n) :
    Cart.size (a + b) ≤ m + n :=
  (Cart.size_add_le ..).trans (add_le_add ha hb)

theorem Bounded3.comp (hf : HolAt f x) (hg : HolAt g (f x))
    (bf : Bounded3 M f x) (bg : Bounded3 M g (f x)) (hM : 10 ≤ M) :
    Bounded3 (M^10) (g ∘ f) x := by
  have hm : 1 ≤ M := le_trans (by norm_num) hM
  have absorb : M^4 * 10 ≤ M^10 :=
    (mul_le_mul_of_nonneg_left hM (by positivity)).trans (by
      rw [← pow_succ]
      exact pow_le_pow_right₀ hm (by decide))
  intro n hn v hv
  have hi i := (cart_size_apply v i).trans hv
  have hdi i := bf.one (hi i)
  have hh i j := bf.two (hi i) (hi j)
  have hi' := bf n hn v hv
  obtain ⟨l,r⟩ := hn
  rcases show n = 1 ∨ n = 2 ∨ n = 3 by omega with rfl | rfl | rfl
  · simp only [iterZ_one, Function.comp_def, hg.difZ_comp hf]
    exact (bg.scaled_one hg hm (hdi 0)).trans (pow_le_pow_right₀ hm (by decide))
  · rw [hf.iterZ_two_comp hg]
    refine (combine (bg.scaled hg hm (n := 2) (by decide) hdi)
      (bg.scaled_one hg hm hi')).trans ?_
    exact le_trans (by linarith only [show 0 ≤ M^4 by positivity]) absorb
  · rw [hf.iterZ_three_comp hg]
    refine (combine (combine (combine (combine (bg.scaled hg hm (n := 3) (by decide) hdi)
      (bg.scaled_two hg hm (hh 0 1) (hdi 2)))
      (bg.scaled_two hg hm (hh 0 2) (hdi 1)))
      (bg.scaled_two hg hm (hdi 0) (hh 1 2)))
      (bg.scaled_one hg hm hi')).trans ?_
    exact le_trans (by linarith only [show 0 ≤ M^4 by positivity]) absorb

end Bounds

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
