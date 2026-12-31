module

public import OAI.ArithmeticGeometry.Langlands.LAND.Drum.Step

/-! # Multiple swaps -/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Filter
open scoped Topology Classical

namespace OAI.ArithmeticGeometry.Langlands.LAND

open NumberTheory.Langlands.ArithmeticIntersections.Sep NumberTheory.Langlands.Tensor
open scoped RealInnerProductSpace

namespace Drum

variable {S F I : Type}
    {y : I → S} {σ : Equiv.Perm I} {k : ℕ} {x z : S}

private abbrev Left (y : I → S) (σ : Equiv.Perm I) (x : S) :=
  {i // σ i ≠ i ∧ y i = x}
private abbrev Idle (σ : Equiv.Perm I) := {i // σ i = i}

variable (h : Swaps y σ k x z)
include h

private lemma move_z (i : Left y σ x) : y (σ i.val) = z := by
  rcases h.pairs i i.property.1 with p | p
  · exact p.2
  · exact (h.ne (i.property.2.symm.trans p.1)).elim

private lemma cover (i : I) : (∃ l : Left y σ x, l.val = i) ∨
    (∃ l : Left y σ x, σ l.val = i) ∨ σ i = i := by
  by_cases hi : σ i = i
  · exact .inr (.inr hi)
  rcases h.pairs i hi with p | p
  · exact .inl ⟨⟨_,hi,p.1⟩,rfl⟩
  · exact .inr (.inl ⟨⟨σ i,by rw [h.invol]; exact Ne.symm hi,p.2⟩,h.invol i⟩)

variable [Fintype I] [DecidableEq I]
set_option backward.isDefEq.respectTransparency.types false in
private lemma exists_turn (A : Type) :
    ∃ e : (I → A) ≃ (((Left y σ x → A) × (Left y σ x → A)) × (Idle σ → A)),
      (∀ f, e (roll A σ f) = ((e f).1.swap,(e f).2)) ∧
      FitTape (slots A y)
        ((pairFmt _ x z).prod (slots A (y ∘ Subtype.val))) e := by
  let s := fun f : I → A ↦ (((fun i : Left y σ x ↦ f (σ i.val)),
    fun i : Left y σ x ↦ f i.val), fun i : Idle σ ↦ f i.val)
  have inj : Function.Injective s := by
    intro f g e
    funext i
    rcases cover h i with ⟨l,rfl⟩ | ⟨l,rfl⟩ | hi
    · exact congrArg (fun p ↦ p.1.2 l) e
    · exact congrArg (fun p ↦ p.1.1 l) e
    · exact congrArg (fun p ↦ p.2 ⟨i,hi⟩) e
  have surj : Function.Surjective s := by
    rintro ⟨⟨r,l⟩,t⟩
    refine ⟨fun i ↦ if hi : σ i = i then t ⟨i,hi⟩
      else if hy : y i = x then l ⟨i,hi,hy⟩
      else r ⟨σ i,by rw [h.invol]; exact Ne.symm hi,
        ((h.pairs i hi).resolve_left (fun p ↦ hy p.1)).2⟩, ?_⟩
    refine Prod.ext (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)) (funext fun i ↦ ?_) <;>
      dsimp [s]

    · rw [dite_eq_right (by rw [h.invol]; exact Ne.symm i.property.1),
        dite_eq_right (by rw [move_z h]; exact h.ne.symm)]
      exact congrArg r (Subtype.ext (h.invol _))
    · rw [dite_eq_right i.property.1,dite_eq_left i.property.2]
    · rw [dite_eq_left i.property]
  refine ⟨Equiv.ofBijective s ⟨inj,surj⟩, fun f ↦ ?_, ?_⟩
  · have hm (i : I) : σ.symm i = σ i := σ.injective (by rw [σ.apply_symm_apply,h.invol])
    simp [s,roll,hm,h.invol _]
    ext i
    rw [i.property]
  · intro w f g
    simp [s,pairFmt,slots]

    constructor
    · rintro ⟨⟨hr,hl⟩,ht⟩ i hi
      rcases cover h i with ⟨l,rfl⟩ | ⟨l,rfl⟩ | he
      · exact congrFun (hl (hi.trans l.property.2)) l
      · exact congrFun (hr (hi.trans (move_z h l))) l
      · exact ht i he hi
    · exact fun p ↦ ⟨⟨fun e ↦ funext fun l ↦ p _ (e.trans (move_z h l).symm),
        fun e ↦ funext fun l ↦ p _ (e.trans l.property.2.symm)⟩, fun i _ ↦ p i⟩

variable [NormedAddCommGroup S] [InnerProductSpace ℝ S] [Field F]
    [ScoreAPI] [VolXAPI] {a : S} {g : Price S F}
    (geo : Geo a g) (hy : ∀ i, ⟪a,y i⟫ = 0)
include geo hy

set_option backward.isDefEq.respectTransparency.types false in
lemma cost_swaps (n : ℕ) :
    cost a g (slots (Tape n) y) (roll _ σ) 0 = pair a g (Tape (n*k)) x z := by
  obtain ⟨e,comm,fit⟩ := exists_turn h (Tape n)
  rw [cost_eqv geo (σ := (Equiv.prodComm ..).prodCongr (.refl _)) e fit comm, cost,
    spectator geo.raw,idle_zero geo (y := y ∘ (Subtype.val : Idle σ → I))
      (fun i ↦ hy i.val), add_zero]
  apply pair_congr geo
  refine Fintype.equivOfCardEq ?_
  have hc : Fintype.card (Left y σ x) = k := by rw [← Nat.card_eq_fintype_card]; exact h.count
  simp [Tape,hc,pow_mul]


omit h geo hy [ScoreAPI] [VolXAPI] in
private lemma perturb (p q : ℕ → ℝ)
    (hp : atTop.IsCoboundedUnder (· ≤ ·) p) (hq : atTop.IsBoundedUnder (· ≤ ·) q)
    (near : ∀ ε, 0 < ε → ∀ᶠ j in atTop, |p j - q j| ≤ ε) : limsup p atTop ≤ limsup q atTop := by
  refine le_of_forall_pos_le_add fun ε he ↦ limsup_le_of_le hp ?_
  filter_upwards [eventually_lt_of_limsup_lt (lt_add_of_pos_right _ (half_pos he)) hq,
    near _ (half_pos he)] with j hj hn
  linarith [(abs_le.mp hn).2]

lemma peak_swaps [PlacementAPI] (hx : ⟪a,x⟫ = 0) (hz : ⟪a,z⟫ = 0) :
    peak (pressure a g y) σ 0 = step a g k (z-x) := by
  have near (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ j in atTop, |pressure a g y j σ 0 - pulse a g k (z-x) j| ≤ ε := by
    filter_upwards [(root_tend.const_mul_atTop he).eventually
      (eventually_ge_atTop (‖x‖*Real.log 2))] with j hj
    rw [pressure,mul_zero,cost_swaps h geo hy,pulse,← sub_div, abs_div,abs_of_pos (root_pos _),
      div_le_iff₀ (root_pos _)]
    exact (pair_translate geo x z hx).trans hj
  have hv : ⟪a,z-x⟫ = 0 := by rw [inner_sub_right,hx,hz,sub_zero]
  unfold peak step
  apply le_antisymm
  · exact perturb _ _ (isCoboundedUnder_le_of_le _ fun _ ↦ pressure_nn geo hy ..)
      (pulse_bound geo hv _) near

  · refine perturb _ _ (pulse_low geo hv _) ?_ ?_
    · have hn : 0 ≤ travel y σ := Real.sqrt_nonneg _
      exact ⟨_,(pressure_tail geo hy σ (d := 1+8*travel y σ) (by positivity)
        (by linarith)).mono fun _ hj ↦ hj 0 le_rfl⟩
    · intro ε he
      filter_upwards [near ε he] with j hj
      rwa [abs_sub_comm]

end Drum

end OAI.ArithmeticGeometry.Langlands.LAND
