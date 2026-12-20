module

public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Scalar.Defs
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Curve.Step
public import OAI.NumberTheory.BSD.RADCOM.Selector.Length

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11
open C11EC Sheet SectCode OAI.NumberTheory.HeckeWeil.AR Filter Topology

variable {C : Sheet} [C.Linear KB] [C.Length] {V : C.Ob}
  {I Λ : Type} [Fintype I] (g : Grid V I Λ) (A : Atlas I Λ) (x : I → ℤ)

namespace Grid

local notation "S" => g.sec A x

/-- A score. -/
def pay (H : Twist) (J : Set Γ) (Y : C.Cut) : ℝ :=
  len ((S H).via J Y) - H.deg * len Y

/-- The all-tests score. -/
def rate (H : Twist) (Y : C.Cut) : ℝ :=
  g.pay A x H Set.univ Y

local notation "p" => g.pay A x
local notation "r" => g.rate A x
local notation "δ" => g.delta A x

lemma rate_def (H Y) : r H Y = len ((S H).through Y) - H.deg * len Y := rfl

variable {g A x} {Y : C.Cut} {c : ℝ}

lemma lower_iff_pay :
    g.Lower A x Y c ↔ ∀ H (J : Finset Γ), c ≤ p H J Y :=
  ⟨fun h H ↦ h H.isTwist, fun h L d hL ↦ h ⟨L,d,hL⟩⟩

lemma Lower.pay (h : g.Lower A x Y c) (H) (J : Finset Γ) : c ≤ p H J Y :=
  lower_iff_pay.mp h H J

lemma Lower.mono (h : g.Lower A x Y c) {d} (hd : d ≤ c) : g.Lower A x Y d :=
  fun _ _ hH J ↦ hd.trans (h hH J)

lemma Lower.reg (h : g.Lower A x Y c) (hy : Y ≤ V.full) : (δ).Reg Y := ⟨hy,_,h⟩

lemma Lower.le (h : g.Lower A x Y c) : c ≤ (δ).deg Y :=
  le_csSup ⟨p 0 _ Y, fun _ h ↦ Lower.pay h 0 ∅⟩ h

lemma deg_lower (hy : (δ).Reg Y) : g.Lower A x Y ((δ).deg Y) :=
  fun _ _ hH J ↦ csSup_le hy.2 (fun _ h ↦ h hH J)

lemma lower_iff (hy : Y ≤ V.full) :
    g.Lower A x Y c ↔ (δ).Reg Y ∧ c ≤ (δ).deg Y :=
  ⟨fun h ↦ ⟨h.reg hy,h.le⟩, fun h ↦ (deg_lower h.1).mono h.2⟩

lemma hypograph :
    ((δ).Reg Y ∧ c ≤ (δ).deg Y) ↔ (Y ≤ V.full ∧ g.Lower A x Y c) :=
  ⟨fun h ↦ ⟨h.1.1,(deg_lower h.1).mono h.2⟩, fun h ↦ (lower_iff h.1).mp h.2⟩

variable [C.Complete]
variable (g A x)

lemma pay_anti (H) : Antitone (p H) :=
  fun _ _ h _ ↦ sub_le_sub (len_mono ((S H).via_anti _ h)) le_rfl

lemma rate_le_pay (H J) : r H ≤ p H J := g.pay_anti A x H (Set.subset_univ J)

lemma pay_super (H J X Y) :
    p H J X + p H J Y ≤ p H J (X ⊓ Y) + p H J (X ⊔ Y) := by
  unfold pay
  rw [via_inf, sub_add_sub_comm, sub_add_sub_comm _ _ _ (_ * len (X ⊔ Y)),
    ← mul_add, ← mul_add, len_val]
  apply sub_le_sub _ le_rfl
  rw [← len_val]
  exact add_le_add le_rfl (len_mono (sup_le
    ((S H).via_mono J le_sup_left)
    ((S H).via_mono J le_sup_right)))

lemma pay_lip (H) (J : Finset Γ) : ∃ K, LipschitzWith K (p H J) :=
  ⟨_, (Cut.len_lipschitz.comp ((S H).via_lipschitz J)).sub
    ((lipschitzWith_smul (H.deg : ℝ)).comp Cut.len_lipschitz)⟩

lemma pay_continuous (H) (J : Finset Γ) : Continuous (p H J) :=
  (g.pay_lip A x H J).choose_spec.continuous

lemma delta_closed : IsClosed {q : C.Cut × ℝ | (δ).Reg q.1 ∧ q.2 ≤ (δ).deg q.1} := by
  simp only [hypograph, lower_iff_pay, Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_le continuous_fst continuous_const).inter
    (isClosed_iInter fun H ↦ isClosed_iInter fun J ↦
      isClosed_le continuous_snd ((g.pay_continuous A x H J).comp continuous_fst))

lemma tendsto_pay (H Y) :
    Tendsto (fun J : Finset Γ ↦ p H J Y) atTop (𝓝 (r H Y)) :=
  ((S H).tendsto_via Y).len.sub_const _

variable {g A x}

lemma Lower.rate (h : g.Lower A x Y c) (H) : c ≤ r H Y :=
  ge_of_tendsto' (g.tendsto_pay A x H Y) (h.pay H)

lemma Lower.through (h : g.Lower A x Y c) (H) :
    c + H.deg * len Y ≤ len ((S H).through Y) :=
  le_sub_iff_add_le.mp (h.rate H)

lemma lower_iff_rate : g.Lower A x Y c ↔ ∀ H, c ≤ r H Y :=
  ⟨Lower.rate, fun h ↦ lower_iff_pay.mpr fun H J ↦ (h H).trans (g.rate_le_pay A x H J Y)⟩

lemma rate_zero_le : r 0 Y ≤ len (S 0).obj.full := by
  simp only [rate_def, Twist.deg_zero, Int.cast_zero, zero_mul, sub_zero]
  exact len_mono ((S 0).through_le_full Y)

lemma delta_bdd : ∃ B : ℝ, ∀ ⦃Y⦄, (δ).Reg Y → (δ).deg Y ≤ B :=
  ⟨_,fun _ hy ↦ ((deg_lower hy).rate 0).trans rate_zero_le⟩

variable (g A x) [Fintype Λ] [C.Reg] [CodeFacts]
variable {H G : Twist}

lemma pay_step {D} (h : H.Step G D) {J K : Set Γ} (dis : Disjoint (D : Set Γ) J)
    (hd : (D : Set Γ) ⊆ K) (hj : J ⊆ K) :
    p G K ≤ p H J := by
  intro Y
  let X := (S G).via K Y
  have hx t (ht : t ∈ K) : (S G).valAt X t ≤ Y := (S G).valAt_via_le K Y ht
  obtain ⟨X',hX',l,e⟩ := g.step_cost A x h ((S G).via_le_full K Y)
  have sub : X' ≤ (S H).via J Y :=
    (via_iff hX').mpr fun t ht ↦
      (e t (Set.disjoint_left.mp dis.symm ht)).trans (hx t (hj ht))
  have le : len X ≤ len ((S H).via J Y) + ∑ _ ∈ D, len Y :=
    l.trans (add_le_add (len_mono sub)
      (Finset.sum_le_sum fun t ht ↦ len_mono (hx t (hd ht))))
  rw [Finset.sum_const, nsmul_eq_mul] at le
  rw [pay, pay, h.deg, Int.cast_add, Int.cast_natCast, add_mul]
  linarith

lemma pay_exists_le (h : H.deg + 2 ≤ G.deg) (J : Finset Γ) :
    ∃ K : Finset Γ, p G K ≤ p H J := by
  classical
  obtain ⟨D,h,dis⟩ := Twist.step_avoid h J
  exact ⟨D ∪ J, g.pay_step A x h (by exact_mod_cast dis)
    Finset.subset_union_left Finset.subset_union_right⟩

lemma rate_anti (h : H.deg + 2 ≤ G.deg) : r G ≤ r H := by
  intro Y
  refine ge_of_tendsto' (g.tendsto_pay A x H Y) fun J ↦ ?_
  obtain ⟨K,hK⟩ := g.pay_exists_le A x h J
  exact (g.rate_le_pay A x G K Y).trans (hK Y)

lemma eventually_rate_le (H) : ∀ᶠ G in Twist.high, r G ≤ r H :=
  (Twist.high_ge _).mono fun _ h ↦ g.rate_anti A x h

variable {g A x}

lemma lower_of_frequently (h : ∃ᶠ H in Twist.high, c ≤ r H Y) : g.Lower A x Y c := by
  refine lower_iff_rate.mpr fun H ↦ ?_
  obtain ⟨_,h₁,h₂⟩ := (h.and_eventually (g.eventually_rate_le A x H)).exists
  exact h₁.trans (h₂ Y)

lemma eventually_rate_lt (h : ¬ g.Lower A x Y c) :
    ∀ᶠ H in Twist.high, r H Y < c := by
  contrapose! h
  exact lower_of_frequently h

lemma lower_of_eventually (h : ∀ᶠ H in Twist.high, c ≤ r H Y) : g.Lower A x Y c :=
  lower_of_frequently h.frequently

lemma tendsto_rate (hy : (δ).Reg Y) :
    Tendsto (fun H ↦ r H Y) Twist.high (𝓝 ((δ).deg Y)) :=
  tendsto_order.2
    ⟨fun _ h ↦ Eventually.of_forall fun H ↦ h.trans_le ((deg_lower hy).rate H),
      fun _ h ↦ eventually_rate_lt fun hl ↦ h.not_ge hl.le⟩

lemma of_eventually_rate_eq (hy : Y ≤ V.full)
    (h : ∀ᶠ H in Twist.high, r H Y = c) :
    (δ).Reg Y ∧ (δ).deg Y = c := by
  have hr := (lower_of_eventually (h.mono fun _ e ↦ e.ge)).reg hy
  exact ⟨hr, tendsto_nhds_unique (tendsto_rate hr) (tendsto_const_nhds.congr' (EventuallyEq.symm h))⟩

private lemma reg_of_rate_pair {X B} (hx : X ≤ V.full)
    (h : ∀ᶠ H in Twist.high, c ≤ r H X + g.rate B x H Y) :
    (δ).Reg X := by
  have he : ∀ᶠ H in Twist.high, c - g.rate B x 0 Y ≤ r H X := by
    filter_upwards [h, g.eventually_rate_le B x 0] with H h₁ h₂
    exact sub_le_iff_le_add.mpr (h₁.trans (add_le_add le_rfl (h₂ Y)))
  exact (lower_of_eventually he).reg hx

lemma of_rate_pair {X B} (hx : X ≤ V.full) (hy : Y ≤ V.full)
    (h : ∀ᶠ H in Twist.high, c ≤ r H X + g.rate B x H Y) :
    (δ).Reg X ∧ (g.delta B x).Reg Y ∧ c ≤ (δ).deg X + (g.delta B x).deg Y := by
  have h₁ := reg_of_rate_pair hx h
  have h₂ := reg_of_rate_pair hy (h.mono fun _ hi ↦ hi.trans_eq (add_comm ..))
  exact ⟨h₁,h₂, ge_of_tendsto ((tendsto_rate h₁).add (tendsto_rate h₂)) h⟩

lemma delta_super {X} (hx : (δ).Reg X) (hy : (δ).Reg Y) :
    (δ).Reg (X ⊓ Y) ∧ (δ).Reg (X ⊔ Y) ∧
      (δ).deg X + (δ).deg Y ≤ (δ).deg (X ⊓ Y) + (δ).deg (X ⊔ Y) :=
  of_rate_pair (inf_le_left.trans hx.1) (sup_le hx.1 hy.1)
    (Eventually.of_forall fun H ↦
      (add_le_add ((deg_lower hx).rate H) ((deg_lower hy).rate H)).trans (g.pay_super A x H _ _ _))

variable (g A x)

lemma rate_bot (H) : r H ⊥ = 0 := by
  have he : (S H).through ⊥ = ⊥ := (g.sec_model A x H).detects.via_bot
  simp [rate_def, he]

lemma delta_bot : (δ).Reg ⊥ ∧ (δ).deg ⊥ = 0 :=
  of_eventually_rate_eq bot_le (Eventually.of_forall (g.rate_bot A x))

end Grid

def Atlas.Rich (d : ℤ) : Prop := ∀ i, 0 < d + A.width i x

lemma Atlas.high_rich [Finite Λ] :
    ∀ᶠ H in Twist.high, A.Rich x H.deg := by
  apply eventually_all.mpr
  intro i
  exact (Twist.high_ge (1 - A.width i x)).mono fun _ h ↦ by omega

lemma Atlas.Rich.nsmul {A : Atlas I Λ} {x d} (h : A.Rich x d) (n : ℕ) [NeZero n] :
    A.Rich (n • x) (d * (n : ℤ)^2) := by
  intro i
  rw [Atlas.width_nsmul, mul_comm d, ← mul_add]
  exact mul_pos (sq_pos_of_ne_zero (by exact_mod_cast NeZero.ne n)) (h i)

namespace Grid

variable [Fintype Λ] [C.Reg] [C.Complete] [CodeFacts]

lemma sec_rk {H : Twist} (hp : A.Rich x H.deg) :
    (g.sec A x H).obj.rk = (H.deg : ℝ) * V.rk +
      ∑ i, len (g.lane.cut {i}) * A.width i x := by
  rw [sec, g.curve_rk A x _ H.isTwist hp, ← g.lane.sum_len_cut, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

lemma rate_full {H : Twist} (hp : A.Rich x H.deg) :
    g.rate A x H V.full = ∑ i, len (g.lane.cut {i}) * A.width i x := by
  rw [rate_def, through_full, Ob.len_full, Ob.len_full, g.sec_rk A x hp, add_sub_cancel_left]

local notation "δ" => g.delta A x

lemma delta_full :
    (δ).Reg V.full ∧ (δ).deg V.full = ∑ i, len (g.lane.cut {i}) * A.width i x :=
  of_eventually_rate_eq le_rfl ((A.high_rich x).mono fun _ ↦ g.rate_full A x)

lemma delta_fullOn : (δ).FullOn V.full where
  bot := (g.delta_bot A x).1
  deg_bot := (g.delta_bot A x).2
  inf hx hy := (delta_super hx hy).1
  sup hx hy := (delta_super hx hy).2.1
  supermod hx hy := (delta_super hx hy).2.2
  closed := g.delta_closed A x
  bdd := delta_bdd
  host := ⟨V.full,fun _ h ↦ h.1⟩
  top := (g.delta_full A x).1
  le h := h.1

lemma Lower.neg {g : Grid V I Λ} {A x Y c} (h : g.Lower A x Y c) :
    g.Lower A (-x) Y c := by
  apply lower_of_frequently
  apply (Twist.tendsto_along 0 (n := -1) (by decide)).frequently
  apply Frequently.of_forall
  intro H
  refine (h.rate H).trans ?_
  rw [rate_def, rate_def, Twist.deg_along, show (-1 : ℤ)^2 = 1 by decide, mul_one]
  exact sub_le_sub (g.through_le_neg A x H Y) le_rfl

lemma lower_neg {Y c} : g.Lower A (-x) Y c ↔ g.Lower A x Y c :=
  ⟨fun h ↦ by simpa using h.neg, Lower.neg⟩

end Grid
end OAI.NumberTheory.BSD.RADCOM.C11
